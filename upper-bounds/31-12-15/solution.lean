import CWBounds


/- A sum-of-squares form of the Johnson scheme inequalities. -/
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))}

def H : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, z =>
     2 * ((a:ℤ)*z * H k (a-1) b c (z-1) - (b:ℤ)*c * H k a (b-1) (c-1) z)

def J (s X Y : Finset (Fin n)) (i j : Bool) :=
  s.filter fun a => decide (a ∈ X) = i ∧ decide (a ∈ Y) = j

def E (k : ℕ) (s X Y : Finset (Fin n)) : ℤ :=
  H k (J s X Y true true).card (J s X Y true false).card
    (J s X Y false true).card (J s X Y false false).card

def φ (p : Fin n × Fin n) (X : Finset (Fin n)) : ℤ :=
  (if p.1 ∈ X then 1 else 0) - (if p.2 ∈ X then 1 else 0)

variable {s X Y : Finset (Fin n)} {a b : Fin n} {i j : Bool}

lemma rem (ha : a ∈ J s X Y i j) (hb : b ∈ J s X Y (!i) (!j)) (u v : Bool) :
    (J ((s.erase a).erase b) X Y u v).card =
    (J s X Y u v).card - if (i = u ∧ j = v) ∨ ((!i) = u ∧ (!j) = v) then 1 else 0 := by
  obtain ⟨ha₁, ha₂, ha₃⟩ := mem_filter.mp ha
  obtain ⟨hb₁, hb₂, hb₃⟩ := mem_filter.mp hb
  have ma : a ∈ J s X Y u v ↔ i = u ∧ j = v := by
    rw [J, mem_filter, ha₂, ha₃, and_iff_right ha₁]
  have mb : b ∈ J s X Y u v ↔ (!i) = u ∧ (!j) = v := by
    rw [J, mem_filter, hb₂, hb₃, and_iff_right hb₁]
  have ef : J ((s.erase a).erase b) X Y u v = ((J s X Y u v).erase a).erase b := by
    ext; simp [J]; tauto
  rw [ef]
  by_cases h : i = u ∧ j = v
  · have h' : b ∉ J s X Y u v := by simp [mb,h.1]
    rw [erase_eq_of_notMem (fun hb => h' (mem_of_mem_erase hb)),
      card_erase_of_mem (ma.mpr h), ite_eq_left (Or.inl h)]
  · rw [erase_eq_of_notMem (mt ma.mp h)]
    by_cases h' : (!i) = u ∧ (!j) = v
    · rw [card_erase_of_mem (mb.mpr h'), ite_eq_left (Or.inr h')]
    · rw [erase_eq_of_notMem (mt mb.mp h'), ite_eq_right (not_or.mpr ⟨h,h'⟩), Nat.sub_zero]

def part (_s X Y : Finset (Fin n)) (i j : Bool) (p : Fin n × Fin n) :=
  (decide (p.1 ∈ X) = i ∧ decide (p.1 ∈ Y) = j) ∧
  (decide (p.2 ∈ X) = (!i) ∧ decide (p.2 ∈ Y) = (!j))

instance (s X Y : Finset (Fin n)) (i j : Bool) (p : Fin n × Fin n) :
    Decidable (part s X Y i j p) := by unfold part; infer_instance

def r (s X Y : Finset (Fin n)) (i j u v : Bool) : ℕ :=
  (J s X Y u v).card - if (i = u ∧ j = v) ∨ ((!i) = u ∧ (!j) = v) then 1 else 0

lemma part_eq (k : ℕ) (s X Y : Finset (Fin n)) (i j : Bool) :
    (∑ p ∈ s ×ˢ s, if part s X Y i j p then E k ((s.erase p.1).erase p.2) X Y else 0) =
    (J s X Y i j).card * (J s X Y (!i) (!j)).card *
      H k (r s X Y i j true true) (r s X Y i j true false)
          (r s X Y i j false true) (r s X Y i j false false) := by
  have e : (s ×ˢ s).filter (part s X Y i j) = J s X Y i j ×ˢ J s X Y (!i) (!j) := by
    ext; simp [part,J]; tauto
  rw [← sum_filter, e]
  rw [← Nat.cast_mul, ← card_product, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro p hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  simp only [E,rem ha hb,r]

lemma step (k : ℕ) (s X Y : Finset (Fin n)) :
    E (k+1) s X Y = ∑ p ∈ s ×ˢ s, φ p X * φ p Y * E k ((s.erase p.1).erase p.2) X Y := by
  have ex (p : Fin n × Fin n) (v : ℤ) : φ p X * φ p Y * v =
    (if part s X Y true true p then v else 0) + (if part s X Y false false p then v else 0) -
    ((if part s X Y true false p then v else 0) + (if part s X Y false true p then v else 0)) := by
    by_cases h : p.1 ∈ X <;> by_cases h' : p.2 ∈ X <;>
      by_cases g : p.1 ∈ Y <;> by_cases g' : p.2 ∈ Y <;> simp [φ,part,h,h',g,g']
  simp only [ex,sum_sub_distrib,sum_add_distrib,part_eq]
  simp [E,r,H]
  ring

lemma pos (k : ℕ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℤ) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, f X * f Y * E k s X Y := by
  induction k generalizing s f with
  | zero =>
    simp only [E,H,mul_one,← mul_sum,← sum_mul]; exact mul_self_nonneg _
  | succ k ih =>
    have h := sum_nonneg (s:=s ×ˢ s) (fun p _ =>
      ih ((s.erase p.1).erase p.2) (fun X => f X * φ p X))
    rw [sum_comm] at h
    refine h.trans (le_of_eq ?_)
    refine sum_congr rfl fun X _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    rw [step,mul_sum]
    exact sum_congr rfl fun p _ => by ring
end MomentCuts

/- Double counts on column subsets, and their integer rounding. -/
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y : Finset (Fin n)}

def bin : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, r+1 => (n+1) * bin n r / (r+1)

lemma bin_eq (n r : ℕ) : bin n r = Nat.choose n r := by
  induction r generalizing n with
  | zero => simp [bin]
  | succ r ih =>
    cases n with
    | zero => simp [bin]
    | succ n =>
      rw [bin,ih]
      exact (Nat.eq_div_of_mul_eq_left (Nat.succ_ne_zero _) (Nat.add_one_mul_choose_eq n r).symm).symm

def D (X Y : Finset (Fin n)) := (X \ Y).card

lemma Dinter (hx : X.card = w) : w - D X Y = (X ∩ Y).card := by
  have := card_sdiff_add_card_inter X Y
  unfold D; omega

lemma flip (hx : X.card = w) (hy : Y.card = w) : D X Y = D Y X := by
  have := card_sdiff_add_card_inter X Y
  have e := card_sdiff_add_card_inter Y X
  rw [inter_comm] at e
  unfold D; omega

lemma Dun (hx : X.card = w) (hy : Y.card = w) : (X ∪ Y).card = w + D X Y := by
  have := card_sdiff_add_card_inter X Y
  have e := card_union_add_card_inter X Y
  unfold D; omega

lemma Dbound (hC : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) (hne : X ≠ Y) :
    d ≤ 2 * D X Y ∧ D X Y ≤ w := by
  have hu := hC.2 X hx Y hy hne
  rw [card_union_of_disjoint (by rw [disjoint_left]; simp; tauto)] at hu
  change d ≤ D X Y + D Y X at hu
  rw [← flip (hC.1 X hx) (hC.1 Y hy)] at hu
  have := card_sdiff_add_card_inter X Y
  have := hC.1 X hx
  unfold D at *; omega

def h (n w k i : ℕ) := H k (w-i) i i (n-w-i)

lemma h_eq (k : ℕ) (hx : X.card = w) (hy : Y.card = w) :
    h n w k (D X Y) = E k univ X Y := by
  have a : J univ X Y true true = X ∩ Y := by ext; simp [J]
  have b : J univ X Y true false = X \ Y := by ext; simp [J]
  have c : J univ X Y false true = Y \ X := by ext; simp [J,and_comm]
  have z : J univ X Y false false = univ \ (X ∪ Y) := by ext; simp [J]
  rw [h,E,a,b,c,z,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    Dun hx hy,← Nat.sub_sub, Dinter hx]
  change H _ _ (D X Y) (D X Y) _ = H _ _ (D X Y) (D Y X) _
  rw [flip hx hy]

def ind (S X : Finset (Fin n)) : ℤ := if S ⊆ X then 1 else 0

def subs (n r : ℕ) := (univ : Finset (Fin n)).powersetCard r

lemma count_ind (X : Finset (Fin n)) (r : ℕ) :
    ∑ S ∈ subs n r, ind S X = ↑(bin X.card r) := by
  have ef : (subs n r).filter (· ⊆ X) = X.powersetCard r := by
    ext; simp [subs,and_comm]
  simp only [ind,sum_boole,ef,card_powersetCard,bin_eq]

lemma int_sq (q v : ℤ) : (2*q+1)*v - q*(q+1) ≤ v*v := by
  have : 0 ≤ (v-q)*(v-q-1) := by
    by_cases h : v ≤ q
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

def L (n w m r : ℕ) (q : ℤ) :=
  (2*q+1)*m*bin w r - q*(q+1)*bin n r

lemma cut (hC : IsCode n d w C) (r : ℕ) (q : ℤ) :
    L n w C.card r q ≤ ∑ X ∈ C, ∑ Y ∈ C, (bin (w - D X Y) r : ℤ) := by
  have p := sum_le_sum (s := subs n r) (fun S _ => int_sq q (∑ X ∈ C, ind S X))
  rw [sum_sub_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at p
  have e : ∑ X ∈ C, ∑ S ∈ subs n r, ind S X = C.card * (bin w r : ℤ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun X hx => by rw [count_ind,hC.1 X hx]
  rw [e,show (subs n r).card = bin n r by simp [subs,bin_eq]] at p
  refine le_trans (le_of_eq (by unfold L; ring)) (p.trans (le_of_eq ?_))
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y hy => ?_
  rw [Dinter (hC.1 X hx),← count_ind]
  refine sum_congr rfl fun S _ => ?_
  by_cases a : S ⊆ X <;> by_cases b : S ⊆ Y <;> simp [ind,subset_inter_iff,a,b]

end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

lemma pp (k j : ℕ) (s r : Finset (Fin n)) (f : Finset (Fin n) → ℤ) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, f X * f Y * E k s X Y * E j r X Y := by
  induction k generalizing s f with
  | zero => simp only [show ∀ X Y, E 0 s X Y = 1 from fun _ _ => rfl,mul_one]; exact pos j r f
  | succ k ih =>
    have h := sum_nonneg (s:=s ×ˢ s) (fun p _ =>
      ih ((s.erase p.1).erase p.2) (fun X => f X * φ p X))
    rw [sum_comm] at h
    refine h.trans (le_of_eq ?_)
    refine sum_congr rfl fun X _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    rw [step,mul_sum,sum_mul]
    exact sum_congr rfl fun p _ => by ring

def I (X Y : Finset (Fin n)) := (X ∩ Y).card
/- The binomial expansion of H: choose i of the k steps to decrement
b and c, leaving k-i decrements of a and z. Collect by parity of i,
keeping all arithmetic in Nat up to the final subtraction. -/
def hp1 (a z : ℕ) := a*z
def hp2 (a z : ℕ) := a*z * (a-1)*(z-1)
def hp3 (a z : ℕ) := a*z * (a-1)*(z-1) * (a-2)*(z-2)
def hp4 (a z : ℕ) := a*z * (a-1)*(z-1) * (a-2)*(z-2) * (a-3)*(z-3)
def hp5 (a z : ℕ) := a*z * (a-1)*(z-1) * (a-2)*(z-2) * (a-3)*(z-3) * (a-4)*(z-4)
def hp6 (a z : ℕ) := a*z * (a-1)*(z-1) * (a-2)*(z-2) * (a-3)*(z-3) * (a-4)*(z-4) * (a-5)*(z-5)
def hp7 (a z : ℕ) := a*z * (a-1)*(z-1) * (a-2)*(z-2) * (a-3)*(z-3) * (a-4)*(z-4) * (a-5)*(z-5) * (a-6)*(z-6)
def hp8 (a z : ℕ) := a*z * (a-1)*(z-1) * (a-2)*(z-2) * (a-3)*(z-3) * (a-4)*(z-4) * (a-5)*(z-5) * (a-6)*(z-6) * (a-7)*(z-7)

def Hf (k a b c z : ℕ) : ℤ := match k with
  | 0 => 1
  | 1 => Int.subNatNat (2 * hp1 a z) (2 * hp1 b c)
  | 2 => Int.subNatNat (4 * hp2 a z + 4 * hp2 b c) (8 * hp1 a z * hp1 b c)
  | 3 => Int.subNatNat (8 * hp3 a z + 24 * hp1 a z * hp2 b c) (24 * hp2 a z * hp1 b c + 8 * hp3 b c)
  | 4 => Int.subNatNat (16 * hp4 a z + 96 * hp2 a z * hp2 b c + 16 * hp4 b c) (64 * hp3 a z * hp1 b c + 64 * hp1 a z * hp3 b c)
  | 5 => Int.subNatNat (32 * hp5 a z + 320 * hp3 a z * hp2 b c + 160 * hp1 a z * hp4 b c) (160 * hp4 a z * hp1 b c + 320 * hp2 a z * hp3 b c + 32 * hp5 b c)
  | 6 => Int.subNatNat (64 * hp6 a z + 960 * hp4 a z * hp2 b c + 960 * hp2 a z * hp4 b c + 64 * hp6 b c) (384 * hp5 a z * hp1 b c + 1280 * hp3 a z * hp3 b c + 384 * hp1 a z * hp5 b c)
  | 7 => Int.subNatNat (128 * hp7 a z + 2688 * hp5 a z * hp2 b c + 4480 * hp3 a z * hp4 b c + 896 * hp1 a z * hp6 b c) (896 * hp6 a z * hp1 b c + 4480 * hp4 a z * hp3 b c + 2688 * hp2 a z * hp5 b c + 128 * hp7 b c)
  | 8 => Int.subNatNat (256 * hp8 a z + 7168 * hp6 a z * hp2 b c + 17920 * hp4 a z * hp4 b c + 7168 * hp2 a z * hp6 b c + 256 * hp8 b c) (2048 * hp7 a z * hp1 b c + 14336 * hp5 a z * hp3 b c + 14336 * hp3 a z * hp5 b c + 2048 * hp1 a z * hp7 b c)
  | _ => H k a b c z

set_option maxHeartbeats 6000000 in
lemma Hf_eq (k a b c z : ℕ) : Hf k a b c z = H k a b c z := by
  induction k generalizing a b c z with
  | zero => rfl
  | succ k ih =>
    rw [H, ← ih, ← ih]
    match k with
    | 0 =>
      simp only [Hf, Int.subNatNat_eq_coe, hp1, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | 1 =>
      simp only [Hf, Int.subNatNat_eq_coe, hp1, hp2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | 2 =>
      simp only [Hf, Int.subNatNat_eq_coe, hp1, hp2, hp3, Nat.sub_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | 3 =>
      simp only [Hf, Int.subNatNat_eq_coe, hp1, hp2, hp3, hp4, Nat.sub_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | 4 =>
      simp only [Hf, Int.subNatNat_eq_coe, hp1, hp2, hp3, hp4, hp5, Nat.sub_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | 5 =>
      simp only [Hf, Int.subNatNat_eq_coe, hp1, hp2, hp3, hp4, hp5, hp6, Nat.sub_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | 6 =>
      simp only [Hf, Int.subNatNat_eq_coe, hp1, hp2, hp3, hp4, hp5, hp6, hp7, Nat.sub_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | 7 =>
      simp only [Hf, Int.subNatNat_eq_coe, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, Nat.sub_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | _+8 => rw [ih, ih]; rfl


def normN (n : ℕ) (f : ℕ → ℤ) : ℤ := match n with
  | 0 => f 0
  | x+1 => f (x+1)
lemma normN_eq (n : ℕ) (f : ℕ → ℤ) : normN n f = f n := by cases n <;> rfl

def mul0 (a b c : ℤ) := if a = 0 then 0 else a * b * c
lemma mul0_eq (a b c : ℤ) : mul0 a b c = a * b * c := by unfold mul0; split_ifs with h; simp [h]; rfl

def evalH (m k a b t : ℕ) := normN t fun t => Hf k t (a-t) (b-t) (m+t-a-b)

lemma compute (s X Y : Finset (Fin n)) (k : ℕ) :
    E k s X Y = evalH s.card k (I s X) (I s Y) (I s (X ∩ Y)) ∧
    I s (X ∩ Y) ≤ I s X ∧ I s (X ∩ Y) ≤ I s Y ∧
    I s X + I s Y ≤ s.card + I s (X ∩ Y) := by
  have e : s ∩ (X ∩ Y) = (s ∩ X) ∩ (s ∩ Y) := by ext; simp; tauto
  have a : J s X Y true true = s ∩ (X ∩ Y) := by ext; simp [J]
  have b : J s X Y true false = (s ∩ X) \ (s ∩ Y) := by ext; simp [J]; tauto
  have c : J s X Y false true = (s ∩ Y) \ (s ∩ X) := by ext; simp [J]; tauto
  have z : J s X Y false false = s \ ((s ∩ X) ∪ (s ∩ Y)) := by ext; simp [J]; tauto
  have h := card_sdiff_add_card_inter (s ∩ X) (s ∩ Y)
  have g := card_sdiff_add_card_inter (s ∩ Y) (s ∩ X)
  rw [inter_comm (s ∩ Y) (s ∩ X)] at g
  have f := card_union_add_card_inter (s ∩ X) (s ∩ Y)
  have u : (s ∩ X) ∪ (s ∩ Y) ⊆ s := union_subset inter_subset_left inter_subset_left
  have := card_le_card u
  simp only [E,evalH,normN_eq,Hf_eq,I,a,b,c,z,e,card_sdiff_of_subset u]
  refine ⟨?_, by omega, by omega, by omega⟩
  congr 1 <;> omega

lemma diff (s X : Finset (Fin n)) : I (univ \ s) X = X.card - I s X := by
  have a : (univ \ s) ∩ X = X \ s := by ext; simp [and_comm]
  have h := card_sdiff_add_card_inter X s
  rw [inter_comm] at h
  unfold I; rw [a]; omega

def valid (n w a b c t : ℕ) : Prop :=
  t ≤ min a (min b c) ∧ a+b ≤ w+t ∧ b+c ≤ w+t ∧ c+a ≤ w+t ∧ 3*w+t ≤ n+a+b+c

lemma region (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    valid n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) := by
  obtain ⟨_,p,q,r⟩ := compute Z X Y 0
  obtain ⟨_,h,g,f⟩ := compute (univ \ Z) X Y 0
  simp only [diff,card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin,hx,hy,hz] at h g f
  have t : I Z (X ∩ Y) ≤ (X ∩ Y).card := card_le_card inter_subset_right
  have l := card_le_univ Z
  rw [Fintype.card_fin] at l
  unfold valid; change _ ≤ min _ (min _ (X ∩ Y).card) ∧ _
  unfold I at *; omega

lemma evalpp (k j : ℕ) (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    E k Z X Y * E j (univ \ Z) X Y =
      evalH w k (I Z X) (I Z Y) (I Z (X ∩ Y)) *
      evalH (n-w) j (w-I Z X) (w-I Z Y) (I X Y-I Z (X ∩ Y)) := by
  rw [(compute Z X Y k).1, (compute (univ \ Z) X Y j).1,
    card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin,hz,diff,diff,diff,hx,hy]; rfl
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def lp (n w a : ℕ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (k,v)::rs => (v:ℤ)*h n w k (w-a) + lp n w a rs

lemma dist (hx : X.card = w) : w-I X Y = D X Y := by
  have := card_sdiff_add_card_inter X Y
  unfold D I; omega

lemma lp_nn (hc : IsCode n d w C) (rs : List (ℕ × ℕ)) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, lp n w (I X Y) rs := by
  induction rs with
  | nil => simp [lp]
  | cons kv rs ih =>
    obtain ⟨k,v⟩ := kv
    simp only [lp,sum_add_distrib,← mul_sum]
    refine add_nonneg (mul_nonneg (Int.natCast_nonneg v) ?_) ih
    refine le_trans (pos k univ (C:=C) (fun _ => 1)) (le_of_eq ?_)
    exact sum_congr rfl fun X hx => sum_congr rfl fun Y hy => by
      rw [dist (hc.1 X hx),h_eq k (hc.1 X hx) (hc.1 Y hy),one_mul,one_mul]

lemma split_sum (A B : Finset (Fin n)) (dis : Disjoint A B) (t : ℕ)
    (F : Finset (Fin n) → ℤ) :
    ∑ S ∈ (A ∪ B).powersetCard t, F S =
    ∑ j ∈ range (t+1), ∑ U ∈ A.powersetCard j, ∑ V ∈ B.powersetCard (t-j), F (U ∪ V) := by
  have split (S : Finset (Fin n)) (h : S ⊆ A ∪ B) : (S ∩ A) ∪ (S ∩ B) = S := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨by tauto, fun hx => (mem_union.mp (h hx)).elim (fun l => .inl ⟨hx,l⟩) (fun r => .inr ⟨hx,r⟩)⟩
  simp_rw [← sum_product']
  rw [sum_sigma']
  refine sum_bij' (fun S _ => ⟨(S ∩ A).card, S ∩ A, S ∩ B⟩)
    (fun p _ => p.2.1 ∪ p.2.2) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    obtain ⟨h,rfl⟩ := mem_powersetCard.mp hs
    have hd : Disjoint (S ∩ A) (S ∩ B) := dis.mono inter_subset_right inter_subset_right
    have hc := card_union_of_disjoint hd
    rw [split S h] at hc
    simp only [mem_sigma,mem_range,mem_product,mem_powersetCard]
    exact ⟨by omega,⟨inter_subset_right,trivial⟩,⟨inter_subset_right,by omega⟩⟩
  · rintro ⟨j,U,V⟩ hp
    simp only [mem_sigma,mem_range,mem_product,mem_powersetCard] at hp
    obtain ⟨hj,⟨hu,hcu⟩,hv,hcv⟩ := hp
    exact mem_powersetCard.mpr ⟨union_subset_union hu hv,by rw [card_union_of_disjoint (dis.mono hu hv),hcu,hcv];omega⟩
  · intro S hs
    exact split S (mem_powersetCard.mp hs).1
  · rintro ⟨j,U,V⟩ hp
    simp only [mem_sigma,mem_range,mem_product,mem_powersetCard] at hp
    obtain ⟨hj,⟨hu,hcu⟩,hv,hcv⟩ := hp
    have e : (U ∪ V) ∩ A = U := by
      rw [union_inter_distrib_right,inter_eq_left.mpr hu,disjoint_iff_inter_eq_empty.mp (dis.symm.mono_left hv),union_empty]
    have e' : (U ∪ V) ∩ B = V := by
      rw [union_inter_distrib_right,inter_eq_left.mpr hv,disjoint_iff_inter_eq_empty.mp (dis.mono_left hu),empty_union]
    simp only [e,e',hcu]
  · intro S hs
    rw [split S (mem_powersetCard.mp hs).1]

def sigma (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | k+1 => sigma f k + f (k+1)

lemma sigma_eq (t : ℕ) (f : ℕ → ℤ) : sigma f t = ∑ j ∈ range (t+1), f j := by
  induction t with
  | zero => simp [sigma]
  | succ t ih => rw [sigma,ih,sum_range_succ _ (t+1)]

def oneSum (a b t : ℕ) (f : ℕ → ℤ) :=
  sigma (fun j => bin a j * bin b (t-j) * f j) t

lemma oneSum_eq (A X : Finset (Fin n)) (t : ℕ) (f : ℕ → ℤ) :
    ∑ S ∈ A.powersetCard t, f (S ∩ X).card =
    oneSum (A ∩ X).card (A \ X).card t f := by
  have e : A ∩ X ∪ (A \ X) = A := by ext; simp
  have d : Disjoint (A ∩ X) (A \ X) := by rw [disjoint_left]; simp; tauto
  have h := split_sum _ _ d t (fun S => f (S ∩ X).card)
  rw [e] at h
  rw [h,oneSum,sigma_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [bin_eq,bin_eq,← card_powersetCard,← card_powersetCard,← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const,sum_product]
  refine sum_congr rfl fun U hu => sum_congr rfl fun V hv => ?_
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  have v := (mem_powersetCard.mp hv).1
  have hd : Disjoint V X := by
    exact Disjoint.mono_left v (by rw [disjoint_left];simp)
  rw [union_inter_distrib_right,inter_eq_left.mpr (u.trans inter_subset_right),
    disjoint_iff_inter_eq_empty.mp hd,union_empty,cu]

structure Sym where
  t : ℕ
  f : ℕ → ℤ
  q : ℤ

def g1 (s : Sym) (n w : ℕ) := oneSum w (n-w) s.t s.f

def g2 (s : Sym) (n w i : ℕ) :=
  sigma (fun j => oneSum (w-i) i j (fun a =>
    oneSum i (n-w-i) (s.t-j) (fun b => s.f j * s.f (a+b)))) s.t

def gl (s : Sym) (n w m : ℕ) :=
  (2*s.q+1)*m*g1 s n w - s.q*(s.q+1)*bin n s.t

lemma g1_eq (s : Sym) (hx : X.card = w) :
    ∑ S ∈ subs n s.t, s.f (S ∩ X).card = g1 s n w := by
  rw [subs,oneSum_eq,univ_inter,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hx,g1]

lemma g2_eq (s : Sym) (hx : X.card = w) (hy : Y.card = w) :
    ∑ S ∈ subs n s.t, s.f (S ∩ X).card * s.f (S ∩ Y).card = g2 s n w (D X Y) := by
  have d : Disjoint X (univ \ X) := disjoint_left.mpr (by simp)
  have h := split_sum _ _ d s.t (fun S => s.f (S ∩ X).card * s.f (S ∩ Y).card)
  have e : X ∪ (univ \ X) = univ := by ext;simp
  rw [e] at h
  rw [subs,h,g2,sigma_eq]
  have h1 : ((univ \ X) ∩ Y).card = D X Y := by
    rw [show (univ \ X) ∩ Y = Y \ X by ext; simp [and_comm],flip hx hy]; rfl
  have h2 : ((univ \ X) \ Y).card = n-w-D X Y := by
    rw [show (univ \ X) \ Y = univ \ (X ∪ Y) by ext; simp,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,Dun hx hy,← Nat.sub_sub]
  refine sum_congr rfl fun j _ => ?_
  have h3 := oneSum_eq X Y j (fun a =>
    oneSum (D X Y) (n-w-D X Y) (s.t-j) (fun b => s.f j * s.f (a+b)))
  rw [← Dinter hx] at h3
  refine Eq.trans ?_ h3
  refine sum_congr rfl fun U hu => ?_
  have h4 := oneSum_eq (univ \ X) Y (s.t-j) (fun b => s.f j * s.f ((U ∩ Y).card+b))
  rw [h1,h2] at h4
  refine Eq.trans ?_ h4
  refine sum_congr rfl fun V hv => ?_
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  have v := (mem_powersetCard.mp hv).1
  rw [union_inter_distrib_right,inter_eq_left.mpr u,
    disjoint_iff_inter_eq_empty.mp (d.symm.mono_left v),union_empty,cu,
    union_inter_distrib_right,card_union_of_disjoint
      ((d.mono u v).mono inter_subset_left inter_subset_left)]

lemma sym_cut (hC : IsCode n d w C) (s : Sym) :
    gl s n w C.card ≤ ∑ X ∈ C, ∑ Y ∈ C, g2 s n w (D X Y) := by
  have p := sum_le_sum (s := subs n s.t) (fun S _ => int_sq s.q (∑ X ∈ C, s.f (S ∩ X).card))
  rw [sum_sub_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at p
  have e : ∑ X ∈ C, ∑ S ∈ subs n s.t, s.f (S ∩ X).card = C.card * g1 s n w := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun X hx => g1_eq s (hC.1 X hx)
  rw [e,show (subs n s.t).card = bin n s.t by simp [subs,bin_eq]] at p
  refine le_trans (le_of_eq (by unfold gl; ring)) (p.trans (le_of_eq ?_))
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun Y hy => g2_eq s (hC.1 X hx) (hC.1 Y hy)
lemma diag (hx : X.card = w) (hy : Y.card = w) : I X Y = w ↔ X = Y := by
  constructor
  · intro e
    have h : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by change _ ≤ I X Y; omega)
    have g : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by change _ ≤ I X Y; omega)
    exact h.symm.trans g
  · rintro rfl; simp [I,hx]

structure Pair where
  K : ℤ
  rs : List (ℕ × ℕ)
  scores : List (ℕ × Sym)

def sy (n w m a : ℕ) : List (ℕ × Sym) → ℤ
  | [] => 0
  | (b,s)::r => b*((m:ℤ)*g2 s n w (w-a) - if a=w then gl s n w m else 0) + sy n w m a r

lemma ds (hc : IsCode n d w C) (b : ℤ) :
    ∑ X ∈ C, ∑ Y ∈ C, (if I X Y = w then b else 0) = C.card * b := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun X hx => ?_
  calc
    _ = ∑ Y ∈ C, (if X = Y then b else 0) :=
      sum_congr rfl fun Y hy => by simp only [diag (hc.1 X hx) (hc.1 Y hy)]
    _ = _ := by simp [hx]

lemma sy_nn (hc : IsCode n d w C) (r : List (ℕ × Sym)) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, sy n w C.card (I X Y) r := by
  induction r with
  | nil => simp [sy]
  | cons bs r ih =>
    obtain ⟨b,s⟩ := bs
    simp only [sy,sum_add_distrib,←mul_sum,sum_sub_distrib]
    rw [ds hc]
    refine add_nonneg (mul_nonneg (Int.natCast_nonneg b) (sub_nonneg.mpr ?_)) ih
    refine mul_le_mul_of_nonneg_left (le_trans (sym_cut hc s) (le_of_eq ?_)) (Int.natCast_nonneg _)
    exact sum_congr rfl fun X hx => sum_congr rfl fun Y hy => by rw [dist (hc.1 X hx)]

def val (n w m : ℕ) (p : Pair) (a : ℕ) : ℤ :=
  p.K + lp n w a p.rs + sy n w m a p.scores - if a = w then p.K*m-1 else 0

lemma pair_pos (hc : IsCode n d w C) (hne : 0 < C.card) (p : Pair) :
    0 < ∑ X ∈ C, ∑ Y ∈ C, val n w C.card p (I X Y) := by
  simp only [val,sum_sub_distrib,sum_add_distrib]
  rw [ds hc]
  simp only [sum_const,nsmul_eq_mul]
  have h : (0:ℤ) < C.card := by omega
  linarith only [h, sy_nn hc p.scores,lp_nn hc p.rs]
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

abbrev Vec := List ℤ
def atV : Vec → ℕ → ℤ
  | [], _ => 0
  | v::_,0 => v
  | _::vs,k+1 => atV vs k

def gram (a b : ℕ) : List Vec → ℤ
  | [] => 0
  | v::vs => atV v a * atV v b + gram a b vs

abbrev Blocks := List (ℕ × ℕ × List Vec)

def tri (n w a b c t : ℕ) : Blocks → ℤ
  | [] => 0
  | (k,j,vs)::bs => mul0 (gram a b vs) (evalH w k a b t) (evalH (n-w) j (w-a) (w-b) (c-t)) +
                    tri n w a b c t bs

lemma Hflip (k a b c z : ℕ) : H k a b c z = H k a c b z := by
  induction k generalizing a b c z with
  | zero => rfl
  | succ k ih => rw [H,H,ih (a-1) b c,ih a (b-1) (c-1)]; ring

lemma tri_sw (n w a b c t : ℕ) (B : Blocks) : tri n w a b c t B = tri n w b a c t B := by
  have eg (vs : List Vec) : gram a b vs = gram b a vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => rw [gram,gram,ih,mul_comm]
  have ef (m k a b u : ℕ) : evalH m k a b u = evalH m k b a u := by
    unfold evalH; simp only [normN_eq,Hf_eq]; rw [Hflip,show m+u-a-b=m+u-b-a by omega]
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨k,j,vs⟩ := z
    rw [tri,tri,ih,eg,ef w,ef (n-w) j (w-a) (w-b)]

lemma gram_nn (hc : IsCode n d w C) (hz : Z ∈ C) (k j : ℕ) (vs : List Vec) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, gram (I Z X) (I Z Y) vs *
      evalH w k (I Z X) (I Z Y) (I Z (X ∩ Y)) *
      evalH (n-w) j (w-I Z X) (w-I Z Y) (I X Y-I Z (X ∩ Y)) := by
  induction vs with
  | nil => simp [gram]
  | cons v vs ih =>
    simp only [gram,add_mul,sum_add_distrib]
    refine add_nonneg (le_trans (pp k j Z (univ \ Z) (C:=C) (fun X => atV v (I Z X))) (le_of_eq ?_)) ih
    refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
    rw [mul_assoc _ (E ..), evalpp k j (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy),← mul_assoc]

lemma tri_nn (hc : IsCode n d w C) (hz : Z ∈ C) (B : Blocks) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, tri n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) B := by
  induction B with
  | nil => simp [tri]
  | cons z B ih =>
    obtain ⟨k,j,vs⟩ := z
    simp only [tri,mul0_eq,sum_add_distrib]
    exact add_nonneg (gram_nn hc hz k j vs) ih
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y : Finset (Fin n)}

def roll (a t : ℕ) (f : ℕ → ℤ) :=
  sigma (fun j => if j ≤ a then bin a j * f j else 0) t

lemma roll_eq (A : Finset (Fin n)) (t : ℕ) (f : ℕ → ℤ) :
    roll A.card t f = ∑ j ∈ range (t+1), ∑ _ ∈ A.powersetCard j, f j := by
  rw [roll,sigma_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,bin_eq]
  split
  · rfl
  · rename_i h; simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

def four (a b c z t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  roll a t fun j => roll b (t-j) fun k => oneSum c z (t-j-k) fun l => f j k l (t-j-k-l)

lemma four_eq (A B C Z : Finset (Fin n))
    (da : Disjoint A (B ∪ (C ∪ Z))) (db : Disjoint B (C ∪ Z)) (dc : Disjoint C Z)
    (t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ T ∈ (A ∪ (B ∪ (C ∪ Z))).powersetCard t,
      f (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ Z).card =
    four A.card B.card C.card Z.card t f := by
  have ab : Disjoint A B := da.mono_right subset_union_left
  have ac : Disjoint A C := da.mono_right (subset_union_left.trans subset_union_right)
  have az : Disjoint A Z := da.mono_right (subset_union_right.trans subset_union_right)
  have bc : Disjoint B C := db.mono_right subset_union_left
  have bz : Disjoint B Z := db.mono_right subset_union_right
  rw [split_sum _ _ da,four,roll_eq]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun U hu => ?_))
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  rw [split_sum _ _ db,roll_eq]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun V hv => ?_))
  obtain ⟨v,cv⟩ := mem_powersetCard.mp hv
  rw [split_sum _ _ dc,oneSum,sigma_eq]
  refine sum_congr rfl fun l _ => ?_
  rw [bin_eq,bin_eq,← card_powersetCard,← card_powersetCard,← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const,sum_product]
  refine sum_congr rfl (fun W hw => sum_congr rfl (fun P hp => ?_))
  obtain ⟨x,cw⟩ := mem_powersetCard.mp hw
  obtain ⟨y,cp⟩ := mem_powersetCard.mp hp
  simp only [union_inter_distrib_right,inter_eq_left.mpr u,inter_eq_left.mpr v,
    inter_eq_left.mpr x,inter_eq_left.mpr y,
    disjoint_iff_inter_eq_empty.mp (ab.mono_left u),disjoint_iff_inter_eq_empty.mp (ac.mono_left u),
    disjoint_iff_inter_eq_empty.mp (az.mono_left u),disjoint_iff_inter_eq_empty.mp (ab.symm.mono_left v),
    disjoint_iff_inter_eq_empty.mp (bc.mono_left v),disjoint_iff_inter_eq_empty.mp (bz.mono_left v),
    disjoint_iff_inter_eq_empty.mp (ac.symm.mono_left x),disjoint_iff_inter_eq_empty.mp (bc.symm.mono_left x),
    disjoint_iff_inter_eq_empty.mp (dc.mono_left x),disjoint_iff_inter_eq_empty.mp (az.symm.mono_left y),
    disjoint_iff_inter_eq_empty.mp (bz.symm.mono_left y),disjoint_iff_inter_eq_empty.mp (dc.symm.mono_left y),
    union_empty,empty_union,cu,cv,cw,cp]

lemma four_on (A B C Z R : Finset (Fin n))
    (da : Disjoint A (B ∪ (C ∪ Z))) (db : Disjoint B (C ∪ Z)) (dc : Disjoint C Z)
    (cover : A ∪ (B ∪ (C ∪ Z)) = univ)
    (t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ T ∈ R.powersetCard t, f (T ∩ A).card (T ∩ B).card (T ∩ C).card (T ∩ Z).card =
    four (R ∩ A).card (R ∩ B).card (R ∩ C).card (R ∩ Z).card t f := by
  have h := four_eq (R ∩ A) (R ∩ B) (R ∩ C) (R ∩ Z)
    (da.mono inter_subset_right (union_subset_union inter_subset_right (union_subset_union inter_subset_right inter_subset_right)))
    (db.mono inter_subset_right (union_subset_union inter_subset_right inter_subset_right))
    (dc.mono inter_subset_right inter_subset_right) t f
  rw [← inter_union_distrib_left,← inter_union_distrib_left,← inter_union_distrib_left,cover,inter_univ] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun T ht => ?_
  simp only [← inter_assoc,inter_eq_left.mpr (mem_powersetCard.mp ht).1]
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

private def lim (a b k : ℕ) : ℤ :=
  let q : ℤ := ↑(k*b/a)
  ((k:ℤ)-2*q-1)*k*b + a*q*(q+1)

private def bit (u : Fin n) (X : Finset (Fin n)) : ℤ := if u ∈ X then 1 else 0
private lemma sum_bit (P X : Finset (Fin n)) : ∑ u ∈ P, bit u X = (I P X : ℤ) := by
  simp [bit,I]

lemma lim_bound (P : Finset (Fin n)) {b : ℕ} (h : ∀ X ∈ C, I P X = b) :
    ∑ X ∈ C, ∑ Y ∈ C, (I P (X \ Y) : ℤ) ≤ lim P.card b C.card := by
  let f (u : Fin n) := ∑ X ∈ C, bit u X
  have m : ∑ u ∈ P, f u = (C.card:ℤ)*b := by
    unfold f
    rw [sum_comm,sum_congr rfl (fun X hx => (sum_bit P X).trans (congrArg Nat.cast (h X hx)))]
    simp
  let q : ℤ := ↑(C.card*b/P.card)
  have lt (u : Fin n) (_ : u ∈ P) :
      (∑ X ∈ C, ∑ Y ∈ C, bit u (X \ Y)) ≤ ((C.card:ℤ)-2*q-1)*f u + q*(q+1) := by
    have E (X Y) : bit u (X \ Y) = bit u X * (1-bit u Y) := by
      by_cases a : u ∈ X <;> by_cases b : u ∈ Y <;> simp [bit,a,b]
    simp only [E,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    change f u * (C.card-f u) ≤ _
    linarith [int_sq q (f u)]
  simp_rw [← sum_bit]
  have k := sum_le_sum lt
  rw [sum_comm,sum_add_distrib,← mul_sum,m,sum_const,nsmul_eq_mul] at k
  rw [sum_congr rfl (fun X _ => sum_comm (s:=C) (t:=P) (f:=fun Y u => bit u (X \ Y)))]
  unfold lim; dsimp only
  simp only [mul_assoc] at k ⊢
  exact k

lemma peak (P : Finset (Fin n)) {b : ℕ} (h : ∀ X ∈ C, I P X = b)
    (hs : P.card ≠ 0) (v : Bool) :
    ∃ u ∈ P, P.card * (C.filter fun X => decide (u ∈ X) = v).card ≥ C.card*(if v then b else P.card-b) := by
  let g (u : Fin n) (X : Finset (Fin n)) : ℕ := if decide (u ∈ X) = v then 1 else 0
  have r (X) (hx : X ∈ C) : ∑ u ∈ P, g u X = (if v then b else P.card-b) := by
    have := h X hx
    cases v
    · have e : {u ∈ P | u ∉ X} = P \ X := by ext; simp
      unfold I at this
      unfold g;rw [← sum_filter];simp only [decide_eq_false_iff_not,e,sum_const,nsmul_eq_mul,mul_one,Bool.false_eq_true,↓reduceIte];simp;have := card_sdiff_add_card_inter P X; omega
    · simp [g,← this,I]
  let S u := C.filter fun X => decide (u ∈ X) = v
  obtain ⟨u,hu,lt⟩ := exists_max_image P (fun u => (S u).card) (card_pos.mp (by omega))
  refine ⟨u,hu,?_⟩
  calc _ = ∑ X ∈ C, ∑ u ∈ P, g u X := by rw [sum_congr rfl r];simp
       _ = ∑ u ∈ P, (S u).card := by rw [sum_comm];simp [S,g]
       _ ≤ ∑ _ ∈ P, (S u).card := sum_le_sum lt
       _ = _ := by simp [S]

abbrev Ix := Fin 4
abbrev Counts := Ix → ℕ
abbrev Route := List (Ix × Bool × ℕ)
def chk (d : ℕ) : Route → Counts → Counts → ℕ → Bool
 | [], a, b, k =>
   decide (lim (a 0) (b 0) k + lim (a 1) (b 1) k + (lim (a 2) (b 2) k + lim (a 3) (b 3) k) <
       (((d/2:ℕ):ℤ)*k)*(k-1))
 | (j,v,l)::t, a, b, k =>
   decide (a j ≠ 0 ∧ a j * (l-1) < k * (if v then b j else a j-b j)) &&
   chk d t (fun i => if i=j then a i - 1 else a i)
            (fun i => if i=j ∧ v then b i - 1 else b i) l

lemma plot {P : Ix → Finset (Fin n)} {b : Counts} (hC : IsCode n d w C)
  (h : ∀ i, ∀ X ∈ C, I (P i) X = b i)
  (hh : ∀ X ∈ C, ∀ Y ∈ C, D X Y ≤ ∑ i, I (P i) (X \ Y)) :
  (((d/2:ℕ):ℤ)*C.card)*(C.card-1) ≤ ∑ i, lim (P i).card (b i) C.card := by
  have e (X) (hx : X ∈ C) (Y) (hy : Y ∈ C) :
      (if Y=X then (0:ℤ) else ↑(d/2:ℕ)) ≤ ∑ i, (I (P i) (X \ Y) : ℤ) := by
    have := hh X hx Y hy
    rw [← Nat.cast_sum]; split
    · omega
    · have := (Dbound hC hx hy (Ne.symm (by assumption))).1
      omega
  have f (X) (hx : X ∈ C) :
    ↑(d/2:ℕ)*((C.card:ℤ)-1) ≤ ∑ Y ∈ C, ∑ i, (I (P i) (X \ Y) : ℤ) := by
    have lt := sum_le_sum (e X hx)
    have ee (Y : Finset (Fin n)) : (if Y=X then (0:ℤ) else ↑(d/2:ℕ)) =
        ↑(d/2:ℕ) - if Y=X then (↑(d/2:ℕ):ℤ) else 0 := by split_ifs <;> simp
    simp_rw [ee] at lt
    simp only [sum_sub_distrib,hx,sum_ite_eq',↓reduceIte,sum_const,nsmul_eq_mul] at lt
    linarith
  have le := sum_le_sum (s:=univ) (fun i _ => lim_bound (P i) (h i))
  rw [sum_comm] at le
  refine le_trans ?_ le
  have s := sum_le_sum f
  rw [sum_const,nsmul_eq_mul] at s
  rw [sum_congr rfl (fun X _ => sum_comm (s:=C) (t:=univ) (f:= fun Y i => (I (P i) (X \ Y):ℤ)))] at s
  linarith
lemma subcode {A : Finset (Finset (Fin n))} (hC : IsCode n d w C) (s : A ⊆ C) : IsCode n d w A :=
  ⟨fun X hx => hC.1 X (s hx), fun X hx Y hy => hC.2 X (s hx) Y (s hy)⟩

lemma checked {P : Ix → Finset (Fin n)} {b : Counts} (hC : IsCode n d w C)
  (h : ∀ i, ∀ X ∈ C, I (P i) X = b i)
  (hh : ∀ X ∈ C, ∀ Y ∈ C, D X Y ≤ ∑ i, I (P i) (X \ Y))
  {k} {t : Route} (ok : chk d t (fun i => (P i).card) b k = true) : C.card < k := by
  induction t generalizing P b k C with
  | nil =>
    by_contra! bad
    obtain ⟨A,s,a⟩ := exists_subset_card_eq bad
    have lt := plot (subcode hC s) (fun i X hx => h i X (s hx)) (fun X hx Y hy => hh X (s hx) Y (s hy))
    simp only [Fin.sum_univ_four,Ix,a,add_assoc] at lt
    simp only [chk,decide_eq_true_eq,add_assoc] at ok
    linarith
  | cons jvl t ih =>
    obtain ⟨j,v,l⟩ := jvl
    simp only [chk,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨u,hu,lt⟩ := peak (P j) (h j) ok.1.1 v
    let A := C.filter fun X => decide (u ∈ X) = v
    have s : A ⊆ C := filter_subset _ _
    have g (X) (hx : X ∈ A) : decide (u ∈ X) = v := (mem_filter.mp hx).2
    let Q (i : Ix) := if i=j then (P j).erase u else P i
    have hQ (i) (X) (hx : X ∈ A) : I (Q i) X = if i=j ∧ v then b i-1 else b i := by
      by_cases e : i=j
      · subst i; simp only [Q,ite_true,true_and,← h j X (s hx),I]
        rw [erase_inter]
        by_cases f : u ∈ X
        · simp [← g X hx,f,card_erase_of_mem (mem_inter.mpr ⟨hu,f⟩)]
        · simp [← g X hx,f]
      · simp [Q,e,h i X (s hx)]
    have hhQ (X) (hx : X ∈ A) (Y) (hy : Y ∈ A) : D X Y ≤ ∑ i, I (Q i) (X \ Y) := by
      refine (hh X (s hx) Y (s hy)).trans (sum_le_sum fun i _ => ?_)
      by_cases e : i=j
      · subst i
        have f : u ∉ X \ Y := by simp [show u ∈ X ↔ u ∈ Y by simpa using (g X hx).trans (g Y hy).symm]
        simp [Q,I,erase_inter,erase_eq_of_notMem (show u ∉ P j ∩ (X \ Y) by simp [f])]
      · simp [Q,e]
    have f : (fun i => (Q i).card) = (fun i => if i=j then (P i).card-1 else (P i).card) := by
      funext i
      by_cases e : i=j <;> simp [Q,e,card_erase_of_mem hu]
    have z := ih (subcode hC s) hQ hhQ (k:=l) (by rw [f]; exact ok.2)
    by_contra! le
    have a := (ok.1.2.trans_le (Nat.mul_le_mul_right _ le)).trans_le lt
    exact not_lt_of_ge (Nat.mul_le_mul_left (P j).card (show A.card ≤ l-1 by omega)) a

def quad (a b c d : ℕ) : Counts := ![a,b,c,d]
def part4 (X Y : Finset (Fin n)) : Ix → Finset (Fin n) := ![X ∩ Y,X \ Y,Y \ X,univ \ (X ∪ Y)]
lemma part4_val (X Y Z : Finset (Fin n)) :
    (fun i => I (part4 X Y i) Z) =
    quad (I (X ∩ Y) Z) (I X Z-I (X ∩ Y) Z) (I Y Z-I (X ∩ Y) Z)
      (Z.card + I (X ∩ Y) Z - I X Z - I Y Z) := by
  have e : (X \ Y) ∩ Z = (X ∩ Z) \ (X ∩ Y ∩ Z) := by ext; simp; tauto
  have f : (Y \ X) ∩ Z = (Y ∩ Z) \ (X ∩ Y ∩ Z) := by ext; simp; tauto
  have g : (univ \ (X ∪ Y)) ∩ Z = Z \ ((X ∩ Z) ∪ (Y ∩ Z)) := by ext; simp; tauto
  have l : X ∩ Z ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by ext; simp
  have h := card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  rw [l] at h
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) i
  · rfl
  · change ((X \ Y) ∩ Z).card = (X ∩ Z).card - (X ∩ Y ∩ Z).card;rw [e];exact card_sdiff_of_subset (by intro i; simp;tauto)
  · change ((Y \ X) ∩ Z).card = (Y ∩ Z).card - (X ∩ Y ∩ Z).card;rw [f];exact card_sdiff_of_subset (by intro i; simp)
  · change ((univ \ (X ∪ Y)) ∩ Z).card = Z.card + (X ∩ Y ∩ Z).card - (X ∩ Z).card - (Y ∩ Z).card
    rw [g,card_sdiff_of_subset (by intro i;simp;tauto)];omega

lemma part4_exact (X Y Z : Finset (Fin n)) :
    Z.card = ∑ i, I (part4 X Y i) Z := by
  rw [part4_val, Fin.sum_univ_four]
  have l : X ∩ Z ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by ext; simp
  have h := card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  rw [l] at h
  have f := card_le_card (show X ∩ Z ∪ Y ∩ Z ⊆ Z by intro i;simp;tauto)
  have a := card_le_card (show X ∩ Y ∩ Z ⊆ X ∩ Z by intro i;simp;tauto)
  have b := card_le_card (show X ∩ Y ∩ Z ⊆ Y ∩ Z by intro i;simp)
  simp [quad,I,← inter_assoc];omega

abbrev Map4 := Ix → Ix
def regroup (q : Map4) (a : Counts) : Counts := fun i =>
  (if q 0=i then a 0 else 0) + (if q 1=i then a 1 else 0) +
  (if q 2=i then a 2 else 0) + (if q 3=i then a 3 else 0)
def bucket (X Y : Finset (Fin n)) (u : Fin n) : Ix :=
  if u ∈ X then (if u ∈ Y then 0 else 1) else (if u ∈ Y then 2 else 3)
def parts (X Y : Finset (Fin n)) (q : Map4) (i : Ix) := univ.filter fun u => q (bucket X Y u) = i
lemma parts_card (X Y Z : Finset (Fin n)) (q : Map4) :
    (fun i => I (parts X Y q i) Z) = regroup q (fun i => I (part4 X Y i) Z) := by
  have e (i : Ix) : part4 X Y i = univ.filter fun u => bucket X Y u = i := by
    ext u; rw [mem_filter]
    fin_cases i <;> by_cases hx : u ∈ X <;> by_cases hy : u ∈ Y <;> simp [part4,bucket,hx,hy]
  have h (f : Fin n → Ix) (i : Ix) : I (univ.filter fun u => f u = i) Z = ∑ u ∈ Z, if f u = i then 1 else 0 := by
    rw [← sum_filter,I,show (univ.filter fun u => f u = i) ∩ Z = Z.filter fun u => f u = i by ext;simp [and_comm]];simp
  funext i
  simp only [regroup,parts,e,h,ite_sum_zero,←sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  generalize bucket X Y u = j
  fin_cases j <;> simp
lemma parts_exact (X Y Z : Finset (Fin n)) (q : Map4) :
    Z.card = ∑ i, I (parts X Y q i) Z := by
  rw [parts_card,part4_exact X Y Z]
  change _ = ∑ i, regroup q (fun j => I (part4 X Y j) Z) i
  simp only [regroup,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]; rw [Fin.sum_univ_four]

abbrev Cell := ℕ × Map4 × Counts × ℕ × Route × ℕ

def ok1 (n d w : ℕ) : Cell → Bool
 | (a,q,h,u,r,_) => chk d r (regroup q (quad a (w-a) (w-a) (n+a-w-w))) h (u+1)

def same (a b : Counts) := a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3
instance (a b : Counts) : Decidable (same a b) := by unfold same; infer_instance

def fc (w a b c t : ℕ) : Cell → ℤ
 | (p,q,h,u,_,v) => if c=p then (v:ℤ) * ((if a=w then (u:ℤ) else 0) -
   if same (regroup q (quad t (a-t) (b-t) (w+t-a-b))) h then 1 else 0) else 0

lemma fc_nn (hc : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) (z : Cell)
   (ok : ok1 n d w z) : 0 ≤ ∑ Z ∈ C, fc w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) z := by
  obtain ⟨a,q,b,u,r,v⟩ := z
  by_cases e : I X Y = a
  · subst a
    let g Z := same (regroup q (quad (I Z (X ∩ Y)) (I Z X-I Z (X ∩ Y)) (I Z Y-I Z (X ∩ Y)) (w+I Z (X ∩ Y)-I Z X-I Z Y))) b
    let A := C.filter g
    have s : A ⊆ C := filter_subset _ _
    have h (i) (Z) (hz : Z ∈ A) : I (parts X Y q i) Z = b i := by
      have f := (mem_filter.mp hz).2
      change (fun j => I (parts X Y q j) Z) i = _
      rw [parts_card,part4_val,hc.1 Z (s hz),show I X Z = I Z X by simp [I,inter_comm],show I Y Z = I Z Y by simp [I,inter_comm],show I (X ∩ Y) Z = I Z (X ∩ Y) by simp [I,inter_comm]]
      fin_cases i
      · exact f.1
      · exact f.2.1
      · exact f.2.2.1
      · exact f.2.2.2
    have f : (fun i => (parts X Y q i).card) = regroup q (quad (I X Y) (w-I X Y) (w-I X Y) (n+I X Y-w-w)) := by
      have l := parts_card X Y univ q
      rw [part4_val] at l
      simpa [I,hc.1 X hx,hc.1 Y hy] using l
    have lt : A.card < u+1 := checked (P:=parts X Y q) (t:=r) (subcode hc s) h (fun Z _ T _ => le_of_eq (parts_exact X Y (Z \ T) q)) (by rw [f];exact ok)
    have p : ∑ Z ∈ C, (if I Z X = w then (u:ℤ) else 0) = u := by
      rw [sum_eq_single_of_mem X hx]
      · simp [I,hc.1 X hx]
      · exact fun Z hz ne => by simp [diag (hc.1 Z hz) (hc.1 X hx),ne]
    simp only [fc,↓reduceIte,← mul_sum,sum_sub_distrib,p]
    refine mul_nonneg (by simp) ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change 0 ≤ (u:ℤ) - A.card
    omega
  · simp [fc,e]

def fees (w a b c t : ℕ) : List Cell → ℤ
 | [] => 0
 | z::l => fc w a b c t z + fc w b a c t z + fees w a b c t l
lemma fees_sw (w a b c t : ℕ) (l : List Cell) : fees w a b c t l = fees w b a c t l := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [fees,fees,ih,add_comm (fc w a b c t z)]
lemma fees_nn (hc : IsCode n d w C) (l : List Cell) (ok : l.all (ok1 n d w)) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, fees w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) l := by
  rw [sum_comm]; refine sum_nonneg fun X hx => ?_
  rw [sum_comm]; refine sum_nonneg fun Y hy => ?_
  induction l with
  | nil => simp [fees]
  | cons z l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have q := fc_nn hc hy hx z ok.1
    rw [show I Y X = I X Y by simp [I,inter_comm], inter_comm Y X] at q
    simp only [fees,sum_add_distrib]
    exact add_nonneg (add_nonneg (fc_nn hc hx hy z ok.1) q) (ih ok.2)
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

private def sign (X : Finset (Fin n)) (u : Fin n) : ℤ := if u ∈ X then 1 else -1

private lemma sign_mul (X Y : Finset (Fin n)) :
    ∑ u, sign X u * sign Y u = (n:ℤ) - 2*(D X Y + D Y X : ℤ) := by
  have e (u : Fin n) : sign X u * sign Y u = 1 - 2*((if u ∈ X \ Y then 1 else 0) + if u ∈ Y \ X then 1 else 0) := by
    by_cases h : u ∈ X <;> by_cases g : u ∈ Y <;> simp [sign,h,g]
  simp only [e,sum_sub_distrib,←mul_sum,sum_add_distrib]
  simp [D,show {x ∈ (univ : Finset (Fin n)) | x ∈ X ∧ x ∉ Y} = X \ Y by ext;simp,show {x ∈ (univ : Finset (Fin n)) | x ∈ Y ∧ x ∉ X} = Y \ X by ext;simp]

private lemma sign_sq (hc : IsCode n d w C) :
    ∑ u, (∑ X ∈ C, sign X u)^2 ≤ ((n:ℤ)-2*d)*C.card^2 + 2*d*C.card := by
  have B (X) (hx : X ∈ C) (Y) (hy : Y ∈ C) :
      ∑ u, sign X u * sign Y u ≤ ((n:ℤ)-2*d) + (if Y=X then 2*(d:ℤ) else 0) := by
    rw [sign_mul]; split
    · omega
    · have := Dbound hc hx hy (Ne.symm (by assumption))
      rw [← flip (hc.1 X hx) (hc.1 Y hy)]; omega
  have E (X) (hx : X ∈ C) : ∑ Y ∈ C, ∑ u, sign X u * sign Y u ≤ C.card*((n:ℤ)-2*d) + 2*d := by
    simpa only [sum_add_distrib,sum_ite_eq',hx,↓reduceIte,sum_const,nsmul_eq_mul] using sum_le_sum (B X hx)
  simp only [sq,sum_mul_sum]
  rw [sum_comm,sum_congr rfl (fun X _ => sum_comm (s:=univ) (t:=C) (f:=fun u Y => sign X u * sign Y u))]
  refine (sum_le_sum E).trans ?_
  rw [sum_const,nsmul_eq_mul];ring_nf;exact le_rfl

abbrev Dir := Ix → ℤ
private lemma split4 (X Y : Finset (Fin n)) (f : Ix → Fin n → ℤ) :
    ∑ u, f (bucket X Y u) u = ∑ i, ∑ u ∈ part4 X Y i, f i u := by
  have e (i : Ix) : part4 X Y i = univ.filter fun u => bucket X Y u = i := by
    ext u; rw [mem_filter]
    fin_cases i <;> by_cases hx : u ∈ X <;> by_cases hy : u ∈ Y <;> simp [part4,bucket,hx,hy]
  simp only [e,sum_filter];rw [sum_comm (s:=univ) (t:=univ) (f:=fun i u => if bucket X Y u=i then f i u else 0)];simp

private lemma pcard (hx : X.card = w) (hy : Y.card = w) :
    (fun i => (part4 X Y i).card) = quad (I X Y) (w-I X Y) (w-I X Y) (n+I X Y-w-w) := by
  simpa [I,hx,hy] using part4_val X Y univ

def dot4 (Q : Dir) (p r : Counts) : ℤ :=
  let z (i : Ix) := Q i * (2*(r i:ℤ)-p i)
  z 0 + z 1 + z 2 + z 3

def norm4 (Q : Dir) (p : Counts) : ℤ :=
  let z (i : Ix) := (p i:ℤ) * (Q i)^2
  z 0 + z 1 + z 2 + z 3

def sizes (n w a : ℕ) := quad a (w-a) (w-a) (n+a-w-w)
def dotval (n w a b c t : ℕ) (Q : Dir) := dot4 Q (sizes n w c) (quad t (a-t) (b-t) (w+t-a-b))

private lemma dot_eq (hx : X.card = w) (hy : Y.card = w) (hz : Z.card = w) (Q : Dir) :
    dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q = ∑ u, Q (bucket X Y u) * sign Z u := by
  have e (P : Finset (Fin n)) : ∑ u ∈ P, sign Z u = 2*(I P Z:ℤ)-P.card := by
    have g (u) : sign Z u = 2*(if u ∈ Z then 1 else 0) - 1 := by by_cases h : u ∈ Z <;> simp [sign,h]
    simp only [g,sum_sub_distrib,← mul_sum];simp [I]
  rw [split4 X Y (fun i u => Q i * sign Z u)]
  simp only [←mul_sum,e]
  have v := part4_val X Y Z
  rw [hz,show I X Z = I Z X by simp [I,inter_comm],show I Y Z = I Z Y by simp [I,inter_comm],show I (X ∩ Y) Z = I Z (X ∩ Y) by simp [I,inter_comm]] at v
  unfold dotval sizes
  rw [← v,← pcard hx hy,Fin.sum_univ_four]; rfl

private lemma norm_eq (hx : X.card = w) (hy : Y.card = w) (Q : Dir) :
    norm4 Q (sizes n w (I X Y)) = ∑ u, (Q (bucket X Y u))^2 := by
  rw [split4 X Y (fun i _ => (Q i)^2)]
  simp only [sum_const,nsmul_eq_mul];unfold sizes
  rw [←pcard hx hy,Fin.sum_univ_four];rfl

private lemma sq_ineq {a b : ℤ} (h : 0 ≤ b) (e : a^2 ≤ b^2) : a ≤ b := by
  by_cases p : 0 ≤ a
  · exact (sq_le_sq₀ p h).mp e
  · omega
private lemma quad_nn (A B k e : ℤ) (hk : 0 ≤ k) (ha : 0 ≤ A) (hb : (max 0 B)^2 ≤ 4*A*e^2) :
    0 ≤ A*k^2 - B*k + e^2 := by
  have u := mul_le_mul_of_nonneg_right hb (sq_nonneg k)
  have p : (max 0 B*k)^2 ≤ (A*k^2 + e^2)^2 := by
    linarith only [u,sq_nonneg (A*k^2-e^2)]
  have r : 0 ≤ A*k^2 + e^2 := by positivity
  have h := mul_le_mul_of_nonneg_right (le_max_right (0:ℤ) B) hk
  linarith only [h, sq_ineq r p]

abbrev OldClip := ℕ × Dir × ℕ × ℕ × ℕ
def okOldClip (n d w : ℕ) : OldClip → Bool
 | (a,Q,v,e,_) =>
   let T := norm4 Q (sizes n w a)
   let A := (v:ℤ)^2 - ((n:ℤ)-2*d)*T
   decide (0 ≤ A ∧ (max 0 (2*(d:ℤ)*T-2*v*e))^2 ≤ 4*A*(e:ℤ)^2)

private lemma old_est (hc : IsCode n d w C) (hx : X.card = w) (hy : Y.card = w) (Q : Dir) (v e r : ℕ)
    (ok : okOldClip n d w (I X Y,Q,v,e,r)) :
    ∑ Z ∈ C, dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q ≤ (v:ℤ)*C.card+e := by
  let T := norm4 Q (sizes n w (I X Y))
  let W (u : Fin n) := Q (bucket X Y u)
  let f (u : Fin n) := ∑ Z ∈ C, sign Z u
  have h : T = ∑ u, W u ^ 2 := norm_eq hx hy Q
  have tnn : 0 ≤ T := by rw [h];exact sum_nonneg (fun u _ => sq_nonneg (W u))
  rw [sum_congr rfl (fun Z hz => dot_eq hx hy (hc.1 Z hz) Q),sum_comm]
  simp only [←mul_sum]
  have p := sum_mul_sq_le_sq_mul_sq univ W f
  rw [← h] at p
  refine sq_ineq (by positivity) (p.trans ?_)
  refine (mul_le_mul_of_nonneg_left (sign_sq hc) tnn).trans ?_
  simp only [okOldClip,decide_eq_true_eq] at ok
  have k := quad_nn ((v:ℤ)^2-((n:ℤ)-2*d)*T) (2*(d:ℤ)*T-2*v*e) C.card e (by simp) ok.1 ok.2
  linarith only [k]

private lemma centered (n : ℕ) (W f : Fin n → ℤ) (hn : 0 < (n:ℤ)) :
    ((n:ℤ)*(∑ i, W i * f i)-(∑ i,W i)*(∑ i,f i))^2 ≤
     ((n:ℤ)*(∑ i, W i^2)-(∑ i,W i)^2)*((n:ℤ)*(∑ i, f i^2)-(∑ i,f i)^2) := by
  let L (W : Fin n → ℤ) (i : Fin n) := n * W i - ∑ j,W j
  have h (x y : Fin n → ℤ) : ∑ i,L x i * L y i = (n:ℤ)*(n*(∑ i,x i * y i)-(∑ i,x i)*(∑ i,y i)) := by
    have e (i : Fin n) : L x i * L y i = n^2*(x i*y i) - n*(∑ j,x j)*y i - n*(∑ j,y j)*x i + (∑ j,x j)*(∑ j,y j) := by unfold L;ring
    simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin];ring
  have b := sum_mul_sq_le_sq_mul_sq univ (L W) (L f)
  simp only [sq,h] at b
  refine le_of_mul_le_mul_left ?_ (show (0:ℤ)<n^2 by positivity)
  simp only [sq]
  linarith only [b]

def mass4 (Q : Dir) (p : Counts) : ℤ :=
  let z (i : Ix) := (p i:ℤ) * Q i
  z 0 + z 1 + z 2 + z 3

private lemma mass_eq (hx : X.card = w) (hy : Y.card = w) (Q : Dir) :
    mass4 Q (sizes n w (I X Y)) = ∑ u,Q (bucket X Y u) := by
  rw [split4 X Y (fun i _ => Q i)]
  simp only [sum_const,nsmul_eq_mul];unfold sizes
  rw [←pcard hx hy,Fin.sum_univ_four];rfl

private lemma sign_sum (hc : IsCode n d w C) :
    ∑ u, ∑ X ∈ C, sign X u = (2*(w:ℤ)-n)*C.card := by
  have e (X : Finset (Fin n)) (hx : X ∈ C) : ∑ u,sign X u = 2*(w:ℤ)-n := by
    have g u : sign X u = 2*(if u ∈ X then 1 else 0) - 1 := by by_cases h : u ∈ X <;> simp [sign,h]
    simp only [g,sum_sub_distrib,←mul_sum];simp [hc.1 X hx]
  rw [sum_comm,sum_congr rfl e,sum_const,nsmul_eq_mul,mul_comm]

private lemma sign_par (W : Fin n → ℤ) :
    ∃ i, ∑ u, W u*(∑ X ∈ C, sign X u) = 2*i-(∑ u,W u)*C.card := by
  refine ⟨∑ u, ∑ X ∈ C, W u*(if u ∈ X then 1 else 0),?_⟩
  have e (X : Finset (Fin n)) (u) : sign X u = 2*(if u ∈ X then 1 else 0) - 1 := by by_cases h : u ∈ X <;> simp [sign,h]
  conv => rhs; rw [mul_sum,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [e,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul];ring

def okSmall (n m t T B D S v e k : ℤ) : Bool :=
  let r := 2*((v*k+e+m*k*S)/(2*S)+1)-m*k
  let z := n*r-m*t*k
  decide (0 < z ∧ T*(B*k^2+D*k)<z^2)

def okBig (n m t T B D S v e K : ℤ) : Bool :=
  let A := n*v-S*m*t
  let E := n*e
  let U := A^2-S^2*T*B
  let V := 2*A*E-S^2*T*D
  decide (0 ≤ A ∧ 0 ≤ U ∧ 0 ≤ 2*U*K+V ∧ 0 ≤ U*K^2+V*K+E^2)

private lemma sub_bound (n m t T B D S v e k R : ℤ) (K : ℕ)
   (hn : 0<n) (hs : 0<S) (he : 0≤e)
   (hsmall : (List.range K).all fun j => okSmall n m t T B D S v e j)
   (hbig : okBig n m t T B D S v e K)
   (hk : 0 ≤ k) (hR : (n*R-m*t*k)^2 ≤ T*(B*k^2+D*k)) (par : ∃ i, R=2*i-m*k) :
   S*R ≤ v*k+e := by
  by_cases p : k < K
  · have h := List.all_eq_true.mp hsmall k.toNat (List.mem_range.mpr (by omega))
    simp only [okSmall,Int.toNat_of_nonneg hk,decide_eq_true_eq] at h
    obtain ⟨i,rfl⟩ := par
    by_contra! bad
    have H : (v*k+e+m*k*S)/(2*S) < i := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by linarith only [bad])
    have L : n*(2*((v*k+e+m*k*S)/(2*S)+1)-m*k)-m*t*k ≤ n*(2*i-m*k)-m*t*k := by gcongr;omega
    exact (not_lt_of_ge ((sq_le_sq₀ h.1.le (h.1.le.trans L)).mpr L)) (hR.trans_lt h.2)
  simp only [okBig,decide_eq_true_eq] at hbig
  obtain ⟨ha,hu,hv,hy⟩ := hbig
  have h := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (le_of_not_gt p))
  have g := mul_le_mul_of_nonneg_right hu (sq_nonneg (k-(K:ℤ)))
  have b : S*(n*R-m*t*k) ≤ (n*v-S*m*t)*k+n*e := by
    apply sq_ineq (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hR (sq_nonneg S), h,g,hy]
  apply le_of_mul_le_mul_left _ hn
  linarith only [b]

abbrev Clip := ℕ × Dir × ℤ × ℕ × ℕ × ℕ × ℕ

def okClip (n d w : ℕ) : Clip → Bool
 | (a,Q,v,e,S,K,r) =>
   if K = 0 then decide (S=1 ∧ 0 ≤ v) && okOldClip n d w (a,Q,v.toNat,e,r)
   else
    let p := sizes n w a
    let m := mass4 Q p
    let T := n * norm4 Q p - m^2
    let t := 2*(w:ℤ)-n
    let B := n*((n:ℤ)-2*d)-t^2
    let D := 2*(d:ℤ)*n
    decide (0 < (n:ℤ) ∧ 0 < (S:ℤ) ∧ 0 ≤ T) && okBig n m t T B D S v e K &&
      (List.range K).all fun j => okSmall n m t T B D S v e j

private lemma clip_est (hc : IsCode n d w C) (hx : X.card = w) (hy : Y.card = w) (Q : Dir) (v : ℤ) (e S K r : ℕ)
    (ok : okClip n d w (I X Y,Q,v,e,S,K,r)) :
    ∑ Z ∈ C, (S:ℤ) * dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q ≤ v*C.card+e := by
  by_cases h : K=0
  · simp only [okClip,h,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ok
    simpa only [ok.1.1,Nat.cast_one,one_mul,Int.toNat_of_nonneg ok.1.2] using old_est hc hx hy Q v.toNat e r ok.2
  simp only [okClip,h,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,hs,hT⟩,hbig⟩,hsmall⟩ := ok
  let W (u : Fin n) := Q (bucket X Y u)
  let f (u : Fin n) := ∑ Z ∈ C, sign Z u
  have g : (∑ u, W u^2) = norm4 Q (sizes n w (I X Y)) := (norm_eq hx hy Q).symm
  have l : (∑ u, W u) = mass4 Q (sizes n w (I X Y)) := (mass_eq hx hy Q).symm
  have i : (∑ u, f u) = (2*(w:ℤ)-n)*C.card := sign_sum hc
  rw [←mul_sum,sum_congr rfl (fun Z hz => dot_eq hx hy (hc.1 Z hz) Q),sum_comm]
  simp only [← mul_sum]
  refine sub_bound _ _ _ _ _ _ _ _ _ _ _ _ hn hs (by simp) hsmall hbig (by simp) ?_ ?_
  · have c := centered n W f hn
    rw [g,l,i,←mul_assoc (mass4 _ _) _ _] at c
    refine c.trans (mul_le_mul_of_nonneg_left ?_ hT)
    have p : ∑ u, f u ^ 2 ≤ ((n:ℤ)-2*d)*C.card^2 + 2*d*C.card := sign_sq hc
    linarith only [mul_le_mul_of_nonneg_left p hn.le]
  · have p := sign_par (C:=C) W
    rw [l] at p;exact p
def charge (n w a b c t : ℕ) : Clip → ℤ
 | (p,Q,v,e,S,K,r) => if c=p then (r:ℤ) * ((if a=w then (e:ℤ) else 0) -
   max 0 ((S:ℤ)*dotval n w a b c t Q - v)) else 0

lemma charge_nn (hc : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) (z : Clip)
   (ok : okClip n d w z) : 0 ≤ ∑ Z ∈ C, charge n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) z := by
  obtain ⟨a,Q,v,e,S,K,r⟩ := z
  by_cases h : I X Y = a
  · subst a
    let f Z := (S:ℤ)*dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q
    let A := C.filter fun Z => (v:ℤ) < f Z
    have s : A ⊆ C := filter_subset _ _
    have b := clip_est (subcode hc s) (hc.1 X hx) (hc.1 Y hy) Q v e S K r ok
    have p : ∑ Z ∈ C, (if I Z X = w then (e:ℤ) else 0) = e := by
      rw [sum_eq_single_of_mem X hx]
      · simp [I,hc.1 X hx]
      · exact fun Z hz ne => by simp [diag (hc.1 Z hz) (hc.1 X hx),ne]
    simp only [charge,↓reduceIte,← mul_sum,sum_sub_distrib,p]
    refine mul_nonneg (by simp) (sub_nonneg.mpr ?_)
    have g Z : max 0 (f Z-v) = if (v:ℤ) < f Z then f Z-v else 0 := by split <;> omega
    change ∑ Z ∈ C, max 0 (f Z-v) ≤ e
    simp only [g,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change ∑ Z ∈ A, f Z - (A.card:ℤ)*v ≤ e
    change ∑ Z ∈ A, f Z ≤ (v:ℤ)*A.card+e at b
    linarith
  · simp [charge,h]
def clipping (n w a b c t : ℕ) : List Clip → ℤ
 | [] => 0
 | z::l => charge n w a b c t z + charge n w b a c t z + clipping n w a b c t l
lemma clipping_sw (n w a b c t : ℕ) (l : List Clip) : clipping n w a b c t l = clipping n w b a c t l := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [clipping,clipping,ih,add_comm (charge n w a b c t z)]
lemma clipping_nn (hc : IsCode n d w C) (l : List Clip) (ok : l.all (okClip n d w)) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, clipping n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) l := by
  rw [sum_comm]; refine sum_nonneg fun X hx => ?_
  rw [sum_comm]; refine sum_nonneg fun Y hy => ?_
  induction l with
  | nil => simp [clipping]
  | cons z l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have q := charge_nn hc hy hx z ok.1
    rw [show I Y X = I X Y by simp [I,inter_comm], inter_comm Y X] at q
    simp only [clipping,sum_add_distrib]
    exact add_nonneg (add_nonneg (charge_nn hc hx hy z ok.1) q) (ih ok.2)
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def hit (s m a b t : ℕ) (f : ℕ → ℕ → ℤ) :=
  four t (a-t) (b-t) (m+t-a-b) s fun i j k _ => f (i+j) (i+k)

lemma hit_eq (R X Y : Finset (Fin n)) (s : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ T ∈ R.powersetCard s, f (I T X) (I T Y) = hit s R.card (I R X) (I R Y) (I R (X ∩ Y)) f := by
  let A := X ∩ Y
  let B := X \ Y
  let E := Y \ X
  let Z := univ \ (X ∪ Y)
  have da : Disjoint A (B ∪ (E ∪ Z)) := by rw [disjoint_left]; simp [A,B,E,Z]; tauto
  have db : Disjoint B (E ∪ Z) := by rw [disjoint_left]; simp [B,E,Z]; tauto
  have dc : Disjoint E Z := by rw [disjoint_left]; simp [E,Z]; tauto
  have cover : A ∪ (B ∪ (E ∪ Z)) = univ := by ext; simp [A,B,E,Z]; tauto
  have u (T : Finset (Fin n)) : (T ∩ X).card = (T ∩ A).card + (T ∩ B).card := by
    rw [← card_union_of_disjoint (da.mono inter_subset_right (inter_subset_right.trans subset_union_left)),← inter_union_distrib_left,show A ∪ B = X by ext; simp [A,B]]
  have v (T : Finset (Fin n)) : (T ∩ Y).card = (T ∩ A).card + (T ∩ E).card := by
    rw [← card_union_of_disjoint (da.mono inter_subset_right (inter_subset_right.trans (subset_union_left.trans subset_union_right))),← inter_union_distrib_left,show A ∪ E = Y by ext; simp [A,E]; tauto]

  have j := four_on A B E Z R da db dc cover s (fun x y z _ => f (x+y) (x+z))
  have b : R ∩ B = (R ∩ X) \ (R ∩ Y) := by ext; simp [B]; tauto
  have c : R ∩ E = (R ∩ Y) \ (R ∩ X) := by ext; simp [E]; tauto
  have z : R ∩ Z = R \ ((R ∩ X) ∪ (R ∩ Y)) := by ext; simp [Z]; tauto
  have e : R ∩ A = (R ∩ X) ∩ (R ∩ Y) := by ext; simp [A]; tauto
  have h := card_sdiff_add_card_inter (R ∩ X) (R ∩ Y)
  have g := card_sdiff_add_card_inter (R ∩ Y) (R ∩ X)
  rw [inter_comm (R ∩ Y) (R ∩ X)] at g
  have l := card_union_add_card_inter (R ∩ X) (R ∩ Y)
  have m : (R ∩ X) ∪ (R ∩ Y) ⊆ R := union_subset inter_subset_left inter_subset_left
  have := card_le_card m
  simp only [I]
  conv => lhs; simp only [u,v]
  rw [j,hit,b,c,z,card_sdiff_of_subset m]
  change _ = four (R ∩ A).card ((R ∩ X).card-(R ∩ A).card) ((R ∩ Y).card-(R ∩ A).card) (R.card+(R ∩ A).card-(R ∩ X).card-(R ∩ Y).card) s _
  rw [e];congr 1 <;> omega

abbrev Score := ℕ → ℕ → ℕ → ℤ
abbrev Mark := ℕ × ℕ × ℤ × Score × ℕ

def meas (i j n w a b c t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  hit i w a b t fun p r => hit j (n-w) (w-a) (w-b) (c-t) fun u v => f p u r v

def marks (Z : Finset (Fin n)) (i j : ℕ) := Z.powersetCard i ×ˢ (univ \ Z).powersetCard j

lemma meas_eq (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) (i j : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ p ∈ marks Z i j, f (I p.1 X) (I p.2 X) (I p.1 Y) (I p.2 Y) =
    meas i j n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) f := by
  rw [marks,sum_product]
  have h (p : Finset (Fin n)) := hit_eq (univ \ Z) X Y j (fun u v => f (I p X) u (I p Y) v)
  simp only [diff,hx,hy,card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin,hz] at h
  refine (sum_congr rfl (fun p _ => h p)).trans ?_
  have g := hit_eq Z X Y i (fun x y => hit j (n-w) (w-I Z X) (w-I Z Y) (I X Y-I Z (X ∩ Y)) (fun u v => f x u y v))
  rw [hz] at g
  exact g

def prodV (i j n w a b c t : ℕ) (v : Score) :=
  meas i j n w a b c t fun p u r s => v a p u * v b r s

def linV (i j n w a : ℕ) (v : Score) :=
  meas i j n w a a w a fun p u _ _ => v a p u

def diagV (i j n w a c : ℕ) (q : ℤ) (v : Score) : ℤ :=
  if c = w then (2*q+1)*linV i j n w a v -
    (if a = w then q*(q+1)*(bin w i * bin (n-w) j : ℕ) else 0) else 0

def entry (i j : ℕ) (q : ℤ) (v : Score) (n w a b c t : ℕ) : ℤ :=
  prodV i j n w (min a b) (max a b) c t v - diagV i j n w a c q v

lemma entry_nn (hc : IsCode n d w C) (hz : Z ∈ C) (i j : ℕ) (q : ℤ) (v : Score) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, entry i j q v n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) := by
  let f (X : Finset (Fin n)) (p : Finset (Fin n) × Finset (Fin n)) := v (I Z X) (I p.1 X) (I p.2 X)
  have k := sum_le_sum (s := marks Z i j) (fun p _ => int_sq q (∑ X ∈ C, f X p))
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ (q*(q+1)),sum_comm] at k
  have card : (marks Z i j).card = bin w i * bin (n-w) j := by
    rw [marks,card_product,card_powersetCard,card_powersetCard,bin_eq,bin_eq,card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin,hc.1 Z hz]
  have g : ∑ X ∈ C, ∑ p ∈ marks Z i j, f X p = ∑ X ∈ C, linV i j n w (I Z X) v := by
    refine sum_congr rfl fun X hx => ?_
    have u := meas_eq (hc.1 Z hz) (hc.1 X hx) (hc.1 X hx) i j (fun p u _ _ => v (I Z X) p u)
    rw [inter_self, (diag (hc.1 X hx) (hc.1 X hx)).mpr rfl] at u
    exact u
  have e (X) (hx : X ∈ C) : ∑ Y ∈ C, diagV i j n w (I Z X) (I X Y) q v =
      (2*q+1)*linV i j n w (I Z X) v - (if Z = X then q*(q+1)*↑(marks Z i j).card else 0) := by
    rw [sum_eq_single_of_mem X hx]
    · simp only [diagV,diag (hc.1 X hx) (hc.1 X hx),diag (hc.1 Z hz) (hc.1 X hx),card,↓reduceIte]
    · exact fun Y hy ne => by simp [diagV,diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [entry,sum_sub_distrib]
  rw [sub_nonneg,sum_congr rfl e,sum_sub_distrib,sum_ite_eq]
  simp only [hz,↓reduceIte]
  rw [g,mul_sum] at k
  refine k.trans (le_of_eq ?_)
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y hy => ?_
  rcases le_total (I Z X) (I Z Y) with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact meas_eq (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy) i j (fun p u r s => v (I Z X) p u * v (I Z Y) r s)
  · rw [min_eq_right h,max_eq_left h,inter_comm X Y,show I X Y = I Y X by rw [I,I,inter_comm]]
    simp only [mul_comm (f X _)]
    exact meas_eq (hc.1 Z hz) (hc.1 Y hy) (hc.1 X hx) i j (fun p u r s => v (I Z Y) p u * v (I Z X) r s)

def terms (n w a b c t : ℕ) : List Mark → ℤ
  | [] => 0
  | (i,j,q,v,W)::r => W * entry i j q v n w a b c t + terms n w a b c t r

lemma terms_nn (hc : IsCode n d w C) (hz : Z ∈ C) (ms : List Mark) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, terms n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) ms := by
  induction ms with
  | nil => simp [terms]
  | cons m r ih =>
    obtain ⟨i,j,q,v,W⟩ := m
    simp only [terms,sum_add_distrib,←mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (entry_nn hc hz i j q v)) ih

lemma terms_sw (n w a b c t : ℕ) (g : valid n w a b c t) (ms : List Mark) :
    terms n w a b c t ms = terms n w b a c t ms := by
  induction ms with
  | nil => rfl
  | cons m r ih =>
    obtain ⟨i,j,q,v,W⟩ := m
    rw [terms,terms,ih,entry,entry,min_comm a b,max_comm a b,diagV,diagV]
    split
    · have : a = b := by unfold valid at g;omega
      rw [this]
    · rfl
structure Cert where
  p : Pair
  blocks : Blocks
  ms : List Mark
  e : ℕ → ℤ
  cs : List Cell
  ps : List Clip

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  tri n w a b c t s.blocks + terms n w a b c t s.ms + (s.e a + s.e b) + fees w a b c t s.cs + clipping n w a b c t s.ps +
    if c=w then val n w m s.p a - 2*m*s.e a else 0

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (ok : s.cs.all (ok1 n d w)) (okp : s.ps.all (okClip n d w)) :
    0 < ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by
  simp only [Fword,F,sum_add_distrib]
  have h : (∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, if I X Y = w then
      val n w C.card s.p (I Z X) - 2*C.card*s.e (I Z X) else (0:ℤ)) =
      ∑ Z ∈ C, ∑ X ∈ C, (val n w C.card s.p (I Z X) - 2*C.card*s.e (I Z X)) := by
    refine sum_congr rfl fun Z _ => sum_congr rfl fun X hx => ?_
    rw [sum_eq_single_of_mem X hx]
    · simp [I,hc.1 X hx]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  rw [h]
  have b := pair_pos hc hne s.p
  have b1 := sum_nonneg fun Z hz => tri_nn hc hz s.blocks
  have b2 := sum_nonneg fun Z hz => terms_nn hc hz s.ms
  have b3 := fees_nn hc s.cs ok
  have b4 := clipping_nn hc s.ps okp
  simp only [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
  linarith
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w m : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def sym (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  F n w m s a b c t + F n w m s a c b t + F n w m s b c a t

def allowed (w d : ℕ) := w :: List.range (w - d/2 + 1)

lemma mem_allowed (hc : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) : I X Y ∈ allowed w d := by
  by_cases h : X = Y
  · simp [allowed,(diag (hc.1 X hx) (hc.1 Y hy)).mpr h]
  have b := Dbound hc hx hy h
  rw [← dist (hc.1 X hx)] at b
  have le : I X Y ≤ w := (card_le_card inter_subset_left).trans_eq (hc.1 X hx)
  simp [allowed];omega

lemma sym_sorted (s : Cert) (ck : ∀ a ∈ allowed w d, ∀ b ∈ allowed w d, ∀ c ∈ allowed w d,
    a ≤ b → b ≤ c → ∀ t, valid n w a b c t → sym n w m s a b c t ≤ 0)
    {a b c t : ℕ} (ha : a ∈ allowed w d) (hb : b ∈ allowed w d) (hc : c ∈ allowed w d)
    (v : valid n w a b c t) : sym n w m s a b c t ≤ 0 := by
  have sw (i j l : ℕ) (g : valid n w i j l t) :
      F n w m s i j l t = F n w m s j i l t := by
    unfold F; rw [clipping_sw,fees_sw,tri_sw,terms_sw _ _ _ _ _ _ g]; split
    · have : i = j := by unfold valid at g; omega
      rw [this]
    · rw [add_comm (s.e i)]
  have ab (i j l : ℕ) (g : valid n w i j l t) :
      sym n w m s i j l t = sym n w m s j i l t := by unfold sym;rw [sw i j l g];ring
  have bc (i j l : ℕ) (g : valid n w i j l t) :
      sym n w m s i j l t = sym n w m s i l j t := by
    unfold sym;rw [sw j l i (by unfold valid at *; omega)];ring
  unfold valid at v
  rcases le_total a b with e|e
  · rcases le_total b c with f|f
    · exact ck a ha b hb c hc e f t v
    rw [bc a b c v]
    rcases le_total a c with u|u
    · exact ck a ha c hc b hb u f t (by unfold valid; omega)
    rw [ab a c b (by unfold valid; omega)]
    exact ck c hc a ha b hb u e t (by unfold valid;omega)
  rw [ab a b c v]
  rcases le_total a c with f|f
  · exact ck b hb a ha c hc e f t (by unfold valid;omega)
  rw [bc b a c (by unfold valid; omega)]
  rcases le_total b c with u|u
  · exact ck b hb c hc a ha u f t (by unfold valid;omega)
  rw [ab b c a (by unfold valid; omega)]
  exact ck c hc b hb a ha u e t (by unfold valid;omega)

lemma reject (s : Cert) (ok : s.cs.all (ok1 n d w)) (okp : s.ps.all (okClip n d w)) (hc : IsCode n d w C) (hne : 0 < C.card)
    (ck : ∀ a ∈ allowed w d, ∀ b ∈ allowed w d, ∀ c ∈ allowed w d,
    a ≤ b → b ≤ c → ∀ t, valid n w a b c t → sym n w C.card s a b c t ≤ 0) : False := by
  have h (Z X Y) (hz : Z ∈ C) (hx : X ∈ C) (hy : Y ∈ C) :
      Fword w C.card s Z X Y + Fword w C.card s X Z Y + Fword w C.card s Y Z X ≤ 0 := by
    have e := sym_sorted s ck (mem_allowed hc hz hx) (mem_allowed hc hz hy) (mem_allowed hc hx hy)
      (region (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy))
    simpa only [Fword,sym,I,inter_assoc,inter_left_comm,inter_comm] using e
  have g := sum_nonpos (s:=C) fun Z hz => sum_nonpos (s:=C) fun X hx =>
    sum_nonpos (s:=C) fun Y hy => h Z X Y hz hx hy
  simp only [sum_add_distrib] at g
  have p := posF hc hne s ok okp
  have q : 0 < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : 0 < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  exact (not_lt_of_ge g) (add_pos (add_pos p q) u)
end MomentCuts
namespace MomentCuts
open CWBounds Finset

def check (n d w m : ℕ) (s : Cert) : Bool :=
  (s.cs.all (ok1 n d w) && s.ps.all (okClip n d w)) && (allowed w d).all fun a => (allowed w d).all fun b =>
    if a ≤ b then (allowed w d).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ w+t ∧ 3*w+t ≤ n+a+b+c then decide (sym n w m s a b c t ≤ 0)
        else true
      else true
    else true

theorem proof {n d w : ℕ} (u : ℕ) (s : Cert) (ck : check n d w (u+1) s) :
    UpperBound n d w u := by
  intro C₀ h₀
  by_contra! hbad
  obtain ⟨C,sub,hm⟩ := exists_subset_card_eq hbad
  have hc : IsCode n d w C :=
    ⟨fun x hx => h₀.1 x (sub hx),fun x hx y hy => h₀.2 x (sub hx) y (sub hy)⟩
  change C.card = u + 1 at hm
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ck
  obtain ⟨ok,ck⟩ := ck
  apply reject s ok.1 ok.2 hc (by omega)
  intro a ha b hb c h ab bc t v
  rw [hm]
  unfold valid at v
  have p := List.all_eq_true.mp (List.all_eq_true.mp ck a ha) b hb
  simp only [ab,↓reduceIte] at p
  have q := List.all_eq_true.mp p c h
  simp only [bc,↓reduceIte] at q
  have f := List.all_eq_true.mp q t (List.mem_range.mpr (by omega))
  simp [show b+c ≤ w+t by omega,show 3*w+t ≤ n+a+b+c by omega] at f
  exact f
end MomentCuts

open MomentCuts
set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-391332102, -55786681, -526696278, -15873679597, -77687353703, -26561688063, -885825305987, -862210946430, -59233281678, -942284573320, 0, 0, 0, 0, 0, 618862480845233], [-618495026838, -2226919666214, -8586962361289, -278052568081665, -1448607315919203, -49757568751876, -15639188930030178, -15773815295085534, -62031077820968, -16945653553215618, 0, 0, 0, 0, 0, -70360585484000], [-605590699250162, 1674734961829698, 6598088040296666, -37362323833305288, 51935139912661512, -17408038182666514, -269618149470457216, 383246363630322816, -92350649304616368, -111353423139105600, 0, 0, 0, 0, 0, -25546295663341], [-3001523504983374, -3698968930960076, -4703101397876846, 57035808998027040, 19456759035079432, -316766291224713792, 24863884978034004, -116038352170123504, -610200415055450368, 85634953864241200, 0, 0, 0, 0, 0, -63789533929569], [-7937490134818639, -17442371965423924, 35053262897547752, 22789053050593608, 425080257334474560, -1096025464414299648, 597626282241747072, 201167557559692096, 461998948763172288, -774007428151618048, 0, 0, 0, 0, 0, 8336282265737], [248865896539093728, 57428398310666992, 371815786780752896, -4026599676041674240, -7041948819743206400, 160927915049211552, 2448371256972371968, 1208097976314526720, -1199514059304145664, -2712394780446679552, 0, 0, 0, 0, 0, -36923829818229], [120986881107057680, 1741997464428499200, 328235797038599424, -15156121100564492288, 4888558846779249664, -3478649336458276352, -3052439836380374016, -2597110169585920000, 1612293289148657920, 5069318944526430208, 0, 0, 0, 0, 0, -38503561990066], [-688982943403820032, 3099945554260622336, -2155826734545881088, -7513493445220417536, 17008532350336899072, 19155284003693924352, 13690756286811924480, 484131973034657088, -11661826381488668672, -14429432074824028160, 0, 0, 0, 0, 0, -52857657481417], [-26052613098061864960, 81783312348077522944, -92122875335263731712, 6430772091531037696, -10483489231004565504, -7762047448567474176, -2486361194007703040, 2405330608960264192, 4204928034203207168, 890625329969236864, 0, 0, 0, 0, 0, -20951782331307], [-455055916375348084736, 318213759047216136192, 414723082910342643712, 37199979523365994496, -13338277197917741056, 5072686131430071296, 975447371690622976, -2733052294829974528, -1638340797637644800, 1929383275698584832, 0, 0, 0, 0, 0, -39227511645142], [-3114206537128990998528, -2562711011893557854208, -1419291315295594479616, -353286979690617700352, -4128438801890562048, 10302042380764925952, 3188357827470419968, 1314426663092873216, 3607373304472144384, 3109951469791133184, 0, 0, 0, 0, 0, -1070455579929083]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-16238534984479, -67788582029780, -164870923223563, -513044437914404, 6784702096364333, 141071669010665, -21737624505537628, 26051007464018924, -478636342253191, -9788224730223208], [1026534907454083, 451617485646818, -5386847688903148, 6987563378422342, 10980972235016366, -24638872440627028, 50631959160907680, 82584674784098112, -144875886238052352, 121413336799872656], [-4396631243542762, 2887675139671554, -14961083604453320, 41026202583750584, -142812853268406336, 201871495991272256, -205443474819988672, -77575924745959712, -30218538412378144, 153267375870794848], [-10247675546084840, 11622003421737930, 100756971685754464, -186409149044614592, -423014205132541824, 253599726131884000, 245175767431043552, 215313599824115552, -87951437482471024, -248681723640253760], [16378765629949656, 10475316720589646, 178180126742425568, -521574948007939392, 332502543814848896, 132722562776821360, -212955091059078112, -403548808071941056, -597662359482834816, -315252247989086784], [-41650793214942856, -264574304729973024, 155921558339305408, 428168267039258880, -1273620818102786560, -1555421929369755136, -665837482288679424, -388057689321454848, -649912926472752768, -450727826695881920], [-212872663666015616, -173061631256463040, 2675953844113005568, -6506808961974054912, -1204917364442507008, -2602495003065411072, -1135739364218579712, 744926716734173696, 3128660368001597440, 3776682450991727616], [3086777170231903744, -20326769288899264512, 13431744411984269312, 4830229479938328576, 2562400421345291776, 2979641824391261696, 984368608435201024, 520222485810346176, 561736555793696256, 646312843570582272], [-32136568456293056512, -72874469446048497664, -89321151819936759808, -34557401518457696256, -5325891893467834368, -296512626122737856, 1073851638034203904, -61484212799310280, -768577392619592960, -2332946903964590080], [-192764866744056250368, 11639593512475721728, 50811877681716101120, 21657057731345817600, 11560826228842330112, 4728926296050809856, 2073283230983788800, -651271115438954752, -1686540411594248960, 74513128721628752]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[0, 1381043225946, 7381877770074, -558441433083603, 2098510500193610, 91308762106015, -5993835534979695, 3907362724072046, 294303978732980, -1340754813251186], [0, -61791033305534, -1088113770447677, -8855528508378887, 17155599399595580, 239979093779980, -5106328059151691, -14936419112462272, -1208906795903882, 9583401185103354], [0, -490703225605581, -1909647903320113, 14959735581871868, -20587754817283560, 5911080380322843, -23218515550024216, -21240019477809688, 10701599570904476, 6184747266029696], [0, -629890462313133, 5326272235861347, -10991411454811384, 8493541646223738, 3740194671883864, 4397458586565650, -17674558173059200, 31644623213562964, -46066296207829712], [0, 8469766124511648, -23232771021495584, 56443674359241344, 35489895011815588, -132891904499816240, 15117388493418282, 23460199407605552, 110669717304772304, 47949361872939776], [0, -3651823424835768, 22468122901856776, 35755881636693048, -17342440087075096, -219170722871566848, -54563200416014160, -93240702677100640, -188989774607012800, -126134241380077808], [0, -623949770757563520, 539645490913872704, -1210166749882390528, -724954643513859200, -497063661270968832, -154891206205560832, 81644904429348624, 275309328717496672, 328659087257408704], [0, -4939872107366957056, 4137632786270090240, 3009593972904973824, 1779403089586936320, 745292019584381056, 317026911798054272, 6900541870035936, -88220276895559152, 183463285239969760], [0, -5460018045271462912, -6280210086863862784, -282035991021706592, -76155640285062624, 85047578680880160, 166755072017810656, 18351071120887456, -311692604525611136, -796549862039780352]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 0, 197885606964, 6694560168835, 29311460534798, 133019218632, -238245262372019, 273219662550512, 748168817420, -69401548704796], [0, 0, -135923938943, 313188398975310, 741711430819044, 4192931021211, -1425498294748157, -1041724278449367, -43490248358467, 1135478351626438], [0, 0, 126002407555796, -3990430131582738, 3945907438288652, -2970111872253, -133658447374000, -1119662928339589, 173840848608685, -2665209958875346], [0, 0, 365942589311000, 1288803868947208, -3195864888963348, 509539741608153, -2857832823008048, -3448794665821758, 1142221483836725, -4977786738056574], [0, 0, -982792410648543, 4002694931308051, 4367314549220354, -3654124941670599, 2213174622924370, 1630696052167937, 25869996194563268, 1321916921800640], [0, 0, -6532887037316399, -16371678142982842, -11018526647789292, 25888988869178676, -3410727642952532, 675033179994413, 7629690947455152, 8246372346583333], [0, 0, 24592404673958248, 33260209307741520, 26759804244532332, 44337744496040000, 10666683027341316, 2797278795681906, -2994936565837849, -10971803752308468], [0, 0, 683732879278482432, -207596043927999328, -153212560593433760, -87663634675949552, -43447264269567400, 12880091275703448, 68471090767973040, 117640297256541856]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 0, 86646374525, 2358427012691, 40295444080, 23706692880906, -41530404479059, 136255130340, 15393598986440], [0, 0, 0, -2514156811047, -16057723635495, -334482885416, 84146528937893, 16797702018976, 474195319231, -81799121967448], [0, 0, 0, -5693661248705, 324626325559949, -2349664126240, -76471453709197, -84367684018123, -767337596108, -159537331253061], [0, 0, 0, 1321134980313172, -527472533397682, -29573998543254, -519342361193291, -540916008407962, -260381925542298, -583772955493951], [0, 0, 0, 507647231965861, 101805520410261, -1147646100673334, 94194734103453, 101931154646486, 1880855256900056, 97837971481050], [0, 0, 0, -536722592759366, -167650963041561, -2288459308968322, -148335108745919, -150382654142044, -1219984185494999, -131780513016824], [0, 0, 0, -2716452149481556, -1831978449235399, 390957996460295, -1828730255555258, -1817854941135188, 1354888855924376, -1805134112931202]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 0, 91603134501, -18491246040, -3582332739785, -5114375459507, 22550693883, 10262006396768], [0, 0, 0, 0, -994720123052, -33196582293, -18562554093896, 12453624559212, 123985427107, -264765354294], [0, 0, 0, 0, 2467108735012, 178604957280, -14899168971259, -22359725060472, 158443839569, -16366787226758], [0, 0, 0, 0, 134774864690458, -1273029786642, 313256341852, 11324023001019, 118653775812, 4547402943906], [0, 0, 0, 0, -1377982369604, -112602188251921, 2645522239820, -119633524736, 366605768396383, -132318330260], [0, 0, 0, 0, -4497583674033, -525732612131864, -1743051779718, -2805427347666, -161483828664039, -2558962171257]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 0, 593931259, 1768603798768, 1400862015101, 3945486148, 177949976106], [0, 0, 0, 0, 0, -1934206103, 2001436093933, -2441401100958, 263336873, -672555881096], [0, 0, 0, 0, 0, -4970393253, -368225888201, 1120965888933, 6918487256, -5164918783287], [0, 0, 0, 0, 0, -350446055206, 99477349944, 97513789179, -75264435750296, -86408849353], [0, 0, 0, 0, 0, -182619012954956, -19620485721, 75085992106, 850158101730, 194574932677]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, 0, -108254179806, 1013046907857, -341877409], [0, 0, 0, 0, 0, 0, 1548849642767, 165509231158, -2436179268], [0, 0, 0, 0, 0, 0, 48760198489, 16040068433, 32090001099739]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 0, 0, 0, 646370821464]])
def B9 : ℕ × ℕ × List Vec := (1, 0, [[0, -53468624912952, -233368910586054, -771746067472737, 9434224007133388, -249061832435189, -27527675620520084, 31207000162469392, -1498580508950641, -12423823997015466], [0, 258946038394380, -2597798738774654, 5465558177024101, -24602587220224940, -147104293635605, 44578293562398128, 89012144784471536, -147451575120935424, 123628438774216368], [0, 1253077414954003, 19577883430970640, -31988390923539888, -14117892279931858, -93436651191547072, 229249284877810336, 145860964371647488, 30441107758173532, -152473511552494304], [0, -10307589220174422, 174795940430063712, -328966650419559872, -428752539600701312, 556818083554691840, -33876309888368136, -82122278811593808, -346972825467512448, -408914268863727360], [0, 44380049464803304, 201439798484357888, -683698600221820160, 1024597635915986432, -1272655262207661056, -267835222843191040, -931727538118818304, -1453601684075065344, -729540977425781888], [0, 578087340354774400, 233730499406733312, -2164826366006221056, 2592019438485920256, 1743605954343796736, 840694489414151936, 284162409352028320, 610971969896635520, 838273953187999616], [0, 671726163474866048, -3787965197561104384, 7160022938907183104, 4333553015678803968, 4489220717729538560, 2085332349854280448, -746950321380014080, -2991314963704856576, -3311680135515085824], [0, -35634390802982424576, 18258344055900626944, 5822495559966278656, 7689977724841328640, 3752039446172015104, 2020026790774378240, 68863083710747432, -36211666094770408, 914534907481632640], [0, -59731379977085485056, -99119269883378696192, -40540547358027661312, -9290413280143982592, -2524300126608175104, 47140705546067200, 169589162047908448, 84431365135847856, -2055634936313726208]])
def B10 : ℕ × ℕ × List Vec := (1, 1, [[0, -7816672152295, -14883985928107, 1312514200555334, -3622231473695974, 6740447330753, 7013962808180878, -4454627537012607, -61302659566961, 1507924382496846], [0, -135332842558398, -931868086058198, -7865726155836098, 14871477617224712, 783037328422025, -5276615592095529, -20376839143514012, 2811320583912108, 7018060108622246], [0, -179060571373102, 2742607006703048, 5701957935541335, -10714347262613302, 2691124176116426, -9565180265758294, -14916201281102808, 20201763259477584, -29438044630705780], [0, -372387331370386, -4428498646331644, 20855889842407884, -26457407837543224, 3969176407605109, -29640413022409648, -9284891864596324, 1103743108379120, 28714700113632456], [0, 13760482539361114, -33106126163805440, 65203088144240056, 50202965404805768, -174869082084826976, 28448934210211212, 39159983050504640, 157384415640016576, 54121907383693144], [0, -6925517157258554, 33335433647136292, 66086844769718368, -19559858133559228, -314621786269825664, -71738191812607832, -114094182378082096, -281296214985766304, -117611877805533632], [0, -703893857870475264, 617555279796878720, -1060848356351270912, -616562062333798784, -431699727602599552, -122814045734400288, 69147370109892680, 272726652148258048, 233304303471890720], [0, -4808493226556248064, 3896234951279171072, 3732203485100164608, 2233178354799646464, 1016981628221161216, 433850514246675200, 34024774940255576, -46144336724437080, 205445704537527168], [0, -7224490511461870592, -8401147374886992896, -397629211702150464, -189896554733743008, 40511104115241408, 157197931068212192, -44682294144150056, -499400651697920192, -1114101220220866176]])
def B11 : ℕ × ℕ × List Vec := (1, 2, [[0, -69768704064, -300037845723, -7618681768388, -32307255069225, -151681132287, 229390249529543, -238261202279004, -1098177293413, 58467336059913], [0, -502827573845, -3042440338958, 170773192106253, 531785878439681, 4688443810132, -822576594678698, -671540358541320, -18783159118292, 806429450799807], [0, -2396001756709, -101801682005539, 2875037474996429, -3135065639970140, -787275108578, -295476114533829, 417999248035630, -90829389353860, 1502726163809826], [0, -29801690891836, -271052289598871, -459326043576623, 1570811713499147, -269789954640756, 2245137346687807, 2884249519348462, -610032221914439, 3739644418431834], [0, -109587118957165, 6570987693512791, 16606543441940326, 11903109978559804, -4410415642038022, 4727396258453394, 1022669432455757, 5634031045687579, -5510722964909568], [0, -240237962253663, 3121964889666140, 3167666628096442, 1514268323035712, -12083404516306156, -466133151879187, -1621094885269992, -28953401984346516, -4087259350032862], [0, -564397858818522, -8847516087641851, -7789634805639122, -5916040739949887, -44293829924889208, -2687795693867872, -923601663273905, 16097089050495542, 2638787041663612], [0, -242180878451227360, 316978398870384704, -80128954970337056, -60279936323994968, -24289644389735472, -16956910671810774, 5144886905536477, 27961786225859276, 45544271221008744], [0, -1594084150197618944, -1070269645040786560, 265799250022661248, 197533015532667840, 116626040078346880, 51805976577714888, -22591596822135764, -88381468988167056, -160284447094978624]])
def B12 : ℕ × ℕ × List Vec := (1, 3, [[0, 0, -11832337397, -672673764347, -5647931659134, -102873762509, -16116390772402, 43352361918520, -53716021116, -20001227560964], [0, 0, 23353300497, 2908934696781, 11372385222088, 217113600946, -59934095167971, -6407703295, -246827646126, 44969586736465], [0, 0, 66327047606, -10550782530648, 203307017534783, -876146456413, -45571093849224, -42050754818927, -665201833308, -111473148597719], [0, 0, 28458119963107, 653902378343381, -327879458414576, 118702079478937, -328978276682121, -338471734416833, -14054763660637, -398546635856015], [0, 0, -49993468641272, 792561443494423, 298530555062633, -1049337534801226, 281727994316970, 272467123335828, 512263804985303, 256657421746232], [0, 0, 231398929070040, -1069782875425767, -617771637178422, -938959643109740, -597765484709152, -579133592770847, 1032335706705512, -561257388869858], [0, 0, 585498383529626, -459545026877578, -429454393206550, -2770803218151488, -386542724553489, -396287602435856, -4040629511576561, -386002074988838], [0, 0, 36367791630006560, 2336964641903480, 2157149074750968, 3211488740831236, 2089027249508368, 2066250151922081, 1972815760689816, 2064229993263485]])
def B13 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 0, -3286108849, 29916056082, -5366435708, -4113397388607, -425323546444, 6325499665, 3715891174804], [0, 0, 0, -29397700474, -73722147372, 5042811936, -2290116936938, 5018702977356, 991728840, -1960083994903], [0, 0, 0, -142335615273, 365405739420, 29924848299, -6739739452181, -6266127973282, 59383830219, -8181071854912], [0, 0, 0, -355196033241, 47700883931936, 13010341490, 733341456256, 1256270380912, 93405156565, 571097364855], [0, 0, 0, 3316309685636, -342059628852, 10422005743129, 590100282949, 405194597530, 173160345528621, 425574872217], [0, 0, 0, -240928587721165, -1862453167064, -38353434215581, 2062212911448, 342880905481, 6905999507882, 2056850085430], [0, 0, 0, -39598536788305, -357165525784, 246313572351072, 524889570465, 125886562669, -14071609030499, 942981786316]])
def B14 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 0, 11282819748, 329856975, -196071995872, 1041047891459, 130648683, 273589521015], [0, 0, 0, 0, 18156627678, -308137095, 1062028845598, 283152111809, 1366829216, -317065244677], [0, 0, 0, 0, -8118259607, 1843075663, 497302402803, -278522432542, 975051327, 1416549602751], [0, 0, 0, 0, -12869665937307, -4236344702, 143485547625, 189346376477, 74238044053, -86945322022], [0, 0, 0, 0, 174632909991, -2133677235882, -40961100086, -11436022139, 30254614924630, -4916660698], [0, 0, 0, 0, -4634287548, -55165124611663, 10002104273, 1202542512, -3890414348810, 71151828568]])
def B15 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 0, -22473062, 77062746650, 233674604592, -64897925, 34537819512], [0, 0, 0, 0, 0, -42448551, 322742218908, -110345213141, -356105141, 26447765056], [0, 0, 0, 0, 0, -1284664691, -80434121600, -73328321044, -498140921, 675589249437], [0, 0, 0, 0, 0, 134355620380, 7919781333, -1384788807, 8113000704171, 7030153284], [0, 0, 0, 0, 0, -17707759642311, 1624593793, 2715415706, 293277392811, -32967739585]])
def B16 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 0, -24145569343, 116310852644, -28444987], [0, 0, 0, 0, 0, 0, 170526042840, 35400460826, 330126974], [0, 0, 0, 0, 0, 0, -7004442517, -554693331, 3677603954338]])
def B17 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 0, 0, 0, 88273440108]])
def B18 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 13609725790532, 332383796485688, 756534985767082, 121026622509922, -6648631961370116, 5831923177587578, 37767092858612, -1517464716765267], [0, 0, -163677883435812, -6973357250239529, 14535355465593648, 182367433839036, -12438371893044062, -15914323218657906, 3478624445478646, -845527599900044], [0, 0, -177412112385120, 24164633872154736, -32370212151501400, -1490727495299071, -17375986223266716, -20629979455505416, 23971768348612476, -13522997427021592], [0, 0, -6839031364675707, 13398776284302258, -17328255597964836, 5095451527032724, -25396521104303156, -11756742415652852, -31347073468984752, 59949682499819760], [0, 0, 28941461063886732, -9639333726951544, -40186081545075920, 88993246107089968, -18459046749961064, -44941146208370672, -153158866246053376, -110442084676948080], [0, 0, 11193743699675004, 67284901042333104, 22399100278198628, -266484615184639552, -10309588591526230, -26347195051111044, -114786791092419536, -54192097538700936], [0, 0, -535706084648047424, 2902039473790377472, 1815845302780430848, 943934688311443712, 434909515512827968, 36472315020898416, -161085010959135680, -157922265557441472], [0, 0, -6929164918066626560, -954872306832290688, -559371524073546880, -169239020082005344, 16382633718607922, -86707783349875776, -470405217894752704, -980395607656825728]])
def B19 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 249978955197, 5365104830501, 22881455250959, -72837128887, -229588380970971, 288373395023601, 849343607284, -80486742398018], [0, 0, -597724178909, 134425033457158, 561974670449027, -1701264431391, -917616595116768, -579486030457588, -5664346768240, 709942022016573], [0, 0, 182081669263187, -3110263024381527, 2770194872234930, -68306236968039, -411998209478184, -1407163204881572, 230578478885902, -3283185354406536], [0, 0, 309965797222226, 2384591183517722, -3284719658697121, -71551166580079, -2571663698459522, -2797058501033547, 513333883556455, -3454233997464592], [0, 0, -2917481766785410, -1845008497936000, -712792473371968, 119531284782361, 486937633132603, 1149336858933436, 32939043529917760, 2741732367870324], [0, 0, -8353370505529877, -25595288804430996, -20272584789822412, 14717382000122514, -8388781392935285, -2289066097410350, -3143110510276230, 8185740756279388], [0, 0, 8523186942251478, 11639968953637578, 9430841188105754, 42967484422043848, 3663749260037968, 787325162464538, 1720295643221447, -4167239041578838], [0, 0, 1280628281918231040, -268890684476997408, -203142018996506464, -120061593074939264, -54322493282921880, 21223939811644860, 81129001965448128, 160264935708373856]])
def B20 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -6018601807, -179763062343, -1609621203664, -20650231037, -13629148982588, 27056165855935, -49303604124, -11516812010409], [0, 0, -15744919312, -1901287561632, -8740164104757, -197281363401, 44697968895738, 5450328352911, 148087083810, -38840895104218], [0, 0, 45026558321, -6069298102727, 181567627310788, -1377401612062, -39768165057849, -48941335288451, -968711771769, -93189571126672], [0, 0, 23070377151659, 597134156884628, -308177600606007, -12422876831382, -297911146986361, -312292238770390, -106371616477309, -346891698374565], [0, 0, -23783903430075, 451562478659387, 163617090930306, -939561496747392, 154301129993631, 154238016354608, 797479190985624, 148112791805951], [0, 0, -100535993401501, 931157995162217, 426979386269520, 1007487608845577, 402773197353967, 394838514256557, 345465464799237, 373494424196818], [0, 0, -243738427486069, 745120494543892, 519817953709987, -885779421664428, 516149891305952, 508552007379451, -1872254557663145, 509359357111549], [0, 0, 26052157576435612, 1422495387579433, 1284996931210924, -262768371646449, 1255513772784004, 1252579782373282, -1318606524962656, 1247566805171004]])
def B21 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 29209821, 5175181337, -5053157015, -4937067624, -2227935140923, -851621372146, 4636178657, 3281116636254], [0, 0, 713041334, 25172265263, 91463211252, -1980699249, 2574892791867, -3762496438368, -9108625575, 771943326873], [0, 0, 3196359326, 120679288995, -467259730738, -34364597036, 6339354411578, 5504086545504, -65487915047, 5732260834247], [0, 0, -2246268201, 423365192951, -30828009722416, 42400122259, -527675112582, -1257573335508, -178410822425, -732535823995], [0, 0, -207915700366, -2633955596567, 725211223538, -11257572455550, -719566566281, -253706841446, -128739958829432, -384206359384], [0, 0, 167713784529, -184095311500555, -2659118841724, -19128765852068, 1744148621092, 199180229365, 5409374213889, 1485848454990], [0, 0, -120814124042, 20042827625829, -43973790486, -188435870655322, -419271898991, -233835717944, 16072362844446, -683312807085], [0, 0, 5278063867510553, 4912787338648, -207987437015, -3561335846419, -1570898800075, -268124261152, -8301521942766, -1184945095484]])
def B22 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 0, -450233201, -6666778447, -135935472, -244688069946, -434079045414, -456623871, -83850004901], [0, 0, 0, -78350171, -6445238716, 96497075, -516074557117, 247217507700, -935020183, 226699636916], [0, 0, 0, 349647133, 11617200718, -621900732, -168973750184, 214496650931, -624663551, -618245373857], [0, 0, 0, -11760374161, -6003025273729, -4260933884, 65234457691, 75577804480, 34231275752, -104445455474], [0, 0, 0, 30678267966, 95605550119, -569630614218, -33458536880, 898442051, 16751933271878, -5082683764], [0, 0, 0, 195180288015, -16000274485, 31094125085060, -9068300881, 104894539, 1057027335878, -30021373763], [0, 0, 0, -37592129739418, 74701280757, 233402401797, 14362986237, 32097121034, 76376772196, -12958068971]])
def B23 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 0, 146355847, 3290599, 41377861483, 99744963300, -57656167, 23798118753], [0, 0, 0, 0, 1123326721, 8054302, -115211580015, 53576390913, 170506461, -24242292149], [0, 0, 0, 0, -1131046185, -217033239, -47805131189, -22497810946, 75300778, 177421083512], [0, 0, 0, 0, 1589535419926, -584627648, 9002709341, -8795940314, 1705621189, 11442095338], [0, 0, 0, 0, -3603876014, 277788109019, 4958004719, -124091514, 3425772277772, 183045119], [0, 0, 0, 0, -2983036641, -6663272939570, 2501261302, 1302673694, 540303392468, -7560152778]])
def B24 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 0, 3211414, 3174098753, -29794338608, 1450868, 1489911355], [0, 0, 0, 0, 0, 704479, 37600052280, 4404385953, 53734393, 7973230859], [0, 0, 0, 0, 0, 56992619, -12167958661, 1530875773, -19343091, 56535966572], [0, 0, 0, 0, 0, -15052592907, -1304377703, -93638153, 913261047998, 49436004], [0, 0, 0, 0, 0, -2054336101264, -317799738, -157160900, -33860650224, 1995201496]])
def B25 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 0, -3460471870, 11544117922, 2244663], [0, 0, 0, 0, 0, 0, 14909831534, 4469384689, -22843061], [0, 0, 0, 0, 0, 0, 509081061, 84768126, 348866308617]])
def B26 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 0, 0, 0, 7778949216]])
def B27 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -8829364483564, -39745238207350, -685763785170, 376623965764989, -444875779554153, -1179617517247, 122524823140943], [0, 0, 0, -42166608318883, -1061935820423136, -967546776876, 1267949452664356, 858148972330389, 8780648214411, -1129077005509301], [0, 0, 0, 3262878802906332, -5373515130448803, 255474307337959, -4794047288187178, -4766302666799547, 1021870401237166, -4066452669502432], [0, 0, 0, 7771572832614322, -5378362069344883, 38890135531860, 781120050391890, 3216878656629329, -2314222742724176, 8072432858302035], [0, 0, 0, -3089821707023192, -606790094004026, -4759745786418824, -1822472644517458, -2252860327358382, -24152127104259120, -3256553420128718], [0, 0, 0, -10596947487902690, -6811061657479171, 35471896166178444, -2320768194556800, -63824071841667, -5831651715897819, 4071320145671374], [0, 0, 0, -197772195017440640, -154695933263060544, -97407513259603456, -48912135530725680, 4387900295023248, 37957359769268288, 101668378801613184]])
def B28 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 342205512098, 3789260246436, 63768981139, 28819501013405, -47748488324028, 101946416615, 14433610348638], [0, 0, 0, 2415915870430, 19832203891204, 391929013378, -70569411539918, -20791452969481, -176873960961, 66860035150467], [0, 0, 0, -36231103636663, 365744866454324, -2217754497016, -69075526483664, -74358842594452, -2091384347183, -203202761984200], [0, 0, 0, -424233897503863, 511087606984647, -297531162928962, 544605705568857, 550818034223881, 40271006895380, 611687760707108], [0, 0, 0, -1252645486014390, -124947309491453, 1368473145667410, -40237032260959, -37360839031920, -722518088900592, 18304475041865], [0, 0, 0, -1723751802154622, -589331686557767, -1016826727579647, -486056349134859, -476730433404360, 1205723351322738, -415026082360423], [0, 0, 0, -817675825651258, -601872309440099, -3432773289094391, -509225293368494, -522671894428809, -4936978142834819, -484875103675911]])
def B29 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, 4613184062, -4565821417, -5206707814, -1950333984783, -1892182553132, 3645157335, 3675728682792], [0, 0, 0, -21871189199, -45061889485, 1265531472, -3759686488853, 3689947182485, 9027585387, -95415588952], [0, 0, 0, -105147268006, 224512247878, 17371249889, -5795092786029, -6062849727317, 56588147776, -6195503674582], [0, 0, 0, -242109876802, 43014361515180, 17566231581, 236421554250, 779413633449, 136881814153, 580292875759], [0, 0, 0, 1815765071249, -447754102344, 5898856604863, 622014812186, 306585499090, 138830871611539, 355707643724], [0, 0, 0, -212870013495683, -1231228120571, -47435304926929, 1717819017956, 513497916607, 4783313820819, 1369503117687], [0, 0, 0, -48327179106756, -348419119002, 216058958496926, 484101538012, 167943125710, -8553674212470, 718068625482]])
def B30 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, 354663669, 704965026, 169686596, 56679905960, 417940231153, 267398552, 364827693032], [0, 0, 0, -371598696, -11606036626, 66979467, -478164639331, -154921078842, -763676950, 251786217247], [0, 0, 0, -733046113, -8950600739, 502709465, 344020593732, -401134212758, 993446659, 406102092654], [0, 0, 0, -8722572314, -5734579326825, -3723558838, 61616959954, 84457628736, 34389566394, -95259974708], [0, 0, 0, 11723415110, 99382357285, -1154564731649, -33230664280, 914990472, 16486457141594, -7635549675], [0, 0, 0, 257837135984, -6912322206, 29925107939737, -13615177682, 7850012064, 2095508222226, -22569358357], [0, 0, 0, -35002632870902, 54313078970, 298389968244, 1306383697, 45524709160, 45450812111, -18604854233]])
def B31 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -19591236, -76464569, -2423907, -20325169533, -65654782591, 29770900, -12218044086], [0, 0, 0, -101002473, -601869878, -52995339, 80062724100, -29525763969, -111716924, 25475761465], [0, 0, 0, -14990053, -871503035, -61768844, -37224845239, -8424789602, 44099225, 107201889774], [0, 0, 0, 1053739164, -894254905329, 830013294, -2905787722, 3431452404, 719826532, -8008895918], [0, 0, 0, -445765138, -2174423172, -210265862224, -3494398386, 31046693, -2476164337859, -331239749], [0, 0, 0, -5889229232, 3903232389, 4589713299374, 1064215630, -1256539901, -389744193628, 3106580276], [0, 0, 0, -9105682461724, -10655161630, -11445161383, -8182854323, 5960456794, 2632583580, -3740546067]])
def B32 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 0, -42830428, -2001311, -4704098825, 14543558727, 3463450, -1403943082], [0, 0, 0, 0, -101281383, -1698863, 17859537334, 5849664337, 29705522, 759541076], [0, 0, 0, 0, 12856437, 20355652, -1606748833, 1793892005, 2856281, 23966283211], [0, 0, 0, 0, 262476778474, -40978223, 1126336593, 1122767145, 461805837, -149350820], [0, 0, 0, 0, -827749606, -17384183844, -675934296, -341578743, 471385231277, -60718696], [0, 0, 0, 0, -84482347, -935930388995, -46898680, -58730216, -34516268147, 800338911]])
def B33 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 0, -74374, 365320274, -3691026563, 1015346, 324666240], [0, 0, 0, 0, 0, 190315, 4781440160, 445047493, -4284179, -320546266], [0, 0, 0, 0, 0, 3723562, -423676695, -680996159, 1347110, -7265302108], [0, 0, 0, 0, 0, 2473739271, 101324717, 43224784, 116716720678, 12948744], [0, 0, 0, 0, 0, -293432638534, 7688369, -4742767, 6219136346, -149238729]])
def B34 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, 0, 117096851, 1487735383, 301935], [0, 0, 0, 0, 0, 0, 2065951594, -162607417, 1269300], [0, 0, 0, 0, 0, 0, -28942275, -7097874, 46198027177]])
def B35 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 0, 0, 0, 1012275414]])
def B36 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -3806558250195, -162303255402, -24083065494133, 84742672743251, 95672869592, -55536091158157], [0, 0, 0, 0, 18418551835924, 184649533285, -185737725850637, 37085707505710, -110130878485, 135870635427085], [0, 0, 0, 0, 796159840120140, -12170248202256, -262201379273653, -292134979443798, -5808424119856, -386611566784589], [0, 0, 0, 0, 1471108266664539, 1160374655910975, 1262733846302159, 1209322740641278, 1747916389612449, 1196515171062458], [0, 0, 0, 0, -67588784237838, 3617842560543851, -89558435030466, -82892899878959, -2156203329936198, -97304676273447], [0, 0, 0, 0, -1571345346657462, 1702637118791668, -1414799600636730, -1357766206621246, 3077966644998193, -1350265608454071]])
def B37 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 69299617177, -5909351165, -2199147029806, -5008144618284, -604759594, 6759495716754], [0, 0, 0, 0, 75181651220, 2055683608, 7006003758461, -6316481686162, -12514178655, -2401336958694], [0, 0, 0, 0, -838848790729, 67015884644, -13640743030138, -10498937335465, 137558280893, -12207949879855], [0, 0, 0, 0, -100548542221751, -216371991444, 2935611542805, 1019129314995, -931871773398, 2740725415442], [0, 0, 0, 0, 1964636694916, -342626512716, -1177916551668, -537738400919, -218619176325949, -821639499890], [0, 0, 0, 0, -845622393179, 421922359285863, 750948752281, 565772754974, -678198593397, 1040964790481]])
def B38 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, -5482152672, -217446963, -247881706007, -609095666502, -675175352, -224744553416], [0, 0, 0, 0, -9970371356, 400321564, -434001826473, -101473965942, -445528484, 753937465260], [0, 0, 0, 0, -4084016646, 226921102, 736614045029, -434598914215, 1763975328, 365483019644], [0, 0, 0, 0, -10985750979811, -9927172714, 54614919474, 113002906543, 32020125808, -98607580182], [0, 0, 0, 0, 57057637266, 141468197778, -41589553781, -1079018428, 19658140534735, -11789996364], [0, 0, 0, 0, -41082834839, 44627565139956, -2617179090, -4355206370, -321061056121, -26521868381]])
def B39 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -120422559, -4027523, 32308107294, 79334344497, -55693998, 31298032244], [0, 0, 0, 0, -901240375, -12292373, 93817937260, -51572733755, -149188631, 33877278514], [0, 0, 0, 0, -381274892, -98590207, -58873982086, -25204930785, 88884977, 124662221600], [0, 0, 0, 0, -1423410385252, 938435413, -8583215257, 4308175530, 612880915, -7535670231], [0, 0, 0, 0, -1229728605, -124886379604, -4328279860, -74755997, -2727567778365, -216977761], [0, 0, 0, 0, -3694336910, -5798486988658, 1492966934, 822878487, 265493280105, -3914926611]])
def B40 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 36705775, 412315, 1747511223, -12715901133, -3513735, 532040928], [0, 0, 0, 0, -39499534, 433494, 15554089752, 2393935820, 21183119, 6130409795], [0, 0, 0, 0, -39561937, -11377845, 7051074867, 216808108, 13328751, -17974967386], [0, 0, 0, 0, 248165328232, 760771, 622858870, 789564220, 639110566, -291871612], [0, 0, 0, 0, -1018323021, -13560497785, -547916063, -184506483, 396230767270, 87479310], [0, 0, 0, 0, -79168918, 858064194489, 120166077, 16167273, 29366238635, -473857247]])
def B41 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -4349690, -189756, -630867322, 2230374252, -1173894, -172256276], [0, 0, 0, 0, -5015207, -142707, -2575466635, -670735017, 4146345, 747749837], [0, 0, 0, 0, 4828582, -3025, 830272474, 489637622, -1864601, 3298948364], [0, 0, 0, 0, -63521671394, -2351253, 160766579, -73680387, -304217303, 63277432], [0, 0, 0, 0, 345143620, -1674077609, -101064958, -66459707, -72092846563, -5954440], [0, 0, 0, 0, -12759431, -172683903133, 17706435, -7689467, 4009837234, -1188309]])
def B42 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 0, -14476, -44109228, -523395415, -208415, -4908940], [0, 0, 0, 0, 0, 15858, 700145751, -58607511, 322554, -42382599], [0, 0, 0, 0, 0, -158798, -68646906, 16637040, 358, -1157029035], [0, 0, 0, 0, 0, 234517647, 8539941, 6236643, -17475130870, -454592], [0, 0, 0, 0, 0, -56150057156, 2212418, 1595288, -753536781, 7597849]])
def B43 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 0, 19498475, 234096788, -43122], [0, 0, 0, 0, 0, 0, 350383571, -29184324, -255838], [0, 0, 0, 0, 0, 0, 5436718, 899826, 7343226183]])
def B44 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 0, 0, 0, 171253587]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 7106059210, 10998822971977, 3920964296243, -15054953409, -13945127903258], [0, 0, 0, 0, 0, -3078572727, 15032683067916, -17089791535137, -32425915673, 7051482381133], [0, 0, 0, 0, 0, 48422754622, -21583386290703, -29423368429571, 169798983665, -25296435909577], [0, 0, 0, 0, 0, -111677353256244, 1934452339533, 1005572531121, 614157113499643, 1088539331667], [0, 0, 0, 0, 0, -1348050883657309, -1294824860630, -1161417536401, -245118312438029, -1770117198632]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -32495178, -1219348432228, -903929629274, -1092834185, 1129158508365], [0, 0, 0, 0, 0, 571935299, -303684601191, 1767318502165, -327342589, 1086857042549], [0, 0, 0, 0, 0, -718016120, -1898665312004, 626306191887, -2837285672, -1548941941040], [0, 0, 0, 0, 0, 703133901646, 54709266399, -6029828019, -44327220970625, 11371002357], [0, 0, 0, 0, 0, -133630762867903, 27303895948, 22139240330, -2119656671271, 41310842490]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -12219722, 33117184839, 162483371720, -65403812, 38205992420], [0, 0, 0, 0, 0, 68751077, -179121759745, 68897828242, 227310411, -137746122280], [0, 0, 0, 0, 0, -88860780, -167762049561, -15303283457, 184089556, 210499619133], [0, 0, 0, 0, 0, -85366242478, -5648296880, -571600200, -4592741267741, -562600691], [0, 0, 0, 0, 0, -12976953620918, -87109718, 484655313, 241206098873, -5723253249]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, -2660474, -3742304189, 23728628141, 8677084, -3229764022], [0, 0, 0, 0, 0, 58320, 29464907949, 5779348794, 42900505, 8319413392], [0, 0, 0, 0, 0, 14199253, -10078258624, 2986574037, -5080559, 33619525024], [0, 0, 0, 0, 0, -1458141821, 760393014, 350400234, -590439051672, 108207522], [0, 0, 0, 0, 0, -1644732147619, -164142328, -122364473, 4061648901, 656933296]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 77857, -261157276, 2988388392, -1684633, -379232846], [0, 0, 0, 0, 0, 393591, 3541816797, 84056923, -3106774, -1776668976], [0, 0, 0, 0, 0, -659357, 1999438066, 684662246, -3424239, 4018308647], [0, 0, 0, 0, 0, 269793932, 79873772, 55252597, 81135171586, 20026352], [0, 0, 0, 0, 0, -249780449930, 6454269, 1978157, 830583102, -43826808]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, -3815, -32433130, -512299002, -264855, -13246313], [0, 0, 0, 0, 0, 3097, 654899089, -38726317, 338014, -105770031], [0, 0, 0, 0, 0, -101312, -134396755, 30312151, -234113, -843247073], [0, 0, 0, 0, 0, 165312107, 8368674, 6895523, -14511100399, 2922967], [0, 0, 0, 0, 0, -51458893299, 1558467, 429541, -586223232, 6112370]])
def B51 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -2430, -4486759, -103856560, 42228, -3172599], [0, 0, 0, 0, 0, 4412, -156671856, 6639920, -50592, 4207097], [0, 0, 0, 0, 0, -23326, -6605811, 8195270, -6145, -258934084], [0, 0, 0, 0, 0, -2367194, 1115778, -1535039, -3656122884, 9936], [0, 0, 0, 0, 0, -15970793363, -399034, 350544, 10340190, 1459776]])
def B52 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 0, -1189920, 46949889, 8247], [0, 0, 0, 0, 0, 0, 77139228, 1955047, 26995], [0, 0, 0, 0, 0, 0, -527771, -281864, 1528521141]])
def B53 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 142280220313, 4468342943038, 2241865404, 1384513410057], [0, 0, 0, 0, 0, 0, 4587159286036, 1694704445612, -3185404405, -5940842091466], [0, 0, 0, 0, 0, 0, 6686364587234, -1665405943116, 30642667346, 4687711020181], [0, 0, 0, 0, 0, 0, -319861943055, 43379540833, 117696707440983, -297710958265]])
def B54 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -85587577237, -515742529596, 10202205, -123312559389], [0, 0, 0, 0, 0, 0, 998475777395, -200015308285, -1371911231, 143531724807], [0, 0, 0, 0, 0, 0, -215933917064, -242518481683, -159523492, 1164182749150], [0, 0, 0, 0, 0, 0, 17086611949, -3588547223, 13404331515693, 4258434332]])
def B55 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -9102275513, 53799330818, 10891982, 886850805], [0, 0, 0, 0, 0, 0, 49166957100, 7268096328, 46643639, 63722062963], [0, 0, 0, 0, 0, 0, -75701994824, -13796757423, -105080985, 59984212963], [0, 0, 0, 0, 0, 0, -1599523831, -556013280, 1386636695118, 282588087]])
def B56 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 640997497, -6709127266, 3259107, 1072763698], [0, 0, 0, 0, 0, 0, 9965280662, 907850614, -9938779, -276670675], [0, 0, 0, 0, 0, 0, -137557708, -1694378429, 2603319, -10514556821], [0, 0, 0, 0, 0, 0, -156806112, -99119384, -165638333519, -22986591]])
def B57 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -56157553, -839689773, -507003, 9499020], [0, 0, 0, 0, 0, 0, 1393853296, -95092492, 679773, -165539029], [0, 0, 0, 0, 0, 0, 188878214, 5324402, 280466, 1587313893], [0, 0, 0, 0, 0, 0, -12256941, -12922823, 22713124301, -2511408]])
def B58 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, 6537332, 151878255, -77314, 6035981], [0, 0, 0, 0, 0, 0, -253384697, 10369626, 104834, 13510214], [0, 0, 0, 0, 0, 0, 16920340, -13759923, -21611, 327903223], [0, 0, 0, 0, 0, 0, -1844368, -2057914, -4219595144, -269286]])
def B59 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, -1001433, 32498321, 20605, 405406], [0, 0, 0, 0, 0, 0, 60034989, 1831349, 8435, 1492428], [0, 0, 0, 0, 0, 0, -2254020, -1219210, -7078, 92167231], [0, 0, 0, 0, 0, 0, -129580, -674723, 1056510775, 69045]])
def B60 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, -2709351471402, 2999003376], [0, 0, 0, 0, 0, 0, 0, 70418482846, 63617274206828]])
def B61 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, -336107852473, 39474545], [0, 0, 0, 0, 0, 0, 0, 926384509, 7887743968495]])
def B62 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, -29398791356, 18646169], [0, 0, 0, 0, 0, 0, 0, 416491065, 656667528805]])
def B63 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, -3358063631, -1562075], [0, 0, 0, 0, 0, 0, 0, -37144270, 79850720660]])
def B64 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, -455671233, 199937], [0, 0, 0, 0, 0, 0, 0, 5099382, 11621856887]])
def B65 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, -87449693, -37239], [0, 0, 0, 0, 0, 0, 0, -928572, 2180616351]])
def data : Cert := ⟨⟨7007708479327259985984583041345480028, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65],
  [], (fun a => Int.ofNat ((19534431526125303337658037590047402927366413412347120784294912588522147217488164134221161765310469334172241492015285269943520340958601449504740132374832392309286104147592498707699215267417092406838320055344768222329020046418699234620685314791760218709208634585460675452643273662698780999411840089209433303625403451853529218818554797160903715381666425582669183828917247518458035932102270347879362596346274213163851199606130073188631776922396975845833275940079516534594764875975959885924305616845966340585853022611322464892764445795421984146745113139707716353808998259487717251930781808910184086173717196995919532305949663921637767175546601472 >>> (133 * (a))) % 10889035741470030830827987437816582766592) - 5444517870735015415413993718908291383296), [(2, ![0, 1, 2, 3], ![0, 3, 9, 3], 5, [], 390468076360212789439750383311638442803200), (3, ![0, 0, 1, 1], ![3, 12, 0, 0], 9, [], 50254251931959594698124267853524460634112), (8, ![0, 1, 2, 3], ![2, 0, 7, 6], 1, [], 35672001297969870773728736100190745788416), (1, ![0, 1, 2, 3], ![0, 4, 9, 2], 38, [(1, true, 12)], 29076967670313312634768943901952335413248), (5, ![0, 1, 2, 3], ![0, 0, 9, 6], 1, [], 17305522068524032775575140281096809218048), (0, ![0, 1, 2, 3], ![0, 6, 9, 0], 555, [(1, true, 223), (2, false, 90), (1, true, 33), (1, true, 11)], 688050527239988993753666505155662577664), (1, ![0, 1, 2, 3], ![0, 6, 9, 0], 154, [(2, false, 56), (2, false, 18)], 1258743970150396699492903789701556600832), (1, ![0, 1, 2, 3], ![1, 5, 8, 1], 308, [(1, true, 111), (1, true, 35), (3, false, 18)], 861830392886134965030669913704370274304), (0, ![0, 0, 1, 0], ![6, 9, 0, 0], 727, [(1, false, 292), (1, false, 105), (1, false, 33), (1, false, 9)], 417303823582041656011970183485357817856), (0, ![0, 0, 1, 1], ![9, 6, 0, 0], 727, [(0, false, 292), (0, false, 105), (0, false, 33), (0, false, 9)], 417303823582035838056463288082454544384), (0, ![0, 1, 2, 1], ![0, 6, 9, 0], 727, [(2, false, 292), (2, false, 105), (2, false, 33), (2, false, 9)], 417303823582035838056463288082454544384), (0, ![0, 1, 2, 2], ![0, 9, 6, 0], 727, [(1, false, 292), (1, false, 105), (1, false, 33), (1, false, 9)], 417303823582035838056463288082454544384)], []⟩

theorem solution : CWBounds.UpperBound 31 12 15 1426 := by
  apply MomentCuts.proof 1426 data
  decide +kernel

#print axioms solution
