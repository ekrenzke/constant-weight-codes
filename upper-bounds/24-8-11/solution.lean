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

abbrev Col := ℤ × ℤ × ℤ
def colpeak (a b : ℤ) : ℕ → ℤ
 | 0 => 0
 | k+1 => max (colpeak a b k) (a*(k+1:ℤ)-b*(k+1:ℤ)^2)
private lemma colpeak_ge (a b : ℤ) (u k : ℕ) (h : u ≤ k) : a*u-b*(u:ℤ)^2 ≤ colpeak a b k := by
  induction k with
  | zero => simp [show u=0 by omega,colpeak]
  | succ k ih =>
    rw [colpeak]
    rcases eq_or_lt_of_le h with h|h
    · subst u;simpa using le_max_right (colpeak a b k) (a*(k+1:ℤ)-b*(k+1:ℤ)^2)
    · exact (ih (by omega)).trans (le_max_left _ _)

def okCol (n d w : ℕ) (p : Counts) (Q : Dir) (S v e : ℤ) (k : ℕ) : Col → Bool
 | (L,U,b) =>
   let P := mass4 (fun i => colpeak (U*Q i-b) L k) p
   let H := 2*(w:ℤ)*k^2-d*k*((k:ℤ)-1)
   let M := (L*H+2*b*w*k+2*P)/(2*U)
   decide (0 ≤ L ∧ 0 < U ∧ S*(2*M-mass4 Q p*k) ≤ v*k+e)

private lemma col_bound (hc : IsCode n d w C) (hx : X.card = w) (hy : Y.card = w) (Q : Dir)
    (S v e : ℤ) (hs : 0 < S) (z : Col) (ok : okCol n d w (sizes n w (I X Y)) Q S v e C.card z) :
    S*(∑ u, Q (bucket X Y u)*(∑ Z ∈ C, sign Z u)) ≤ v*C.card+e := by
  obtain ⟨L,U,b⟩ := z
  simp only [okCol,decide_eq_true_eq] at ok
  obtain ⟨hl,hu,h⟩ := ok
  let j u := (C.filter fun Z => u ∈ Z).card
  let k : ℤ := C.card
  have f u : (∑ Z ∈ C, sign Z u) = 2*(j u:ℤ)-k := by
    have g (X : Finset (Fin n)) : sign X u = 2*(if u ∈ X then 1 else 0) - 1 := by by_cases a : u ∈ X <;> simp [sign,a]
    simp only [g,sum_sub_distrib,←mul_sum];simp [j,k]
  have a : (∑ u, (j u:ℤ)) = w*k := by
    have r := sign_sum hc
    simp only [f,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at r
    unfold k at *;linarith only [r]
  have c : 2*∑ u,(j u:ℤ)^2 ≤ 2*(w:ℤ)*k^2-d*k*(k-1) := by
    have r := sign_sq hc
    have g u : (∑ X ∈ C, sign X u)^2 = 4*(j u:ℤ)^2-4*k*j u+k^2 := by rw [f];ring
    simp only [g,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,a] at r
    unfold k at *;linarith only [r]
  let W u := Q (bucket X Y u)
  have g u : W u*(∑ Z ∈ C, sign Z u) = 2*(W u*j u)-W u*k := by rw [f];ring
  change S*(∑ u, W u*(∑ Z ∈ C, sign Z u)) ≤ _
  simp only [g,sum_sub_distrib,←sum_mul,←mul_sum]
  rw [mass_eq hx hy Q] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) hs.le
  refine mul_le_mul_of_nonneg_left ?_ (by decide : (0:ℤ) ≤ 2)
  apply (Int.le_ediv_iff_mul_le (by omega : (0:ℤ)<2*U)).mpr
  have r (u : Fin n) (_ : u ∈ univ) : U*(W u*j u)-b*j u-L*(j u:ℤ)^2 ≤ colpeak (U*W u-b) L C.card := by
    convert colpeak_ge (U*W u-b) L (j u) C.card (card_filter_le _ _) using 1;ring
  have m := sum_le_sum r
  simp only [sum_sub_distrib,←mul_sum,a] at m
  rw [mass_eq hx hy]
  change _ ≤ _+2*∑ u,colpeak (U*W u-b) L C.card
  unfold k at *;linarith only [m,mul_le_mul_of_nonneg_left c hl]
def okBig (n m t T B D S v e K : ℤ) : Bool :=
  let A := n*v-S*m*t
  let E := n*e
  let U := A^2-S^2*T*B
  let V := 2*A*E-S^2*T*D
  decide (0 ≤ A ∧ 0 ≤ U ∧ 0 ≤ 2*U*K+V ∧ 0 ≤ U*K^2+V*K+E^2)

private lemma sub_bound (n m t T B D S v e k R : ℤ) (K : ℕ)
   (hn : 0<n) (hs : 0<S) (he : 0≤e)
   (hbig : okBig n m t T B D S v e K)
   (hk : 0 ≤ k) (hR : (n*R-m*t*k)^2 ≤ T*(B*k^2+D*k)) (p : ¬ k < K) :
   S*R ≤ v*k+e := by
  simp only [okBig,decide_eq_true_eq] at hbig
  obtain ⟨ha,hu,hv,hy⟩ := hbig
  have h := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (le_of_not_gt p))
  have g := mul_le_mul_of_nonneg_right hu (sq_nonneg (k-(K:ℤ)))
  have b : S*(n*R-m*t*k) ≤ (n*v-S*m*t)*k+n*e := by
    apply sq_ineq (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hR (sq_nonneg S), h,g,hy]
  apply le_of_mul_le_mul_left _ hn
  linarith only [b]

abbrev Clip := ℕ × Dir × ℤ × ℕ × ℕ × ℕ × List Col × ℕ

def okClip (n d w : ℕ) : Clip → Bool
 | (a,Q,v,e,S,K,zs,r) =>
   if K = 0 then decide (S=1 ∧ 0 ≤ v) && okOldClip n d w (a,Q,v.toNat,e,r)
   else
    let p := sizes n w a
    let m := mass4 Q p
    let T := n * norm4 Q p - m^2
    let t := 2*(w:ℤ)-n
    let B := n*((n:ℤ)-2*d)-t^2
    let D := 2*(d:ℤ)*n
    decide (0 < (n:ℤ) ∧ 0 < (S:ℤ) ∧ 0 ≤ T) && okBig n m t T B D S v e K &&
      (List.range K).all fun j => okCol n d w p Q S v e j (zs.getD j (0,0,0))

private lemma clip_est (hc : IsCode n d w C) (hx : X.card = w) (hy : Y.card = w) (Q : Dir) (v : ℤ) (e S K r : ℕ) (zs : List Col)
    (ok : okClip n d w (I X Y,Q,v,e,S,K,zs,r)) :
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
  by_cases lt : C.card < K
  · exact col_bound hc hx hy Q S v e hs _ (List.all_eq_true.mp hsmall C.card (List.mem_range.mpr lt))
  refine sub_bound _ _ _ _ _ _ _ _ _ _ _ _ hn hs (by simp) hbig (by simp) ?_ (by omega)
  · have c := centered n W f hn
    rw [g,l,i,←mul_assoc (mass4 _ _) _ _] at c
    refine c.trans (mul_le_mul_of_nonneg_left ?_ hT)
    have p : ∑ u, f u ^ 2 ≤ ((n:ℤ)-2*d)*C.card^2 + 2*d*C.card := sign_sq hc
    linarith only [mul_le_mul_of_nonneg_left p hn.le]
def charge (n w a b c t : ℕ) : Clip → ℤ
 | (p,Q,v,e,S,K,zs,r) => if c=p then (r:ℤ) * ((if a=w then (e:ℤ) else 0) -
   max 0 ((S:ℤ)*dotval n w a b c t Q - v)) else 0

lemma charge_nn (hc : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) (z : Clip)
   (ok : okClip n d w z) : 0 ≤ ∑ Z ∈ C, charge n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) z := by
  obtain ⟨a,Q,v,e,S,K,zs,r⟩ := z
  by_cases h : I X Y = a
  · subst a
    let f Z := (S:ℤ)*dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q
    let A := C.filter fun Z => (v:ℤ) < f Z
    have s : A ⊆ C := filter_subset _ _
    have b := clip_est (subcode hc s) (hc.1 X hx) (hc.1 Y hy) Q v e S K r zs ok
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

def lastSum (a b t : ℕ) (f : ℕ → ℤ) :=
  sigma (fun j => if j ≤ a ∧ t-j ≤ b then bin a j * bin b (t-j) * f j else 0) t

lemma lastSum_eq : lastSum = oneSum := by
  funext a b t f
  rw [lastSum,oneSum,sigma_eq,sigma_eq]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : a < j
  · simp [not_le.mpr h,bin_eq,Nat.choose_eq_zero_of_lt h]
  by_cases k : b < t-j
  · simp [not_le.mpr k,bin_eq,Nat.choose_eq_zero_of_lt k]
  simp [le_of_not_gt h,le_of_not_gt k]

def smartFour (a b c z t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  roll a t fun j => roll b (t-j) fun k => lastSum c z (t-j-k) fun l => f j k l (t-j-k-l)

lemma smartFour_eq : smartFour = four := by
  unfold smartFour four
  rw [lastSum_eq]

def hit0 (s m a b t : ℕ) (f : ℕ → ℕ → ℤ) :=
  smartFour t (a-t) (b-t) (m+t-a-b) s fun i j k _ => f (i+j) (i+k)

lemma hit0_eq (R X Y : Finset (Fin n)) (s : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ T ∈ R.powersetCard s, f (I T X) (I T Y) = hit0 s R.card (I R X) (I R Y) (I R (X ∩ Y)) f := by
  rw [hit0,smartFour_eq]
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
  rw [j,b,c,z,card_sdiff_of_subset m]
  change _ = four (R ∩ A).card ((R ∩ X).card-(R ∩ A).card) ((R ∩ Y).card-(R ∩ A).card) (R.card+(R ∩ A).card-(R ∩ X).card-(R ∩ Y).card) s _
  rw [e];congr 1 <;> omega


def hit (s m a b t : ℕ) (f : ℕ → ℕ → ℤ) :=
  if s ≤ m ∧ m < 2*s then hit0 (m-s) m a b t fun i j => f (a-i) (b-j)
  else hit0 s m a b t f

lemma hit_eq (R X Y : Finset (Fin n)) (s : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ T ∈ R.powersetCard s, f (I T X) (I T Y) = hit s R.card (I R X) (I R Y) (I R (X ∩ Y)) f := by
  unfold hit
  split
  · rename_i h
    rw [←hit0_eq]
    have inv (T : Finset (Fin n)) (h : T ⊆ R) : R \ (R \ T) = T := by
      ext i; have := @h i; simp; tauto
    refine sum_bij' (fun S _ => R \ S) (fun S _ => R \ S) ?_ ?_ ?_ ?_ ?_
    · intro T ht
      obtain ⟨u,v⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset u,v]⟩
    · intro T ht
      obtain ⟨u,v⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset u,v];omega⟩
    · exact fun S hs => inv _ (mem_powersetCard.mp hs).1
    · exact fun S hs => inv _ (mem_powersetCard.mp hs).1
    · intro S hs
      have aux (A : Finset (Fin n)) : I R A - I (R \ S) A = I S A := by
        have e : (R \ S) ∩ A = (R ∩ A) \ (S ∩ A) := by ext; simp;tauto
        have v : S ∩ A ⊆ R ∩ A := inter_subset_inter (mem_powersetCard.mp hs).1 (Subset.refl _)
        have := card_le_card v
        unfold I;rw [e,card_sdiff_of_subset v];omega
      rw [aux,aux]
  · exact hit0_eq _ _ _ _ _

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
abbrev AuxH := ℕ × ℤ × (ℕ → ℤ)
abbrev Hole := ℕ × ℕ × ℕ × Route × AuxH
def okHole (n d w : ℕ) : Hole → Bool
  | (s,j,q,r,_) => decide (j ≤ s) && chk d r (quad s 0 0 (n-s)) (quad j 0 0 (w-j)) (q+1)

lemma hcap (hc : IsCode n d w C) (s : ℕ) (j : ℕ) (q : ℕ) (r : Route) (vs : AuxH)
    (ok : okHole n d w (s,j,q,r,vs)) (J : Finset (Fin n)) (hj : J.card = s) :
    (C.filter fun Z => I J Z = j).card ≤ q := by
  let A := C.filter fun Z => I J Z = j
  have sub : A ⊆ C := filter_subset _ _
  let b := j
  have e (Z) (hz : Z ∈ A) : I J Z = b := (mem_filter.mp hz).2
  have g (i) (Z) (hz : Z ∈ A) : I (part4 J J i) Z = quad b 0 0 (w-b) i := by
    change (fun u => I (part4 J J u) Z) i = _
    rw [part4_val,inter_self,e Z hz,hc.1 Z (sub hz),Nat.sub_self,show w+b-b-b = w-b by omega]
  have f : (fun i => (part4 J J i).card) = quad s 0 0 (n-s) := by
    funext i; fin_cases i <;> simp [part4,quad,hj,card_sdiff_of_subset]
  have k : A.card < q+1 := checked (P:=part4 J J) (t:=r) (subcode hc sub) g (fun X _ Y _ => le_of_eq (part4_exact J J (X \ Y))) (by rw [f];simp only [okHole,Bool.and_eq_true] at ok;exact ok.2)
  exact Nat.le_of_lt_succ k

def hg (m : ℕ) (vs : AuxH) (i j : ℕ) : ℤ :=
  let t := vs.2.1
  let r := vs.2.2
  (vs.1:ℤ)*(2*(m:ℤ)^2*r i*r j - (m:ℤ)*(2*t+1)*(r i+r j)+2*t*(t+1))

def hole (n w m a b c t : ℕ) : Hole → ℤ
  | (s,j,q,_,vs) => (q:ℤ)*hit s n w w c (hg m vs) - (m:ℤ)*
    meas j (s-j) n w (min a b) (max a b) c t (fun p u r v => hg m vs (p+u) (r+v))

def sel (Z : Finset (Fin n)) (s j : ℕ) := (univ.powersetCard s).filter fun J => I J Z = j

lemma sel_eq (Z X Y : Finset (Fin n)) (s j : ℕ) (js : j ≤ s) (f : ℕ → ℕ → ℤ) :
    ∑ J ∈ sel Z s j, f (I J X) (I J Y) =
    ∑ p ∈ marks Z j (s-j), f (I p.1 X + I p.2 X) (I p.1 Y + I p.2 Y) := by
  have d : Disjoint Z (univ \ Z) := disjoint_left.mpr (by simp)
  have e := split_sum _ _ d s (fun J => if I J Z = j then f (I J X) (I J Y) else 0)
  rw [union_sdiff_self_eq_union,union_eq_right.mpr (subset_univ Z)] at e
  rw [sel,sum_filter,e,marks,sum_product,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · refine sum_congr rfl fun U hu => sum_congr rfl fun V hv => ?_
    obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
    have v := (mem_powersetCard.mp hv).1
    have h (T : Finset (Fin n)) : I (U ∪ V) T = I U T + I V T := by
      rw [I,I,I,union_inter_distrib_right,card_union_of_disjoint (((d.mono u v).mono_left inter_subset_left).mono_right inter_subset_left)]
    have z : I (U ∪ V) Z = j := by simp [I,union_inter_distrib_right,inter_eq_left.mpr u,disjoint_iff_inter_eq_empty.mp (d.symm.mono_left v),cu]
    rw [if_pos z,h,h]
  · intro i _ ij
    refine sum_eq_zero fun U hu => sum_eq_zero fun V hv => ?_
    obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
    have v := (mem_powersetCard.mp hv).1
    simp [I,union_inter_distrib_right,inter_eq_left.mpr u,disjoint_iff_inter_eq_empty.mp (d.symm.mono_left v),cu,ij]

lemma hole_nn (hc : IsCode n d w C) (p : Hole) (ok : okHole n d w p) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, hole n w C.card (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) p := by
  obtain ⟨s,j,q,r,vs⟩ := p
  let G (J X Y : Finset (Fin n)) := hg C.card vs (I J X) (I J Y)
  let S (J : Finset (Fin n)) := ∑ X ∈ C, ∑ Y ∈ C, G J X Y
  have ne (J) : 0 ≤ S J := by
    let u := ∑ X ∈ C, vs.2.2 (I J X)
    have p := int_sq vs.2.1 u
    have g : 0 ≤ (vs.1:ℤ)*(2*(C.card:ℤ)^2)*(u*u-((2*vs.2.1+1)*u-vs.2.1*(vs.2.1+1))) := mul_nonneg (by positivity) (sub_nonneg.mpr p)
    refine le_trans g (le_of_eq ?_)
    unfold S G hg u
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul]
    ring
  have eq (Z X Y) (hz : Z ∈ C) (hx : X ∈ C) (hy : Y ∈ C) :
      hole n w C.card (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) (s,j,q,r,vs) =
      (q:ℤ)*(∑ J ∈ univ.powersetCard s, G J X Y) - C.card*(∑ J ∈ sel Z s j, G J X Y) := by
    have u := hit_eq (univ : Finset (Fin n)) X Y s (hg C.card vs)
    simp only [I,univ_inter,card_univ,Fintype.card_fin,hc.1 X hx,hc.1 Y hy] at u
    rw [hole,show (∑ J ∈ univ.powersetCard s, G J X Y) = hit s n w w (I X Y) (hg C.card vs) from u]
    have h (X Y) (hx : X ∈ C) (hy : Y ∈ C) :
        (∑ J ∈ sel Z s j, G J X Y) = meas j (s-j) n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) (fun p u r v => hg C.card vs (p+u) (r+v)) := by
      exact (sel_eq Z X Y s j (by simp only [okHole,Bool.and_eq_true,decide_eq_true_eq] at ok;exact ok.1) (hg C.card vs)).trans (meas_eq (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy) j (s-j) (fun p u r v => hg C.card vs (p+u) (r+v)))
    rcases le_total (I Z X) (I Z Y) with a|a
    · rw [min_eq_left a,max_eq_right a,h X Y hx hy]
    have e (J) : G J X Y = G J Y X := by
      unfold G hg;ring
    rw [min_eq_right a,max_eq_left a,sum_congr rfl (fun J _ => e J),h Y X hy hx,show I Y X = I X Y by simp [I,inter_comm],inter_comm Y X]
  simp_rw [sum_congr rfl (fun Z hz => sum_congr rfl (fun X hx => sum_congr rfl (fun Y hy => eq Z X Y hz hx hy)))]
  have f (P : Finset (Finset (Fin n))) : (∑ X ∈ C, ∑ Y ∈ C, ∑ J ∈ P, G J X Y) = ∑ J ∈ P, S J := by
    unfold S
    rw [sum_comm (s:=P)]
    exact sum_congr rfl (fun X _ => sum_comm)
  simp only [sum_sub_distrib,← mul_sum,f,sum_const,nsmul_eq_mul]
  have z (Z) : (∑ J ∈ sel Z s j, S J) = ∑ J ∈ univ.powersetCard s, if I J Z = j then S J else 0 := by
    rw [sel,sum_filter]
  simp_rw [z]
  rw [sum_comm (s:=C),mul_left_comm,← mul_sub]
  apply mul_nonneg (by positivity)
  rw [mul_sum,← sum_sub_distrib]
  apply sum_nonneg;intro J hj
  rw [← sum_filter,sum_const,nsmul_eq_mul,← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hcap hc s j q r vs ok J (mem_powersetCard.mp hj).2)) (ne J)

def holes (n w m a b c t : ℕ) : List Hole → ℤ
  | [] => 0
  | h::hs => hole n w m a b c t h + holes n w m a b c t hs
lemma holes_nn (hc : IsCode n d w C) (hs : List Hole) (ok : hs.all (okHole n d w)) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, holes n w C.card (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) hs := by
  induction hs with
  | nil => simp [holes]
  | cons p hs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [holes,sum_add_distrib]
    exact add_nonneg (hole_nn hc p ok.1) (ih ok.2)
lemma holes_sw (n w m a b c t : ℕ) (hs : List Hole) : holes n w m a b c t hs = holes n w m b a c t hs := by
  induction hs with
  | nil => rfl
  | cons p hs ih => obtain ⟨s,j,q,r,vs⟩ := p;rw [holes,holes,hole,hole,ih,min_comm,max_comm]

structure Cert where
  p : Pair
  blocks : Blocks
  ms : List Mark
  e : ℕ → ℤ
  cs : List Cell
  ps : List Clip
  hs : List Hole

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  tri n w a b c t s.blocks + terms n w a b c t s.ms + (s.e a + s.e b) + fees w a b c t s.cs + clipping n w a b c t s.ps + holes n w m a b c t s.hs +
    if c=w then val n w m s.p a - 2*m*s.e a else 0

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (ok : s.cs.all (ok1 n d w)) (okp : s.ps.all (okClip n d w)) (okh : s.hs.all (okHole n d w)) :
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
  have b5 := holes_nn hc s.hs okh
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
    unfold F; rw [holes_sw,clipping_sw,fees_sw,tri_sw,terms_sw _ _ _ _ _ _ g]; split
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

lemma reject (s : Cert) (ok : s.cs.all (ok1 n d w)) (okp : s.ps.all (okClip n d w)) (okh : s.hs.all (okHole n d w)) (hc : IsCode n d w C) (hne : 0 < C.card)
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
  have p := posF hc hne s ok okp okh
  have q : 0 < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : 0 < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  exact (not_lt_of_ge g) (add_pos (add_pos p q) u)
end MomentCuts
namespace MomentCuts
open CWBounds Finset

def check (n d w m : ℕ) (s : Cert) : Bool :=
  (s.cs.all (ok1 n d w) && (s.ps.all (okClip n d w) && s.hs.all (okHole n d w))) && (allowed w d).all fun a => (allowed w d).all fun b =>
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
  simp only [Bool.and_eq_true] at ok
  apply reject s ok.1 ok.2.1 ok.2.2 hc (by omega)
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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-21012807331374980, -14942061422063566, 177443689518215364608, 1274539421779450920960, 1260516283021049200640, 5714549228895356321792, 561041314952591179776, 2105451645370875248640, 0, 0, 0, 5230321350353995776], [27664517240788971520, 37682541447713251328, -398755376941716002045952, 1090422523048005694652416, -3497443053401210095665152, 893032648032512381026304, -1625603727707808766885888, -523253104427161821904896, 0, 0, 0, -1914867362766334459904], [746657201326959389310976, 1039324292741920563658752, -24868050324094570159144960, 28784311615699226692943872, -78587935142072377526976512, 7084829237333980715417600, 212593708965194372680253440, -44158406061042160227057664, 0, 0, 0, 51822220871191450615808], [-23742076828760001468170240, -45476285489637032368013312, 243772115990038342933676032, -716250299669690756087414784, -223999460105607886611152896, 190763623113617585748312064, 40497998174870963878887424, 18589598708191580225798144, 0, 0, 0, -278973259313359578202112], [18208621653753826623094784, 112727319384605665957773312, -374459401327501389984694272, -92904299370895283085901824, -324109314485441483801362432, -369431577646013645284442112, 120791634376974008764596224, 1252352932094336418732572672, 0, 0, 0, 15954134161397519482880], [219045596060014838298968064, -1044688956424346892089950208, 2957328549547507759764733952, 1068816172843280313811468288, -374961004582742534792413184, -555252402997091157382529024, 245368304006652587021434880, 769893976482339291140194304, 0, 0, 0, 1281904646467779574104064], [-3441757983924487500840566784, 9939111732188308684163514368, 3403611240793239389204381696, 691435195653450088205778944, -318360724576307351274913792, -227868003701163446000156672, 170048333173161436022571008, 58374913761459125469839360, 0, 0, 0, 3353994543807938898690048], [28054430316818629391344992256, 9196583140977458205119479808, 1698934874700129793241776128, -783654901542468962463252480, -190796827639690180792680448, 429633486518936872085880832, -69272979639984108576178176, -701808848771601719497850880, 0, 0, 0, -20819221380193832312766464], [6588659335962613980344614912, 332947693124595113760129024, -2747192037264328931393142784, -4725368964493597849753223168, -4740359000812712454074138624, -4395057250143169491771588608, -4254301456218890352705142784, -3526184844692143139192832000, 0, 0, 0, 9064912547015819798801811505152]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-275157365142252704, -3830873695145466880, -15762592744992982171648, 76010533386797226917888, -148803229807991129636864, 147768619102271730352128, -74232022801324665995264, 14646227552232988999680], [-1315720505310698274816, -28748812213761972633600, 2764118341684433975771136, -3386718972010440857485312, 1707623139458227762102272, 6743739936780451059859456, 4042841697186426508017664, -9648157201399682305097728], [-546330250007726008565760, -1002159181417191552581632, -694558725105870543257600, -4018611975895538817040384, -45064751337540290030338048, -29482857730321462698442752, 24286483320946973304946688, -17192125891127719917256704], [-1147144276641910827778048, -6197536431680256336723968, -2616147968169332306870272, 93110399190226545198235648, 21565336484022330496909312, 23382875874716965966708736, 105305676150521169216274432, 30871933039387111944355840], [-16200848673759547147419648, -12171632829676673866661888, 56351873819053917133078528, -158669224924289767047168000, -44065197213400969091481600, 72866257924381332276772864, 88995542433577188955521024, 152302845036064721235607552], [7347102588575292286042112, 286209553334795890983960576, -711439583020433267717308416, -174033451998750986244980736, 25276394866240313001771008, 104730724554175542953246720, 128262956939720378401423360, -12163203677654401465450496], [-763332585911669390175109120, 1471867300684335928678809600, 531724810110428839613038592, 147665708785229295588999168, -29327342350009867647844352, -66105610166248053577613312, -28056235340972660583563264, 33066618018351737091391488], [-4085942947897605526632005632, -1828253836879351959412277248, -781567426314758667699748864, -24431152188807014481133568, 119514110288430020169826304, 15436966269432787221086208, -112056010316918852117594112, -224343783600415540963704832]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[337745842820241856, -2521964065122109440, -1756982165799274283008, 10930975892497391157248, -30241108329787815886848, 38932878050125722681344, -25086872681269858140160, 6220379931722624532480], [-7958144226841935872, -272314267688317419520, -334904498259930145357824, 732839081557649073897472, -622971557233456891035648, -488658939247142079823872, 331772464118278664486912, -14530646314321887363072], [-105407269074631278592, 977095144249092210688, -509285915303245495926784, 940114865930651620605952, 1014263166924736151158784, -88310637144233323003904, -795202112415838890885120, 480729271969341136437248], [114576536617851448983552, -357050962718254014922752, 925673453554315571494912, -3343788121247525189451776, -3408548802578661582569472, -7021765806523350742204416, -8446418053470383457173504, -549586388157994585030656], [876771204982359485054976, 6099406475286864845602816, -176723850680475886551040, -9609908895486247000080384, -5609568838651388576661504, -3955827602391382708191232, 6463130394480360892137472, 40393380300681553383522304], [-4715230470793822881185792, 39846737231083430515572736, -102461037776082846844190720, -43834537996063657768779776, -2610210637254953868984320, 8106251689260596879949824, -247839627991303126515712, -16320344865222580085194752], [55722614020517278083186688, 299476532696742149612371968, 97025650351870934832381952, 49475377440773057147830272, 6034483344337220101210112, -8698217880467319983964160, -13977904805999391461605376, -32012702068380859036073984], [-670066126633678671047557120, 101675710622643810790801408, 59009331718700111853780992, 22939959051318324486995968, -941397346521623031709696, -10137978271588192150880256, -7518626091478226290343936, 4986495366574408013447168]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 120622645256176400, -1528768463592780201984, -3157707870937266782208, 15383346494412928581632, -11445090187502382219264, -1634902770337087488000, 1937905651940472389632], [0, 9202783149367073792, 28769171843098704084992, -55470350265321984622592, 28745273942362885718016, 65352415698246717931520, -86438017575137996439552, 17168156750526910824448], [0, -851078536807201243136, 67926036701826437349376, 133383331358262559768576, -277323676530314804461568, -343062725155952196059136, -391567125236330210000896, 115917449567851564236800], [0, 436968140451782791790592, 2046020535298092181749760, -5301510197029436949266432, -2138605610115633730551808, -2091081007451895572201472, 1579437820714310801817600, -1065198323080506655113216], [0, 4126446602073267549241344, -15950484516824684490129408, -5856499617032230670434304, -3205813784488798389796864, 284190319255675325120512, -1691521665241718393405440, 3573468205758463225102336], [0, -918438509215869929783296, -5675325305635290233176064, 637993448785757515808768, 1037079216929950790582272, -1275036880752657664311296, -8085984321999687051640832, -26021911735385102338752512], [0, -56637520257890271113510912, -10327196979054490450657280, -7525377516869000338866176, -3674652620576602988740608, -867366759825691736276992, 278202549154862287814656, 3876449155161457868931072]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 319190988773662720000, -231125121784114020352, -1905704736789774204928, 2607314157037212401664, -483488491349488893952, -289380564735173984256], [0, 0, 482395595344218619904, -3011768176769505951744, 2613179277471717523456, 1068955476723700727808, -5095335248787192938496, 3872969795419528232960], [0, 0, 19712691999273478258688, -27618904747411668729856, -2275518045165135331328, -1353925035634264637440, 22975129858347618009088, 8202634847557356879872], [0, 0, 19607331455964219965440, -10300730072812146917376, 43030188203498841047040, 21413468322866745311232, -5085870156181937324032, -52087097461023480741888], [0, 0, -1144982413503027763740672, 31847474875177407348736, 844862545782054945030144, 1002189365401078238019584, 956610947727440018931712, 579253693260190879580160], [0, 0, -1786753926640550962790400, -1776485520491236454039552, -612073306296173574750208, -561128854738371033956352, -330121949984000154009600, -1025374198129152548143104]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, -130971597418477961216, 665321581593343033344, -737465707708786933760, 164173587300663754752], [0, 0, 0, 2323439563749723996160, -932280193618768691200, -1349456407183629484032, -430075881453108133888], [0, 0, 0, 7483621461077425913856, 9239997886458054574080, 6799113022671058632704, -933861871264285851648], [0, 0, 0, -68123240981305057345536, 41420130352231023116288, -30880903419243687575552, -360919954283742908907520]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 450227828556597755904, -683433405489113726976], [0, 0, 0, 0, -1680117005846096379904, -1106816589864731017216]])
def B7 : ℕ × ℕ × List Vec := (1, 0, [[0, 9021600441669719040, 42617496610442437459968, -190846702351826112479232, 350981122319198420205568, -336907006073995744247808, 165438323177290702258176, -34099153834712670142464], [0, -11860482004879220408320, 48147578216588848922624, -8240245052976902508118016, -134870015097154371059712, 1805763886651002752860160, -2890492758605210515931136, 12926004269347196215754752], [0, 1365363941259133570777088, 4213126213338144461291520, -45466272951994617723617280, -9868656371261635525869568, -327698644027578783891456, -41150781566537681759895552, -38258161919212884118732800], [0, -14122766127601402763018240, 30774351223779613860691968, -81945539025594001416781824, -127644667416513077638594560, -10492253704043550075781120, 142791704989719711625248768, -20302565783546295687839744], [0, -13423343622852992707854336, 59461612924350456838225920, -48112285063117177492602880, 113873895295839604500856832, 191075694441511285877112832, 68229796412713683650609152, -41152766940849755553529856], [0, -342741955653518015007293440, 644706847780666588153249792, 128017176004108224846364672, -40990694710666729812393984, -106287875102414773426323456, -134850975143353630326784000, 63159763045564011845255168], [0, -2381740948037046249776480256, -1202070912165889516282839040, -150954244244774620726558720, 110792843845190361431408640, 72083264159332115119341568, 27459931356258045786062848, -96713703685618453843017728]])
def B8 : ℕ × ℕ × List Vec := (1, 1, [[0, 33756079420943319040, 56802398399709044539392, -270193968741357967114240, 365016366941399987257344, -150266499977036079038464, 26077061733796758421504, 20706404583475744079872], [0, -2935818114384633266176, -423434754628609088946176, 2210082045589827486744576, 2286404977795878979895296, 1196120816101076366262272, -1471710617147199348277248, 229039604836009584361472], [0, 1295669164650844666200064, -2527143180023894349185024, 13433535022898454735093760, 3302475654731608799313920, -14677635917626324423802880, 14064602953828492780765184, -222827824823740036808704], [0, 2572914731463460436049920, -4796757174483163031797760, 606507223792350687920128, -5003880868109453589741568, -17269397863184173862223872, -18412226261471566468481024, 7141667504784217852608512], [0, -21775696229687230589829120, 17948686844611552241254400, 7504491974947772949331968, 1346693205167888763191296, -24514228362619866138542080, -29666407141078021124915200, -115555771423708049550868480], [0, -87573994201955164936470528, 162806989733240456840478720, 35725440895290351533686784, -8562854145188800332038144, -18776318184454622223007744, -13570099406808562293276672, 51478079282795295130255360], [0, -367715857338346279528300544, -200820208421920772869586944, -29626250614922579175014400, 3258702924579915058642944, -7058265604210919903068160, 18479566168362623673827328, 32968270147740778402676736]])
def B9 : ℕ × ℕ × List Vec := (1, 2, [[0, -329086236332006208, -6135372663778097233920, 8583734034606755676160, 4047600417102779383808, 3568673055933081321472, -24007336972516226760704, 14727050135850000056320], [0, -1427149779306177536, 5979918102061335445504, -22381304038190634500096, -7907970800819902611456, 43696606667468282265600, -11490105072117568503808, -11609469165922575974400], [0, -281505896070674022400, 82252983931772923281408, -198486358845290983718912, -365851921089552858480640, -217832466936053763145728, -171367865381913995771904, 23936625491243404623872], [0, 166682445771191221223424, -250139856011062505635840, 2358728758722510171668480, -2909692823283250600345600, 1552167052387734538682368, 1604442200032256005767168, 1560063609325628904439808], [0, 875668679434951198769152, 3341767671972608379715584, -2850131671555954563874816, 1604096393986795634688000, 325495637941002614865920, 1837728052045910804267008, 5529462963586750065147904], [0, -3338014400910187055546368, 15869533695761639465287680, 7888603776209906254741504, 709931270974326028894208, -9733355024816264970240, -3578115696995949936115712, -4012282409318026879959040], [0, -53500458308357724114518016, -5597375991021369072549888, -5598226417509585582555136, -225496209640686874525696, 973037313765127514750976, 4189483520579425900953600, 7585545022373645384679424]])
def B10 : ℕ × ℕ × List Vec := (1, 3, [[0, 4164016088489038, -1546284687712745684992, 2391581661393449385984, 2070587995571304792064, -2280715634743153786880, -1900548496790705143808, 1679888188512535838720], [0, -97153578616100240, 1475089936336872538112, -4421495566426205847552, 5132596912403616104448, -2573678284566362062848, 1134664593224340602880, -884320804160883392512], [0, -1018766756731309184, -592737284072315682816, 4857479257719860887552, -3847936774848454852608, -10090427511469577863168, 12026371192163141681152, -2811378358055400898560], [0, 25123567431092203520, -68210157353107896401920, -9759584076146516426752, 18888379510838012149760, 28466792859169504362496, 30822924785630933155840, 1347465498362442678272], [0, 493107518281916416000, 76793168761340641148928, 115653984325586674253824, 104631013635870334910464, 91165961479409039835136, 59630690681118185750528, -31695512225626139394048], [0, 1189706450583214484357120, 910339724976730734067712, -479714143027239401291776, -134136367568787930611712, 390585613177559810310144, 1416218271652384891469824, 3818743645492478237212672], [0, -12381477483580234378772480, 760996646113707632361472, -379498397500635158151168, -93901737517359537586176, 338762407312648679981056, 1180855806977227039440896, 3152410214159969712865280]])
def B11 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, -1653034487163865344, 100447580959117754368, 32201185418744016896, -350165021522879315968, 21065521810724122624, 134935538059105583104], [0, 0, -117378420725377875968, -530446896549244633088, 541456541872580591616, -4886613245341131776, -400311167969820999680, 314032742777213419520], [0, 0, 142291080484049895424, 1336561398112686702592, 806527179993558679552, -34020349928766947328, -1533099231081411903488, -1034623507872697286656], [0, 0, 3151843001331359940608, 3175171354285719420928, 1134835102805675737088, 2923281721721593266176, 251609636984859033600, 4950952997728847659008], [0, 0, 30067780884911053864960, -9323985725816228020224, 11958830068603407040512, -6069130730041157615616, 9735721310838669180928, -12814259177510085328896], [0, 0, -56528692022508374720512, 31622857085246425268224, 89290505491427398516736, 15483308459785564717056, 81116584366281240608768, -18024855943932131934208]])
def B12 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, -54055352044854067200, -14776460312184236032, 120972653866012704768, 1133775549801151488], [0, 0, 0, -2063132214808177664, -343363433684539801600, -44385586372938866688, 162486030223884910592], [0, 0, 0, -55427912834654748672, -326414378378301931520, -58018137426207662080, -706327096356155424768], [0, 0, 0, -84282804267902325227520, 8051635436832935641088, -36732788919945614327808, 5910318844513525694464]])
def B13 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, -1208556054766615808, -32623475271853162496], [0, 0, 0, 0, -152535226276069441536, 5650758226858511360]])
def B14 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 11163750165438189797376, -60822703366382173552640, 116713828729150507057152, -98173247122605506297856, 39663803853445519114240, 991989903424742883328], [0, 0, 17907625638887413514240, -123175133989464191270912, 273533178348414762483712, 54283154411267962175488, -874910125374523284914176, 417899122247014685868032], [0, 0, 3428881351650839718002688, -31258987142367839774572544, -3761953189766431705661440, 13136686972199234378399744, -4845555517095041103298560, -18749119143042296729042944], [0, 0, -1016008200865356433063936, 15025731312025411289874432, 44877796600281337499222016, 49330229797225861497225216, 13448685102286992622747648, -3153835988858058869571584], [0, 0, -13012136688421588099399680, 40752034939290718864146432, 17525154839731619898589184, -22824494582228483548643328, -39920339708682444728172544, -79513881591502144976977920], [0, 0, -453481604014630152729264128, -69192062267724587788664832, 5110684531026482421563392, 4449094091908182580396032, 16752200421553108999471104, 30187319648774600959983616]])
def B15 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 15565372766651601125376, -24468946493331141033984, -27824743224883848151040, 55366292164016475209728, -3274771170072039260160, -9750711957191571537920], [0, 0, -375368663240838509232128, 257345774058758096289792, 9630614205682761596928, 254045964345605435162624, 514696559942670854651904, -2833934821557286207488], [0, 0, -91495260689083314208768, 848547786010806034890752, -2292345194157895535558656, -735338591568688471605248, -84498099453605240111104, 119009652130250227712000], [0, 0, 2323411447885648663412736, -3821229727063094574710784, -884347025107089298030592, -2648446608809838654783488, 4924047957479825107582976, -870381480906952678572032], [0, 0, -14080444689903525094752256, -12454901100286182860783616, -2943942307476585721102336, -1773782765194344539357184, -3066094726414280031207424, 8136673630429839867510784], [0, 0, -8620242127040428820660224, -2693696189794921547300864, -648925657223042974089216, -3049135003946129962303488, -3539903999161014796943360, -21273944830897067908923392]])
def B16 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -227890032906350592000, 341903186955738480640, 1168649415668682850304, -1905753277887348211712, -456336054205973331968, 1006910717134681800704], [0, 0, -2412698478935996891136, -6592428652868266885120, 9329596187931990556672, 5177115235173250629632, -4586691321365357658112, -1415868327524546641920], [0, 0, -6628571378051798007808, -18050894044951945936896, 3721512309788651814912, -1714952789744864198656, 31556830739632402464768, 11365627749719693328384], [0, 0, -35890211493163648942080, 52573150522320156098560, 20317715804768826294272, 32162354892104250949632, 15310385172715992514560, 18255797472848439672832], [0, 0, 94117096923368628682752, 24605814119427236429824, 45558857042506182295552, 18867460367718065111040, 26664672517934469349376, 7863642861836802457600], [0, 0, 313307580698970288029696, -379696034727218810716160, -617709034735705182437376, 653888381931308823085056, -704008623326011334852608, 1835306388357201570824192]])
def B17 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 20852445761562324992, 95897785688985550848, 69939926896731389952, -336498826341448810496, 52319947623142539264, 72838150341147172864], [0, 0, -11681572944164741120, 221235985380937924608, -275970075032449679360, 43456618938678149120, -147629636270270840832, 283861563439057567744], [0, 0, 82761378219646812160, 108401816371240796160, -659264983246003240960, -92576859877571395584, 603026268972929646592, -394225195726094008320], [0, 0, 1051134535172350541824, 1413436285622295461888, -265475236220982788096, -495718279205837275136, -2387391730168984240128, -2482177612911023226880], [0, 0, 546675930736151691264, -3506340561686693937152, -1925659305881484394496, -1551742992322402189312, -1599291625000870346752, 288947411202895970304], [0, 0, 1713744370550711743676416, -38086654134085566332928, 186781899774115587293184, 257235465789232520364032, 263359127257987711762432, 379384269118142177869824]])
def B18 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 1453355193112514560, 5847828472358987776, 4716482801892162560, -49082947074192777216, 4180105230353878016, 10423719978148823040], [0, 0, -3668367871851267072, 32043798139800760320, -92599211063108042752, 3740727468133775360, 17823332976432125952, 34900200170683875328], [0, 0, 5945497916977726464, -143459735276738248704, -45591759748600913920, -19628766446928035840, 51288279675497250816, -12712194492373743616], [0, 0, -3054054110924984832, 60261124470683828224, 95303981148173271040, 50358329383920500736, 284442547735334682624, 46555140899628761088], [0, 0, -91376524634922680320, -162213791021874151424, 146012115289429508096, 104493271030802644992, -129216879832262868992, 581530893124662657024], [0, 0, -5794755465543782760448, -41222670319037808640, -71205510600407359488, -340806610035072106496, 162752668368385638400, -806753777039815868416]])
def B19 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 474109275723935424, 4609684599563249664, 17243829987310870528, 1827025994915524608], [0, 0, 0, -9956594042501382144, -31184811647428976640, 7872981360600696832, 6957923719483484160], [0, 0, 0, 29987039564178329600, 13613612673035618304, -17582841344233502720, 123820861427915194368], [0, 0, 0, -293613128956650389504, 100136720240492511232, -24692200712908247040, 56591489208685797376]])
def B20 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, -1589456369582028800, -6065110454064945152], [0, 0, 0, 0, -45236420420051763200, 11854906372818368512]])
def B21 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 7558689571019010605056, -22900577875598466088960, 20022070299758449131520, -4146599546870157541376, -1371205157562322780160], [0, 0, 0, -16289941423514818969600, 43501453462311557660672, 35025089551021102858240, -124920444919631918923776, 72878104292049838669824], [0, 0, 0, -30402778713959996325888, -419945411873853128310784, -458139984894868775239680, -64958861219642264780800, 352707863486497348911104], [0, 0, 0, -19727886437005373971890176, -4018968315529868544573440, 2691216344134608251518976, 205329854065262970535936, -2952126021160559089549312], [0, 0, 0, -2044722715094397141123072, 3412804768645708771229696, 8936900051943116565905408, 14565841879997725966073856, 18178098284035573104508928]])
def B22 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, -4828161609470838833152, 7286336889677329465344, 1411115804082598838272, -7155038776031145099264, 3795075698096630398976], [0, 0, 0, 1249024954917770756096, -8764950908426245898240, 18199085862146306736128, -8516402971705247531008, -4406060123199432556544], [0, 0, 0, 49719702922202420609024, 7906952135934096703488, -12069299153716304150528, -27250223629359401402368, 1184908092605833412608], [0, 0, 0, -504017100526487791992832, -1199016769320651153473536, -866074447597552042770432, -868944173965752229953536, 344595546435500292177920], [0, 0, 0, -708436767548199835533312, 601226197495163815723008, -886050465099162677411840, -872261421505018018660352, -3370664862170520301338624]])
def B23 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, 101978019316740194304, 35224389597848322048, -339443548124682649600, 36093700543329374208, 124150521409769308160], [0, 0, 0, 368625802495940689920, -869101387395632201728, -7354719714917268480, 929566262056823422976, -346564487226512572416], [0, 0, 0, -1443016089176528125952, -3578988630069643575296, -428330614498209562624, -2159410616842566762496, 1657428955999256182784], [0, 0, 0, -3447201183935203639296, 694121465258355589120, 173929055258258800640, 2866231076482956394496, 2276872865856348487680], [0, 0, 0, 380580103731778341044224, 11195210265357409320960, 300473469278280814166016, 45540774511647194611712, 492506154135759242657792]])
def B24 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, 22300391502949105664, 3590109164075620864, -61681170054027812864, 5605094802942865408, 54409127148154355712], [0, 0, 0, -8676168576306619392, -70978486601090727936, 49367782811505664000, -287515462423249696, 64235116654054948864], [0, 0, 0, 65257810973718003712, 133469949499063418880, 91911740950566141952, -158286543354424623104, 84948769170935316480], [0, 0, 0, 27807983063930986496, -174289548665264209920, -113823926464214597632, -256602436628066992128, -102499758334137696256], [0, 0, 0, -785742063124754464768, 149694006252866043904, -143713684036203659264, -190535417559920312320, 168877524426281811968]])
def B25 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 637270938170068992, -78515091708928592, 7928513981614342144, -2521210653757292, 805606347428018688], [0, 0, 0, -1984940525092158464, -23226317238051057664, -499921410474011456, -535236898455900480, 4224908283280433664], [0, 0, 0, -18891860919495827456, 13623008492670872, 1650983698310406912, 59104151656956051456, -1117828549639503744], [0, 0, 0, 193352712322155741184, -2677407772776181248, -23819480922127974400, 64008354296944254976, 81412199623267549184], [0, 0, 0, -150973000565602779136, 84484909701805113344, -26193689584142467072, -40256735037486923776, 385324154311561838592]])
def B26 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -331661212678425792, -90413819346287984, -2531196147436332032, -126393860144402512], [0, 0, 0, -2007988192926858752, 7655364638810499072, -103547305013230512, 1866543065336261376], [0, 0, 0, -2899519288034646016, -6024163844586095616, -481547443807800384, 21561306666886537216], [0, 0, 0, -82991647758814658560, -17739522883664273408, 12299073959711789056, -15842225772732372992]])
def B27 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, -8931524951275194368, -2442062335605699072], [0, 0, 0, 0, -233320102363990949888, 853337888027826192384]])
def B28 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -2753928628019421249536, 6380546860505558417408, -4480885929588422082560, 885728752107752521728], [0, 0, 0, 0, 33674753014575340191744, -12814067185294556266496, -36071430485922799419392, 14526633760780562989056], [0, 0, 0, 0, -1821924673992727149412352, -1559181267812954813759488, -1055584395554447264055296, 226960409141176558419968], [0, 0, 0, 0, -1084525941128843059265536, 489837117401134304067584, 3822747863231061142011904, 12438527447372138528374784]])
def B29 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -423440927657706913792, 856040684143957770240, 308564004209855758336, -885680215842105065472], [0, 0, 0, 0, -352651538560293404672, 1463966026806623731712, -1475248476490383228928, 1069610655994902347776], [0, 0, 0, 0, -4286846270134827352064, -46039517077527060480, 3254986511062559358976, 3139040574045450403840], [0, 0, 0, 0, -10286979600701028564992, -7367504464266894770176, -8628814367350334685184, -5208987179977349791744]])
def B30 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 9546520899956793344, -85762557724893921280, 5854461076950967296, 33611577098316115968], [0, 0, 0, 0, 336828980625924292608, 17226461467815868416, -104698950451993296896, -33476667093519601664], [0, 0, 0, 0, 189569234735073198080, 92452780763193720832, 600298931367865352192, 77498105780500824064], [0, 0, 0, 0, 16693549380636399616, 324019249218563473408, -165006688845663043584, 850759826016709509120]])
def B31 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 5454649112177596416, 17924922478627653632, 2428966388888078848, -179800172104878464], [0, 0, 0, 0, 42271026149845057536, -7265872269723234304, -42639932725715763200, -18006352789445132288], [0, 0, 0, 0, 66611639719449493504, -29353280523292725248, 67627142898274443264, 8075079363931439104], [0, 0, 0, 0, -58537961677945380864, -10404969831662290, 103260781401979240448, -381943915032137695232]])
def B32 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 152087051215449504, 2075096289229646336, 24222024114038392, 310401112013498752], [0, 0, 0, 0, -8019063148659821568, 105859391210600272, -5601015603417157632, 3658476496916070912], [0, 0, 0, 0, 11646621892185229312, -694768180878735104, -16538371799426260992, 228747036003185696], [0, 0, 0, 0, -28895317450839474176, 17062495591163801600, -22423056148559364096, -98158752257056374784]])
def B33 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -212371988799938048, 985783594400894080, -112619152233446640], [0, 0, 0, 0, 6326584248794898432, 1283149271618302976, -698653617415420544], [0, 0, 0, 0, 766572222778004096, 1212607838606967808, 9168693119711315968]])
def B34 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 342704711434664192, -545904747828146304], [0, 0, 0, 0, -5416301407393857536, -3400212249937083904]])
def B35 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -22618457013252947705856, 10645544622962484707328], [0, 0, 0, 0, 0, 873407677045077551611904, 1855718490501396499005440]])
def B36 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -1550790867227669168128, 732858844670798069760], [0, 0, 0, 0, 0, 2058894677564827107328, 4356794061734296420352]])
def B37 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -30024277614443962368, 319478086891601280], [0, 0, 0, 0, 0, 3433269942150577664, 322655775459899932672]])
def B38 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, -8162535912199606272, -1419269317076491264], [0, 0, 0, 0, 0, -11395779357141016576, 65539680968917377024]])
def B39 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -8705690244105535488, -5555690463765661696], [0, 0, 0, 0, 0, -8105541592134422528, 12701271754079617024]])
def B40 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, -1050608954611670656, 428902848946466112], [0, 0, 0, 0, 0, 2385591599933432320, 5843570177005925376]])
def B41 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 132713616954036624]])
def data : Cert := ⟨⟨38761485378403521682083513886865017191576688788054222012570, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41],
  [], (fun a => Int.ofNat ((319151577862333072545271276563082790114413656328533502281873372465105862795034692346319134946771025347586368269950914183386922209522107664475009002780336015052811162993083513073507547541562294817791514273639432193357024731677456364121516253430353815891976175105152911189272662890577868236146285646103207643585523017790174071758562382047066780721930819228016820337896293597731375828095831854639860846602777317862100469374558718702205965353001028061636584636279039134001082273164382131746853155979611515972607398061583723198949909383778016087203411159598884994750217901090763917803774810780091754907963695599445798481934967635289560550917641403053697364537075071463635025920 >>> (186 * (a))) % 98079714615416886934934209737619787751599303819750539264) - 49039857307708443467467104868809893875799651909875269632), [(1, ![0, 1, 2, 3], ![1, 1, 6, 3], 5, [], 12759922675808007908363030973487892891898570209021132800), (0, ![0, 1, 2, 3], ![0, 3, 7, 1], 220, [((1 : Fin 4), true, 61), ((1 : Fin 4), true, 13), ((3 : Fin 4), false, 7)], 9383846385597773005395875936989110182468542188589416448), (0, ![0, 1, 2, 3], ![0, 2, 7, 2], 33, [((1 : Fin 4), true, 7)], 11053732018543507797138818339219714363405740948865417216), (0, ![0, 1, 2, 3], ![0, 4, 7, 0], 247, [((1 : Fin 4), true, 91), ((1 : Fin 4), true, 28), ((1 : Fin 4), true, 7)], 7391109479301633908441119729067268808848276326390431744), (0, ![0, 1, 2, 3], ![0, 3, 6, 2], 165, [((1 : Fin 4), true, 46), ((1 : Fin 4), true, 10)], 4858182908420998606227404208058283425476950844103458816), (1, ![0, 1, 2, 3], ![0, 1, 7, 3], 3, [], 9062032867681507083469512490552637395121450922891280384), (2, ![0, 1, 1, 2], ![2, 6, 3, 0], 84, [((1 : Fin 4), true, 29), ((2 : Fin 4), false, 8)], 1904115593632416466848682720119327413228659225898516480), (1, ![0, 1, 2, 3], ![0, 2, 7, 2], 36, [((3 : Fin 4), false, 13)], 3654374020387528271479864254156264430266707113731424256), (1, ![0, 1, 2, 3], ![0, 3, 7, 1], 99, [((3 : Fin 4), false, 67), ((1 : Fin 4), true, 21), ((3 : Fin 4), false, 11)], 1877761132364023764051127991787280341142378538413850624), (1, ![0, 1, 2, 3], ![0, 2, 6, 3], 21, [((2 : Fin 4), true, 14), ((2 : Fin 4), false, 7)], 2189507633567282415534735477547264740511757849575030784), (2, ![0, 1, 1, 2], ![1, 6, 4, 0], 42, [((0 : Fin 4), false, 22), ((1 : Fin 4), true, 8)], 794372379433180189863689808869013287312428080226631680), (1, ![0, 1, 2, 3], ![0, 4, 7, 0], 66, [((1 : Fin 4), false, 41), ((1 : Fin 4), true, 19), ((1 : Fin 4), true, 8)], 1691381046463537059346941418300366461401448095837847552), (0, ![0, 1, 2, 3], ![0, 4, 5, 2], 365, [((1 : Fin 4), true, 134), ((1 : Fin 4), true, 41), ((1 : Fin 4), true, 10)], 1834652754128060214683344289390140308247166965556183040), (0, ![0, 1, 2, 3], ![0, 5, 5, 1], 1188, [((1 : Fin 4), true, 541), ((1 : Fin 4), true, 217), ((1 : Fin 4), true, 73), ((1 : Fin 4), true, 19), ((1 : Fin 4), false, 17), ((1 : Fin 4), false, 15), ((3 : Fin 4), false, 8)], 1560540376408868951856856697312151885105973826078900224), (2, ![0, 1, 1, 0], ![5, 6, 0, 0], 126, [((0 : Fin 4), false, 22), ((1 : Fin 4), true, 8)], 616429700173663155425870897363245953644030810338099200), (1, ![0, 1, 2, 3], ![1, 2, 5, 3], 26, [((2 : Fin 4), false, 14), ((2 : Fin 4), false, 7)], 1764483711678019963152399955786398107882434778173014016), (1, ![0, 1, 2, 3], ![1, 2, 6, 2], 63, [((3 : Fin 4), false, 22), ((2 : Fin 4), true, 14), ((2 : Fin 4), false, 7)], 1634583274710891287967997902945214784126514331616542720), (1, ![0, 1, 2, 3], ![0, 3, 5, 3], 80, [((2 : Fin 4), false, 41), ((2 : Fin 4), false, 19), ((2 : Fin 4), false, 8)], 1259033568389405210327119109589240248699278954940334080), (1, ![0, 1, 2, 3], ![1, 4, 6, 0], 127, [((1 : Fin 4), true, 52), ((1 : Fin 4), true, 18), ((2 : Fin 4), false, 8)], 1059347791917563996893666600630703280701552791948099584), (0, ![0, 1, 2, 3], ![0, 5, 6, 0], 594, [((1 : Fin 4), true, 271), ((1 : Fin 4), true, 109), ((1 : Fin 4), true, 37), ((1 : Fin 4), true, 10)], 1124188061930298516591875728475363163267762887801700352), (0, ![0, 1, 2, 3], ![0, 4, 6, 1], 730, [((3 : Fin 4), false, 366), ((1 : Fin 4), true, 134), ((1 : Fin 4), true, 41), ((1 : Fin 4), true, 10)], 907239309035898683342537913093621213938401913566396416), (1, ![0, 1, 2, 3], ![1, 3, 4, 3], 66, [((2 : Fin 4), false, 41), ((2 : Fin 4), true, 19), ((2 : Fin 4), true, 8)], 1039013246658977634948464964287586455632384408061739008), (4, ![0, 1, 1, 0], ![0, 11, 0, 0], 1, [], 360808256375159376998047841130443505452221929355214848), (4, ![0, 1, 1, 2], ![0, 11, 0, 0], 1, [], 360808256375159376998047841130443505452221929355214848), (3, ![0, 1, 1, 0], ![8, 3, 0, 0], 1, [], 299715732885143256457891144337016862078358870518923264), (3, ![0, 1, 1, 2], ![3, 3, 5, 0], 1, [], 299715732885143256457891144337016862078358870518923264), (7, ![0, 1, 2, 0], ![5, 3, 3, 0], 96, [((1 : Fin 4), false, 25), ((2 : Fin 4), false, 7)], 367556172636604761872415260439964323304502602837786624), (1, ![0, 1, 2, 3], ![1, 3, 6, 1], 198, [((3 : Fin 4), false, 133), ((3 : Fin 4), false, 67), ((2 : Fin 4), true, 41), ((2 : Fin 4), false, 19), ((2 : Fin 4), false, 8)], 400135140735709254811572646288701645071269300386398208), (1, ![0, 1, 2, 3], ![1, 4, 4, 2], 381, [((3 : Fin 4), false, 128), ((1 : Fin 4), true, 52), ((1 : Fin 4), true, 18), ((2 : Fin 4), true, 8)], 318211393020281761988981322213397585009832907679727616), (1, ![0, 1, 2, 3], ![0, 4, 4, 3], 127, [((1 : Fin 4), true, 52), ((1 : Fin 4), true, 18), ((2 : Fin 4), true, 8)], 337282628854720618298086682982550944835687846965673984), (1, ![0, 1, 2, 3], ![0, 5, 6, 0], 164, [((1 : Fin 4), false, 83), ((2 : Fin 4), false, 34), ((1 : Fin 4), false, 16), ((2 : Fin 4), false, 6)], 296849526626289520242074568235826858311443268314857472), (1, ![0, 1, 2, 3], ![0, 3, 6, 2], 198, [((3 : Fin 4), false, 67), ((2 : Fin 4), true, 41), ((2 : Fin 4), false, 19), ((2 : Fin 4), false, 8)], 247380002802576604450859524298504817894522491490009088)], [(6, ![3, 0, 0, 1], (12749), 6815, 840, 7, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 2, -1), (1, 2, -1), (1, 4, -1), (1, 3, -2)], 2749504508922400053823648685537492529508863480692736), (4, ![2, 3, 3, 0], (12852), 588, 840, 7, [(0, 1, 0), (0, 1, 3), (1, 2, 3), (1, 4, 7), (1, 6, 11), (1, 6, 11), (1, 6, 9)], 613619483631223366972217617606801129499360954941440), (4, ![0, 3, 3, 1], (12880), 2240, 840, 7, [(0, 1, 0), (0, 1, 3), (1, 1, 0), (1, 2, 1), (1, 3, 2), (1, 3, 2), (1, 4, 3)], 161075114453232936830340419480016320651563762712576)], [(12, 10, 1, [], 236649418526805678821265443917251215360, (25653:ℤ), (fun i => Int.ofNat ((2465718551746338368110867318027988350156 >>> (11 * (i))) % 2048) - 1024)), (12, 1, 1, [], 236649418526804092106127199716459413504, (25653:ℤ), (fun i => Int.ofNat ((3264654729642255442682678245546753262495 >>> (11 * (i))) % 2048) - 1024)), (10, 0, 1, [], 134093259866325240533077882518103916544, (83765:ℤ), (fun i => Int.ofNat ((1819987176845170787782725229526789120 >>> (11 * (i))) % 2048) - 1024)), (7, 7, 4, [], 7108325365882961869307316563766935552, (498828:ℤ), (fun i => Int.ofNat ((185759793708481448755245810 >>> (11 * (i))) % 2048) - 1024)), (6, 6, 9, [], 5100130371248089263874834122997235712, (376364:ℤ), (fun i => Int.ofNat ((56061941705226799393887 >>> (11 * (i))) % 2048) - 1024))]⟩

theorem solution : CWBounds.UpperBound 24 8 11 2121 := by
  apply MomentCuts.proof 2121 data
  decide +kernel

#print axioms solution
