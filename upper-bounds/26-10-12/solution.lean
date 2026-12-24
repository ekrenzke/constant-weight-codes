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

def hit0 (s m a b t : ℕ) (f : ℕ → ℕ → ℤ) :=
  four t (a-t) (b-t) (m+t-a-b) s fun i j k _ => f (i+j) (i+k)

lemma hit0_eq (R X Y : Finset (Fin n)) (s : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ T ∈ R.powersetCard s, f (I T X) (I T Y) = hit0 s R.card (I R X) (I R Y) (I R (X ∩ Y)) f := by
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
  rw [j,hit0,b,c,z,card_sdiff_of_subset m]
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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[2256868186250206, -989715277839296, -93183768601384096, -180198457979303936, -837554002450964480, -2960875012267617280, 16550053374757598, -2459514486397605888, 0, 0, 0, 0, -9441263304031552], [1643098473606179454976, -119621637444122624000, -5088564551792417832960, -21354194845915198521344, 128304011868202116055040, -79383654631341215973376, 26699651720488031354880, 53811429284022763651072, 0, 0, 0, 0, 150696496684794019840], [8823395113340494675968, -412945439134835212288, -165904975731696596942848, 409227547492256411811840, -101065651625766630195200, -113854077036985659162624, 142493802340642057093120, 148747758183812150853632, 0, 0, 0, 0, 470966730993947639808], [15291545659684165779456, -4321705020256205406208, -146742298390403448045568, 123533679418081200308224, -16100957030645458010112, -206220853096701455499264, -957305500588359551025152, 243829158261283040002048, 0, 0, 0, 0, -1377149983457518288896], [12292382573416750776320, -491490745503720677572608, 1663096403031029337554944, -1235257104488895692668928, -2056687221806436586618880, -1338523726027314037784576, 507756542805094531334144, 2342874121085705384886272, 0, 0, 0, 0, -991536189688983977984], [-2919759375568291372204032, 17600427988490227132923904, -29558520579804828857794560, -17999482782942799209693184, -8290507599904498490802176, -989922224114143252709376, 4083157612407583190024192, 6471417804150008046419968, 0, 0, 0, 0, -36128745716225266417664], [-49432725154117863891533824, 159921439403045052636725248, 76775512263574036030685184, 34304867660419070840274944, 6454822885429383129989120, -6996482567079218349342720, -7290370819699474383765504, 644472641576110271758336, 0, 0, 0, 0, -217536524738419444678656], [496731143042505516907495424, 137526908408492087677288448, 33320875919887002276724736, 1505632865428869727911936, -4386830520982554388987904, 852584871590733023281152, 2186885569866842576519168, -456299732447534814068736, 0, 0, 0, 0, -8796935748308451335340032], [281246877660655038748426240, 103220893220628200792522752, 19411037780111563451006976, -13655609672092129089814528, -25987937542286540535758848, -26941061594152364442386432, -26334766708486180081500160, -25862270672400508178661376, 0, 0, 0, 0, 17571028728224436050605375488]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[874116005096907735040, 443671717072239067136, -6529081392400309420032, -16363704820284646227968, 37603427608874704699392, -69207461082886989414400, 7516250048800074235904, 20400652105100306677760], [13709562388498845007872, 6292911225858846359552, 24058091542611782270976, -81497909989880161632256, 171962675407215445147648, 89805995745952057524224, 73296023684349845045248, -97710530584184944066560], [13269277583128221712384, -2607456244101992153088, 7208889312120647188480, -101952045850738030542848, 56883482113806363000832, 79406463624105976397824, -158283256918119777566720, 142863795202591522029568], [-57740216367219935805440, 121720589411767447191552, -327868916881408026214400, 334369998412901416697856, 245221805642687688212480, -32071064033376683950080, -393288299714432376766464, -252804044169778485526528], [64173640708081590468608, -9850079362740559806464, 489625389813432171102208, -834239555890721356513280, -469071641867649682505728, -477559826116952094408704, -742688150884934041468928, -996828063252176542105600], [879530907562435099492352, 1522465404367778164506624, -4274955772761446633439232, -2518190571030617266323456, -1399210080663989689253888, 315007331834709793570816, 976789366240288572440576, -171003785826275510190080], [-8913213726912278672965632, 2537736061985421686472704, 94490128366835934953472, -1429970190450587445755904, -224395927587551591792640, 247312413197839204614144, 448216629692415298502656, 297421701737936138010624], [-9582297899141482114187264, -34965167140844747557437440, -12159280677705793457356800, -3818880356696893708828672, 73272947468270953299968, 792101743773176161107968, -611161573656020585021440, -3006432748451351008116736]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[-4716728334837023744, -3399230730606616576, -554933562356648181760, -473198066787816177664, 4000074752298854645760, -3592331176264840773632, 21015725240793239552, 578458252300958892032], [-159644771348897071104, -24738687261589508096, -4808296413434343325696, 12040304431997269311488, -5491115547780755488768, -6946174035098412777472, 873476640110284505088, 37833339034939359232], [-1080116629515560812544, -79092027932692905984, 17847365642017340129280, -11282034883253189476352, -15492307117770163617792, -18631530043784439005184, 8047726019989149319168, -984110518398702845952], [-569259527996945530880, -958889958178443886592, 1232200632187720564736, -5440075717937352146944, -10283562028503014572032, -7751694596341704425472, -45576740093841740136448, 21349514000955231698944], [-6246504249428130398208, 50204528204141316538368, -32413372726208643465216, -27169394021731454156800, -8967773624520926035968, -26457757267544565088256, -63783362969011497205760, -153054065446446665039872], [-31518493009198461222912, -15012113804804508090368, 345117741827403020238848, 231116019074370673573888, 130670897997427259736064, 46335014830170571800576, -98231590421271901372416, -92481792348418157314048], [-208830339633253483282432, 1534611421375633530290176, 112723928016122367967232, 88986463345385362423808, 31020206738845047193600, 69905571114654841700352, 132659152276916342358016, 403048799434362320846848], [18280823290994114802221056, 2436496922547536135192576, 1291050906332629766766592, 597683218196859155644416, 87422191162577862656, -327992211124870914768896, -323450311836141032046592, -134894580983911984136192]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, -84874064623607008, 2714664540641588736, 30772168140274040832, 192779847437362561024, -354927974163203883008, -237065198944546240, 131701128634329858048], [0, -379519043142836032, -248941097373801119744, -727089567511786160128, 1198161572054791356416, 391760874400552386560, 9326883892755830784, -523020716757637201920], [0, 1171531980774372352, -2057646113681104175104, 2136187666037603565568, 459411325750200041472, 98544676788136361984, 27135350214780489728, -863559475822929510400], [0, -228694292928727646208, -1659768508649585246208, 100851743721109716992, 1083639314676799766528, 2309208061196302024704, -13384438794837444001792, 4623412241614781284352], [0, 795328179395097919488, -4466685351818263789568, -7507656651066303315968, -8057004435627294326784, -10093527081927347011584, -6598582186617845317632, -13573090969702199459840], [0, 50372400644612159438848, 51053725163606339747840, 32557944665330912591872, 16189223388152395202560, -236388764380914417664, -17073002137306437517312, -32992134800845999964160], [0, -274608249063065960579072, 130929887380497412128768, 79983915728571092434944, 36184834958123513937920, -8519782920559986212864, -43185007458152657977344, -97568414142573108527104]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, -929502062714311680, -3339077520632521216, -4130215185870950912, 33019891949351194624, 53107428077927960, -24643246345048965120], [0, 0, 77994300367600656, 10434322841227900928, -113200276455408975872, 35944840064803229696, 216862790723428096, 65719192251739701248], [0, 0, 6834373180126425088, 359445969389636616192, -98690836541643358208, -103171049316015194112, 3524587446940412416, -170653889853077848064], [0, 0, 1009638347027725287424, -235563943876427022336, -208704783075249029120, -186727130459620474880, 41251059842240348160, -221294623679242698752], [0, 0, -450295461902843445248, -437932767209380839424, -403606767149689995264, -414613128515272114176, 2421628742751982977024, -406360804572841705472], [0, 0, -5413336973850651394048, -6748547972739163488256, -6632469812136797798400, -6649188534226965757952, -5593678083308502646784, -6691220395429139054592]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, -255855892710814560, -1088929461655281280, -7537103110642487296, 15539713144770044, 7373742997774479360], [0, 0, 0, -474100802230316352, -8693744466943321088, 15190261195559165952, 140338225038575, 14226477216960178176], [0, 0, 0, -831964199079037696, -36218838117591060480, -8030640613384202240, 64590129196072144, -13586233331692357632], [0, 0, 0, 138986986843776434176, -4157355597550893568, -1012736909511933568, 433402511262136384, 3172572619735260672], [0, 0, 0, -1682786172749582336, 964257312534763392, 769803873730514816, 552851497478832324608, -294233888282523968]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 922651372043485824, 5318042540722997248, 1842656806916092], [0, 0, 0, 0, 15047249673848217600, -2610618539511348736, 8082712137254982], [0, 0, 0, 0, -112289232765379248, -47621082146735024, 193663168327713292288]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, 3994730901571027968]])
def B8 : ℕ × ℕ × List Vec := (1, 0, [[0, 42385944645998714880, -8990057947138470445056, 1278572155380834500608, 31301669639107811213312, -54725295893886818844672, 3350372974242651701248, 38619168409579392335872], [0, -7770223521594946355200, -4339100807336683372544, 14806806537904037298176, -18964670944553576955904, 131811454802721255718912, -67480953622416874012672, 206517189073805619757056], [0, 4507991483520670236672, -66424878789991535214592, 201182903876574053924864, -285400103202737048518656, -170821871102326231531520, -241923981199619999662080, -11880721160817277403136], [0, -78113405196880463265792, 195292636339499765334016, 87021547668640261734400, -527577037975422096113664, -112620072333845223964672, 706952503014052945985536, 249359603178507390156800], [0, -205704138907718753714176, 1148181901806628314808320, -1486362610014358727557120, -502058787312203175297024, -446452212869048989384704, -654877698867357311565824, 147815094633881973817344], [0, -3056756366037829583634432, 6415628794591775150833664, 4810154375783729606950912, 2422768549938240849707008, 107396637441122342273024, -732231878768969912418304, -410413534691704908546048], [0, -41514178903512976365453312, -15098233211875063853219840, -5747376619895971907633152, -1302385695330291473711104, 309308658113228195233792, -1871036552685733019648, -1784756576201686883762176]])
def B9 : ℕ × ℕ × List Vec := (1, 1, [[0, 6859883794599404544, 486617059084390301696, 795348241859617619968, -4735636449455682617344, 3606105663895285792768, -27870200318784921600, -1025732728420657004544], [0, -11953575121095446528, -7018980660683350212608, 13159426817875131760640, -2676793526025035186176, -4970989652451335864320, 31010857229981188096, 1755069304534541795328], [0, 4726624238352398811136, -3676270639324907700224, -10650594153044654424064, -16072643776481851342848, -34350418374592340951040, 9380697530520527962112, -56784700443388305997824], [0, -3927434975783025639424, 493993927580026142720, -20417795735891390496768, -31204087988380858580992, -31798124384291704012800, -77396902739037401382912, 18752519872183911055360], [0, 8933254789569688109056, -34360965477628827926528, 22261522197394780848128, 55948752186869509259264, 55191150578475751964672, -66664121340958613700608, -61442492410666422370304], [0, -415025791379637738143744, 1412706586840819126239232, 767109521481807167488000, 204185778523146209460224, -168741203146412769935360, -249952595725798523011072, -266894759203591314997248], [0, -4083058572270799129935872, -967124857542855289208832, -424813209537256995422208, 264555180285022994432, 158830479495178248781824, 183919227673905461198848, -263345805669064060698624]])
def B10 : ℕ × ℕ × List Vec := (1, 2, [[0, -39973620612896152, 8642978948714946560, 13556296425939083264, 91941644133111840768, -187403848978880331776, 79453063686397184, 74031518092284706816], [0, 874595873076410496, 168187326086692929536, 736200788804968644608, -1062248682738521210880, -274767409498844037120, -6142845729503059968, 469248078901831467008], [0, -598326572098860800, -1869605869951161466880, 1931791552185502007296, 666097895174512574464, 56655716186915430400, 24175253774994632704, -819320707886649180160], [0, 151704301868890783744, 89404150630093307904, -1142255236281857212416, -2100228822770250940416, -2941022598433616166912, 5571422150579689881600, -4643765827332938924032], [0, 3510817862481831526400, -949514303646318985216, -3825718269325278707712, -6255034264264499003392, -8566656836034233368576, -18650326412066820194304, -13084088856163597156352], [0, 30851749135062809968640, 54345359584016795172864, 35715691375635927662592, 22001320713719088414720, 7413918906377520021504, -39541224840523931648, -21424423025791400411136], [0, -477080274955538085707776, 153868695858762242588672, 89742496879857939513344, 41082532968423393067008, -8783365855423590563840, -50127628719862426107904, -107856491686808103419904]])
def B11 : ℕ × ℕ × List Vec := (1, 3, [[0, 571643620463, 300563799151403, 572141682649596, 3004337921017664, -11544808399457208, -39123392178193, 7676147112219013], [0, 789110110951615, 1352624801137044480, 564930005649559424, -28415674528263036928, 6021491512707062784, 125547829881001744, 20083303958198919168], [0, 29503924904620420, 9798117868510844928, 234833300155182022656, -82787356652605063168, -77027332316179988480, 2395536464074702848, -101320852915721895936], [0, 1397550409610049792, 692778737630919262208, -191937232102691799040, -121484086092059066368, -137836003594164764672, 66640053167396298752, -172236607564708085760], [0, -12652856403076853760, 459687951920472522752, 428512202876771237888, 388512181536920371200, 399136647924492664832, -994213787741797220352, 393232329780523171840], [0, -499909083866583334912, 1117949981307982053376, 1632251748253566500864, 1522844776962545418240, 1530237256206421327872, 3051454980368987324416, 1555589011928548638720], [0, 50630456437604849025024, 1469738161846112485376, 2203958046146574417920, 2051626164400409280512, 2067460642210845294592, 3446818719136344965120, 2098427867418099187712]])
def B12 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, -14340348754130, 18900735282774, 298830998346076, 2066579592046685, -1994538035156, -1984876564623339], [0, 0, 21842261701055, -2732329342555, -3501717083555994, 7647281313899514, 3701838458521, 7434679766395911], [0, 0, -256377517716725184, -130204301457649248, -11220977494983950336, -1737211670284570880, -19183990678330588, -3497450857482604032], [0, 0, -817881360490699520, 60943822606465425408, -661191814539322752, -373608136052819584, 68172399270267192, 97638429380718192], [0, 0, -189023236909795311616, -2498431378016293888, 3668491670497446400, 187350570906062496, -632259283747465472, 2089868953897060352], [0, 0, -850366656752982272, -296922204625575936, -321400623718582016, 11660807723587224, 252593757304605966336, -286754270809746592]])
def B13 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 10629587994123, 45983475890236, 782975846846567, 12198024495, 71530577575177], [0, 0, 0, 10889132173835718, 157798634276115264, 28245340275653548, -42451015923914, -412233430610279936], [0, 0, 0, -42178866530238936, 3498120790678709760, -325063831870298880, 1106471821356892, 1315657019211514368], [0, 0, 0, -20810323448237694976, -19115081333980304, 332447709241272192, 59282857715908096, -534248554167056512], [0, 0, 0, -177267344912323200, 14861218218237610, 1814126787824487, -62164442647022166016, 7532083844349683]])
def B14 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 44254245117155600, 616083184644915968, -2470173371647], [0, 0, 0, 0, 2157677189467132160, -154989411250681504, 2087632210250721], [0, 0, 0, 0, -26656358743881564, 2025836271892120, 27701143957752188928]])
def B15 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 698955981202721792]])
def B16 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -449435723389694967808, -814920419734199861248, 4436697012518852231168, -4046638698709653651456, 3653005311093495296, 910248154582695673856], [0, 0, 16333894672310299787264, -25985188458115717136384, -3542817529249857011712, -3994693218428602810368, -712580490615097786368, -15686814638819407560704], [0, 0, -228145937413813501952, -12801255991896942051328, 20585135790638069972992, 27331871899241894903808, -5812924354838459842560, 9622532965335654465536], [0, 0, -10740399839651515334656, 20588093718044124119040, 15227671388665952600064, 3109114052813386153984, -54264438187440585310208, -47053471971961798131712], [0, 0, 21222859143545790398464, -32967502955775820562432, -57496323281563060011008, -35385632254215720009728, -125398749537466346110976, 104401638608991745474560], [0, 0, 1562035197099578084032512, 832634069895438955184128, 354414199650647359356928, 80559860974220465930240, -17030023559462527172608, 147427231552581503287296]])
def B17 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 11303030959245117440, 55501495283667361792, 270820473421757317120, -548290905822187487232, -609164570517960064, 211011152616059371520], [0, 0, -176562134893245104128, -992501896703560253440, 1424308100095443730432, 391365689158792577024, 2357095683904891392, -540573717836652281856], [0, 0, -2699119916387516547072, 2741123336689969790976, 1101697127177570615296, 395839993887152996352, -1938633774245779456, -961826212202555244544], [0, 0, 686259245962740105216, -301668552098518073344, -1512055941180591964160, -2998517146780495249408, 11543874883259478310912, -5774792449545992142848], [0, 0, -11591615533122014150656, -14725866111369125822464, -20739402135099536310272, -29332601718068928839680, -32642544562840736366592, -45199984204798555586560], [0, 0, -138472523925672857436160, -89865427884875190370304, -50325025827294174773248, -9587361385867561140224, 32231416579933616472064, 70824897923250932154368]])
def B18 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 535637487345420160, 888860569394006016, 2447812531731333120, -17545931645994708992, -38252015613215272, 13608367887445413888], [0, 0, -56660914660872288, -330402896857693056, -83598769694671519744, 30888221588344520704, -40715761483719144, 54886759476681687040], [0, 0, -2971633945342714368, -229983964855674961920, 92511274615975329792, 76144292069481922560, -4059903555449296896, 96663493699684663296], [0, 0, 583240580554534223872, -303622346304685735936, -259782937511928791040, -237986910758587596800, 130603963737451380736, -262877509708509478912], [0, 0, -718137220250344620032, -379397056756466384896, -334374621175134683136, -338170201871482224640, 396140445555863977984, -321712304100428021760], [0, 0, -255125623222525493248, -355899197396878163968, -340988755247243722752, -330966076616624570368, -1647182422597377982464, -336736931556198252544]])
def B19 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -665900455514, -40968225981745, -159462946575353, -2302144441202922, 3848690600780, 1935342727739185], [0, 0, 55478670772253832, -121388674053198752, -1014614417535504896, 3201619138083611648, 852321363815429, 3722264164376743936], [0, 0, -182640659949603904, -59148785238350680, -11466005708635529216, -1062881995381305856, 5434027400315470, -2210397479963104256], [0, 0, -480709067294377280, 54780258277049458688, -571948394800369600, 256282974923004960, -66015546563528712, 1417309595822083840], [0, 0, -160742373119397068800, -1443324438247905280, 2104036827708078848, 1380621846833671936, -2808069535168254464, 1735374982321026560], [0, 0, -3290210751558939136, 201831311034309888, 145282094325972352, 200804116122335904, 188370889088580091904, -120627916947070576]])
def B20 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, -2028183874459, -10414569152112, -109179427272528, -526342877673874, -467026008141, 158183289466621], [0, 0, 2937059722483, -47881007519417, -35311549657813, 724217303297138, -358371839606, 2382289908408536], [0, 0, -11319467424019226, 14376819325801516, 1301812908824065024, -242253453732016416, 228634139650497, 93244267983265616], [0, 0, 25712706730441220, 12089940990486865920, -175418733787378016, -119789818011086352, 46077978373321352, 276783735713878848], [0, 0, 118463230458498864, 131276188017614224, 10461532320079992, 22451417788400060, -34356020362126503936, -9345974184422786], [0, 0, -46143076559791980544, 96467154530290096, -355457053852558080, 243602919492369536, -158681116842185408, -20520650875847348]])
def B21 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 631727335319, 10693472995506, 361400738544114, -26569931815, 68162210151679], [0, 0, 0, -4175459256686552, 22937721903701400, -33880287876285388, -105082636342377, 176075747600107936], [0, 0, 0, -10950837792444360, 507822640680641408, -2393742755557166, -35742509722776, -66875330052182320], [0, 0, 0, -3581638942606618624, -86282493672806768, 21917735766970468, -5265094865176972, -69480538185437992], [0, 0, 0, -13391947010180858, 989455416824599, -264530467714200, 9028164447331593216, 4890665423836590]])
def B22 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, -10014537048573526, 82974096992119696, 4358457511878], [0, 0, 0, 0, 296630916942831296, 35801789144285352, 41878799737309], [0, 0, 0, 0, -498336846045048, -257102996314275, 3749554997662917120]])
def B23 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 95977346888415520]])
def B24 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 49257390714681311232, 485355844316107636736, -818801008635193720832, -1258192187619048448, 295956697721798852608], [0, 0, 0, 2095152362378092609536, -2411569425751478894592, -889890255638878486528, -60262019067098931200, 1143913007391936741376], [0, 0, 0, -4032250652418274492416, -167238523189835792384, 2965016540543015976960, -3941835705160609824768, 9131698347772038086656], [0, 0, 0, -7601299379217485529088, -3331019942854935445504, 806637386302704451584, 29570635219888674701312, 9085218339985505124352], [0, 0, 0, -66614145316265276735488, -52339742793771583012864, -43231563173356537643008, -14851427033955864412160, -22746889982841362317312]])
def B25 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 3752917036902298624, 13202630173596094464, -75814742155941199872, -51628337256911456, 59090019068170633216], [0, 0, 0, 274804755286099776, -164178887198081581056, 54189269856543907840, 122646694798819296, 106192446090416685056], [0, 0, 0, 496764100902001836032, -192511006885154586624, -173096450702110916608, 19312904964291731456, -210609654735533211648], [0, 0, 0, -775073853745661739008, -606496000180150992896, -626502937266525306880, 1539032582297438388224, -617745116155025948672], [0, 0, 0, -3999670840771124133888, -3613457521349690392576, -3694020882382214135808, -6420621248812979060736, -3683788802333366812672]])
def B26 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, 77684086892826368, 817016804134529536, 5355264346626454528, -2715033096888218, -5784272916393427968], [0, 0, 0, 106153043056699040, -1987075941616683520, 8147911559622359040, -5933264352693102, 7264354389548431360], [0, 0, 0, -359165908462394688, -21007445180876599296, -1352405640338243328, 2034589357946984, -4224183883675614720], [0, 0, 0, 82413120192310509568, -1291202348291197696, -1212202877807314432, -5009972302598189, -197846694418408320], [0, 0, 0, -16435573225593892, -7263034329267494, -146024102289198688, -232072189977915359232, -27509904524575756]])
def B27 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, 4301266750262206, 44397680582872920, 697923116479308032, 251904402543345, 208718205902529632], [0, 0, 0, -20816908631347536, -53307762848272944, -374168483281065984, 377450779925860, 1262932564138210560], [0, 0, 0, -30613266882008452, 3134694523878528512, -219217652585773248, 1595391812184411, 66861321293421264], [0, 0, 0, -13551494440251600896, -118160050393279136, 146358840845416096, -4063505054003186, -184993781055765216], [0, 0, 0, -10233249396376120, -18141994059212308, -7358032246816039, 35007770172848160768, -13577120538674584]])
def B28 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 513064192610860, -8701792283785404, -101614635297554384, 15962920730183, -27829844529610068], [0, 0, 0, -3891569139761312, 67055962291464128, -84827941049105440, -60977567914292, 288692077700638080], [0, 0, 0, 2381969611145361, -636551807355025152, 12976191376447160, -347832689392939, 151699992344568032], [0, 0, 0, -2837972719928823296, -18972352903672352, -3178587705662994, -2892729136891456, -34783660145971056], [0, 0, 0, -6665223441662401, -3058445009662247, 653945251875005, 6532035629044819968, 2192402631511022]])
def B29 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -118474744551, -1131133517295, 12723465202304, -11251337595, -2481827256169], [0, 0, 0, -198995348820, 7467640873788, 9930178677258, -29372973009, 47514705175607], [0, 0, 0, 730704091027982, 95865770958816960, 5372087107949046, -13335780393335, -16186397802839350], [0, 0, 0, -985572631848160256, 7456043089845777, -9168927881293476, 5303118415370328, -3379975961312444], [0, 0, 0, 8924324765889730, 182653002764511, 1701462021582288, 1661684258176077056, 680309326316947]])
def B30 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, -650025591073183, 11810888780476908, -2167258944976], [0, 0, 0, 0, 52700168419741720, 2900410356720718, -15681433563121], [0, 0, 0, 0, 187860326867855, 130620530745041, 655496448339428224]])
def B31 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, 14118124792661490]])
def B32 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, 31304593412931080192, -149720887825060069376, -138385122676697056, 120401151148748161024], [0, 0, 0, 0, -380178178368686260224, 124708955929303515136, -3209143965342827008, 253921283229430808576], [0, 0, 0, 0, -1083794616004872896512, -1075257303449082134528, 3419187109163822481408, -1051381672685778370560], [0, 0, 0, 0, -6498614303221994225664, -6624001525954503507968, -6158461221068903284736, -6554481770255235416064]])
def B33 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -1838054773549483008, -13709969748167188480, 8205751423745076, 12769249436908380160], [0, 0, 0, 0, 427453700346748992, 21697879332325027840, -25795439718962780, 23357924497019772928], [0, 0, 0, 0, 58914608635626405888, -4773144060955667456, -92118837805188112, 3355668872408332800], [0, 0, 0, 0, -724837696528691072, -336023373234608576, -452509120275808780288, -174323817771414752]])
def B34 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 39831769627311696, 1482995945716941056, 1091394645557171, 1109182061517762944], [0, 0, 0, 0, 248065989947654048, 1427739793969334528, 51427371626710, -1917821576176582144], [0, 0, 0, 0, 7344962274590355456, -583159985231896448, 14628756521302774, 515916279813340928], [0, 0, 0, 0, -105752996811831552, -17482549296292128, 53291694974143070208, -25264916181096320]])
def B35 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -2169793492889390, 231491348957723072, -55812122121645, 88921922935891040], [0, 0, 0, 0, 34184156932703820, -179825029658943840, -21900916524142, 468974451453471040], [0, 0, 0, 0, -1100583460432334336, -35851269534060476, -833153749152768, 66475996247199120], [0, 0, 0, 0, -6256679042289791, 1413496992677935, 8314768769069517824, 1386349494320668]])
def B36 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -5829241731619994, 58607264120569008, 15230489178238, -10443495348298116], [0, 0, 0, 0, -13063281612010332, -18642168367672976, 20440001830482, -97325379460632592], [0, 0, 0, 0, -194327823740734688, -14195977301108630, 83418993427107, 28802400835061836], [0, 0, 0, 0, -720441940296428, 277520029944465, -1534809962545346048, -278794264832798]])
def B37 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 22781585530074, -6208721497440479, 1051505608270, 3040200215240119], [0, 0, 0, 0, -1453669314566820, -9070137729060008, -3954152202935, -18512214350685532], [0, 0, 0, 0, 44757848911458056, -1255534474023754, -24760317465251, -2899444767804054], [0, 0, 0, 0, -201935585673511, -13996634513777, -376392330962768064, 103110924262372]])
def B38 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 130683103556136, 1855108178348810, 310689670021], [0, 0, 0, 0, 17851213190783972, -1257526023364446, -16516751415916], [0, 0, 0, 0, 137943902748061, -35134582888825, 151764024626038944]])
def B39 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 3554535940278396]])
def B40 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -25934356152315088896, 41779692577439408, 50457306537053470720], [0, 0, 0, 0, 0, 96026412227471491072, -268112902216103712, 49356466829676519424], [0, 0, 0, 0, 0, -4609254738005434880, -1810920797054932353024, -869613199763376896]])
def B41 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 6433969196353562624, 2106651681236381, -1630997413955299584], [0, 0, 0, 0, 0, -2331171415364100608, -10037184183144210, -9196033111021572096], [0, 0, 0, 0, 0, -98362308696750832, 173284534492607807488, -164200081511221760]])
def B42 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, 960683290048881152, -101610155334283, 438480831146863872], [0, 0, 0, 0, 0, 672683851756596224, 152482169944806, -1473807004708250880], [0, 0, 0, 0, 0, 960553175194123, 19824705743404589056, 2489513720759570]])
def B43 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 125805497234738208, -5514693949007, 57879358192385720], [0, 0, 0, 0, 0, -83693656772632544, -90667686190211, 181914968211502432], [0, 0, 0, 0, 0, 464785453366491, -3036463431519337472, -1299560567523944]])
def B44 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 10647932381295742, -3299245817197, -8618571023125000], [0, 0, 0, 0, 0, 11551786102098658, -6299945566910, 14271815797928884], [0, 0, 0, 0, 0, -215621465574714, -534945368587901248, -61611897636772]])
def B45 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 1436096733102, 25469926, -158457480776], [0, 0, 0, 0, 0, -823568633714018, -1634852812954, -7463985040079841], [0, 0, 0, 0, 0, -5550751377274, 134078420598483664, -28755022577346]])
def B46 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -1461144232606132, 12965931101], [0, 0, 0, 0, 0, 491106350347, 55343284322599128]])
def B47 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 1813222744721379]])
def B48 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 898350313068847562752]])
def B49 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 123828333948561113088]])
def B50 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 15215002326913142784]])
def B51 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 2024692724124875008]])
def B52 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, 359456610204536512]])
def B53 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, 92239055485860656]])
def B54 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 38474677992738928]])
def data : Cert := ⟨⟨4031504569680689106559111499155418101785245684959000039, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54],
  [], (fun a => Int.ofNat ((3589830828999866787862365484042245605919460509909691978040432214276626211337935154819697293551093090323631985325395803451363162899100356343015524065377569057972677088755020275747339298054663302929775181608018264157574027463244679564378480229193668137660818076937078355894553326896826534462870503416720915656579117542550933371763703645571508998474882393038793970679963871249523793450568455446128939471016157571350743308249004853353453642647816551550196477251363939310674281789765131900680289483296837888321678597218280424908379474335264110664813547435761508277594007963817969141509553620617718698095356901559863525536308860624966986152320438952145111473967659225458208900392349754147353336082916966640207857188864 >>> (182 * (a))) % 6129982163463555433433388108601236734474956488734408704) - 3064991081731777716716694054300618367237478244367204352), [(1, ![0, 1, 2, 3], ![0, 2, 7, 3], 5, [], 58824415432722278100366123586277582873243207432404992)], [(6, ![0, 0, 1, 1], (5040), 3360, 840, 7, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 6, -1), (1, 8, -1)], 1128265626458528408011810005037427343989237874688), (6, ![0, 1, 0, 1], (5040), 3360, 840, 7, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 6, -1), (1, 8, -1)], 1128265626458528408011810005037427343989237874688)], [(12, 2, 9, [], 93652378025920864941823341609396741332795392, (0:ℤ), (fun i => Int.ofNat ((27962031 >>> (2 * (i))) % 4) - 2)), (13, 10, 4, [], 1738446702719505507081795369181380608, (1529:ℤ), (fun i => Int.ofNat ((1150501150198941578953652387564822608980600 >>> (11 * (i))) % 2048) - 1024)), (5, 0, 45, [(3, true, 27), (3, false, 13)], 22460031841558255493934660134163777060864, (29:ℤ), (fun i => Int.ofNat ((3755 >>> (2 * (i))) % 4) - 2))]⟩

theorem solution : CWBounds.UpperBound 26 10 12 690 := by
  apply MomentCuts.proof 690 data
  decide +kernel

#print axioms solution
