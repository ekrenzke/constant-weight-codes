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
private lemma centeredOn {N : ℕ} (n : ℕ) (P : Finset (Fin N)) (hp : P.card=n) (W f : Fin N → ℤ) (hn : 0 < (n:ℤ)) :
    ((n:ℤ)*(∑ i ∈ P, W i * f i)-(∑ i ∈ P,W i)*(∑ i ∈ P,f i))^2 ≤
     ((n:ℤ)*(∑ i ∈ P, W i^2)-(∑ i ∈ P,W i)^2)*((n:ℤ)*(∑ i ∈ P, f i^2)-(∑ i ∈ P,f i)^2) := by
  let L (W : Fin N → ℤ) (i : Fin N) := n * W i - ∑ j ∈ P,W j
  have h (x y : Fin N → ℤ) : ∑ i ∈ P,L x i * L y i = (n:ℤ)*(n*(∑ i ∈ P,x i * y i)-(∑ i ∈ P,x i)*(∑ i ∈ P,y i)) := by
    have e (i : Fin N) : L x i * L y i = n^2*(x i*y i) - n*(∑ j ∈ P,x j)*y i - n*(∑ j ∈ P,y j)*x i + (∑ j ∈ P,x j)*(∑ j ∈ P,y j) := by unfold L;ring
    simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hp];ring
  have b := sum_mul_sq_le_sq_mul_sq P (L W) (L f)
  simp only [sq,h] at b
  refine le_of_mul_le_mul_left ?_ (show (0:ℤ)<n^2 by positivity)
  simp only [sq]
  linarith only [b]


private lemma shortened (hc : IsCode n d w C) (r : Fin n) (b : ℕ) (hb : b ≤ w) (hbit : ∀ Z ∈ C, sign Z r = 2*(b:ℤ)-1) :
    (∑ u ∈ univ.erase r, ∑ Z ∈ C, sign Z u) = (2*((w:ℤ)-b)-(n-1:ℤ))*C.card ∧
    ∑ u ∈ univ.erase r, (∑ Z ∈ C, sign Z u)^2 ≤ ((n:ℤ)-1-2*d)*C.card^2 + 2*d*C.card := by
  let f u := ∑ Z ∈ C, sign Z u
  have h : f r = C.card*(2*(b:ℤ)-1) := by unfold f; rw [sum_congr rfl hbit,sum_const,nsmul_eq_mul]
  have p : (f r)^2 = (C.card:ℤ)^2 := by
    by_cases e : C.Nonempty
    · obtain ⟨Z,hz⟩ := e
      rw [h,←hbit Z hz];unfold sign;split <;> ring
    · simp [not_nonempty_iff_eq_empty.mp e,h]
  have a := sign_sum hc
  have z := sign_sq hc
  rw [←sum_erase_add _ f (mem_univ r), h] at a
  rw [←sum_erase_add _ (fun u => (f u)^2) (mem_univ r),p] at z
  constructor
  · change ∑ u ∈ univ.erase r, f u = _;linarith only [a]
  · change ∑ u ∈ univ.erase r, (f u)^2 ≤ _;linarith only [z]

def okSCol (n d w : ℕ) (p : Counts) (l : Ix) (Q : Dir) (S v e : ℤ) (k : ℕ) : Col → Bool
 | (L,U,b) =>
   let P := mass4 (fun i => colpeak (U*Q i-b) L k) p - colpeak (U*Q l-b) L k
   let H := 2*(w:ℤ)*k^2-d*k*((k:ℤ)-1)
   let M := (L*H+2*b*w*k+2*P)/(2*U)
   decide (0 ≤ L ∧ 0 < U ∧ S*(2*M-(mass4 Q p-Q l)*k) ≤ v*k+e)

private lemma sc_bound (P : Finset (Fin n)) (m g : ℕ) (hp : P.card=m) (p : Counts) (l : Ix) (Q : Dir) (W : Fin n → ℤ)
   (eq : ∀ (F : ℤ → ℤ), mass4 (fun i => F (Q i)) p - F (Q l) = ∑ u ∈ P, F (W u))
   (su : ∑ u ∈ P, ∑ Z ∈ C, sign Z u = (2*(g:ℤ)-m)*C.card)
   (sqb : ∑ u ∈ P, (∑ Z ∈ C, sign Z u)^2 ≤ ((m:ℤ)-2*d)*C.card^2 + 2*d*C.card)
   (S v e : ℤ) (hs : 0 < S) (z : Col) (ok : okSCol m d g p l Q S v e C.card z) :
   S*(∑ u ∈ P, W u*(∑ Z ∈ C, sign Z u)) ≤ v*C.card+e := by
  obtain ⟨L,U,b⟩ := z
  simp only [okSCol,decide_eq_true_eq] at ok
  obtain ⟨hl,hu,h⟩ := ok
  let j u := (C.filter fun Z => u ∈ Z).card
  let k : ℤ := C.card
  have f u : (∑ Z ∈ C, sign Z u) = 2*(j u:ℤ)-k := by
    have g (X : Finset (Fin n)) : sign X u = 2*(if u ∈ X then 1 else 0) - 1 := by by_cases a : u ∈ X <;> simp [sign,a]
    simp only [g,sum_sub_distrib,←mul_sum];simp [j,k]
  have a : (∑ u ∈ P, (j u:ℤ)) = g*k := by
    have r := su
    simp only [f,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hp] at r
    unfold k at *;linarith only [r]
  have c : 2*∑ u ∈ P,(j u:ℤ)^2 ≤ 2*(g:ℤ)*k^2-d*k*(k-1) := by
    have r := sqb
    have g u : (∑ X ∈ C, sign X u)^2 = 4*(j u:ℤ)^2-4*k*j u+k^2 := by rw [f];ring
    simp only [g,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hp,a] at r
    unfold k at *;linarith only [r]
  have g u : W u*(∑ Z ∈ C, sign Z u) = 2*(W u*j u)-W u*k := by rw [f];ring
  change S*(∑ u ∈ P, W u*(∑ Z ∈ C, sign Z u)) ≤ _
  simp only [g,sum_sub_distrib,←sum_mul,←mul_sum]
  rw [eq (fun x => x)] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) hs.le
  refine mul_le_mul_of_nonneg_left ?_ (by decide : (0:ℤ) ≤ 2)
  apply (Int.le_ediv_iff_mul_le (by omega : (0:ℤ)<2*U)).mpr
  have r (u : Fin n) (_ : u ∈ P) : U*(W u*j u)-b*j u-L*(j u:ℤ)^2 ≤ colpeak (U*W u-b) L C.card := by
    convert colpeak_ge (U*W u-b) L (j u) C.card (card_filter_le _ _) using 1;ring
  have m := sum_le_sum r
  simp only [sum_sub_distrib,←mul_sum,a] at m
  rw [eq (fun x => colpeak (U*x-b) L C.card)]
  change _ ≤ _+2*∑ u ∈ P,colpeak (U*W u-b) L C.card
  unfold k at *;linarith only [m,mul_le_mul_of_nonneg_left c hl]

abbrev Short := ℕ × Dir × ℤ × ℕ × ℕ × ℕ × Ix × ℕ × List Col × ℕ

def okShort (n d w : ℕ) : Short → Bool
 | (a,Q,v,e,S,K,l,b,zs,r) =>
    let p := sizes n w a
    let N := n-1
    let g := w-b
    let m := mass4 Q p-Q l
    let T := N * (norm4 Q p-(Q l)^2) - m^2
    let t := 2*(g:ℤ)-N
    let B := N*((N:ℤ)-2*d)-t^2
    let D := 2*(d:ℤ)*N
    decide (b≤1 ∧ b≤w ∧ 0 < (N:ℤ) ∧ 0 < (S:ℤ) ∧ 0 ≤ T) && okBig N m t T B D S v e K &&
      (List.range K).all fun j => okSCol N d g p l Q S v e j (zs.getD j (0,0,0))

private lemma short_est (hc : IsCode n d w C) (hx : X.card = w) (hy : Y.card = w) (Q : Dir) (v : ℤ) (e S K r : ℕ) (zs : List Col)
    (l : Ix) (b : ℕ) (u : Fin n) (hu : bucket X Y u = l) (bit : ∀ Z ∈ C, sign Z u = 2*(b:ℤ)-1)
    (ok : okShort n d w (I X Y,Q,v,e,S,K,l,b,zs,r)) :
    ∑ Z ∈ C, (S:ℤ) * (dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q - Q l*(2*(b:ℤ)-1)) ≤ v*C.card+e := by
  simp only [okShort,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,hb,hn,hs,hT⟩,hbig⟩,hsmall⟩ := ok
  let W (i : Fin n) := Q (bucket X Y i)
  let f (i : Fin n) := ∑ Z ∈ C, sign Z i
  let P := univ.erase u
  have hp : P.card=n-1 := by simp [P]
  have hi := Fintype.card_pos_iff.mpr (show Nonempty (Fin n) from ⟨u⟩)
  rw [Fintype.card_fin] at hi
  have se := shortened hc u b hb bit
  have su : ∑ i ∈ P, f i = (2*((w-b:ℕ):ℤ)-((n-1:ℕ):ℤ))*C.card := by
    rw [Nat.cast_sub hb,Nat.cast_sub hi,Nat.cast_one];exact se.1
  have sqb : ∑ i ∈ P, (f i)^2 ≤ (((n-1:ℕ):ℤ)-2*d)*C.card^2 + 2*d*C.card := by
    rw [Nat.cast_sub hi,Nat.cast_one];exact se.2
  have eq (F : ℤ → ℤ) : mass4 (fun i => F (Q i)) (sizes n w (I X Y)) - F (Q l) = ∑ i ∈ P, F (W i) := by
    rw [mass_eq hx hy,←sum_erase_add _ (fun i => F (W i)) (mem_univ u),show W u=Q l by simp [W,hu],add_sub_cancel_right]
  have g : (∑ i ∈ P, W i^2) = norm4 Q (sizes n w (I X Y))-(Q l)^2 := (eq (fun x => x^2)).symm
  have h : (∑ i ∈ P,W i) = mass4 Q (sizes n w (I X Y))-Q l := (eq (fun x => x)).symm
  have G Z (hz : Z ∈ C) : dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q - Q l*(2*(b:ℤ)-1) = ∑ i ∈ P, W i * sign Z i := by
    rw [dot_eq hx hy (hc.1 Z hz),←sum_erase_add _ (fun i => W i * sign Z i) (mem_univ u),show W u=Q l by simp [W,hu],bit Z hz,add_sub_cancel_right]
  rw [←mul_sum,sum_congr rfl G,sum_comm]
  simp only [← mul_sum]
  by_cases lt : C.card < K
  · exact sc_bound P _ _ hp _ _ _ W eq su sqb S v e hs _ (List.all_eq_true.mp hsmall C.card (List.mem_range.mpr lt))
  refine sub_bound _ _ _ _ _ _ _ _ _ _ _ _ hn hs (by simp) hbig (by simp) ?_ (by omega)
  · have c := centeredOn (n-1) P hp W f hn
    rw [g,h,su,←mul_assoc (mass4 _ _-Q l) _ _] at c
    refine c.trans (mul_le_mul_of_nonneg_left ?_ hT)
    linarith only [mul_le_mul_of_nonneg_left sqb hn.le]

def mult (n w a b c t : ℕ) (l : Ix) (j : ℕ) : ℤ :=
  let z := quad t (a-t) (b-t) (w+t-a-b) l
  if j=1 then z else (sizes n w c l:ℤ) - z

private lemma mult_eq (hx : X.card = w) (hy : Y.card = w) (hz : Z.card = w) (l : Ix) (j : ℕ) (hj : j≤1) :
    mult n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) l j =
      ∑ u ∈ part4 X Y l, if sign Z u = 2*(j:ℤ)-1 then 1 else 0 := by
  have v := part4_val X Y Z
  rw [hz,show I X Z = I Z X by simp [I,inter_comm],show I Y Z = I Z Y by simp [I,inter_comm],show I (X ∩ Y) Z = I Z (X ∩ Y) by simp [I,inter_comm]] at v
  unfold mult sizes;dsimp only
  rw [← v,← pcard hx hy]
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · let P := part4 X Y l
    have h (u : Fin n) : (if sign Z u = 2*((0:ℕ):ℤ)-1 then (1:ℤ) else 0) = 1-(if u ∈ Z then 1 else 0) := by by_cases e : u ∈ Z <;> simp [sign,e]
    simp only [h,sum_sub_distrib];simp [I]
  · have h (u : Fin n) : (if sign Z u = 2*((1:ℕ):ℤ)-1 then (1:ℤ) else 0) = (if u ∈ Z then 1 else 0) := by by_cases e : u ∈ Z <;> simp [sign,e]
    simp only [h];simp [I]

def debit (n w a b c t : ℕ) : Short → ℤ
 | (p,Q,v,e,S,K,l,j,zs,r) => if c=p then (r:ℤ) * ((if a=w then (e:ℤ) * sizes n w c l else 0) -
   (mult n w a b c t l j) * max 0 ((S:ℤ)*(dotval n w a b c t Q-Q l*(2*(j:ℤ)-1)) - v)) else 0

private lemma debit_nn (hc : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) (z : Short)
   (ok : okShort n d w z) : 0 ≤ ∑ Z ∈ C, debit n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) z := by
  obtain ⟨a,Q,v,e,S,K,l,j,zs,r⟩ := z
  by_cases h : I X Y = a
  · subst a
    have hj : j≤1 := by simp only [okShort,Bool.and_eq_true,decide_eq_true_eq] at ok; exact ok.1.1.1
    let f Z := (S:ℤ)*(dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q - Q l*(2*(j:ℤ)-1))
    let cost Z := max 0 (f Z-v)
    let amt (Z : Finset (Fin n)) (u : Fin n) := if sign Z u = 2*(j:ℤ)-1 then (1:ℤ) else 0
    let P := part4 X Y l
    have H u (hu : u ∈ P) : ∑ Z ∈ C, amt Z u * cost Z ≤ e := by
      have p : bucket X Y u = l := by
        unfold P at hu
        fin_cases l <;> by_cases hx : u ∈ X <;> by_cases hy : u ∈ Y <;> simp [part4,bucket,hx,hy] at hu ⊢
      let A := C.filter fun Z => sign Z u = 2*(j:ℤ)-1 ∧ v < f Z
      have s : A ⊆ C := filter_subset _ _
      have bit : ∀ Z ∈ A, sign Z u = 2*(j:ℤ)-1 := fun Z hz => (mem_filter.mp hz).2.1
      have b := short_est (subcode hc s) (hc.1 X hx) (hc.1 Y hy) Q v e S K r zs l j u p bit ok
      have g Z : amt Z u * cost Z = if sign Z u = 2*(j:ℤ)-1 ∧ v < f Z then f Z-v else 0 := by
        by_cases h : sign Z u = 2*(j:ℤ)-1 <;> simp [amt,cost,h];split <;> omega
      simp only [g,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
      change ∑ Z ∈ A, f Z - (A.card:ℤ)*v ≤ e
      change ∑ Z ∈ A, f Z ≤ (v:ℤ)*A.card+e at b
      linarith only [b]
    have p : ∑ Z ∈ C, (if I Z X = w then (e:ℤ)*sizes n w (I X Y) l else 0) = (e:ℤ)*P.card := by
      rw [sum_eq_single_of_mem X hx]
      · unfold sizes;rw [← pcard (hc.1 X hx) (hc.1 Y hy)];simp [P,I,hc.1 X hx]
      · exact fun Z hz ne => by simp [diag (hc.1 Z hz) (hc.1 X hx),ne]
    simp only [debit,↓reduceIte,← mul_sum,sum_sub_distrib,p]
    refine mul_nonneg (by simp) (sub_nonneg.mpr ?_)
    have g Z (hz : Z ∈ C) : mult n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) l j * cost Z = ∑ u ∈ P, amt Z u * cost Z := by
      rw [mult_eq (hc.1 X hx) (hc.1 Y hy) (hc.1 Z hz) l j hj,sum_mul]
    rw [sum_congr rfl g,sum_comm]
    simpa only [sum_const,nsmul_eq_mul,mul_comm (P.card:ℤ)] using sum_le_sum H
  · simp [debit,h]

abbrev Hybrid := Clip ⊕ Short
def okHybrid (n d w : ℕ) : Hybrid → Bool := Sum.elim (okClip n d w) (okShort n d w)
def invoice (n w a b c t : ℕ) : Hybrid → ℤ := Sum.elim (charge n w a b c t) (debit n w a b c t)
lemma invoice_nn (hc : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) (z : Hybrid)
   (ok : okHybrid n d w z) : 0 ≤ ∑ Z ∈ C, invoice n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) z := by
  cases z with
  | inl x => exact charge_nn hc hx hy x ok
  | inr x => exact debit_nn hc hx hy x ok
def debits (n w a b c t : ℕ) : List Hybrid → ℤ
 | [] => 0
 | z::l => invoice n w a b c t z + invoice n w b a c t z + debits n w a b c t l
lemma debits_sw (n w a b c t : ℕ) (l : List Hybrid) : debits n w a b c t l = debits n w b a c t l := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [debits,debits,ih,add_comm (invoice n w a b c t z)]
lemma debits_nn (hc : IsCode n d w C) (l : List Hybrid) (ok : l.all (okHybrid n d w)) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, debits n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) l := by
  rw [sum_comm]; refine sum_nonneg fun X hx => ?_
  rw [sum_comm]; refine sum_nonneg fun Y hy => ?_
  induction l with
  | nil => simp [debits]
  | cons z l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have q := invoice_nn hc hy hx z ok.1
    rw [show I Y X = I X Y by simp [I,inter_comm], inter_comm Y X] at q
    simp only [debits,sum_add_distrib]
    exact add_nonneg (add_nonneg (invoice_nn hc hx hy z ok.1) q) (ih ok.2)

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
  ps : List Hybrid

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  tri n w a b c t s.blocks + terms n w a b c t s.ms + (s.e a + s.e b) + fees w a b c t s.cs + debits n w a b c t s.ps +
    if c=w then val n w m s.p a - 2*m*s.e a else 0

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (ok : s.cs.all (ok1 n d w)) (okp : s.ps.all (okHybrid n d w)) :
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
  have b4 := debits_nn hc s.ps okp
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
    unfold F; rw [debits_sw,fees_sw,tri_sw,terms_sw _ _ _ _ _ _ g]; split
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

lemma reject (s : Cert) (ok : s.cs.all (ok1 n d w)) (okp : s.ps.all (okHybrid n d w)) (hc : IsCode n d w C) (hne : 0 < C.card)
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
  (s.cs.all (ok1 n d w) && s.ps.all (okHybrid n d w)) && (allowed w d).all fun a => (allowed w d).all fun b =>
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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-309759861, -165677523, -16965489993, -100151414372, -440367333641, -479795583041, -965369950621, -157972609526, -233783017010, 0, 0, 0, -28109528131107], [553183829684, 47840123082, 25938272859237, 160333400513296, 675224096791552, 771590259935987, 1509732573654322, 247812999528474, 362995501506698, 0, 0, 0, -80595817354031], [-287089637608160, 1368699060378681, 6282264968208481, -25898010170233504, 122874345625318320, -168209205454609600, 26145186919938532, 2905716959121784, 29223843935208988, 0, 0, 0, -122650626697771], [-1039983913199515, 4448928066884798, 219903676033143776, -333132963161467712, 859324754035013760, 589743399531277184, -673190657449252352, 65676864020209944, 34416962247170640, 0, 0, 0, -10156525417124], [11037724133117678, -49932731125847816, 197210841948141632, 516405680030366208, -293260663540493312, -211664820788112352, -433864425247320576, 2978358569569086976, 524431584656529984, 0, 0, 0, 48950796952771], [-30530609764549112, 153755321176478944, -388470706426581120, 912790449960184704, -543638764387680832, 172828568118826592, -975484385902221184, -1221718436954559232, 5159674626051039232, 0, 0, 0, 3299819040315], [22854434887560844, -68393214615300704, -3633130450139098624, 11657105096018313216, 3899182920515186688, 107275106627194784, -2139752534589582336, -1239872271368402688, -2624488863728293376, 0, 0, 0, 25016441774795], [-554152410636796800, 2697648448121820672, -17312091410234587136, -5559148042016806912, 1042166034098329472, 978490715669160320, -473529168667411456, 2240505332594770176, 114386576598861904, 0, 0, 0, -63014817515759], [15900339488117477376, -79000957011325763584, -11448341414693791744, -4017361264758367744, 950256032592324352, 508869286726833664, -552718699166906624, -269049810202340352, 2211904124991109888, 0, 0, 0, 38936375087192], [-2650351033419097964544, -533691567193711575040, 990208266664856448, 2392626582259199488, 349585023245672256, 185045215369947040, 366437571933783680, 480089769456677120, 86021106514944864, 0, 0, 0, -1403796966594020]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-3691173000625, 17336880912, 57980553364496, -83796639475671, -147078623384664, 563182694379834, -634993912719000, 313635193010871, -69960129242676], [50000909062661, 1498584738228, -729132945207883, 2431039466263983, -2490241507718152, 1306163937408387, 524315509969838, -1647660800164510, 85700853700230], [-551806740477742, -4151741565034, 7137831659299412, -19334551322625856, -14139451048330360, -613966223575036, -427456917548780, -10368270061000764, 11284664695720604], [-1524743690023505, -24716222807661, 25767265161302732, -63869665994562048, 185346120058942624, 322839073624695744, 217425178315743648, -56521580152982856, 80299981385958528], [-10191088401658412, 211840133767979, 149941523419299296, -172459704972036672, -503215967288346240, 65844715213396336, 578482890507902848, 655229904169607168, -393826942557699264], [25285532320118228, -1345070521501990, -723714683512354048, 397266755328404864, -184557073379167008, -157692316185824192, 162815602839612448, 1218258291238903296, 2025328175165973760], [-117605445012547808, -47271545935648616, 6274227684850138112, 2686695747282235392, 307077038391903232, -358040866224050624, -89483633966516608, 482116171975838784, 1433726259010060544], [-87836343781056479232, 60517348849082105856, -1949137931351921408, 1624488511334598912, 366812715747515968, -120776221670456176, -103338664951086896, -25317997799645884, 169224524493478720], [-71623639152090324992, -104063748590384496640, -2503987864110451200, 958266000352144768, 220018864446233248, -25373409936758820, -59887070153419936, -126195296604388208, -158837164959135392]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[-396032508920, 9455554494, 46199288103, 16432750047573, -60537559167733, 100052021216649, -91470921936721, 45260664550380, -9472355240803], [-916014153466, 126766117325, -22256374943026, 109252838876465, -173386519740305, 47187441529928, 117941229842328, -130116750599012, 35354702772670], [22521567775490, -323712676587355, 2300533327825004, 3637114517074349, -7559188539097195, -10155181972081330, -1837901219830080, 7022918003808090, -1329458917294178], [2703854079052, 2186149312856671, -10361273003108530, 17561227374843850, 9517572249861026, 7619535648262875, 14937620431592456, 18264918055122376, -6901774216548336], [490400904192577, -18854036589384496, 96575986637218448, -74475562567374336, -32181078625555676, 44697868415371776, 85699468638238320, 60296671494080776, 9563090880343574], [-3390322585168797, 56913303508573920, -364231802237277120, -306378265897737472, -171778873568881376, -21072085663190552, 79503777448836368, 57582205661185936, -150426141973562464], [1817162054385775, -24298417752781700, 196814201573588128, 40453962106613976, 6468707294483957, 16334778011546916, -412073059388247, -178434192332833888, -646377415766505856], [588843047331201664, 5151840202060572672, 872951298704385664, -75040822405099648, -80676629380378000, 29052722017855200, 47643976808995024, -29282333253885936, 77075720516474064], [-26909113757698727936, 2957807157574364672, 697953307936091648, -8514231196844929, 57348480003681576, -40203595223715296, 39626065453960576, 16196388304484332, 20208579965130072]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, -28903829141, 2785013326763, 2196031138088, -30545802544211, 40229959497381, -525112630865, -24951065474217, 10941626300512], [0, 29397363593, 1556683070554, -19252622328722, 28522990613278, 40345518333053, -79971235390618, 29930375610012, -831252002151], [0, -1162386082655944, -2707350153130978, 11383858631551114, 272966530092790, -1938743861324674, -4320014477906503, -1661067824960226, 2296437718862158], [0, -38213918268084, 2203768172272390, 4092572934217535, 20620182145691204, 11293286997631406, 10657750743884650, -3691644875803852, 6753249689225646], [0, -592882735291930, -4303911269608721, 11449596865116526, -6690826372123189, 13354050735335468, 11036868243485348, 25145475334915636, -11111870875559524], [0, 5933762778873214, 54977606932721272, 7316041760756355, -12608326917334000, -8999149182156455, 238085975639571, 27902938744237428, 46083542545177568], [0, 9995131546123234, 121117726054697984, 42609205496137424, 14812602843759522, 5715910812209684, -15019972743095774, -44201534566387048, -120534851828760976], [0, -768980129168727168, 85107263181985152, -50424245353118232, -5446017453147840, -491201963761177, 15247619833271342, 10416902073005122, -2485054233910997]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 428277869084, -511830509173, -4113331170345, 7293874112755, -2263134447942, -1758239095105, 826151753577], [0, 0, 114520349993, -3345693230287, 4870433913964, 1715515890950, -8080894630289, 6308194648618, -1739825967446], [0, 0, -19206571167433, 12879476609077, 21306025725745, 1606669272503, -15261472855601, -25412203481797, 13942063442880], [0, 0, -28770442294748, -282562722347768, 944175625716719, 849480760969986, 972307057357543, 132434562718173, -13663297656303], [0, 0, 4016002856622568, -1629070003056803, 1211925701239142, -493965047544618, -719100013057258, -2877064437639454, -788946365492761], [0, 0, -2575678009574248, -11581862338830940, -1709282771156818, -2643393063429892, 713394902274717, -304503883234083, 10293512583332138], [0, 0, -12475958105089062, -11063710271342468, -2310692387394098, -1148230970676882, 454268400245509, -7514650894356358, -16502586895741192]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, -110268271123, -233981153733, 1212279312900, -1128236438976, 191245472855], [0, 0, 0, -828619887385, 2158234354249, -768385014991, -1079511045257, 664952955048], [0, 0, 0, -48732418139404, -35552942998266, -17179886811767, -582446207504, 33869174160641], [0, 0, 0, -655752037431262, 467358442281631, 817275671856439, 841268539764689, -23907202899191], [0, 0, 0, -1873696309435951, -320217176037925, -520528188898814, -871027675994839, -3311103973975400]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 181514526998, -484729601566, 313404438002], [0, 0, 0, 0, -679936494489, 98368015735, 545940706360], [0, 0, 0, 0, -13311880821692, -14065581410799, -14044804056718]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, 31998669831583]])
def B8 : ℕ × ℕ × List Vec := (1, 0, [[0, -228650420197, 32997557212756, -233986150653339, 710312169549185, -871377906918312, 396078371547928, -4522356309241, -74734520436439], [0, -278810013017, -347218579951050, 1066606882727552, -2149072957805726, -485965030799142, 3688083167894732, -2657455830016924, 1454560931352861], [0, -1164268408690378, -21139648494495536, 27056098013615852, -64352926942302024, -105578960958237088, -97932759310611520, -45967835503815888, 9089496835951610], [0, -59848830696863152, 270375723902967456, -228111577785236928, -313816485500461888, -162364220836913984, 92428331035959552, 399742795050515776, 209867977181799200], [0, 99764098352730176, -589340239056794496, 843269437327143808, -244024216418350336, -246114119931255136, 345009197307040128, 823642897075907584, -571784741842750592], [0, -82928901870062032, 342564925424555840, -1628330774568746240, -1223443189650160640, -90094254459759968, 436773099944459008, -711997913185115392, -2970174136198648320], [0, -597279657722567808, 5799605992386234368, 3853136055691957760, 580950237156584960, -262687294109685664, -121762933894707904, -635909132237614336, -1523619917349560576], [0, -20715444580123041792, -2703442514141253120, 635880400415290496, 697615080266467840, 386340679226785856, 120894957516829424, -48858171756692376, -351604990898317760]])
def B9 : ℕ × ℕ × List Vec := (1, 1, [[0, 181022928139, -16221916114660, 6360012548448, 150000581969970, -233678482362230, 182461021348986, 11868271317467, -14810684741929], [0, 30443229753319, 628474931552289, -2227875335657088, 1952976047827648, -2092685731670758, -4140994278673088, 66038463514893, 190269036279447], [0, 4466204071086490, -10287875278236760, -1605948870545529, 42980302335362224, 32645290293342856, 2980717547043106, 25808417552014460, -11733541129378700], [0, -12273029161404440, 38924155166413544, 48925694493807256, -107904048246049520, -77022380371692496, -31353723565448596, 269895858212642080, -69362780948679440], [0, -52744463779330952, 253428208284955840, -231669548854617312, -16923560847355494, 63031458524205912, 122972309635436816, 26695489628955012, -7239189164304147], [0, -133306594687143040, 503482960741178368, 497648338233767424, 194300833515828352, 14195948844016450, -116362551541910768, -136181530952033056, -138174520625303344], [0, 64545375952119920, -113017976111623168, -148920698079739808, -112478800489368352, -36318032422887160, -17226053213977076, -246283595769978464, -915100959637470976], [0, 5439430302625325056, 1325564064660783872, 245839167546593952, -123283400947961888, -90399027226874816, 105482477769395072, -626092742500542, 196867894375770880]])
def B10 : ℕ × ℕ × List Vec := (1, 2, [[0, -5666907390, -194027715294, -4376529968374, 16862899499460, -25267088812707, 21771857370516, -11817651212524, 2980545798450], [0, 20580976944, 11372146635339, -18369688818063, -16880929679293, 33581641608229, 19437484829251, -48425916405277, 19966859503275], [0, 13081306247541, 414067452272010, -857660867986337, 600323490473681, -12897691173038, -668353009172520, 7156728781401, 172322974928290], [0, 293817439113625, -30983342824753, -3591067540061649, -10944775517644222, -9651297992668444, -5735340147688413, -4838153617321768, -2458247592798500], [0, 4083984966577202, -7574605859252679, -15047750014745092, -1667339160731055, 4951530692936605, 8600637380272464, 4125938140428875, -17637535656249692], [0, 4951349620626936, -26056572013834904, 11109607865184782, 17013853102433292, 4233563843469432, -18673854407966316, -26086975732350044, -12769960978819066], [0, -38418246123465768, 192792494454777600, 78716644470294288, 29325359515132364, 10573754308666646, -1513863937390719, -59565173312500384, -173326739732823584], [0, -916635071137040256, -181844765192040064, -105236894553216800, 5713123765686467, 21180053524975244, -1683464045594690, -8362618575798121, -41739248603565416]])
def B11 : ℕ × ℕ × List Vec := (1, 3, [[0, -9263228121, 637899920434, 1755480556275, -1783924904915, -7378868167160, 7660155942621, 997349698427, -1833384533995], [0, -12219329560, -3312544273737, 3835533408744, 7103400001040, -6465828902017, -7016197117316, 9391670594906, -2574239854209], [0, 30644505339, -2286944409029, 8910210087034, -13044956448793, 4951252735414, -1879119986864, 6359687548172, -3890271250594], [0, -9791515847223, -191871527002892, 43593658235030, -135881663701452, -172116800858313, -89237682197718, -59709682440775, 394640375080099], [0, -35440677730970, -317411831348881, 557444414138623, 285777808460553, 111133638618695, 101821484245547, -434083117810665, -112565961983252], [0, 127901604748186, 2016743619492488, 28595913205479, -2167022905536906, -3515486553861150, -4226816829519477, -4024020527608998, -2863457327133650], [0, 2899969212426496, 37837116830474728, 24452688188257956, 6724500424996968, 1349360643778799, -1795363817059156, 2995146548703526, 18718022531059236], [0, -248006771367704512, 17924399405143136, 85052968180504, -1659082173264364, -759946551314849, -3157071064119116, 4792992230348515, 1660579728601873]])
def B12 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 36148811166, 301760915675, -416953948198, -814615259027, 1217247543811, -2397937304, -349967820683], [0, 0, -119883050012, 152305483318, 1230751464678, -1634512587446, -669112046090, 634842992092, 125614738845], [0, 0, -411174640648, -2032639203260, 1970491561524, 934082176179, 1127410924176, 658019145583, -2400209484179], [0, 0, -609340981659, -2318076857304, 3994516463416, -1779029952328, 1424753390167, -10846748393096, 2350075996782], [0, 0, -191962352311218, -18799498972745, -46854339678370, -17044780720989, -18854970117432, -3455581393395, -6097715670285], [0, 0, 261396059467647, -393382769291968, -495845633205830, -365450763404603, -484193239489295, -236751966966956, -553271268975013], [0, 0, -382782016079522, 3156322959685332, 779593818055732, 621379894228130, -777126285949227, -1087474182920557, -2388704877259157]])
def B13 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, -29345353494, 229712412278, 55359379407, -258966485079, 23699791513], [0, 0, 0, -153775953608, -210139929339, 368624554671, -88078416259, 22909733871], [0, 0, 0, 5527715219, -102130074838, -112694930913, -48907381135, 725580537523], [0, 0, 0, 1144451223265, 360087982868, 759370623068, 368966131363, 184778935456], [0, 0, 0, 114295040934187, -115627990218176, -46899873425261, -128572422841432, -33096814168072]])
def B14 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 8469399386, -82688609358, 7380514708], [0, 0, 0, 0, -43872408714, 3271634808, 86999336690], [0, 0, 0, 0, -101777079214, -14955407310, -50762191459]])
def B15 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 40642457011]])
def B16 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 918091107285, 11042306952221, -60313006733081, 124977839998868, -104026305911607, 50900569566914, -8387015970483], [0, 0, -20729736627894, 110529562611757, -207369565877385, 113207039060004, 159793762366498, -208546595406854, 73807837758965], [0, 0, 2765747772886412, -7598004253375382, 1440929920950631, -3312399953197414, -13287581021752900, -13977642264496542, 10557309285969834], [0, 0, -17651727742522426, 76593674805994320, -88991922838856480, -109957726763828576, -64573757293744560, 11557888066128542, -28576463000361144], [0, 0, -76050158903053616, 302138703025604736, 267453903015374848, 82724411811259536, -101129049250168240, -179903590584341536, -138649698744967120], [0, 0, -32647164187554188, 421166903779116992, 168012276678067040, -20239353286127800, 29316469867954744, 346001630022887488, 777377904941067904], [0, 0, -3093747942514225152, -678579695284500352, -19441570517972252, 22698871541803544, -77348160156802928, 6152223489789073, 242684979407256192]])
def B17 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 7471443032897, -9471455157145, -25911593104209, 47264429069469, -19177310993144, -2671931366794, 2132014681764], [0, 0, -6363653973703, 27876671884395, -36845752680704, 480524862513, 41204043201741, -38278314784230, 10337715950688], [0, 0, 337810670083692, -556392438271481, 6941489175090359, 8134621559010784, 10425407551091042, 3931704612301034, -924220713705433], [0, 0, -8294497732666092, 23474365168486328, 1717705598480358, 4709369607187871, -6871329473408596, 9444748620436300, -143908505151937], [0, 0, 194402870722088, -5474409572989889, -24212505553443720, -8247207972186945, 10708500937914728, 30046045834340132, -2460998717937085], [0, 0, -13407137309566888, 8648555418893388, -19044303920833700, 3204575668397144, 2846880551584846, -32878385391627188, -232690190092119616], [0, 0, -319456297215806976, -110465899256809104, -7229112229888035, 22444858321893108, -636195263966229, -16067618592004944, 17463949939880738]])
def B18 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 211374906157, -1311370994165, 16029235957, 5035831832015, -3776664302010, -2168576154318, 2013386153210], [0, 0, -906127595262, -1285974988280, 6886973370210, -3082943329875, -4511123004539, 1955541484976, 558103069476], [0, 0, -251311406211314, 142071310512336, -91916495114605, -133096225168712, -4603062410343, -35529110572114, 405645422001727], [0, 0, -19862569404001, 1259966005501444, -286870814081851, -574307910871502, -991995822700654, -1130867639259450, -817334570417092], [0, 0, -1715491460979812, 3898486039519780, 965247226380971, 2918570349731533, 30287915369512, 3314751062316206, -961192110941378], [0, 0, -388985971883389, 1862891970025255, 6216538201959086, 1830321438978442, 5414819561301778, -5666098269659365, 680901269911758], [0, 0, -28336267455495488, -12529561231037632, -2223769185725364, 1862506415910379, 832441524615021, -4835929084163241, -13473907790839202]])
def B19 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -20491382997, -50082277710, 88971090686, 599731146608, -911439781410, 235067077443, 55902394013], [0, 0, -19338441354, -319601075110, 1137368771311, -600924239389, -307589801620, -273684385655, 479085545573], [0, 0, 30598689705, -494541732444, -71208562931, 894308687626, 296308194336, -1305243119050, 406721815250], [0, 0, -533837261296, -1661769848416, 882579206203, 760150532105, 849047551271, 905666011856, -1209444010899], [0, 0, -1517927741915, 5391522541704, 3800666630491, 1909127971387, 598091330778, -2051078963291, -3880554791907], [0, 0, -73921526007146, -57245827629032, -59419667341405, -85476456062498, -87953637297280, -91499471030229, -116062307324600], [0, 0, 6736927521022599, -710177307024734, 578882479187530, -301601411725467, -648206240733025, -848014377679980, -2855031093541292]])
def B20 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, -810159131, 6321798522, 57116249108, 23761249763, -149806023954, 21819305949, 30102016793], [0, 0, -5078519330, -888744104, -102653878571, 178496031534, -19169881993, -32092838515, -18208101367], [0, 0, -10836204412, 129099374456, -294303149622, -131006546680, -87852070018, 257247809242, 10753898682], [0, 0, -29898165970, -368792537069, 118204586782, 158214544595, 120474705168, 440440383137, 7779047048], [0, 0, 32308948984, -543909722940, -333039549410, -200139539527, -114723213149, -269938009866, 529726305149], [0, 0, 546257439388, 1133989968314, 409558472713, 616064644567, 759880749411, 412278548539, 1995941736404], [0, 0, 2860252310503916, -270766892587616, -110368064307578, -44675614568059, -174449587589205, 70375868078872, -540654808925300]])
def B21 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 1222946371, 16485887119, 3929189499, -31069346071, -4176065852], [0, 0, 0, 1300712920, -1079787249, -62324264713, -9544576313, 8488695063], [0, 0, 0, -13287128681, -72675870180, 5941927612, -37553882380, -5807885013], [0, 0, 0, 8707035270, -532312919, -20903138776, 15839615682, -137063525441], [0, 0, 0, -294795868756, 46987915610, -11232648892, 14002191624, -15578348374]])
def B22 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 597635878, 6503957943, 8248803938], [0, 0, 0, 0, 2399738826, 10428423748, -8396392982], [0, 0, 0, 0, -21262132014, 3751473074, -1417467339]])
def B23 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 5890062161]])
def B24 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 2982695521412, -14331174281485, 28479355463838, -27676545705174, 13025682428725, -2562769881407], [0, 0, 0, -9147108479273, 33419051549961, -28252931941046, -24121446687061, 45911147915607, -17645060196743], [0, 0, 0, -2170572492937692, 3291128097668446, 18218409784440020, 26985418890895552, 20639004613241820, -5001377076452979], [0, 0, 0, -2940147655039214, 44468146290859896, 26014758942461584, -6812543651112818, -23046543581940996, -6561663868094224], [0, 0, 0, -27320736787596784, -48317207902852984, -9033870641807052, 9031312926402718, -46639673422139320, -196582240351141696], [0, 0, 0, -323748913058488832, -32983481365470276, 17359350628723886, -12085977296097528, -14912333333363246, 55286075342643408]])
def B25 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 38353210351, -3827112261875, 8223731368205, -5306013396746, -9442383906, 945720212400], [0, 0, 0, 1802051160633, -4869092483348, 1674453946110, 6528735517169, -7635589565672, 2215795418895], [0, 0, 0, 11919171715620, -15460614070127, -4621431496135, 2766136133125, 11927463086070, -7223546529416], [0, 0, 0, 174557310092273, 934558287085765, 1525623753153726, 1672461182619294, 1181876391810192, -96322459695190], [0, 0, 0, -20323238093741744, -11007142227088966, -2488654032242046, 5182088670448094, 8161600518842160, 7077369665828558], [0, 0, 0, -16346226117289330, -2681795345003061, 5374437923140127, 3041797985926896, -9963677233959884, -39957690278290832]])
def B26 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -100581927908, 345469759726, 311556153769, -1108805627979, 259003167825, 234171143637], [0, 0, 0, -120430910636, -460904288685, 1196342661257, 78221199454, -688071319053, 167963308635], [0, 0, 0, 2060732515334, -1681502376331, -468783865724, -640986855716, 87180715193, 858018847972], [0, 0, 0, -770066598052, -1960714789536, 1532726407981, 561589110130, 3900521338623, -1132384089251], [0, 0, 0, 141195139673481, 122528702918063, 84942662178855, 56265945619240, 43640163198010, -14978936381596], [0, 0, 0, -652224108887070, 367012957318939, 32929829498295, 986353021543992, 761048466585700, 2963245084201678]])
def B27 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -8933240689, -99016762682, 29167531525, 143590777557, -40708691118, -37934061201], [0, 0, 0, -17366921149, -32037040638, 189858118348, -71519533895, 2585926640, -39799998599], [0, 0, 0, 9698881295, 115973172301, 40008416246, 15123783339, -248727955677, 49929838546], [0, 0, 0, -148929140907, -135509376232, 42846582833, -4600919617, 15454273790, 387727422671], [0, 0, 0, 854997207881, -18282701426, 180221126512, 117153005318, 120884266052, 298677599265], [0, 0, 0, 10062356054189, -30919169023902, -14268099484216, -24419407889494, -18788710347432, -4905265159718]])
def B28 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -1942736392, 1011640179, -14589987854, 20150287683, -1017275366, 1926298102], [0, 0, 0, 2184135177, 7768987595, -28070814062, -20637915625, -82069624, 1353576736], [0, 0, 0, 2178795092, 45764823880, 9937549769, 4264825555, -8327229676, 4420641255], [0, 0, 0, -2245230067, -11150163534, -1439500447, -3067525907, -72260619146, -13384039081], [0, 0, 0, 754763862175, -90178018614, 13311711485, 50510101356, -75165960994, 341325718717], [0, 0, 0, 20530382194452, 4529908440888, -2500805911915, 4412568132076, 6548340270724, -43314841355515]])
def B29 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -328423894, 1929664640, 1788888812, 6258634700, 346780249], [0, 0, 0, -565713421, 826749790, -8173951936, 2049109290, 47641191], [0, 0, 0, -124606740, 12075681787, 296218659, -3660251084, -2781784111], [0, 0, 0, -1520327697, -6317142658, 180120387, 3592995391, -32062974033], [0, 0, 0, -78993620180, -1619404548, 4069300216, -5004449083, 3526753306]])
def B30 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 564085456, 2208293376, 1352819897], [0, 0, 0, 0, -46531783824, 15870616968, -6504247802], [0, 0, 0, 0, -671365754027, -1110659500368, 2092939112464]])
def B31 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, 1954240371]])
def B32 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -1728134033923, 7120257823719, -9611290802517, 5168303583667, -1050172298241], [0, 0, 0, 0, 7699681050722, -13095360536386, -3005792058109, 14007582355173, -5011981890409], [0, 0, 0, 0, -42595224169419, -944912599914525, -1291809903093124, -1085375100469631, 144739623556175], [0, 0, 0, 0, -27861402002789384, -9731387312949668, 1696656501759257, 8119292624420222, 4298495140228893], [0, 0, 0, 0, -15295528618057996, 1478543494862897, 3721910360550056, -14447841795101036, -69972195044927456]])
def B33 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -333845040337, 1483456307365, -1842508623356, 420384618708, 345027087796], [0, 0, 0, 0, 300255234981, -641228173082, -314625269154, 2684879513568, -1903934927180], [0, 0, 0, 0, -6858185996258, 3500528715154, 3379569803702, -311979095543, -3258918219058], [0, 0, 0, 0, -928207060241623, -1326760607753168, -1205893821644455, -811501790965129, -644624244461201], [0, 0, 0, 0, -2111651599196036, -1432035225122768, 248519740946406, 2028771576254838, 2969136946746350]])
def B34 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, -82253072647, -68384811979, 226745389287, -16778719770, -55816682261], [0, 0, 0, 0, 113048624563, -292980957610, -34497185625, 144040875734, 8921198419], [0, 0, 0, 0, -374712187356, 33526331207, -47683715150, 337485743130, 215955072202], [0, 0, 0, 0, -289473045846, -310456799053, -176894717275, -460697639969, 226821657181], [0, 0, 0, 0, 136774003552863, 37067524260084, 130674303277896, -18581236102730, 289458755662406]])
def B35 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -10487282655, -8383174149, 37727951083, 5386902220, -2380312975], [0, 0, 0, 0, -77387967, 58657488106, 14784140251, -14271625370, -4213260492], [0, 0, 0, 0, -31382489154, -20490526747, -2955078871, -81172345644, -20108226195], [0, 0, 0, 0, -95969190490, 15077794020, -26413810532, 29719658192, 18322882420], [0, 0, 0, 0, 170040262201, -57586321853, 280616846644, -658640135741, 2410844534556]])
def B36 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 348154157, 740543289, 4380186388, 95170626, 292798231], [0, 0, 0, 0, -1972955496, -8014108340, 1486100695, -613437308, 582892800], [0, 0, 0, 0, 7927857283, -498848197, -283671358, -17873684384, 1888281115], [0, 0, 0, 0, 22317374798, -6212489769, -1248396428, 10558961302, 4419551571], [0, 0, 0, 0, 6602753875764, -3709447404858, 2521233769362, -803177536155, -35925096627625]])
def B37 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -230597627, 110947583, -1293926586, 22009868], [0, 0, 0, 0, -13425535, 2201883730, 194801189, 212125889], [0, 0, 0, 0, 3061513722, 414588566, -571046281, -3585290163], [0, 0, 0, 0, -7789354443, 491682199, 1314606232, -6803932063]])
def B38 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, -308331670, 601459085, -305137740], [0, 0, 0, 0, 277033462, 566164712, 836037915], [0, 0, 0, 0, -7597579919, -1948239367, 3836917187]])
def B39 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 1098993970]])
def B40 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 2731022259318, -4892805857767, 1375419741376], [0, 0, 0, 0, 0, -136399116555216, -53165749619691, 81705481542170], [0, 0, 0, 0, 0, -2585355794170328, -3251012895414940, -6431426313087019]])
def B41 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 957516800022, -218772961365, -995693569564], [0, 0, 0, 0, 0, 207142402304083, -37289363519149, 207393359764272], [0, 0, 0, 0, 0, -124231057024011, -609603855879036, 14473847241746]])
def B42 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -16161288520, 74619076445, -4254331380], [0, 0, 0, 0, 0, 100150031963, 21488210759, -3554758480], [0, 0, 0, 0, 0, 3001042937, 8347389432, 135009174921]])
def B43 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 3338534066, 11885454384, 659505323], [0, 0, 0, 0, 0, 17545891486, -4795303216, -2400585338], [0, 0, 0, 0, 0, 3048890985, -2353837062, 26986281966]])
def B44 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 1302064651, 2133421930, 291496371], [0, 0, 0, 0, 0, 4161750534, -2296330039, -1783306572], [0, 0, 0, 0, 0, 2277637602, -2568187165, 8622390048]])
def B45 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, -275010855, 762196402, -181116978], [0, 0, 0, 0, 0, 1153530412, 405944825, -43196944], [0, 0, 0, 0, 0, -115072666, 625840297, 2808458161]])
def B46 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 124806765, -141564508], [0, 0, 0, 0, 0, -976560669, -860959990]])
def B47 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 104537498]])
def B48 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 32450035387764]])
def B49 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 396620518733]])
def B50 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 30909216497]])
def B51 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 5294534950]])
def B52 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, 1217296023]])
def B53 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, 388117206623]])
def B54 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 88818138]])
def data : Cert := ⟨⟨1489868891537544696066746126340882002, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54],
  [], (fun a => Int.ofNat ((27520902800188370420241901937241467731480651007468451093834194684670079194984510032071574056100086719063394164247859294877138782943128938108046320210742131521863832916987540366526147499875706288735518736456951737084753828075568342634059810596034129816707281349281041380867234400908358190694853675191650373107815799062840004349119385304250000508308830933254939104102379942590377048947224407615488622769978129991685754645404101176872413328160999545349331981358896736561581386695621773193915827355472475960901632 >>> (130 * (a))) % 1361129467683753853853498429727072845824) - 680564733841876926926749214863536422912), [(1, ![0, 1, 2, 3], ![0, 1, 8, 3], 3, [], 16313530005284565872093381442440406237184), (1, ![0, 1, 2, 3], ![1, 1, 7, 3], 6, [], 799843595413858939875014698454619258880), (2, ![0, 1, 2, 3], ![0, 0, 8, 4], 1, [], 221954778095829408950247482333742497792), (1, ![0, 1, 2, 3], ![0, 2, 8, 2], 48, [(3, false, 17), (1, true, 4)], 350505841507841708144474511055687516160), (1, ![0, 1, 2, 3], ![0, 4, 8, 0], 110, [(2, false, 31), (2, false, 7)], 95172992939725887221339270333872472064), (3, ![0, 1, 1, 0], ![0, 12, 0, 0], 21, [(1, false, 8)], 79295474764692171862773090379148296192)], [Sum.inl (4, ![1, 0, 0, 1], (6300), 2100, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 185312421393751679125649273569411072), Sum.inl (7, ![4, 0, 0, 1], (20177), 9978, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (1, 4, -1), (1, 4, -1), (3, 8, -7), (1, 3, -3)], 64905560676993711556205758117838848), Sum.inl (7, ![0, 1, 1, 0], (6300), 2100, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 88008800958262327575455437252722688), Sum.inr (8, ![0, 3, 2, 0], (14560), 2240, 840, 7, 3, 1, [(0, 1, 0), (0, 1, 0), (1, 1, -1), (1, 2, -1), (1, 3, -1), (1, 3, -3), (1, 4, -3)], 24773176186997652608248784214818816), Sum.inr (8, ![0, 1, 1, 0], (5600), 1120, 840, 7, 3, 1, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 6, -3), (1, 8, -3)], 49546352373995305216497568429637632), Sum.inl (7, ![4, 0, 0, 1], (20580), 7560, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (1, 4, -1), (1, 4, -1), (3, 8, -7), (1, 3, -3)], 56339369108298647172179336403877888)]⟩

theorem solution : CWBounds.UpperBound 26 8 12 6711 := by
  apply MomentCuts.proof 6711 data
  decide +kernel

#print axioms solution
