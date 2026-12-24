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

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  tri n w a b c t s.blocks + terms n w a b c t s.ms + (s.e a + s.e b) + fees w a b c t s.cs +
    if c=w then val n w m s.p a - 2*m*s.e a else 0

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (ok : s.cs.all (ok1 n d w)) :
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
    unfold F; rw [fees_sw,tri_sw,terms_sw _ _ _ _ _ _ g]; split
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

lemma reject (s : Cert) (ok : s.cs.all (ok1 n d w)) (hc : IsCode n d w C) (hne : 0 < C.card)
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
  have p := posF hc hne s ok
  have q : 0 < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : 0 < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  exact (not_lt_of_ge g) (add_pos (add_pos p q) u)
end MomentCuts
namespace MomentCuts
open CWBounds Finset

def check (n d w m : ℕ) (s : Cert) : Bool :=
  s.cs.all (ok1 n d w) && (allowed w d).all fun a => (allowed w d).all fun b =>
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
  rw [check,Bool.and_eq_true] at ck
  obtain ⟨ok,ck⟩ := ck
  apply reject s ok hc (by omega)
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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-7439219, -246011526, 5078455, -15800372312, -79255070758, -329615950171, -377287503819, -696134195912, -119323837014, -163709290640, 0, 0, 0, -252574403], [84953297181, -72694450925, -1355456750, -5224481013079, 33975177395592, -64114837365552, 83211867564678, -20765497934932, 4823074691108, 6159700857137, 0, 0, 0, 5184979317], [4505455148041, -5029866095481, 601529667116, -12378969720581, -1460283819460540, -116757828602731, 661557565675396, 201416707407993, 156047315863292, -1551613840009704, 0, 0, 0, -333777685626], [-12603110985180, 12263485374675, -3138777787580, -864576626190302, 799662284115087, -2349461619464043, -1358078889451875, 2449859623228197, -2448412727695791, -1076238330384617, 0, 0, 0, -883735214182], [-29280279191097, 151948282914829, -799331587874694, -3773384103683953, -6982685358172546, 13143675917537352, 12050392651285050, -8069265564035939, -31202191385147540, 6564221564577745, 0, 0, 0, -8227493423147], [148726744842717, 3539558162085062, -23751512739640740, 60433966935358568, -51592753981899000, -38507796418577056, -4555038435361191, 14461727534351930, -6284981796357846, 50254300441914264, 0, 0, 0, 31177414147809], [-1700083932117132, -9369005857216910, 69473098991919336, -162437227397196224, -97833616238751648, -41281566957632424, -8955719628354019, 9934974566189088, 36852078335155160, 97707207930898800, 0, 0, 0, 34027462885480], [-9095991426872738, 240940561837479520, -1206236022171555584, -487277031487982976, -19385732540504052, 31637856053252700, -11480833526414294, -20432112034620368, 114252046479572512, 22425696124041064, 0, 0, 0, -28976173283749916], [3790648793866953216, 5618591765564983296, 1189600626522673408, 133371495071437408, 2700410579869932, -7707817787831114, 5776575857222773, 3709260612205466, -25388942171596640, -8012730147256775, 0, 0, 0, -6356249673261152256], [10850500929616705536, -8526354122375987200, -1643477836131741696, -261508550741494208, -19834469935250220, -14079498930060808, -38479088299377400, 20423136563710456, 15139686298953870, 68386607100459120, 0, 0, 0, -1379217181014353920], [66149273130917044224, 66054711957202804736, 10319363021924257792, -57826854498501200, -37557988816471072, -21466165430353640, -23093907618588704, -22241884135934000, -31667738589335488, -18006281789463416, 0, 0, 0, 99768284817184964608]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[0, 117696198294, -40554975, -1943154010604, 3556176474131, 803933370061, -10351912727339, 13479298621602, -7704847633516, 2043185623751], [0, -1932742530528, -3371709169, 26521246767173, -84261465645282, 59902517260026, -26954972283800, 2100918828819, 5587097801859, 19061732062796], [0, 52118295197158, 8949800818220, -247606453713499, 1345970816106756, 3041011017137812, -66758944606655, 856392239969387, 1555075566547680, -3901544890941678], [0, -29022394567004, -16410754186805, 1254270509409004, -1387467417935122, -1212546094167500, -2929626743365542, -5016666954383564, -7381699237627592, -5497011622788111], [0, 209928555643636, 94740530408459, -3959152266229464, 5093511545574370, 75003513096561, -16049946809430528, -9832686612519204, 8690573490577474, 3650155251496882], [0, -484658025529306, -159469517066087, 8817955491909751, -18011103484309610, -30052812685650504, -10460804872052148, 13663829094322684, 19134537045511924, -19399449492180544], [0, 3481762759584866, 8370091023763790, -165831287701808000, -64675651391668592, -5651525507226046, 11672822174607362, 1396891847726087, -6768108648307793, -18717846327582512], [0, -233372160379833952, 996806749466562432, 38255283571965648, 17567810536058858, -1125509770242759, -1461081714032236, 1499836344095636, -40067809008880, 2262888303014670], [0, -2165112328925878016, -504246542740802688, -80797316302215936, 27209797832183616, 5839297391895809, -4048763826707659, -1379713813716416, 579023533141426, -11015849366383320]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[0, 0, 3327401, 390587454105, -1495584032095, 1534907883808, 1174863782396, -3044630674763, 2279095105573, -552015775796], [0, 0, -9993741670636, 45706290510590, 46939430562029, -205658531551810, 544364310035789, -130648217848367, -266356227478133, 112789920901503], [0, 0, 53332792425555, 75220609442778, -229505693734879, 581739860916032, -691890212139634, -885112599302310, -1277366287401287, 428008634906569], [0, 0, 53791261334044, -126014941369859, -506813267772520, 1809172107719135, 841817646765979, 1192410193212457, -365299902588549, 21183958073352], [0, 0, -641104203698272, 3798832280490610, -6956479999549595, -2679061499219069, -651466664871965, 1814788957350722, -582717354819334, 284134809485066], [0, 0, -208839751339412, 843248688639127, 236554980384521, -132345822200530, 229253569906960, -520561728104583, -3031006148888416, -9567219674473904], [0, 0, -5768601289739370, 21590455941176620, 10645728657962222, 4734566052137002, -444494140636814, 662159790340613, 1614980054785428, 1668293001391743], [0, 0, -98449537778619856, -24039224946598380, -4783672823113270, 1152607659736409, -622995498558320, -2103644652315329, -2122730074271889, 668036139679597]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 0, 0, 2438404047, -119618883958, 348238431352, -283257247124, -123611831739, 265721220566, -89918963001], [0, 0, 0, 213874215583, -514954995010, -20499413204, 935131665899, -938735752817, 345857179349, -21810900694], [0, 0, 0, 80120764910126, -187669163701215, 78477179644560, 55565322655992, 155154886541404, -52692948387016, 11710744803160], [0, 0, 0, -13141423290771, -10776740827652, -270792301984190, 97182663662527, 276888830611416, 437837178452020, -427663169377740], [0, 0, 0, -173764373509385, 640859210170574, 684178186950191, 659799187117409, 392203212836472, 406465547511866, 375974418147311], [0, 0, 0, -294152674733799, 355937905628690, 782499730910239, 427428263268001, -198684028929183, -1036887204206690, -1588464373300452], [0, 0, 0, -6293292223847233, -2400206901304234, -199385044237272, 390376571589898, 254906685173109, -18703905112833, 614714014764147]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 0, 0, -2177202989, 21535038297, -49406464739, 39871433835, -7745448662, -2462910801], [0, 0, 0, 0, -30042018648, -45086230907, 116950056185, 123208162591, -259699549234, 97592111358], [0, 0, 0, 0, 1423344385335, -1673396349933, 767482619035, 2139951061640, 1259683931785, -604190434449], [0, 0, 0, 0, -23404225125187, -116552352124059, -75122822350096, -31140885231657, -10998384788430, 39020956637414], [0, 0, 0, 0, -107179130998875, 13385316418976, 31580350532750, 48611484201562, 84613746375879, 99138262862248], [0, 0, 0, 0, -466588377788322, -128066640766500, 59153156340270, 76442358245706, -49302687341746, -501387574698285]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 0, 0, -3142586135, 12484018227, -14218605933, 4875704957], [0, 0, 0, 0, 0, -8976944380545, 10513566168759, 8109455878039, -9056580648346], [0, 0, 0, 0, 0, -29515937462862, 6851458526883, 36508982109279, 69901014043481], [0, 0, 0, 0, 0, -70761893364839, -46832247506868, -28963719675172, -10161490560286]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 0, 0, 16597357673, -18043042258], [0, 0, 0, 0, 0, 0, -17802480214933, -16376070474320]])
def B7 : ℕ × ℕ × List Vec := (1, 0, [[0, 117682066827, -36875421, -1942954147120, 3555728389992, 804041831385, -10351416686683, 13478684292117, -7704492657994, 2043185439246], [0, -1932738455719, -3199486528, 26520572805420, -84259280985544, 59899906101006, -26954980501915, 2098419114749, 5588137300989, 19060625196390], [0, 51983543309377, 9201010738991, -248892083100527, 1345022565984213, 3035369958765704, -62555445867203, 859373962224628, 1559145099493027, -3881756461234218], [0, -28607126865934, -14568922312468, 1244880970665800, -1372652544943392, -1195953961875488, -2959337103861903, -5033474816152703, -7365327210817394, -5516060094968093], [0, 211492494133415, 90427828654699, -3968257850952730, 5123748889508588, 88323532691474, -16070290996435284, -9827410934241902, 8758625698999283, 3703214826081698], [0, -480652377226179, -180495967502618, 8821801850152055, -17977541108947532, -30011151218465068, -10469816542035032, 13641918942860486, 19127752853029728, -19397423140211936], [0, 3563107145904851, 8101654321690342, -166356160827016096, -64873252230617152, -5703077859332589, 11629255865922482, 1392336531812944, -6695454849019842, -18773089838575104], [0, -229817830387642432, 993272199177934592, 36639788868291296, 16735712722649588, -1464871792247864, -1537748782361418, 1601146761524709, 226971931577620, 2051275948439888], [0, -2165565455353103360, -498516745885807808, -80587755683192144, 27307470390690332, 5865114392592852, -4048491345338718, -1395077560264110, 546322226533370, -10991121213167936]])
def B8 : ℕ × ℕ × List Vec := (1, 1, [[0, -5486681045, 919278, -9363242770, 264676614760, -870173182466, 1235389092226, -906771875724, 354400472956, -66766482154], [0, -5494277485, 23463129, -792154466501, 2902608804685, -2952319682420, -240454303337, 2733211037562, -1541977934068, 341460765891], [0, 184351768283, 1690497343, 11814221689323, -16187335678363, -18788901033519, -18899976511047, -36742279572373, -56774581649770, 26969521066588], [0, 762009918927, -5313447862205, -47763632380995, 70988927271838, 363163343831958, 444121733681549, 136255626547221, -346133135031234, 84739698712324], [0, -8489591668916, -370448213292065, 1328554889971807, -1590714636222989, -818578603117578, 693907452032018, 1271772228655879, 114799362386856, 353623493749212], [0, 11071569147844, 155189273330070, 1784131344490820, -886581813369944, -772098499831294, 18464127739845, -250496458337280, -3815520310129962, -10212198962868194], [0, -4548799522931, 6073288341988843, -19139162071675688, -12722875975907788, -4407987909510356, 1769070749040665, 2544045227852222, -1716544309623893, -1231482969656567], [0, 5042885221520099, 81950825161284528, 23043309935536240, 4517305818689287, 733007189802532, 1969903603451883, 3590058810052123, 2172461340289437, 3932855555668764], [0, 1101833181699647488, -62766470000137976, -16649377068345944, -3978877348143664, -3844705813851304, 1441027561163362, -1194994977057821, 1581086344288824, -2590721356380876]])
def B9 : ℕ × ℕ × List Vec := (1, 2, [[0, 0, 131590, -4550728644, -15053315283, 107763951739, -209610352223, 187454336339, -81333653043, 15340021215], [0, 0, -11581981, 292914181662, -288755487486, -934092233525, 946081499662, 919179981429, -1427658885582, 491212257709], [0, 0, -12241257210464, -34689488909425, 177608129089637, -120810863301352, -43636054650309, 51295121794076, 39152837108754, -2792184070809], [0, 0, -546769073811, -47160732720738, -39077081598176, 154476158012725, 357264253484566, 482774416636809, 360099340598104, -245990111240598], [0, 0, -7699005547468, 92783978414005, 561091206688483, 655334356275261, 357853485844397, 5260484589014, 9057417546148, 847943158220511], [0, 0, 65399166979771, 721334310077090, -955717541252198, -888076851561870, -484341516866463, 370486534168145, 1331355639083162, 1428306753334938], [0, 0, 428840569502052, 6293446862745771, 1497702362353326, 392744542031326, -218145288663921, -96070389988437, -123760964775677, -1885345273816480], [0, 0, -25152258327530196, 1870055161440308, -987817983044555, 479661016457254, 23489550640632, -236320669595821, 78434491067088, -159343185265786]])
def B10 : ℕ × ℕ × List Vec := (1, 3, [[0, 0, 0, -7439877355, 3718713827, 50636466194, -75998326101, 7104571168, 30906624195, -11482497517], [0, 0, 0, 7631514020, 54814102655, -97930452190, -63995783752, 146107479298, -39551201090, -11546467081], [0, 0, 0, -198103223702, 143957659768, 262946410852, -12596069331, 31739509850, -432203218951, 274218339218], [0, 0, 0, -15209688262766, 6629970054272, -13958409537897, -4883862681156, -6026633607229, 18239979478316, 28137918234944], [0, 0, 0, 13933871320335, -56110174633177, -80809508488726, -99849920662525, -100138220212390, -81878531171537, -5036638904181], [0, 0, 0, -18914167189422, 237129437039130, -24753502825441, 1766217077199, -111921393900560, -297700241158, -101848771652271], [0, 0, 0, -798231921554108, -218462815240307, -94156299372604, 64208690617387, 53871494643400, -13059317314186, -395561497893302]])
def B11 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 0, 0, 2067015206, -883470918, -9400709507, 11022580577, 555746555, -3360509079], [0, 0, 0, 0, 13866052223, -8367847752, -8416221484, 637083419, -29235401369, 31527179806], [0, 0, 0, 0, 23960811692, -42125732317, 10512855683, -1303852042, 14455089813, -5482064837], [0, 0, 0, 0, 28564602672, 16680098821, -76644922721, -63042748784, 63170660847, 31256228132], [0, 0, 0, 0, -15286256336939, -688728500898, 13728931250866, 24370988557402, 29658966766485, 37215762135066], [0, 0, 0, 0, -53946234002651, -38865088001455, -23934590752407, -12924761382048, -7462197400228, 362834762923]])
def B12 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 0, 0, -4624527326, 1927324754, 2684293527, -380299642], [0, 0, 0, 0, 0, -1289846293, 6222760568, -5969966192, 5083013744], [0, 0, 0, 0, 0, -349056639137, -829172099561, 150255523031, 1102993363581], [0, 0, 0, 0, 0, -7281956949526, -5826809041686, -9132585437040, -5440668731704]])
def B13 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 0, 0, -2095330103, -897746923], [0, 0, 0, 0, 0, 0, -2000796085, 4669833068]])
def B14 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 3151142, 390558584414, -1495474180234, 1534790970282, 1174761288201, -3044400295066, 2278933695053, -551977274442], [0, 0, -10085422021128, 47252488589860, 46569350193424, -209711967441380, 554022337348189, -138959404478246, -279167012837562, 117099880883172], [0, 0, 53812208068784, 80859142645628, -232418102234173, 586422114056477, -741721864406093, -917934467545959, -1299450844445013, 436689272942122], [0, 0, 56190462867085, -128151824433428, -494837897163534, 1799900170201554, 825345230549351, 1159157787762282, -384338387177990, 31158571701768], [0, 0, -653044767305442, 3778568967233270, -6911013220557130, -2627192689386952, -633843114331964, 1822861168013094, -610596564956900, 168771777258199], [0, 0, -206961101131282, 791242349792450, 349457576561744, -76546917948058, 233638698419460, -544216731211654, -3016876175065234, -9556625244198342], [0, 0, -5844200006395188, 21733207171879404, 10740128695595148, 4756491870312437, -413890939888428, 685048474585902, 1661840197819275, 1706857623307729], [0, 0, -97200430624411200, -23941542006394204, -4660424450407683, 1211280635398988, -598595562473454, -2088245233210699, -2081406669242995, 703988561852005]])
def B15 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 131744, -4550322639, -15053865778, 107763049630, -209609728172, 187456990488, -81336226326, 15340797717], [0, 0, -12641676, 292923195208, -288751081288, -934131180922, 946136048470, 919207229602, -1427684746167, 491233205646], [0, 0, -12172181063051, -34392592440388, 177161195150342, -120211957979457, -44191340056358, 49695656458290, 38048946616549, -1245240658748], [0, 0, -791216120830, -47940805979137, -33488116561050, 150711840672464, 355691482488352, 484081629746364, 361324597512662, -245277367089468], [0, 0, -7749876696852, 92851934105581, 557601416652827, 658830379369313, 358965403098671, 3323843144335, 7017718522373, 848023108634616], [0, 0, 64946553369690, 722915725077248, -956882998014949, -886421187685798, -484308642598597, 369174497053893, 1331231219627120, 1431824767252915], [0, 0, 433802329828534, 6288511954766938, 1502016830550988, 391581449890642, -218327703436134, -95604369519504, -123765400594844, -1882605105706142], [0, 0, -25191887782801628, 1889542632875822, -983590898618057, 480858555100598, 24032726444735, -235020135696171, 77010892358540, -173840128237589]])
def B16 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 19309, -563691026, -18008329142, 19223139504, 43938547893, -46804012038, -23879345378, 25212204281], [0, 0, -71550, 24236439888, -35022009148, -26365592509, 18959007334, 73424741439, -81882855026, 21340288513], [0, 0, 140953853, -229733715169, 655973479626, -921776532384, 418683337427, -182970339912, -124326295578, -20862438059], [0, 0, -3358604490, -1216161025294, -634081352287, -692898199469, -3040673391332, -2141008959722, -2830450787166, -1308055145919], [0, 0, 603694740020, 5821241385696, -17222099950282, -12514361113623, 2821560067107, -4155318784483, 8057479006619, -7629165676356], [0, 0, 1340821417982, 17713711926364, 12093787056255, 14803439924230, 17510786893889, -20088851597, -12228310188362, -44388720466692], [0, 0, -12030320928909, -474830757178719, -138862102004941, 62907935021821, 154221667582194, 138553837244876, 19136693118936, -151198561127338], [0, 0, 11273350075888488, -354985418026834, 64246342595530, 89093543663176, -53948075272630, 101445777182798, -22575421464437, 230974452041560]])
def B17 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 0, -227041223, -1330658525, 3218104567, 3724547589, -8520613861, 1524349830, 1610940706], [0, 0, 0, -302128633, 321285063, 9364181387, -12857982338, -1260855981, 2981589520, 1754207867], [0, 0, 0, 479264613, -6527266842, 7463216553, 2486648403, 3635387819, -14557565209, 7021211782], [0, 0, 0, -12240870912, -31594655870, 22021556765, 14170440596, 17684242108, 18240156712, -28300740327], [0, 0, 0, -29967442901, 238202146370, 142946773287, 49269502870, -29679835442, -143522137471, -228111978566], [0, 0, 0, 9073335259227, 21849437401136, 19527978595270, 20338437319813, 20547439062437, 20161353672996, 22895594101632], [0, 0, 0, -275168162122413, 41749834292149, -15844240665146, 4571537374185, 10008076965649, 690461772321, 69067859098229]])
def B18 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 0, 0, 12870444, -592181211, -319908796, 1398564689, -112520230, -276116485], [0, 0, 0, 0, -437801955, -803904387, 2601848712, 118059871, -1635001840, -46526636], [0, 0, 0, 0, -1236509161, -4059986311, 277942279, -1047778554, 2638615484, 1945314127], [0, 0, 0, 0, -5930073177, 2722011301, 2886465725, 1357298854, 5073233940, -4651021100], [0, 0, 0, 0, 81919895157, 10882509878, 51785085217, 20597813292, 56558662025, 1763038151], [0, 0, 0, 0, 4033979775088, -6241004177619, -1668345868372, -5533499543254, -718036915271, -12229332645386]])
def B19 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 0, 0, -124078815, -68501599, 392496391, 23771657], [0, 0, 0, 0, 0, -204452961, 649526140, 55528194, -112289951], [0, 0, 0, 0, 0, 1157156214, 332344309, 422337430, 24347119], [0, 0, 0, 0, 0, -80915626, 262124930, -78241812, 1624863185]])
def B20 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 0, 0, -21812450, -135451778], [0, 0, 0, 0, 0, 0, -236287110, 38050447]])
def B21 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 2439418090, -119615321946, 348218902013, -283234864913, -123612728201, 265710721014, -89914978795], [0, 0, 0, 213886206043, -514979713800, -20520665309, 935202011669, -938781735738, 345864161552, -21810487965], [0, 0, 0, 80033095389521, -187423168136508, 78457452832371, 55567479003364, 155041357059166, -52584958055993, 11768508572937], [0, 0, 0, -13141643263721, -10481469113744, -270766453973734, 97553833879993, 277381850815486, 438615571448654, -427493016571927], [0, 0, 0, -173890564195493, 640861025148716, 683778438908699, 659065619479505, 391434884622541, 406555077562200, 378056416473532], [0, 0, 0, -295033952858450, 357298623422322, 784298500416950, 429464103200368, -197394195855612, -1036303962347407, -1589794998375714], [0, 0, 0, -6295645196500789, -2402066040751048, -200623323702826, 389812951075247, 254990458043209, -18325784176738, 615106817701027]])
def B22 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, -7439727051, 3718176855, 50636842883, -75997885475, 7103427795, 30907489092, -11482712962], [0, 0, 0, 7629226353, 54817428054, -97929742814, -64000316181, 146112514367, -39555235965, -11543970407], [0, 0, 0, -198103289103, 143952571762, 262956552359, -12593914544, 31725497736, -432195313674, 274217762924], [0, 0, 0, -15216142955539, 6634304085459, -13970783071720, -4892085949219, -6037293956381, 18245841780616, 28152839994871], [0, 0, 0, 13920005372762, -56149632375440, -80641301953153, -99669827500880, -99896914030348, -81758240814539, -5017329723258], [0, 0, 0, -18892500603115, 237083802058273, -24839923828317, 1655332438704, -112043474429334, -403938659686, -101885329365978], [0, 0, 0, -798285465757676, -218443667176155, -94130637975452, 64258694145279, 53923836379917, -12998157503161, -395541172642886]])
def B23 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -227062602, -1330646585, 3218482338, 3724108398, -8520844044, 1524595660, 1610995655], [0, 0, 0, -302104410, 321112960, 9364696098, -12858740061, -1259856801, 2980786627, 1754434548], [0, 0, 0, 479206039, -6527336900, 7462626333, 2487742086, 3635311973, -14557505517, 7020822829], [0, 0, 0, -12240646687, -31592964764, 22020767717, 14170065218, 17683530808, 18239825067, -28300836463], [0, 0, 0, -29964852181, 238177622648, 142924132179, 49259126623, -29685182119, -143514861324, -228094626271], [0, 0, 0, 9063469543442, 21824892965892, 19505994685336, 20315026533468, 20523374942799, 20137191631548, 22867557736976], [0, 0, 0, -275172561798806, 41753233936470, -15842416871418, 4573643934229, 10010182098105, 692146286826, 69071043271727]])
def B24 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -32251542, 33381314, -754005148, 1151025425, -46094754, -33444956, -303560169], [0, 0, 0, 45524514, -100772428, -741207529, -534179929, 1749486756, -350190268, -427403248], [0, 0, 0, 14068663, -1252768181, 1405600242, 1201072486, 644030315, -2582529340, 1110318684], [0, 0, 0, 82941590, -1094939551, 2461535883, 677935552, 385322139, 647824972, -3802682669], [0, 0, 0, 189325022, 4854481848, 126479706, -813193405, -1261797901, -3948345717, -2257263097], [0, 0, 0, -26730329594, -73812163231, -53428240913, -46692902935, -58215726514, -45049978982, -35812564919], [0, 0, 0, 40444255356577, -5194061190836, -4009463784219, -1931436788835, -4371561174061, -2010050726913, -1347405394885]])
def B25 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 0, -17125238, -37798898, -106038440, 233007447, 6399926, 5853893], [0, 0, 0, 0, 8952295, 93665071, -304773842, -124124667, 19172376, 29941434], [0, 0, 0, 0, 30015865, 436013051, 86645899, 113785021, -81958943, 33210662], [0, 0, 0, 0, 25391571, 116950156, 92149109, 35285214, 846308969, 168902795], [0, 0, 0, 0, 2179001162, 67928304, -155501286, 142987204, 351107754, -2078912650], [0, 0, 0, 0, 1998088434952, -403790644334, 74798577886, 76326996305, -416696876176, 2010370763916]])
def B26 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 0, 0, -13617635, -61291161, -46683724, -4810351], [0, 0, 0, 0, 0, 56653725, 53721332, -84429062, -25501151], [0, 0, 0, 0, 0, 207254752, -76560004, 14015437, 252754796], [0, 0, 0, 0, 0, -3583213511, 2148401118, -2157553390, 3708569308]])
def B27 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 0, 0, -20105569, -30167324], [0, 0, 0, 0, 0, 0, -80273941, 53500048]])
def B28 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -2177357554, 21535060096, -49406253975, 39871885172, -7746359793, -2462580910], [0, 0, 0, 0, -30042646458, -45088957293, 116958006526, 123209441480, -259706561528, 97595320150], [0, 0, 0, 0, 1423407585967, -1673424807483, 767440041158, 2139914432654, 1259628369267, -604252494211], [0, 0, 0, 0, -22732000477326, -116751107492421, -75400306094843, -31487246143188, -11560097056997, 38412162455441], [0, 0, 0, 0, -107620037926913, 12324853519924, 30948483177574, 48427104624533, 84690329661252, 99705692117680], [0, 0, 0, 0, -466580062452892, -128057114598415, 59157382952722, 76441745947835, -49306763614190, -501395210348994]])
def B29 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 2067030526, -883396040, -9400852180, 11022611176, 555663076, -3360411731], [0, 0, 0, 0, 13859491483, -8355885396, -8419458385, 636553469, -29238435288, 31528694315], [0, 0, 0, 0, 23964085097, -42127003713, 10510703960, -1302056726, 14443484451, -5471533261], [0, 0, 0, 0, 28563702872, 16674528329, -76639050438, -63040478374, 63169010845, 31250403725], [0, 0, 0, 0, -15128169274259, -583029676773, 13781637781163, 24385468688271, 29655200615714, 37184538236083], [0, 0, 0, 0, -53972672575977, -38840056197441, -23857811091107, -12810456618585, -7330020467294, 521972183478]])
def B30 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 12872795, -592171415, -319914389, 1398557406, -112517116, -276116739], [0, 0, 0, 0, -437804322, -803872148, 2601879910, 118091568, -1635047965, -46559156], [0, 0, 0, 0, -1236508327, -4060060861, 278019453, -1047770416, 2638568159, 1945340553], [0, 0, 0, 0, -5930014860, 2721926282, 2886360655, 1357250085, 5073179727, -4650925922], [0, 0, 0, 0, 81916846270, 10883433114, 51784214247, 20598214617, 56557476735, 1764568721], [0, 0, 0, 0, 4034274429506, -6241070273331, -1668227173960, -5533525650735, -717895830164, -12229508592385]])
def B31 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -17125445, -37799302, -106037297, 233009181, 6399793, 5853883], [0, 0, 0, 0, 8952051, 93665993, -304775718, -124122799, 19172390, 29941834], [0, 0, 0, 0, 30015972, 436012585, 86647198, 113785028, -81959368, 33210359], [0, 0, 0, 0, 25391950, 116950672, 92149321, 35285458, 846308068, 168902359], [0, 0, 0, 0, 2179005598, 67927599, -155504552, 142987913, 351107219, -2078917131], [0, 0, 0, 0, 1998123628517, -403797866127, 74799711563, 76328223298, -416704288338, 2010406246313]])
def B32 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 884432, -4694482, -522128, -32796288, 17722, -1892629], [0, 0, 0, 0, 1452725, -315240, 60104183, -656755, 6923618, -3675051], [0, 0, 0, 0, 3551208, -96042630, -3655008, 13918047, 27918568, -24254], [0, 0, 0, 0, 13075994, -52578427, 21658664, 6382347, -182868646, 18242647], [0, 0, 0, 0, -430381662, -31634401, -8016429, 17398129, -64171352, -422524368], [0, 0, 0, 0, 24230878471, 929914980, -1924360110, 1961999307, -1134422068, -24461509993]])
def B33 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 0, -2267657, -3616167, -12805631, -474744], [0, 0, 0, 0, 0, 417847, 21855567, -6328696, 2237093], [0, 0, 0, 0, 0, 42595675, 1822519, -6428366, -43947141], [0, 0, 0, 0, 0, -661654368, 111300959, 109937732, -652772529]])
def B34 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 0, 0, -7422002, -7400116], [0, 0, 0, 0, 0, 0, -223323235, 223983733]])
def B35 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -3142562214, 12483899091, -14218483433, 4875648018], [0, 0, 0, 0, 0, -8976076925014, 10513853521717, 8109719580532, -9055996850839], [0, 0, 0, 0, 0, -29414610075239, 6915124882188, 36545571035089, 69910221512128], [0, 0, 0, 0, 0, -70788084439006, -46803542007496, -28894391502746, -10049882713284]])
def B36 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -4624464281, 1927150421, 2684432125, -380424882], [0, 0, 0, 0, 0, -1290308210, 6223315903, -5970141180, 5083293457], [0, 0, 0, 0, 0, -349065932698, -829200361776, 150264369109, 1103039339468], [0, 0, 0, 0, 0, -7282271743662, -5827097129494, -9132935988304, -5440847798532]])
def B37 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -124078423, -68501810, 392496264, 23771603], [0, 0, 0, 0, 0, -204454282, 649526380, 55528336, -112289306], [0, 0, 0, 0, 0, 1157154269, 332346005, 422336241, 24347651], [0, 0, 0, 0, 0, -80916254, 262122641, -78241902, 1624861778]])
def B38 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, -13617583, -61291163, -46683754, -4810360], [0, 0, 0, 0, 0, 56653737, 53721361, -84428986, -25501132], [0, 0, 0, 0, 0, 207254948, -76560044, 14015601, 252754846], [0, 0, 0, 0, 0, -3582955042, 2148245208, -2157400324, 3708305446]])
def B39 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -2267657, -3616169, -12805628, -474744], [0, 0, 0, 0, 0, 417848, 21855556, -6328699, 2237093], [0, 0, 0, 0, 0, 42595681, 1822519, -6428368, -43947162], [0, 0, 0, 0, 0, -661659526, 111301907, 109938609, -652777399]])
def B40 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 1389890, -2398486, 3396137, -535991], [0, 0, 0, 0, 0, 2061683, -6028478, -4845974, 1617825], [0, 0, 0, 0, 0, -17712368, -9357748, -2467096, -19687659], [0, 0, 0, 0, 0, -550469914, -185030911, 183028230, 560251980]])
def B41 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 0, -1571168, 1570676], [0, 0, 0, 0, 0, 0, 62156129, 62175578]])
def B42 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 16597357163, -18043132744], [0, 0, 0, 0, 0, 0, -17801864657197, -16375421612187]])
def B43 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -2095332626, -897752081], [0, 0, 0, 0, 0, 0, -2000807468, 4669838429]])
def B44 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -21812488, -135451755], [0, 0, 0, 0, 0, 0, -236286913, 38050489]])
def B45 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -20105565, -30167333], [0, 0, 0, 0, 0, 0, -80273989, 53500053]])
def B46 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -7421998, -7400115], [0, 0, 0, 0, 0, 0, -223342972, 224003436]])
def B47 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -1571167, 1570676], [0, 0, 0, 0, 0, 0, 62149879, 62169346]])
def B48 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 257107, -586648], [0, 0, 0, 0, 0, 0, -1527466, -669435]])
def data : Cert := ⟨⟨1417032733456142836899532379197959472, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48],
  [], (fun a => Int.ofNat ((440334444803013926723870430995863483869002318210075309551923115338015084797714711313315182542012242919330848304841515776668365918087812819708659876360433006998070327273676034643219880095931226417224246532910837224106767418487594462735070772739372256276437134359975773216280091378464280347814893355194477797067831783296063718720900686524078753060469575842275809731483626707087079232419071256846027197097150234138241040851796005405137199665838474045760733001129182563117320640444173197470300019624409356256149504 >>> (121 * (a))) % 2658455991569831745807614120560689152) - 1329227995784915872903807060280344576), [(2, ![0, 1, 2, 3], ![0, 2, 9, 2], 5, [], 23580014699022986489334783805841473536), (2, ![0, 0, 1, 1], ![2, 11, 0, 0], 6, [], 23580014699022986489334783805841473536), (3, ![0, 1, 2, 3], ![0, 1, 9, 3], 1, [], 20511788396134165173259073746894848), (2, ![0, 0, 1, 2], ![9, 2, 2, 0], 60, [(1, true, 12)], 76606003537057012657569374205378560), (2, ![0, 1, 2, 1], ![0, 4, 9, 0], 60, [(2, false, 12)], 75598894534130366506605669500583936), (2, ![0, 1, 2, 2], ![0, 9, 4, 0], 60, [(1, false, 12)], 75598894534130366506605669500583936), (2, ![0, 1, 2, 3], ![2, 2, 7, 2], 33, [(1, true, 7)], 78064787570211332776053975940071424), (2, ![0, 0, 1, 1], ![9, 4, 0, 0], 780, [(0, false, 241), (0, false, 61), (0, false, 12)], 8557542371893354299828059976499200), (2, ![0, 0, 1, 2], ![9, 3, 1, 0], 366, [(1, true, 101), (1, true, 21), (2, false, 11)], 27526702923168907539502312510717952), (2, ![0, 1, 2, 3], ![0, 4, 9, 0], 33, [(2, false, 7)], 75807771576431956057193856284753920), (2, ![0, 1, 2, 3], ![1, 2, 8, 2], 32, [(0, false, 17), (1, true, 4)], 42359185812697871506375837904535552), (2, ![0, 1, 2, 3], ![0, 3, 9, 1], 32, [(3, false, 17), (2, false, 4)], 43035600632643332384578289910415360), (2, ![0, 1, 2, 1], ![1, 4, 8, 0], 366, [(0, false, 184), (2, false, 51), (2, false, 11)], 26181143178952623329770015486377984), (2, ![0, 1, 2, 2], ![1, 8, 4, 0], 366, [(0, false, 184), (1, false, 51), (1, false, 11)], 26181143178952623329770015486377984), (9, ![0, 1, 2, 0], ![13, 0, 0, 0], 9, [], 33512613378642560595692620596903936), (9, ![0, 1, 1, 0], ![13, 0, 0, 0], 9, [], 33512613378642560595692620596903936), (9, ![0, 1, 1, 0], ![5, 8, 0, 0], 9, [], 33511912622641285235902782912856064), (9, ![0, 1, 2, 0], ![5, 4, 4, 0], 9, [], 33511912622438730762601415181336576), (5, ![0, 1, 1, 0], ![0, 13, 0, 0], 1, [], 8923723602557816009523009746370560), (5, ![0, 1, 1, 2], ![0, 13, 0, 0], 1, [], 8923723602557816009523009746370560), (5, ![0, 1, 1, 0], ![10, 3, 0, 0], 1, [], 8923345104750702238461145311608832), (5, ![0, 1, 1, 2], ![5, 3, 5, 0], 1, [], 8923345104750702238461145311608832), (2, ![0, 0, 1, 0], ![4, 9, 0, 0], 82, [(0, true, 23), (1, false, 5)], 17626221638068491380885777748590592), (2, ![0, 0, 1, 0], ![11, 2, 0, 0], 82, [(0, false, 23), (1, true, 5)], 17598999528610571437560720795893760), (2, ![0, 1, 2, 3], ![2, 3, 7, 1], 220, [(1, true, 61), (1, true, 13), (3, false, 7)], 7960507973645346176122123842486272), (2, ![0, 1, 2, 3], ![1, 4, 8, 0], 220, [(0, false, 111), (2, false, 31), (2, false, 7)], 7791128806045702534104146474172416), (2, ![0, 1, 2, 1], ![2, 4, 7, 0], 412, [(2, false, 151), (2, false, 46), (2, false, 11)], 4632730512353616456959745526333440), (2, ![0, 1, 2, 2], ![2, 7, 4, 0], 412, [(1, false, 151), (1, false, 46), (1, false, 11)], 4632730512353616456959745526333440), (2, ![0, 0, 1, 2], ![9, 4, 0, 0], 412, [(1, true, 151), (1, true, 46), (1, true, 11)], 4555111913993788183774124413288448), (2, ![0, 1, 1, 0], ![0, 13, 0, 0], 513, [(1, false, 211), (1, false, 81), (1, false, 29), (1, false, 10)], 2888319163584019839291800430837760), (2, ![0, 1, 1, 2], ![0, 13, 0, 0], 513, [(1, false, 211), (1, false, 81), (1, false, 29), (1, false, 10)], 2888319163584019839291800430837760), (2, ![0, 1, 1, 0], ![4, 9, 0, 0], 513, [(1, true, 211), (1, true, 81), (1, true, 29), (1, true, 10)], 2885323800147233980528572770549760), (2, ![0, 1, 1, 2], ![2, 9, 2, 0], 513, [(1, true, 211), (1, true, 81), (1, true, 29), (1, true, 10)], 2885323800147233980528572770549760), (2, ![0, 0, 1, 1], ![3, 10, 0, 0], 104, [(0, true, 25), (0, true, 5)], 8056527681143156608711549031284736), (2, ![0, 1, 2, 3], ![0, 3, 8, 2], 55, [(1, true, 16), (1, true, 4)], 8762259755112600011437511811268608), (2, ![0, 1, 2, 3], ![1, 3, 8, 1], 220, [(0, false, 111), (1, true, 31), (1, true, 7), (1, false, 7), (1, false, 7), (3, false, 4)], 8067581534650211107685063546896384), (2, ![0, 1, 2, 3], ![2, 4, 7, 0], 247, [(1, true, 91), (1, true, 28), (1, true, 7)], 3520517611001252762531421019439104), (2, ![0, 1, 1, 2], ![2, 10, 1, 0], 1456, [(1, true, 663), (1, true, 285), (2, false, 143), (1, true, 58), (1, true, 22), (1, true, 8)], 940218245761640423551941203722240), (2, ![0, 1, 1, 2], ![0, 12, 1, 0], 1456, [(1, false, 663), (1, false, 285), (2, false, 143), (1, false, 58), (1, false, 22), (1, false, 8)], 912988760645603243181466896564224), (2, ![0, 1, 1, 2], ![1, 12, 0, 0], 1456, [(0, false, 729), (1, false, 332), (1, false, 143), (1, false, 58), (1, false, 22), (1, false, 8)], 933525864410674625145445004869632)]⟩

theorem solution : CWBounds.UpperBound 26 8 13 7056 := by
  apply MomentCuts.proof 7056 data
  decide +kernel

#print axioms solution
