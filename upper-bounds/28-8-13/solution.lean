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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[202777628, 298531006, 1575154660, 12761428384, 50936448630, 136828970644, 135306417164, 165770273232, 29798758993, 25992293226, 0, 0, 0, 373209081533039], [5165095110, -2336491653587, -36362571184766, -277560554940584, -1119673629242094, -2996582355096966, -2975322280546918, -3629786506788886, -655038811443036, -573202220165244, 0, 0, 0, 4044276189718], [16099179056077, 2626169522681752, -25055328874479636, 86596766258082784, -158865541404540032, 147895471375497280, -72991993072470512, -22746772140233924, 27377443600144152, -11561308971739018, 0, 0, 0, -211794166814], [-2874166815377439, -12307794624971072, 330555662131776000, -622839762063858048, 996324811598887552, 796926475252162304, -1792154820299343616, 657051373501210112, -521636334699369472, -93781563105479984, 0, 0, 0, -2164458951038], [32663501947499924, -15865051892868458, -479692064243061696, 784372635887931392, -2259271984206578176, -3270917180546302464, -1573068457681064960, 4634019178861589504, 870549356243416704, -1010758732796188160, 0, 0, 0, -4357376765830], [237015113091386688, -18874071380325632, -2236495782655510016, 2087247167308579584, -476824488849261440, -45716633197061248, 1233872420010453504, 717636145256931584, -7943957642311718912, -1569288230178925568, 0, 0, 0, -2724656670587], [-433889081433299904, -636853917177427072, 4923246206771255296, -8592069627987129344, -8044052266373965824, -221522608156987392, 845395999137809408, 1680446584747704320, -5182148232046008320, 11614274217822232576, 0, 0, 0, 4825306167709], [172304847499182816, -1434951093515464704, 3194066965354123776, -18649715707068321792, -8014766183233371136, 3900121345337807872, 5423184744654431232, -390436480257805568, -339303197849419904, -21189280183756800000, 0, 0, 0, -661025636031], [1567507515620564992, -5746593033812686848, -79790111495046414336, -32216641485648101376, 1136748466231466240, 3488227596639951872, -5080857230322287616, -69521154212183736, 10117356934805196800, 15480753195249094656, 0, 0, 0, -4958454316831], [-45891011582478311424, 284870658004185186304, -13724996567599898624, -20737069847573585920, -5356534240533511168, 554247909938216768, 1635988265357021696, 2025997100879962624, -2691506162523813888, -929400291457992960, 0, 0, 0, -121451451581987], [-752101677033231351808, -120882635699132153856, -16831776140121735168, 15496031776485099520, 6609116208675598336, -1222350065476810240, 1077283151238291584, 1577676272115444736, -10178133795424905216, -16420875884761368576, 0, 0, 0, 457605637041709]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-5210013680652, -107960002824631, 132661805224745, 1647911674497628, 362193010506584, -9459724861981766, 29303529280975596, -30337023681959864, 14492122406609934, -4331900328327964], [-28793184905947, 523743669685244, -862205848328648, -10767669233002236, 35915443596422748, -62873740388583464, 36201796568137808, 33360522616383812, -38581390374927136, 18356118084198656], [12164147861700608, -6101113265618912, 119149810154050944, -17305599536280480, -153699796115105760, -31546433083364124, -199352507903000576, -499884736851139968, -575348442606605248, 280684760583123328], [6247936689036127, -4480422791474592, 230967863867778112, -476670953389749504, -8119006236340572, 801514606457474816, 659223145483738240, 210071244396534176, -202923853594499232, 384210812971543744], [-22260572934918284, 2792578523240578, -318837930344315776, 1181133072950293248, -822878514521131648, 119293253759957344, 579757269486545792, 374262868524027008, -432751868997098496, -36746641829003776], [-79964179633598624, -25479588615110356, -366901599562957760, 1288179472125271040, 2423254226426937344, 1181402523099065088, 39474297510155480, -500568168384925312, -803082871594191872, -811802655304911360], [131858953276450048, -104256452044381696, -425653753405872000, -3437716639104279040, -1921975846016762624, 9517883692761944, 909816587289110784, 63196635363839848, -3507165100203902464, -7520889193689477120], [1201490544356226816, 1425137467868842752, -13253420131573729280, -3377014318714462720, -146692294998929152, 936918060077594112, -120405523367423440, -1184923306106861824, -364352257599382848, 2479055774681347072], [63194461464367415296, 12975190911816327168, 5933391863427635200, 3271296081339035648, 1199627579101106176, 96974976230922288, 337273744775670208, 871650564612228224, 458099480785302592, -1374940005673336064], [-21619842711589584896, 101053046750160814080, 8213409189814896640, 1172285861684105728, -170922827326696384, 70419141131774000, 21727404125010676, -277631653059559616, -751550799012307328, -2386026634105016320]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[31380535890, 5811192251836, -22776352237718, 83437400083778, -345018350451265, 897117426717658, -1315899792375725, 1108880532524468, -500754533618574, 95864161562232], [1689356329922, -119528120388115, -19301166428068, 2525875608548895, -6530115754107252, 4964350077635503, 436519292894479, -4511583148713150, 2567720043584216, -564261592490128], [27994875706622, -2264978125095021, 11757685118567698, -19023084302922928, 11714897382426984, 8042992821779089, -13977916786215032, -9195027847933292, 17746084019272742, -6429698209889285], [628841627049615, 10893186482156218, -35244424554058212, 29729304743416420, -17867941542263986, -52106301409910032, -36716752334183160, 20533934160473412, 60722156402805072, -35928396917866844], [-2740569200428890, -5686521634966494, 30447723499173812, -34031654104737200, -25751072156988452, 41617309877022784, 103418948132742688, 124210869966558480, 90580096596542272, 11039335810015686], [-6313786495837890, 74204944045635888, -232342681056875488, 78137922496574688, 217235536635436448, 215232081328410432, 82893437363000944, -1381781954373947, 4386049648828256, -183308826700689632], [-925824945576200, -103655079194750992, 85046358541198464, 734456637644116992, 539921781780141824, 153541928203616320, -155908416898797408, -60807411008429552, 472457088989818304, 924739692346596096], [173142278534665888, -428206650626716224, 1026868037172515840, 828616141823510784, 235266928134548544, -10868314086018142, 81045001968616144, 137211570860898544, -163168402022301664, -829884738847290112], [-9397411852046716928, 9880681392459233280, 4190789686261606912, 1407610099912309504, 189983820701207968, -152749399765264512, -59283062950460440, -40082659473146568, -251324396248357824, -375046682311503040], [-18032940579184218112, -15459376449490532352, -3971106661382805504, -365913521588887616, 599676196707406, -192745820558251232, -136210449232140976, 84448295195899216, -62467752572756016, -1048921791548596224]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 3589134160260, -2339985130716, -125619578719259, 464769810592530, -635181938086085, 230503117262884, 285130291379681, -300562808964182, 78455315393671], [0, -56311008395559, -77367960886686, 706823706538527, -774821412593251, -641158537797091, 1670599373626400, -1061502928575721, 132725586100972, -10784563970375], [0, 11034846157360, 341641794564788, -1261172417483922, 1541551630013310, -99363192309969, 30981310640076, -1701669607503589, 1400220727581059, -488659604290649], [0, 378598825759730, 2662284216573244, -13288896868152122, 9317613032542538, 30381671510127216, 40225393244515640, 31080468326725272, 15824837003939348, -953856082960787], [0, -214906039383836, -1029141270828264, 4433177694971190, -31213942485604548, -51350826502340632, -16705390923326940, 40936444251911208, 82480002452762528, -7465608526230251], [0, -6636741229879955, -36006513213689412, 162396866069928480, 107565848847283312, 25010257044896084, -9556785359841686, 7593960394002630, 39095099462559200, -25229274846236932], [0, 703798869152344, -44284214459366352, 9546965456215560, 37268902701650376, 19110670927136472, -9160448175533398, -37894404757708136, 79716811560163616, 417902734373130688], [0, -175688116040929920, 1147720988481508736, 244955994872339392, 29557993972102840, -6138332576799333, -20183042334633852, 37453956063833568, -3964402729464500, 117676037699608336], [0, -3025665621505510912, -416905615517908864, -205561488199576160, -22376359325951984, 13960016086414188, -25485527104801120, 19681333578408648, -19289378449456544, -28124225681987968]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, -918654958530, 11904279508244, -14644077721470, -34807371799378, 83726870825026, -49538907458333, -1510555226647, 6176127289534], [0, 0, -7116235358372, -2503884200284, 70549281422515, -106685059164308, 15401283581545, 83616516891195, -67551345547705, 15171608657915], [0, 0, -67007891645385, 61183872724099, 248703407887154, -205193095858256, -104504463967187, -122453194716689, 375397477664306, -168295511552778], [0, 0, 268198015251760, -747158184665666, 790071867940988, -391711691036131, -1224321641391083, -2072946245239277, -1218099309021463, 818199151125086], [0, 0, -936760788163442, 1717491618205053, -4039005208957616, -3001557670415436, -2352410501140687, -353855158561802, -653025208062646, -1050165963608346], [0, 0, -6791741613461607, 19691255335498812, 9170104519523162, 9029673330622382, 667911256132295, -4470876442398454, -13338792008637398, -14510062039765660], [0, 0, -13516573943971738, 49145507494492104, 5938832986546205, 4037200770077388, -7322652146888440, 2605466741603008, 15363462857199420, 64023330701640152], [0, 0, -191668479893149856, -66713177778869200, -3713717807153768, 15661107845032088, 10254959744074758, -3331886802540679, -4907122264166649, 12588300476057892]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 322189946934, 355705447856, -5818888775302, 12250728370037, -10130113671997, 2771935732753], [0, 0, 0, 41717366401, -13557482698283, 30331411505857, -7137358650447, -23019473079271, 12825731207619], [0, 0, 0, 40014686390833, -71270615367640, -4695908655832, 19138877905304, 19485120636809, -18739489751427], [0, 0, 0, 597289099037771, 1218167787325847, 2244466974807176, 2286497580399573, 1543041514362241, 19653915131225], [0, 0, 0, -859042077756119, -1467944897807216, -1442057024188484, 244942236742076, 3129047665313982, 7613686264089482], [0, 0, 0, -13280080801990494, -5209959588358341, 1394758325868992, 3545610035424824, 2011366605146547, -3179391894087986]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 129597021987, 1484743029073, -3467709307812, 1879464471094], [0, 0, 0, 0, 9288651965819, -10356840556652, -2099494564936, 3667549159963], [0, 0, 0, 0, -924958597546900, -716846521844345, -244996933259434, 178043594451861], [0, 0, 0, 0, -112185412679436, 198720152080040, 781506706981523, 1292670680472839]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, -138437966120345, 120390472967911], [0, 0, 0, 0, 0, 185404289697444, 213197873078735]])
def B8 : ℕ × ℕ × List Vec := (1, 0, [[0, -1471904000706209, 3265888975446849, -4412818450532443, -10546170319597766, 42284726600800992, -62166316150657560, 50407357379319360, -9166562873374376, 1831609785339344], [0, -11758727372755350, 34766839068827600, -8569081769081194, -10703459121569742, 195941627115898176, -51141514701697008, -207221494305123840, 122894702413838352, -95082712381102032], [0, 31025268614444056, -238162543559914400, 247486303025326624, -168086357804424032, 213931556075075360, 77535975619802144, -152761033848617728, -360209006996308352, 172205641999632000], [0, -30119438921135124, 111679851710183808, -139436177467023744, -134256858533256080, -471355630009093696, -598581605855495936, -452369213199750144, -343180890524516608, -34827925998245376], [0, -34361563480223864, 173472987604696640, -703027257322324224, 1891768154365205760, 537946998442359808, 127717460327124704, -171082447473795072, -1119325507611292544, -115916742625607568], [0, 467405309553928384, -2023382927660315904, 2585586878472717824, 2717853818122700800, -773511360170916480, -1886558503633297408, -439001741747679680, 1958780389230122240, 1572561912724720896], [0, 123391215022335680, 2689943696038871040, -2990178528484788224, -491634052598733888, 1059014922424336384, 172164353192761312, -1249084308410512896, 1364855129456069888, 7869213126163406848], [0, -850285223356803328, -12540467661805967360, -10064087611456415744, -1409653925480120832, -112513429173312960, -381241826399180288, -403242422621382208, 1984943015468643584, 2994367541876798], [0, -65848540422429704192, -1112146580752160640, 6677782688432512000, 1986108554490720512, -662323135152536064, 794472184656884864, 579929838249707520, 261115859095450208, 4192740723959294976]])
def B9 : ℕ × ℕ × List Vec := (1, 1, [[0, -72716535055035, 125783792815507, 235483291188428, -305459226198407, -1496542346460100, 4210751246362690, -3945399504518165, 1817693451489306, -365065390945857], [0, 452695731565785, 134925412394604, -1535837629420046, 5267787318090480, 28988178201198980, 10155272886771712, 9588151275015550, 21057171827149004, -5919535618759616], [0, -1485120843402084, 7186295686711725, 33520141953210360, -71760303703187328, 66406806910020256, -64374570432234000, -85926812373338560, 3326866172675906, 14907239077731010], [0, -23815099518367960, 32459328265919056, -49459920417023216, -7716835773012943, -85883772751759536, -102863248983106528, -2862866494385139, 152027847312843360, -55997841030827752], [0, -12048040990658436, 5992264108844469, -58494632224494128, 352987826033708800, 69234768263166792, -107678485635738016, -195311943915785344, -63229857777361136, -58447082513934504], [0, 129543813427329120, -70301412319317672, 395006682868066432, 297511418166629760, -113113520449503456, -86822361231922000, 38762723347382232, 373675390788729088, 859741315578588416], [0, -111476245894467488, 470649513597141504, -1733780770765917440, -244927235432323360, 241833692486081568, 126639450026519568, -163471634657999136, -95749565700967152, 1030214165857666944], [0, -913435733831242368, 3884378929249519616, 1103077294301622656, 290886895023704192, 47160784799331440, 304361452751508608, 326805179258100288, -351660600929007296, 22845422359058288], [0, -7647041193393683456, -1979248792433675520, 452922324874032384, 101800390036969472, 197127296046287104, 234330428125868160, 173817778775912736, -50906385530842912, 810960753596543616]])
def B10 : ℕ × ℕ × List Vec := (1, 2, [[0, -2794076688938, 6503227351527, -4333794135092, 51211704685865, -225730059067801, 398819781076195, -365539825207947, 181356416997503, -39822353888256], [0, -27225601807147, -151927819236535, 878891525900785, -1356119187391147, 476269057060030, 408062784976944, -171854020763924, -215651208868411, 119906656866265], [0, 39334481353157, -530111074431317, 1286028180573724, 612210143822649, -2592635419640754, 1341200488365816, 1829934296251766, -2430500655091963, 819988839808035], [0, -2384995193520761, 16677298171411496, -10671579640966512, -2516365475634703, 4139480426111471, 4229359791667344, -5515551932566305, -14053825570989676, 6334402261644351], [0, 672606134284493, -6126175124761756, 18729315877165924, 9805650166543176, -6908633395027076, -27408061591745196, -33699922729810808, -16370339338393672, 8981958144844564], [0, -7996887160863556, 36100068847536680, -11196650354006480, -52467879452171776, -68464154760202472, -40418850793183696, 5005808831543731, 26025800750497532, -3933236544137106], [0, -34853157754111284, 174608720682327616, 167508246326887072, 89951287435020992, 34098468459288332, 8841373041511975, 46252013409057000, 110502304119613456, 102352797561049216], [0, 68423403309866080, -202227269836511808, -174219386430058496, -68962659712990800, -11605559863774016, 255113222320648, 4654182182579038, 141591868417249392, 562894860749164096], [0, 2882160407948597248, 542376921663070848, 142125549962795760, -47946994433813880, -32699434478338932, -1597667070174651, 5648635195530157, -9326751787398912, -115748314337902720]])
def B11 : ℕ × ℕ × List Vec := (1, 3, [[0, -156269102454, 846209558324, 1548459096039, 1074469067946, -30151151727090, 53898955928787, -31510745454263, 1752777697576, 2759897468191], [0, -999768372603, -6083835553568, -13035658080250, 93885965800309, -95998435506738, -21294618387936, 56870028166236, -2889347112643, -9175974127097], [0, -1577698377885, 47305750044176, -155912624345480, 129463018273448, 68119460859972, -49822192831973, -147719301393235, 158421100379239, -47514341697745], [0, 9563994747795, -1021543076114272, 1067805850527343, 750410861933167, -140158669400511, -1118059227055027, -1757796567511699, -1084042102774239, 345328571530122], [0, -11796551378231, 2374358944098608, -2700228051706280, -1323793776716266, -1443689138656515, -1282548930548862, -860052676288939, -2219360233494482, 2167044874185534], [0, 27328519521755, -804152877382194, 4170585888582937, -11712143821094976, -12093952649917246, -8889909963511682, -3482328160165640, 12039838653802056, -3446702628193146], [0, -611363029136083, 20680274260189000, -2205098692778495, -5834167430732249, -3633686720021618, -2531342969317694, -8249146901161857, -30824877396278200, -67735470085733056], [0, -238816573404953, -91933267666128176, -68687994204549544, -26346019989197688, -6792138212645671, 4125907280604050, 4480803627553886, -15302738999476232, -16932186692598656], [0, 1556807576543745024, 5036284167661652, -10738143458217652, 7027829289330513, -7107376149010749, 1547575629434136, 450469151663523, -1845675987525023, -11660957547419984]])
def B12 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 204510492195, 848638950939, -4539239860452, 854657737974, 10631727941180, -8695201330083, -1138340150899, 2162526572843], [0, 0, -412077742863, 3183812350196, 4506675947962, -20154861949510, 10607145960776, 10412223140797, -8842496155079, 1277707712859], [0, 0, -4943366530576, -20432328362253, 43160210429803, -534283174600, -5155892592774, -23967718875962, -15405837103349, 20160048321387], [0, 0, -29299140785881, -11469339504105, -52676881226431, 91571922314719, -3661060316326, 63024982108805, -161752326340020, 46778059603793], [0, 0, 436536881893944, 276273961146892, 237487052891241, 63537092508421, -63773542501830, -317294523916169, -527141023842336, -916061618957543], [0, 0, 362005442573944, -385007087527563, 1785598492732035, 1993500283476017, 2302876213873332, 1761539628151181, 951965191442543, -660687354789381], [0, 0, 1574866496708243, 8263276314405391, 2235634542299796, 1430011142256218, -730219665320973, -152661893583481, 284109597030756, 3861585267812666], [0, 0, -27703067339974788, 8287757176851520, 3734509354101310, 1239246849804696, 1082843826886988, -2615111710379524, 276308796499774, -8976506669831447]])
def B13 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 291180921411, 1392016512749, -2467609776317, -1031151740046, 2066109198533, -364643213072], [0, 0, 0, -1216609105975, 849418609392, 3088653301972, -3956289468059, 1279017508330, -195575024706], [0, 0, 0, -1542340053240, -8960436078953, 3352669726481, 5219863864464, 10393602484040, -13995624765574], [0, 0, 0, 7803576793018, -29500035963643, -37000979025878, -55185531190226, -63264831707301, -58401474065996], [0, 0, 0, -136538504112251, 706227936993877, 151931993308728, 261953390831721, -227698793887502, -472104211845630], [0, 0, 0, -1719915855538138, -189335928801481, -453795628099070, 94945865432484, -95210800826823, 166753685562364]])
def B14 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, -29764152972, -517082951760, 563723577484, -14549749396], [0, 0, 0, 0, 499348313000, -565557560574, -480732713186, 452044098343], [0, 0, 0, 0, -1556273483077, 44806616120, 4881192319, 1780378973268], [0, 0, 0, 0, -22895790632021, -19288131802183, -19403830261087, -19475158160548]])
def B15 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, -278687916728, 51899262766], [0, 0, 0, 0, 0, 76970910465, 413317290899]])
def B16 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -1569371653180042, 7744960196430491, -19207322425621576, 17246325677854516, 1806016922243058, -15226311502356934, 9960543061201934, -2918081374585991], [0, 0, -658234604387044, -3489399865927817, -22448939973726880, 12094802784853388, -78135575973634208, 72007692347058416, 57910667472478496, -16079517981176304], [0, 0, -4382679530215611, 60547715510539344, -108503363260636416, -209711813996653632, -125815478600257792, -106001187860483408, -23431862389421980, 33071965855017716], [0, 0, -9595756683693788, -5986854291647412, -22129990871949552, -172461535188138528, 215082300651523776, 35240515901139220, 262410611969905376, -39398205679184056], [0, 0, -42583628812265576, 180638903162964896, -392501869862628928, -23229548305046340, 230974617240226848, 388831308610057472, -262136886618991744, 167852741979955328], [0, 0, -146908435885826080, 1137504469443643392, 655805040683013120, 165010011296253024, -101494436556577968, 15788016405710498, 424754644271346432, 1061358785303737088], [0, 0, -120962670423145104, 1614178032375343872, 456917272553444160, -151625099317437056, 56623298374345816, 198489287338299584, -379698469608474432, -1851063274132007424], [0, 0, -9617293252428480512, -1112155405445078656, 295757788223575808, -70092541454825112, -227677562612781056, -156202908898047712, -226599835068208896, -239848941823561632]])
def B17 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 41014596197451, -139919135528975, -8407707259058, 500047262477172, -722113302954518, 397836568152820, -58774242583088, -10536039916028], [0, 0, 511618226035709, -888895714996628, -475162691866330, 2103199258369150, 68013122055631, -2601828538034679, 2110168796350910, -682219706825750], [0, 0, -901050171884370, -12639310520910338, -7139789013256979, -11219903311394608, 5044961528707168, 22632287377316192, 28367593437209420, -11891906228605750], [0, 0, 2000923226679136, -26379412382007212, -13366815509635792, 53614320523392784, 62646281971065664, 32046979212477820, -30523342505521380, 81917683300528], [0, 0, -13355399493032380, 5508935983830489, -117314770496053632, -13424810425281356, -14436398381418244, -11202676286745342, -19220532030498080, 4962956645358270], [0, 0, -33682175760076684, 164630097669673312, -12666825416330646, 63010841733343016, 26035738373972348, 39603949281689456, 66812816767778544, 21527027818404932], [0, 0, -62736036112435528, 139120260294772256, 17346119301541230, 13068704472349742, -13411758218520206, -25666982798897812, -165109628929136096, -614254780247666304], [0, 0, -894387367902019712, -188852728685510944, 95886380804588080, 54189432444529688, -24717535607111300, -80482091332690800, 22681120761265408, 50241182230955568]])
def B18 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -41178009846, 8437840375420, -8270975698226, -38196344685492, 69427599809279, -19598115988047, -23826199580499, 12295017645010], [0, 0, 11809710961825, 4318812633961, -93392332152308, 108209655406966, 31023069558533, -96052293220511, 30761365475104, 1743602778516], [0, 0, 208844516480667, -1072062977645919, 1201504351376461, 203238832052236, 274932623020322, -759335358616671, 349747748238112, 90995798502347], [0, 0, 488268246937908, 159829595599339, -555889800089003, -1854962691433085, -1202622782641276, -1650793371196522, 724499322570886, -681106570233064], [0, 0, 2037622645040910, -9537671612547020, -6231299773707691, -1992530244057130, -427021122532632, 3191780323881190, -1048308463490568, 1637873273522751], [0, 0, 822126224204079, -327873923007589, 1229831183555013, 1918515108263737, -6738574275608069, -6187753671085294, -16043106495331450, 4113945802364853], [0, 0, -5923012664456491, 9626425005278870, -537291077152205, -7492828063889676, -11015179936506630, -3302318753290134, 22466645418651612, 70208956244009344], [0, 0, -121373368263918768, -25424547503195648, -9475193230405610, -7982333676315203, -6036591664003878, -18057817299709384, -286669880486417, -9382506518577298]])
def B19 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -206664036950, 243922459456, -788020267846, 4042301766199, -7491693216877, 6588618776327, -2822512454324, 606920752048], [0, 0, -134152796913, -145182366952, 6746180036557, -10992122838562, -1150412764537, 7172834237462, 1555138353125, -2851969750593], [0, 0, 622942234458, 7070402786899, -12958032734349, -6066500917879, 11311519960466, 8898500617984, -13109784016181, 3009660010762], [0, 0, -2946670004986, -23709079777462, 47298914980671, 5500555181458, 10889716661695, -9818795987082, -51488242699794, 34865045832580], [0, 0, 236632044258423, -313536025580381, -218039452342955, -199964360939977, -132931522817612, -26049006648305, 85416951028092, 294459841394529], [0, 0, 253796440154771, -395959281329786, 38510650874320, 262448245578984, 332432425733964, 297224755670195, 67425886803247, -262014976196961], [0, 0, -1997594826993616, 532703333977326, 543078942071850, 1013684243796747, 1595268118292889, 2025845462861814, 2712943883178754, 3375439154803920], [0, 0, -14064415591512578, -9558745251730950, -4683129656795265, -2103361769597722, -531198787737476, -386509419489173, -1753980003793666, -3536936045116842]])
def B20 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, -15657772554, -65208686699, -549875056677, 1414407207918, -265864969839, -908988403580, 180130100494, 191842289402], [0, 0, 27177618709, -154728175356, -102755065740, -419979915880, 1719262056013, -1085539548493, -123581507505, 106678956740], [0, 0, 48642254194, -345538091944, 2042460771206, -872373062822, -1162682792765, -1820846131103, 1766393558682, 275190793277], [0, 0, 155512604085, 6508004824976, -3828605972539, -3291578205645, -1864402194338, -1932740238030, 307058162736, 3489128125543], [0, 0, 9874503771839, 7291844320496, -26932818045288, -7788466811550, 2259919474100, -1146088434291, 37112155736273, -53635102949200], [0, 0, -1637850720774, -56151939441989, -43228125121368, -21324852435267, -4567626929714, 13170092825305, 32974125077133, 39210203007692], [0, 0, 4250030276851, 40077240736355, 27055537697356, 38551477657983, 48121455513037, 48678666828543, 71489899998874, 37501000485985], [0, 0, 7481310711282454, -350709003916634, 245531012719524, 139225218900326, -176137670268325, 28447354308930, -685977438479707, 703475122702760]])
def B21 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 11202672759, -11885528652, -251457282148, 18457188488, 228655267161, 9458987970], [0, 0, 0, -23057780655, -125758698395, -95158112420, 457282847299, -142294243358, -112953694733], [0, 0, 0, 129641361440, 872047803730, -316046306118, 32226032101, -302081672077, -220104125548], [0, 0, 0, 164812471308, 87159178184, 688813546326, 18380299905, 821626920778, -1671616117363], [0, 0, 0, -2893976214953, 2600831743619, 2327294658575, 2366823756682, 2558723425279, 2092953050497], [0, 0, 0, -47299218841753, -4971121273470, -13243743864997, -13755773818448, -10741049627198, -15810580357654]])
def B22 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 9695249733, 41731207116, -37127441229, -64705813068], [0, 0, 0, 0, 7761641725, -45536524618, -91064270379, 24046375241], [0, 0, 0, 0, 68059168600, 106424507014, -23099533354, 92089103980], [0, 0, 0, 0, -770862065167, 302601183781, -170196592328, 177312916377]])
def B23 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, -13742570562, -37653685335], [0, 0, 0, 0, 0, -43881266545, 16015468246]])
def B24 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 85909926283928, -290454227974076, 242388930049587, 334058162231469, -767076747230760, 535458106873537, -127439651219435], [0, 0, 0, -207905146044932, 1014084508445915, -1856212954742432, 1525952484725540, -317913034461731, 22516418005588, 26251302383972], [0, 0, 0, -1083267402458682, 3418691853060126, 18422421109750020, 21737003167087940, 7656815946567437, -9137448315116012, -983280314454267], [0, 0, 0, 4972999910676332, 34988358667527640, 12593263630506806, -15284605865584490, -40083677233916320, -33100534445556752, 9687259258228526], [0, 0, 0, -8556466737423555, -145330711158258688, -48607054092955912, 28616309586899952, -41963792723362056, -123111190651049536, 43338933602064728], [0, 0, 0, 46824475791184280, 14424475093453472, 26371263335422852, 26435029581567604, 25936750616347752, 97594162697618368, 372082660620195008], [0, 0, 0, -849303905575854592, 14654787057831486, 74693151360830704, -52649760427533008, -74695181767250896, 58747403611920328, 94556447060679072]])
def B25 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, -21507800547885, 30848406912695, 75291891831357, -147809243586165, 40870565370048, 49945364052189, -25499798920878], [0, 0, 0, -26676275439442, 91777695152882, -93174655284291, -26713523569890, 140003519017617, -108652567074207, 24842717492826], [0, 0, 0, -902432453786577, 2230676649272224, 1941172186381694, 3580882878495100, 2778827558716273, 2744491752309735, -1735857298559263], [0, 0, 0, -3649211954204906, -6014570348675521, -6107893781219612, -982709597041753, 3128623401702935, 4875129995535689, -1973190330329916], [0, 0, 0, -2104380585327373, 13259928945867752, -10175341058253050, -2077215110265986, -10269347977107108, 7090270275890567, -2759579802808196], [0, 0, 0, 37271163326827856, 2340699461584072, -8091395686423490, -2378358379553460, 12524853211634814, 22145383397121300, 24740196439992496], [0, 0, 0, -68019305926175872, 5812432603195193, 15189580543460408, 7212885680874697, -7011061881567979, 19246994270815708, 93903607251657168]])
def B26 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -696106594445, 5381645060649, -5500717461428, -7368334179562, 11523798674770, -2085721221253, -1521319197518], [0, 0, 0, 4043873449558, -2540650497634, -14248852892412, 15697956612445, 3579021122873, -6766984707089, 1039387368457], [0, 0, 0, 4695470335507, 13650813114214, -29395493258354, 2170287752184, -12435446478804, 53994202166535, -26306283563816], [0, 0, 0, -92577982779794, 91997807456517, -259898212336206, -149824641281799, -162548767761284, 121451009185585, 635393368041510], [0, 0, 0, 580504854112990, 90381298590473, -276021027209574, -435664943035968, -519698305874142, -421527912617052, -196515990544939], [0, 0, 0, -369294238411397, 3881540664786490, 833333218431590, 1334124970126307, -714728177898544, -716788104635085, -6198811087133], [0, 0, 0, -6934587838798380, -713511133093109, -2635960520681378, -985678672890454, -2739135521877734, -2437723699300294, -2452477871469762]])
def B27 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -105808119652, -370031585869, 1606864520095, -831244256348, -742659641443, 27433465789, 434580321196], [0, 0, 0, -161460256797, -442997181599, 144873223598, 1925297212700, -1535529285652, 39391275782, 103864765546], [0, 0, 0, -45650545828, 2097749986644, -1108960198002, -1181897345709, -2130794537038, 2709071579678, -197586851328], [0, 0, 0, 2590336544434, 1439330173593, -2419100376561, -1116527842820, -2046739411358, -3763876721131, 5405124867223], [0, 0, 0, -14032351410738, 21766636831136, 6409526809464, 2060692174450, -2572860062465, -16176846588720, -8016167442794], [0, 0, 0, 54616759569150, 30506533553574, 29049829418850, 20528607053112, 13755785812905, 8534356371040, -5904169543219], [0, 0, 0, 543773845133138, -307095520221919, -222499856092047, -373738180831607, -531555797551687, -490806622259086, -898661164100679]])
def B28 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -7164916410, 13444835346, -99865714808, 185376888803, -74349992837, -2318131874, -12628352136], [0, 0, 0, 11808660525, -18871578327, -197366604484, -7987603731, 243107658092, -22775856897, -10385252027], [0, 0, 0, -26929862473, -370238369286, 236736162663, 215453521787, 158271196190, -148060525499, 7063096177], [0, 0, 0, 80018565442, 530038102725, 167734581439, 73310695381, 89728997463, -873905844882, -99252687371], [0, 0, 0, -5474528216440, 717487042068, -213523832691, 30583753065, 284588808209, -579372346018, 4438278915388], [0, 0, 0, 1618318708112, 5788877116301, 4963072895706, 4547597817675, 5118960256422, 5333133374933, 1635726412068], [0, 0, 0, 384943281620014, -59957316979051, -62727194542774, -7603696675421, -61145158929798, -74111261909125, 475793321249678]])
def B29 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -1316318291, 5860427704, 3996101957, 54284969329, -16824063606, -1905350042], [0, 0, 0, 2253865936, 7300524636, 56085805144, -7266060123, -7359652644, -3504132561], [0, 0, 0, 1770975740, -20183656732, 13545931463, 20375667189, 61218288331, 5073601091], [0, 0, 0, -6259703769, 158931048804, -10105680558, 889890494, 49604696254, 59314805624], [0, 0, 0, -92849035760, 156536913231, -35702207680, -1977078773, 106296749730, -524180036235], [0, 0, 0, -2762689614639, -233548254910, 153403270348, -53410226616, -46394033504, 399960615164]])
def B30 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 558532663, 7229553842, 9964794128, 3607244188], [0, 0, 0, 0, -3149570009, -14960153901, 6750053997, 11823839799], [0, 0, 0, 0, -52214555155, 33173303640, -39453478872, 50587411015], [0, 0, 0, 0, -360437660044, -46350485639, 138422270893, -233679743025]])
def B31 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, -4614906991, -6506200438], [0, 0, 0, 0, 0, -46578076800, 33038252397]])
def B32 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, 9493713371428, -45071130314274, 82068832060903, -69050763281144, 27243569606350, -3895487243992], [0, 0, 0, 0, 98387335102768, -314474251636494, 179729319598501, 279179223788988, -371272926707484, 119525013341674], [0, 0, 0, 0, -478561274817006, -4993633037178996, -3965442809276272, -852970289840425, 1806665076097956, 822581862017754], [0, 0, 0, 0, -429193970452256, -1785081173297465, 6211803338680773, 14555211774056136, 15395009483697438, 139380866329011], [0, 0, 0, 0, 81463666061640288, 12480588471860924, -10399700740137300, -6132931932734355, 13375254155702398, 37289422975026792], [0, 0, 0, 0, -69617780810427096, 23071376157767452, 14706951738512590, -13005020617856642, 5789715396192860, 144253381875197248]])
def B33 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -1040344415183, 7957913727250, -16438002046503, 11886482468432, -582595937381, -1632987368886], [0, 0, 0, 0, -12086676933445, 10172469530902, 14350502425577, 13052157938229, -51338781881332, 26140046519217], [0, 0, 0, 0, 29032798698800, -51938234313019, -444613437105, 35837334370588, -9589168927414, -2846980766896], [0, 0, 0, 0, -703109235692936, -670276960703768, -611282354080053, -450781839460486, -190803438904412, 121667201857669], [0, 0, 0, 0, -3011573393951542, -444792706459272, 1603055001115416, 2524164992854619, 2304207655049816, 1165625123839944], [0, 0, 0, 0, -6688678725306872, -56318258084023, 4149200025716707, 2515091333118475, -5544821967434345, -17494455591841512]])
def B34 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 535352340501, -575082381542, -1461250883945, 2047252974977, -99136799008, -416780871785], [0, 0, 0, 0, -608060574744, 2464034183203, -2176967067220, -673394739648, 1046389813276, -105089677773], [0, 0, 0, 0, 4452038181347, -2968669458001, -2590186119462, -3349927527301, 2225127555837, 1911818064097], [0, 0, 0, 0, -52970445743527, -40386280924929, -61164293264571, -44365132864233, -90895056250528, 5826464105449], [0, 0, 0, 0, -104760288400735, -86272787065900, -11167448581902, -9212479783726, 108356263754505, -47395724587199], [0, 0, 0, 0, 758186236815463, 66306737746422, 30369369337508, -664338409064070, -322015267427092, -2410757348892626]])
def B35 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 7983029348, 231771969575, 19751606712, -276208249870, -1870201199, 19623176377], [0, 0, 0, 0, -113413645589, -128998865658, 421281912221, -81813799302, -100320564838, -15418246897], [0, 0, 0, 0, -491058157077, -292532141721, -50633546988, -255333031299, 896575534757, 197351493624], [0, 0, 0, 0, -1602414064861, 792582267884, -178520045658, 618262842723, -480982140441, 126869742486], [0, 0, 0, 0, 2001914598247, 4146018604624, 3421931207479, 3755292204472, 3715391534681, -15780474478], [0, 0, 0, 0, 37937112388375, -6801083767431, 12653761268892, 17694625615093, -41128012945138, 297301475797194]])
def B36 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -3816303137, -4311066088, -12547772412, 42407388974, 28662227, 2379267787], [0, 0, 0, 0, -3690060441, -4113506633, 49974767799, 14099250009, 1801260401, -1138158129], [0, 0, 0, 0, 12752872614, 66925257504, 4262437609, 9078964125, -8792677268, 2483531886], [0, 0, 0, 0, -88054740425, -9487260757, 2643068259, -8375118699, -205242659211, 7258727613], [0, 0, 0, 0, -458760109590, 119909714197, -22252065295, -33678477354, 191023351710, -37953550228], [0, 0, 0, 0, 15350647782851, 3367860491238, -8135822193031, 14363961505910, -16910588133528, -267997600735630]])
def B37 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 390982159, -4672627862, -3519424522, -7056190417, 3270262], [0, 0, 0, 0, -1401553532, 1199644400, -9995815515, 4113216159, -736186768], [0, 0, 0, 0, -1034937051, -12020853126, 1522500216, 7144269258, 1626031699], [0, 0, 0, 0, -64719000108, 9759498915, 466051536, -10246276697, 75539737690], [0, 0, 0, 0, -107757292864, -6997592966, 17042809834, -9880487296, -92862809648]])
def B38 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 129071167, 1188498324, 2755380760, 973214066], [0, 0, 0, 0, -687420273, 2948587057, -1645635694, 1149478135], [0, 0, 0, 0, -14932111264, 7083962293, 4792707590, -20239849838], [0, 0, 0, 0, -30621980872, -13643392784, 947266282, 18040722570]])
def B39 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 807310883, -3418509475], [0, 0, 0, 0, 0, -20464224420, -4832805411]])
def B40 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -10996203440557, 35206501116237, -35989945438324, 11634273534792], [0, 0, 0, 0, 0, -1615687670453910, -2517687366826269, -2317990536606414, -1078865829627121], [0, 0, 0, 0, 0, -10239884121556674, 2901793268283958, 5155051714879704, -2512559715019292], [0, 0, 0, 0, 0, -6070707256532181, -6809071438735664, 1929445943884305, 20835809189904800]])
def B41 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 4755055043618, -7693995290865, 2794235858619, 444228147592], [0, 0, 0, 0, 0, 8582956330107, -652835458133, -18919063154843, 15822909893547], [0, 0, 0, 0, 0, -420805668952500, -395781488055420, -342315738976472, -197366768476675], [0, 0, 0, 0, 0, -1494018917071903, -404941291462539, 1093387805836139, 2101042871574420]])
def B42 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, 115215613494, -510837819810, 383814421543, 2025149969], [0, 0, 0, 0, 0, 607151133794, -240790811267, -503330316199, 112135268514], [0, 0, 0, 0, 0, -1077833837682, -631273992466, -527783926182, 2111319770320], [0, 0, 0, 0, 0, -9666714148928, -9319441184205, -9448697562756, -10083315397821]])
def B43 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 74607199202, 300565603, -74164324055, -8332777374], [0, 0, 0, 0, 0, -24512920204, -115582156875, -25559346626, 3841615237], [0, 0, 0, 0, 0, 142497174237, -56560828564, 132849173568, 91403577881], [0, 0, 0, 0, 0, -178324513173, 119880784138, -261114279415, 731701247166]])
def B44 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 3635876561, 9701893254, 7195807978, 547203735], [0, 0, 0, 0, 0, 11103143126, 6579721629, -14316466764, -2168970889], [0, 0, 0, 0, 0, 51209636830, -38012363185, 28530632980, -41485434554], [0, 0, 0, 0, 0, -108393524502, 68008321896, -20917311330, -210501210420]])
def B45 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, -1383643720, -2315040658, -2325884700, 144556810], [0, 0, 0, 0, 0, 969224141, -3051061605, 2429779242, -490356736], [0, 0, 0, 0, 0, 15793653570, -2649644744, -5481443266, 20542437482], [0, 0, 0, 0, 0, -485356992922, 13977333170, 303153282626, 455852072050]])
def B46 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -333596759, 616020106, -352480944], [0, 0, 0, 0, 0, 5310865542, 1721578017, -2017586681], [0, 0, 0, 0, 0, 1537193150, 6150795970, 9294719002]])
def B47 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -304091653, 302740758], [0, 0, 0, 0, 0, 825017860, 828699271]])
def B48 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 628569758560034, -974911830765326], [0, 0, 0, 0, 0, 0, -3161112220638934, -2038112045217841]])
def B49 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 5958219035212, -14244114213767], [0, 0, 0, 0, 0, 0, -426020343797988, -178201500192360]])
def B50 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 98008215609, -224062460074], [0, 0, 0, 0, 0, 0, -301877175857, -132045516813]])
def B51 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -18609149616, -32954487269], [0, 0, 0, 0, 0, 0, -45214858742, 25532488620]])
def B52 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -5543166759, -3852937285], [0, 0, 0, 0, 0, 0, -1732907344720, 2493109459195]])
def B53 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -3489704933, 461030877], [0, 0, 0, 0, 0, 0, 85183173649, 644781415712]])
def B54 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 257644272, -287246343], [0, 0, 0, 0, 0, 0, -935946314, -839492696]])
def data : Cert := ⟨⟨474833808167141500474833808167141500, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54],
  [], (fun a => Int.ofNat ((613736640980528783046389935639225175926315367728832642273022619295149016142473997202845320936547482704993387311169068189102997070706287482025808724308410660168271640031065267627411536953072550138234227599322848342912432715789760227994385516643807264570762697048781832170931548947864191931025422930012221779328724289273445160335583572175139015504993163647083323215423575551108292605727327646534146849818613384836994132058557671428851739581989009581356432876308922151566134591672471056992354417020234781217749004872300141552412324792748912805521144152064 >>> (131 * (a))) % 2722258935367507707706996859454145691648) - 1361129467683753853853498429727072845824), [(6, ![0, 1, 1, 0], ![1, 12, 0, 0], 1, [], 1372726191788535810024646232592955211776), (0, ![0, 0, 1, 0], ![10, 3, 0, 0], 1092, [(0, false, 365), (0, false, 105), (0, false, 25), (0, false, 5)], 2771710585244747418748284103166982619136), (0, ![0, 0, 1, 1], ![3, 10, 0, 0], 1092, [(0, true, 253), (0, true, 43), (1, false, 15), (1, false, 5)], 2771710585244746209822464488537807912960), (0, ![0, 1, 2, 1], ![0, 10, 3, 0], 1092, [(1, false, 365), (1, false, 105), (1, false, 25), (1, false, 5)], 2771710585244746209822464488537807912960), (0, ![0, 1, 2, 2], ![0, 3, 10, 0], 1092, [(1, true, 253), (1, true, 43), (2, false, 15), (2, false, 5)], 2771710585244746209822464488537807912960), (0, ![0, 1, 2, 3], ![0, 3, 8, 2], 569, [(2, false, 220), (2, false, 74), (1, true, 18), (2, true, 14), (2, false, 5)], 2578564977065328576909046384883532824576), (4, ![0, 1, 1, 0], ![10, 3, 0, 0], 1, [], 378964018297167061262301104072277622784), (4, ![0, 1, 1, 2], ![4, 3, 6, 0], 1, [], 378964018297167061262301104072277622784), (0, ![0, 1, 2, 3], ![0, 4, 7, 2], 2140, [(2, false, 989), (2, false, 413), (2, false, 151), (2, false, 46), (2, false, 11)], 1060982383173682725960617937231547465728), (8, ![0, 1, 1, 0], ![3, 10, 0, 0], 1, [], 788998057658648149861351153413772017664), (8, ![0, 1, 2, 0], ![3, 5, 5, 0], 1, [], 788998057658648149861351153413772017664), (0, ![0, 1, 2, 3], ![0, 3, 9, 1], 546, [(2, false, 169), (2, false, 43), (3, false, 22), (1, true, 6)], 1476731460353002850690024374220644941824), (7, ![0, 1, 1, 0], ![13, 0, 0, 0], 1, [], 712100253317609918343227625423511748608), (7, ![0, 1, 2, 0], ![13, 0, 0, 0], 1, [], 712100253317609918343227625423511748608)], [(9, ![0, 0, 0, 1], (7140), 2100, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 9207347677547934110855346278404980736), (7, ![1, 3, 3, 0], (18260), 7780, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 1, 0), (3, 4, -3), (1, 2, -1), (3, 8, -3), (3, 10, -3), (1, 4, -1), (1, 4, -1)], 361567670606408057192900299382063104), (4, ![2, 0, 0, 1], (11100), 660, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 574187906510986500251596319698714624), (4, ![1, 0, 0, 1], (7280), 1120, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 338360730622470700039133623824154624), (7, ![4, 0, 1, 4], (25200), 3360, 840, 9, [(0, 1, 0), (0, 1, 4), (3, 2, -1), (3, 4, 1), (1, 2, 1), (1, 2, 1), (3, 8, 5), (3, 10, 7), (1, 4, 3)], 211934599201830276694851551527698432), (7, ![4, 1, 0, 4], (25200), 3360, 840, 9, [(0, 1, 0), (0, 1, 4), (3, 2, -1), (3, 4, 1), (1, 2, 1), (1, 2, 1), (3, 8, 5), (3, 10, 7), (1, 4, 3)], 211934599201830276694851551527698432)]⟩

theorem solution : CWBounds.UpperBound 28 8 13 21059 := by
  apply MomentCuts.proof 21059 data
  decide +kernel

#print axioms solution
