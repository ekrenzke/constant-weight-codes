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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-10951107, -325095405, -458688639, 6175175356, 27805545659, 137837861320, 332265898963, 335468506314, 393170903120, 71635032596, 59681032518, 0, 0, 0, 573304400713946], [225374947, -3367014431, -1207323377610, -42921548774901, -209142676535079, -999982484012130, -2343202675736553, -2434993820989740, -2799418961082274, -517658430254182, -436948251912683, 0, 0, 0, 5063898740013], [6214085969669, 161953055701703, 1665990751452361, -5021549030200056, -13713043235909672, 90529248675481200, -124980961298177232, 132866543178169392, -46082562184240088, 16868459875170240, 4926585198962762, 0, 0, 0, 2625243005769], [-5725806815105941, 7543425023225317, -73297901410560496, 175277727379753600, -898523872370200192, 461300636173365440, 329018047461812032, -166652100957959744, -189234282907991008, 251259627613219936, -563653422169737792, 0, 0, 0, -5385365886329], [1975833361683784, -8176219638074632, -8192767949980267, 127029220781100832, 43716809027734616, -293208408768493440, 701691973747027968, 509441049530834880, -989492783073885568, 32638394735164576, 336504058068170368, 0, 0, 0, 1705716636783], [58816979285558360, 15940313299039072, -95576003997859872, 250177842915438176, -1027663734719935616, -677721769035361280, -123269404494567680, 641987902033381504, 297865145470814016, -2218950903484385280, -177518760690027520, 0, 0, 0, -2727562220584], [30288631985973380, -46664950698405728, -259033376283023680, 555770127293944192, -1669852625978629888, -3738185090451902464, -1170362215184791552, 1294622291931053824, 891356995761061504, 2581128001078988288, -406479005633353920, 0, 0, 0, 2790279046902], [-44046698354497136, 360746920118639104, -468150616742045888, -1629938406403362816, 4196921107149253120, -1317301178852261120, 773872755012823296, 2086092455658697472, -867873753061435136, -591769544380676864, -8346617583446709248, 0, 0, 0, -623478218008], [300491998459464192, -810942554316723328, -2852450524489819648, 20511032801491267584, 5334150942487393280, 1310212471349559552, -1371810402285260288, -480266551310793728, 701809993920907904, -264923609529268864, -1708099579363801856, 0, 0, 0, 8309706868762], [-9503759208431474688, 26035416601064308736, -80578963257667616768, -9949192512761165824, 1295442280903360512, 2015586619115680256, -601328926555499520, -1494929492040468736, -14446798031017866, 64411367061439896, 7538707721943060480, 0, 0, 0, -49810201385028], [-292062871943769260032, -66244720323417235456, 12219114343661375488, 3724540286287105024, -1708168813864098816, -3233055193793614336, -768849431068055168, 2519084360712263168, 1031886772682409856, -5455631366042999808, -2245399724415414016, 0, 0, 0, -33999350019058], [-74508386176140197888, 352324969027443359744, 118557594468214505472, 32670224268942098432, -3280199267787503104, -4435590937619142656, -1447936264645917952, 715758606296626176, 1215047655156369664, 2345890460807028224, 1393964541129922048, 0, 0, 0, 315683680774976]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[0, -196272125472, -41711571127972, 260688139140348, -1018576674073535, -457354173747118, 3423199570744709, -10316141930274342, 11726628623527134, -5155604582320367, 1599106625719601], [0, 254111482541368, 1505336746266684, -4583056108836447, -15103967573442504, 44742450519186440, -78845123431145408, 44335506041763824, 35601832734201956, -52852961805750912, 27285052560770508], [0, -562914085445640, 5144320881134359, -41596832098742776, 78662124827350944, -118204689598170800, -104293770087359056, 10421962627266336, 89818260524167968, 108436743955936960, 4655530216996166], [0, 6678639251358189, 2249922367625402, -7648169201957, 68894808317616960, -157693001945349888, -318793205899640384, -395516461902222336, -355893670997288064, -199852575793063744, 95247624280919712], [0, -41706945385827608, 7273974403201619, 22268458205267712, 71273288398077736, 647967807647632000, -300684862686196352, -375758892191974720, 39779313655583072, 400369432867548864, -554040813368152000], [0, 52510002137309224, -79883766242005920, 176456980784800256, -1318014091015868672, -102769045896135024, -239188675694881792, -219593747833281440, -8438655727851731, 692798179127507072, 491123270976401664], [0, 123041507190028272, 42365967129995848, 16684037078101450, 814622243454301440, 825833028565110912, 250906672156430752, -228758537405752544, -111679011356708288, 605251322655848576, 1510931766979334144], [0, -177769567903569760, 510404085425828800, -6349564485169158144, -984536159168958080, 585387518901269888, 595625895195553280, -365257142065837376, -480806830231983936, -108093486996727888, 134687646025044528], [0, -1651018294450840576, 28890318347266949120, 2549261618543816704, -1283930831585862400, -443968655791456896, 155599463045113984, -76015284108333664, -86475549474444368, 271397389530821216, 78664637043965408], [0, -48354343111874289664, -2889009648759407104, 1224415205029860864, 78980571047756560, -162268177522577856, 302475995264430784, -34535677807080532, -405050901099734144, 591194923486105088, 3729073144371103232]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[0, 0, 520914562796, 47630905712301, -177131549664794, -45861909990736, 969227496777086, -1971298484095846, 1579676527500185, -665882162267954, 116691679942014], [0, 0, 196754290746902, -675428432609212, -2884883196276898, 10464458987267032, -9403320037796488, 540009807656260, 5482059089836651, -2266430768046304, 89175086448988], [0, 0, -463150927387052, 1353083838232581, 3301341703716326, 3149619583229855, -7044401091753806, -14675269197228958, -37429297740630888, -54416986013046712, 12461780319945650], [0, 0, -7215355650523183, 4651786142343610, -35198942107214632, 36286939784363928, 69959876214806704, 58735280542234432, 13045753427978908, -34511925127034808, -3425068550737622], [0, 0, 33843258127278680, -19587990335608232, 82850696075323952, 115470184533414848, 58060841207559880, -44406060543691688, -55579979999013624, 49913684649982168, -16198428918220268], [0, 0, 75866670430088736, -98503032265565808, 157105101711731168, -35015853865538320, -3460118108423934, 83116221988245504, 92790900529670400, -64142636719440512, 75276349082360224], [0, 0, -144053723083172944, 405122090614344192, 273241846282781344, 12027037222518908, -27532505894675768, 63463406841134504, 91495375167944832, -80436174986117488, -142028026714054976], [0, 0, -98741261846510336, 296779582041068032, -27569684571862896, 95139360048918288, 43774761693907312, -1315372937576626, -13452115217210672, 193350296063089504, 774461176896284544], [0, 0, -2244347439480056576, -1047544817475117056, 436503367144288576, 134638625135075872, 43757346072194384, -39802072844893296, 19085847246080168, 42505233722282856, 101458366521743152]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 0, 0, -18235876515158, -5265218873828, 247144825920216, -509299778630144, 272073562462518, 198812921677407, -269272001019522, 81696328372199], [0, 0, 0, -649918179463349, 2106180986792525, -2334131934534550, -1141264349929964, 1773874928877174, -2020123510718729, 284612958491377, -116270672284704], [0, 0, 0, 3510270625880410, -5235853226915494, -554030704094756, -8129694125192020, -6876215364534989, -7030566847775192, 2650783864094787, 187342249857845], [0, 0, 0, 4370438223934222, -15434115824682672, 6515188499367448, 7937895096237950, 17685586820455502, -14183246181958496, -2179459999089968, -1809477789287352], [0, 0, 0, 4065179487635228, -15312979546483072, -25746506311567060, 782026700704849, -1207448445026833, 8107370208125737, -20256471169579500, 208970033871721], [0, 0, 0, -1580909049058374, 15824087204402010, 12627273310340226, 8894204194500547, -15733784037036894, -21778122528487680, -35706311934553972, 5622624316740346], [0, 0, 0, -38538460838589280, -3736986303917368, 12248274019730104, -16035814221800218, -12161093176297120, -136735745463322, -22266547183885024, -178422385399331232], [0, 0, 0, -207965485713667104, -70842279492828424, -633551586389780, -6134559433548429, -19347397543108860, -21731624359270092, 5332685434363618, 47581112540258840]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 0, 0, 2645218586164, -686258192054, -25448672224666, 51652966413960, -37248611506162, 8469531027134, 444827824536], [0, 0, 0, 0, -28457554162588, 311627011682538, -405953893184163, 18138852395995, 241983548026040, -239443353694484, 141052385780476], [0, 0, 0, 0, -260558596845640, 459529268423853, -75929663618626, -284150290041715, -289829778341786, 356490065370050, -147414454947927], [0, 0, 0, 0, -317110851175798, 1608716362125325, 1811516513102986, 1710973199681055, 1187902386222767, 456284007784169, 112119747489198], [0, 0, 0, 0, -1414943540608812, -1644144086744209, -1621818909355825, 559712843042212, 2466002255997648, 2903861874465193, -693812598564503], [0, 0, 0, 0, -17319561277903496, -3178386443211830, 1520547016534170, 2517078637106144, -1287199027224336, -10839050712722242, -8611296290936537], [0, 0, 0, 0, -16640013229057662, -5087395266736165, 3616892146714413, -1724106544477800, -4843754099306375, 3173085975820107, 32209902682525080]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 0, 0, 502077968171, -5728789165238, 12900042330564, -11354475059305, 3616070860188], [0, 0, 0, 0, 0, -239351478857560, 548426677302170, 26592136182177, -118075865115074, 436458472219347], [0, 0, 0, 0, 0, 289787822518446, 587585897852920, -311890723046335, -893439766181182, -802107171097125], [0, 0, 0, 0, 0, -748425490707312, -866952494580946, -1249957214221485, -848406721953690, 525561576564910], [0, 0, 0, 0, 0, -3202494833680730, 57173541759771, 917557250121030, 297651970454412, -1803451447385476]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 0, 0, 5267079559305, -11272648575122, 6140848805852], [0, 0, 0, 0, 0, 0, 98791814936611, 86093798533080, 73305955009440], [0, 0, 0, 0, 0, 0, -497668379430340, 81004466315440, 575554608514560]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, 0, 0, 69845368921306]])
def B8 : ℕ × ℕ × List Vec := (1, 0, [[0, -242328088063, -41688514297063, 260528461561749, -1018014046157894, -458253376217220, 3424746209368910, -10318151488692260, 11728695566479582, -5154592986914269, 1598498294635797], [0, 254710369840041, 1507255357137002, -4604692261438351, -15029236998812048, 44591720350836832, -78767168425326112, 44322328748229096, 35647372199315560, -52726383686948656, 27274800683714460], [0, -559320970217396, 5132859963623062, -41546452902463432, 78605739403209200, -118061996331351264, -104019103429444816, 10249989212899180, 89590811935832848, 108486943602083872, 4616813912752274], [0, 6957799655760302, 2109524683770274, 15834468012949, 67690474804264728, -160456961410808032, -317247457477663296, -393386333110513984, -355668282178638976, -201207300026681984, 98417952375664480], [0, -41386724676832744, 7261829189868690, 21398937032925720, 71268422988588128, 642695729233722112, -302542714883826432, -378010966117948800, 35219129295657416, 395334615452878400, -549103112641845760], [0, 51585132097346376, -80324783689907728, 177570543780902656, -1326817662687481600, -108438539012876176, -240311452298839616, -216757857904180672, -6347165468678558, 690260354452514176, 481020738345040960], [0, 123825986469851600, 41783937314405376, 20124538856262468, 803954785786233344, 829511061887446912, 250543451734507872, -231855235773802272, -112213003656045136, 616456957305323648, 1525446791851672064], [0, -179031545700900192, 510508233986601984, -6345127318546119680, -985845110595027840, 583441276274582016, 596870066212173056, -364123690876835264, -481224778286276608, -107696234903634144, 141308712212624656], [0, -1629231982659220992, 28901797839782838272, 2552207953319239680, -1283093115110631680, -445650403333731136, 153369380794937760, -77158890613864032, -87046095542855232, 269372955358404064, 73309149421580160], [0, -48430759613997318144, -2856811587809250304, 1242641182933389824, 78075526420984336, -170779589673294464, 300192582154923840, -32603298023646204, -405060277529239552, 585869374302772864, 3724060008446653440]])
def B9 : ℕ × ℕ × List Vec := (1, 1, [[0, -61422991532, -4448513968935, 114370709382653, -699295883074023, 1774418138325925, -2481142634723406, 1503055156976258, -463398159491026, -168769671758228, 51490924212866], [0, 3432928824208, 138340397178695, -1101837640406320, 2894378605064792, -5187378141074936, -6953227007336982, -5221578063336193, -1301654639156604, -7461019669875093, 1732968178819576], [0, -28549945516944, -833664484738860, 1459052009216451, 2258698896865238, -7965897322619351, 1398445653640605, 7080059936777882, -19259322809885508, 3314167152882802, 123654708930431], [0, 10702647476447, -3437811280226057, 11273008093263484, -14394743952892136, -10138739027568154, -21356457735864196, -26920150136950608, -1482470680852178, 37688270384875408, -4519275431242530], [0, -5947228205619236, 7452064733017880, -30422654876747944, -39354821035810064, -115299021884014992, -32320024393901004, 92254111728910560, 72467694297977616, 5334375474490650, -73637725393727024], [0, -22860120403678048, 24785188050469140, -46281399626551568, -249478504532164864, 30166648985791572, 60020808617327256, -87281103925267392, -95231410788607008, -118537972203350640, -128423121090565360], [0, -13339000313200306, 78120743900725376, -340373177292460288, 296156729072320000, 144447378187734944, -56417180540888080, -98036738317198304, -78362897591421392, 107603202166305344, -402225352471927808], [0, -112681552299629072, 305073346769910528, -835492252286852736, -246768087599640896, -70088356629802304, -12025059828480224, 8856698076303213, -28742741233974980, 238844758629533440, 632162098942549760], [0, -1815975987462038016, 4163557689854006784, 1536242019143534592, 358286046257869184, -30420210486282648, -53394290004032136, 15459483407531562, -4197535178890364, 9552995767412660, -171157095506977024], [0, -10797691210494156800, -4627554569606518784, -318706723486205952, 493753907201802880, 220378526072110592, 4218706030970945, 30083987499952668, 165807422927584128, -30662613004434064, 123272623859638960]])
def B10 : ℕ × ℕ × List Vec := (1, 2, [[0, 0, -1152393213222, 15955821648046, -31814804969885, 36509974250627, -128964167666998, 347587117646794, -419795631446193, 248580983484482, -59860676474459], [0, 0, -76873623938349, -211824558922092, 1479428449156076, -1855807191432380, 15259313824453, 1150796850941543, 102579555421264, -868922965713487, 348469742015513], [0, 0, -87739415704049, -219460998564312, -626154467777549, -4216021388645783, 6352186745645191, -2421641883787378, -1576146076537754, 4354540061140481, -905892380573468], [0, 0, -582778633203768, -1335485272704420, -5243967411960648, 6330894663239848, 12013435581521430, 15732405558916002, 10393935818485340, 370992911682694, 422834194790983], [0, 0, 1067732380970825, 1844203752715419, -487169039687415, 10393387030974484, 19580437643429656, -2581078632691326, -24194269862948696, -27728374119526740, 4422512322065508], [0, 0, -47731361507944, 3773047859215901, -75638095728281712, -45060103058972376, -16728191767062172, 7989280534382535, -1406100513668856, -28822114638002228, -13673772695164614], [0, 0, 47445907758338256, 60670556735990024, 43035363575163224, 7610160172705894, 10043140217819882, 7478972504950124, 13578492726310316, -28666191313245680, -195447430201575072], [0, 0, 18910307596502944, 321774961432801024, -284410844587903, -18657747846900292, 8733845619514339, 14003039737399556, 17397190068651796, 21215858230259144, 102768032931529344], [0, 0, -752203700984639488, 93824535838873648, 27806738697145264, 21048098374030764, 3395649404032220, -13976725640741406, -4793087867414475, -30217885324171584, -142795573417291696]])
def B11 : ℕ × ℕ × List Vec := (1, 3, [[0, 0, 0, -7110703629399, 15100424563089, 28222223841243, -97434376060613, 69920599037838, 12384677056027, -38572984365782, 13565295071949], [0, 0, 0, 10303912367092, 15309236318483, -86162603432831, 36901401629436, 107877316254863, -116465933535821, 10694807400171, 13367527996060], [0, 0, 0, -24077422357391, -271322781744263, 2613473654360861, 752392485797203, 402885535517523, -1393550373540010, 69479718423222, -350493728190824], [0, 0, 0, -198810297783047, 482647977502434, 656431896481770, 2927462325900404, 3663399163942374, 3933989924355003, 1074778596558027, -398311575000252], [0, 0, 0, -502252727965156, -1591133938221457, 59951607288928, -3157692456424300, 538884812615877, -289059943340610, 7755160941462887, -1759185276983217], [0, 0, 0, 770602860331807, -14008119046442724, -1394824156492350, 52400507938611, 2058331902021770, 792976747455540, -3109754389821110, -900411239572849], [0, 0, 0, -11605277577884768, 3539431234655807, -4334329594537966, -925109321233502, 675132116319654, -1351983554283741, -7636327887819251, -31610027609740928], [0, 0, 0, -61473012830321256, -5386388621425736, -802737446941535, 4497659025017183, -1305807160452420, -2702778607435828, 1648624718628486, 21633901023593748]])
def B12 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 0, 0, 1200105200569, -3810630448750, -407209799551, 11334471107834, -9229923612587, -1318004970803, 2157082412441], [0, 0, 0, 0, 5100818468607, -17377218368440, 18065040500033, -9151569674340, -9881120506350, 23288978038355, -10088725006532], [0, 0, 0, 0, 43363452837066, -34022620702923, -59205357260226, 16802038996614, 33739277566257, 20294797390984, -26925243108548], [0, 0, 0, 0, -37631762413144, 201741177959530, -276847945598421, -104555298969926, -196778229537915, 357681628353870, 251008075513348], [0, 0, 0, 0, -72782632183530, 379390903702381, 354108012257114, 618008000410062, 512595376377112, 496291356196265, 26794718124679], [0, 0, 0, 0, -2321361130681304, -1366077894069177, -549937741534549, 191710369043985, 526345105448310, 302857449084390, 204292895010749], [0, 0, 0, 0, -1039126831221616, 1298682878915682, -655607554821673, 270334571635800, -994342061675089, 165528841299100, -2825455615427222]])
def B13 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 0, 0, -2269761270621, 3740151370147, -391591939716, -1574225248021, 325321994098], [0, 0, 0, 0, 0, 679512352775, -2570590919330, 3510915030833, -7221776292127, 3574530599922], [0, 0, 0, 0, 0, -6358253791378, 14896267899276, 59388355823575, 34670685087949, 23636441515270], [0, 0, 0, 0, 0, -45437757488151, -22154949041089, 50277722174570, -19473943675828, -96021857691258], [0, 0, 0, 0, 0, -573590829199812, -335292926483436, -145203751387989, 117950151267170, 248835117293705]])
def B14 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 0, 0, -737537066856, 852374592918, -110380432977], [0, 0, 0, 0, 0, 0, -1617512851872, -1107796940251, 2253277249247], [0, 0, 0, 0, 0, 0, -11182010060261, -11443535610898, -13653072975338]])
def B15 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 0, 0, 768566935672]])
def B16 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 528406791436, 47613150249844, -177162755983431, -45685133524829, 969060602364259, -1971280123305872, 1579778444477674, -665973590886206, 116701827847086], [0, 0, 195920804205322, -673906464074765, -2883626226929371, 10452559469917524, -9395119799613940, 540898777689778, 5475331610645497, -2266027306089572, 89261274123637], [0, 0, -459320796491130, 1364553423366440, 3317671931596052, 3282320007049324, -6894271038193655, -14614620392824258, -37513281272732424, -54581635711166744, 12486472054167130], [0, 0, -7267312717692620, 4661367867848910, -35363169261718044, 36004370077797212, 69835538337608504, 58870580112934624, 13336004972304278, -34337189021647816, -3413254779187996], [0, 0, 33625587575074496, -19368193432270604, 82266605140138160, 115651980299339088, 58415056756454816, -44150416960548328, -55487686560584944, 49995326189597064, -16488036829881016], [0, 0, 76168514109893872, -98947755631300528, 157617782961231168, -34638166151837680, -3270887017844676, 83023549232179744, 92718307797608512, -63969034869162488, 75138550270503168], [0, 0, -144048516563213536, 404963461932375680, 273187617361967520, 12049688356355596, -27398495385221224, 63652932910667488, 91674311381966928, -80210590886183440, -141137288323148240], [0, 0, -98384353219184320, 295335898104235392, -27429485868788916, 95222027622269120, 43870989949913792, -1377022684271210, -13444389650023156, 193619978255307968, 774946439427190784], [0, 0, -2244806431007534080, -1048378303842996352, 436247812856475200, 134581601271368672, 43708406002612400, -39923950438159008, 18987008891034316, 42432746409650992, 100636340114419312]])
def B17 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, -1146762418279, 15953552098473, -31884771629998, 36593645405932, -128840430340833, 347207887037907, -419423745694061, 248413395629300, -59829963726397], [0, 0, -76918494767259, -211942349587482, 1480362883159040, -1856946457377541, 15007713675180, 1151931547258651, 102078842093925, -869154734908727, 348582029479963], [0, 0, -88001729559049, -219311485546093, -624603170780638, -4216327680889268, 6346293346008927, -2423881877718799, -1576328047259052, 4354458800396198, -905367604680398], [0, 0, -585776694450527, -1336598385176758, -5247073527976355, 6330285860672567, 12032552307335464, 15735018685512066, 10389635490029658, 369819091026773, 427039995897536], [0, 0, 1067698655403263, 1845278414461524, -491942189593891, 10372160479675536, 19566747854235132, -2595861200049682, -24194934695184756, -27715301177851404, 4416538523577272], [0, 0, -56909811658370, 3770739463922875, -75637704702625936, -45066259706801272, -16736663885204862, 7990997569542158, -1390921845831104, -28802914991073420, -13671640303256016], [0, 0, 47525714072472616, 60654069907795704, 42968291400876000, 7594707505356767, 10059146854815212, 7501299979450211, 13588290952761172, -28625072375232904, -195229711800932512], [0, 0, 18998868024595760, 321743245587849856, -304241494974692, -18666906859642296, 8724601933187754, 14000144186072052, 17390874071497768, 21232975578031600, 102875876766426656], [0, 0, -751365405900812928, 94098924063275552, 27928793813959840, 21048356530888636, 3381748235216014, -13979388946425862, -4769313376430980, -30221729276440276, -142971781930036848]])
def B18 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 76038749570, -975564644184, -3497606904091, 6097382298226, 23503310623334, -51892021565978, 22830571917658, 10924496882982, -7573846583954], [0, 0, -425062867403, -16127280464459, 24526235773082, 51931016991755, -97683555437101, -11256330069476, 88646536673605, -46831100260748, 6209884695028], [0, 0, -2396741141964, 32290330357008, -116631621784959, 174079605061110, -86286725664342, -11651561619501, -84245405413250, 136939837644193, -54542254577774], [0, 0, 15761766274171, 70179415353502, 940103795232257, -557532616374855, -556403826593306, -103204321761462, 63668733394997, 1147090337395746, -64926288416315], [0, 0, 8422541902601, -235194572522118, -147011149881676, 365196819182300, 823674982548124, 1178823217027834, 1249135950885702, 731052017662417, -308502076816575], [0, 0, 63115200399810, -1812966493024530, 8068564151743773, 6697322424073980, 3481261571984804, 248766450327320, -3294043125769515, -1408034516206802, -961974114452438], [0, 0, 805164349498194, -9640153137059246, -543785372547618, -7234576152842565, -3736042414761958, 278251185980901, -2293012249495062, -6045403452599609, -33455439610020352], [0, 0, -1449752530609676, 53104040662934360, 8137894954011397, 2169992259345788, 2918418240442856, 3310095728907969, 6421480853816329, -8345332155677113, -15168790257889740], [0, 0, 624783781836703360, 19450464657342916, -4727274695400112, 6693274227189426, -776220179163744, -11145977672340, 1091444240777799, -2601990793178711, 8543306340985765]])
def B19 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 0, -294987739207, -395891578789, 630020016783, 4048161409663, -8572637679955, 5879596072246, -1463847384351, 141221836972], [0, 0, 0, 173292776740, 132898213018, -6447124249972, 10868843096106, 176355246541, -6620289882282, -223404182628, 1955427465857], [0, 0, 0, 302446708322, 6200167220703, -12374376212840, -2339480997236, 7040963904441, 10203689756471, -13384044042763, 4137985071995], [0, 0, 0, -2385307877481, -25075354186788, 36790228475838, 8907402676725, 7841534491022, -12021388058743, -43844637317556, 27288556877489], [0, 0, 0, -68633911285662, -44161150680666, -77872540326886, -98670387294338, -66827587203509, -4105620207958, 123883392011457, 307054488991422], [0, 0, 0, -187856501834682, 546074450511389, 249538714403150, 98034714354714, 17959306263752, -38791940558626, 19917155761307, 126690197195700], [0, 0, 0, -144065315952254, -412294360545081, 379005125243241, 852140929399531, 1071394526749399, 1084912462558956, 764439557857635, 217718986743626], [0, 0, 0, -8342347293393892, -1798400430018517, -1111436868734279, -289350852463269, 69838732126107, -260850463541363, -777374912682293, -2172865440260573]])
def B20 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 0, 0, 57450908737, 445878743544, -754826543241, -826085375861, 1329981734889, -94530574386, -251553516933], [0, 0, 0, 0, 170752694751, -120351210647, -1426608062185, 1857055598737, 323261426933, -700013953668, -19846570902], [0, 0, 0, 0, 1166641263151, 2692535865160, -3038273619418, -865833766640, -2796172509722, 2387988316324, 1318188776281], [0, 0, 0, 0, -10271816020155, 15445040299924, 5283066549331, 5123504664497, 1052228247376, -1809948656310, -1404159670360], [0, 0, 0, 0, 16214165602203, 11275897706532, 80334619525, -14437565021986, -17059531422068, -44249699463857, -2705950702537], [0, 0, 0, 0, -355188434386380, -138460235005397, -185069984119916, -121026486166838, -138062653465821, -68280558373649, -78053507162652], [0, 0, 0, 0, -193598799936206, -57865034664220, 10500119503039, -64410721411963, 158269663923392, -183077776659979, 938814064817681]])
def B21 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 0, 0, 35890252808, -266404117462, -61257801428, 298373838838, -1965313446], [0, 0, 0, 0, 0, 148376034415, 173617150069, -442405928755, 46888336859, 83445897915], [0, 0, 0, 0, 0, 1146581885827, -173281703602, 139250542474, -269238993615, -788668649462], [0, 0, 0, 0, 0, -684022460893, 1027581481443, -15808991174, 986239142060, -1559697191415], [0, 0, 0, 0, 0, -5301818406133, -6031781216148, -5790360216199, -5971900576133, -5366276350087]])
def B22 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 0, 0, -5472253731, -68095903119, 95603049864], [0, 0, 0, 0, 0, 0, -71971663669, 83274555533, 55194984556], [0, 0, 0, 0, 0, 0, -173507173225, -97394249374, -79303167174]])
def B23 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 0, 0, 76392156259]])
def B24 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -18234841443407, -5270729888800, 247159129084921, -509306573248716, 272083295537094, 198827660730951, -269278027561955, 81697163145976], [0, 0, 0, -649933322457517, 2106727335299834, -2334339198168750, -1141848654481363, 1773998538218183, -2020606246692514, 285083058238322, -116302375908847], [0, 0, 0, 3509247020104154, -5225998982665965, -542795380371180, -8128099122476305, -6877315318290481, -7031254166992235, 2656148826203396, 188026203917988], [0, 0, 0, 4373151754162637, -15444671582855510, 6504720634064309, 7933646696064171, 17686579163711816, -14182886074799624, -2180113354050277, -1811971690583598], [0, 0, 0, 4068501801033432, -15330248632352982, -25760626942374088, 746563262744385, -1219049284867143, 8112608020195128, -20212606798207040, 201374968620489], [0, 0, 0, -1565806685155814, 15795458238814102, 12582797410963952, 8901919881733806, -15717088995516746, -21758425372818604, -35732128053311200, 5620900723021177], [0, 0, 0, -38650150203452632, -3760091974279225, 12261732491734962, -16043277033863088, -12182552741341670, -156402135918215, -22252940891762508, -178373454650011072], [0, 0, 0, -207856881098695680, -70798749726791008, -623325597505360, -6130127460144663, -19355251375106060, -21760961522297264, 5335409156911732, 47714975700532872]])
def B25 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, -7105656772127, 15107029698164, 28182685747635, -97414326891964, 69967564375774, 12333163763106, -38566055979329, 13570079376353], [0, 0, 0, 10316320215416, 15301859816698, -86242563461118, 37008061575181, 107876527639372, -116535648092798, 10738199648653, 13362221074440], [0, 0, 0, -24099615018978, -273005086698859, 2619633152127486, 753924077950761, 404778785675766, -1396250045532381, 71596795969606, -351673565400608], [0, 0, 0, -198966133161505, 478088421065241, 653717762253068, 2928089209895758, 3662978219797942, 3934774792231064, 1068901409596668, -399153045586309], [0, 0, 0, -503051995146889, -1586611453117707, 56083563735509, -3157182608421738, 541226721256518, -282720530361755, 7759366485696041, -1759329960332852], [0, 0, 0, 771170103940823, -14016827694312598, -1399558746755412, 42613154989909, 2051065579910853, 786313591979239, -3106969356905477, -899227825248887], [0, 0, 0, -11614660912026112, 3533409656199156, -4333748319272396, -928304808589187, 669454313691569, -1359908844401494, -7639114256861041, -31604918817517280], [0, 0, 0, -61453436282769096, -5385375190881951, -798704802480022, 4497365202208748, -1306784413391004, -2703216791247728, 1651568838490126, 21648634008647376]])
def B26 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -294884621486, -395225183440, 627595761243, 4049233216787, -8571618718843, 5879615127645, -1465099609880, 141851956367], [0, 0, 0, 173383378565, 133753483541, -6447296410463, 10865856177596, 178944755580, -6619476943827, -224134423565, 1955170134557], [0, 0, 0, 302800377955, 6199904683320, -12372772569340, -2343799900395, 7044182257792, 10201932390562, -13381523875195, 4135894640423], [0, 0, 0, -2386974533159, -25084725416471, 36796700283157, 8908082300259, 7841628373952, -12024333766960, -43859326712714, 27304999915160], [0, 0, 0, -68628328554675, -44336147926797, -78032686743273, -98770096921275, -66876975560487, -4082620235620, 123994839722395, 307228975725428], [0, 0, 0, -187689623879054, 545337877587599, 248997967015356, 97567171769918, 17581088478514, -39029263213119, 19764408191615, 126712653504396], [0, 0, 0, -144670435105685, -411085579853559, 379855579833918, 852793234999314, 1071937298797348, 1085290010519253, 764777323768556, 218102769643708], [0, 0, 0, -8340469373985928, -1799017675696986, -1111744177139080, -289592007991539, 69635111916854, -260898564331298, -777376253875533, -2172734263107658]])
def B27 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -16488170375, 31040094553, -255553087868, 930493333025, -914538541361, 179937943439, -57342331926, 130131264211], [0, 0, 0, 766198585, -161925146615, -381195386905, 804630090262, 685252316894, -1412950968204, 23348610797, 316543623274], [0, 0, 0, -16219731965, 222039446075, -1542026923025, 471788649368, 1211667372564, 1186109060748, -1340832131896, -172298705914], [0, 0, 0, -305677320126, -1312457274180, -546181811524, 1861984912475, 1338831704690, 1062158048262, 3797190564101, -4498640967523], [0, 0, 0, 248679218125, -6894343485409, 5549499121096, 2580977936649, 1237403145317, 1134317316146, -4407774636796, -695418749226], [0, 0, 0, -4918204395794, 68436596515400, 51891363634465, 32965152310248, 20439027144227, 2813282327087, -13546088973123, -16974624534708], [0, 0, 0, -23494575669088, 22631507760644, -57011243620689, -89270320859386, -134926020900342, -170021069538094, -197861869659866, -282341784975182], [0, 0, 0, 8976919402019707, 418942606532403, -23725229994641, 199438951000296, -56184767001891, -103794768267288, 3665582415889, -684901025339510]])
def B28 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 0, 6857770831, -1300212108, 105556924272, -203536527424, 64736161287, 13256928423, 14037919242], [0, 0, 0, 0, 10366688627, 585642374, -178080555489, -24743873049, 217333678945, -15944769346, -11892547991], [0, 0, 0, 0, -19470780976, -342101361050, 202540232471, 151580426607, 173475809269, -162624284745, 6204055671], [0, 0, 0, 0, 117475248424, 512145970248, 155616707802, 41871486515, 61203766203, -797208599819, -102388646583], [0, 0, 0, 0, -5438550698561, -1106324413291, -1731113652939, -1605071045479, -1443172380986, -2174645868113, 1008189906763], [0, 0, 0, 0, 4196699054773, -1001962914380, -1796690571657, -508306028881, -1239188096651, -1986007405750, 11587198762291], [0, 0, 0, 0, -13483622637149, 13315998272097, 10496249983934, 9888601015734, 11558750836180, 8634573094240, 10812413495222]])
def B29 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 0, 0, 12083897188, 46754645882, 4240574309, -37495249965, -5749394644], [0, 0, 0, 0, 0, 6703773210, -8499376817, -63138777033, -15759186387, 1177917058], [0, 0, 0, 0, 0, 25384692660, 63749927229, -25656264728, 81031020507, 24398329154], [0, 0, 0, 0, 0, 228243059717, -86417729025, 59196499062, -71852676168, 289212457801], [0, 0, 0, 0, 0, -458678800766, 111499102203, -38498390780, -72213780950, 385239175029]])
def B30 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 0, 0, 5447820161, 13677526771, 7013203554], [0, 0, 0, 0, 0, 0, 18406952406, 1423904813, -17075400950], [0, 0, 0, 0, 0, 0, -99618187582, 90856345453, -99810039894]])
def B31 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, 0, 0, 15366035847]])
def B32 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, 2645197342148, -687744213795, -25444346806279, 51646036717085, -37243680921191, 8469468233751, 444452305991], [0, 0, 0, 0, -28147198175226, 311510247550976, -406537493484339, 18507764069825, 242692245010747, -240319302600930, 141499686550656], [0, 0, 0, 0, -260593822437177, 460101924116582, -76722718834320, -284064343582722, -289290929073612, 356047439374750, -147145052729036], [0, 0, 0, 0, -318087818329185, 1606753201434189, 1809134156553285, 1711114853631447, 1190338521916596, 459214529058095, 111737167262572], [0, 0, 0, 0, -1415956399156753, -1649913220514378, -1628124987924537, 556793373820667, 2466917896990538, 2906216232336940, -695204127980534], [0, 0, 0, 0, -17311838126058858, -3173473851686270, 1520927915501526, 2519345982690424, -1284357836159967, -10839617724874830, -8623969897677172], [0, 0, 0, 0, -16659684493044692, -5092228052439215, 3617817257281578, -1721602741275759, -4844644761038414, 3163165679659050, 32197432742070984]])
def B33 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 1200267254190, -3811392001241, -405791999080, 11332873902617, -9230000766578, -1316344035220, 2156305900411], [0, 0, 0, 0, 5105266320105, -17389095145564, 18073380942993, -9162531690922, -9882721086795, 23304795480041, -10097309083229], [0, 0, 0, 0, 43377934534342, -34021684606483, -59218175829368, 16822559910252, 33761080625709, 20297460668872, -26934982526896], [0, 0, 0, 0, -38251645185755, 200569808956638, -276788258197338, -104738020017361, -196547790056462, 356773858591286, 250672951096313], [0, 0, 0, 0, -74547199340784, 381284389003240, 354995316361002, 620856858932803, 514669771159264, 499694141992894, 27284803842337], [0, 0, 0, 0, -2312802399997747, -1371142654639532, -545681777188173, 189232013549459, 528928944662716, 297377911896204, 212172678143841], [0, 0, 0, 0, -1051982872542292, 1290648169342107, -659367534898357, 270405019091956, -992253165508726, 166888663068102, -2823820095349450]])
def B34 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 57408452705, 445930296589, -754751682476, -826242169695, 1330093376418, -94509445974, -251585673993], [0, 0, 0, 0, 170639736769, -120140765785, -1426200442005, 1856390637243, 323309153314, -699869668295, -19888377525], [0, 0, 0, 0, 1168350325200, 2692125158881, -3040391612819, -866914517175, -2797528596808, 2389174966476, 1318920537390], [0, 0, 0, 0, -10262192333406, 15445675233831, 5279085440283, 5118080978720, 1045602123471, -1812834576968, -1401258425383], [0, 0, 0, 0, 16204718518049, 11249133094785, 64356315882, -14451735861233, -17068317670232, -44251993916570, -2709006480905], [0, 0, 0, 0, -354969452894686, -138338849515910, -184873934574995, -120832733770282, -137834206598615, -68028215059992, -77904969585384], [0, 0, 0, 0, -193466508100916, -57843760513405, 10548445256366, -64376637928386, 158306105309070, -183041973250471, 938803199260560]])
def B35 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 6851453007, -1311071944, 105611998254, -203453364800, 64632299924, 13244519656, 14036259493], [0, 0, 0, 0, 10371794053, 605246936, -178028217838, -24876901870, 217350923844, -15911345764, -11883070698], [0, 0, 0, 0, -19469727027, -342126380043, 202461519426, 151608327310, 173503891451, -162581439105, 6202494617], [0, 0, 0, 0, 117514091811, 512203969669, 155652891997, 41938171649, 61276311802, -797497450582, -102442901447], [0, 0, 0, 0, -5438535391511, -1105635134315, -1730553201319, -1604464489108, -1442465568332, -2174159982403, 1009624892755], [0, 0, 0, 0, 4195940775933, -998958033032, -1794188677924, -505990687799, -1236528531654, -1983905697251, 11589975779913], [0, 0, 0, 0, -13479194504029, 13315593476410, 10498182495648, 9888999986953, 11559326815304, 8636311164815, 10796066333922]])
def B36 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -327105600, 4705876153, 238628073, 17441503424, -31758039774, 290862690, -1878708921], [0, 0, 0, 0, -995856688, -4880173010, -23091554980, 31047019282, 16210712813, 3013352579, -312624298], [0, 0, 0, 0, -1154910314, -1815101182, -45643359660, -26651299625, -15177860211, 3099884306, -518257736], [0, 0, 0, 0, 8224910548, -122576180653, 10442062500, -750407015, -18101279748, -11698151481, -9930538146], [0, 0, 0, 0, 12190705507, -13891222229, 17446441630, -5841117227, -2593449565, 187695794436, -16030209067], [0, 0, 0, 0, 1568810362184, 140506691966, -67087360552, 11772032782, 34798535027, -120913015612, -427393981275], [0, 0, 0, 0, 32969778617571, -7055821346067, -996890267747, 3068200170456, -6521534979533, 7369312099918, 116325812887821]])
def B37 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 0, 103177761, 3502953653, 5914908004, 4744682509, 213724482], [0, 0, 0, 0, 0, 1709453723, -47658015, 6803612604, -8491075684, 165080985], [0, 0, 0, 0, 0, 647373626, 11683993728, -4197598939, -3331420522, -1685996990], [0, 0, 0, 0, 0, 35746065249, -12429921052, 3633425846, 8275980658, -97813042966], [0, 0, 0, 0, 0, -104605119883, 1133800853, 12214636884, -12035664369, -38936938556]])
def B38 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 0, 0, -1056416620, -2738523474, -1177078019], [0, 0, 0, 0, 0, 0, 15184043921, -7820294152, 4566717474], [0, 0, 0, 0, 0, 0, -12023753254, -7226298595, 27603506805]])
def B39 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 0, 0, 5707980054]])
def B40 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 502087809978, -5729416102052, 12902346253277, -11356503476612, 3616583193576], [0, 0, 0, 0, 0, -240238058607990, 548870073813770, 26027861715345, -118740442327539, 437160940243472], [0, 0, 0, 0, 0, 292279290129009, 588956226662755, -308294388042057, -889937167840773, -802201421352496], [0, 0, 0, 0, 0, -746258713901231, -865911976961424, -1252071161685027, -853065231022071, 519920233783547], [0, 0, 0, 0, 0, -3202027503261482, 57341766892159, 917070617770728, 296348976506961, -1805748768517109]])
def B41 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -2269177227070, 3739178531274, -390818193779, -1574179361246, 325824877053], [0, 0, 0, 0, 0, 680424218435, -2573893584195, 3512225076257, -7226422812668, 3576174405936], [0, 0, 0, 0, 0, -6309556672726, 14910055332419, 59391942144584, 34658673302958, 23637110559545], [0, 0, 0, 0, 0, -45469309827356, -22163083975807, 50270600930828, -19443073179453, -95960793254326], [0, 0, 0, 0, 0, -573370478189079, -335054550333826, -144952296251528, 118213268772181, 249178158796617]])
def B42 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, 35856543266, -266430980184, -61182117208, 298366185615, -1982926402], [0, 0, 0, 0, 0, 148383515359, 173525555991, -442404856084, 46956599884, 83444006647], [0, 0, 0, 0, 0, 1146927011329, -173566356478, 139283851471, -269501273545, -788458634740], [0, 0, 0, 0, 0, -683205815665, 1027149872496, -15817172827, 985706707115, -1559648281707], [0, 0, 0, 0, 0, -5300527345483, -6030592413545, -5788779026933, -5970801931459, -5364586753709]])
def B43 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 12082951020, 46755080946, 4252914593, -37496613271, -5750946971], [0, 0, 0, 0, 0, 6706908809, -8498493490, -63142345265, -15777752513, 1176290148], [0, 0, 0, 0, 0, 25393357759, 63769749872, -25681550899, 81042290856, 24405308306], [0, 0, 0, 0, 0, 228327934583, -86461696078, 59253244727, -71915971966, 289509890734], [0, 0, 0, 0, 0, -458604527988, 111495562154, -38515742081, -72163907952, 384942859474]])
def B44 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 103362020, 3503264232, 5915052966, 4743669371, 213650150], [0, 0, 0, 0, 0, 1709492413, -49990529, 6803692101, -8491547168, 165347476], [0, 0, 0, 0, 0, 647794433, 11684176852, -4196862727, -3333867368, -1686337896], [0, 0, 0, 0, 0, 34914829509, -12433870511, 3738018086, 8184575725, -98222395975], [0, 0, 0, 0, 0, -104954235737, 1251458182, 12182263919, -12115798180, -38012154191]])
def B45 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 304803446, -1396532168, 1427946926, -1292058769, 152132169], [0, 0, 0, 0, 0, 68040257, 1094814259, 2122541312, 1174707911, -32079073], [0, 0, 0, 0, 0, -1922927587, 3956596589, 356664364, -4185722583, 1276074726], [0, 0, 0, 0, 0, -1205911321, 2823151609, 1158409266, -5439102707, -28735535447], [0, 0, 0, 0, 0, -35831128547, -10682163998, 3089120414, 6431955985, -638714683]])
def B46 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 0, 352385462, -702823380, 358777795], [0, 0, 0, 0, 0, 0, 2513700947, 2019822408, 1487792021], [0, 0, 0, 0, 0, 0, -5201408741, 1109384170, 7281949977]])
def B47 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 0, 0, 1291439624]])
def B48 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 5267106087188, -11271942214824, 6140714951176], [0, 0, 0, 0, 0, 0, 98780724301026, 86090346273006, 73300398692905], [0, 0, 0, 0, 0, 0, -497722539719871, 81002239883927, 575602354780403]])
def B49 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -737361777191, 852252475401, -110375010908], [0, 0, 0, 0, 0, 0, -1617501492035, -1107649797722, 2253105034771], [0, 0, 0, 0, 0, 0, -11177702228339, -11438362664640, -13647677160667]])
def B50 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -5024399664, -68646663997, 95212399609], [0, 0, 0, 0, 0, 0, -71928764557, 82767439759, 55878328752], [0, 0, 0, 0, 0, 0, -173542174498, -97281386638, -79296267461]])
def B51 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 5447326360, 13677435712, 7012855125], [0, 0, 0, 0, 0, 0, 18405624810, 1423958703, -17074008615], [0, 0, 0, 0, 0, 0, -99581212682, 90817369669, -99773538438]])
def B52 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -1056662396, -2738900193, -1177341044], [0, 0, 0, 0, 0, 0, 15182994422, -7821339046, 4568402490], [0, 0, 0, 0, 0, 0, -12028553582, -7225900837, 27605545236]])
def B53 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, 352332681, -702820775, 358728402], [0, 0, 0, 0, 0, 0, 2513614072, 2019517293, 1487839605], [0, 0, 0, 0, 0, 0, -5200464106, 1109020390, 7280538752]])
def B54 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 87450776, -196356851, 126002796], [0, 0, 0, 0, 0, 0, -312017887, 48516743, 292158604], [0, 0, 0, 0, 0, 0, -701119652, -716405799, -629809268]])
def B55 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 69860393528389]])
def B56 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 769167299438]])
def B57 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 76390774204]])
def B58 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, 15367093618]])
def B59 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 5708087455]])
def B60 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 1291544643]])
def data : Cert := ⟨⟨446030330062444246208742194469223907, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60],
  [], (fun a => Int.ofNat ((1556007242642049292787218246793379348329791786033136319381583751865044153518476212461289970806799235413918606338536937766092936378165319110798462778115539436606499492606742770100576140163136780933083399508101637186961612542550846718541113983968428813862466153259691539655907831900957339621669090230686851999579946488897024102598408990816888537412935837843287502798893584744747316937384607669724160565360062652249938489905889926115282498754599401387106358323363027941657896000766784785209643793138445336468400218264859041592064679463283162501980078022143647296613372362704543966822400 >>> (129 * (a))) % 680564733841876926926749214863536422912) - 340282366920938463463374607431768211456), [(1, ![0, 0, 1, 2], ![5, 9, 0, 0], 2145, [(1, false, 661), (1, false, 166), (1, false, 31), (0, true, 12)], 472419401175909538851163874241716158464), (1, ![0, 1, 2, 1], ![1, 9, 4, 0], 2145, [(2, true, 661), (2, true, 166), (2, true, 31), (1, false, 12)], 451429116857122921946884151415370940416), (1, ![0, 1, 2, 2], ![1, 4, 9, 0], 2145, [(1, true, 661), (1, true, 166), (1, true, 31), (2, false, 12)], 451429116857122921946884151415370940416), (1, ![0, 1, 2, 0], ![1, 4, 9, 0], 1560, [(0, false, 781), (1, true, 241), (1, true, 61), (1, true, 12)], 421365337238684572524148173132598870016), (1, ![0, 1, 2, 0], ![1, 9, 4, 0], 1560, [(0, false, 781), (1, false, 241), (1, false, 61), (1, false, 12)], 421365337238684572524148173132598870016), (1, ![0, 1, 2, 3], ![1, 4, 9, 0], 780, [(1, true, 241), (1, true, 61), (1, true, 12)], 246024343569493636250747044273305157632), (1, ![0, 1, 2, 1], ![0, 5, 9, 0], 2145, [(2, false, 661), (2, false, 166), (2, false, 31), (1, true, 12)], 203514511386945630520999964882581323776), (1, ![0, 1, 2, 2], ![0, 9, 5, 0], 2145, [(1, false, 661), (1, false, 166), (1, false, 31), (2, true, 12)], 203514511386945819415659279668389871616)], [(8, ![1, 0, 0, 1], (7980), 2100, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -1), (1, 10, -1), (1, 12, -1)], 582764943544100551686808718675017728), (8, ![0, 1, 1, 0], (7980), 2100, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 582759244506087304567271504264298496), (9, ![4, 0, 0, 1], (27300), 7560, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (1, 4, -1), (1, 4, -1), (3, 8, -7), (1, 3, -3)], 55983345070037673506825843402342400), (9, ![3, 4, 4, 0], (27300), 7560, 840, 9, [(0, 1, 0), (0, 1, 3), (0, 1, 3), (1, 2, 3), (1, 2, 1), (1, 4, 7), (1, 4, 5), (3, 8, -3), (1, 3, -1)], 55978283798930246938752494633746432)]⟩

theorem solution : CWBounds.UpperBound 28 8 14 22419 := by
  apply MomentCuts.proof 22419 data
  decide +kernel

#print axioms solution
