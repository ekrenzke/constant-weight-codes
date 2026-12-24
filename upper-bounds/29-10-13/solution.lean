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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[3976776779530805006303232, -91653863590647692263424, -410841267621137638662078464, -165628547488119606583150772224, -195634094799792039503364882432, -569191861310963527649333346304, -1170477630193248314237030236160, -12965405207222915089119051776, -495663419865777379921427955712, 0, 0, 0, 0, -610375882571124025843515392], [2064073847108458621385572352, 734331537320621694104109056, -16795644023197501246905778176, -2406754738212556738249426468864, 5110998154530887368448147456000, -15503349949231886836424775827456, 7282803373356584107849346449408, -7627689808208089213682201919488, -408202589792103124699386478592, 0, 0, 0, 0, -3172124791094995258001326080], [-497332770567224881487319924736, -643743766838474878182657884160, -16133920841178232819156781105152, 42244000504874106079355416346624, -106021645793126764326542366474240, -14599058692864905830062329167872, 19668148617614550347925638086656, -35829467232772772346628889640960, -999952986346759353208280186880, 0, 0, 0, 0, -26366673729588299530409869312], [332133175044057852361329082368, 595317108913558668448765050880, -53210065270571320523914842472448, 176437820532186425379170237284352, 148412103508475142930964609499136, 123227447801380396383542641164288, -122758558575730495941691605778432, -325887261150311873960144466345984, 39413042340953418925456771514368, 0, 0, 0, 0, -3144553667293278352932077568], [-57495509581632443374776287756288, -31376039056979297495583261982720, 423297332282393617680717769080832, -633934150941117646413770073833472, -188245254438196273602276620238848, 304733970237988620038257374134272, 88525787138790399625179244265472, -447919123895603835104612512169984, -261490617900132244024075971723264, 0, 0, 0, 0, -186116234798973231829140635648], [36913136084595185398684141486080, 168930048918630672394012600565760, -56495532708122713389881813368832, -839541303666892844997294591836160, -355498759516397874104830399610880, -216698364209993469127533027917824, -595531685620371381980018090442752, -212717703849961929968315235565568, 2081615091028761002527035196702720, 0, 0, 0, 0, 7259199888763986785784037376], [796047256395203357968057208143872, -3396583321231924480101613616234496, 3413779371857647854112521490268160, 1516234930296393759986047785107456, 14621096774324275969405868834816, -543807744195979196323046514229248, -316690375728813619275035704295424, 281202485823542736044022713810944, 849714555775150586287970773368832, 0, 0, 0, 0, 650718086492555949512742404096], [-7285651618953427612543589281693696, 13774705937669632052824005844926464, 12069555083009414493869635237052416, 5768405093442220801954477825327104, 167688739889502352369410478440448, -1696374304454745183309697816461312, -643727038011644254947003187855360, 1021380375621324547418126075035648, 1437625141090488536265335840440320, 0, 0, 0, 0, 4329145280221034795100524249088], [56933784573944060632747968278036480, 22149348005452891984225327749529600, 8741586955241485877569842904563712, 1592629928216894792033054801002496, -665814635883302691863265196113920, 367628370180339045046215008845824, 544813410155661420808982998548480, -1072633468427720457484518473859072, -1956702411063357059384000735346688, 0, 0, 0, 0, -108145022667879829309784716214272], [11250037347166216048865617366745088, 3817547308406641413494012718874624, 643913318060887501238088165752832, -1096205122861222627461395501809664, -1731947623958436818737074465144832, -1540167397200538581420053427650560, -1473595345074506248114751741624320, -1806061865028802332483011028713472, -2019886412730588730943707528822784, 0, 0, 0, 0, 6792915799950826716555028630180200448]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-570706287567913831400210432, 650177963517772565149908992, -55735530130906694426862551040, 695865839829570765795216064512, -2404845641924028089010273386496, 3213862952911958732682418978816, -1341051286993106005782790406144, -89212354452467482900488519680, 765525177401315165608209285120], [-88198730001011010875558985728, -63176856008510536674726379520, 4233107967950442624324814766080, -9905680394449136252162595094528, -14063976673961672855658113794048, -9411079298829550731683673669632, -760502113033567506010461962240, -24031375031558081544207200157696, 508680947111791196557977583616], [1405997971998184571051530256384, 163133722363357676593179787264, -166635151506183565957488705536, -725629249572362136003717103616, 4655998421259495862110244569088, -7154740226753117986331033600000, -39433994721813722973760974225408, 1088732802945593123427072344064, -23641573094251386155927343202304], [-4200317554656485856530302763008, -5551814270083585248940032786432, -8244993739992206275567180316672, 29642024045873871911637988933632, -95916246117224435625588663779328, -77064677241021631872713831219200, 1019542984197194822079366561792, 72744863536642645575186065129472, 4942157694137482973605651283968], [-12555873014957626985738548543488, 14038949916855350802739321896960, 109863580966436941596403727073280, -213040167160699908279459947479040, -72639614740172997665492486324224, 86968772153470043038528800030720, 101918918127930142565142689218560, 108158986508313344237343592153088, -200530015151061494719158295724032], [28012403619549829894585045745664, -5048808086011892353518645805056, -91232916612311784913847625711616, 304994335283953610842318816935936, -51961196254354123638994724978688, 40148725354729097885128180367360, 174283861689232436576354708750336, -139620373638576108509395259752448, -326604812967111790900648010055680], [31193182341700088037860089790464, -619420710211359453609671876673536, 1198125070920275164162567790657536, 447946568574373425078065778655232, 93603207118251389159983145811968, -35766332764998060556338658803712, -34919905598255650681114580746240, -10426791007330123524926345314304, 62411703398858917396423536279552], [-1249061149006612831071552004947968, 2301955664984064895658281282830336, 999344879375048280857687667769344, 561142613548996570827227234566144, 59485504956837372808646377865216, -104177996788194102466774606807040, -64364608134660648375107746529280, -47321711586478909572381520429056, 65757278844148738398096768106496], [-6703412673458262241937530787201024, -3011572371878724787426950069092352, -1275697861954011591453904545513472, -262289397229810348301704904048640, 140216601756949939038254949990400, 188886150658788272004179809009664, -60015257447273232987491231858688, -245473035990443021160880749412352, -343148440389748959263323422982144]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[17983971354900245342322688, 89712760205272717373472768, 203174222005830301528358912, -97677058775497084590415151104, 303323054075116594103951818752, -389511737113972822789729550336, 136913080470818908008316141568, -3998225338786525523807830016, -44192010488160083522535555072], [-10603639710951449999408365568, -36409076555159492473070288896, -210627355989523709031828422656, 702466779844612822720395083776, -2506054302823492043192494194688, -1927131771917901858453388787712, 764379545194500744028541157376, -1764779099102027239432789164032, 759069379122108149962586980352], [90909451093082894340909432832, 31322165314069138217126330368, 344695688755904587368220327936, -985632046486415483883793416192, -949081380773376799169346273280, -2090387316374048652093311418368, -5018886691176290322876624535552, 379849133182830591132206891008, -1492797221457756730848935149568], [819674096799515185626298187776, -284791675167540900647732772864, -1730995993707514613376135200768, -881294066932266805764561043456, 6413030342792466162427635957760, 4026595764365055693769410609152, -3914269868294873981871512879104, -15455203884029028394855678607360, -262219545396874369287294287872], [-1829928655899482370360041537536, 16696044927621169396943461285888, -14061126535098721552777630187520, -30306973129514914948872912502784, -14294431526673639889729233092608, 5728176596268347328150227648512, 15178815692423904905431271604224, -4804929094624630145684686766080, -34185567640561806437017584664576], [3124862731983586682646929866752, 9590812565707627404213088157696, -58341252885367763893719492722688, 27042446821310145609626372014080, 6387894661726463054043544551424, -4069927851432651526081645379584, -7133971474125747210008024580096, 8432014668766592459780011327488, -3166414222454269637937453858816], [1357576046411563682778889322496, -18141185515345754281567800262656, 30392463469589005463104260145152, 67121123774166496183199041847296, 3213759113977418262000447782912, -1647249883494466602884438949888, 11110693879246501784621823295488, -7435396713335345236016321527808, -76580900503659523438784188252160], [-135739813391943282075316959313920, 308040288662649999977446763397120, 84358634288950188474075053031424, 81567216127050326200068574543872, 29047828961215233039329681997824, -8677439630229983737961559097344, -22164566292839911790892531318784, -12059949550308403765769557508096, 28953827894683483092076850053120], [-1389791770790788738554567791214592, -536546882211035147242508877037568, -197628021810860075978713167036416, -75056901534400638679095638491136, -1824789476882647712168681668608, 14358261562019473913729874132992, -22419781300898932793953293959168, -28021188851722773782882523545600, -42670224945029891394386146623488]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[-3478818273321410539552768, 6990097063395083597905920, 162862465697131816072249344, 81090216537939167244451840, -18094304650904519112617099264, 56177729956360563968545128448, -47963047478239623330811346944, -2118599868380844020866220032, 11284196527278486982502645760], [28204506938521625414336512, -12332423830110528478380032, -1318714291186486238362206208, 69151712742255003552045858816, -124775883205047885661105815552, 27832148618100465888500121600, 86912666317530698807989239808, -49007554158642221181709582336, 21100004394250695896635277312], [922386733218375147649499136, 750019158498061319017594880, 19503529025650591093525315584, 92387132855574423182833090560, -229207049724629376305335369728, -159381537285660114285376831488, -147287027736589063627556782080, 299324976324976751552480935936, -144848965398446512126256218112], [3970394219418293996368166912, 23196690445775141386212868096, 826887655282985673655314284544, -1209579525880122435637333721088, -360375752465847565899414896640, 634881575494230753707844173824, 601058357432346178018808430592, 113077423089097912868180852736, -1165836682094454348681266069504], [66112159971223727546143080448, 48561828035770855828634992640, -11015592258325707041345110016, 412165037930146281855540789248, -173753746631961088011465129984, -719241605487647723233132675072, -1044455526393017247941525504000, -1879265914308459756798261329920, -1492974090265901763794848186368], [256883976431845006151306444800, 523337708708777537971857391616, -1072222280557275200700284928000, -3463974684445473358474528161792, -2182530427245969401940270907392, -1838885657823061507613537599488, -827515917324183037956998561792, -953388064452448528662223912960, 1998881623894269084523946835968], [1848195985647002200062530945024, 5296878931122264081578604888064, -16397404289067473404081519722496, -1299994708468157345190329188352, 371833249924478191476181827584, 3942373049612149665025417543680, 2801065495430515373978276593664, 2070994446126672362023447166976, -6492701185567472197213437820928], [8751432588627790364706779168768, -27070549804562969265906519113728, -6608272128496961307812808359936, -2310934465979967106232730255360, -1014718831085352280584634761216, 590890064109384500906981064704, 605830845810630955916928745472, 131149802365343248277869428736, -1837688878525747704477312352256], [152590777565550034383513948520448, 41178240400230281740814821359616, 26784482205345379116789023113216, 10115780920813048411308335038464, 5420145847302085966746366246912, -311859762892251141319283441664, -536104396876228279623535820800, 2114483501477015731511060594688, 7924392789230449267756060639232]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, -18354197307462413975552, 8981812066700010689921024, 552687245513318948635934720, 1914851903048701097059287040, -6337401101219653762307588096, 4738086348061288779189583872, -15666161708845704459321344, -948881897770671301323653120], [0, 2523803534996666092355584, 128089519293363260405841920, 8162120495938087480318754816, -15654289429758117584947904512, 3402754006099521894858358784, 9244558004991593756298838016, -2280427378378820026502217728, -3362666052410692883644940288], [0, -70551916520275943773700096, 2548860234557720584467251200, -35957888468106019924135116800, 10408337816890642655394922496, 20776776753113518750079909888, 31864270787503578129991991296, -71700965840689610368548339712, 21612838574341075533536690176], [0, 1205539558470191607344791552, 34222532427740187915219632128, -137693967690950991237389221888, -105535629250234556392826470400, -77345958513257084470356344832, -59368325484922064207796502528, -15688239305400253055116509184, -72457444394684853892501471232], [0, 1440581269510159639494262784, 263954398122921083592905850880, -70579738974575033529390858240, -73881145962129008639873122304, -12395995940488951458460336128, 78185839807366218627132948480, 150514309685023090457958154240, 283009366637043939117769949184], [0, -150392582956291988181800189952, 312215974992132076864519798784, -343844013049356351198933811200, 284570855070472278021995757568, 498927554023527555243375067136, 469358168184930311225410060288, 391838534394832714987957387264, -618099301945642165638784876544], [0, -930968609968991219820701679616, 2586902900144579516064652591104, 1467952804338110079434651336704, 529284311841452008077518700544, -309958109161476098427914813440, -992070787629366740236399280128, -1372460616920217796580728635392, -913301200387004432364672647168], [0, -9663456387093714502636586139648, -2176291295134779728707442442240, -670241400248756166780591800320, -751424850781309911293294018560, -399192865972544886235226701824, 131222990883387285268594688000, 519497590346553448355197878272, 1385611619972723174931263651840]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, -1134108918730531276849152, -50630396195627469998391296, -15529115460043365240799232, 972395999325156924345810944, -1169915642035639841833615360, -14983905212208639389990912, 422572601095815185012097024], [0, 0, -356554614041418970169344, 821343538352101417222668288, 734318288941458504286208000, -1726715273439819641477136384, -1087322882703752762411188224, 66897810030625641405087744, 1090854500689968564159905792], [0, 0, 1663987585750402030632960, 2896457302947642309173313536, -3882494881305154050236350464, -262020897783593016150196224, -440179737799918433385578496, -97809853741264766557487104, -414820327364645256265990144], [0, 0, 192616808756956199863189504, -4037138193229728767916638208, -4675456992551072889978224640, 277718347940348998184861696, 4849427465986699106472427520, -6937130977531312276827537408, 11885849535954782063157051392], [0, 0, 12772137989782673805017088, -11579382646608326060838748160, -8566280884799311887609102336, -5181804149996489368355733504, -3005991021495614141645193216, 14329067511048334406645186560, 2407714282887704413271490560], [0, 0, -183018482131691688767812272128, 14263623660158601075863060480, 6042537432187154865022042112, 11135181381672571037661790208, 14132147858939123008079396864, 19665627537900488723833815040, 15639272815939489921341849600], [0, 0, -105794955858199573158615318528, -242111860657478300320172867584, -111067372392778679385176670208, -182127196406067024469065465856, -217037773234432476779110203392, -335199611822527764990473011200, -227041952339969980589339049984]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 101901931179433379286220800, 241158289383085880209571840, -52367287352029978512326656, -420503230642699331572858880, -232833355110639890071552], [0, 0, 0, -899648782780432935785857024, 1190642854493893737914040320, 559026639965216341292482560, 395225923251646821373575168, -47418232515307505729929216], [0, 0, 0, 2301058872966201174139076608, 1012853333700482915201187840, 791315567836404005082234880, 1040073205297738095481847808, -227082565615060690659180544], [0, 0, 0, 229998339772234941274783744, 1658240897068311545215188992, -3996612781914680583549616128, 1502967623039874515421102080, 2683644954136691593994829824], [0, 0, 0, -1054756620845219139568009216, 4204129532457587752906522624, -16034745344877228190873944064, 4168249515960300516845551616, -28721489183636963240531984384]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, -6641226716331271530741760, 40267908733055852359974912, 89219438680945457589387264], [0, 0, 0, 0, 127679620784246228873379840, 171789414895517266738151424, -68030591330436889668747264], [0, 0, 0, 0, -557278150185312672699908096, 337447016130171202539880448, -193783960567581929564536832]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 0, 77402770794877730007547904]])
def B9 : ℕ × ℕ × List Vec := (1, 0, [[0, -708965544285866197820375040, -7289595165000882236038316032, -169010698834872207090267455488, 1087603850870948825898334289920, -1750557729301758809172258848768, 2363180180685602964350787649536, -887872809932217394553480544256, 343502314724701290106911195136], [0, 12600606911198240289106952192, -203348721831641201340428845056, -3381203303716213973220409212928, -3050016264964790991903266963456, -12438981236773886724604596060160, -10860697927296564205630429069312, -7101482143113510129772772982784, 959804133979321453990299828224], [0, -327639016455639677595797159936, -2646523904245441744571023228928, 2693453298556922472976506421248, 19675470518378133022328284512256, -20399855550107238524674243559424, -8485613755211872242185246081024, 37874356074795534582165236875264, -8715804620865372844412836511744], [0, -42010724083251151411378913280000, 27827323297507944528161764540416, 50953326701679728951561398779904, -140315277475601232500445067345920, -52561604397731648227463294615552, 41740618241959004360112584261632, 79689380820493218646994257444864, 120795311495917329278713804619776], [0, -24374360373781082920226090123264, 73537881922723485283357502210048, -180285350534823023063686981877760, 120337446854251149128739122577408, 59349071869818103819571875020800, -45352437893357386206405208309760, 26399759248804975098408973893632, 214492715920619023091883734728704], [0, -280003168472555968079114180493312, 427611602259500511031056280846336, -733376963356279841267099862302720, -377857191698533992268886232268800, -53753550612327488772842058678272, 226610439045598537238021968756736, 173141909019229746360579117809664, -541373388147308540764336257236992], [0, -776566684070322305240127997214720, 1616302334717761810846038890643456, 936096766605720423148979876790272, 504094210856483451106468944674816, -5765565811113622539987459244032, -262296953059002588530333190193152, -319293072606761546811449943261184, -152960943061554437746647308959744], [0, -3872906867115560937575286807986176, -2056061738978017119885550866661376, -29142354537604276397597377167360, 406539118280134074457023498420224, 227365157217055358871129447989248, -136392013038707492150970526203904, -304077310789375631220554189504512, -42095019171357613140049259397120]])
def B10 : ℕ × ℕ × List Vec := (1, 1, [[0, -15385728387613772937691136, -725513836153989855998640128, -49170879783346245721915392000, 243743179918644180689595924480, -373662184156130812272557686784, 249009714278832004232573353984, -20051299814257974623053283328, -17582767112893125913617629184], [0, -28009364072316744132919820288, -208300341538266339011607920640, 196108669814621056709513183232, -1209778904425236196220362293248, 1662298817859380913340468428800, 3806783310557681373061977210880, 1603584134473319189347343269888, -553540064542460340621400866816], [0, 162195470154639703673845841920, 487354447602597321316847583232, -1253923521279217777671728529408, 7897275054949735799997044097024, 5371659243461323984416932888576, 54314169756154166396355346432, 239478641983067794953256042496, -697026134459447827075935764480], [0, 7679340947183160093359260827648, 4217764250972845720356224237568, -18626004825631328522416276111360, -228385134714686712901462392832, -5102232572640419260888386633728, -8281799616753642512379147190272, 29781135418374973650304172556288, 5921926946965847771135172673536], [0, -5057447362851572494739661914112, -5400003473750189502532545413120, 47141081847336030711332233805824, 10650341050731942516797086892032, -7905784709453193371806884429824, -11932860684553490756184651595776, 30996968538855578971157144010752, -20295999969948684719718754418688], [0, 2117739524558584915735424794624, -38273442409143225580770260156416, -49902059249864999448380480421888, -12048755308449716329210903003136, -4932735858771470736231854243840, -14371727320283897903147365957632, -8397047681764269528872581595136, -115026808512144167471865009274880], [0, -94622393573625178022707990626304, 122829949626666356750843524415488, -13543856424707847324858996228096, -8597274390650687798083468656640, -3643512175598533870174395695104, -1538212821446377252044188680192, 4537208913841634396913300144128, -35818412761310559881411206053888], [0, -294995473888009559152812319834112, -209453517641559884936814568407040, -57662819330963452759363758850048, 15055220837317068400149743534080, 1430092287843208172690015780864, -14604100240028377593747263717376, 48886390076905587129781544026112, 85894853410651921952576859275264]])
def B11 : ℕ × ℕ × List Vec := (1, 2, [[0, -139024568353510526025728, 27531420366541625629868032, 15827817589126847305068052480, -50605974474550396881765138432, 63553354102789876507197046784, -31623316994140808434121965568, -4393031685101646634584899584, 9813646324961335468546326528], [0, 1291683523112379112736423936, -22815911835499344452544102400, 217692555391852396019351289856, 263769258626682408470153527296, -154500836643308949390885912576, -614111257114248757074280316928, 64568166053756006640729980928, 59691581795012519665927716864], [0, 2188957537206654003249676288, -394803856328951017171018842112, 799413165225804475397306318848, -347922342775842346185363816448, -454634842805729864340777992192, 246605141068810289696118669312, -539537744035183063935444058112, 415012934138214208358097879040], [0, 3439170935243117671703642112, 325620664389999177844922515456, -484637380044278177509266161664, -1007296199402727510269610688512, -851059228491189516189355212800, -528577977963039803232820920320, -452820154919958707450788446208, -808098386313272580798572134400], [0, -1160395479771279738919345717248, -147427892019798262905556697088, 1833912558744001123630228439040, -1977939870948861557848259166208, -1296413051113665385492614479872, 605789422476929480359157956608, 5039456142725866093366910910464, -553469237603733193645914849280], [0, -14266425001290023329565109125120, 14127604120802306819539158958080, -3130015941922621586954981998592, -1496764573289539255703328260096, -2826944487648966771141035163648, -443893535174225715511791976448, -1512455403836011871154324111360, 13489920502642123163155038208000], [0, -12278870748493114157001229729792, 9423584457149513044487630225408, 14726224443229581206711376543744, 6483393071076035590736912056320, 5721556031661311119959850483712, 3763554326523625713903496855552, -6335083657069248248316187115520, -18105905194332116415803201421312], [0, -39971237098289487193323260084224, -39193148899995327988595790184448, -15704100648779748030107816558592, 876752451962710868193141850112, 2494839895431092588349566746624, -5287064942884433480557417988096, -3543568017326505901693796876288, -4821137854852187350021303173120]])
def B12 : ℕ × ℕ × List Vec := (1, 3, [[0, 634120297604741706285056, -3048512872246128786014208, -855456802250972000136724480, 490721387152397997227114496, 5964854565560028998148292608, -6933888517056936395071815680, -42143358617099029100625920, 1333607271127215761377984512], [0, 5654004643811013878087680, -147828992411175051346313216, -9876430927933076155419066368, 19618203578860262624809975808, -6841258873035421713956864000, -3914745782796408442425704448, 568185496488649220717281280, -3291626998628870564553424896], [0, 16022604336910365995565056, 2952257954604472138949722112, -16797497508834231073892204544, 1071094399825738394161381376, 43717773426809780192053035008, 27730715767922266020302028800, 33136883948919432659087654912, -61470961937180629826399109120], [0, -196326582545320696153636864, 13307424538318601814932455424, -72682494131028864437588066304, -79315633881264716533010006016, -75034965559630874955453825024, -63038060355343355747558752256, 104698053447195776499553665024, -6244763571717242909276241920], [0, 2829506695810445272114266112, 295123703032584090061744635904, -243873294535673056307347193856, -70388090334006976658494455808, 52099340667538772632501485568, 82916915872646789968714268672, -169115820386323749395041878016, 62882319806359156957925867520], [0, 270335631092913449545985163264, -315505953484728988345523240960, -334137538427175242225204330496, 162121036064920177325344030720, 328852840714346892377666355200, 487969761248273115867829501952, 509113912980584440306581110784, 807505035608366852617543876608], [0, 327211737569526057365416181760, 1784808445546851687668702511104, 1259849469915250746667307106304, 652263479150110666124894928896, -10137294819421014502424969216, -64374003207108210665201860608, 1115431994051749940128043237376, 317945220350696329214597005312], [0, -11252356568168363977498215579648, 451408185556646644560577953792, 12940601219675506280618786816, 716482142879283805532280848384, 690024634761689100743511900160, 990701380142660943272868839424, 1675772360692734571636651458560, 1868711685804148430679155146752]])
def B13 : ℕ × ℕ × List Vec := (1, 4, [[0, -10286761662688549404672, -198624367322468525801472, 37946803382708244953694208, 83644158030693002159063040, 359360738965263773159391232, -876913314744288088854364160, -11610554269793489717821440, 328256376610853601599815680], [0, -19855401655032172511232, -1197469873682557591093248, -556131814666523086143094784, -281393190877485188683661312, 1146764875130579700609449984, 212638091156689311913476096, -12609017771538874412040192, -551835172382653483531108352], [0, -219659284390025954852864, 1549307585292283720761344, 1480740978776884577434599424, -2462178793003793690153451520, 318929948741909890138636288, 136873533662885041024270336, 103661575168452909837844480, 476385813905233602114748416], [0, 396077527073050998079488, -13356008072215129166446592, -2944050340052292243459932160, -2755327637805909508022599680, -3211946680586244242337169408, -3199536518811834590743756800, 7781188991756425091824484352, -3713387158554706858970447872], [0, 8280812236191195314782208, 359358889677338391246536704, -11373085667910615935567790080, -8181723026697498304463241216, -6580879514888209769378611200, -3503629662430772863524929536, -10947600127685725487156428800, 857316358056111124095434752], [0, 217520900402201172354531328, 102838815834561938022465536000, -5609092433954089710217330688, -27118099887885621179449344, 2409999570848643711150063616, 5232136212765953406621712384, 7063779474909048840558477312, 12306323033817310192616865792], [0, -12234062568570872384150568960, 31961105177251159480400347136, 83500906160305327317356380160, 10711585431990811727417573376, -21415568842321184794628587520, -61675989558759008172255477760, -73337749877515776988037513216, -156275426731239809375428149248], [0, -1384515571532565534902881091584, -9959479891274041361443061760, -34105991756920721068586434560, -4479536479183065919225069568, 8417894231571684379320123392, 24798755398711735525755060224, 29350290513563209502478565376, 63105404089296756897040302080]])
def B14 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 45074596856248032821248, 28818340370797406061592576, 30028393915753950882037760, 100951056627358925712261120, -141176759217942153945677824, 280733538904722521456640, -19249905061648943781249024], [0, 0, 3959539618792921890816, 66762862031106207008161792, 121518956964630814099767296, -190517381814773024754237440, -109272932632345752230690816, 3704167980394950342737920, 91840533566315806628773888], [0, 0, -306911501390780609593344, 186039096628204582700318720, -357425293925354420377223168, -55188673523568504354111488, -92826505482917999359819776, 8084021294205190793068544, 112430498231754949211979776], [0, 0, -1689799072009559950229504, 996847247757439642653163520, 315692895407606582229336064, 214616973378639577351192576, 445539956793664181859516416, -178447560282203678744510464, -159845746692546860886786048], [0, 0, 3882279873142115683794944, -284575330588461425982701568, 2937929503519917912096768, 216032133035552838894223360, -5726663945423165889445888, -1987989741315802446056914944, 724494799890918507882217472], [0, 0, -46575024518612285934010368, 61113387621256906097557504, -449067517712403263171592192, -1159811773215760170564452352, -573997804890460626882658304, -1043896190984114822826688512, -2497041927310692251217166336], [0, 0, 27552434623057795315874660352, 55621878770108042735255552, -69658514280562791372816384, -165663261137187895481729024, -63623331507431819605704704, -104943306566093583650127872, -364578151192239191525163008]])
def B15 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 973291891348133747097600, -1653492239281291222056960, -9616517305801873758879744, -32002535049103138384510976, -172699648837494799073280], [0, 0, 0, 5219683385492243010813952, 1581229524611563264147456, 41536756999801096261074944, -12406101085194292004126720, 309595610465858769387520], [0, 0, 0, -2369527966655543232167936, -91905490685943546145406976, 4765410076033658967293952, 3244443313905171534184448, 9924205347987288752128], [0, 0, 0, 374936578476297926851166208, -10867971018659804685008896, -39408041418872766595072000, 23915764886606131515883520, -20290454578697495562420224], [0, 0, 0, -39650192786687640408686592, 1469965202717495816880128, 10443203776827903283560448, -350167749765316032331776, -754157765948256378962313216]])
def B16 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 924019008504327607156736, 9217006432631991117545472, 10664131622935307587944448], [0, 0, 0, 0, 1068296780708611018981376, -16554035560380597803155456, 14215083897494346854825984], [0, 0, 0, 0, -56813276408056357247254528, 321893677988008918253568, 4644508618900787246923776]])
def B17 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 0, 15244979344008844719161344]])
def B18 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 6195298836603897472148832256, -150098446276009448026568392704, 66786924756277347384310104064, 640787456790437010083149774848, -807069849850571137171081658368, 220396812004890483089211392000, 64273825822438098034619318272], [0, 0, 13430813765386519588479434752, 52943920143817657157437882368, -691589838445005472121772572672, 1003105396539052646344119287808, 426728724993501153475155722240, -1311522122064688186903408672768, 695937682592781471626062462976], [0, 0, -1865066058071137892358019874816, -644858279784946786733282820096, 3870037587040073122079846694912, -4778338066727912076006301630464, -5161201431232953261849225199616, -6869209721001210172501793964032, 1037676885485370287359845728256], [0, 0, -3663828719587814108382009229312, -19603074717410730916347440529408, 58249215092141821957571495329792, 19496926666818761881557173010432, 27312608416913450906902669033472, 5275094587390564796411112587264, 24538825575660713101065193521152], [0, 0, 92305169479283235964591468969984, -127879905167907831909211642527744, -26664077013982023904009505472512, -24921962717470009887832877826048, -595330716357705580990450106368, -10647613596441605340262645628928, -2329311338833568143372667846656], [0, 0, -31414234718899781800126561910784, -7863262226046228339001835651072, -53254812642833234529729671856128, -62782922204467186006556181266432, -21258817156059665191395987030016, 65337065946014308105142501638144, 174941506731552896416247372054528], [0, 0, -339826475205107596846611503775744, -229805637303335138556448392347648, -85969898386611423529669880709120, 15769552096235917070556920283136, 41032604973413845027817670049792, 9922377085865562375710169890816, -90582604251402547479172287037440]])
def B19 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, -8134669639519983980511232, -16864624711115027528829370368, 77795343216699144297181609984, -117779995100790512384858914816, 107184679960473179476681818112, -36854324076905037659683946496, 16820079127979442596025991168], [0, 0, 684568177792373195592957952, 63363396894049898692450713600, -157485289695622726380263833600, 48971427356100205520015589376, 168382458564990938859312250880, -47304162282882205820179709952, -41813165000401760509640048640], [0, 0, 332841208224725829844444643328, -1229030328438751004768849625088, -66229827516864505755897692160, 690558749703126393932832833536, 114231571973293658981326127104, -1059642754118053639149343211520, 860023223782560928934685310976], [0, 0, -1181767328574561998574305935360, 982367647835009625827544399872, -2794791745607323498554650001408, -3887233909881713142242419408896, -3732802720097256301739313725440, -5437949658793507829748252803072, -1437071331023681234569003008000], [0, 0, -8935975751805187579763260129280, 5983693231305844626908526936064, 8706434401875109725609928949760, 7749777804402606199912332787712, 1079417779936062036913237786624, -7091845473637836768985596559360, -2424092746274888945261839646720], [0, 0, -20682956518383214918118242516992, -20918173667935535372010723999744, -4547332840552542223485185818624, -1619152539477571400106420207616, 2488318258306061815346054037504, 6127878817440247238426754023424, -13719235162002995362906440204288], [0, 0, -25510669994694627052003707060224, 7717195858076805463181535215616, -10511107910822654352059845836800, -5816302572896447295684069031936, -290301118239543665262480850944, 7651680521391651148841518891008, 34228411876314460622470485377024]])
def B20 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -3688624918886004700479488, -1308312623516275692147834880, 469158872233734553206784000, 5573012234797236573981114368, -6055892051855414853434867712, -196236345287223098589839360, 1658204741999605922568077312], [0, 0, 11444932720251101524262912, 10863392615195862573978222592, -19671889093999820265159131136, 6302339622500451204760338432, 1434295022254974496875216896, 587510539972981053225697280, -1736692577125114846119985152], [0, 0, -1186143152186262257800314880, 67125526553769466152915828736, 37368898774591632191740968960, -5069420322821575056797204480, -29767149460021244939735138304, -13180685648854411375970091008, -50847993420748770304034078720], [0, 0, -46422945462574593455257812992, 29159270450830112611675144192, -45203053843416170980450500608, -132038127789303826356446953472, -100558531780831210388018167808, -89573892099446214823392575488, 101607750441242239291441020928], [0, 0, -122497163117668015486183407616, 95660555344172886522243055616, 30308099030367045999868772352, -61563968832518334871777574912, -58595638094007517146041548800, 350446856872839012213676048384, 101013494393878028512558841856], [0, 0, -751980039313110607410164137984, 845387344224906222595538419712, 669870181036004894040622366720, 794362143368592301737556049920, 935092156198028931035721367552, -587574948102782055373290340352, 1151549761665358962706601738240], [0, 0, -6839820842062324240952569364480, -2139468314516091050415058059264, -810141517348910874560103972864, 406380553243696335794716278784, -38758149777772675101511122944, -785694269952414106902792765440, -3074348098148490166696018968576]])
def B21 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 347993843036693324627968, 129592703925043692704890880, 207971769740515161042583552, 144232234529386676701102080, -811140145582647959344906240, -1580498763609236284899328, 418053100217784849297047552], [0, 0, -875655942978210474491904, 613270663315992658915098624, 87165140464460075175510016, -1422744702717797301301018624, 94991219253438623701270528, 801827315580857099485184, 441702546750175352432099328], [0, 0, -80116798498242209775616, 1313320051872916680673853440, -2252162070190021744380608512, 645850234665023206290620416, 97749625998855212208488448, 29866987457534316024692736, 680231508039876951538663424], [0, 0, -28842582977312986125828096, -3019617754444046694759792640, -145228353807680418548285440, 321338334508378738023989248, 2026446640501356718656061440, -1604339769800719530207477760, 4823270257558857089852375040], [0, 0, 57792643586514544756785152, -4009532941227742534010142720, -2457135223399430011037417472, -1654084713933009453232160768, -1095701244531567719142653952, 8889357174411962651978498048, 943553701558992315751596032], [0, 0, -735062347452929035839995904, 10334938504609930863875981312, 10413967585940930494870847488, 7469378643847212834383462400, 8611987289093397191430504448, 9382302469998349648744415232, 5784298860283761097302867968], [0, 0, -135727962024732950562208743424, -2227676888023589901373014016, -2383933799316992666225344512, -1680194399405335626593075200, -2171443063422280828941500416, -1186642139819847099728527360, -1648517468961678477710327808]])
def B22 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 46699312488516463624192, 12540889212727213592412160, 19351910853364070431588352, 56392204849054597775360000, -108643701186317779581534208, 445413722997973294514176, 12699903811098540014305280], [0, 0, 8142189147262045650944, 22156598048188001853374464, 24146045397377716542504960, -120795576792360467042402304, -42942835501113382600179712, 1500635107555604124663808, 110288707752648295478984704], [0, 0, -5376370772651727126528, -13383841035359277553811456, -179829612376439771671560192, 91952941350613872428449792, 32316250954142462171414528, 1534319300310015018008576, 155334778571556949139128320], [0, 0, -523361650406669366067200, 634272398005162020236689408, -191951182233736234215145472, -47975869700673531543552000, -2133206781465613391888384, -13046721324973664092815360, -138597623437505223037288448], [0, 0, -2140012830290901259517952, 230340263885357775398633472, 464770948641145419529715712, 309711886349005374714019840, 306041695649064603734769664, -146869122990241164487032832, 312349307247749044702806016], [0, 0, -5105394535224664649629696, 111810606029835757175177216, 170828762061229117270917120, 118343216977351527700103168, 122051974026630047299796992, 1428004298733108180742569984, 97848108866144141372817408], [0, 0, 22372835858263943203457597440, 40233576085596132358488064, 41078359158035501973241856, 27974091414632137693855744, 39447521656977632677330944, 64424484445022918497271808, 26394128624039022695546880]])
def B23 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 815537361188448763904, -247426219460263147470848, -765449019595339287494656, -3468973425683718995968000, -16687582042132280340643840, 14663888368921011552256, -1857415859465560902336512], [0, 0, -3916264518091052941312, -2185357429482362094223360, -785331559838874819624960, -27013299761652574697029632, 5353819404883537355079680, -48463185850154453303296, 2965006772315785757982720], [0, 0, 10877052616810008936448, -1651451021827964546318336, -52369438929772385677606912, 3247969310108536755191808, 171909813501995218108416, -190742574446484505231360, 14189650280066757093752832], [0, 0, -30663325716771531390976, -53794649783087479207755776, -25271403023559897496158208, -3080779259149452394364928, 13614256193988659622445056, 1591708205232418801582080, -98967811514621474507849728], [0, 0, -28412725330624886341632, 153827308430454246183272448, -26204618022820343015538688, -17730246507011243344134144, 10946365248931832897994752, -7240894356167864229036032, -74981284627100476830121984], [0, 0, -211657080150549382299648, 13399818929274362607435776, -2086632681490978135080960, -1621922635817483914706944, 683816753167204159062016, 313433915451150482874040320, -1565136799682417475452928], [0, 0, 6143171925032306426572177408, 282745001905102667120640, 642146471602731593236480, -1021548622000367480078336, 708003763873618556092416, 4123631080678344712257536, -2025491534893515290968064]])
def B24 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, -102656324238007555063808, -385105407470218820714496, -833905944374635449548800, -4075773138741311878201344, -2768307930284124798976], [0, 0, 0, 24055579991342307082240, 46037992435519097667584, -5827802863968727922114560, 1187423693573894545866752, -10504944707946902716416], [0, 0, 0, -4793361598481590030172160, 16528959320779185421549568, -175635119530648834932736, -1405144172019404901449728, 68385004242410185687040], [0, 0, 0, -36409148268842794600103936, -10398749678786264428445696, 148127059126350189166592, 1869163053126125071892480, 157303005813707536072704], [0, 0, 0, -494120396078237884612608, 262878566622592359202816, 179024007220177930289152, 17108019983305519661056, -97362350150838127597453312]])
def B25 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, -309991539868018373820416, 1983172105084084085063680, -1487056478903060697972736], [0, 0, 0, 0, -488975793158216633810944, -2239337597511974481035264, -2884499384540243196641280], [0, 0, 0, 0, -6969855922247299057582080, -128635754977094495371264, 1281383428297398683697152]])
def B26 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 0, 2311218944983592918319104]])
def B27 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -21797573692441521740188745728, 30890377498468463261094248448, 83158351046053545130059628544, -133909522658144424539969290240, 19009555700895279442160517120, 24762247041111853633214873600], [0, 0, 0, 200546408224519933811941703680, -1047384155547069957291452137472, 1297355148484465343940358307840, 517893991605146706227866107904, -602206072802442420483187015680, 389229994573415923784133640192], [0, 0, 0, -1169085163812686156993503690752, 5529271760299375529136169680896, 4676279786841015361077138948096, 4844467553844882970868562526208, 3939055002469310393366410690560, -456968863658165728478121426944], [0, 0, 0, 2671410827227424869365950971904, -9770210867721625925067988795392, 679947165249233085623644979200, -1252918469527120755701021933568, 14578527135688618101817412157440, -5710973899895888003392218333184], [0, 0, 0, -391827019410469322041233244160, -2428066315827206567712390119424, -7663769040481342656830857281536, 3009790045932721030007405674496, 12739288831159605609885866131456, 34917700693801582550061724729344], [0, 0, 0, -93856474544207985257549733560320, -22705761614135440251528591441920, -4594297751384846155981160185856, 6482645886615676756791757111296, 969475789520189763375947841536, -4552936375902612830763826020352]])
def B28 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 2007951151206044085438644224, -695450983943573351753056256, -7477650934091446058649387008, 8158693441122050533931089920, 315954785300759890888753152, -2013250138552191100590751744], [0, 0, 0, 5487193519645896410518257664, -26246625877292166553754664960, 18273716089415631265836564480, 10429729282196782940883517440, 1943809849956595819496865792, -10761748638721358078356226048], [0, 0, 0, -10724912290009597804011323392, -1760537231022494225881104384, 22977749607264313775044427776, 42567789553463007398548471808, -85440775015831702268398272512, 63664120920023413307249524736], [0, 0, 0, 24395599712298163352897585152, -192479894024264067348042874880, -182963241550140409345195638784, -195746997606613620130108669952, -184439666453162560654346813440, -51823457211129566037060616192], [0, 0, 0, -892211695418718656627797393408, -1135239201037148134775422189568, -535861632639885514316347080704, -19777584357190554508333154304, 1170784147572327583949342638080, 1596188919080347652729992118272], [0, 0, 0, -9417872295933319643822087471104, 83952100400404689073882529792, -100571704601565965119570051072, 1244944685601011616951375495168, -1369544213032505341308246687744, -4218335234500241852715098963968]])
def B29 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -105432814928208072802304000, -180683269881950965417902080, -217979135821698002831015936, 1103879674530399191732060160, -1482605171068414766088192, -415891281244777639802044416], [0, 0, 0, 231336789374911529059614720, 933324038792990856899985408, -1812508041193237918066409472, 117456230515895874323742720, 29538827405925077850521600, 797506883296181551879946240], [0, 0, 0, 4914630276976271222951116800, -3611270056190837992395374592, -1657993847315882258362007552, -782528989694942980077518848, 979743017833215727132213248, -888524456756243494919471104], [0, 0, 0, -1372963863694228615537360896, 2947268278490218078624808960, -951322354721935002978746368, -1823857682986069310679547904, 9868395323385565928268759040, -5309917901799197522415058944], [0, 0, 0, 10952727662491673502853103616, 11242171965948562279772454912, 6479788386367904281459163136, 3393210612326104911017148416, -1682075249773337372256108544, -2044567730280806899320356864], [0, 0, 0, 50206076357209493921607974912, -82544093256663505782022602752, 184616100822178721523709247488, 201343015245934661041481842688, 333942527607923079665214816256, 459595756021884778573079773184]])
def B30 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -17611047386374524511453184, -7980613389303341333348352, -42715229132631485188145152, 126858301286846240483442688, -650370135214611371130880, -48749742584963560430895104], [0, 0, 0, -384786049067003385217024, 5552753198341794627059712, -141953931577774131034193920, -2594077232832481729708032, 1419089683973773771931648, 116842743278142039114383360], [0, 0, 0, -9332333412323313108123648, -336644986750994367352143872, 103954122744225622990520320, 67775386112690439262830592, -3644306771701196816121856, 143812082079008196780883968], [0, 0, 0, -244245464052446004961607680, 407143420182055688150712320, 412715140916862665558589440, 318324163053202003279740928, -14470191320590186966941696, 488503419733139379852410880], [0, 0, 0, -311285825769633959307640832, -37029977062468073155461120, -15519648114437322782539776, -57622432526387668943110144, 1310040017229032022568075264, -35310506965303467010162688], [0, 0, 0, -1735098195688180660435943424, -206231120355440902442844160, -209818588392321286808797184, -424714218831886726100680704, -446151222828847736733827072, -254835487930495119900278784]])
def B31 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -336843099010902286925824, -584131535945784077844480, -3156290385927554117664768, -14675896471194360875057152, -29257204981829998739456, -1348763763565241231736832], [0, 0, 0, 728704713065416800337920, 1678012210911199587467264, 22765924026893207114612736, -4844311230158771513720832, 48477409648571662204928, -1474175401145968531341312], [0, 0, 0, -1448286502992529495949312, 36353696519565437730553856, -4456042907720272144498688, 3054266650218257241341952, -13828157273068462407680, -38188026587459702315024384], [0, 0, 0, -11423794268867572902395904, 63749935139742897017978880, -1980416814765642895851520, -7432973403333553861689344, -57929510284898074624000, 60757631912015626604904448], [0, 0, 0, -158913991514351276092555264, -17365926567263474592776192, 6453328594951146213212160, 3921079828365985261289472, 18091172688253421298384896, -10950895499875452490612736], [0, 0, 0, -24998184273276076147343360, -2832009013778289772199936, 1575090340628854428663808, 957614870642681045843968, -224147301654295869667672064, -1773953362809323536777216]])
def B32 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 103396400052587894669312, 132214049395969391329280, 693601929475954632032256, 2715003970613794427633664, 5271037571703043522560, 113824594553057165967360], [0, 0, 0, -335146815861286462554112, 144612781825669233377280, 4849118929597295983853568, -1264915972411559837171712, 13027636678113588412416, 758694601192180511932416], [0, 0, 0, -837077567193398923755520, 10354782982910382606123008, 625372368024954845790208, -342441623251842183987200, 48645497357857525334016, -6912236422883740802351104], [0, 0, 0, 2608895417209591250812928, -9390970436599453086384128, 2738437036188299069227008, 250902782651544979374080, 287019204967714751774720, -14146611491075635151896576], [0, 0, 0, -33478421859904362855268352, -4722597512780125302685696, -1166254534799012227186688, 1936507757652855765336064, 651100099644936505262080, -3217229013583188054769664], [0, 0, 0, -855697690267684798726144, -418737750997466733346816, 258584219256580890165248, 122701309753734134235136, -51220553812025513697345536, -866811948584441263161344]])
def B33 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, -26532694372443052048384, 28579073593310355390464, 274333026929593083232256, -861318053378099872006144, 1421822340392950956032], [0, 0, 0, 35959791876716896452608, 108232658064764494151680, -1183986600909714778750976, -374615813291785626583040, 2944158294306797912064], [0, 0, 0, 170010208064653930528768, 2976444695653524701184000, 224976371817625392513024, 165168791531872004866048, -6182333613908186628096], [0, 0, 0, 9774419103072239113732096, -569514256120606055464960, 314712433500179709034496, -219443011395607064477696, 191038404168776788475904], [0, 0, 0, -298483706007905200242688, 45214583625901880115200, 19966922538054374653952, 42513319587723576606720, 15422556594481080150523904]])
def B34 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, -6224210563063444668416, -144638239793759289081856, 275762619248531243794432], [0, 0, 0, 0, -86550625960542135648256, 433192414348755964264448, 225257067663279316271104], [0, 0, 0, 0, -1228843936887886181302272, -181574693793606899073024, -122972531977474667446272]])
def B35 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 0, 259235723788086010707968]])
def B36 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -16215876633670406670450163712, 40186399370972287991422124032, -22852105266242445698333147136, -4857469692343973876512849920, 10449718517948853315214245888], [0, 0, 0, 0, 224759297370967161168799465472, -1258892596195877796431527936, -126795160950955679806675484672, -191046372447269891223117103104, -12467219092893138598758449152], [0, 0, 0, 0, 394332120860874162113127383040, 153337033975431301080501190656, -56381930905014297049037799424, 491997940399428014775472226304, 127639514941576499221271412736], [0, 0, 0, 0, -673201832189657898935325294592, -1366575042209267337607633698816, -2412259783425683875648520585216, 861334938335459095607985045504, -664145505378758925620615315456], [0, 0, 0, 0, -624022407814384523729652678656, -2816879834981913528190004887552, -700682538965254457067749507072, -770898100007229840857929613312, 7973851372973689034050822471680]])
def B37 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 268148693348490737057005568, 1262626371026172887947018240, -1972574773180762882102525952, -18227677731068041272229888, 987855787306322763284742144], [0, 0, 0, 0, -3863985857309355252616527872, 4752495741473218150002589696, 1851728273213132968751529984, -196906011498260404375650304, -1331591483612295769658228736], [0, 0, 0, 0, -11363373158382727078604701696, -5434276690875440397952221184, -4085019696657857079712677888, 36223978020466589280730349568, 2541673541814036636119334912], [0, 0, 0, 0, -705865965402521142514310709248, -418273487983581162136175378432, -191326143849784928837212045312, -329475999026015630010278215680, 338095367445624784781473480704], [0, 0, 0, 0, -144064127637097654380606259200, -148645425681940698908510388224, -544639005634550876921588088832, -68589210407974454443116593152, -859717738113586211620558733312]])
def B38 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 33624289212209307391623168, 41829921228429407933169664, -227045909145669316569464832, 3533998249683931749154816, 141799354865096294284656640], [0, 0, 0, 0, -11756272598942686845599744, -218939461766874145434370048, 81074192010357726651613184, -1667532866619909018222592, 197229200848682239955828736], [0, 0, 0, 0, 409358653920566120978317312, -576864669044742744289837056, -340653282110327088006299648, 107492265577775843690676224, -475023329887674070309273600], [0, 0, 0, 0, -1146383561424625357870333952, -326397213442648265031942144, -393889731012463525915262976, 185120917832051815251705856, -267178697474052211550978048], [0, 0, 0, 0, -198665873670212914830639104, -280036801946245332627095552, -268524172870680216833359872, -2633940810031757701169545216, -234592439555739132685713408]])
def B39 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -902343838325245516709888, -926043364366325699837952, -20112200642719793671045120, -50898635708636000681984, -2774660377796123998289920], [0, 0, 0, 0, -2538011340214569466331136, -36342173243078539571363840, 486086503357027052421120, -57198216331227392114688, 9432227997422815945949184], [0, 0, 0, 0, -9757554708671941534810112, 16756070360872348710600704, -8943037805276536082792448, 354133489346386237325312, 62398255572868274835161088], [0, 0, 0, 0, 151983083893704512658997248, -4628268035638123015700480, -9864521781110132069892096, 2071282232391334730137600, 23583712807440648859811840], [0, 0, 0, 0, -3699160814183281026138112, -743025471060138461757440, -253189581334712212783104, 292172634555826519219896320, -2073406929798498399289344]])
def B40 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -101752879614650832912384, -468570959445344676478976, -2990580008871587552952320, -7915423280702344396800, -227712057101894371246080], [0, 0, 0, 0, 317493858403499410194432, -5621893002382045385588736, 934001909584596454866944, -13476278171037379592192, -839441210824322529099776], [0, 0, 0, 0, -10567270109555182197014528, -2716422061506451879231488, -272334391423610113753088, -232531077004055000645632, 13896343758976892329263104], [0, 0, 0, 0, -19366990375701901016563712, 1317660242494611141951488, 1550209197307460029775872, 445871598976586961911808, -14431928739954919122927616], [0, 0, 0, 0, -332583906069039070314496, 276139909966849841823744, 172768314626660877991936, -48414625940391138733064192, -1005677898248921173458944]])
def B41 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -33807083627525697437696, -86016251603898815479808, 779358199227829677195264, -1376085794476555239424, -123371916588062408179712], [0, 0, 0, 0, 161033169327921230249984, -1285416175287977300197376, -158202669936208609542144, 4133997511891583762432, -147356204438752700923904], [0, 0, 0, 0, 624251326969625477906432, 494734818874109600989184, -421758696623812477190144, 9310466099879211958272, -3180409874741765414584320], [0, 0, 0, 0, -3586017004116801400864768, -329737079787637681684480, -305059181197226760208384, 11149165361278281056256, -714669872984189495672832], [0, 0, 0, 0, -19819215168165040357376, -27811142122550797008896, -27262636343067343323136, -10141019274362129345413120, -34288245297110570762240]])
def B42 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 14269258928099174645760, 68460736776935821017088, -180768760061779249201152, -13079586422563246080], [0, 0, 0, 0, 10363021932478903353344, -253084602650657518780416, -95030240198371248701440, 991461218432176357376], [0, 0, 0, 0, -918480448629597634822144, -9090543164617302999040, -75944470060647705477120, 539907557085948215296], [0, 0, 0, 0, -1361781159376718921728, -10502520286439412858880, -3865253268260214276096, -3037163628824453940510720]])
def B43 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, -686544300889611698176, 3868243094216420884480, 57230221092756238893056], [0, 0, 0, 0, 5261356855278215102464, 87338156607237317984256, -5840149840621613350912], [0, 0, 0, 0, -375786395309730028322816, 22235888310289550016512, -6010947064038740197376]])
def B44 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 0, 60552938708531427672064]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -2314062116162564696601264128, 4927813678121019263636471808, 197391146526082154364928000, -1868259814177827171155836928], [0, 0, 0, 0, 0, 11467567204043718213819695104, 15812062812128797826628976640, -134663730149462999833914638336, 13274817718393097633098891264], [0, 0, 0, 0, 0, -585274016216246812358853263360, 118408696725674374969237176320, 67010883234190027568579608576, 1044332144864731946878786076672], [0, 0, 0, 0, 0, -1269624908402923113606008537088, -814036421873182989378293596160, -263079576352205423810000715776, -602356525889730886785480785920]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -94568714049720053550546944, 507911302859580252423716864, -6622887618874177486848000, -342564972907804752695263232], [0, 0, 0, 0, 0, -1640733365025036139581407232, -31981110600281570668445696, 17962568664187247437807616, 405177189089756908538036224], [0, 0, 0, 0, 0, 25779635955829886207131648, 203474333818812023183507456, -6964798594568988582668664832, 429220898153182571444305920], [0, 0, 0, 0, 0, -45191821363650695030517006336, -138966606568258954217000009728, -16136847022894693330477645824, -193254157533483617897284632576]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, 16955956691736316642066432, 49368315460690120114438144, 273585095635982889254912, 1066344439117748591656960], [0, 0, 0, 0, 0, 110863871215333222566068224, -36809189393093360959356928, -1893162874414487964745728, -58215133658136614595985408], [0, 0, 0, 0, 0, 112844541759729269636857856, -44040317399365933139492864, 8198292328585917221568512, 242479052084871217727668224], [0, 0, 0, 0, 0, -1357779100712658538594304, -2858597202293051942240256, 690545460769225981237919744, -23234869456959398297468928]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 546878189526434464137216, 5837332498561926040649728, 1378336039626887397376, 858473237789125350785024], [0, 0, 0, 0, 0, 18292903446513017669287936, -1362181828613554147688448, 287541307610536349794304, -2391312738797255208730624], [0, 0, 0, 0, 0, 4900813065623612650684416, -6470544898478658191097856, -2463827524135500652740608, 40879515726558132736884736], [0, 0, 0, 0, 0, -803785028863651632644096, -781884720962576633036800, 94640744989760867490856960, 5676643870775771249246208]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -244697097336480036028416, 1087294757444278846226432, -3952283922133387051008, -42491234328837074452480], [0, 0, 0, 0, 0, 2311972875513526011035648, 542755405499679167741952, 7932766874963942572032, 573546592690823906721792], [0, 0, 0, 0, 0, -832256442831425494843392, -54225770028517296177152, -11939625752567232856064, 3406315006074507860377600], [0, 0, 0, 0, 0, -67147034945736050475008, 38642260821105788846080, 14414528526077549344718848, 34734289015586829631488]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 50239216663770148372480, -205898007951166337449984, 310457626570924097536, 18798449402551384145920], [0, 0, 0, 0, 0, 384674952310401590624256, 91414073799800753487872, -2322609317057792835584, -26761330023503371436032], [0, 0, 0, 0, 0, 57707034808668217409536, 130457428068048780132352, 6542499905419152982016, 1274559228519297845297152], [0, 0, 0, 0, 0, -14463789508211681263616, -6348466178036845248512, -2827658575632839108198400, 15819447607341644513280]])
def B51 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 5365982173817614630912, 44910135302352986439680, 42554149532935618560], [0, 0, 0, 0, 0, 81180429142633471803392, -9699489917355144773632, -172276736521384067072], [0, 0, 0, 0, 0, 1788303643073317437440, -1069189653583482454016, 902883666056648838873088]])
def B52 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -4595063134480496066560, -17585316055273141436416], [0, 0, 0, 0, 0, -37008691619304931590144, 9670413314194138988544]])
def B53 : ℕ × ℕ × List Vec := (5, 8, [[0, 0, 0, 0, 0, 25183897025974215114752]])
def B54 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -161081865164026333121759674368, 116148794855887052228228284416], [0, 0, 0, 0, 0, 0, 202661512171215707285693136896, 281062704249374474652266528768]])
def B55 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -226269766890938627396730880, 527567392113086257168384], [0, 0, 0, 0, 0, 0, 6428845133134661825855488, 2757284304145381822698618880]])
def B56 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -25725005459414872752128000, -235068101652451841540096], [0, 0, 0, 0, 0, 0, -2963270216516864269352960, 324289607827454543737651200]])
def B57 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -6844258792868341616738304, 78850339591058674941952], [0, 0, 0, 0, 0, 0, 551412181591481494011904, 47862922238830405142708224]])
def B58 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -661414689895392215040000, 3796728040141718290432], [0, 0, 0, 0, 0, 0, 39451706404944021028864, 6872743552286698894262272]])
def B59 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -78880382744165231886336, -101444991954059231232], [0, 0, 0, 0, 0, 0, -1740295657864747548672, 1353198269684392711421952]])
def B60 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, -21268766156640162414592, -14023447842389633024], [0, 0, 0, 0, 0, 0, -301812987947703074816, 457746906170451891847168]])
def B61 : ℕ × ℕ × List Vec := (6, 7, [[0, 0, 0, 0, 0, 0, 12855239602496700678144]])
def data : Cert := ⟨⟨8281390635439184356298615004972523999359251179635835972722132147368751, [], [(110538620121190192792706981203362287880369775511942714172624601088, ⟨6, (fun i => if i = 6 then 1 else 0), 15⟩)]⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61],
  [], (fun a => Int.ofNat ((1759709654515260852343501775163871037423525676564663443653745271802084963893670922556466672958056986006187202910730042187253522406848313746321567921488382540721581514497603962882178111488044792081628638385981866424374352737242210668769609163593200176882806699057205236913586190038530130210754960222531142541493229847894142517290207812487493056255009537993177987622290559489816109557114399380248387840752995966238061785675595435873968465579368510005598516243473811568413245482485251717306363602316763292568277311290469669057070147212149659500748456129460438688354808517430027113338412891463265485764819315315375712547670115324735242637072640722012939369464019319766313084176469514104650418881896340717942300267654769353015178809089724198690859203205715023297976369394676582586142233213515034695237620684926381329645583475871619160864286631779855941974791315008299983126660319369035426398226982273818573269764288261976328444909316848251080604375736109732259168256 >>> (228 * (a))) % 431359146674410236714672241392314090778194310760649159697657763987456) - 215679573337205118357336120696157045389097155380324579848828881993728), [(2, ![0, 1, 2, 1], ![0, 5, 8, 0], 110, [((2 : Fin 4), false, 31), ((2 : Fin 4), false, 7)], 11713833976360697873688423507614982620861849237951149329020010627072), (2, ![0, 1, 2, 2], ![0, 8, 5, 0], 110, [((1 : Fin 4), false, 31), ((1 : Fin 4), false, 7)], 11713833976360697873688423507614982620861849237951149329020010627072), (1, ![0, 1, 2, 3], ![0, 1, 8, 4], 3, [], 10215219691089524008311405010903203256412399448209709408258495610880), (1, ![0, 1, 2, 3], ![1, 2, 7, 3], 48, [((1 : Fin 4), false, 41), ((3 : Fin 4), false, 11)], 7802731826202632740396336714058702508181389540167910402652339437568), (0, ![0, 1, 2, 3], ![0, 2, 8, 3], 17, [((1 : Fin 4), false, 16), ((2 : Fin 4), false, 7)], 8516591974068602282628701056154586085590689410048786586434407497728), (1, ![0, 1, 2, 3], ![0, 2, 7, 4], 12, [], 7359156155982383441133543545869081044721151395098587540509700390912), (0, ![0, 1, 2, 3], ![0, 3, 8, 2], 195, [((1 : Fin 4), true, 46), ((3 : Fin 4), false, 16), ((2 : Fin 4), false, 7)], 7437746115613201205070451437572525664833814842141600853562681720832), (1, ![0, 1, 2, 3], ![1, 3, 5, 4], 40, [((1 : Fin 4), true, 11)], 5064356631157850167852706902309222204190796046301395470668896665600), (1, ![0, 1, 2, 3], ![0, 3, 8, 2], 144, [((1 : Fin 4), true, 37), ((3 : Fin 4), false, 19), ((3 : Fin 4), false, 7)], 5584428218976930457909995610642379480175443215883638220498520768512), (1, ![0, 1, 2, 3], ![1, 1, 7, 4], 3, [], 5600840833989566878253204241278907542519076810351473613892575297536), (1, ![0, 1, 1, 0], ![5, 8, 0, 0], 69, [((1 : Fin 4), true, 24), ((1 : Fin 4), true, 8)], 2174715952016360488997821190625350293223095830277922539733711323136), (1, ![0, 1, 1, 2], ![1, 8, 4, 0], 69, [((1 : Fin 4), true, 24), ((1 : Fin 4), true, 8)], 2174715952016360488997821190625350293223095830277922539733711323136), (1, ![0, 1, 2, 3], ![1, 2, 6, 4], 14, [], 4267456136346634539384173753023510655325623354118520470046395858944), (1, ![0, 1, 2, 3], ![0, 2, 8, 3], 24, [((3 : Fin 4), false, 7)], 4173249697535423740172745408389659118456618598294490196696272732160), (0, ![0, 1, 2, 3], ![0, 4, 8, 1], 585, [((1 : Fin 4), true, 181), ((1 : Fin 4), true, 46), ((3 : Fin 4), false, 31), ((3 : Fin 4), false, 16), ((2 : Fin 4), false, 7)], 4532863133352380933880992660712067875284928388389680595900058042368), (2, ![0, 1, 1, 0], ![7, 6, 0, 0], 7, [], 1432055242069882665297696483744136084035583404984539833300800241664), (2, ![0, 1, 1, 2], ![2, 6, 5, 0], 7, [], 1432055242069882665297696483744136084035583404984539833300800241664), (2, ![0, 1, 2, 3], ![2, 0, 6, 5], 2, [], 3394292315881605241168960770482493873722393152675894108599558864896), (1, ![0, 1, 2, 3], ![0, 3, 6, 4], 48, [((1 : Fin 4), true, 13)], 2950442068576025940976829300999749595254897374356945202746773995520), (2, ![0, 1, 2, 3], ![0, 0, 8, 5], 1, [], 2920188410177136147039150706202932965318669693048639569403102363648), (0, ![0, 0, 0, 1], ![10, 3, 0, 0], 496, [((0 : Fin 4), true, 192), ((0 : Fin 4), true, 70), ((0 : Fin 4), true, 24), ((0 : Fin 4), true, 8)], 1198894878094607741232668377878661302086081369398720848947776061440), (0, ![0, 1, 1, 0], ![3, 10, 0, 0], 496, [((1 : Fin 4), true, 192), ((1 : Fin 4), true, 70), ((1 : Fin 4), true, 24), ((1 : Fin 4), true, 8)], 1198894878094607741232668377878661302086081369398720848947776061440), (0, ![0, 1, 1, 2], ![0, 10, 3, 0], 496, [((1 : Fin 4), true, 192), ((1 : Fin 4), true, 70), ((1 : Fin 4), true, 24), ((1 : Fin 4), true, 8)], 1198894878094607741232668377878661302086081369398720848947776061440), (6, ![0, 1, 1, 0], ![12, 1, 0, 0], 1, [], 528802235746910728327729706841205099512178841474857438891546247168), (0, ![0, 1, 2, 3], ![0, 4, 6, 3], 273, [((1 : Fin 4), true, 85), ((1 : Fin 4), true, 22), ((2 : Fin 4), true, 11)], 2133082074960244487749257964489868197113658232210134537245464461312), (0, ![0, 1, 2, 3], ![0, 3, 7, 3], 97, [((2 : Fin 4), false, 46), ((2 : Fin 4), false, 20), ((2 : Fin 4), false, 8)], 2236381874270642524341259401700825821945609432071516671969580810240), (1, ![0, 1, 2, 3], ![0, 5, 8, 0], 108, [((2 : Fin 4), false, 37), ((2 : Fin 4), false, 11)], 1670472142579789128334865653541295099029095830086162074182357090304), (1, ![0, 1, 2, 3], ![1, 4, 4, 4], 63, [((1 : Fin 4), true, 22), ((2 : Fin 4), true, 8)], 1633838991373029861091199877911251105407957989600503609348056940544), (1, ![0, 1, 2, 3], ![0, 4, 5, 4], 108, [((1 : Fin 4), true, 37), ((1 : Fin 4), true, 11)], 1317277656800502927653809747927920241912968433317518178332325183488), (2, ![0, 1, 2, 3], ![0, 1, 7, 5], 2, [], 1652975929836147386162548636806838273988108828235680643738530480128), (1, ![0, 1, 2, 3], ![0, 4, 8, 1], 252, [((1 : Fin 4), true, 85), ((2 : Fin 4), false, 29), ((3 : Fin 4), false, 22), ((3 : Fin 4), false, 15), ((3 : Fin 4), false, 8)], 1157380440713847221680043806012297261220732088701445161528135254016), (2, ![0, 1, 2, 3], ![1, 0, 7, 5], 2, [], 1382506963585014326681411654734767841335595434952587946332604334080), (2, ![0, 1, 2, 3], ![2, 1, 5, 5], 2, [], 1239531879964269491351859508050340413532045863897630682963414876160)], [(3, ![2745, -1538, -1538, 2239], 30139, 30263, 1, 0, [], 1893654259905648629866195496807115990284039033160264033008353280), (3, ![2737, -1536, -1536, 2249], 30136, 30320, 1, 0, [], 1417821054498275643570445342007969243011742789018656450788982784), (8, ![0, 1, 1, 0], (6160), 2240, 840, 7, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 6, -3), (1, 8, -3)], 10700760760625178009956163794296592038498685240065057470550114304), (2, ![2824, -107, -2265, 2346], 30283, 29092, 1, 0, [], 968022897799841531653569727472583982694200008917039017476751360), (3, ![2793, -1537, -1537, 2213], 30147, 30251, 1, 0, [], 618459492193133016422723582233265863727660114047420016420192256)], [(8, 8, 4, [], 11823183628392915418434242322816562937697363034112, (69969:ℤ), (fun i => Int.ofNat ((388126612553497285304158724881 >>> (11 * (i))) % 2048) - 1024))]⟩

theorem solution : CWBounds.UpperBound 29 10 13 4276 := by
  apply MomentCuts.proof 4276 data
  decide +kernel

#print axioms solution
