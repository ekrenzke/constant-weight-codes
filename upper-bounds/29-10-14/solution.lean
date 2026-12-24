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

abbrev Clip := ℕ × Dir × ℕ × ℕ × ℕ
def okClip (n d w : ℕ) : Clip → Bool
 | (a,Q,v,e,_) =>
   let T := norm4 Q (sizes n w a)
   let A := (v:ℤ)^2 - ((n:ℤ)-2*d)*T
   decide (0 ≤ A ∧ (max 0 (2*(d:ℤ)*T-2*v*e))^2 ≤ 4*A*(e:ℤ)^2)

private lemma clip_est (hc : IsCode n d w C) (hx : X.card = w) (hy : Y.card = w) (Q : Dir) (v e r : ℕ)
    (ok : okClip n d w (I X Y,Q,v,e,r)) :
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
  simp only [okClip,decide_eq_true_eq] at ok
  have k := quad_nn ((v:ℤ)^2-((n:ℤ)-2*d)*T) (2*(d:ℤ)*T-2*v*e) C.card e (by simp) ok.1 ok.2
  linarith only [k]

def charge (n w a b c t : ℕ) : Clip → ℤ
 | (p,Q,v,e,r) => if c=p then (r:ℤ) * ((if a=w then (e:ℤ) else 0) -
   max 0 (dotval n w a b c t Q - v)) else 0

lemma charge_nn (hc : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) (z : Clip)
   (ok : okClip n d w z) : 0 ≤ ∑ Z ∈ C, charge n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) z := by
  obtain ⟨a,Q,v,e,r⟩ := z
  by_cases h : I X Y = a
  · subst a
    let f Z := dotval n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) Q
    let A := C.filter fun Z => (v:ℤ) < f Z
    have s : A ⊆ C := filter_subset _ _
    have b := clip_est (subcode hc s) (hc.1 X hx) (hc.1 Y hy) Q v e r ok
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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[19765443137, -217837234, 2201226719, 110141830464, 18473448074066, 23249368888177, 56749580796821, 117929538916491, 1300011382691, 47125982779747, 0, 0, 0, 0, 5005662570369], [-7557333588, 531550230, 459151393, 15550048691, -472967185353, -4345921514130, 604803061640, -11429050580892, 1202019882726, -3569345639492, 0, 0, 0, 0, 317624751420015], [-8577654911138, -122757339257, 154469359886, 19923565526934, 961970888819376, -2849827661054092, 4226415491777519, -1718725904464405, 355458835000877, 241775493040571, 0, 0, 0, 0, -106082299263678], [-43167385443409, -7930166830927, -7443351192774, -11297906989475, 1115909628987326, -7672654029881876, -3604001441459817, 2588592277399554, -10160887196847684, 1484864492410678, 0, 0, 0, 0, 51826375762621], [567185585625704, 1490075326499641, 2135742890354574, -77991257574212688, 184044473816725056, -1760095892009741, -94266689947001296, -78894253071816592, 69729081124086904, 237924960525110752, 0, 0, 0, 0, 4282071808002], [44853842729698064, -7565289428027169, -56255474721980864, -910295141864124928, 781727255211273216, -543106075912667008, -311926340434336256, 538955361642716032, 594856370118090624, -1025870315548464640, 0, 0, 0, 0, -13707706239635], [-239276761625679840, 255150610846160320, -465158257813833728, 4950558934762718208, -889339466245826560, -3807177365214578688, -2137769837784042240, 1561040371418385920, 4041587016824486912, 771868539922043520, 0, 0, 0, 0, -43754196842066], [579885314693625856, -2605962849752152064, 7571008741686670336, -17114707089704282112, -20738641866610163712, -8544974770037340160, -1179848911429796608, 1993652188489598464, 6376972559439750144, 8640481367225982976, 0, 0, 0, 0, -4144091955988], [-6960091505098720256, -30804959956870127616, 124506138603543953408, 22696893835204706304, 23513821193272569856, 4262107044004734464, -1493522624900174592, 776956431859658240, -1648281426776034816, -11476519512986664960, 0, 0, 0, 0, -4779898600926], [192546567359244402688, -505363580576583909376, -119657759894192013312, 23624054669867839488, 7543397448246860800, 255759335172163584, -2301006697845066752, -1729893923891209472, 1211248133357950464, 3850505885994719232, 0, 0, 0, 0, -2856056034564], [3634664736149723938816, 1275478110904205967360, 491619338869161132032, 143987516974277918720, 13063627247095472128, -14029442291509139456, -7076043446195728384, -1742949422181687808, -987584673684398720, 12831966040124082176, 0, 0, 0, 0, 2775723879255529]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-205638236956, -427577837, 11538912144, 653448119981, 22522893052421, -79045269848852, 115894395268713, -92524882355666, 32236512972762, -11004294111515], [698037844158, 114225032070, 186403689613, 9721158822894, -80769486923624, 219005398590261, -78849036203686, -213295712505775, 224969456682842, -115869528212396], [-534264287761540, 120345053694746, 146627702634942, 14788985525268964, -26812004297869980, -6677883222717638, 4160501695980976, 4296687424967574, -5167203241478354, -13467267124156536], [991540268606129, -9329955605464746, -20759405683014676, 108973483360505104, -106172380257199328, 501128848416781, -79714845870216592, -198446996440195360, -112290961731164240, 285593978480859744], [-13669472093527078, 36784155507234312, 25903904731327652, -101627146582959168, 294181740527458816, -318603358675502464, -595430172184342272, -550075754327230272, -644914199961310080, -650156362679699328], [-19085605556459724, -42957725582830496, 579931454790940928, -893520297634805120, -337571209289230400, 1545423746198280448, 1291387364354123264, -295138033118504512, -1509775237663565824, -184698004961874848], [-11732557475408378, -558772171183661184, 2399726826090774016, -3406850172353844224, -2112662853301687552, -1652133025395276544, -983863191131765120, -140294469307183264, 843710197785768576, 633292573397631360], [-731851269975313152, -6852127568947077120, 17049559761468383232, 9626173508601589760, 5152407572203171840, 1007097438021401856, -221169195940321792, 453043087234049728, 684191265607118336, -219267787141830464], [-24504755448847032320, 76714333254679396352, 25706073198445113344, 6095605662884805632, 1898033191607289856, -219392645629787712, -756935901279156736, 247493102392357504, 2582066216470394368, 3815797446021507072], [734769555452003352576, 200646751639454285824, 94287076090646429696, 29945533307968974848, 3796414487805444096, -2371078782503257600, -1234957912036734208, -279756958533318560, -780264296880055424, 808185447780573]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[0, 10153830235, 2432754857, 409623880404, 7093336655868, -33084237927354, 54106092938282, -35663755797436, 3766215128554, 3509913161316], [0, -9472640273, 37724413487, -4321473229332, 47758154386537, -85953290766772, 14900428833265, 99428027335766, -186965202728111, 74996290657163], [0, -2438043608125, -350462455440, -144170052486614, 476484590263574, -383885581969269, 122239097319030, 665665487077604, 553365888902062, -278978413464782], [0, -2940198877668370, -24199402552983028, 56258797207764792, 23724315076828164, -88790422568300688, -91003757971692560, -49560299391503464, 10566094583554380, -3489275637053948], [0, -9946359787506642, -25210736349945484, 167786815985346592, -239662649074453632, -75486578318848704, 60183758727003056, 121979979198283760, 45665892791852440, 15952914851614366], [0, -97058417431550592, 17265710778310070, 398499171307499712, 282838139828965920, 219107050935185856, 89785725892054896, 28240633135998284, 87399307832205008, 256553359484632928], [0, -10904882144419342, -200680701035462112, 456672725538099392, 178249340771852640, 192465166487374560, 183084094453768448, -1936123271555795, -432086224140825856, -977508265396742144], [0, -1151991278965357312, 2245538920534703616, 183157746434732672, -108290013431411440, -270147244144631872, -167988523595405952, -77670923875330416, -126679209153893232, -410837151458936960], [0, 20167920187542155264, 9964061624917954560, 4121292145220737024, 987691064283710592, -195936411476085408, -277312927842837376, -7603322022195804, 101442564360903168, -300443905550833472]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 0, -704094501, -57600813408, -906815258450, 4330650764340, -7305851128617, 4796484295230, -526955274848, -399134774661], [0, 0, 97171736621, 13335763957687, -44570275882081, 53885132813920, 95701201861, -54102301570808, 27482052638249, -4197460809289], [0, 0, 239665441868, 640738076974634, -1629670849472758, -577968256655800, 564336260121474, 1100680273747570, 316498342189194, -181434979817821], [0, 0, 65869985861809, -1388560467371436, 2648003721463696, -2008974830337424, -1434647718508855, 851826104733350, 9941257495505300, -4241643991461024], [0, 0, -12495363099162088, 28271968816175196, 7081775078373553, -3772426178948514, -4971013764165116, -7420525519461705, -15341752699197014, -39007231573349368], [0, 0, -3241146190151554, 5491723347539929, 19995303782659180, 38314362853072968, 36978790211311288, 25483032802706180, 3757693827278537, -6094867589634402], [0, 0, -39203556045299672, 203304564504949024, 69099010303079984, -16817611162581872, -34262109108868012, -1459556072744618, 67040243507193368, 152359007130607264], [0, 0, -835980252370487424, -210588432149802176, -74108090159633552, -5982916795077611, 7665355309323985, 11121869234133318, 31795886758357220, 86687545543320624]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 0, 4745128474, 205478998205, -261002398936, -869522300349, 1191801888346, 34300476986, -304151541097], [0, 0, 0, 15269770718, 70707014842, -3448711592488, 5212351733560, 4180390822335, -8211201013066, 3560780108788], [0, 0, 0, 663501366751, -1819811086333, -14663813671152, 8939463020109, 1916832471135, 10406562379290, -5507523798656], [0, 0, 0, 350883255189, -8813385830766, 41731775175948, 33537537049058, 37291139741685, 27706064564177, 11609184944658], [0, 0, 0, -162322355736935, 292196923721203, -152197889962, 45887530491598, -9614491149427, 39794531123256, 30629423525812], [0, 0, 0, -3523939722508608, -2305550390406334, -1253681291343834, -1411948781319014, 38250447249075, 1268025563233597, 3792687942166785], [0, 0, 0, -14419150496030828, -6307985369754443, 3230237650902438, 2754619578391258, 590691982113123, -5201822200722713, -13405552090060046]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 0, -21561705576, 7593075168, 131084038251, -160002203774, -3238400704, 52527766565], [0, 0, 0, 0, -208126923602, -324998567357, 558346116360, 405691428492, -170190473365, -206552069881], [0, 0, 0, 0, 840734235059, -900012277546, -62735053125, 49485142221, -322839379309, 762593580093], [0, 0, 0, 0, 12286142517582, -4839592330159, 5524759630260, -934259373176, 21707668255365, -9551817828379], [0, 0, 0, 0, -295718294955382, -208272925765253, -101275517465503, -3316861800767, 219112209810376, 164859720483760], [0, 0, 0, 0, -115550875009006, -691804194632099, -417382747674252, -628547707285462, -381000138123198, -843919111549012]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 0, 71728583515, -1286752651, -111210886737, 6509109210], [0, 0, 0, 0, 0, 488533803397, -1427939968420, 438350641898, 1823616711262], [0, 0, 0, 0, 0, -18910269530870, 47746148204288, -10122028346271, 44885493960193], [0, 0, 0, 0, 0, -169924104511860, -90789609135039, -108516684170578, 515412927449]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, 0, -9197115161, -30119731281], [0, 0, 0, 0, 0, 0, -78171869023, 23869923508]])
def B8 : ℕ × ℕ × List Vec := (1, 0, [[0, -47556335493, 125955832701, 2443349073674, 13485596037800, -65742680590877, 174453710784501, -206503107736223, 120235796831690, -46618347936496], [0, -266148006238, 2557324170522, 115046858686755, -477787343347077, 923800225529909, -575311200793383, -428534258508427, 514773168134753, -361923410589699], [0, -26325238438999040, -38648088280670512, 406223593879510912, -515272878763529600, -74747857448081008, 287750020123880256, 331901561988233152, 158840390740836960, -6157481779470052], [0, 3602487466485632, -209014874175202016, 628059819249115520, -498201672916042944, -114363558486762800, -279661048251304384, -923205481217243392, -856513778487284736, 883372540957212672], [0, -89073994797893952, 74550732553532928, 338014090597499136, -326226590264202176, -2005992277252496640, -1642916361151467008, -235625797951036928, 571214821355969600, -878526732309282560], [0, -330787921413025216, 1154783946238365696, -746018852828918144, -1372447450465659136, 66265551607160216, 762077959573246080, -457276145474066432, -2825863212179862528, -2937040812414084608], [0, 705534729176625152, -2959797469786981376, 3651762940905748992, 2803127647126937600, 706345251190243200, 124501738517945856, 79402732992643632, -1004257015168134784, -2478504201580021248], [0, -7987196395295027200, 16270679763793442816, 10101359997122504704, 6677966212999490560, 1759219673062950912, -469511023125753984, -224199469631532544, 648001757776216704, 939841750638085120], [0, 249674850750431428608, 101150134298989379584, 31922321459881267200, 4195328759490360832, -2230537099792232960, -1312178615349673472, -203117237417290240, -230992769114557824, 1444463723294436096]])
def B9 : ℕ × ℕ × List Vec := (1, 1, [[0, -1939856622, -3557064586, 49802506916, 9023169066670, -31884595791971, 43783656737656, -22374589389082, -9238622369737, 8656197853309], [0, -316295809618, -318125415548, -16215600369706, 80585578989154, -88474060073276, -32252944778989, 172816285053307, -142310782389575, 48150307507182], [0, 390467820208608, 828366537697370, -8060109487698750, 12978884377690266, -2517886991456093, 3606049410123470, 6790360800447252, 14598447045849184, -7863997091593397], [0, -1229390295201721, -33858802960560752, 83280609705908768, -17349329015596278, -122951358025052800, -75299073073358992, -12378107012893526, 46952589578416128, -36307843741809480], [0, -17419539196619774, -3793761483251134, 141367145163300992, -129944473608494400, 31007948265527424, 158732785599169184, 179594826914619680, 67004351505796192, -18300674720645884], [0, -122823632501223696, -31580493351201556, 633878948313096448, 602314770214475904, 324254214433621632, 39304267861360288, -127808233034039072, -133234434266913344, -108527640488557600], [0, -88626593413687456, 147922440592069120, 176707114576537696, 209425856864659584, -7714301092027738, -155696272008220192, 42528709372893528, 641570419080534656, 1334493857878404864], [0, -1213615125780818176, 2498441217840203264, 143131137165471680, -158187725857775264, -345633693164160576, -198554789294521888, -72115783210862384, -54349304783504176, -348403591245910016], [0, 30078558803121319936, 14230269779620077568, 5483979965926252544, 1203727265086289408, -290604303154613760, -324422158187775808, 30077105688216936, 58214796235259648, -563320004519470848]])
def B10 : ℕ × ℕ × List Vec := (1, 2, [[0, -8399015388, -9625261290, -843675148108, -620406186963, 7288729181463, -17070788563905, 10861616830259, 1721784319216, -2546620321915], [0, 44391889426, -76772897480, -7663397373129, 31751539131974, -37526638874373, 5057118425534, 43789091208085, -40841419210773, 12650743445963], [0, -155111814287, -260853045957, -48924103896562, 149739191740691, 107566344947796, -83058543698927, -160174872509405, -133232766845352, 71122246650780], [0, -30151012022727, 469624973317681, 723183685734280, -7415759342273100, -3075883717164619, -3296084943887478, -2328317267003499, -5634260432444548, 1116616523604858], [0, 656870837041198, 2095532630179124, -8857954177007750, 3789337687181079, -13804010072749504, -8667729272022092, -6400859347784322, 9202670944818216, -483293190230193], [0, -344977209794132, 13425162813678618, -30289845384018896, -12853290323181980, 11016796830749848, 8460877388500090, 8941524159563229, 5378364704760038, 29704907182873276], [0, -41746960382499968, 56399690846625752, -102198834775876400, -11057615600131954, 21713391530217776, 30143620909946196, -998767621417183, -50876048831468608, -142097177983091936], [0, -676954098107716736, 575326296954467392, 332125261581955392, 90534020179527040, -46743174377257992, -61647119796235744, -13566682940842004, 69266793331478072, 136395425259821744], [0, -1133634871271667200, -1152794485328848640, -340509927855862656, -109193518639840672, -21782134956208868, 3166607226691358, 4856049015162981, 40185038151418656, 111816986582329088]])
def B11 : ℕ × ℕ × List Vec := (1, 3, [[0, 0, -14171046, -2998927165, -223047486603, 141423230825, 729983016955, -843119809023, 8231854270, 208349908627], [0, 0, -1256766920, -45012154810, -1608443247006, 3939877870917, -2132974082737, -475724672953, -1804629951477, 1222524770526], [0, 0, 21254856195, 7635243100330, -20104929189997, -1377115796233, 1056381073768, 4880445139111, 8946473640650, -4783713433500], [0, 0, -370577539706, -69869243499211, -50215936421998, -132176650712478, -214979547739758, -200621662806471, 47595434350704, -25561351814159], [0, 0, 119806079676956, -289815528222001, -817878763556116, -1221663204075062, 154754438398246, 458078657431708, -1344476452736639, 1314101509503060], [0, 0, 873544239473841, -2577067316563822, 227873785309755, 787323102778968, -238434696389897, 1107787818986231, 4821110320162569, 4800238706348939], [0, 0, 8566788232944179, 23002345079557736, 6239033636979711, -2371673944490790, -4705457153627066, -3789236961902508, 1814311637757386, 9701478877261506], [0, 0, -66457353927539976, 15429269463540326, 4128029516362217, -2818197314228698, -3842860256336906, -1061562309983122, 5161160075482142, 15514032513452060]])
def B12 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 0, 199892030, 6156362044, -7837971482, -77978468647, 116711999685, -299500500, -34952113841], [0, 0, 0, -397915406, -79834755854, -97576120155, 195877173751, 99399840864, -6613176487, -97214136345], [0, 0, 0, -80868277, 285910686668, -313282462567, 9539886409, -144894578, -2000309106, 98861973892], [0, 0, 0, -5895198064, -81717132695, -219567843952, -181624688603, -254059659038, 1179453398691, -418444929171], [0, 0, 0, 32935031214132, -11806503968639, -5551934643834, -1238772249959, 4411725021862, 5035020331362, 16805995389390], [0, 0, 0, -49071242508274, -109382633289301, -99551745653619, -69478341355549, -45400102459865, -44505395317440, 6565640335033], [0, 0, 0, -642538833410455, -220386931538990, 87549310001555, 200731403581309, 424709180845918, 441091571747396, 904448703479370]])
def B13 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 0, -7473576113, -7434068622, -19227008745, 34474750087, 726933634, -2216712989], [0, 0, 0, 0, 5074591250, 19777696781, -42485735144, -16687426591, 2476988671, 26356703597], [0, 0, 0, 0, 10915087160, -99728147965, -6864401928, -19827792724, 681411216, 49050201395], [0, 0, 0, 0, 15128826599, -17438844247, -15437673256, -18263220458, 275838706937, -52198061579], [0, 0, 0, 0, -203084964164, 65083313288, 122885170219, 50935349720, 66072516923, 214388000155], [0, 0, 0, 0, 77353602669453, 18509130983407, 27875880846376, 38687627274372, 8588234538328, 39839783894698]])
def B14 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 0, -114756017, 4757252684, 8068775871, -19087292], [0, 0, 0, 0, 0, 5186625628, 19567203900, -11460259358, 1083055388], [0, 0, 0, 0, 0, 45825433554, -8565127006, 5691013086, -4490347978], [0, 0, 0, 0, 0, -9429145778, 6356861898, -4150793685, -113613520943]])
def B15 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 0, -1502429712, -2679112055], [0, 0, 0, 0, 0, 0, -6525053371, 3659210164]])
def B16 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -17449834131, -821598410782, -2612285561136, 21744369532353, -50690633279292, 49232289632756, -22956321438399, 3831348184313], [0, 0, 184463292929, -2277849473104, 67302446007566, -168280782902769, 109119754655311, 68724808135568, -240053054122434, 122734658992159], [0, 0, 18300448321328, 797957617568707, -2287361674584236, 2180673841722530, -620934799947789, -2984513932990047, -2450192289073532, 1689946821017728], [0, 0, -9064422625579184, -8015454485451805, 107112734800178832, -78137765731989040, -137472941722917168, -108193723884657664, -17188979690784272, -16819045970977318], [0, 0, -159514735996343456, 457561607521541632, -88657523611257184, -138244436157644544, -42897214980424768, 43305991013480608, 45636914663059672, -29048960624630480], [0, 0, 112987521461603984, -221632679284239712, -513318135539972352, -445153260245426176, -212188340338761216, 22018388084818056, 199227501210594208, 232835936738727616], [0, 0, -41212109625191664, 140447935531733968, 422448838173967040, 213919975346725824, -28615068221089864, 52819683771245048, 498933744550128320, 1036034311775124608], [0, 0, 13404300992163809280, 4725916854781004800, 1018001297836731520, -246310369334636192, -234874789160991872, 79724590265513408, 74651037318664560, -518193656763619392]])
def B17 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, -1023116554, -48494290367, -938570257128, 4227622435056, -6814944954304, 4269628826081, -381525397735, -312817401040], [0, 0, -8880108527, -8082228017160, 26858562181641, -54689415590142, -2171755653504, 55495612533162, -3863870494269, -8959443951548], [0, 0, -142140071288, -16789785089667, 66303508496803, 21086336747390, 1206017606045, -11982449459108, -141890321457399, 71876211056485], [0, 0, -718562093616900, -2182545458685900, 8214161180637182, -3460532707723853, -8564979082797650, -8602539954185193, 2025628781643694, -4364966020891466], [0, 0, 2476225067038765, 688898367251729, -23622383594191412, -17606990148251644, -11467422770151290, -7309118171857121, -13533803736671994, -620994433920314], [0, 0, 24769052911359844, -56439239932243936, -6684291734100099, -6483579262305766, -7683303551188553, -1986559803222703, 27128439738836128, 48285103323962080], [0, 0, -83788020395985728, 200285258459519328, 27051678894396452, -65859475359362048, -67618131277280256, -11219037926206506, 86957818415840016, 211913515629580608], [0, 0, -1342216263072322048, -550474681806904192, -183180542087830272, 3436576594220002, 41517103472022920, 17821982644842146, -4524159601523092, 30071975885993764]])
def B18 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -38857457, -2794394308, -246477554634, 182720780591, 793988820289, -871398002761, -57643150652, 255536390552], [0, 0, 203836656, 12950244248, -1020031017521, 2365800562167, -1772619709300, -812244657021, 1570136441, 62937757014], [0, 0, -26021314144, -4831517953211, 14224898908450, 2613336367983, -1991775575336, -6115064193562, 4598428208639, -1827661552658], [0, 0, 16132685052, -6989317761918, 7392412780413, -1509185807901, -5296265752785, -1169351516939, -27478115424223, 14403323207930], [0, 0, -254192069598134, 3805539898043, -825321347927765, -2446138861103874, -1815991128800488, -2197237843241664, -131030243619909, -926705735768006], [0, 0, 1112284847154105, -2268213901600297, -977122251769698, -1311919617853783, -1140143045309490, 264401587452226, 3299779613282782, 5159542041159671], [0, 0, 12419329923178734, 40496012431962672, 12160242975565158, -1717936474228585, -6044343717253759, -5301182139157566, 2105941008928653, 14580580605776558], [0, 0, -63216271683867376, 12175539883103076, 4024152114972092, -49442447131312, -2160196303138512, 883786255710263, 6289589404358854, 15184988739630066]])
def B19 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -1773506, -61130946, 9212257529, 38310071258, 27731079801, -131012866843, 3098270902, 59702992706], [0, 0, -10681654, -882249510, -96813965712, 6337924805, 185686670065, 3239623708, 8809518182, -68725849108], [0, 0, 17735917, -430786851, -125594359668, 297944769646, -121562083209, -2322608927, 20581306154, -121506712322], [0, 0, 130432392, -347827784, -384785468286, 85054178230, 2554166908, 187340341111, -838058726400, 458201293630], [0, 0, 887825587, 19799856872, -1455342400088, -795019588771, -640916226152, -308810325011, 690888215831, 318913195840], [0, 0, 19909955987, 14121706656301, 188316763687, 3490309926180, 2250841318718, 4735220061004, 5060791846864, 6828656933047], [0, 0, 28948017734603, -297870215647240, 2729331676675, 126783956210297, 79329155328472, 176836033329725, 193174351366978, 259099283404271], [0, 0, 14287184051202422, 486114713117647, 678808317897, -213652350157220, -132024759982343, -300079044571898, -329211200900653, -442175536077374]])
def B20 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 0, -14655165, -2807423607, -2728991903, -6104758876, 18006506355, -320703301, -3779986739], [0, 0, 0, -12175279, 3109574413, 5756880133, -19891139533, -2498597002, 743166972, 13693454987], [0, 0, 0, 20577920, -960241640, 28767238637, -11143151080, -5671967608, 623330102, -29131327644], [0, 0, 0, -105304681, 33637701830, -44022167681, -26006329261, -16389914946, 20392927284, -31005509080], [0, 0, 0, -337291770, 85009440904, 22149855809, 19480900271, 23809530235, -39083331137, 6146864585], [0, 0, 0, -2008200257, -65306754089, -79044870898, -66315817898, -58714482948, -262685837009, -44727789491], [0, 0, 0, 5663313931032, 11089347563, -12573021684, -10433320490, -930686124, -38501941268, -5432669650]])
def B21 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 0, 92004979, -158778720, 61771147, -3061197537, -5777867, -390179068], [0, 0, 0, 0, -331042029, -314445784, -4466484608, -152539544, -50819111, 540308862], [0, 0, 0, 0, 735316802, -10052429834, 963162891, 228714143, -42971567, 2622820189], [0, 0, 0, 0, -13236242101, -5608724576, -846818970, 2120970464, 1489912644, -17635187762], [0, 0, 0, 0, 5910456421, -1325281902, -803505944, 1223514589, -39927309086, -7202181963], [0, 0, 0, 0, -51930495430, 5955261256, 8005599333, -6108552048, -14499518554, 34738775120]])
def B22 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 0, -54466268, -218257972, -798452693, -6213592], [0, 0, 0, 0, 0, 757939, 1366811356, -373803514, 17005511], [0, 0, 0, 0, 0, 5905955721, -97787243, -371679251, -573616900], [0, 0, 0, 0, 0, -1625464040, 258038493, 171792540, -16891070047]])
def B23 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 0, 291299636, -815353474], [0, 0, 0, 0, 0, 0, -1225957598, -437995315]])
def B24 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 226622322868, 1574797385211, -11591033799038, 23494444375939, -24183333864341, 8739764385475, -1528381927904], [0, 0, 0, 268814049660733, -688714331352937, 218114371132379, 485157072932343, 16481308095553, -776729888767858, 431599814618758], [0, 0, 0, 564566030872636, -2672058253292690, 3624832252878555, -1609164564913589, -2629186913855508, 2234606590399228, -516590498671926], [0, 0, 0, -6299505536461818, 17381431432934282, 10230404619019738, -5522973439956099, -14516262883828796, -12995744528925686, 9864257429880562], [0, 0, 0, -4874084170821724, 22787510243572056, 44303900982713768, 43231137796386056, 31661267302436556, 29821240526594944, 20871943966315844], [0, 0, 0, -251546535383969, -25608828514485008, -60901785042752112, -47032139671906976, -4185071937215839, 67475675594716848, 164530495269376992], [0, 0, 0, -621445842294600960, -198543948253764352, -4994880606510064, 44219213756591720, 20394675839864896, -19376113095913164, -12596472580610416]])
def B25 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, -3179424665, -218404018146, 162942807496, 814664113939, -942993161861, -27634011723, 220728843783], [0, 0, 0, -34556903642, -1770148031802, 5532128335099, -2271716665985, -103609210967, -3336402429375, 1688258049352], [0, 0, 0, -58390028461405, 121255783158045, 42598190339404, -42428377927356, -61645349666596, 29953458298890, -15324219390692], [0, 0, 0, -53819611961594, 87606408221758, -132361334897894, 6128179397059, -3634513879974, -209086923314195, 119296432519323], [0, 0, 0, -171246703839533, 1182382095695186, 1175804977271441, 2134197952071862, 1742973950733816, -266424532811205, -164458682275980], [0, 0, 0, -3877698761131656, -895234323605818, 343631371866252, -340431287862343, 2942101794387111, 8131564098235413, 13648342591080942], [0, 0, 0, -54930118689722976, -22884203392394208, -2703737051086962, 4147227928192932, 4889480304686779, -2959397817059394, -16226809722792892]])
def B26 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -104903504, 9262921547, 22324100778, 36779129502, -135456587605, 1091476769, 60681876824], [0, 0, 0, 382681225, 130544170420, 991405294, -200175528631, -4664083504, 1920603368, 90588695545], [0, 0, 0, -21426344, -157419574142, 347187372987, -144570090880, -36876309727, 26102953623, -98859017746], [0, 0, 0, -906824870, -84063251202, 224942547770, 125483002498, 249743294659, -835631151190, 426539657011], [0, 0, 0, -85887456465, 2052440679356, 694235549163, 552621639363, -383802794691, -941224699071, -1743601741018], [0, 0, 0, 30973397253563, 18728524113096, 23108692313189, 20965572916271, 19669493865422, 23270431820932, 19474602896454], [0, 0, 0, -66717874553077, 13026225240740, 17534868716827, 15872765741920, 15823000551086, 19170545272569, 16800880006626]])
def B27 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -13268592, -2221603686, -2714917455, -3892671300, 16035547714, 232587978, -6217564475], [0, 0, 0, 8658456, 1607265141, 2951925641, -20170869901, 98261490, 532432534, 11038570705], [0, 0, 0, 89301616, 2876723097, 34098420286, -6639394322, -3816146460, -387169677, -21617080201], [0, 0, 0, 78689393, -76089104801, 23077896201, 9628978598, 4484659041, -2165794063, 22567033548], [0, 0, 0, 3348054029, -37340693306, -48004634256, -44083793134, -45041025954, -88907891792, -57593659913], [0, 0, 0, -1726809044, 38691355714, 41239680622, 35675940197, 43420515547, -112985762306, 53593595480], [0, 0, 0, 6150675090792, 63054695437, 58629633677, 67782234221, 75046791912, 42611349628, 91451465446]])
def B28 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -208549, 35495481, 56600502, -117248963, 2311269253, 8194843, 193693989], [0, 0, 0, 785404, 178834289, 231686274, 3161222210, 159797895, -16693013, -92983482], [0, 0, 0, -4570851, 49205737, 4485979086, -469228951, 225729284, 36335255, -4299006541], [0, 0, 0, -7400599, -559698184, -7447279107, 304343178, 858234123, -240654610, -7767763747], [0, 0, 0, -8314548, -12654797516, 310683433, 766415814, 156778606, 14134852753, 223406793], [0, 0, 0, 13284686, 17428945250, -1105299709, -830103913, -275882487, 15688116576, -745181995], [0, 0, 0, 1284940813813, -967527710, 95414776, -319067374, 215818920, -78092297, -1232205078]])
def B29 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 0, 10780206, 19380602, 118493573, 386693055, 1754886, 26889603], [0, 0, 0, 0, 19093659, -3539355, -720236250, 222893983, -12086723, -35858351], [0, 0, 0, 0, -231074388, 1804822109, 2541275, -43079674, -74124420, -595023440], [0, 0, 0, 0, 414134005, -712929257, 170212002, 135065856, 206929335, -2358110127], [0, 0, 0, 0, -4424874241, -691977886, -40187520, 201023053, 772539642, -491489999], [0, 0, 0, 0, -853998371, -499338386, 120791423, 71065101, -5658033356, -482730331]])
def B30 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 0, 4345186, -49381833, 149244752, -708791], [0, 0, 0, 0, 0, 23311215, -230190163, -76838403, 1093734], [0, 0, 0, 0, 0, -751329979, -75031200, -2846195, 22192875], [0, 0, 0, 0, 0, -54849799, -10885607, -11005214, -1895129956]])
def B31 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, 0, 54581691, -78935234], [0, 0, 0, 0, 0, 0, -168023806, -116184154]])
def B32 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, 229719871026, -42905457893, -1044125901620, 1089703904215, 72957304134, -313659174274], [0, 0, 0, 0, 1293897764752, -5754367185971, 4473355047639, 4935095528048, -5119356851243, 2798197457828], [0, 0, 0, 0, -12886946848366, -17128868845317, -64424174397132, -46304131701801, -68191415215123, 30633978674057], [0, 0, 0, 0, 770143744521550, -3886882999368868, -778188301174544, -1376562901637123, 2242605330862988, -574569997605508], [0, 0, 0, 0, -4629155986395920, 89051987467567, -1396667535586143, 2232029714235884, 5248437920409375, 10222019490853414], [0, 0, 0, 0, -29696413386969620, -6813596567474657, 1306204564706268, 3681912360619925, -2199148750205827, -12885347577066820]])
def B33 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -7477968593, 14073592328, 112780360833, -157839674923, -2347330013, 48615463565], [0, 0, 0, 0, 104747197344, 275513406498, -336244672907, -180212045067, -6170855075, 130998088173], [0, 0, 0, 0, -734000519519, 763720514789, 207054139697, 174424830928, 88881186951, -243728469065], [0, 0, 0, 0, 7292329337, 321713355700, 336605817049, 564981051923, -2259784488593, 852327763069], [0, 0, 0, 0, 4568197351537, 4650430691865, 6436116168829, 9967061252379, 10652487689949, 17300003273520], [0, 0, 0, 0, 1136136272593444, 679833294827426, 536337973810517, 162864235637672, -58162522517590, -740303217927925]])
def B34 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 3111068263, 2575226826, 9610265309, -20961299789, 512971463, 3006086193], [0, 0, 0, 0, 1088080380, 6331299478, -20084431295, -5211332909, 1020745294, 21146154848], [0, 0, 0, 0, -344748515, 48156364404, -19726855849, -8117669412, 5732697192, -35414260348], [0, 0, 0, 0, -5010609182, 65401119536, 50181195131, 34199288564, -78152679144, 40538646439], [0, 0, 0, 0, -190015003284, 61476333470, 75764276810, 26863535564, 156399691111, 62401865442], [0, 0, 0, 0, -2179838082331, -700058446458, -777822757980, -885723621404, -1622017337090, -556987461476]])
def B35 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 7310313, -90596761, -42725437, -2485001051, 4246173, -242492116], [0, 0, 0, 0, -166333910, -130034987, -3534118783, 35234483, -59106966, 304145398], [0, 0, 0, 0, 398504592, -3898995385, 623445866, -443631580, 330295831, 5910872509], [0, 0, 0, 0, -79184948, 10100121115, 195293757, -1015619943, -363651916, 6591188977], [0, 0, 0, 0, -17812251830, 285760613, 552390374, -72373628, 18055406959, 316759513], [0, 0, 0, 0, -21414348783, -1801876003, 1534995385, -183046328, -21167281858, 1262331982]])
def B36 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -10182841, -16830360, -95279994, -344462090, -2663406, -25245603], [0, 0, 0, 0, 28025778, -22235424, -656685217, 188481679, -8167146, -88935460], [0, 0, 0, 0, -141430245, 1600846139, 32028921, -28575359, 50909217, -746539332], [0, 0, 0, 0, 1344717285, -974505432, 415883781, 59421950, 321095463, -2306975475], [0, 0, 0, 0, -2586575281, -669505663, -4105875, 131330937, 3823021172, -690134972], [0, 0, 0, 0, -3843605090, -1223224125, 282156209, 274902978, -3205092184, -2111849387]])
def B37 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 2854727, -2500903, -13534831, 106347894, -795806, -11594798], [0, 0, 0, 0, 6959101, 8398345, -155928446, -21569767, 1276797, -16006083], [0, 0, 0, 0, -7601935, -337347904, -34717882, 4161346, -18265308, 150840032], [0, 0, 0, 0, 33696109, 182527874, -35762863, 42812780, 15027724, 402322030], [0, 0, 0, 0, 132371540, 58597009, 911910, -9805435, -1102909257, 4649591], [0, 0, 0, 0, -1364006252, 80050518, -70472308, 36374596, -159526205, 73746841]])
def B38 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 0, -1221788, -7885438, 27441599, -68852], [0, 0, 0, 0, 0, 3365794, -41981756, -11912401, 536060], [0, 0, 0, 0, 0, -128640886, -8002103, -8019919, 2797881], [0, 0, 0, 0, 0, -7902369, -4782408, -2691374, -384727531]])
def B39 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 0, 2238568, -10830810], [0, 0, 0, 0, 0, 0, -17901530, -3699980]])
def B40 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -836677394, 165318690130, -287369542332, 4046404865, 105693952236], [0, 0, 0, 0, 0, -1056405026802, 910996801605, 539774973858, -389114808589, 49205607180], [0, 0, 0, 0, 0, -4834314211872, 2363360496075, -2690761008085, 13462565764417, -11566131723637], [0, 0, 0, 0, 0, -933523556907710, -836125223746836, -220476442211460, 357943373844844, 687262318021407], [0, 0, 0, 0, 0, -621428733070754, -708627750029632, -894974181872594, -1374937721393046, -1277228142673575]])
def B41 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 14277782492, -3894135938, -57275267330, 716114137, 35840421744], [0, 0, 0, 0, 0, -203937285340, 21837654371, 18636033067, -26821245927, 113932862597], [0, 0, 0, 0, 0, -10498594906, -259661699987, 46187500565, 103203865581, 47718032008], [0, 0, 0, 0, 0, 63657546434, -212598379081, 35170864937, -552852969600, 18793052534], [0, 0, 0, 0, 0, 121970429175359, 57498595029215, 142774913043938, 7327705999651, 185674821947370]])
def B42 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -175863041, -456436075, -4844967296, -21328757, -617090964], [0, 0, 0, 0, 0, 706754439, 7199354297, -474512026, 1860309, -1801000986], [0, 0, 0, 0, 0, -27034045240, 5443325455, -1012285843, 5864343756, 11423229902], [0, 0, 0, 0, 0, 17718942878, 7664544385, -6352731897, -3007965949, 39262368302], [0, 0, 0, 0, 0, -10098646425, 1190929116, 387232809, -48849174217, 645216902]])
def B43 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 27338128, 86393574, 500525298, 3134816, 46702878], [0, 0, 0, 0, 0, -12879259, 968327709, -166947014, 1882600, 5355260], [0, 0, 0, 0, 0, -1685294694, -60299286, -138728144, -209166235, 2598874453], [0, 0, 0, 0, 0, 3724367274, -34543107, -415818224, -351847247, 2363828395], [0, 0, 0, 0, 0, -215570535, 35369874, 117479830, -7219225813, -713727293]])
def B44 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -722396, -21209078, 120383229, -570461, -9342719], [0, 0, 0, 0, 0, 20779317, -183108472, -33735892, 4114167, -20875246], [0, 0, 0, 0, 0, 116667018, 64126885, -20175237, -3107278, -414369697], [0, 0, 0, 0, 0, -513216815, -37232988, -21205004, 3767901, -149255613], [0, 0, 0, 0, 0, -7390183, -26118026, -10032312, -1190654142, 3294255]])
def B45 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, -1923999, -6569927, 24956572, 2505, -2666130], [0, 0, 0, 0, 0, 2307924, -36547517, -9227085, -86386, 2024451], [0, 0, 0, 0, 0, 116067789, 4196281, 7821351, 680442, -20887119], [0, 0, 0, 0, 0, -30475286, -6013126, -23105663, -8355765, -179480705], [0, 0, 0, 0, 0, -3442135, -1022921, -1780820, 263456949, -11417307]])
def B46 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 106232, -107292, -6310902, -17637], [0, 0, 0, 0, 0, 464292, 9429201, -152106, -138058], [0, 0, 0, 0, 0, 43220640, -2087604, 757616, 1936273], [0, 0, 0, 0, 0, -3907516, 1489443, -339710, 88960649]])
def B47 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 0, -480378, -2595668], [0, 0, 0, 0, 0, 0, -4902809, 907359]])
def B48 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 197506087157, -640810280777, 418860598807], [0, 0, 0, 0, 0, 0, -69209454186220, 13850072964126, 53823533890929], [0, 0, 0, 0, 0, 0, -135996326256521, -133727011623917, -140460911737967]])
def B49 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 8264526739, 12569719673, 24570190], [0, 0, 0, 0, 0, 0, 29790499244, -19593293792, 3167776841], [0, 0, 0, 0, 0, 0, -15182711916, 9587542715, 202082451239]])
def B50 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 299814611, 1416550216, 17715078], [0, 0, 0, 0, 0, 0, 3751301374, -794473844, 40481555], [0, 0, 0, 0, 0, 0, -301772289, -229514738, 23459952379]])
def B51 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -51922316, 261430349, -2204568], [0, 0, 0, 0, 0, 0, -633570297, -126050439, -25843260], [0, 0, 0, 0, 0, 0, -124059224, 968380, 3036697991]])
def B52 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -10441214, 36150145, -331747], [0, 0, 0, 0, 0, 0, 73804546, 21310109, -740022], [0, 0, 0, 0, 0, 0, 3212540, 5257489, 471794034]])
def B53 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, 342952, -7225502, -4911], [0, 0, 0, 0, 0, 0, -12625013, -599283, 69326], [0, 0, 0, 0, 0, 0, -570031, 43242, -103434286]])
def B54 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 356505, 1906122, 4425], [0, 0, 0, 0, 0, 0, 4179272, -781695, 16830], [0, 0, 0, 0, 0, 0, -168074, -59093, 38992846]])
def B55 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 220218462840]])
def B56 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 7067619334]])
def B57 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 2131162934]])
def B58 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, 545921276]])
def B59 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 28913518]])
def B60 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 4355178]])
def data : Cert := ⟨⟨2054653790836244092870351345798232997, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60],
  [], (fun a => Int.ofNat ((58784291598041831640721059900297317581945365589233795367299182351680253016682391773773494339803921889274471784433868988236269736696028181790660005894985308795570931298857096365781335417386283601192654971838753603214876697609366166905406933906848527171699124831036872523497386950638572257455911030399054904520833017202500856125513057847605475124435401490014194514262695390086818123132234785242326346756064367737361882393477670370539897526347174772165809930019386158181548208452415634556341013444202402240478702382703300087737668550690676943344717336149402568290789889664098323277167467672472322869311832064 >>> (134 * (a))) % 21778071482940061661655974875633165533184) - 10889035741470030830827987437816582766592), [(0, ![0, 1, 2, 3], ![0, 4, 9, 1], 287, [(1, true, 83), (1, true, 20), (2, false, 8)], 91660364656611755373309636668282634240000), (1, ![0, 1, 2, 3], ![1, 3, 8, 2], 65, [(1, true, 16), (2, false, 7)], 11117517071334966665897181714522413465600), (1, ![0, 1, 2, 3], ![0, 4, 9, 1], 182, [(1, true, 57), (1, true, 15), (3, false, 8)], 4452068033520530177819032806848859209728), (2, ![0, 1, 2, 3], ![2, 2, 7, 3], 12, [], 7604119469438955479739610440534006431744), (2, ![0, 1, 2, 3], ![0, 4, 9, 1], 72, [(1, true, 25), (3, false, 17), (3, false, 9)], 4547809335741680291336776276603731705856), (2, ![0, 1, 2, 3], ![1, 3, 8, 2], 144, [(0, false, 73), (1, true, 19), (3, false, 7)], 3443064956946089293046531612887775969280), (1, ![0, 1, 2, 1], ![0, 5, 9, 0], 312, [(1, true, 105), (2, false, 33), (2, false, 9)], 3288626252331344741615053519897411715072), (1, ![0, 1, 2, 2], ![0, 9, 5, 0], 312, [(1, false, 97), (1, false, 25), (2, true, 9)], 3288626252331319958635751419999330238464), (3, ![0, 0, 1, 1], ![9, 5, 0, 0], 861, [(1, true, 288), (1, true, 83), (1, true, 20), (0, false, 8)], 1546883834528677492376279947267658481664), (4, ![0, 0, 1, 1], ![9, 5, 0, 0], 861, [(1, true, 288), (1, true, 83), (1, true, 20), (0, false, 8)], 257561083794743735110214130101282406400), (3, ![0, 1, 2, 3], ![1, 3, 8, 2], 126, [(0, false, 85), (0, false, 43), (3, false, 22), (3, false, 8)], 223832426737533507048055562832692903936), (9, ![0, 0, 1, 1], ![9, 5, 0, 0], 861, [(1, true, 288), (1, true, 83), (1, true, 20), (0, false, 8)], 169248940358921288902085674968652185600)], []⟩

theorem solution : CWBounds.UpperBound 29 10 14 4866 := by
  apply MomentCuts.proof 4866 data
  decide +kernel

#print axioms solution
