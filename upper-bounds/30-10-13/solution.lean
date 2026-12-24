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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-2162770839, -5244550103, -69619927900, -1166440770397, -2354576702509, -3536647552854, -7862101730718, -160600314805, -2686959895426, 0, 0, 0, 0, 198411331411475], [-853998265739, -3688814089953, -26009750486369, -468295856597446, -986860440709131, -1424200225718257, -3222741954410764, -60226420753475, -1094043536086500, 0, 0, 0, 0, -182426338972871], [-100352556485181, 973696525117828, -7055714753435234, 25998063362722548, -47777130593005784, 66613829816098104, -19854111149503936, 9817254135078760, 3354294220009556, 0, 0, 0, 0, 37437672194337], [1480319980840653, -71038272747014, 11464558448808558, -41810698308642904, 131523650291052640, 68140260518606032, -58382415991944424, 188237396703615840, -28101464172423296, 0, 0, 0, 0, -7978978991859], [7097495991783522, -278643292778819936, 760631591643816064, -235034371430558112, -588019963938812800, -307638295988697728, 153266276134084800, 550562790677103680, 532531735351394752, 0, 0, 0, 0, 146746299936651], [23653806226005308, -233959367756673600, 2341948072809956864, -2630851218949836288, 3313182259051132416, 2804760727936547840, -3938789724137943040, -4342663445797800960, 6273057910681379840, 0, 0, 0, 0, 23116657167724], [-59006928714533952, 419978903539683200, 4267098750461705, -14754814370421487616, -3618257207878471680, 4772110382062670848, 3227905736391437312, -2372661912018259456, -6012119432520658944, 0, 0, 0, 0, -38744661902640], [-256606330106791264, 11545046904354129920, -24139903341431029760, -8677118801553991680, -6173655904919450624, -5967984900122647552, -160267322861545792, 8598883185156587520, 17585896381653893120, 0, 0, 0, 0, -57616550224088], [8191035429932869632, -171835591034241646592, -70941903550133092352, -10987300506888581120, 3568786352667854336, 440145747353257344, -2837526632888912896, -60344344703715944, 11532332068173520896, 0, 0, 0, 0, -53270817812816], [1009000324471994974208, 44457608042451197952, 7824350555955763200, 773456590337480576, -4964940214000856064, -639969710387110784, 2477884052695043072, -4232699368069022208, -3209185840405379072, 0, 0, 0, 0, 439938505164123]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[12133403140841, 21064864440012, -440810686118233, 1725205913088725, -3428825914114470, 4140105206967361, -2647668916084716, 866019144644866, 40110575058174], [-276301093294675, 263351656045689, 33319232762162, 2700374572853029, -9548880306357484, 822891120195131, 12041876611812168, -10570906452577608, 6058153052712924], [-36825387090399080, 78157580534985328, -12998494456309458, 6765181113722571, 228487508924920800, 218045662522276128, 5918747540553905, -143889644790676480, 59665377096783768], [173252403927310848, -292770355424061888, -364770626031080960, 421214410727304512, 161181819040841728, 71953907555546792, 273069124408673632, 120670924860720736, -253060526126709216], [-4225119494269130, 73638451788753392, -304225438905188096, 916376482346548352, 79371117602229008, -793677877718525696, -997416447480329984, -931321263772705536, 180234503388474848], [-734800960916830976, 1215539131353900544, 847986539405138816, 1844624017242454016, 407163585615439808, -337511714328814720, 570733435245920320, 1638713652219193344, 1499319704684853504], [-1609256874298871296, 2972302871091184640, 985365595048790016, 960129996411987072, -544858373951067840, -79240652885162384, 750828960257577088, -745691118961885440, -4277631164222131712], [-962823635769663360, 4887639504824532992, -7917882428260046848, -2292529403072469504, -928350923743711872, -825286884128645760, 235065712869446368, 1356832329357473280, 1358175228241384960], [103860760436116029440, 48236478428379693056, 15878751976207304704, 3242994012553364480, 325008105358904320, 732600839775333888, 904385269727350272, -410876356856124480, -994676060111007872]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[-7227311024653, -18304269423739, -33798543126925, 310359559104980, -203630444197525, -722475358056064, 1163198323093524, -636794595365939, 97845548655968], [-45476280930420, -30536904808771, 98544939591943, 954273416624700, -2088473677256487, 1590844830601245, 222045221207051, -243218246703555, 175601689290022], [-751260129895438, 2094014238013319, 1590146023958420, -7232939843244421, 4051768679434074, 8013838975553515, 7289887453351793, 35783214648423, 5003015388077289], [-546811377170464, -2939066114282956, 8453736454436965, 629582012875861, -1148614565527040, -662384156879529, 6634104104234923, 11896796388229364, -8389083787256029], [-622206742144500, -3845291182719751, -6382430972214041, 49862799150372248, 40332097456378832, 22616481674988456, 7400204402624505, -900765550920105, -4035030014591186], [-22536901194957632, -58748843939167272, 267104161046900896, 24520504609114320, 29079578969669016, -10373091532403992, -70751443025627720, -116486010268491872, 68749221706404280], [-49173963874036144, 107791132135387344, 21640114029375624, 213203368184767168, -58565094915305848, -208036088786602592, -9112009693486274, 436619658825802688, 639670108348123008], [-986674057392022784, 2694674802915438080, 537972049555497600, 298456329357727552, -6311150376055295, -132596419679003920, -134379189164330992, -134742807304002448, -601250469464344832], [17878966562499606528, 5902682382240820224, 2827526942570575872, 854247370023415680, 133754494997136304, 103092753624906384, 207861946274441216, 109540931262473248, -26649531657715040]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[-589894343225, -1446281536676, -4043199599145, 13634214749543, 37793695872260, -109113856464498, 73689112420470, 4307751672103, -12040919112324], [-3620473455638, 86275438846, -10395404224321, 142399125154688, -230409863749933, 42516978068161, 160164890891060, -84489765016386, 6374748439970], [4084308923591, 139465861577333, -347454328114169, -116575936532580, 538327149886094, 311249744909993, 321671757957778, -816677765302246, 513304964122880], [132029313259723, -390416924623777, -474599357304861, 1298288340086178, 5242648958160, -764883232015392, -1309755731640778, -612707862079272, 382876005504840], [251979795587683, -1282332521678476, -1469374156645278, 3687694485977846, 2791009556476392, 2689846306515068, 1479827632731066, 2877290028043836, -718328700460444], [-4376652251921824, 33751909673230000, -45612749113372072, -6291705516681148, -14064306810618522, -7302346091492231, -2184378732350644, 27492819072838944, 22848612901419464], [22770301799668008, -84484564615612208, -6265232215005844, -28138706477086188, -17279723040722888, -5988263059366481, 12782069135977920, 25657096832731744, 66705906218651608], [-27435655825829564, 79713940372228304, 142481221602928896, 61798556327955200, 21520106372790216, -2055768114195971, 3432841354283836, 45019123578771376, 137192308359841104], [3035628587994693632, 731192793699256448, 209143907545775936, 68358173788937304, 6779361453475378, 13628437700335890, 40846031612673728, 20337199613212836, -74340683793196016]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[-42263126194, -2005997852, 471897684451, 1484117540558, -121805589659, -12559942904679, 15234124481709, -1848163389182, -2511182134403], [270236225851, -319388216472, -341316279311, 15029394678507, -30758440228259, 11874692911405, 7498440947119, -952806606210, -2895946202663], [210262174884, -1076450535521, 79290214551000, -85349099472951, -37414088963340, 379498598742, 5382411040352, 89201596332167, -68625047913874], [-6109022256120, -30262594732403, -63851711093830, 160408279606300, 44689449084169, -60755611078084, -56694461196566, 168319112094515, -83178338855228], [3848535836787, -267571741092191, 212754125491344, 45368478191591, -202545758441222, -379145058349810, -351798401756592, -213885107301000, -3675598937569], [89644824667044, 733356359076740, -1921365407406444, -1155866647011778, -1084723214673871, -945683881311693, -504062451817397, 454558396279359, 343831272283047], [-1101022661591224, -8163244129048054, -3638255896998366, -2323670814632396, 275217910426949, 1924226024497384, 1638605693431480, -259818325263343, -1537665962744811], [1518537364817736, -8000174613690467, 5739286396616989, 700051925443968, -2248071200596210, -1943265908283882, 4134218417575310, 14221340976625616, 25915347745089692], [159073341167384384, -14605151382999132, -6016474821010036, -762681643323610, 4854076895684322, 4844810494107208, 2662079808968989, -2390841711182030, -10805024349953308]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, -14754821307, -141711350586, -416146058330, 1104981950243, 1667670609324, -3106850426473, -52038442635, 1064595676523], [0, 35271618422, 69217751689, 2380591097385, -5016444568041, 2417996499106, -364748778017, -788532170189, 1256259181864], [0, 80332703256, -29524225523, 4877050009663, -36046077843, -6832296971212, -3110822064719, 1217069846216, 3624750014572], [0, 339099461735, 15299345286262, -19185168654246, -7639027568554, -6833145673366, 816317285859, -4891935257206, 15317827308642], [0, 8939102853854, -39778117187507, -30415219527126, -25603257805961, -7608447159863, -7484225110414, 51452300072133, 2106303386838], [0, -10777532729278, -42284739043820, 9752630192431, 31805400760317, 24501231211865, 51991582215469, -1246327243551, 78309641780843], [0, -47186273792189, 83075398796586, 28139459930444, 15055839445458, 34032131587023, 17366000145223, 103772310910460, 8218636807323], [0, 4839316135843095, 1056659669656348, 622290887246486, 582182327401311, 615885344566808, 508677182170823, 782206233278790, 404662245282764]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 973773419, 137160912917, 528541572342, -236171058758, -471958734802, 6256466337], [0, 0, -22674526664, 276859605840, -328244014267, 913437538299, -745912415760, -123711767444], [0, 0, 32113488103, 1616530167601, -564524175677, -576556285228, 127298529783, 85066448720], [0, 0, -15040202794010, -1184427349461, -2160358088558, -1478807044296, -1964910291372, 6766430831433], [0, 0, -40379802645606, 35287443648994, 57711461728858, 45603170724886, 51448780683388, -40245302450234], [0, 0, -54406412919692, -28768157153540, -52888646620372, -64943834243815, -37429989107430, -167917427950426]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 23201866978, 33523312458, -102205773339, -156935032022], [0, 0, 0, -10044838015, -359905166475, -251661347674, 85532020092], [0, 0, 0, 641994001873, 201816430456, -218886005955, 280577431525], [0, 0, 0, -7311188537057, 7021415691649, -7866119666750, 5541852069305]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, -41771239435, -71361297057], [0, 0, 0, 0, -133892019119, 78373513651]])
def B9 : ℕ × ℕ × List Vec := (1, 0, [[0, -150974907228774, 28555929387202, -342303716957675, 2659440854688022, -10171780287031564, 13638535295080916, -6514318286569845, 1690654253083570], [0, 1365660843722536, -11152290468885620, 23886676702509432, -51861156573189328, 16485439303485536, 2261371888317300, -35097513371927620, 32431772649976432], [0, 14881464124063444, -15451107523223522, -66133182093505856, -10253134109356416, -99002150742063152, -107898675943444560, -70331523137124256, 8107965085681520], [0, 26539693621577100, 92211337921718112, -111189848191194736, -527983526765557120, 58733927354690072, 148486470090008896, -265748907367073056, -1059606605940454400], [0, 51451132790515728, 54414818969027856, -188848099318787200, 965820619672622336, 948961918784075392, -56964168484044192, -1224656532267523328, -103649068320602432], [0, 30624600024442244, -760355143543608832, 3863993617549061120, 1142791907209610240, -1157801652307933440, -1075094037512966912, -478157383781780672, -1135215758947031808], [0, 2733927540316267520, -6790536056148209664, -1115892565192484096, 352414456588836224, 637641741445231616, 867166191825597056, 769124476041579392, -617002813437665024], [0, 53530232086908977152, 20768068209377955840, 4870667075358301184, -376821290717707392, -349612190954247552, 931352045935135360, 1594612678418914048, 2535947307903966208]])
def B10 : ℕ × ℕ × List Vec := (1, 1, [[0, -362401201388, 3994658360041, -109639997250367, 450443395737112, -660650039309154, 512996318875661, -126606129004054, -5107110608478], [0, 231944794083063, -62695665109110, -2055675815350260, 3346190854929767, -689277366021, -3002639048665273, 1530224112122578, -255291458560128], [0, -105991852907650, 2807316014232568, -6051469161570883, -2307434154134011, -2352649006538888, -5374177473319989, -12597273429248204, 5404952275279712], [0, -226653582380524, -15261925917652792, 72140101949992256, 54444008013028864, 24430072279154740, -11839163257911430, -44945789744767664, 6041831206961507], [0, -28560567035149004, 147152170891332800, -167965857075676416, 126421579777447360, 297413194392937024, 218997671696569024, -64086413652592640, -13234794418471836], [0, -206424761447944352, 652119304425047680, 174841399257315968, -24873697029716956, -153095194332606336, -171107591884236768, -88911136264496304, -601616988131580160], [0, 231931886016296448, -765790304819761792, -324482961362531264, -83065873346319808, 100190277027755472, 19747235398151048, -443182136685741952, -966135865075374208], [0, 10947544388260186112, 3113836870265812480, 864183044326229504, -76801686780549600, -74744043163320176, 156862045366334752, 77509965874297712, -163782978859828064]])
def B11 : ℕ × ℕ × List Vec := (1, 2, [[0, -577010435771, -2569883005809, -9641703357106, 66934801320301, -101704169560803, 46311505398406, 5599158635912, -8483311924932], [0, 21642052301508, 39769107684566, -297505913852901, 336480691787294, 95215114193157, -332267471284826, 41034589069636, 51185273635878], [0, 131699614352249, -1006524678973329, 1215784201523780, 607203527527500, -22850796994956, -583650800846923, -504747305431682, 459677705188419], [0, -540321985679164, 108286491525525, 4249654050976992, 1111236412675209, 294239003351084, -1996733208175288, 9931373011278492, -3931218018128604], [0, -2218783907070435, 7730485168093673, 7196190101076714, 24187327383612632, 26946966437897012, 26180387075857024, -1885500110757530, -909866217991027], [0, 29389275005274308, -115403942557173936, -61346622333512528, -13887672975124684, 21427783453907952, 50279875293920120, 60063528924633232, 50343667705505928], [0, -9384406601911956, 93160586020282384, 35287361282771440, -7337265630738605, -22001875213247260, 2581994342680222, 61791542523387376, 193072418233582272], [0, 1559560959391184640, 298691046385401088, 118459648966826048, 2694902504748946, -10756071171693112, 16721654480382478, -1655228336474524, -90787612094361264]])
def B12 : ℕ × ℕ × List Vec := (1, 3, [[0, -47577569304, -115233845451, -1545781174048, -1181458662398, 13438663199514, -13215783331184, 333338885577, 2584369463564], [0, -438190475113, -4368579921289, -12081026255256, 44896836411602, -18132394896964, -19515381164554, -3035242317658, 7979021788493], [0, 502398509646, -56100181128051, 108744717341830, -2654666419504, -17311641769844, -22802575314293, -37371624917041, 39571457246286], [0, -68882775162053, 22014716871187, 157393910553979, 57303357401516, -18637597999358, -77997258704773, 249495936700509, -214071369090108], [0, 179942402155714, -489786587449618, -229106900239522, -218605975602578, -171462754043045, -47834891267106, 536414060462498, 322301112218723], [0, 2624414333673747, 1497574989746110, 578021367713064, -113963490641148, -477071138747532, -499711050967343, 314005283994811, 293588510573056], [0, 2456272616385431, -1385267946572000, 1854739727453288, 5470209071754957, 6352512259774939, 6183524518436534, 2388986095473168, 1873411293913240], [0, -23543708603764932, 28027800558910796, 7566054020062175, -951672163523371, -3775247873784678, 2085841559747910, 15349542377036192, 33224512981841412]])
def B13 : ℕ × ℕ × List Vec := (1, 4, [[0, -14398502175, -55550171867, -171117606437, 1170210018930, 460836490318, -2443283015756, -49574745316, 991369358884], [0, 30890927263, 34821640041, 2880450200223, -565071362397, -3488680083851, -423756252133, -76879818527, 1740088458178], [0, -215543294973, 273712974629, 4610539581817, -7180537604673, 5347874045093, -2718448182883, -653840696185, 65500390414], [0, 412331210565, -156973322399, -1070500978254, 1492339626310, 3955334499585, 6334647029041, -17025979685623, 10972902312590], [0, 502586326474, -33561992477051, 15148007003711, 11903820616926, 7285606198966, 4840772495161, 862167628186, -4723135324029], [0, -30012331016758, 966506750939, 5610098593075, 2237151728632, -26271587759196, -31741711853316, -64762890429674, -71309523590295], [0, 137369365050930, 660404628477613, 676350254980073, 619841312801836, 332747181963293, 208732942214589, 25516011842238, -214883598314554], [0, -4856460145484154, 250802190323371, 248660573796407, 361136707323203, 462039697010268, 613719683718058, 810814996132400, 898467183957836]])
def B14 : ℕ × ℕ × List Vec := (1, 5, [[0, 442587961, -2053999011, 2579164402, -40343740310, -329762650410, 308152053828, 5149210004, 57327851918], [0, 173682732, 7030500576, 145459234198, 321998870997, -286073235700, -283040351561, 6259436442, 95604583494], [0, -2894067871, 5548774211, 499603807707, -559842510541, -123682391990, -225895983600, 16123499446, 85114500171], [0, -28557192428, -119669844853, -1496944872685, -718762757584, -359798705637, -740200751292, 1123992482421, 1365630443737], [0, -29779131650, -131796464704, -571275054157, -275785689386, 134278514342, -183455130097, -3318486239604, 1883715314025], [0, 365598695371, -7156961605379, 2161902669599, 1290762988797, 1797294555534, 1510556943067, 1297336389088, 2654124163712], [0, 2754343786838, 7683574842910, 4661063806595, 2917625128057, 4752945686555, 3913946928632, 3205459021515, 8111186122911], [0, 693958503637819, -46716249787250, -55785418007209, -36783584350696, -52097040249190, -46096677597650, -36145361628984, -79053242116878]])
def B15 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 218610046, 9172518494, 7343898201, 17373458390, -70651740084, -2476141], [0, 0, 73965243, 7213210713, 40828129900, 80710221336, 25027434023, 410496519], [0, 0, 807559967, 1748029603, 95793865027, -48096899649, -1640355433, -1918892162], [0, 0, -6133552663, 258175567877, -15797277972, -23202321369, 26151560358, 3191882529], [0, 0, -41220485875, 12523756951, -16095426394, 11838073213, 2775206629, -1108538669901], [0, 0, -2528100788274, -58503170306, 23618138595, -793782216, -13161195479, 92960940603]])
def B16 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 1015430598, 4590652590, 16380299693, 17721560714], [0, 0, 0, -5054931675, 13332459352, -22564565891, 17692719058], [0, 0, 0, 3897844607, 34502730169, 7148815775, -15768802062], [0, 0, 0, -148529027438, 4830639895, 24246856003, -15152482484]])
def B17 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, -1949152181, -16534672840], [0, 0, 0, 0, -28344714773, 3341352028]])
def B18 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 331423755254017, -1458654892806494, 2080638865438127, 455412781707176, -2467266553724320, 2072503327518056, -435076193432461], [0, 0, 489531401173521, -3842121901786668, 7110612275461762, -10535057859087244, 1237328784307483, -5843705671839837, 1377848597713854], [0, 0, -2795966894566476, 13300163773495078, 8199313600453809, -37416497092198192, 59404195888481272, 76351486545755136, -19845753816053592], [0, 0, 30485138319030524, -63352969063362392, -94625295732422272, -54188463908034352, -30977297196077232, 23513198814481756, 14054693068808014], [0, 0, 102658664838290192, -235642429586954816, 43909290144052400, 160597932422028672, 195309777049056512, -12164669917677524, 80789597242266272], [0, 0, -30471227283472812, 249668270493704288, 81924423160370992, -45922501761726640, -67892297890194416, 240488665046942752, 1014040006596587648], [0, 0, -3706038776663767552, -1393170467204515328, -305037872132266432, 106496017277517088, 156960469841007040, 132247892739030544, 240262526757086368]])
def B19 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 28308527223198, -62405847686469, -92292994292976, 384184943877392, -411215850539643, 94438814381222, 16850568283781], [0, 0, -413813469490429, 460269936974375, 1001378997715123, -681098831330712, -736781595984537, 1030367922044118, -341639975176021], [0, 0, 94303162962533, -1780214894663494, 1715386619841396, -1223326133178599, -1778829619375304, -2513234479258111, 1210653276244699], [0, 0, -2708233786012457, 2968773137231142, -8949197892288098, -6458729678481690, -5118815323787494, -1867419448666910, -667501245640882], [0, 0, -29290738446250308, 47459285912745216, 14929061735921398, 20829467098243676, 364122867412154, -30177086973203580, 9852261549110420], [0, 0, -52597391981128216, -44453966040151792, 10940534636185622, 20301827388972048, -117536702414200, -55421319678589984, -171481675323721184], [0, 0, -331678624153415808, -175146046907865824, -39471286028898072, 26829198052919036, 62218630128889040, 85450299450574624, 120136046196203584]])
def B20 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -269344771511, -1921565871729, -2543944446868, 18119293541462, -15737157153624, -1567163548826, 4032684802717], [0, 0, 1917076565579, 17577073558513, -40893888419866, 11576853891026, 14598526312438, 6083574270094, -9976251159103], [0, 0, -59027284418976, 132101874329679, 10905862048954, -65156037280614, -99100920248205, 71568464887269, -282251428367], [0, 0, 63824160848381, 344939238395530, -115516368153332, -202523190035742, -146861455545755, -953942419161255, 61883955169515], [0, 0, -3326002122688231, -1517426707065654, -2548214909335524, -1415506440536546, 704337380956257, 158729773529283, 6617627649311371], [0, 0, -2939947636405282, 6383745131696993, 5806004423192742, 6217489125679890, 6302528119732892, -693743470833894, 2897631722695536], [0, 0, -47652094088951000, -13349880439180158, -1751339497336434, 3363756399020913, 767546795643420, -10374121529871768, -26798686948396656]])
def B21 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 43781311299, 140905109960, -1033200421037, -682790245958, 2423379902532, -8509151149, -978933891871], [0, 0, 50178992244, 3224908083559, -1819598299944, -3151257451980, -868294573652, -47466731960, 2435768965271], [0, 0, -618543301508, 2525749965869, -6021053722362, 5995558804463, -1209567687195, 648829146268, -491050931070], [0, 0, 944985838281, 2289789543433, 316860745931, -3612947370814, -4566683056193, 13093513360580, -8861377015848], [0, 0, 7088619600759, 26487742932198, 12515567524230, 1301385198917, -7043675978422, -25951632869271, -27198702613382], [0, 0, 92703642411442, 9360134389404, 8707671218468, 17332332425991, 14550248624258, 14924841241593, 20103750855179], [0, 0, 563204704484198, -886494406685987, -866938319635796, -550203473937532, -665007697323937, -549645934878673, -445125479061702]])
def B22 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 2479587686, 36234944070, 125773941791, 58990732189, -284326691483, 2420432108, 51919601477], [0, 0, 1056031430, 67812975044, 209656229652, -421218769017, 31661349175, 13211004606, 96092525147], [0, 0, -4569754502, 142915857505, -371254315014, -63118336171, -75838254421, 14081129943, 455576996273], [0, 0, -1903698988, -1061688646285, 184138714864, 38954928913, 44986867860, 69999167048, 493814583719], [0, 0, -84198597548, 401247295557, 747962511965, 594552455305, 621843098478, -1703367272169, 721342247844], [0, 0, -802963478845, 1240006803135, 1706897073794, 1560535438413, 1504475177816, 2757660084865, 1375335298363], [0, 0, -12583512833434, -751959219221, -987514166257, -977421010265, -1031399906044, -1116231936566, -967675093812]])
def B23 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 247571086, 1184193595, 1725041222, -903517203, -42464420320, 16378758, -3737457195], [0, 0, -249525477, -2079536728, 9399271958, -60669331318, 1506509668, -118973142, 1212203426], [0, 0, 17521688, -15426167528, -84642351856, -12495618679, -4487655522, 242121363, 10056271804], [0, 0, -1401380059, 174042039986, -17172895593, -6512317132, -5570627370, -4634915947, 111971881330], [0, 0, 21585675312, -204071489937, 74260884379, 24200330751, -31946521745, -13668843707, 328107612759], [0, 0, -5550652513, 457863167, 3940163553, -4146868, -1501719169, 510955596500, 20898476432], [0, 0, -2120502383818, -71123428320, 21482718859, 15727993567, -21391943675, -26719786404, 86049929187]])
def B24 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, -10407375, 249035893, 1710126823, 2037695337, 7275614613, 19224369], [0, 0, 23223915, 385324634, 1295101532, 12018251411, -3683784965, 91500182], [0, 0, -103535281, -1190929610, 18967449476, -3093137282, -3551056395, -116945327], [0, 0, 291033558, 56488695978, 2763264562, -2662006835, -1833769672, -1251352442], [0, 0, 1036507542, -3094085155, -801002479, 1373822653, 292847959, -144552960418], [0, 0, -562909939218, 2984584145, -2825900787, 1157056863, -556438403, -4074664127]])
def B25 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 65995060, -779789786, 3745039913, -925689647], [0, 0, 0, -104460678, 3078212263, 1492399673, 3437268620], [0, 0, 0, -2999630368, 5424772858, -36976046, -4933208485], [0, 0, 0, -16905338347, -5456394817, 219088721, 4277533131]])
def B26 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 1462004211, -2128532045], [0, 0, 0, 0, -2520127586, -1730975652]])
def B27 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -39352939808225, 351451333741331, -751237282262238, 360804059227284, 125431472079719, -122391243098720], [0, 0, 0, -353041581815830, 908956988892516, -4558831849219, -1135278769788993, 612241391386826, 32300391945903], [0, 0, 0, -2103474881680558, 11727526295326572, 15404073279806170, 14039867884141756, 8080171208026682, -10527978494119928], [0, 0, 0, 7197099585886504, -26810980168332212, -7078649977414715, -8371602703536893, 29952668557091212, -29836586590170636], [0, 0, 0, -35593505832848956, 11517915585392386, -6267615467255435, -30531291718592820, -89097842879670784, -98326685598271680], [0, 0, 0, -353311556227366720, -108345398546296192, -6367167662860554, 52958357198757288, 52554769047922616, 51544370714589944]])
def B28 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 7357276853933, -5910069215003, -23804070901588, 27537399001466, 2909316792604, -8003986394765], [0, 0, 0, -77546900513674, 340159372935067, -151931053633048, -20013219943736, -37211632749652, 47014781000236], [0, 0, 0, -34927454898217, -65368512073225, 62761295866083, 199490948264391, -437445390525766, 356844904131122], [0, 0, 0, -157930299801429, 1017987681273658, 1924262191733984, 1951763445298302, 1569882597018116, 665941450646476], [0, 0, 0, -1368452645058068, -3874247940292270, -5904426938941264, -2967292696589877, 8233249498188293, 11946546304104144], [0, 0, 0, -42690904442125624, -9129061971464614, -1933649591523754, 5433361041208809, 569895378770003, -7849594292846644]])
def B29 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -49539455193, 1695889897532, 3332791706, -3523162912974, 133796444001, 1572696690896], [0, 0, 0, 3337135775104, 1854879714251, -8357994521609, 1962488825374, -501978464865, 2561736397144], [0, 0, 0, -7919294273888, 6918358753259, 1582959060651, 5200422126695, -9076466118461, 4709086875029], [0, 0, 0, -17463967646538, 11119767438196, -6753526112515, 3744034047051, 21580569358564, -5975157322362], [0, 0, 0, -107283948663497, -121802021753456, -75527537419148, -51999459156678, -34635766808915, 14580894043103], [0, 0, 0, -10552246514173, 485563817388730, -412129198873685, -452769585535936, -717904316675585, -1476279542585779]])
def B30 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, 64320715137, 82905009465, 62545671751, -385177555790, 1638035331, 153338784432], [0, 0, 0, 1577579735, 196055752358, -468781764376, 48449697733, 13284338650, 206110745877], [0, 0, 0, -45849696489, -708721266719, -54549878661, 45756879897, 1300951054, 539588727400], [0, 0, 0, 1493226324366, -942930519664, -933388771463, -563416572465, 857772186692, -1160259446113], [0, 0, 0, -1214583422231, 187034331324, 217912130454, -50947747228, 2743017858078, 162191463153], [0, 0, 0, -9102760409915, -3433544162071, -4410204223838, -5094626510004, -3228019305059, -5289300576131]])
def B31 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 1339175022, -827881394, 2335673197, -44864480910, -20178064, -2401755676], [0, 0, 0, 2551543997, 5362694770, 60301711516, 3272647800, 71935366, -2916498241], [0, 0, 0, 532717913, -87989279056, 9019081407, 716754297, 1487313691, 25996356008], [0, 0, 0, -50714498930, -56275952129, -2480409406, 9493213963, -4394480679, -188586479154], [0, 0, 0, 325133160055, -24553513565, -15762699521, 13450429074, -160643243746, -75479767307], [0, 0, 0, -181990027635, 9396647492, 10416650451, -7821688151, -397228606127, 54862102214]])
def B32 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 279966753, 666468796, 1862158685, 6288486461, 54900615, 286100182], [0, 0, 0, -166886192, 1231530363, 10835166657, -3365836995, 41194225, 744162808], [0, 0, 0, -2223971229, 18153698621, -2067436780, -988792935, -79420789, -4907263837], [0, 0, 0, -28085383689, 6015994119, -3606367994, 36096348, -1974886116, 36527630958], [0, 0, 0, -50069091752, -14627895155, 4363163451, 3851052230, 23123114048, -34410844821], [0, 0, 0, -21814343900, -7862117825, 3005063871, 2527689616, -82424055551, -19639865550]])
def B33 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 130866086, 856792, 122772287, 1842931622, -12718436], [0, 0, 0, 191786708, -408478672, -2595928389, 159497519, -1309078], [0, 0, 0, -2280992, 4111773414, -644644973, 41643364, 64926418], [0, 0, 0, -12466712719, -142027340, -840821175, 938619788, -393840702], [0, 0, 0, -743940992, -383652663, 6694207, 219541831, 24196141797]])
def B34 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 19078364, 8903257, -328828373, 457565561], [0, 0, 0, 28602112, 405061181, -521262738, -383678402], [0, 0, 0, 58655295, 1134709248, 590612906, 399917828], [0, 0, 0, -4308863624, 248261629, -112622876, 93892847]])
def B35 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 48952793, -296802925], [0, 0, 0, 0, -464676045, -76640722]])
def B36 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, 25517283467637, -68802958723729, 51302880845132, 6472089221623, -13705345000667], [0, 0, 0, 0, -127381644519755, 161404961481473, 491388442204565, -854946731667172, 388226544997783], [0, 0, 0, 0, -409637991016873, -1263450626114478, -1509024651247883, -1369715177223972, -715482767338609], [0, 0, 0, 0, -6278679691360243, 4620067275763179, 5716052203104213, -1312634039049876, -14106517354242258], [0, 0, 0, 0, -32634142258135804, -10862672740522040, 3458781754866206, 9993901359646942, 11439059357847850]])
def B37 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 53335360436, 3979078891155, -5846606736365, 80869960374, 2013932258609], [0, 0, 0, 0, -12483485629930, 10410546845644, 6064019338834, -1836661748584, -2560219636269], [0, 0, 0, 0, 7374013718010, 18882820281, 9763351152781, -60340956082728, 30534201521780], [0, 0, 0, 0, -878082303083239, -769636726395994, -518941086878195, -169172827170527, 44149763785768], [0, 0, 0, 0, -640285616911366, -208950580115402, 1082368199462107, 1866423652754300, 3497051241942338]])
def B38 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 188722587776, 199162458963, -644567630632, 19443448206, 241207474224], [0, 0, 0, 0, 134055838316, -844548260545, 53163975884, 3394456964, 734242262439], [0, 0, 0, 0, 1376471965098, -846201037632, -303376405789, 180438047006, -1203506738949], [0, 0, 0, 0, -1807164356111, -894991785636, -937208568532, 3686292714105, -648682424906], [0, 0, 0, 0, -5440845286168, -3927262158628, -4161473992670, -5241645998508, -3198334424708]])
def B39 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -1339429469, 7952471888, -59695125242, 148518557, -6189769715], [0, 0, 0, 0, 13227338351, 104930002957, 16178908056, 22304509, -24082126641], [0, 0, 0, 0, -3814332909, 44463923438, -12951796112, 3462229483, 182943870219], [0, 0, 0, 0, 277725323321, -30391864991, -11560702997, 240022044, 12354147292], [0, 0, 0, 0, -284751203, -2997096651, 2326278790, 631678103198, -11067375592]])
def B40 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 666961362, 951421082, 7274521722, 39677610, 496511455], [0, 0, 0, 0, 404943523, 14956037659, -2044376611, 136602712, 738896901], [0, 0, 0, 0, -29289137679, 198918926, 1549221287, 446681368, 16229032127], [0, 0, 0, 0, 30991338528, -4094759037, -6000928051, -46138272653, 57824149399], [0, 0, 0, 0, -27470008135, 4610968940, 5624821690, -79719210703, -47975446754]])
def B41 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 19096901, 125756374, 1733045809, -1239214, -162029654], [0, 0, 0, 0, -555557999, 2676873984, -153901877, -7344708, 366072666], [0, 0, 0, 0, -5555438927, -1111637352, 118039849, -84991678, -254356911], [0, 0, 0, 0, -159833554, -1281461555, 987007467, 18365237, 9543327866], [0, 0, 0, 0, -256435498, -967102, 11417864, 16904418232, -38136536]])
def B42 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 85351306, 172921577, -408256501, 862910], [0, 0, 0, 0, 145543440, -530302387, -194172969, 6982755], [0, 0, 0, 0, -1077130501, -184652414, -303420349, -9790991], [0, 0, 0, 0, -54534563, 41319956, 16080731, 4721870156]])
def B43 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 11065251, 8449093, -108846282], [0, 0, 0, 0, 11209777, 144762043, 12376601], [0, 0, 0, 0, -310682693, 26581873, -29520431]])
def B44 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, -12550333, -69586524], [0, 0, 0, 0, -172905558, 31184519]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -11411602287713, 21324612705822, -2551957557107, -5535808843856], [0, 0, 0, 0, 0, -8052621681140, 6057209546700, -66582890024872, 70627018392610], [0, 0, 0, 0, 0, -2839540887673750, -1391432819232798, 497192208605239, 264303183276162], [0, 0, 0, 0, 0, -320891316553557, -1872505470416450, -4755638661029458, -4359323546906007]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 513767583843, -1733560538921, 40420574657, 1030436519579], [0, 0, 0, 0, 0, -5149388699722, 545761492764, -1038532936436, 3526347918666], [0, 0, 0, 0, 0, -5780941452344, -3107018466537, 16827937591421, -3004881071162], [0, 0, 0, 0, 0, -181876949023516, -221675411457227, -152740454049604, -276262926206406]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -65012485058, -178696114377, -818913480, 18838413529], [0, 0, 0, 0, 0, 376628842001, -140447315872, -15890439195, -33167631220], [0, 0, 0, 0, 0, 77620681352, 42283719403, 63901089880, 671743360456], [0, 0, 0, 0, 0, -38605920811, 36994271684, -1555250536987, 150078992601]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 3059686994, 16842717101, 179826078, 2171221282], [0, 0, 0, 0, 0, 48267098085, -7208242698, 1032522618, -12187377859], [0, 0, 0, 0, 0, -16909187432, 8601610341, 174035265907, -57310486558], [0, 0, 0, 0, 0, -44857287512, 35332759923, -73539968913, -204781530117]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -65861166, 2789752796, -8432228, 120050090], [0, 0, 0, 0, 0, 6371998970, 109413013, 97965308, 960083295], [0, 0, 0, 0, 0, -1617481504, -506093093, -467640476, 10840492948], [0, 0, 0, 0, 0, -553855005, 20605400, 25866571647, 1034162741]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 168344717, -472671777, 3479265, 43459093], [0, 0, 0, 0, 0, 974291962, 337820777, -23935346, -97914630], [0, 0, 0, 0, 0, 242745412, 458541542, -300765047, 4070981830], [0, 0, 0, 0, 0, -115643074, -108013539, -4845337181, -338912724]])
def B51 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 3242007, -103077421, -490830], [0, 0, 0, 0, 0, -171658516, -5403029, 839619], [0, 0, 0, 0, 0, -6952077, 6354694, -1380446387]])
def B52 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -11885972, -30597543], [0, 0, 0, 0, 0, -56779306, 22056583]])
def B53 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 20517217906791, -68001456379396], [0, 0, 0, 0, 0, 0, -240116318732287, -72447254760556]])
def B54 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -785953188527, 974899010], [0, 0, 0, 0, 0, 0, 10125489514, 8163061696433]])
def B55 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -66406111782, -1474801139], [0, 0, 0, 0, 0, 0, -16321256152, 734899866510]])
def B56 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -13324548623, -43257095], [0, 0, 0, 0, 0, 0, -316245005, 97413430056]])
def B57 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -2201166820, 48003488], [0, 0, 0, 0, 0, 0, 280581725, 12865881359]])
def B58 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -203345158, 990327], [0, 0, 0, 0, 0, 0, 11816427, 2426281510]])
def B59 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, -42341884, -173207], [0, 0, 0, 0, 0, 0, -2967534, 725440264]])
def data : Cert := ⟨⟨1502178158329577887937509388613489559, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59],
  [], (fun a => Int.ofNat ((37459511778596727480858760720167552241610157407505602136444411679432305801155418061132988075787824245754479654842462229497532330382441648947387000830117791272003111010005741548957439571653467416060532410277667342029780135113524684103021936763580951100259102358795119198102528619802845771270452894070184981921785391993352661658551470693704076924599359916848313472042285146762523463358337597192368054985239267884077466899496991616127802932101005443762817192632878924117459036569238664688687262242171836340174022784394611022910511368475141163840438272 >>> (130 * (a))) % 1361129467683753853853498429727072845824) - 680564733841876926926749214863536422912), [(2, ![0, 1, 2, 3], ![0, 0, 8, 5], 1, [], 5060089601341523479915779178131842138112), (7, ![0, 0, 0, 1], ![3, 10, 0, 0], 1, [], 432553074506777718633276564420274683904), (1, ![0, 1, 2, 1], ![0, 5, 8, 0], 384, [(2, false, 129), (2, false, 36), (2, false, 8)], 228215491565367148716451569556671954944), (1, ![0, 1, 2, 2], ![0, 8, 5, 0], 384, [(1, false, 129), (1, false, 36), (1, false, 8)], 228215491566139463420526002813500653568), (2, ![0, 1, 1, 0], ![8, 5, 0, 0], 4, [], 97899210514137610720039349808615391232), (2, ![0, 1, 1, 2], ![2, 5, 6, 0], 4, [], 97899210514137610720039349808615391232), (2, ![0, 0, 1, 1], ![8, 5, 0, 0], 998, [(0, false, 385), (0, false, 129), (0, false, 36), (0, false, 8)], 153832222913897602560862452146031820800), (3, ![0, 1, 2, 1], ![0, 5, 8, 0], 35, [(2, false, 8)], 129593177771626712120955942637974585344), (3, ![0, 1, 2, 2], ![0, 8, 5, 0], 35, [(1, false, 8)], 129593177771626712120955942637974585344), (3, ![0, 0, 1, 1], ![8, 5, 0, 0], 998, [(0, false, 385), (0, false, 129), (0, false, 36), (0, false, 8)], 78323011883587814584916454474277453824), (6, ![0, 0, 1, 1], ![8, 5, 0, 0], 998, [(0, false, 385), (0, false, 129), (0, false, 36), (0, false, 8)], 58713689681959850383394049676692946944), (8, ![0, 0, 1, 1], ![8, 5, 0, 0], 998, [(0, false, 385), (0, false, 129), (0, false, 36), (0, false, 8)], 80337754896500064583476287551519588352), (0, ![0, 1, 2, 3], ![0, 1, 8, 4], 3, [], 103398620128878533271539333646717550592)], [(1, ![0, 1, 0, 1], (5563), 2950, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -1), (1, 10, -1)], 395548731844630594249913475977445376), (1, ![0, 0, 1, 1], (5563), 2950, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -1), (1, 10, -1)], 395548731844630594249913475977445376), (7, ![0, 0, 1, 1], (5563), 2950, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -1), (1, 10, -1)], 2005776105835618642341739584804618240), (7, ![0, 1, 0, 1], (5563), 2950, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -1), (1, 10, -1)], 2005776105835618642341739584804618240), (7, ![1, 0, 3, 2], (10069), 6764, 840, 9, [(0, 1, 0), (0, 1, 2), (1, 2, 1), (1, 2, 1), (1, 4, 3), (1, 4, 3), (1, 4, 1), (1, 5, 2), (1, 6, 3)], 621311346957704292583626779289190400), (7, ![1, 3, 0, 2], (10069), 6764, 840, 9, [(0, 1, 0), (0, 1, 2), (1, 2, 1), (1, 2, 1), (1, 4, 3), (1, 4, 3), (1, 4, 1), (1, 5, 2), (1, 6, 3)], 621311346957704292583626779289190400), (8, ![0, 1, 1, 0], (6300), 2100, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 49936767945317598702013177210601472)]⟩

theorem solution : CWBounds.UpperBound 30 10 13 6656 := by
  apply MomentCuts.proof 6656 data
  decide +kernel

#print axioms solution
