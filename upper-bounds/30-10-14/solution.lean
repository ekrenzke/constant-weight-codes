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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[5499315077, 363065126, 384840456, 430733813407, 3127062247264, 7016523314676, 8980777737950, 19526476257338, 413689609426, 6187863012535, 0, 0, 0, 0, 3986980675], [-11747475164, 43377153371, -398058915011, 7749922514581, -54682500240683, 112168206653254, -170439363305824, 51011266827615, -21742802001705, -12245065732604, 0, 0, 0, 0, 25830995653], [1515388605017, -4849598420280, -1934767471915, -19059610818178, 125746590565716, -591715266350138, -255312701421508, 294289785287234, -740161660751801, 100102134146521, 0, 0, 0, 0, 3348750635165], [116625037962057, -264847558006816, -415623382515739, 5322098523062707, -7271342097781956, 3186454792430473, 4227194719296414, -3150597132489604, -6097163105003398, 3905104932217672, 0, 0, 0, 0, 490221240630897], [-8355200522630, 12062083071813, 25883769781808, -266129976439880, 356378948619069, -119961922729518, -191436177604571, 132286775570005, 332774151622222, -198478321266283, 0, 0, 0, 0, 17206477352212104], [-2957273466555356, -20508180572084672, 170618163202143424, -219333678616867328, 251736624968483680, 291919554533920576, 108091677698078864, -137711939998524048, -296984459648428672, -145426789998870912, 0, 0, 0, 0, -487283664545101], [125602522406544768, -2002642262764244480, 10017676646835300352, -221366009661506976, 4767473924922226688, 68141531491547584, -4169200789321463296, -3906003863358223872, 2759555307017361408, 15720580607151134720, 0, 0, 0, 0, -3684210553261322], [-80117348306561520, 5264792006849770496, -30285853137932500992, 8896498981604050944, 20728681660353802240, 7445210865587420160, -4066482160754786816, -7824937116849145856, -2802467320428518400, 11246492900443965440, 0, 0, 0, 0, 852993239953346], [903410271127686272, -5416043760147186688, 17385284067378395136, 42486812885767462912, 18233912720858177536, 253688561832159200, -2034122134441626368, 2309424192100180480, 1130818383008691840, -16872307337057531904, 0, 0, 0, 0, 2449070635395078], [240905102038977544192, -701223536610250194944, -136279344601209028608, -41586294108156051456, 918976994146302464, 2824693923782793728, 81646290172997808, 1370026043372824832, 4164277867738429952, -5657234524174475264, 0, 0, 0, 0, 15589108056186014], [7789002033540093706240, 2593696864701678878720, 426206356651505221632, -10296808057629057024, -646897113696184192, 307238497489412480, -557520189279943616, -700987441850020352, -2765393576688736256, -3200381708141924352, 0, 0, 0, 0, 1194876457024127744]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[374355384147, 3858832209, 835102727, -11880530129354, 30489001769141, -22906325091228, -13660470926000, 28636246039533, -13173553920645, 2942761458739], [899126886943, 45290624524, -177923582802, -9506735747289, 10128894499692, 68307306936094, -85568799078338, 14599202076739, 26643189872186, -31746752406737], [1476231106006, -8836232130710, 25013743260780, -136751478122838, 143448301012522, 516473883780634, 339696967189495, 177125573601033, -404487109203102, 24256125796217], [177244334846557, 2674689785290676, -7862660277828928, -6437181102257447, 27130095774747388, -6109159884176670, -2178920785076432, -42951483603160424, -19130677529631016, -32442322286143472], [14032633279947154, -31876628578040548, 96482811817557872, -317767691870185536, 724536924424347776, 156038864127640544, 585804872610726528, -9776976850613452, 1055904763909906944, -35417525861726088], [-10190492326731070, 121545306203384576, -359551901629567936, 423454856481058048, -479290941034412736, -259992382682322880, 583934649823009536, 1014827493199340160, 155999168745746176, -1813540612657889024], [-346695033462096064, 1261626433595136768, -3892011486085373440, 9800400691947229184, 4453295691693688320, 1470597932711769344, -6594675086102054, 367318998089834176, 147926455784408864, 1974870349378777344], [-1196536762368261632, -5788603817499499520, 17243505502555209728, 7133829295563346944, 2418214892205584384, -356944682249660160, -147080185719030848, -206386856426932896, -1214747717310368256, -2989468402606701056], [-206583578239338905600, 46229544673606107136, 6016242629441073152, -10559375914386077696, -1275175756396682496, 287840709620640800, -698701167373929472, 237728349819331200, 1667634854347021824, 948064201393912320], [-82459537200068853760, -353875542878233231360, -122120209497308725248, -5386576342536513536, -947514518758400000, -257972929386068352, -262693250338288512, -62166617985392520, 781639190890626816, -64718260665239248]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[4179049393, -49708794, -5364486, 31819441032, -528241470811, 1431442779681, -1617176865342, 727331353850, -19258995691, -71357190677], [-7903295923, -768253195, 4252181758, -1258534480370, 4817411422795, -5265887063803, -2786183403278, 7694403146670, -5775643033021, 1271262158639], [-187016642981, 1269883973650, 526305439608, 37659694936767, -89115115793640, -74007033894056, -25345988244789, 20011853119222, 16315195509262, -34125387338250], [462225342830, 11425160551923, 12516282064544, -67419642847678, 4317064390621, 38016450331494, 74878140323012, 82089815906013, 20522815953439, -165168862326848], [-6069005549377, -5170016778397031, 2285549851941106, 8738696903337230, -7862420218040245, 7016140116201029, 12713233371301432, 8834137541335910, -7712042889396400, 6853743480122549], [865692288005482, 44178340215882968, -143198005112171456, 133015171655504336, 20514195693394916, 34710535038770648, -23508716190179896, -133850807797942800, -246119830608375104, -161325891036504224], [894717803091792, -94627231623093520, -245584486896266208, 510207306031709376, 338857612384132736, 20029883088632472, -184357232134235, 186273109212150688, 383716887973805312, -79772358132396496], [-1418152535296370, -795244485692204800, 734869030002298240, 195498404778528032, 205060464853974624, -41434657274387088, -188994627654394560, -230593506899372896, -114720641060459616, -297842644490556544], [-210612065992561856, 5215727172235401216, 4609775855639907328, 2555839594941451776, 978326494682814208, 322657217807896000, 28499108380933800, 3618963554764728, -91786577935732560, -230589866355617408], [164439928476963209216, 3044488737597233152, 3144562373966746624, 1539902234593230080, 465745878260741696, -251475523368343520, 43952632431273952, -58540134795524528, 9837908007767000, 226849889540475296]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 36247911, 1588626736, 67946947149, -64102685793, -544388022113, 917842590469, -465054602195, 30826733503, 58013114964], [0, 3144311765, 11874597126, -452298985605, -204170091124, 1874752870477, 12359934664, -2167698691938, 1006946872905, -211419388789], [0, 130449492603, -55359779037, 721042765913, -9007167334093, 5291252814723, 5169538850120, 4628363908295, -2408534360795, -4549525520781], [0, -12951142397389, -85930325605538, -54346176605214, 101228543648624, -100823173607008, 114723778528100, 341440505561982, 855366529495138, -300730562909529], [0, 302419715617453, -1745308752606997, 3570899752119260, -712250885402817, -32726166227671, -628886695334036, -495279818901458, 575065946484175, 445010536964330], [0, 4790327264224548, -14808504381689510, 7144466831687698, 39093067505576256, 32165524598870912, 29523444017078012, 17863374966421204, -6956973211205425, 16865754208482224], [0, -12241271041124014, 40561462311292288, -3398425233015130, -44495967678876936, 10247917910934950, 5955106242899633, 21404759526336364, 38373064005199640, 106856313714707408], [0, -116413821154509248, 408127432321538432, 250940876499969216, 116530366447735584, 50716028557579608, 24345838147132284, -3866718290170477, 3944459716802204, -118614179319978864], [0, -1505957929355152128, -400007750538255808, -54772377597588856, 7641665199389386, 18569784276533972, 14675565577937108, -7220299879443466, -63429970533422592, 2384496351752469]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, -16688371, -7621146969, 17159944958, -49986560626, 117095562132, -76796162889, 961623809, 15760197891], [0, 0, -5879737, -9104083387, -40081880535, 134716110445, -27031543798, -130296947443, 38784509422, 30081242788], [0, 0, 1002138381, 465292096395, -675408859538, 13274282781, 207002004745, 173436178144, -155459301155, 319114077689], [0, 0, -25135712894, 844860249734, 24479395346, 667011534743, 914203866871, 631538615935, 1689952629631, -1320709295825], [0, 0, -132266503702199, 302387704865762, 104007020358092, -126939253787651, -148580815488623, -156189471379164, 12562499254044, -27687215433030], [0, 0, 262330585149936, -2251450055480791, -3839562802466506, -4061469548697780, -2160641933731213, -1355510486203377, 4005580754354200, -585953650591623], [0, 0, -1283677146403990, -1266880581717117, -7830763959808282, 309234153052207, 449201945328624, -5006771024282469, -11922470106696210, -18113916057037008], [0, 0, -68468740735825384, -17323799938489110, -5702619229102045, 5366506283239107, 7111607490452409, 8837283757197572, 2260437117673273, 4866568502332520]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 452615031, 3055185168, -2780088667, -12512009458, 15253460652, 233059686, -4559370706], [0, 0, 0, 2451524114, -4072635074, -21979984826, 24853186864, 14115681278, -4238461850, -10278805710], [0, 0, 0, -9209666985, -51650219973, 52897780575, 13637651140, 11381903899, 45059235180, -64822420597], [0, 0, 0, -25651598546, 181980468670, -41841286755, 10614613242, -67445783837, 116847110011, -103887842027], [0, 0, 0, -193548912086, 136330718766, 171285498445, 103175542508, 90112602233, -171029040245, -22709435643], [0, 0, 0, -283736719184, -165564884603, -223137011464, -212335812782, -252583751295, -258534992759, -278590399177], [0, 0, 0, 5682592062531796, 1349171371408809, 1779585258739002, -132685686857299, -1156706477131243, -3822062633711622, -3317955859493557]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 752294835, -4012172307, -2620394797, 6340848373, 289525265], [0, 0, 0, 0, 4561722720, 3886104740, -9446737017, -2033852857, 1043547757], [0, 0, 0, 0, -27146921347, 1160673025, -11686327039, -1161550495, 6292141283], [0, 0, 0, 0, 12663528592, -13443530200, 10873268693, -8969795169, 75654541123], [0, 0, 0, 0, 31266942258262, -694394808026221, -178890886177119, -509558075301115, -163328864279555]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, -728546487, 283015560, 1456301158], [0, 0, 0, 0, 0, 1232684229, 3020321209, 29712170], [0, 0, 0, 0, 0, 40893172859302, -16923342797466, 23746562707621]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 0, 0, 1770830905]])
def B9 : ℕ × ℕ × List Vec := (1, 0, [[0, -9995467152, -41105308966, -5155936342620, 18223167845995, -20777428706411, -21489445081292, 51316822652355, -26491313774705, 9085426098409], [0, -11530483137, 69862134023, -5625670513903, 36748138886446, -61207056644004, 49259932748291, -15363578816068, 2805615836832, -5403432089933], [0, -2809456917829, 3309419533725, 118942911508869, -140711241547189, 266051009529356, 556817589276605, 425981165127536, -41134498066071, -250794545161408], [0, -5388352895214573, 6632896728796533, 12539927907224518, -33302565409061292, -34688676192638516, -6084918184776005, 41988798624111680, 98297430765681152, 29667891416590528], [0, 24984517184257712, -28558102150881248, 102218688294014240, 629397671641115776, -106259583830653584, -819851606285947776, 136061277320954720, 697449242503544704, -2121568434961627648], [0, -91279163404072192, 84110089065671840, 1343741509730999552, -2999898827659152896, -2095657603975933184, -363131932692189888, -368154403819650304, -1474124106059009024, -1090361588803173120], [0, 947758301563913216, -452429741400217408, -16271170108080119808, -5796989245172679680, -1283230906093859840, 832662072809413120, 832905537947736448, 226709667181981280, -2616030842047892992], [0, -25041280165977300992, 46137189265362124800, -3195397489720242688, 1381595139498745088, 1437272515723470592, -59994865286942144, -1087899668014346880, -2189741991566538752, -1498459058249460480], [0, -231305679102812553216, -126410196667977629696, -9674379661615222784, -162145417220226496, 1321136600838969856, 391173874961528896, -721764324080252672, -1481264637382357248, -2287166750049776896]])
def B10 : ℕ × ℕ × List Vec := (1, 1, [[0, -1704712928, 6748228980, 226966102703, 814655212998, -4517620632706, 6112309859102, -4611041058066, -502155209580, 892697781542], [0, 797538218788, -13396440505933, -1400590357694, 87043807428653, -13142647625712, 89733391570574, 150118704718642, -81962430245341, -30589505266876], [0, 127334007862246, 2465951877293, -434980664061856, -849857791589520, 2478551482822711, 1684694281631960, -495515620827085, -88106978466558, -714729037893829], [0, -15609342758165176, 27357261158668740, 23089837146786904, 15727482359962618, 16686676587452972, -7570930087130704, -15015383518122074, -33937547357960276, 19174653447016192], [0, -26332693031852780, 64803285186412376, -82698134416664928, 256400204361240768, 66853681620115016, -869853602824033, -47331606549509056, 171028385015732256, -17496500663272420], [0, 90451938660897536, -224684672434987968, 2797757713316398, 184928982139034944, -34116553350992124, -208744120345435904, -289697658184798592, -303885334221205376, -578292282666726656], [0, -148052467858399968, -47967737145033848, 1007293212634371456, 4520822529618235, 25414954115925176, 144118843201147968, 100089479314962880, 459062389555650688, -343094447476750272], [0, -343777957213105152, 1078220010100427136, -265645139308537856, -361176131034551232, -336555027410814272, 26027486066451372, 150746833999381152, 55032473121219536, -683452992131458304], [0, 23067167630994657280, 9010228836691787776, 3882790797923498496, 1282857249929178880, 155474034790583968, -101865697738617392, 198414668124824608, 126165545751160256, 398154740586404288]])
def B11 : ℕ × ℕ × List Vec := (1, 2, [[0, 527934927, 393043633, 188925638439, -293329921170, -406515557358, 1085576829592, -683129050552, 98204576542, 5945074985], [0, 5641183471, 16671903854, 148273102400, -1376543037262, 2748077714093, -833018556378, -2073763394585, 1801498156559, -660172916726], [0, 50421919475, 85266837570, -1835378022496, 4108620417051, 3036285490197, -108972277015, -4997347606587, -5464439043616, 4586283370253], [0, 4346601399321, -387517776859491, 638126568862324, 534309483363715, -949907455603906, -911617541993136, -908548977424998, 215632824870986, -341980954876350], [0, -478235222210444, 133462577753836, 4404681542605801, -1209832055477524, 486498908682680, -391536572909817, 874755546150394, 122618825306825, 3617180420934252], [0, -576601947928795, -21560129461278712, 26735658042397388, 48073036253916736, 27089224503234940, 25556909582898088, 12875604380347148, 12655706451204948, -20177950564526424], [0, 3774256259983834, -33942896393722860, 42445252583441368, -50054464359743576, 19728507616021148, -4136888731876542, 308731275799464, -97477425756325104, -66547790544697272], [0, -125021988948624192, 633194305896500352, 171161727089540544, 124487634564803792, 21076394783158524, -4456898771461253, -37986021613608576, -75029166694436400, -198268142409883904], [0, -4473127038019606016, -754470221809436160, -447947793481089728, -123834305599207088, -45336741700477816, 8598563930853194, -37563561100925312, -22495885609850088, -42636639263500872]])
def B12 : ℕ × ℕ × List Vec := (1, 3, [[0, -4758776, -17713344, 1566340707, 27974288461, -34384815156, -59517418196, 96882421410, -4907679056, -16247630198], [0, -59634058, -143865086, -192119534309, 219238396234, 207710005304, -212184744160, -98122274721, -121730880508, 148318667488], [0, -1995834143, -1673788118, 137891176127, -345824618398, 357196168556, 197450484742, 357939640758, -566302927390, 244051031166], [0, -14286529343, 11022441619, -10924631988, -635405123232, 1102199231739, -504968610585, 216970195311, 813352989069, -529788742485], [0, -599962815, 22487670184, 649799816228, -1170701776114, -687583562113, -1676772786832, -1054399413156, -963354743093, -351894289348], [0, 2262027318805, 225180568510814, -363486724031535, -281416429994540, -159171946257420, -33853865213567, 58582439689836, 117358617531119, 254921783980537], [0, 51839018362960, -3845539663080712, 16891556362600832, 770613292904442, 121671718085403, -5658351532340473, 386540220952443, 11584099285635636, 22235112641177820], [0, -583125675084365, 76055992368512832, 25707092345058056, 16112093470371970, 8600218581859034, 474739976068334, -2765403888364606, -2364391163558700, -5578757644361145], [0, -1029402907616203136, -5544406178402244, -3901967151574980, 1024309502276783, -8302279573075287, 1748326150315024, -1299694583224343, -1041736412366712, 5425459933155239]])
def B13 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, -1128571, -465119028, -1585751081, 1551641657, 8119756605, -10737300217, -328646948, 2563382639], [0, 0, 219445, -723386529, -947619139, 15989559183, -12937807221, -5906203974, -713056590, 5754740458], [0, 0, 6644409, -1090324374, 30702333779, -19563820599, -13310067058, -13735003144, -2219610984, 14981516463], [0, 0, -20942307, -53373704456, 51061451488, 41407521538, 39447274791, 32805179243, -68679433303, 492111228], [0, 0, -38126644, 91228438379, -28034524873, -11544062146, 4414530534, 18027811908, -87148581859, 56555157529], [0, 0, 884309996102, 8941763461646, 10848559387105, 11161797209575, 14676056343560, 15715638022272, 23953927513801, 23989352949607], [0, 0, -23555793914273, 55865214123282, 43817132267662, 26850256921668, 8158056662654, -11756709534050, 4043265338541, -53589139572338], [0, 0, 15847222765714578, 2288900373931290, 1762897690116648, 1048289950654504, 233824706804137, -615718825838313, -18249868725996, -2443768193145947]])
def B14 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 22476191, -279371288, -22237130, -1968589340, 2503524704, -37726156, -151440675], [0, 0, 0, -92418871, -981192124, -1924329435, 2390487674, 1693224720, -134180518, -970447818], [0, 0, 0, 21436904, -3446069638, 4260319477, 1412358057, 752631063, -81505824, -162243057], [0, 0, 0, 290733224, 7326265574, 4579335151, 2087003704, 2023557159, 204253626, -7872248071], [0, 0, 0, 21585447, -3720347958, -1689058380, -1973206540, -1860746682, 27081179504, -4742829894], [0, 0, 0, -37527658825, 11156774219, 5587955416, 8297789837, 9276480328, 6128798671, 16990941944], [0, 0, 0, 2224231487953, 1338566158150, 560458785256, 1198113126732, 1228038100828, 792916053627, 2307765889870]])
def B15 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, -50898654, -246666332, -66241748, 538097658, 91627], [0, 0, 0, 0, -58553000, -141460930, -806160502, -169625563, -3065242], [0, 0, 0, 0, 19501835, 903546864, -241262889, 386333872, 1970459], [0, 0, 0, 0, 3419968802, -221888763, -249310084, 191105367, -95671728], [0, 0, 0, 0, -238730753, 35678458, 44127862, 692495, -8730244289]])
def B16 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 20587828, 96716848, 148068245], [0, 0, 0, 0, 0, 81682852, 237868919, -166731256], [0, 0, 0, 0, 0, -437673366, 132353046, -25596477]])
def B17 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 0, 0, 157656792]])
def B18 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -482365668, -234822183977, 1120661840989, -2424572640358, 4211857771314, -4960237150768, 2971752127185, -590114988616], [0, 0, -111822648345, -3150244813599, 15771450942783, -17817822284571, 5923574283760, 9551988973313, -11846190260811, 6744532437191], [0, 0, 101681481426134, -613805646711861, 1207782891383265, -1027763199480799, -2131677055680031, 70099911402711, 1522102280291426, -1378092772594354], [0, 0, 63641612727130912, -233531631234414272, 149926184375750912, 219315304230281024, 175331065983038048, 130573374543873104, 46196332555720040, -136995273510333696], [0, 0, 31775654705908448, -158840731797950848, 136592744896221152, 116594598381328896, -161315540247629440, -353884625086365248, -338145958209149696, -36105190737829096], [0, 0, -80876436989824032, 306352811948023616, -164559726919570816, -174990532850760640, 184575772341215008, 75772582326595440, -356842562270619200, -831920392306496256], [0, 0, 367184272696360576, -1037959721518697984, -966437622698891904, -586161680621370240, -623175815606222, 51327556353978440, -118719053477049712, -47998305811300392], [0, 0, 13180904003944462336, 3914536799739310592, 839060582621508096, -48343349763634776, -93888483980530256, -120663686606076112, -108917376939846160, 19211777423601108]])
def B19 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, -307330712, -16428671947, -103939227463, 456158208665, -618757262053, 385090039990, -118549779196, 12916813755], [0, 0, -10940057095, -903066439572, 2690179617498, -2087198254702, -1324392277470, 1377117126085, 1033031262519, -809606540303], [0, 0, 22514355345519, -194698372985917, 171423861961119, 250009782989787, -220338200051245, -513679654558221, 324724643756090, 42969174260006], [0, 0, -225270757591963, 1111456162038082, -470242306701332, -705587144052481, -747186228164276, -321150703217438, 426698108675454, 240249696594107], [0, 0, -9163225022639448, 30231789196097980, -1109079316545965, 36211507015014880, 34026326685424308, 37232937830159120, 76764718652089232, -25018348491285604], [0, 0, 32757866462541016, -82866085738029024, -118278179956953104, -46785243468523088, -24224500723118312, -4233756290441160, 36747526526544920, -101099177362691552], [0, 0, -30671634843652504, 81001690138117168, 52696877749336288, 33340772818430272, -10626659792797130, -56363212616337664, -75866193663606032, -176080746415084224], [0, 0, 2338752751852618752, 608447718599011200, 240916940730019520, 63759128567526352, -17717242721906560, -6694353578206600, 9632413607231070, -44251923978224184]])
def B20 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 11448466, 2937740769, 4699555961, 9325884658, -89379912300, 79456881569, 7236720786, -25935213002], [0, 0, -19181886, 17821930568, 52130574096, -175965612578, 54241125316, 68593179642, -114376352, -28624520891], [0, 0, -22346537, -178255879852, 349911151088, -18628697834, -131254975797, -108984204858, -84992168148, 131249228781], [0, 0, -9386509175, -484361616361, 210917142887, 715341098490, 991395440326, 1293276328175, -435759148358, 664531592955], [0, 0, -22792250426, 1002786232965, 1915019364851, 1341090105700, 958813227565, -55664030783, 294391956352, -2449906338637], [0, 0, 1271344831460573, 395068799167514, -64724358672771, -16373570095989, -95483865562557, -47907222931221, -981606890371812, -63910911420594], [0, 0, 12449700111819028, 693023868696431, 2996022259381318, 868177909163146, 1050847683194217, 1161892006768748, 15690244556086036, 5255268829667730], [0, 0, -18635747317177556, 60143861137920064, 15198918226949596, 3916882258602296, -5497665293789480, 2338517311212946, -2937790689928309, 36258134641452392]])
def B21 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -1269996, -415778707, -1196457228, 4079336777, 5086127765, -10517691707, -149467766, 3740834182], [0, 0, 3925408, -1320853241, 3379536928, 16876110707, -22227749819, -4378890853, 4249716590, 610425829], [0, 0, 1984543, -487675931, 19722342911, -16584388812, -8220938492, -6738532526, -2286257762, 16478864128], [0, 0, 23019458, 22192798938, -13822552473, -29128010465, -9851120542, -22546534425, 61351096409, -17737015844], [0, 0, -52938149, -106815007838, 44691826644, 27342277398, 44033056561, 36962373273, 88178524540, 20183458241], [0, 0, -1483584164, 123133605345, 166279244430, 72328405913, 72385351574, 10792632078, 19930064786, -79281820102], [0, 0, -11577920216828, -28068192131498, 11887287191417, -12619996694193, -5575303360330, -22466057195657, -14368540361082, -41718771138567], [0, 0, 24781478053494128, -2184701989975892, 1062772137812667, -964295593217198, -394640530930297, -1795299525742421, -1143414505360744, -3399709816144223]])
def B22 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, -22387, 30113343, 342744395, 780257392, -203486194, -1593310905, 42652811, 519133720], [0, 0, 8740, 7065484, 593719137, 98379777, -2186526302, 748149921, 21615294, 897104776], [0, 0, -115140, 8319795, 908032728, -2608075221, 813394276, -503216162, 123372726, 2084181349], [0, 0, 264402, -320292982, -4883198191, 974172032, 263596436, 480078917, -248067713, 3375552203], [0, 0, -1145316, 99265739, -3031844528, -3004714724, -2680841566, -2362778448, 7538994404, -2409985760], [0, 0, 10068926, -2785766485, 6324986054, 8340091038, 6932220570, 6755533698, 12368029490, 5885503337], [0, 0, 11557101, 32932907700, 21213623, 2189940804, 1925788532, 2251903518, 2554550124, 2240630854], [0, 0, 77873890310657, -20935623550, -11867155269, -23033318221, -17204321652, -18839017211, -18976146369, -15978123442]])
def B23 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, -1703541, -19455289, -33334092, -66487328, 228491640, 597206, 22268348], [0, 0, 0, -2493497, 10705869, -133849571, 354819450, 86187160, 5221970, -16295905], [0, 0, 0, 3218907, -6899250, 455752825, 144051394, 110730072, -9627172, -29377614], [0, 0, 0, 51701896, -1125745497, -33528133, 16718300, -56978234, 40961480, -396307565], [0, 0, 0, -50120253, 602776975, -91188395, -170348778, 159390145, -127753316, -1754369936], [0, 0, 0, -5664551, -135205697, -51977678, 31297840, -16524719, -2494918662, 133548512], [0, 0, 0, -8028277524, -392544148, 75455876, 8169893, -87674533, 42823725, 78686349]])
def B24 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, -472466, 12898910, 17312296, 49311731, 384761], [0, 0, 0, 0, 5939358, -14119561, 80184789, -24406931, 775326], [0, 0, 0, 0, -4986026, -124982224, -10573796, 36356013, 149512], [0, 0, 0, 0, 446504815, -10254831, -29672423, 17323956, 6908044], [0, 0, 0, 0, -12827734, 1002531, -7865543, -3917753, 806654888]])
def B25 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, -5483269, -29982774, -16475798], [0, 0, 0, 0, 0, 5106694, -20237599, 35128980], [0, 0, 0, 0, 0, -73841126, 5776786, 14062244]])
def B26 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 0, 0, 27550005]])
def B27 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 235527860233, -1117161100066, 1157441503950, 880389618287, -1948322691710, 545351459340, 269642399996], [0, 0, 0, -853319095609, 689282774438, 2565253674843, -3968102279066, -206130105503, 2275194840689, -545253587907], [0, 0, 0, -3801023517278, 9031146035188, -1197247595468, 2510171397069, -5106737745663, 869410430368, -976849645368], [0, 0, 0, -3573995343648009, -17602848140283828, -33009207374620316, -5339961957461128, -12035105552126422, 21129810457788768, -40377218986578848], [0, 0, 0, -8088971260438027, 8091239674912009, 32956257659400296, 63937581344373240, 59620569130380632, 69580851525649928, -19568280609966848], [0, 0, 0, -31446191024998948, -5195559683869181, 74174973107015776, 15746582934394758, 9736973968374734, -91498033604177872, -108457683847624320], [0, 0, 0, -472867759060152256, -172941275622229792, -45332162315732408, 12518866831958970, 34482301495166416, -16884219863406794, 133542038969310992]])
def B28 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 881381338, -6633809822, -48209792827, 132378270991, -113236140043, 12651947453, 5080811538], [0, 0, 0, -17714147825, -61539320397, 198844769489, -55558218275, -145711280498, -18759803484, 56271300162], [0, 0, 0, 235042699095, -665484081074, -31806849003, 227160869700, 282827459913, -439845348383, 268612254822], [0, 0, 0, 358647814154512, -558761770154804, -1362368567309074, -1371449557522504, -941803144956566, 177293088249894, 582295625388576], [0, 0, 0, 2609055137408934, -7601050521809215, 1511267900246434, 492402279394313, 1356416782893846, 10694836135311062, -5267672287719623], [0, 0, 0, -6922301260484554, 5364636771070407, 1854454217228033, 6746548482971725, 11173744956965136, 23489453835647580, 40560451635026152], [0, 0, 0, -112019224120233424, -39855415859092808, -17664695569463186, -3472121999372768, 3948576922369587, -4292408481036434, -11063285067234412]])
def B29 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -356964908, -1031076901, 2005237464, 7245749034, -12027078052, 41637933, 3202167279], [0, 0, 0, 287060359, 3101245081, 12625098247, -19590613756, -7183353129, 400652881, 10468226455], [0, 0, 0, 24161151, 31531966581, -27558709158, -6662547335, -10153686294, 4194724678, 4298205117], [0, 0, 0, -4194086714, 6611373833, -6509238823, 12728778250, 17848512154, -75075288837, 44948981738], [0, 0, 0, 271459115337, 32181509902, 26971872345, 2414605503, -20170274370, -53061754793, -56798321658], [0, 0, 0, -3045650311007, 14025751756393, 12398270475980, 7041142177810, 4446632321997, 886877225715, -2830058563859], [0, 0, 0, 1589155818978482, -189615382539170, -163059915860835, 1407569801087205, 1868119969720394, 2992781074022233, 4010800028945318]])
def B30 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -18330473, -288467049, -633409051, 156810771, 1555521032, -20910955, -707983168], [0, 0, 0, -31314353, -202595945, -692641695, 2485989038, -759833635, -107485254, -412605773], [0, 0, 0, -47560437, 1323447744, -2762591048, -488666035, -194326390, 28322787, 1397563976], [0, 0, 0, 244326278, 5375741181, 599816925, -233137155, -578762033, 228007558, -4063281724], [0, 0, 0, -610587383, 1770841256, 1304459416, 585562451, 1314902273, -13215139289, 1536234863], [0, 0, 0, -5811643679, 6788946427, 6118203467, 5872028096, 6969511506, 3713967511, 8414287272], [0, 0, 0, -75427887771, -10223910118, -9309940526, -11361107419, -13224283669, -2604829551, -17046782767]])
def B31 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 2514077, 5798497, 39678718, 63909382, -207585968, 321890, -11507617], [0, 0, 0, -183247, 7665224, -33435796, 289149649, 83116052, 1599325, -4913229], [0, 0, 0, -559315, 29628527, 365286010, 16847619, 80627473, -8019156, -86770082], [0, 0, 0, -9791680, 277646652, 158221843, 23337143, 2443491, -9062540, 768592394], [0, 0, 0, -39814305, 1145841713, -182191781, -57191181, -208610, -111194713, -376499645], [0, 0, 0, -49455491, 187222169, 18294755, -17659695, 8525703, 2085009053, -46934785], [0, 0, 0, -7120658120, -258033819, 22196207, 28718653, -80343209, -145450988, -4404092]])
def B32 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 59850, -1006327, -4683968, -8470643, -29679832, -60341, -1676384], [0, 0, 0, 403649, 1896380, 2186114, 52407801, -15366542, 58552, 12643], [0, 0, 0, 707817, -3619073, -78630275, 6348531, 10046263, -261357, 11962816], [0, 0, 0, -2739369, -181529904, -13495848, 11305444, 14102157, 18805197, -160894001], [0, 0, 0, 3583218, 192633927, -39891784, -1661487, 12328632, -5465301, -213730529], [0, 0, 0, 366197, 30943084, -817481, -2211356, -2127454, 443194828, 16609061], [0, 0, 0, -1906569138, 31177245, -18409514, 12691837, -5570470, -567540, -833436]])
def B33 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, -296276, -726792, 718329, -9713716, 35337], [0, 0, 0, 0, -79964, 34503, 13262032, 980778, 53197], [0, 0, 0, 0, 4014816, -23115281, -33902, 1604197, -97038], [0, 0, 0, 0, -69738645, -11915596, -620339, 2982102, 2570461], [0, 0, 0, 0, -5021148, -316377, 541918, -282347, -137235954]])
def B34 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, -1018851, 2930135, -3154783], [0, 0, 0, 0, 0, -503226, 4634728, 4467214], [0, 0, 0, 0, 0, -8494920, -1881927, 995555]])
def B35 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 0, 0, 3635255]])
def B36 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -81010661561, 99440568948, 209599068258, -244401986281, 9915433936, 64800272952], [0, 0, 0, 0, 288193897657, -565941056039, 340636820447, -7289448112, -247989885590, 137414397429], [0, 0, 0, 0, -1742770060551047, 5612849148954079, 6502739801313931, 7244664318559187, -7936610896233571, -3286880929771178], [0, 0, 0, 0, -1090968386638531, 1253971166976258, -8496629882465119, -5678206912686606, -12992359762651034, 4766490209389586], [0, 0, 0, 0, -27276474885719764, -6381451605850361, 2364272975259234, 18089691029792708, 5235858108756397, 35471781199853984], [0, 0, 0, 0, -37827399973935768, -24967119300771352, -1922939020779826, -7175897568807818, -5472955075506009, -28983964585593140]])
def B37 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -2558691778, 2128027647, 15516461210, -17894828732, -1534470071, 5703987413], [0, 0, 0, 0, 714603060, -34358031721, 32414260069, 21497944879, -9492807358, -10146534615], [0, 0, 0, 0, 108905954478, -54890756860, -29274949487, -31008876896, -14417321125, 47806547925], [0, 0, 0, 0, -7734225332, -88907556944, -107784534750, -192072809308, -142036333850, -317885998986], [0, 0, 0, 0, -393249718562244, 727737691638572, -214857437588777, 545947964749009, -3213505682947032, 984853747280885], [0, 0, 0, 0, -4654304329418788, -4530328225600040, -2756855132188456, -1356468510526814, 402995539778324, 2954596655587558]])
def B38 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 204751675, 839541311, 342017565, -2236296096, 48343635, 680440919], [0, 0, 0, 0, -176722511, -1132958315, 2742465789, -449567579, -47008870, -1401614085], [0, 0, 0, 0, -85850797, 4519081234, -728665146, 34588650, 238071323, -5086877767], [0, 0, 0, 0, 6031477639, -5257141710, -4264636044, -3189842690, 4364973982, -3978653334], [0, 0, 0, 0, -11536342530, -1512447338, -1685676218, -1774443601, 10798048783, -414172429], [0, 0, 0, 0, -15122120526, -11563907920, -12679465305, -10969059068, -21914495915, -9301880033]])
def B39 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 14804936, 9733806, 80517559, -236834391, 457917, -24303994], [0, 0, 0, 0, 10719823, -56335896, 383613659, 132222628, 4911271, -33518665], [0, 0, 0, 0, 15042817, 492197417, 41318908, 50730111, -13578387, -151427496], [0, 0, 0, 0, -81220343, -236491057, -112037476, 28920696, -4150884, -797264877], [0, 0, 0, 0, 132076072, -59827344, 13982515, 5083024, -2111390660, 13503599], [0, 0, 0, 0, -2309769474, 120827824, 137862757, -110980435, -146132481, 176825451]])
def B40 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 406336, 3357733, 8681006, 28714905, 264673, 1455720], [0, 0, 0, 0, 1652305, -66592, 52522703, -16004348, 349878, 2111025], [0, 0, 0, 0, -6448034, 90478607, -1523661, -8922122, 953694, -21989497], [0, 0, 0, 0, -293873506, -19084167, 9726193, 2941386, 18851659, 6599213], [0, 0, 0, 0, -21442869, 12287990, 1081237, -500055, -337134130, 42354583], [0, 0, 0, 0, -4403806, -79083106, 20129991, 20661573, -44758629, -335825588]])
def B41 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -446375, -81545, -615378, -7808398, -29709, 388121], [0, 0, 0, 0, -841502, 1814257, 11572992, -809462, -63961, 1472682], [0, 0, 0, 0, -1166545, 18470801, -2460736, -139567, 291396, -4147999], [0, 0, 0, 0, 9892985, 9907042, -6424972, 2077752, 205122, 45089290], [0, 0, 0, 0, -60458023, -1909035, -5303853, 4460475, 16377002, 12648658], [0, 0, 0, 0, -18119743, 550478, -2162331, 1658808, -70908783, 3792701]])
def B42 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, -87186, 223417, 314241, -2076922, 15674], [0, 0, 0, 0, 79087, 320786, -2641670, -368298, 26905], [0, 0, 0, 0, 367917, 4510452, 483061, 542845, 1107], [0, 0, 0, 0, -17372014, 1397688, -575181, 698112, -12517584], [0, 0, 0, 0, 12747005, -965646, 186504, -745456, -17848374]])
def B43 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, -30256, -268479, 555390], [0, 0, 0, 0, 0, -259131, 813896, 379325], [0, 0, 0, 0, 0, -1574688, -376541, -267806]])
def B44 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 0, 0, 534356]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -7267438529, 30469870692, -36025756405, -979825819, 10875677006], [0, 0, 0, 0, 0, -75925630831, 76174330081, 60510133181, 2654275863, -63470328889], [0, 0, 0, 0, 0, -72194220208, 20382129054, 95912883004, -209291703936, 193510422259], [0, 0, 0, 0, 0, -126586303321430, -589698586283397, -864369390360478, -1753975523469522, -1453709052166018], [0, 0, 0, 0, 0, -6755539555764479, -4301594218681808, -1998898678408641, 2009632327523385, 1097017126536152]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 1842133720, 876082164, -5082549235, 148582865, 2028766106], [0, 0, 0, 0, 0, 4671428028, -12774135798, -147630552, 1512196925, 793966014], [0, 0, 0, 0, 0, -16177342727, -5262630407, -1964527438, -1034151515, 12115824925], [0, 0, 0, 0, 0, -5296270060, 2973563630, -1088395488, 42592365151, -2321099356], [0, 0, 0, 0, 0, 800153649937122, 389471928518698, 921687980102445, 172246097146049, 1401705343008126]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -66156242, -60415453, 596457598, 985612, 19724027], [0, 0, 0, 0, 0, 127035414, 840658196, 103248090, 7665638, -121564022], [0, 0, 0, 0, 0, 1639355485, -262149284, 154538041, -81518617, 26398635], [0, 0, 0, 0, 0, 35102170, 344160861, -41123576, 298584644, 2400576854], [0, 0, 0, 0, 0, -229230038, 169471704, -19853852, -4998066334, 600376672]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 4588964, 7494246, 46419924, 51798, 3851694], [0, 0, 0, 0, 0, 8630620, 101338447, -16551509, 692920, -7990492], [0, 0, 0, 0, 0, -241697829, 26594113, 15978711, 5269040, 43574686], [0, 0, 0, 0, 0, 76768605, 21535641, -47832690, -119966729, 444719168], [0, 0, 0, 0, 0, -39207024, -1692446, 17351564, -592604478, -151143772]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -741689, 545702, -9012242, 14468, -121980], [0, 0, 0, 0, 0, 767763, -14314539, -917628, -55603, -916807], [0, 0, 0, 0, 0, -29265435, -2262595, 2152459, -719324, 8708418], [0, 0, 0, 0, 0, -13445167, 2042561, 1841115, 799040, -45042088], [0, 0, 0, 0, 0, -1582946, -590664, 214243, 92205359, 2090195]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, -141208, -337538, 1970601, -7216, -221190], [0, 0, 0, 0, 0, 818163, -2788765, -420726, 19466, -15552], [0, 0, 0, 0, 0, 5328535, 1477872, 586105, 82395, -438032], [0, 0, 0, 0, 0, -100755, 25231, 378837, 18278303, 2804571], [0, 0, 0, 0, 0, -1630096, 65443, -2612508, 3489448, -22448129]])
def B51 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -85752, -76893, 459682, 852], [0, 0, 0, 0, 0, 17771, -609633, -98666, 3235], [0, 0, 0, 0, 0, -1365962, 1381, -254584, -662], [0, 0, 0, 0, 0, -1731, 32149, -5861, 5888869]])
def B52 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -3566, 27300, 140074], [0, 0, 0, 0, 0, 36833, 205194, -39053], [0, 0, 0, 0, 0, -647477, 109041, -37736]])
def B53 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -32466856349, 36315870776, 55078441], [0, 0, 0, 0, 0, 0, -512706222925805, -459070496833351, 464529331249458], [0, 0, 0, 0, 0, 0, -1137395989747883, -1013423785973469, -2256871401390964]])
def B54 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -296350318, -2144541831, 22376721], [0, 0, 0, 0, 0, 0, 3594906735, -494425527, 225034217], [0, 0, 0, 0, 0, 0, -1036461505, 323405240, 17267961739]])
def B55 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 38313352, 140551616, 2107721], [0, 0, 0, 0, 0, 0, 308164084, -83974746, -1903789], [0, 0, 0, 0, 0, 0, 3559940, -28392358, 1828609508]])
def B56 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 2399102, 25433164, 130018], [0, 0, 0, 0, 0, 0, 55103372, -5196267, -315961], [0, 0, 0, 0, 0, 0, 1237839, -1332387, 237790455]])
def B57 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -613531, 3433308, -38174], [0, 0, 0, 0, 0, 0, 6473774, 1156192, -60099], [0, 0, 0, 0, 0, 0, 262466, 459552, 37113160]])
def B58 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -167526, 556786, -1560], [0, 0, 0, 0, 0, 0, 1062553, 319693, -2730], [0, 0, 0, 0, 0, 0, 11360, 23526, 7176348]])
def B59 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 18744, 133487, 679], [0, 0, 0, 0, 0, 0, 234658, -32945, -1065], [0, 0, 0, 0, 0, 0, 8900, -13328, 2372809]])
def B60 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 20904213467]])
def B61 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 743791201]])
def B62 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 124249016]])
def B63 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, 33613007]])
def B64 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 3132037]])
def B65 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 326589]])
def data : Cert := ⟨⟨1231375446373599310429750030784386159, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65],
  [], (fun a => Int.ofNat ((58784291598041831640721059900297317581945365589233795367299182351680253016682391773773494339803921889274471784433868988236269736696028181790660005894985308795570931298857096365781335417386283601192654971811517747991226298340376021804007385994429891924292679461450045993603662444392496161153147555223033886871450332373091817411346091421874530992265411688810622441563403768516697413799072143720957368297464166885976755579962263816341745971838840162303420562562434519182182433472636757199987041795343266567674356938631449003233477563550569243007661838779581611234889848508753713025966755556617638607153266688 >>> (134 * (a))) % 21778071482940061661655974875633165533184) - 10889035741470030830827987437816582766592), [(1, ![0, 1, 2, 3], ![0, 2, 9, 3], 8, [], 27599575943129777670289584109080014749696), (2, ![0, 0, 1, 1], ![2, 12, 0, 0], 16, [], 32326642757757151009335914942709163360256), (8, ![0, 0, 1, 1], ![0, 14, 0, 0], 1, [], 7500940057336459381063693098788574986240), (8, ![0, 1, 2, 1], ![0, 14, 0, 0], 1, [], 7500940057336459381063693098788574986240), (8, ![0, 1, 2, 2], ![0, 0, 14, 0], 1, [], 7500940057336459381063693098788574986240), (8, ![0, 0, 0, 1], ![4, 10, 0, 0], 1, [], 3455450327857207247443901430682206863360), (1, ![0, 0, 1, 1], ![9, 5, 0, 0], 1164, [(0, false, 417), (0, false, 129), (0, false, 33), (1, true, 11), (1, false, 9)], 5905138452749563491560850343218928156672), (4, ![0, 1, 1, 0], ![10, 4, 0, 0], 1, [], 1271526620428787582085117067032264704000), (4, ![0, 1, 1, 2], ![4, 4, 6, 0], 1, [], 1271526620428787582085117067032264704000), (3, ![0, 1, 1, 0], ![8, 6, 0, 0], 7, [], 983172841639924503442250465021261774848), (3, ![0, 1, 1, 2], ![3, 6, 5, 0], 7, [], 983172841640658623646211448587602100224), (1, ![0, 1, 2, 1], ![0, 5, 9, 0], 416, [(1, true, 131), (2, false, 41), (2, false, 11), (1, false, 9)], 3351223215349674826808057724340898103296), (1, ![0, 1, 2, 2], ![0, 9, 5, 0], 416, [(1, false, 129), (1, false, 33), (2, true, 11), (2, false, 9)], 3351223215349674826808057724340898103296), (9, ![0, 1, 1, 0], ![4, 10, 0, 0], 1, [], 1540968266801910248786047483499190943744), (9, ![0, 1, 2, 0], ![4, 5, 5, 0], 1, [], 1540968266803977814169043403045232181248), (8, ![0, 1, 1, 0], ![14, 0, 0, 0], 1, [], 1349734580804750441955490815147654512640), (8, ![0, 1, 2, 0], ![14, 0, 0, 0], 1, [], 1349734580804750441955490815147654512640), (7, ![0, 1, 1, 0], ![2, 12, 0, 0], 1, [], 521534814364469928784459271861042151424), (1, ![0, 1, 1, 0], ![4, 10, 0, 0], 496, [(1, true, 192), (1, true, 70), (1, true, 24), (1, true, 8)], 748349616721409358266788191933135060992), (1, ![0, 1, 1, 2], ![1, 10, 3, 0], 496, [(1, true, 192), (1, true, 70), (1, true, 24), (1, true, 8)], 748349616721409358266788191933135060992), (8, ![0, 1, 2, 3], ![6, 0, 0, 8], 1, [], 620386991486381784995001626005082210304), (1, ![0, 1, 2, 3], ![0, 4, 9, 1], 273, [(1, true, 85), (1, true, 22), (3, false, 15), (3, false, 8)], 1831483276745561357397401700654672510976), (1, ![0, 0, 1, 2], ![9, 2, 3, 0], 22, [(0, false, 9)], 2855950100273545889754188788168224931840), (1, ![0, 1, 2, 3], ![1, 2, 8, 3], 17, [(1, false, 16), (2, false, 7)], 981737299766396245969622320383103336448), (1, ![0, 0, 1, 2], ![9, 3, 2, 0], 246, [(2, false, 83), (1, true, 20), (0, false, 8)], 302313575009075989779929101492413267968), (1, ![0, 1, 2, 3], ![1, 3, 8, 2], 195, [(1, true, 46), (3, false, 16), (2, false, 7)], 101263961976329796925853954480241901568), (2, ![0, 1, 2, 3], ![0, 1, 9, 4], 1, [], 36439374331053479968324741728642793472), (3, ![0, 1, 2, 3], ![0, 0, 9, 5], 1, [], 11425626819391330271077006337831337984), (2, ![0, 1, 2, 3], ![0, 2, 9, 3], 13, [], 16333467840424126489165483857380638720), (1, ![0, 1, 2, 3], ![0, 3, 9, 2], 90, [(3, false, 31), (1, true, 8)], 22040402344338643784339634135496654848), (2, ![0, 1, 2, 1], ![0, 12, 2, 0], 13, [], 14492945064888500914357328973215563776), (2, ![0, 1, 2, 2], ![0, 2, 12, 0], 13, [], 14492945064888500914357328973215563776), (1, ![0, 1, 2, 1], ![1, 5, 8, 0], 858, [(2, false, 331), (2, false, 111), (2, false, 31), (2, false, 7)], 387297936146871041980128757293252608000), (1, ![0, 1, 2, 2], ![1, 8, 5, 0], 858, [(1, false, 331), (1, false, 111), (1, false, 31), (1, false, 7)], 387297936146871041980128757293252608000)], [(1, ![-2868, -1986, 1103, 2868], 31724, 29177, 1, 0, 5486996040094505375287868702406475776), (1, ![0, 3, 0, 4], (295), 301, 12, 9, 579091361871779778980037429059972497408), (1, ![0, 0, 3, 4], (295), 301, 12, 9, 579091361871779778980037429059972497408), (2, ![-2666, 1414, -2035, 1741], 31643, 30638, 1, 0, 39507070915879263609973415711080448), (2, ![0, 4, 1, 4], (269), 294, 12, 9, 448357028952328749277986598558892032), (2, ![0, 1, 4, 4], (269), 294, 12, 9, 448357028952328749277986598558892032)]⟩

theorem solution : CWBounds.UpperBound 30 10 14 8120 := by
  apply MomentCuts.proof 8120 data
  decide +kernel

#print axioms solution
