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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-22226980, -115998, -4537, 89794, 21619158, -25300757828, -7728806344, -66662684557, -66757261352, -7790753705, -25337082487, 0, 0, 0, 0, -22310932], [19722219275, -20294336330, -242395336, -20269924805, -2517787925917, 12189327952481, -31372372758718, 33495667218177, -33886046846623, 10842865793779, -4784630137491, 0, 0, 0, 0, -2328795439], [-69386503449, 67304751842, -15344429890, 617633321083, -69205916299161, 55375918801990, -334084288303525, -128547023485504, 131962447687742, -192901378031968, 96388868937706, 0, 0, 0, 0, -92193211686], [2488260730261, -3147830265891, -333109957942, 7932845847338, 315437654896129, 448269258000805, 390785415457242, 243071267688564, -317426232990316, -1061976802578600, -43208142286813, 0, 0, 0, 0, -33159447895], [9960931058288, -10079304409534, -5708527866180, -39561993566069, 1980743245832005, -2387784954766065, -382405169620575, 623520289441246, -463958960611803, -368557557999067, 2197937582687578, 0, 0, 0, 0, 500972819528], [13387506652199, -56179510567780, 4560628311638, 907605193278792, -1102012203101294, 2457723026636902, 1073309615035837, -1250739322343398, -1488923444174768, 1104320197179638, 4091589085432642, 0, 0, 0, 0, -709827379745], [-1003720177745986, 2616548887101124, -362823861938925, -24357009050045952, -104131729756243232, -55401866382431048, 20764688683597288, 30805323412343784, -15152930826911310, -36053932175978376, 18861236998958248, 0, 0, 0, 0, -326228486197441], [-14700704151046504, 55170242051176632, -23376738473340068, -731992870934419840, 84012813789498272, 122523900968790944, 3775733823728744, -62668288416909888, -17642010874769084, 60511582728282352, 69335944213753776, 0, 0, 0, 0, 4878880584676602], [514792498094675072, 784364183955331072, 152817270875706368, 30943044074975740, 9691924729239372, 4840084358225462, -992424184425505, -2222738755645994, 616165626893628, 2985526242095048, 354513298242286, 0, 0, 0, 0, -2299806575107798272], [-549582455604043136, 2463372916303127552, -4934442788592824320, 352267761496402880, 8354241099755035, -13625393345813538, -4521226688957302, 8595221186919849, 5173664658090886, -8178012614111472, -18612891048187964, 0, 0, 0, 0, 393974564986545984], [20371586094069391360, -21263223521877581824, -13289418044563861504, -1651489189880909312, -274544732274007808, -36650270248644024, 29130878629820780, 673479491595408, 16023920882841634, 13200265635841346, -35181128885871592, 0, 0, 0, 0, -3598458197932421120], [-128810582541658734592, -90212504474480263168, -35889419565245079552, -3466005071999770624, 87474302019131360, 43239763261957872, 4832743044874625, 29302815172700348, 20076707378229504, -121202951634313, -6504821477669914, 0, 0, 0, 0, -62031718498822774784]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[0, 438558891, -32133824, 80663520, -5529825231, -356719510646, 1471667845405, -2553481258770, 2995707542385, -1388759673016, 508042959816], [0, -28594413405, -542743410, -3654470459, 815475730693, -8706264038304, -2360482427370, -19096766808819, -16233615667061, -1623333115824, -3963870942402], [0, 645552145202, 41602476604, -62787759564, -26377530841452, 78382754795817, -19030547659686, -4648362249975, -22355194165749, -86107087597635, -17047317763569], [0, -2058753394635, -159691781909, 415363162942, 47622496062989, -74310241200675, 174806320081800, 84570953466137, -67677545216619, -104179687421877, -18676799027267], [0, -3951598916144, 4677264767751, -12218625874262, 68406476748074, -329581517122811, -348111003179365, 126492847856308, 95008096802348, -288399866443905, 64914386871858], [0, 8803352252065, -12176232532291, 36622840175441, -673742729388768, -326554058379628, 11133362908077, 117806214649272, 296751236273138, 68606033790976, -1239053414796694], [0, 989994156510927, -1737912940734558, 5049694545143432, -41935652570413576, -10081938587389486, 5534717008019222, 2542443036943854, -6358776882753158, -859513889128291, 24354190176092912], [0, 7167954874873089, 85202872164131216, -238576326679073504, -25844397681240360, -3926686432728100, 6729798205563657, 863386262799282, -3061148392410576, 2526126743979644, 6799226901244264], [0, -2785773309140462080, 1039867104220351744, 295451806217633344, -69124171224597728, 12358265908925474, 1186171630216298, -6489920169217639, -1887071479672479, 9921625500126734, 12541903622280222], [0, -1617107197602781952, -3924874977082875392, -1445089282132177920, -46151985383708808, 4656511422602884, -302028827508737, -2612978447005160, -777444859899163, 4229873305723189, 8032917274695308]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[0, 0, 899241225, 3045019562, -180236245078, 872652028750, -1932710127378, -5920443425886, 4601335638662, -6697017323477, 1908555856379], [0, 0, -455600603, -15913387992, -799308439434, 6972880078616, -10654937157272, 10751554357223, 1922465708427, -3465934774065, 2501795119743], [0, 0, -1840001009978, -5580107182542, 38948994063420, -41815175171572, -112460222201932, -53000890022154, 60609218082793, 109628948865641, -16928717401028], [0, 0, 2410853135393, -16640607383766, 83373321780557, -103092032977837, -90795450903344, -14148427702559, -154000977820990, -86724513711043, -13828658463055], [0, 0, -10960414557343, 172713444749341, -688056466978672, 651378306225628, -332721284989393, -715874962160676, -927067887162886, 481859549602700, 1005192417432312], [0, 0, 43880615714366, 67055659502507, -780964535383853, 1729496936006508, -586028642865741, -945159319801552, -770618600761546, -178526354189712, -3158595426885348], [0, 0, -48869744945133, -1190354330674043, 5572431281497132, 3780118214254387, 1189516228375563, -765170032250901, -420406634325203, 598130562810157, 743107307520454], [0, 0, -22329360154847872, 64768873782067800, 13382759811930112, 1010489858789382, 138257395333533, 581731295584600, -25356536303287, -1289874271813939, -1811426351252700], [0, 0, -187386192698277856, -61803574793985864, -13665872979133912, -1558781265438200, -62482126265271, -62115872908131, -1771889913095945, -1276808438806429, -855293224373614]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 0, 0, -712514, -76790261, 4855818897, -22497875016, 44229849300, -43341917214, 21035806866, -4232226306], [0, 0, 0, -1172946236, -72344124797, 435515758556, -906352467090, 460642458553, 534954020137, -875656565960, 302303683520], [0, 0, 0, 613523311577, 2320152325483, 1515846668799, -9660625235213, -14980615092910, -11834212540528, -2173718380079, 6882147568676], [0, 0, 0, 14143611929536, -16591132464936, -35479986315061, -46181289654775, -7978491293105, 36714159903412, 53146124390132, 9872467419788], [0, 0, 0, 110891484321063, -130192753081511, -348004788037008, 122967944033826, 120131475832367, -95453459123065, -172251232933068, 326221257774503], [0, 0, 0, 201136014522704, -439010636996316, 595198338299208, 224715791033006, -2327515073039, 41215326814458, 285818217284526, 470493715781170], [0, 0, 0, -331616205308997, 927377803067096, 74554745941235, 111694235343518, 172581498876346, 199714082844127, 288536391811914, 667502667484951], [0, 0, 0, -4734406486575202, -2053436856548226, -384038609803300, -138336554911270, -156897000739660, -94493896517071, 180445985139702, 557710418399302]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 0, 0, -16563689, -4388689723, 13344712177, -9194870080, -8476866166, 13310802856, -4527997143], [0, 0, 0, 0, -34180906877, -62550966514, 102954163375, 249115547117, -279369702610, -90341003889, 115737665830], [0, 0, 0, 0, -540390797124, 655965642101, 135805754462, -742837057043, -434553927447, -678217553857, 94685452859], [0, 0, 0, 0, -945163295711, 1663728467783, 1360589380254, 1306142081081, 979108183780, 484601692883, -659982118214], [0, 0, 0, 0, 4841458644406, -10211541183675, 18271228914804, -3417211603892, 12727278892846, -13480560909883, 7211946393995], [0, 0, 0, 0, -45991800453335, 5263465945133, -7313156290639, -10999074326779, 21856452101584, 54313206197637, 114594447199463], [0, 0, 0, 0, -208930302472751, -144324862818962, -28934033772161, 9105924023070, 30306864827022, -18784694661197, -75073600079611]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 0, 0, 201882799, -52563312, -857545956, 860329321, 50071464, -202385796], [0, 0, 0, 0, 0, -3447283498, 5878749083, -1027886145, 1347152126, -6349991939, 3545441148], [0, 0, 0, 0, 0, 17366515648, 18361381163, -34023264402, -33900466630, 14997886323, 16319224766], [0, 0, 0, 0, 0, 347158180397, -521765727082, -1071664975, 47613748408, -321024184930, 609328111092], [0, 0, 0, 0, 0, -396673399602, -2624407692035, -2556637032829, -3356173555063, -4954523372398, -4373799937828], [0, 0, 0, 0, 0, -18670678504707, -9067238205370, -6936662798270, -1993062478177, 5845463233285, 6096392142166]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 0, 0, -1190894652, 1173611139, 1216189504, -1236329709], [0, 0, 0, 0, 0, 0, 3842475280, 48702910154, 6283680878, 48712281920], [0, 0, 0, 0, 0, 0, -108674251832, -218931861014, 297120059033, 189134831848], [0, 0, 0, 0, 0, 0, -1179216055753, -124031692976, -719970105128, 309898751012]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, 0, 0, -198088863, 196953029], [0, 0, 0, 0, 0, 0, 0, 11083505912, 11147424776]])
def B8 : ℕ × ℕ × List Vec := (1, 0, [[0, -191365937, 5947904, 87382687, -3005361237, 352249576044, -1363465909649, 2395521580038, -2679048074261, 1293567971006, -450700330104], [0, 5631123434, -1274082002, 3545517175, 180029881092, 7236921430857, 4526592238856, 23873388936784, 21775868994426, 5701595415964, 5775070491021], [0, 555151276255, 42806544867, 106803226229, -28832817934418, 95432341988029, -32528353421636, 23885314287275, -13366457890068, -135096595417949, -8155308772995], [0, -1281484921623, -2023376558, 107914890355, 24928504078059, -51486143675597, 157745547534712, 60171918852132, -58284778329672, -61576974842220, -28077331100998], [0, -2688113295822, -83206674348, 4906365439054, -211356691613483, -684789078394682, -381454532804883, 235402118977037, 232022171996994, -304993848098175, -383177521564954], [0, 15660596816419, -73372286641767, 207590123862669, -1170181176301264, 874390329630824, 605264349555971, -292424145464949, 279737084389318, 771796772197828, -2141751313509700], [0, -1059261236149228, 737810222990970, -2723534655842198, 52050881189641712, 7811500507854668, -8497747406724576, -888155111570901, 7825190375106557, -2803194226595874, -27815054322139892], [0, -6824092679994100, -59242630724891048, 165321654368185824, 12851166368178026, -2703658304426788, -3886246764743126, 1061485333887902, -496169986302593, -3830272706116586, 7190001498826351], [0, -2743819789817869312, 959167660610307712, 234720009545418784, -53643660292323656, 15967785878004954, -436958899737547, -7636620543224383, -1022499618551928, 10188513498966236, 10113378776743902], [0, -1499776777067905024, -3933811075042716672, -1468229972334105088, -46764557024938792, 2855128773531554, -31082031968105, -1786553799957728, -1355427221990230, 2695534484252354, 9235261791331894]])
def B9 : ℕ × ℕ × List Vec := (1, 1, [[0, -4432293961, -784845709, -1346094528, -73474509326, 1000419701773, -2239675273700, 2967403704046, -1406382187959, 418632078832, 75169337455], [0, -10679768304, -373814066, -2989712941, -316682497516, 2713078618207, -4977816352585, -2077909602216, 3687131762606, -6389586947095, 1864721817805], [0, -80233858610, 43883828203, 13772503210, 3181576825823, -15853751750275, -11211714709134, -14603181270210, -27177338862324, -9236655966852, -507694587261], [0, 106665549573, 855888783681, 6204794628542, -24509762561946, -2624226518508, 101801023716703, 78055957179892, -39227595124672, -134173280384276, -23787234865971], [0, 382260751527, 9862048663301, -2769860297180, -49009103207713, -63550907999151, -77074882380247, 4888048161740, 70520615942564, -12943861970027, -299956081591317], [0, 6471437078071, 58589950363950, -331206128484618, 1333709869191956, -2009164711999137, -299201913108217, 983293069802446, 1003077690488408, -265546560321703, 552948259693944], [0, 14764099400377, 239582012861221, 2482241758310874, -10131974093782386, -4976051299194554, -1192146041286601, 985503629789504, 1364406151251560, 748357572298239, 3305544990471216], [0, -593641417255140, -27993043738397020, 42222582823638464, 9668015248688598, -695899593375968, -750472220169981, 729198029166063, 1538376802030244, -189425832930294, -2168637319180672], [0, 9527225947241426, 160136922528002400, 100434928083513424, 25778982016628196, 4834825583523050, 227568188806077, -577645938700469, 464971563382613, 726049956875221, -876475712938695], [0, 1056476058109473792, -50968069129863184, -17808964092877748, -4488897233229662, 569339796876077, -1772996104611163, -1132550051544163, -2445320249152916, -850594989846784, 346800317211270]])
def B10 : ℕ × ℕ × List Vec := (1, 2, [[0, 0, 258950, 6921589, 85590692, 5056442836, -25866181659, 51902426106, -51758372388, 25781381135, -5257113999], [0, 0, -429074735, 4413190197, 161370214224, -13363057960, -885923048026, 995330252214, 810303098100, -1185659011207, 383076662314], [0, 0, 14105926548, -101483607230, -3998688552204, 15707545076358, 4310514394999, -2930884454518, -9751890222544, -11312383013465, 5432239035795], [0, 0, 199631724081, 3170789998850, 5062132852261, -19436107355305, -11881057265337, -14433934973271, -16884515149013, -11435476705673, 7500633557463], [0, 0, 676128898618, -27070411410005, 36751519869219, 27739505421130, -34786761195127, -23000444763024, -246125830985, -4486365737110, -48255034337562], [0, 0, 4586377283361, -89568301503216, 165817006046505, -146312380130746, 302259619518048, 152547641615653, -90347347329323, -193694305166621, -179648215630617], [0, 0, 65167729092513, 676595872829255, -1232901838060168, -197169898357612, -224410139070539, -39355803361782, -52159545439767, -454363945219361, -1207938113966990], [0, 0, -609945195751522, 5571821312193902, 3126100224999970, 1093494296802773, 345985698247467, 55866116009981, 124153126631798, 172436838903563, -417506918445609], [0, 0, -26272627483912236, -1898220457921334, -1559869597553185, -577560995275130, -222805188656559, -91115721919587, -197362046730887, -434915680792728, -577779489027051]])
def B11 : ℕ × ℕ × List Vec := (1, 3, [[0, 0, 0, 1547826, -143554596, 5076806840, -14690397052, 9640156192, 10068446634, -15677981851, 5432082326], [0, 0, 0, 59972977, 9309905079, 39502059749, -57937046823, -92300643984, 105120474323, 58827032976, -54609678251], [0, 0, 0, -1028137956, -298262561471, 523495681401, 40053128786, 123361769141, -107060638445, 154811816725, 37506610082], [0, 0, 0, 1896497045, -214577078128, 407387299144, 1048699691766, -897770058776, 352313685893, -1132587175537, 121038783425], [0, 0, 0, 6427169449006, -7307715034705, -5418733795132, 2958775079112, 571651586444, 8316864884448, 5696501158945, 12882235214794], [0, 0, 0, -13562301291071, -8521234848302, -759893043968, -34019900517420, -41900192501089, -34142602873025, -3845844304921, 35029294501900], [0, 0, 0, -220254068554487, 181447435285669, 71679650619690, 74575302814911, 35503283656059, 68358530802675, 69191899518596, 149536305485850], [0, 0, 0, -260051421647250, -226488670478494, -115768750186228, -372239253979, 26008748758985, 52853646482508, -11952118716687, -77338915265244]])
def B12 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 0, 0, -138049, -141203640, 48762633, 560043556, -559781390, -48859906, 141059204], [0, 0, 0, 0, 2910331, -1440999614, 2655488610, -624148244, 545425986, -2536233961, 1403572092], [0, 0, 0, 0, -8486070019, 10202406381, 31541169250, -26240610895, -29468021178, 24607610146, -4934270887], [0, 0, 0, 0, -30454850528, 62839873118, -68123325030, -54240592739, -39532353386, -27258367304, 135451386221], [0, 0, 0, 0, -548071874647, 70294090814, 33067940053, 111047240936, 80722674050, -62236377826, -83705731302], [0, 0, 0, 0, -3029112298350, -10521573878809, -780338301143, -75814593238, 3358720453670, 9600565930839, 6689673976206], [0, 0, 0, 0, -3795207027104, -13289806258425, -10288223023825, -10696416084264, -9735235834952, -7374608651037, -8470767557188]])
def B13 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 0, 0, 110274029, 78838928, -187206375, -189429227, 77151254, 110868390], [0, 0, 0, 0, 0, 424049660, -480400672, 43589003, 58800176, -464867073, 417398486], [0, 0, 0, 0, 0, 732823600, -1254918571, -2876222771, 2798063901, 1309816136, -823869535], [0, 0, 0, 0, 0, -11886359783, -7256868701, 498894400, 300305201, 8128502562, 12682056332], [0, 0, 0, 0, 0, -413180867733, 496695346813, -406107718435, 292610963173, -619269655968, 302924354205], [0, 0, 0, 0, 0, -1421652735309, -1775349737078, -1287234574893, -1653370946829, -1155132143501, -1518172663255]])
def B14 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 0, 0, 3559081, 58833165, -59260425, -3538316], [0, 0, 0, 0, 0, 0, 158527651, -10266098, 8468634, -153075433], [0, 0, 0, 0, 0, 0, 18702768, 777426788, 772350247, 9959258], [0, 0, 0, 0, 0, 0, -1673686904, 29958160, 32726942, -1733498631]])
def B15 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 0, 0, -12345114, -12379904], [0, 0, 0, 0, 0, 0, 0, -256636776, 255915577]])
def B16 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 264661178, -3406759845, -52326837919, 200688143895, -1190887323985, -5897455130190, 3760468788906, -5632216368878, 1679012945136], [0, 0, 1331666739, 11621901457, 896325762663, -7821801579219, 11593624005971, -10463480393673, -2736022324799, 5417424681906, -3266018747702], [0, 0, 417477701627, 3493234722874, -9918259083590, -10332362213599, 22680589996281, 14496398609899, -75118453652422, -69082657603356, 4443321626778], [0, 0, 7834130515828, -18846280654064, 111242539968365, -213153839803480, -430529201226625, -189020963080248, -257923728943577, 116189413668431, 27037179319678], [0, 0, 44187147604326, -54193285640089, 73742602223391, -190338269595426, -215086426646164, 99850996107057, 193757143277990, -329620817626276, -1316564805289146], [0, 0, 37141855063159, -110137321910021, 738909815077582, -3179018545023378, 143797105493168, 1609315067913186, 1343960108852809, -650304437181372, 965927822900890], [0, 0, -402575665797165, 2113365574833576, -8849689253348276, -2279528375196310, -1286679046979371, -173687568997106, 481681792371098, 721743918055181, -179409879639784], [0, 0, -27497788586928628, 61425721446993304, 15760837096924504, 1056213714637010, -520581702099399, 301767381153676, 750540197042237, -556612800451964, -2363505181108670], [0, 0, -154753877631542624, -67157803979879368, -8461282171078781, -2289650460073036, -785202175448278, 232633188277753, -1376781288551441, -1628639045869572, -2221381063909369]])
def B17 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 106517, -3302344, 87712355, 5641076470, -28556741428, 57337689974, -57318500090, 28566462140, -5847018184], [0, 0, -634691684, 1763306345, 200837790305, -10758466988, -1021463131058, 1068728129212, 814261303936, -1437520373540, 456279311802], [0, 0, 4114622818, -362300812228, -4277152953818, 17950790666945, 946842962827, -4049388137482, -6583114939580, -6798017793173, 4242412945205], [0, 0, -54129044684, -2710223180025, -569655805315, 13529356244056, -3783197106908, 5143681064597, 15337227260737, 12149289632015, -9030749479421], [0, 0, -360735486219, 6068147720891, -16638994199609, -273341903890, 30075847254164, 22729174186358, 7009776244283, 1216521859900, 12709136029484], [0, 0, 5372894070626, -193069630169194, 383733489531782, 72173193924450, 378105773137818, 174926200052248, -108336751192720, -312731455903539, -521651353979139], [0, 0, -16462294836541, 703046488120702, -1537558560523930, -278785200841543, -313200896734673, -91919007600686, -97509967581507, -539516708545070, -1344141544921008], [0, 0, -997388023141138, 7798193412104214, 3377331108600996, 1177148267904064, 314309446797882, 30618831848559, 164302570096876, 295035806339608, -222118292563547], [0, 0, -24905766061703944, -2737914728875593, -864648554818699, -381539522008294, -141462370323250, -91636767457029, -134035339103589, -139231307609363, 46019550011023]])
def B18 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 173301, 1618593, 177303019, 5066378828, -15585441293, 10729844080, 9673477237, -14625729494, 4917523744], [0, 0, -67862902, 737441974, -86573326048, 27096548981, 187444675087, -134656232108, 50357854237, -220626610522, 107849976641], [0, 0, 1136885648, -3460534877, 16109941485, -139572730963, 214995835614, 530380822394, -607631341125, -261020001749, 86319633624], [0, 0, -21191823163, 46220624244, 1237437394516, -1955884347189, 595951507017, 409006627439, 1151457757649, -301650867939, -195443082196], [0, 0, 26453995631, 674842717650, 166364433725, -1967060585699, -1875249772790, -1578750676604, -1297741041814, 476583104848, 3492098576163], [0, 0, -284948687891, -1644529900379, -14904445398937, -414312589118, 8682650837092, 14791350601627, 11766578657654, 13970052207226, 14612417882784], [0, 0, 316290024430, -73906607724403, -195692388094985, -142316093260839, -67847203158392, -21700452629639, -13083364128476, -38392421101031, -102429196565164], [0, 0, 21348262656141, 666103007869606, -155583351219000, -47095556649239, -244043217672, 34577495684385, 23440384122977, -17799739959638, -121360142684142], [0, 0, 13850118289137310, -414854410551315, 95929248603991, -11125340962153, 85150756962645, 63407975802999, 108074054606274, 48990219094322, 72281929230815]])
def B19 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 0, 2650, -45397, -156232761, 98230716, 492922594, -495728401, -96972830, 157873235], [0, 0, 0, -289183, -9698369, -1142396116, 2081282454, -720951013, 794197060, -2060577987, 1053585801], [0, 0, 0, 4477954, 2225212039, -10087493472, -7586214676, 14599764085, 14693476214, -5733100744, -8229588649], [0, 0, 0, -149184788, 82505732185, -40044724361, -40682957373, -29435672577, -15431468579, -26999109, 29142601336], [0, 0, 0, 12783536605, -84054008382, 80924765179, -129575192519, 53626060413, 92447441683, -19689407824, 271442475409], [0, 0, 0, 109113670969, 576763678039, 777394248278, 137104323542, 240498414751, 69844413944, -400107653194, -93178085251], [0, 0, 0, 1271142716873, 2940187131434, -532928606567, 5042827285317, 2619096103992, 3166795963903, 6864683645535, 2318667396665], [0, 0, 0, 182697407286187, -14581492815773, -13829563497652, -11158694612282, -11237210900242, -10325348381620, -8307023354865, -9189014029507]])
def B20 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 0, 0, -8535, 62423290, 7676079, -70391401, -69856363, 7779493, 62345613], [0, 0, 0, 0, 729086, 157274097, -262686503, 148039807, 81746211, -294989234, 170419865], [0, 0, 0, 0, -64102803, -362586023, 1163130137, 1851753121, -2011307934, -768973084, 152890405], [0, 0, 0, 0, -355608086, -3657851586, -1759645795, 297290911, -444463689, 1668786522, 3508427642], [0, 0, 0, 0, 2853071497, -4013504730, 6639576401, -4079986812, 3667618516, -7008844484, 3578926541], [0, 0, 0, 0, 2427736454739, 810813665549, 489210281524, 997060576944, 606041448528, 1128646535500, 792227205071], [0, 0, 0, 0, -3178822449390, 1488690327213, 2191611174210, 1355995285109, 2041370562329, 1183721789102, 1909762556871]])
def B21 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 0, 0, 2074401, -110765, 12576461, -12605635, 117838, -2072783], [0, 0, 0, 0, 0, -9888864, -46329272, 1283480, -1112248, 46208274, 9757653], [0, 0, 0, 0, 0, 117392497, -26091378, -18020257, 21418875, 25168438, -119286308], [0, 0, 0, 0, 0, -11838860, -95183692, 283220229, 281169261, -98250213, -3860427], [0, 0, 0, 0, 0, -16089125, 594948649, 203734756, 203355610, 595384093, -14608462], [0, 0, 0, 0, 0, -1375452312, -15978130, -43367911, -46569334, -23750734, -1356942163]])
def B22 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 0, 0, -150400, -3161709, -3167152, -149686], [0, 0, 0, 0, 0, 0, -19620807, 873587, 984499, -19568409], [0, 0, 0, 0, 0, 0, 4489004, 81516474, -81355393, -4954948], [0, 0, 0, 0, 0, 0, -192775540, 11212331, -11171064, 193230255]])
def B23 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 0, 0, 2563446, -2572860], [0, 0, 0, 0, 0, 0, 0, -44167813, -44006209]])
def B24 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -166592, 67479335, -4412938309, 20412404044, -40076693162, 39143841721, -18993303019, 3811541487], [0, 0, 0, 759316451, -79728826430, 447797879110, -899831729791, 529373622823, 615417641739, -857765767309, 310410311707], [0, 0, 0, 2698339333428, 416036483350, -14314944148393, 2218132310520, -2722108887200, -15740336829548, -18713053533158, 11319680533517], [0, 0, 0, 6284987021278, -27221170890466, -56293424414111, 138138572999820, 156949335647286, 66722911527085, -38670423929517, -32160652852743], [0, 0, 0, -28417944662384, -4028738229685, 334490731890266, 175891467416461, -23738951812398, -146173787388205, -153290569541651, -66923826558050], [0, 0, 0, 3979692841958, -47222843532946, -246035102474926, -251573408044960, -113094860732438, -78755163444888, -324533128023291, -934261605126418], [0, 0, 0, -331819290925659, 2096373817896954, -56072780921138, 66653365158344, 200356439697255, 107200176056233, -129552580980508, -98845290924745], [0, 0, 0, -7040588023954616, -1118652948352942, -678846109148152, -70333710780884, -6648431585797, -170847905184867, -197995335992592, 308247455553164]])
def B25 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 2422599, -61755372, 4685180524, -14176928851, 9622394642, 9560755852, -15519203948, 5416333521], [0, 0, 0, 65416983, 12558310647, 37689501023, -60571771268, -99577309547, 113903577811, 55218041933, -56942670885], [0, 0, 0, -612620626, -293446611254, 534830626908, 48947010573, 99152920909, -85841016735, 134314701606, 22357106398], [0, 0, 0, -22564033425, -201279357198, 242667080513, 882141606329, -787988063926, 281586863437, -992078203210, 157048895249], [0, 0, 0, 3317926473550, 3628270126466, 3172385499973, -6781070372122, -7069775556734, -9671160914275, -3188031344156, 43229673199], [0, 0, 0, 5114458644, 27854157333555, 16713936616991, 14021118604056, 23601465426589, -4860793668064, -20002091209965, -68100969480584], [0, 0, 0, 92221983613819, 249363700085744, 110379477985076, 86173785771175, 37213709606317, 54974224898991, 58904915974333, 138504255621976], [0, 0, 0, -639525044302569, 181383049835684, 93666534920665, -26442377705178, -46828514116352, -69795548313113, 6939647998702, 78398571534032]])
def B26 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, 155, 72315, 153640349, -93062754, -492703521, 493537746, 92685008, -154129521], [0, 0, 0, 40167, -5440180, -1145516702, 2047655925, -670715382, 783137255, -2047209507, 1042418840], [0, 0, 0, -4344610, -2240913301, 8891562255, 7151287104, -12882837239, -13018339891, 5018361190, 7058519266], [0, 0, 0, 65267720, 87221741234, -39842183901, -40677210326, -31394804760, -17381918455, 111702919, 29653792256], [0, 0, 0, 24632160979, -120982871271, 125786376436, -205218678431, 61626422644, 112278270490, -61829579616, 374585392017], [0, 0, 0, -209032128972, -530877523239, -966830209705, 95933548626, -118495989704, 138902475347, 907039777651, 347082123145], [0, 0, 0, 6754864003894, 8367128833805, 4682399411411, 8982218073509, 6260355054302, 6143762584331, 8771224983060, 4183121134927], [0, 0, 0, -66383996423114, 14048643144883, 14200363727369, 9633087157604, 9716863839242, 8131197193228, 4711059784128, 6153507769699]])
def B27 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -317, 35550, 46719794, 10477932, -57122415, -57192890, 10596571, 46517940], [0, 0, 0, 7434, -931184, 98504724, -152930697, 47703736, 58466740, -152896909, 100806861], [0, 0, 0, -1504762, 147705440, -408100091, 470646670, 2849914551, -2816160771, -606423746, 479069717], [0, 0, 0, 27120636, 3841047855, 7533213178, -1682557697, 659989278, -2033238711, 75712735, -8896479333], [0, 0, 0, -1588592255, -9373834151, -12903531134, -40494330397, -2946362355, -14073386783, 23227148569, -4124199374], [0, 0, 0, 43874177350, 486183983754, 130267225157, -16995443919, 233982248617, 196027171553, 443652725454, 299895974449], [0, 0, 0, 64027813122, 2363905501810, -1539642761895, -455962117722, -1092443514737, -597822593557, -1219560905757, -151462747066], [0, 0, 0, 120048913769596, -6424834262850, -1116543909847, -2419365378183, -1393140650874, -2223097497202, -1188318271219, -2501222609798]])
def B28 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 0, 265, 706010, -71777, 8018181, -8027675, 78242, -707406], [0, 0, 0, 0, -2777, -17146572, -20135753, 1382454, -1270560, 19843238, 17213073], [0, 0, 0, 0, 6522, -27165590, 23741451, 2497604, -2735356, -23365397, 27245115], [0, 0, 0, 0, 3824656, 1618086, 34171788, -187853900, -187548411, 36114028, 1197837], [0, 0, 0, 0, -4140972, 91215569, -294846449, -54857251, -55064394, -298988517, 90968221], [0, 0, 0, 0, 14572398, -507824539, -148864917, -31619484, -31780488, -150662198, -506124469], [0, 0, 0, 0, 6308860288, 94910121, -26268128, 60024666, 60178689, -25914348, 94328171]])
def B29 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 0, 0, 79780, 45401, 1434622, 1442682, 43046, 80546], [0, 0, 0, 0, 0, 3616405, -6182682, -44356, 18306, -6086644, 3617927], [0, 0, 0, 0, 0, -9057587, -5396443, 605847, 731064, -5281284, -9049488], [0, 0, 0, 0, 0, -1778069, 6266199, -24010226, 23852035, -6049617, 1892971], [0, 0, 0, 0, 0, 35688299, 88925486, 20394324, -20331202, -90765378, -36055197], [0, 0, 0, 0, 0, 3295546872, -1175166850, -558523473, 558044672, 1201281269, -3291092750]])
def B30 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 0, 0, -10533, 521888, -523574, 10325], [0, 0, 0, 0, 0, 0, 2637402, 69846, -34563, -2592520], [0, 0, 0, 0, 0, 0, 922408, 8959168, 8932677, 1060659], [0, 0, 0, 0, 0, 0, -117660723, 13167326, 13135008, -119518059]])
def B31 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, 0, 0, -401632, -402129], [0, 0, 0, 0, 0, 0, 0, -7448774, 7439557]])
def B32 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -18082651, -5060017720, 15258394217, -10341421007, -9799371879, 15160044916, -5115659083], [0, 0, 0, 0, -32080404629, -67629085534, 95735945100, 272683509025, -314339441255, -96974049469, 116079750141], [0, 0, 0, 0, -428179943580, 605077953992, -259052808113, -629849582142, -613624904849, -382173846036, -53519349255], [0, 0, 0, 0, 919439201986, -2323445949421, -1048320644161, -1510572597178, -577031430567, -740660282603, 1132196583309], [0, 0, 0, 0, 2126738936421, -191060027531, -21859421114247, 6345057176760, -9424679086864, 17795333330930, -7055645002232], [0, 0, 0, 0, -77443738332806, 19104725185420, -7672763721983, -8024942839680, 25445201088369, 74171119019532, 145775137600223], [0, 0, 0, 0, -209321495891245, -128846609492411, -18368055906514, 16254659640134, 31996902238425, -22815569381634, -88365290816629]])
def B33 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -138688, -146478015, 53569378, 575491707, -577228145, -52006383, 146683735], [0, 0, 0, 0, -1077508, -1422797519, 2617058132, -625110691, 560382513, -2517952364, 1388443641], [0, 0, 0, 0, -12831174798, 13474029906, 32870042038, -32110331635, -34922589394, 26397319953, -649021119], [0, 0, 0, 0, -40365065326, 72563000308, -85037067684, -43315932193, -23790748048, -30782945507, 168887365889], [0, 0, 0, 0, -940681692649, 75456414480, 95470713160, 254232845688, 215548543088, -23121094239, -117822986926], [0, 0, 0, 0, -1089278988963, -10290653698396, -262152334436, 66341365871, 3375570941898, 9750945914194, 6298890690566], [0, 0, 0, 0, -6045560546791, -13081325691167, -11087167335746, -10369139853460, -9086952993918, -7254618202014, -6668836856100]])
def B34 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, -15349, 64142915, 5895518, -70089104, -69873661, 5902955, 64005757], [0, 0, 0, 0, 823924, 158674191, -284727342, 164455681, 95821009, -316106286, 181056839], [0, 0, 0, 0, -40132478, -390977987, 1238986803, 1841529611, -2003824206, -855405372, 185599381], [0, 0, 0, 0, -306831545, -3791389704, -1597468803, 206628362, -394474038, 1582700950, 3596245626], [0, 0, 0, 0, 2598676819, -3078718281, 5629029594, -3757043623, 3384032715, -5991144527, 2700135187], [0, 0, 0, 0, 2405850208979, 748633752869, 404095532169, 933391174292, 523166848172, 1067718760799, 707881069126], [0, 0, 0, 0, -2881944533162, 1481889092486, 2176371216547, 1356070191631, 2029811064988, 1187984348979, 1905073967667]])
def B35 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 252, 705439, -72563, 8012151, -8032571, 76523, -705928], [0, 0, 0, 0, -2864, -17166371, -20125920, 1346061, -1310088, 19815097, 17246940], [0, 0, 0, 0, 6630, -27145910, 23791833, 2498421, -2722049, -23395227, 27221370], [0, 0, 0, 0, 3922183, 2275969, 35323121, -191920144, -191337811, 36872397, 1567148], [0, 0, 0, 0, -4495388, 93250826, -294386582, -54996498, -55019482, -298970663, 92888674], [0, 0, 0, 0, 13993958, -507497105, -151870141, -33655220, -33786225, -153677685, -505724074], [0, 0, 0, 0, 6300126951, 92315409, -30133247, 59723160, 59797228, -29731831, 91807078]])
def B36 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -2, 94969, 59125, 1118382, 1115378, 57480, 94650], [0, 0, 0, 0, 595, 1633603, -4968334, 108426, 124982, -4861956, 1663043], [0, 0, 0, 0, -478, 8251166, 2808751, -869518, -812493, 2665528, 8196536], [0, 0, 0, 0, -2545178, 3478212, 14683767, -50090938, 50263170, -15022809, -3979280], [0, 0, 0, 0, -1625093, 17565946, 80721085, 25580325, -25606321, -82901563, -18209119], [0, 0, 0, 0, 137688842, 367830794, -79646898, 466021, -349035, 78907977, -368627481], [0, 0, 0, 0, 193350454107, -33842004979, 10663527794, -4263200710, 4266728994, -10648106876, 33858178539]])
def B37 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 0, 28407, 653, -313714, 314693, -545, -28385], [0, 0, 0, 0, 0, 82661, -1251693, 870, -8882, 1235933, -77891], [0, 0, 0, 0, 0, 1513018, 98549, 131692, -142585, -98167, -1517910], [0, 0, 0, 0, 0, 204027, 331364, 5379443, 5359078, 367031, 164454], [0, 0, 0, 0, 0, -4259777, 15386007, -861223, -862257, 15593718, -4249335], [0, 0, 0, 0, 0, -31103064, -8455717, 1611139, 1618786, -8427710, -31019038]])
def B38 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 0, 0, 8017, -106770, -106697, 7871], [0, 0, 0, 0, 0, 0, -425520, -26204, -36789, -420747], [0, 0, 0, 0, 0, 0, 297350, 2200622, -2197913, -245599], [0, 0, 0, 0, 0, 0, -4539988, 563224, -564949, 4605808]])
def B39 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 0, 0, 35328, -35361], [0, 0, 0, 0, 0, 0, 0, -1137939, -1136859]])
def B40 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 200772627, -50467740, -856022723, 857978175, 48473969, -200489642], [0, 0, 0, 0, 0, -3298865661, 5779790776, -1046668088, 1221498668, -6069853687, 3470234450], [0, 0, 0, 0, 0, 18584863973, 19822367073, -35512026044, -35655815586, 17360147884, 16856964731], [0, 0, 0, 0, 0, 764695430748, -1081941156496, -28388239489, 59009185532, -721636322194, 1237380782123], [0, 0, 0, 0, 0, -5643554167028, -6197598532375, -5959587790403, -5887929175527, -6020786742742, -5298607862438], [0, 0, 0, 0, 0, -14718277527827, -4982131169287, -2775705753187, 2263130317465, 10202466002347, 10517986192866]])
def B41 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 110148153, 78596238, -187271490, -188824120, 77242851, 110605570], [0, 0, 0, 0, 0, 422704830, -478239191, 47920282, 54214629, -466993146, 418700964], [0, 0, 0, 0, 0, 798653309, -1347053700, -3028504903, 2950526819, 1351698581, -872721701], [0, 0, 0, 0, 0, -12996293970, -7485838785, 174583173, 543658148, 8273583097, 13707733082], [0, 0, 0, 0, 0, -392334169770, 462924899103, -405010705396, 258414962348, -617827085369, 248644566099], [0, 0, 0, 0, 0, -1183073021786, -1610393444360, -1064379679494, -1486134368845, -929578814275, -1367548592124]])
def B42 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, 2073862, -110036, 12576853, -12601540, 120711, -2073482], [0, 0, 0, 0, 0, -9880392, -46284669, 1329073, -1056995, 46239157, 9751380], [0, 0, 0, 0, 0, 118016331, -25912140, -19481298, 20055442, 25427822, -119158289], [0, 0, 0, 0, 0, -8455631, -91197013, 280080204, 279233135, -93235807, -7232045], [0, 0, 0, 0, 0, -11352873, 605002565, 198937114, 199286624, 604698556, -12750603], [0, 0, 0, 0, 0, -1361706366, -10071013, -41425931, -43310428, -16061717, -1350410635]])
def B43 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 79857, 45176, 1434407, 1443025, 42934, 80601], [0, 0, 0, 0, 0, 3623615, -6191573, -46315, 18015, -6086569, 3624031], [0, 0, 0, 0, 0, -9048703, -5396677, 607047, 729062, -5287875, -9049301], [0, 0, 0, 0, 0, -1797421, 6285364, -24088733, 23921634, -6073112, 1909040], [0, 0, 0, 0, 0, 36470988, 90008999, 20622392, -20550291, -91921619, -36705403], [0, 0, 0, 0, 0, 3589862178, -1288205982, -613058625, 612005393, 1319876413, -3584461715]])
def B44 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 28416, 647, -313733, 314708, -525, -28388], [0, 0, 0, 0, 0, 82706, -1251107, 1383, -8517, 1235783, -78275], [0, 0, 0, 0, 0, 1513156, 99445, 134014, -140319, -97853, -1517915], [0, 0, 0, 0, 0, 195683, 299043, 5311310, 5292721, 331146, 172971], [0, 0, 0, 0, 0, -4115029, 15384561, -777320, -778406, 15586819, -4095702], [0, 0, 0, 0, 0, -30978535, -8135999, 1554273, 1562624, -8111747, -30898750]])
def B45 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 3147, 3233, -72166, -72592, 3263, 3197], [0, 0, 0, 0, 0, -8791, -266568, -13379, -11153, -263309, -8255], [0, 0, 0, 0, 0, 480101, -16161, 23044, 17602, -16649, 480524], [0, 0, 0, 0, 0, 106766, 31952, -1022729, 1017531, -24079, -94660], [0, 0, 0, 0, 0, 341531, 5204388, 175495, -180208, -5270490, -350624], [0, 0, 0, 0, 0, -26401076, 1857622, -2553908, 2558726, -1805726, 26406518]])
def B46 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 0, -205, -16331, 16357, 198], [0, 0, 0, 0, 0, 0, -94188, 2017, -286, 92774], [0, 0, 0, 0, 0, 0, -73152, 375627, 375096, -81278], [0, 0, 0, 0, 0, 0, -1051505, -217609, -217588, -1063466]])
def B47 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 0, 0, -7486, -7530], [0, 0, 0, 0, 0, 0, 0, -108819, 108190]])
def B48 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -1199249299, 1187674004, 1220883323, -1254094214], [0, 0, 0, 0, 0, 0, 2067443811, 47968500876, 18758403352, 61712574620], [0, 0, 0, 0, 0, 0, -100898342818, -260790561244, 279129110431, 121244617088], [0, 0, 0, 0, 0, 0, -1174432768626, -120607591906, -685536004748, 341470116192]])
def B49 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 3551630, 59334714, -59023287, -3653305], [0, 0, 0, 0, 0, 0, 158655379, -10122042, 8831601, -152840630], [0, 0, 0, 0, 0, 0, 25325663, 784342926, 788772168, 19922855], [0, 0, 0, 0, 0, 0, -1708581335, 46352967, 53562589, -1773558266]])
def B50 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -150526, -3162542, -3166542, -149878], [0, 0, 0, 0, 0, 0, -19639686, 867928, 993023, -19569470], [0, 0, 0, 0, 0, 0, 4328924, 81076256, -80949782, -4856307], [0, 0, 0, 0, 0, 0, -195606381, 11119897, -11095758, 196238364]])
def B51 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -10500, 522114, -523497, 10327], [0, 0, 0, 0, 0, 0, 2637440, 66646, -37559, -2591804], [0, 0, 0, 0, 0, 0, 954700, 9066496, 9044570, 1073577], [0, 0, 0, 0, 0, 0, -110666819, 12516961, 12484685, -112474469]])
def B52 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, 8026, -106819, -106667, 7884], [0, 0, 0, 0, 0, 0, -425278, -26426, -36642, -420886], [0, 0, 0, 0, 0, 0, 274076, 2182030, -2181083, -224053], [0, 0, 0, 0, 0, 0, -4596257, 526700, -529055, 4657219]])
def B53 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -204, -16329, 16357, 197], [0, 0, 0, 0, 0, 0, -94233, 1927, -373, 92762], [0, 0, 0, 0, 0, 0, -74161, 382010, 381398, -81740], [0, 0, 0, 0, 0, 0, -1041189, -214058, -213968, -1054115]])
def B54 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, -61, -4295, -4289, -59], [0, 0, 0, 0, 0, 0, 34176, 378, -1324, 33620], [0, 0, 0, 0, 0, 0, 81602, 260258, -260448, -96132], [0, 0, 0, 0, 0, 0, 123620940, -42177621, 42179589, -123527781]])
def B55 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 193480304, -197108083], [0, 0, 0, 0, 0, 0, 0, -12327864942, -12100970300]])
def B56 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, -12352816, -12376792], [0, 0, 0, 0, 0, 0, 0, -259796062, 259292798]])
def B57 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 2557982, -2576591], [0, 0, 0, 0, 0, 0, 0, -43564185, -43249555]])
def B58 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, -401194, -402302], [0, 0, 0, 0, 0, 0, 0, -7567446, 7546598]])
def B59 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 35329, -35358], [0, 0, 0, 0, 0, 0, 0, -1120682, -1119768]])
def B60 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, -7486, -7530], [0, 0, 0, 0, 0, 0, 0, -109289, 108642]])
def data : Cert := ⟨⟨-18451212885830574642456801214540267074, [], [(107554789618393772219385547587584, ⟨7, (fun i => if i = 7 then 1 else 0), 28⟩)]⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60],
  [], (fun a => Int.ofNat ((203948981307578684904206270043701817982341332945989518774535446416145300374635672017714676601386515149113356387632578614729953180958557057720565199160505592741599786101630568457927163700646386811267456979519826213411513140418393000908154802063575960421569002573167684334804373137709820040186594105307497334444897318559662931402472604773083519521618929490069945978134788861833021131712435454022953153261253031069563194531506105313235714181005797212275654533453723300000696228272950120166797690402401103818670068568238437580280469747922131082057201451390065108147646691229940666664065433600 >>> (122 * (a))) % 5316911983139663491615228241121378304) - 2658455991569831745807614120560689152), [(1, ![0, 0, 1, 1], ![10, 5, 0, 0], 1224, [(0, false, 409), (1, true, 137), (0, false, 40), (0, false, 10)], 1288987772130130874935595744249249792), (2, ![0, 1, 2, 3], ![0, 3, 10, 2], 13, [], 1806311734376981753325876061386309632), (2, ![0, 0, 1, 2], ![10, 3, 2, 0], 117, [(0, false, 40), (1, true, 10)], 823735192489082554243921759053021184), (2, ![0, 0, 1, 1], ![10, 5, 0, 0], 1224, [(0, false, 409), (1, true, 137), (0, false, 40), (0, false, 10)], 558137881282047370635631512524947456), (1, ![0, 0, 1, 2], ![10, 5, 0, 0], 861, [(0, false, 288), (0, false, 83), (0, false, 20), (1, true, 8)], 727234497939976997838884026688995328), (2, ![0, 1, 2, 3], ![2, 3, 8, 2], 65, [(1, true, 16), (2, false, 7)], 494281986321312243221545374288183296), (2, ![0, 1, 2, 3], ![1, 3, 9, 2], 60, [(0, false, 31), (1, true, 8)], 567114635654591595670751612728508416), (2, ![0, 1, 2, 1], ![1, 5, 9, 0], 624, [(0, false, 313), (1, true, 105), (2, false, 33), (2, false, 9)], 419270589449074992051902782893981696), (2, ![0, 1, 2, 2], ![1, 9, 5, 0], 624, [(0, false, 313), (1, false, 97), (1, false, 25), (2, true, 9)], 419270589449074992051902782893981696), (2, ![0, 0, 1, 2], ![10, 4, 1, 0], 624, [(0, false, 209), (1, true, 65), (1, true, 17), (2, false, 9)], 481130462009431122370382846591238144), (2, ![0, 1, 2, 1], ![0, 5, 10, 0], 117, [(1, true, 40), (2, false, 10)], 429772111508009904863127094626877440), (2, ![0, 1, 2, 2], ![0, 10, 5, 0], 117, [(1, false, 28), (2, true, 10)], 429772111508009904863127094626877440), (2, ![0, 1, 2, 3], ![0, 4, 10, 1], 60, [(2, false, 15), (3, false, 8)], 441231269924932360335380404601094144), (2, ![0, 1, 2, 3], ![0, 5, 10, 0], 65, [(2, false, 16), (1, true, 7)], 332920416699198700296396562824691712), (1, ![0, 1, 2, 1], ![1, 5, 9, 0], 861, [(1, true, 288), (1, true, 83), (1, true, 20), (2, false, 8)], 316669077321826725548382509781221376), (1, ![0, 1, 2, 2], ![1, 9, 5, 0], 861, [(2, true, 288), (2, true, 83), (2, true, 20), (1, false, 8)], 316669077321826725548382509781221376), (2, ![0, 0, 1, 0], ![12, 3, 0, 0], 182, [(1, true, 43), (1, true, 8)], 139532730795507132141783820747669504), (3, ![0, 1, 2, 3], ![0, 2, 10, 3], 1, [], 340529476372987518153282599891501056), (2, ![0, 1, 2, 3], ![1, 5, 9, 0], 390, [(0, false, 196), (1, true, 76), (1, true, 26), (1, true, 8)], 105403162510311220113323830468935680), (2, ![0, 0, 1, 0], ![5, 10, 0, 0], 182, [(1, false, 43), (1, false, 8)], 115674436338130272862545907827081216), (2, ![0, 1, 1, 0], ![4, 11, 0, 0], 957, [(1, true, 406), (1, true, 163), (1, true, 62), (1, false, 41), (1, false, 27), (1, true, 11)], 57482315318862939001451765240430592), (2, ![0, 1, 1, 2], ![2, 11, 2, 0], 957, [(1, true, 406), (1, true, 163), (1, true, 62), (1, false, 41), (1, false, 27), (1, true, 11)], 57482315318862939001451765240430592), (2, ![0, 0, 1, 2], ![10, 5, 0, 0], 678, [(0, false, 227), (1, true, 88), (1, true, 30), (1, true, 9)], 111893336809236228723609751303225344), (2, ![0, 1, 2, 3], ![2, 4, 8, 1], 390, [(1, true, 121), (1, true, 31), (3, false, 16), (2, false, 7)], 106137575861298861430926013269803008), (2, ![0, 0, 1, 2], ![4, 9, 2, 0], 130, [(1, false, 41), (1, false, 11), (0, false, 9)], 115753143016770303809222765526908928), (2, ![0, 1, 1, 2], ![0, 13, 2, 0], 1308, [(1, false, 655), (1, false, 315), (1, false, 145), (1, false, 64), (1, false, 27), (1, false, 11)], 2799136023960606213374320779984896), (2, ![0, 1, 2, 1], ![0, 11, 4, 0], 130, [(2, true, 41), (2, true, 11), (1, true, 9)], 111655564565289976491530481114808320), (2, ![0, 1, 2, 2], ![0, 4, 11, 0], 130, [(1, true, 41), (1, true, 11), (2, true, 9)], 111655564565289976491530481114808320), (2, ![0, 1, 2, 1], ![2, 5, 8, 0], 678, [(1, true, 227), (2, false, 88), (2, false, 30), (2, false, 9)], 106203007844260423402549015662821376), (2, ![0, 1, 2, 2], ![2, 8, 5, 0], 678, [(1, false, 262), (1, false, 88), (2, true, 30), (1, false, 9)], 106203007844260423402549015662821376), (2, ![0, 1, 1, 0], ![0, 15, 0, 0], 957, [(1, false, 406), (1, false, 163), (1, false, 62), (1, true, 41), (1, true, 27), (1, false, 11)], 50271652239886187880330643273416704), (2, ![0, 1, 1, 2], ![0, 15, 0, 0], 957, [(1, false, 406), (1, false, 163), (1, false, 62), (1, true, 41), (1, true, 27), (1, false, 11)], 50271652239886187880330643273416704), (2, ![0, 0, 1, 1], ![4, 11, 0, 0], 210, [(0, true, 57), (0, true, 13)], 92866973556831605909479201152434176), (3, ![0, 1, 2, 3], ![0, 3, 10, 2], 12, [], 88981735662578300747159122974081024), (2, ![0, 1, 1, 2], ![1, 12, 2, 0], 2400, [(0, false, 1201), (1, true, 555), (1, true, 245), (1, true, 103), (1, true, 41), (1, false, 27), (1, true, 11)], 21724088127938180231866708450607104), (3, ![0, 1, 2, 3], ![1, 2, 9, 3], 12, [], 82143292452343442907635428695736320), (2, ![0, 1, 1, 2], ![2, 12, 1, 0], 2400, [(1, true, 1109), (2, false, 555), (1, true, 245), (1, true, 103), (1, true, 41), (1, false, 27), (1, true, 11)], 20045289555081319778101992647294976), (2, ![0, 0, 0, 1], ![13, 2, 0, 0], 4637, [(0, true, 2154), (0, true, 958), (0, true, 406), (0, true, 163), (0, true, 62), (0, false, 41), (0, false, 27), (0, true, 11)], 8229192836491796513003909802885120), (2, ![0, 1, 2, 3], ![0, 6, 8, 1], 1138, [(2, false, 439), (2, false, 147), (2, false, 41), (2, false, 9), (3, false, 5)], 18584259801989134424449214652088320), (2, ![0, 0, 1, 1], ![6, 9, 0, 0], 4275, [(0, true, 1711), (0, true, 612), (0, true, 189), (0, true, 48), (1, false, 20), (1, false, 8)], 24917459953931620336362006224306176), (2, ![0, 1, 1, 2], ![0, 14, 1, 0], 2400, [(1, false, 1109), (2, false, 555), (1, false, 245), (1, false, 103), (1, false, 41), (1, true, 27), (1, false, 11)], 8524412302292542381965723972927488), (2, ![0, 1, 1, 0], ![3, 12, 0, 0], 4800, [(0, false, 1201), (1, true, 555), (1, true, 245), (1, true, 103), (1, true, 41), (1, false, 27), (1, true, 11)], 10348196393435449617423527602814976), (2, ![0, 1, 1, 1], ![0, 15, 0, 0], 4637, [(1, false, 2154), (1, false, 958), (1, false, 406), (1, false, 163), (1, false, 62), (1, true, 41), (1, true, 27), (1, false, 11)], 4202719217606349076714250141958144), (2, ![0, 1, 2, 1], ![0, 9, 6, 0], 1716, [(2, true, 793), (2, true, 331), (2, true, 121), (2, true, 37), (2, true, 9)], 21569187750930117772337564857925632), (2, ![0, 1, 2, 2], ![0, 6, 9, 0], 1716, [(1, true, 793), (1, true, 331), (1, true, 121), (1, true, 37), (1, true, 9)], 21569187750930117772337564857925632), (2, ![0, 0, 1, 2], ![6, 7, 2, 0], 1716, [(1, false, 793), (1, false, 331), (1, false, 121), (1, false, 37), (1, false, 9)], 20763073787339085973185965582188544), (2, ![0, 1, 2, 3], ![1, 5, 7, 2], 1138, [(0, false, 570), (1, true, 220), (1, true, 74), (1, true, 21), (1, true, 5)], 12121522722555030051422403723001856), (3, ![0, 0, 1, 1], ![10, 5, 0, 0], 1224, [(0, false, 409), (1, true, 137), (0, false, 40), (0, false, 10)], 18850108607573582401475740316991488), (2, ![0, 1, 1, 0], ![1, 14, 0, 0], 4800, [(0, false, 3601), (0, false, 2401), (0, false, 1201), (1, false, 555), (1, false, 245), (1, false, 103), (1, false, 41), (1, true, 27), (1, false, 11)], 6320639358469656170086477200359424), (2, ![0, 1, 1, 2], ![1, 13, 1, 0], 5232, [(0, false, 2617), (1, false, 1309), (1, false, 629), (1, false, 289), (2, false, 145), (1, false, 64), (1, false, 27), (1, false, 11)], 2914881920727688694280301255327744), (2, ![0, 1, 2, 3], ![0, 4, 9, 2], 91, [(1, true, 29), (1, true, 8)], 49678061405026534954188513369653248), (2, ![0, 0, 1, 2], ![8, 5, 2, 0], 1716, [(1, true, 661), (1, true, 221), (1, true, 61), (1, true, 13)], 422329437152451334994755024060416), (2, ![0, 1, 2, 1], ![1, 9, 5, 0], 2574, [(0, false, 1288), (2, false, 793), (2, true, 331), (2, true, 121), (2, true, 37), (2, true, 9)], 4084180860612854830071383066673152), (2, ![0, 1, 2, 2], ![1, 5, 9, 0], 2574, [(0, false, 1288), (1, false, 793), (1, true, 331), (1, true, 121), (1, true, 37), (1, true, 9)], 4084180860612854830071383066673152), (3, ![0, 1, 2, 1], ![1, 5, 9, 0], 288, [(0, false, 193), (0, false, 97), (1, true, 33), (2, false, 9)], 8553916658512942256088518563463168), (3, ![0, 1, 2, 2], ![1, 9, 5, 0], 288, [(0, false, 193), (0, false, 97), (1, false, 25), (2, true, 9)], 8553916658512942256088518563463168), (2, ![0, 0, 1, 2], ![6, 8, 1, 0], 2574, [(1, false, 991), (1, false, 331), (1, false, 91), (1, false, 19), (1, true, 17), (2, false, 9)], 3900947346099884857672928837238784), (2, ![0, 1, 2, 1], ![0, 7, 8, 0], 1716, [(2, false, 661), (2, false, 221), (2, false, 61), (2, false, 13)], 420385734683305854826100062945280), (2, ![0, 1, 2, 2], ![0, 8, 7, 0], 1716, [(1, false, 661), (1, false, 221), (1, false, 61), (1, false, 13)], 420385734683305854826100062945280), (3, ![0, 1, 2, 3], ![0, 5, 10, 0], 12, [], 4623209667681880535832688441950208), (3, ![0, 1, 2, 3], ![3, 2, 7, 3], 12, [], 9796597227648514024367336315682816), (2, ![0, 1, 1, 2], ![1, 14, 0, 0], 2400, [(0, false, 1201), (1, false, 555), (1, false, 245), (1, false, 103), (1, false, 41), (1, true, 27), (1, false, 11)], 20102527410637926952408768613187584), (2, ![0, 0, 1, 2], ![6, 9, 0, 0], 611, [(1, false, 189), (1, false, 48), (0, true, 20), (0, true, 8)], 7385255636295423914996583788183552), (2, ![0, 1, 2, 3], ![0, 5, 8, 2], 421, [(1, true, 163), (1, true, 55), (2, false, 22), (2, false, 8)], 291420052112405523677316665835520), (2, ![0, 1, 2, 3], ![2, 4, 7, 2], 273, [(1, true, 85), (1, true, 22), (2, false, 11)], 1991118555979825123830574910275584), (2, ![0, 1, 2, 1], ![2, 9, 4, 0], 611, [(2, true, 189), (2, true, 48), (1, false, 20), (1, false, 8)], 5009957680635924290383698475352064), (2, ![0, 1, 2, 2], ![2, 4, 9, 0], 611, [(1, true, 189), (1, true, 48), (2, false, 20), (2, false, 8)], 5009957680635924290383698475352064), (2, ![0, 1, 2, 3], ![1, 4, 9, 1], 364, [(0, false, 183), (1, true, 57), (1, true, 15), (3, false, 8)], 4398400402724929564093218411249664), (2, ![0, 1, 2, 3], ![0, 6, 9, 0], 273, [(2, false, 85), (2, false, 22), (1, true, 11)], 1304040940660916033178612390690816), (4, ![0, 1, 2, 3], ![0, 1, 10, 4], 1, [], 618950882007082072468618811015168), (2, ![0, 1, 2, 3], ![2, 5, 6, 2], 569, [(1, true, 220), (1, true, 74), (1, true, 21), (1, true, 5)], 290029896679987383482794490462208), (2, ![0, 1, 2, 3], ![0, 6, 7, 2], 858, [(1, true, 397), (1, true, 166), (1, true, 61), (1, true, 19), (1, true, 5)], 257498015465471009260618018455552), (2, ![0, 1, 2, 3], ![2, 5, 8, 0], 421, [(1, true, 163), (1, true, 55), (2, false, 22), (2, false, 8)], 318529397800544175750933672624128), (2, ![0, 1, 2, 3], ![0, 7, 8, 0], 569, [(2, false, 220), (2, false, 74), (2, false, 21), (2, false, 5)], 269213146001773712998559735873536), (3, ![0, 1, 2, 3], ![0, 3, 9, 3], 9, [], 613355781326905126133322244685824), (2, ![0, 1, 1, 2], ![2, 13, 0, 0], 1308, [(1, false, 655), (1, false, 315), (1, false, 145), (1, false, 64), (1, false, 27), (1, false, 11)], 107042060789363323091294087020544), (2, ![0, 1, 2, 3], ![0, 5, 9, 1], 390, [(1, true, 151), (1, true, 51), (3, false, 26), (1, true, 8)], 210889364845669723978759845969920), (2, ![0, 1, 2, 3], ![1, 4, 8, 2], 390, [(0, false, 196), (1, true, 61), (1, true, 16), (2, false, 7)], 227219108360861383378211778330624), (2, ![0, 1, 1, 1], ![2, 13, 0, 0], 4637, [(1, true, 2154), (1, true, 958), (1, true, 406), (1, true, 163), (1, true, 62), (1, false, 41), (1, false, 27), (1, true, 11)], 143465991881399314996533143797760), (2, ![0, 0, 1, 0], ![6, 9, 0, 0], 1170, [(1, false, 361), (1, false, 91), (0, true, 33), (0, true, 11), (0, false, 9)], 253759768230978446357656261099520), (2, ![0, 1, 1, 0], ![2, 13, 0, 0], 7848, [(0, false, 3925), (0, false, 1309), (1, false, 655), (1, false, 315), (1, false, 145), (1, false, 64), (1, false, 27), (1, false, 11)], 84821402100111540930547755778048), (3, ![0, 1, 2, 3], ![0, 4, 10, 1], 18, [(3, false, 13), (3, false, 7)], 555493647747652829209182265671680), (2, ![0, 1, 2, 3], ![1, 7, 7, 0], 1716, [(0, false, 859), (1, false, 397), (1, false, 166), (1, false, 61), (1, false, 19), (1, false, 5)], 225181505868009046823885495861248), (2, ![0, 0, 1, 0], ![11, 4, 0, 0], 1170, [(1, true, 361), (1, true, 91), (0, false, 33), (0, false, 11), (0, true, 9)], 320776029250913181658777632374784), (3, ![0, 1, 2, 3], ![2, 2, 8, 3], 18, [(0, false, 7)], 354141491236165221626977424769024), (2, ![0, 1, 2, 3], ![1, 5, 8, 1], 1684, [(0, false, 843), (1, true, 325), (1, true, 109), (3, false, 55), (2, false, 22), (2, false, 8)], 153039677714676186117669159698432), (2, ![0, 1, 2, 3], ![2, 6, 7, 0], 858, [(1, true, 397), (1, true, 166), (1, true, 61), (1, true, 19), (1, true, 5)], 122527899951328321543667355484160), (2, ![0, 1, 2, 3], ![2, 6, 6, 1], 1716, [(1, true, 793), (1, true, 331), (1, true, 121), (1, true, 37), (1, true, 9), (3, false, 5)], 173758373733444548171398194921472), (2, ![0, 0, 1, 2], ![8, 7, 0, 0], 2329, [(1, false, 1076), (1, false, 449), (1, false, 164), (1, false, 50), (1, false, 12)], 129478838841965807629916088303616), (2, ![0, 0, 0, 1], ![15, 0, 0, 0], 4637, [(0, false, 2154), (0, false, 958), (0, false, 406), (0, false, 163), (0, false, 62), (0, true, 41), (0, true, 27), (0, false, 11)], 129105809860584496902818513289216), (2, ![0, 1, 2, 3], ![2, 5, 7, 1], 1138, [(1, true, 439), (1, true, 147), (1, true, 41), (1, true, 9), (3, false, 5)], 102363850896133090020778536075264)], [(9, ![1, 0, 2, 2], (11928), 5712, 840, 9, [(0, 1, 0), (0, 1, 2), (1, 2, 1), (1, 4, 3), (1, 4, 1), (1, 6, 3), (1, 6, 3), (1, 6, 1), (1, 8, 3)], 514137094279751410412663232004096), (2, ![-2944, 1585, -1585, 2944], 31659, 30101, 1, 0, [], 776276891868016875021122746187776), (2, ![0, 3, 1, 4], (17302), 15568, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 1, 0), (1, 2, 1), (1, 3, 2), (1, 4, 3), (1, 3, 0), (1, 4, 1), (1, 5, 2)], 1475672412227502840882589249568768), (2, ![0, 1, 3, 4], (17302), 15568, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 1, 0), (1, 2, 1), (1, 3, 2), (1, 4, 3), (1, 3, 0), (1, 4, 1), (1, 5, 2)], 1475672412227502840882589249568768), (9, ![0, 1, 3, 3], (20250), 12510, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 1, 0), (3, 4, -3), (1, 2, -1), (3, 8, -3), (3, 8, -3), (3, 10, -3), (1, 4, -1)], 47458710420407338607500532383744), (9, ![0, 3, 1, 3], (20250), 12510, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 1, 0), (3, 4, -3), (1, 2, -1), (3, 8, -3), (3, 8, -3), (3, 10, -3), (1, 4, -1)], 47458710420407338607500532383744), (9, ![0, 0, 1, 1], (7560), 5040, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 10, -1), (1, 8, -3), (1, 10, -3)], 82955898140413054261072679141376), (9, ![0, 1, 0, 1], (7560), 5040, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 10, -1), (1, 8, -3), (1, 10, -3)], 82955898140413054261072679141376)]⟩

theorem solution : CWBounds.UpperBound 30 10 15 8944 := by
  apply MomentCuts.proof 8944 data
  decide +kernel

#print axioms solution
