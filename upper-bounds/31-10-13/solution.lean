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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[6650735836, 83835686408, 475769465600, 3632644907019, 11278005389616, 9095497080221, 25033170595785, 164255955746, 6813069926968, 0, 0, 0, 0, 385781016631992], [119198027581, 1350650725389, 7626489383699, 58269023215670, 180880257623035, 146049372886032, 401446037324773, 2721904741389, 109259122571287, 0, 0, 0, 0, -37270049485241], [-9024973825544, -47456633371782, 586526816118084, -3353147690555290, 4388835386139454, -10194768325917942, 2372219380615155, -2584375229842404, -542140462303401, 0, 0, 0, 0, -339763287622], [62115985147006, -411112623177079, -2345843640568400, 6956152665985283, -19062059294632100, -4941946963694461, 8179823315522969, -15960421435814184, 4965243384527142, 0, 0, 0, 0, -418620788666], [6638592998588111, -47895698540920592, -17551641715261940, 541404434181585344, 154046085656808288, -147295370391534720, -93156522055787200, 52415504134644296, -4084604987310438, 0, 0, 0, 0, -2058244319216], [20104479704020292, -227387026687352352, 610730592489530368, 7080737159978072, -676595595724884352, -495300564954157824, 358967497775118528, 1186031061185690880, 390092393918470912, 0, 0, 0, 0, -880679312377], [-78926037441051312, 734332680776266496, -2257275320486007808, 103027566096598464, -618413128532045568, -394411732984289152, 954545812941487232, 1119253303732566272, -1890490549772598784, 0, 0, 0, 0, 3554394188866], [174423527431901696, -1644325551332314368, 3968408164279845888, 562712128628456192, -448194763212750400, 677679457339480960, 1251264703995024128, -975200146016783360, -5294014933671926784, 0, 0, 0, 0, 2533406668481], [3602986671216606208, -28690341855464374272, -10482908737979113472, -2954105854400615936, 659766602832642688, 665559045756910208, -43914132406555464, 248293097716526496, 831162012553594880, 0, 0, 0, 0, 3362635605786], [457762890774257860608, 56341277523539623936, 3206528184723784192, -547684308267078656, -653505375211527168, -688891771481324160, 279436904435242112, 704810747939382144, -168830688725478880, 0, 0, 0, 0, 962849713818557]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[2090763030601, -5237877643206, -11886022653564, 109416377685184, -319141400370980, 408361401548883, -338684590712398, 104967533379901, -11642893870310], [1439619717798, -6625019763718, -123817310435758, 487947624092117, -788720733604096, 258239394142646, 1004083775032701, -638192153787096, 430318239203059], [461819216065838, -2075120722664437, 3653367722658518, -1681606023564237, 5043594526744053, 8139078370425973, 4722359263821483, 654832588571850, -2763315636987463], [-266657522185034, 1477177396636454, -11004057721344646, -34609451432815264, 691472044000952, 9520033078693078, -5715948541025307, -16130450133464770, 21070852675426688], [-7124095589188767, 31788049317754088, -79030664110998800, 183820945969496512, 191946845992884032, 60814927606663336, -82273491322478016, -103663209515963056, 122887127332282288], [32525389410968108, -154808070853857216, 495220675974664000, 11951252887933320, -49247675934621496, -94971196908301840, -232745019341926368, -509166542244761600, -118877316070417536], [10067558645603498, -4845633321441193, -656330121678110976, -40814512452635560, 1245262280341227, 65585031373187264, -25246228724543396, -452954787035847424, -792607860636812544], [-793566975951141504, 3497810734982306816, 817923228981965440, -186321520221812640, 2561785375157984, 309937648611897792, 137973662470497936, -329897168861608768, -489379164968029504], [63718842345636806656, 14402714917769287680, 471852063122711424, 61419526951898624, 39341473649308024, -102302825686814880, 32198984792993776, 90003592941846096, 266543372168792000]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[326873139974, 1546289452771, -8818111890356, 33785645673391, -72970200370935, 104107725377095, -52798451636055, 10448013438927, 4949657976886], [11167413572763, -9329338245007, 15699190112370, -180312081947289, 222630813335713, -10823016059931, -408523497978469, 239550460936508, -92710868075216], [42796518673507, -28945651828387, -326698994939876, 592016464789990, -929489323555820, -1155478942660898, -547315648148031, 219304712241269, -317438616521882], [172068226536622, -102793908778212, -1124019912890999, 1298460382253501, 1105169314087835, 180424642748611, -270189156471870, -504349215585774, -164384225517598], [-1870856535389494, 15619056369437, 17311425046357378, 12696758846555720, 4193482090691871, -1811900272285676, -3215986056198332, 1588570107803182, 6567893590226038], [-4977784453383250, 4349091202799070, -65627162323244, 25642725196033844, 6057821314671722, 13466132597756198, 44748094484649240, 72921850801697232, -46706047182442720], [17330829917627856, -5283371389353959, -74790616492484416, 1753013388138840, 660472959925262, -15672011843886032, 19339488159089552, 105698129213107904, 177850234121399264], [-416440504364359616, 627502074189853696, -79592005754480928, 8010373363907576, 24064467978023512, -19946116583236712, -38378382804062904, -18521796853465800, 39006169842328336], [-2133807607859247616, -1450972122173417472, -235775463603876096, -32701857901617472, 2408221937207734, 2616107874381820, -27617775128946988, 9248343566022192, 63728658191777576]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[363949196095, 59854636784, 680055752944, -9890505995983, 15997865602946, -2892158417126, -7582039336127, 608843204288, 411232745653], [98475389917, 1300223815043, -403611044793, -4353951855808, -5317238728933, 21333617747361, -13760011782505, -2943677370449, 3224418993427], [-1192855931550, 33716534463625, -102765884074607, 91168618530436, 26640474447945, -14742821171425, -62606351556076, 39038072056869, 6626801304946], [9346903814893, -31884309015855, 220925790350493, 10517642179059, -292826507126438, -378694240820440, -480749980459152, -115732122186122, -80143429962966], [-77144928483364, 1722380242320164, -2991935326232467, -3223779874523776, -1865683680844396, -1150124401568856, 456341820027593, -386746098762046, 707475816330521], [-165170654445359, -75948852507599, 813367234898725, -1541582627631820, -1287855454800131, 395155850686168, -388175386825961, 6600140654961138, -2313355921221578], [3753826445707458, -11914427602340630, -11107770526753554, -2262870423277359, 439718690450771, 2824457990645219, -250554034523116, -8655627785574502, -26689678018122728], [-7823522514186301, 50056663804027328, 14436150089417998, 4514573288650578, 5412938876324304, 4318659104360636, 3065914743478702, -8658634625649149, -26511305090998460], [422182694694770048, 67822043763863336, 23917736619470400, 7439087610750389, -2479401596933153, 1347682624474911, 9437529470355804, 14924908542167218, 13690704028188704]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[-19387431710, -47122307740, 111063320872, 174228322809, 130152969098, -1609377632080, 1701254521860, -35428958879, -253787909561], [15764377734, -517956138659, -650001642879, 3741458347833, -3420981630564, 954324580456, 781259587908, -297044773237, -148532791716], [54514581313, 518228499643, 3267852925458, -4628907625997, -4262747889252, 2583503224497, 2907282494266, -915635612106, -800665898841], [1758758358232, -12897328072655, 20765208481874, 2303793776602, -7516846140483, -13418002458859, -16122697584557, 15238901369684, -16041442687327], [-4839069014736, -7062609934042, 50546246207208, 30629075429441, 39427659183289, 36680375941424, 27371128326323, 16165101095144, 13666937364963], [-54571606540075, 335254594444949, -444354249824692, -103254432699876, -29332805253740, 247047677036193, 258975749401438, 1055164650208342, -316373422723986], [-376701475525064, 2139743135975146, 1124008579166615, 160157963101460, -1103456287418921, -1270350633733046, -673091714005872, 1136881373347835, 3052512457998754], [192531823699410, 5022338177366210, 1279810842428358, 1362705945257377, 611672894168549, -38521577158140, -700361789284391, -1719533383264563, -3348466939009150], [44787275249160152, 1768267885834261, 371084759955264, 577724725083968, 659266418552429, 637001699434402, 1681990967212574, 2627858694898682, 4016174173820708]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[-118598024, -4218409267, -31225457840, -64177618406, 163765965556, 115527807993, -271750644193, 5053375222, 81443548149], [-3539054985, 2732361163, 7644520593, -137375479005, 303821719853, -246363764793, 109881686421, 5501646055, -341283347], [-9015337656, -105651604512, -917401541441, 645279932056, 583391207964, 478848176569, 334942405122, -65860732159, -579380162207], [-80835773275, 439273176021, 493660215441, 2396735990264, 629881043281, -465028111688, 224776699670, -1064333647641, 2309664998304], [97065604442, 3904707858889, -5191026955119, -1246795698283, -2017095747589, -2298848200726, -851019339934, -243207452722, 1722065035602], [-1408816245666, 20617953434871, 6062228980654, -3504866072453, 6290213762414, 16654811746848, 13566327020493, 20910374170977, 8324086228097], [-169685217078, 1268515983381, -3313666713164, -44958547354312, 2104586955460, 41170352304643, 34081240069204, -70877675747489, 18851314031891], [36612167080028, 659118835972377, 329770894794558, 140221751332358, 90002019238806, -51996697791288, -211848022238462, -360512355482296, -520595135886970], [-8775091460785573, 74019905844951, -19726670440877, -65272189486413, -161470686884008, -147200584620188, -238040960923933, -223836711720480, -314830831672953]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 534778006, 2238534718, 2381728858, -37597580206, 11233571495, 17214135323, -19298910], [0, 1425114856, 6997710124, -32883292500, 4027682532, -62947804412, 53472993345, 2032015468], [0, 2694089500, -2053538643, 74593936601, -21765678708, -57551909048, -20116694693, 1980166138], [0, 49695470659, -303012322996, -118184033238, -93635387779, -66972649731, -106580199821, 11715062567], [0, 43878956342, 399065412846, -326794833301, -259942519445, -195740459236, -448541605935, -438368027243], [0, -23119396354, -427501207249, 310006487569, 232852215708, 132740442111, 433953028172, -1263962560230], [0, 418759687895758, 36172107102318, 21771026492089, 29361558544802, 26355040199210, 26207777452221, 2620565624267]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, -143300173, -2108684126, -4270521653, 4379030478, 6756639109], [0, 0, 5460592729, 720053127, 27303888517, 14480844878, 8212759873], [0, 0, -2038735618, -39146283190, 4535164641, -803329388, -8873342717], [0, 0, 38069270045, -11233238005, 15573593318, -74654318849, 55528922189], [0, 0, -1285739137420, 23417706997, 308892750767, -313321348811, 378340589407]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 267870695, 3395048804, 3143169783], [0, 0, 0, 7726868263, 4164150361, -5156353740], [0, 0, 0, -89993194173, 75501754636, -73882614793]])
def B9 : ℕ × ℕ × List Vec := (0, 9, [[0, 0, 0, 0, 2217001620]])
def B10 : ℕ × ℕ × List Vec := (1, 0, [[0, -2583987005813, 63164360407110, -52571160625532, -214183579065754, 1092292174489911, -1368639121828380, 470074694189505, -160897451214230], [0, -128941178061098, -448204406637235, 2482768994778958, -7063329377435869, 3396359964422234, 1728559482992046, -4156032568496349, 4628707850694043], [0, 252860728268843, 3420227268500688, -12398358861961828, 16959203535926962, 3770693373461596, -7682333056287907, -20156243631836692, 14872184956955188], [0, -5142650010971799, 8303856549277353, -82580809249453584, -190844163575060064, -316583747886422976, -241746331269488512, -56936463506087184, 25183722675847648], [0, -25794735724146608, 111315418208195088, -329486404962348672, -92318486372297136, 24248957606189644, 117940294028836928, 270806198201327616, 227230411134721408], [0, -18902412811552064, -26725438434002224, 511627440453047360, 239390705418891584, -174667123077605600, -152957439398661760, 323045824140258240, 563104089562495616], [0, -571318511641941184, 3438483944609475584, 758969425357359360, -65913622074395904, -73072915157496800, 39372956720090552, -256726931136028256, -382240643505115648], [0, -17530796630144081920, -2899792448740863488, -318628597938012544, 415355195657873472, 161507677494432608, -108563106111560288, -373884898747511552, -378081283169770368]])
def B11 : ℕ × ℕ × List Vec := (1, 1, [[0, 136972581172, 3232995486192, 3702044774364, -58100574458550, 93218577881362, -80372117475677, 7167788291641, 6828911197233], [0, -593451038745645, 1881082997413874, -1753184607614954, 640175807418617, 455291177939494, 4476462451644, -304672278598182, -324104845820171], [0, -450031581921287, 623021542193758, 2316571648592014, 596074216681289, 3866853736266774, 4070424360061251, 700048206126025, -2083518097565039], [0, 7208999403247770, -14231925126350658, -5488240504258230, 36054523920632872, 8417577925842877, -15453628463624882, 25768422913976940, -7510349189960302], [0, 20607424167384904, -38906567468391384, -24307168131472676, 30265587841454100, 36347625383599496, 15232742543953484, -65651074975406312, 40706811629742088], [0, -21524030430335944, 38311043141197488, 82798583456879776, 55185436052501568, -10460308968017586, -55223770103975224, -69922826526599120, -26840874601437776], [0, -43960614583768240, 92175426502913280, 77595449921998256, 49055669114915184, 17222744978334148, 19463493981294900, 85999253228849824, 236251040734407456], [0, -1295313793722894848, -538334919478999808, -121350517731210944, 26063729107443300, 28278978842210124, -16071235873318918, -13870306697658842, 7766024980538226]])
def B12 : ℕ × ℕ × List Vec := (1, 2, [[0, -333467744385, -306481498533, 225436670213, 6102430371001, -13062283989188, 7774365733198, -412434199442, -1201801805345], [0, -1121157663830, -1492040150687, 16435796742963, -18164388084540, -921736578800, 11694821369584, -912784667203, -2474836129726], [0, 7687349855090, -120428608284930, 161758577071246, 101970748520741, 3793514797503, -82144678203079, 50297200372412, -13178262548158], [0, -115954354747235, 903838958134436, 57231049234597, -1414599630839936, -2065530883059266, -2333493479767572, 1106806735525706, -395491475086342], [0, -371066988509820, 2165939868072894, 2274712770621588, 662754454718563, -875077361950347, -1879278873581617, -5722620983013462, 2660711014823923], [0, 3268768804964656, -15757948948823240, -6654638170818019, -6398752159802684, -4354054911153850, -2363093918041020, -6438048742071483, 3618707088779400], [0, -3549310638099507, -2151656120690940, -2751663093954916, 1758737499683256, 2505831449735588, -6492600802337261, -23535740814668168, -51211039753452648], [0, -236049763765916960, -37757881379256400, -16820132336559896, -2798602425620462, 1169118022107296, -4038858040747926, 3408593107111388, 17756831158143772]])
def B13 : ℕ × ℕ × List Vec := (1, 3, [[0, -49868259151, 59605884565, 283589056160, 332266583607, -1922556909591, 1632425303760, 53800482272, -466000691039], [0, 1366161201, -50489442100, -1052263522928, 2517333836479, -671587243273, -1062396840619, 117666896530, 210621241049], [0, 127905162685, -5844439220428, 8881332631899, 564183185974, -3320481315685, -4528751182563, -126906878853, 2865886740334], [0, 22758355708121, 23931650976159, -17005252142899, -28119252739122, -34157952840388, -23290590920500, 1114470348764, 29691744669084], [0, 39530011916005, -12310664139586, 1176470262460, 24829035024815, 27729448821831, 52494840928055, -34091902422002, 78168798789472], [0, 51022808023659, 247138430229825, 171903759417683, 83824635984725, 39341562883672, -15122109067633, -15141874363603, -26498052449377], [0, 761996660808331, -152499947803500, 99850760142127, 117880696085042, 263565357768162, 274701198547458, 2011221411177502, 150878590426786], [0, -11064691336795678, 3009788199979469, 500805190788254, -19669907864805, -132112846810204, 1175405970550920, 3731767262001106, 6953193540362958]])
def B14 : ℕ × ℕ × List Vec := (1, 4, [[0, -5847114960, -19227148922, -30083917901, 172431823960, 54297028623, -234844797875, 1007317472, 57941851297], [0, 6147416642, -44127262681, 187777330605, 107459678559, -382511707118, -600507450, 1679849606, 119665550628], [0, 113681791, 32235467263, 362358648269, -411504656842, 127955607903, -267252068130, -35816519935, 220977381734], [0, 94638361757, 429864527596, -699589259949, -250332375022, -231618901001, -3791534046, -67834317797, 736797990022], [0, 311645529548, -1764103780066, 192776274199, 511392635966, 947602918752, 1102522207004, -407635156781, 1612009967779], [0, -362338281792, 6803615058630, 3832619035324, 3952024021270, 2755177585831, 2939257710185, -1451658618132, 1806547043299], [0, 16664417684805, 7591733006220, 10738211046326, 6135847251382, 15030250157437, 12533856780473, 162010655481635, 25416088988572], [0, 4535031899701676, 261573566535433, 197135247633796, 80968342802192, -14882063343375, -243872558083737, -386459709060007, -561936028800870]])
def B15 : ℕ × ℕ × List Vec := (1, 5, [[0, 296417057, -246070555, 3557016504, 13467984089, -34085139033, 14864530286, -35611617, 5213573064], [0, -768137972, 668384450, 1194935845, 29544382129, -5169591158, -40328580610, -75789061, 4122884485], [0, 697613038, -5708021362, -50887451602, 40637864556, 20231087754, 24677031159, -334327337, -8661797195], [0, -20504826488, 59857764717, -140303346887, -91702719321, -77496062134, -59941795486, 6798415727, 902257155], [0, -107161266, -129982280805, -40205246417, -29015482300, 13428729455, -5809965396, -1773821323, 200602747288], [0, 39907880032, 442657334813, 40505502110, 73394512195, 110403085606, 78150640631, -43404974673, 300068094431], [0, 67711179215, 59769902998, 27590755834, 33255296016, 34339526537, 24075492592, 1291849425131, 58926149836], [0, 589803923348517, -17039352881138, -41402748750952, -32797691204365, -30825483807136, -35116653166452, -25876474550733, -22950024973940]])
def B16 : ℕ × ℕ × List Vec := (1, 6, [[0, 2046585, -52607131, -668121463, -1963350603, -626673965, 3267486154, 5648558], [0, -37933916, -88108045, 280262921, -4190835737, 805632224, -2307771058, 16118418], [0, -29474478, 111530804, 1493602465, -487020719, -6659704891, -1262720313, 17801171], [0, -26640606, 579046793, 14909115166, -346780879, 2739013292, 3374841238, -2618374], [0, 153345687, -72253944311, 2926409679, 1476977990, -697224112, 188176891, 325506866], [0, -38104715319, -1401875756, 35425010, -805520320, -551085556, -78066707, -291027136949], [0, -734338071715, -1116683189, -2257163278, 5379583394, 1940422634, 3418861781, 96133849762]])
def B17 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 6060740, 65996735, 884920208, 371417033, 387958983], [0, 0, -26493130, -241723697, -589764268, 289450463, 1109656040], [0, 0, -34535418, 556611937, -486219710, 1655233255, -569754659], [0, 0, -367838682, 4712152574, -327156892, -1282724065, 1178413243], [0, 0, -20088710627, -1399776875, 473555735, 6661292, -534592611]])
def B18 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, -17638123, 676685741, 57724234], [0, 0, 0, -204299765, 79742719, -997228047], [0, 0, 0, -1970467195, -85215927, 396870743]])
def B19 : ℕ × ℕ × List Vec := (1, 9, [[0, 0, 0, 0, 1143382812]])
def B20 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 82359899643, 60114151647888, -312732544811014, 361821300606267, -115491428638570, 31105432121646, 12472592006579], [0, 0, -107071913920242, 331524872703020, -344972495853546, -206238636143361, 405446381132170, -205106221483731, 1794851407479], [0, 0, 6236415521513790, -25281934339293676, -14036949627614644, -8564264567504649, -6375118502296108, -24327288851926264, 19935716551641496], [0, 0, 4286609985982235, -22261904828091028, -39308914689955528, -36214501466374472, -3965410440889010, 56423625688251304, -5223340999566921], [0, 0, -16818053243659240, 40912352571600216, -11287876878596670, -39036370137233056, -78883919838690768, -22971357316470388, -20830079604433376], [0, 0, -40153260248823712, 92223749934256160, 32562893876692516, -10035076577657800, -26362028137193212, 75264788798244128, 231547988170270496], [0, 0, -992787222810098048, -309698850402783040, 5289804314125560, 67119586229550048, 28912136917531572, -1926328624829294, -42728025139469592]])
def B21 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 4015439832756, -14291866066472, 8877330268666, 20622198537051, -27445197361647, -1897086306587, 6764032604324], [0, 0, 31939535455104, -55654611134119, -208083272935986, 284368887604646, 194016236882824, -87153012126355, 32337199952038], [0, 0, -220043207150863, -409311987604390, 512784148370169, -95513483343084, 321294006769758, -636582226749785, 9108165595240], [0, 0, -5107156594489787, 114445065953610, 6092050009261054, 6005580364680374, 3183855120665321, 7189097234421470, -8096712435592158], [0, 0, 8655919324147856, -7352012073489403, 3458255631379552, -1802740966917779, 5470086669077129, 7618289794389850, 4616369097252137], [0, 0, -3867867405842332, -15050498294351206, -10456303532161496, -6202651366333071, -3370986517458150, 1676430510447584, -10078190057283058], [0, 0, -53867326989381000, -10429491729967906, -7299620565345638, -2399831430654293, 3623340634138076, 22318667764068308, 47799709295653776]])
def B22 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 12819152049, 182222538280, 244124337755, -1936828368629, 1810002827783, 128320660637, -461842693438], [0, 0, -635346453384, -796954013437, 4069893102600, -1574392606008, -1976956857741, -136741736422, 635879589251], [0, 0, -10337353933216, 24470445966094, -1562375779476, -4417018798719, -10279238160870, 10591606712010, -10276624939625], [0, 0, 23715030078256, -14530392302036, -33922588340356, -41757392302381, -39768644044158, -10858324169561, -6761807311514], [0, 0, -681938235080006, 43784434323162, -188852179890506, -108424410358873, 2710524330315, -662833842143726, 179679104351115], [0, 0, -1782545940174135, -2039320798952658, -458128203247781, 43951724537572, -130924374030508, 1444591185848331, -1392315461503459], [0, 0, -1344904773353392, 3383811108719, -1578321665467750, -1410762083748055, -10999634650311, 3699088674454595, 6030697321672887]])
def B23 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 16846056366, 83290026795, -248001325795, 12249020450, 239848873485, 329610392, -97831398216], [0, 0, -29104329485, 242150910806, -268604197308, 123723237436, -295627405476, 13072778137, 172813199479], [0, 0, 197339404549, 654346871399, 87696557732, -1403974349900, 80576658718, 64921863220, 390737600767], [0, 0, 496951215741, 72150828562, 384463090535, 764093839442, 1290020960493, -2414869538533, 2422609406613], [0, 0, -2294845646785, 3907599569368, 2431844496009, 1075832970495, 473229815981, -1323990246032, -1942633464364], [0, 0, -3813679545404, -3189893112226, -3273155077475, -3757511074757, -3243563910151, -7858233765276, -3524084152399], [0, 0, 616357898060163, 126179402778595, 49141968985268, 52298030204610, -152791159638724, -207294916606515, -279757855492409]])
def B24 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, -77110300, -2328726611, -11269827643, -11626393837, 28386882439, 151144936, -6500416898], [0, 0, -1150984917, -2183023054, -29380676384, 35853377084, 2300978046, -43341424, -2345521004], [0, 0, 51920088, -39015254084, 34423979191, 22972829783, 12710840439, -61807081, -31287198003], [0, 0, -7351465208, -72370668352, -11816717502, -9795688471, 1494221223, 4035389129, 70639390454], [0, 0, -75941159701, 158538131477, 186992948607, 161068771776, 201017172840, -71870984768, 207990432398], [0, 0, -6106469613, -58101197412, -52554419871, -46863166556, -50502302156, -617838486613, -39087417928], [0, 0, -955174525196, -14285639209, -52360627102, -77557097881, -87155962363, 36710112582, -133808611523]])
def B25 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 68607481, 217955410, 1285942198, -129388075, -3073390709, -4573609, -311421039], [0, 0, 8939709, 498394264, 2432936896, -6603672369, 1302451841, -9958130, 287057952], [0, 0, 9552392, -577050251, -7308109145, -3309767712, -3001366662, -45624489, 417132257], [0, 0, 677973755, -13926254486, 1303943738, -715436551, -105480282, -26148978, -2874312819], [0, 0, -10507291353, 6532655967, -2897364317, -1594004620, 2644848812, -363756898, -35140975253], [0, 0, -18087726269, -1842416300, 1085132612, 540526123, -555707348, -102376029597, 5969718707], [0, 0, -134306314353, -13676124004, 4755609365, 949486286, -5753234669, 26188924376, 36476480719]])
def B26 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 4734968, -17008366, -103827890, -70079926, -461633298, 224606], [0, 0, 9587765, 101130719, 705381526, 574541226, -249498273, 188653], [0, 0, -24773593, 50368342, 855912675, -1073055605, -31718212, -1103579], [0, 0, 71006603, -3242666343, 361452707, 133888208, 18590965, 23534343], [0, 0, -13834789836, -292549211, -48139928, 271257227, -161108515, 756310911], [0, 0, -1727374339, -265087127, 4888620, 64985056, -34354099, -31730785160]])
def B27 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, -1590182, -5140628, 129568177, -16392150, 67905738], [0, 0, 1535167, 18682506, 20686868, 187331742, 7199556], [0, 0, -3964471, -345547824, 224621941, 26919881, -448345289], [0, 0, 2439317, -953188219, -326669256, 108920416, 577495723], [0, 0, -4535454604, 14302208, -52596838, 41349151, 5213152]])
def B28 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, -18299422, 100761887, -35277072], [0, 0, 0, -30911108, 52404276, 165716961], [0, 0, 0, -279207604, -62068808, -32452595]])
def B29 : ℕ × ℕ × List Vec := (2, 9, [[0, 0, 0, 0, 62302545]])
def B30 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 7005615722573, -24813188040552, 29625078439962, -11537277303045, 191266704944, 1052704719823], [0, 0, 0, 202865747478688, -709696804664920, -569101428127662, 183625319678537, -251666376965238, -4458663207673], [0, 0, 0, 227222198474591, 184735985195882, 571837098919638, 1172507997708574, -770793939333668, -259982164306501], [0, 0, 0, -1282916888597696, 2689272615190677, -156208052658249, -6170733744333568, -12962770507611744, 11048307699958142], [0, 0, 0, -2892981246715820, -3269919619331230, 1830980860340660, 12013090679768394, 11154544904310394, 20282894047623512], [0, 0, 0, -57601473473945520, -15036005262633930, 3257489748487008, 4733657469859725, -7775366248157513, -9461475100618276]])
def B31 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 1061721059339, -1086424781122, -3122942605816, 4030078642261, 191591968899, -1176314743566], [0, 0, 0, 16304529916913, 90164817754847, -30147938844173, -5597102173395, 14469729731158, -5339238395231], [0, 0, 0, 118996651365624, 42538860758742, 201737157776653, 158996695638087, 118285471500933, 96525311222168], [0, 0, 0, 136725265459444, 389884214070493, 51132360352018, 504123364590691, -1896076175140884, 1045880483027258], [0, 0, 0, 2771030291716212, -384567431999510, 344383933507702, -925764750928763, -872843888992768, -1371878650954632], [0, 0, 0, -2355098365198818, 1506973610892398, 2818404307627874, 1946373267788861, -1819225297190777, -4627925943442745]])
def B32 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -46133790726, 289084733453, 30856724808, -449674962772, 5381434727, 157426872282], [0, 0, 0, -110915661229, -247290074085, 725910273892, -190794908883, -9224369398, -265357755697], [0, 0, 0, 1232046246687, -436114488085, -308858236824, -608613907960, 260466876446, -524921589493], [0, 0, 0, 7085285486061, 4166308285838, 4537241384342, 3366111307754, -6494636607229, 3373356664274], [0, 0, 0, 8606344537122, 12901222701640, 11724438252435, 11159353427481, 35379331817365, 7199592185072], [0, 0, 0, -20903408480553, 205732506525571, -19914663063757, 39871801519258, -21910603652041, -265372214115254]])
def B33 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -5428846914, -14025173700, -763446619, 47638694727, -321766990, -16125213457], [0, 0, 0, 2971154208, 30431430396, -52812446001, 13531115820, 253082735, 15001767733], [0, 0, 0, 14005219610, 62160271581, 7331697247, -11390842513, 1107547819, -92801214965], [0, 0, 0, 126026183239, -79539669231, -54542117263, -22027872204, 3781152016, -35818125123], [0, 0, 0, -271119725583, -179285070681, -199178371576, -140091423299, 72680495624, -158678515586], [0, 0, 0, -88544919317, -75268774955, -91923903423, -66460607476, -1060919730898, -75545926700]])
def B34 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 393105106, 340941609, 1456995628, -4383643869, 14195095, -59871897], [0, 0, 0, 163380908, -458738314, -7112393232, -2389624047, 30035575, 347144622], [0, 0, 0, -406779502, -8016588334, 696202304, -439885588, 18115355, 832226799], [0, 0, 0, -7364390327, -1502882474, -689702899, -761533674, 138865425, -17904979376], [0, 0, 0, 29116465191, -2882845090, -523450745, 2370749550, -1100698070, -11822949461], [0, 0, 0, -4459471244, 49953969, -298058084, -926008970, -129374120140, 877486534]])
def B35 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -11193047, -48319809, -128606393, -436697886, 35546, -23342944], [0, 0, 0, -31544260, 898434589, 128017009, -129468943, -12557, -127837508], [0, 0, 0, -101011148, 216699782, -1282973615, 361975983, -190831, -103492238], [0, 0, 0, -4160473813, -141030744, 285819120, 22073360, 41277945, 299313906], [0, 0, 0, -361055093, -869822549, 437879679, 290859540, 86633730, -5880056494], [0, 0, 0, -236399176, -55003398, 40833333, 14337502, -22132339923, -299684289]])
def B36 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 9616017, 16054856, 20288091, 95544035, -53942], [0, 0, 0, 22642690, -86339246, -191841697, 52965270, -331423], [0, 0, 0, 29878993, -256724018, 122939416, 14026284, -305872], [0, 0, 0, -834298524, -102361548, -23105421, 106070667, -6936265], [0, 0, 0, -45375154, -14424086, -5813389, 11537019, 5866407234]])
def B37 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 3581350, -1687358, -17122119, 29029083], [0, 0, 0, -1387042, -43030439, 44649373, 24005290], [0, 0, 0, -2338127, -65033037, -46214959, -30750485], [0, 0, 0, -180647970, 5309401, -9599126, 16933540]])
def B38 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 1137866, 13491444, -7772805], [0, 0, 0, -334602, 12046029, 20859599], [0, 0, 0, -78362556, 4415761, -3807007]])
def B39 : ℕ × ℕ × List Vec := (3, 9, [[0, 0, 0, 0, 8006740]])
def B40 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -2229349028517, 6009232498242, -5068575845739, 56502346623, 953180608064], [0, 0, 0, 0, -7357532759240, 6971629737399, 16748883686880, -53388920989806, 31067495367305], [0, 0, 0, 0, -36150315041401, 147131153038509, 222607074162603, 187419173587435, 160488199955135], [0, 0, 0, 0, -981684214407846, 2397940766576974, 2449844323849157, -1291016242516056, -4309921000705986], [0, 0, 0, 0, -10187302977796206, -3744047635537767, 50082213552848, 924261520067672, -11098334448223]])
def B41 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -185257719587, 634462946676, -674691262657, 30612194468, 172158418258], [0, 0, 0, 0, 1515240048810, -7434954384198, -6698162112515, 2503799738831, 2335492678455], [0, 0, 0, 0, 16296048203862, 3071904484103, 464929790467, -8383567382058, 9527751454982], [0, 0, 0, 0, -199467953617208, -79380151337517, 9766557423428, -236459590891535, 158219067779784], [0, 0, 0, 0, -124357615696716, 78172406047308, 287514211455147, 502395332961659, 615527259204718]])
def B42 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, -38122529302, -16577487135, 77673366839, 414961270, -32249856168], [0, 0, 0, 0, 43742280731, -150837536911, 8454850815, 5583879012, 46262989931], [0, 0, 0, 0, 134982643327, -8260139267, 145102240, 2854989053, -154930679613], [0, 0, 0, 0, -99859636584, -136170133347, -115353330237, -1787036647737, -112781029421], [0, 0, 0, 0, -8333614509296, -4939414877021, -8048612069437, 1801581912544, -6971617486300]])
def B43 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -1129944988, -1326264991, 6914103910, -2174280, 311865702], [0, 0, 0, 0, 824352565, -14115683621, -2784897397, -160544445, 4697717426], [0, 0, 0, 0, 11430652174, 6152799857, 2244581934, 213240423, 17819984915], [0, 0, 0, 0, 21374631771, -3694364556, 3364497752, -41593182, -12858502295], [0, 0, 0, 0, -463343647, -1941514315, -364596348, 151321540076, -797275293]])
def B44 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -61791037, -24066180, -500484897, -647397, -36025777], [0, 0, 0, 0, 270900814, 1645967755, -110374276, 4934317, -30920481], [0, 0, 0, 0, 2823159574, -500874052, -249465570, -23086709, -1041563584], [0, 0, 0, 0, 1202688463, -85334861, -395471090, -22066319379, 3884754278], [0, 0, 0, 0, 630413202413, -84801943989, -203082215014, 353511428928, 1790320623935]])
def B45 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -19368820, -7709057, -93000750, -25620, 6827564], [0, 0, 0, 0, 56147075, -221642882, 4385535, -487566, -31242404], [0, 0, 0, 0, -514236514, -127054500, 117164751, -945804, -6333035], [0, 0, 0, 0, -43445306, 151749359, -89215465, -644887, -1167145606], [0, 0, 0, 0, -5019830, -9884124, 473477, 4138642445, -3421185]])
def B46 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, -14960693, -8395434, 26045296, 69289], [0, 0, 0, 0, 20156242, -32583777, 1074833, 29306], [0, 0, 0, 0, -67976391, -43803813, -53166027, -15457], [0, 0, 0, 0, -519401, -1107326, 1850225, -941799254]])
def B47 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 1999878, 260527, -4793839], [0, 0, 0, 0, 889597, 11617158, 1002468], [0, 0, 0, 0, -13601087, 1523997, -5591233]])
def B48 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, -1982975, -3799222], [0, 0, 0, 0, -5819904, 3037655]])
def B49 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 1651225421258, -2692847976209, 254894202919, 268348122315], [0, 0, 0, 0, 0, 40285575391754, 44395748811901, 111987552615285, 91245125815146], [0, 0, 0, 0, 0, 75563786919635, 50508100426666, -359741361290916, 383582999513001], [0, 0, 0, 0, 0, -1389596484086596, -761801593088854, 281790696190477, 638328843964049]])
def B50 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 65116591025, -259452292760, 277964567, 100699577621], [0, 0, 0, 0, 0, -132830926977, 182091539665, -50460905169, 555191911132], [0, 0, 0, 0, 0, -2292996523319, -849668261451, -4660889367479, -693555040110], [0, 0, 0, 0, 0, -60515419991278, -17368385234182, 33787531699421, -5711059236469]])
def B51 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -6802997436, -25457902751, 79049000, 6234481384], [0, 0, 0, 0, 0, -48045088743, 10162025024, 890748859, -10941917912], [0, 0, 0, 0, 0, 14872756073, -26038831053, -6484300754, -90015848190], [0, 0, 0, 0, 0, -11170024647, 7696906850, -392767166440, 24220989616]])
def B52 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 334198598, 1666147385, -977457, 173482726], [0, 0, 0, 0, 0, -5261586115, 948279139, 14770166, 1028669174], [0, 0, 0, 0, 0, 773047868, -734452850, -46687109632, 5301510649], [0, 0, 0, 0, 0, -32433177760, 26251646789, -22499266480, -189770952420]])
def B53 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 14496324, 180533471, -62754, 18625832], [0, 0, 0, 0, 0, 772169132, -60618756, 6715555, -13394206], [0, 0, 0, 0, 0, 13782072, -156312380, 4806631, 1504369263], [0, 0, 0, 0, 0, -64896479, 10126393, 7508778437, -22344675]])
def B54 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 7992094, -32328991, 28217, 3269664], [0, 0, 0, 0, 0, 118554243, 28557879, -486902, -7412214], [0, 0, 0, 0, 0, 18815914, 57586446, -10118303, 523484593], [0, 0, 0, 0, 0, -5244967, -4633095, -1204910164, -22591217]])
def B55 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -2281079, 7684952, 4160], [0, 0, 0, 0, 0, 15937098, 4730536, -36586], [0, 0, 0, 0, 0, 721370, 41129, 319548107]])
def B56 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -579853, -1547174], [0, 0, 0, 0, 0, -4187275, 1569316]])
def B57 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 31247765074346, -34666239058222], [0, 0, 0, 0, 0, 0, -378331515051244, -341023849823677]])
def B58 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -124102324487, -2548666854], [0, 0, 0, 0, 0, 0, -57872129470, 2817969629358]])
def B59 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -7156423137, -24434402], [0, 0, 0, 0, 0, 0, -915841421, 268234468379]])
def B60 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -1199830826, 3575880], [0, 0, 0, 0, 0, 0, 99843889, 33501063740]])
def B61 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -340486915, -1573079], [0, 0, 0, 0, 0, 0, -17266609, 3737290573]])
def B62 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -24249114, 9382], [0, 0, 0, 0, 0, 0, 226439, 585284302]])
def B63 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, -2750224, -20], [0, 0, 0, 0, 0, 0, -1286, 177938469]])
def data : Cert := ⟨⟨951927653498334126606377915278438838, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63],
  [], (fun a => Int.ofNat ((8517306873408580822992635312440950711289316069975693774128127414085837716647100681140559006063938283099582094835348055916608579429863923331574416072199797731650547686939266621494278282064521058705581365684506085409843544786972770251117404528616263005223015823119299612956695605494284593135405410369792880463721237531125345696364486558033799899609616648193340772753869352763361754546767463792323762744303049391144015097639865027126771661255906349055319622994776469343172971645607517112386883020691391672130039101453038809547346903302144 >>> (127 * (a))) % 170141183460469231731687303715884105728) - 85070591730234615865843651857942052864), [(1, ![0, 1, 1, 0], ![7, 6, 0, 0], 9, [], 186537872033179776527487341873550327808), (1, ![0, 1, 1, 2], ![1, 6, 6, 0], 9, [], 186537872033179776527487341873550327808), (0, ![0, 1, 2, 3], ![0, 1, 8, 4], 15, [(2, false, 7)], 271325462286361565747582312960908853248)], [(7, ![1, 4, 0, 3], (13685), 11867, 840, 9, [(0, 1, 0), (0, 1, 3), (0, 1, 3), (1, 2, 3), (1, 2, 1), (3, 8, 5), (1, 3, 2), (1, 4, 3), (1, 4, 3)], 122506438824767213947356630564732928), (7, ![1, 0, 4, 3], (13685), 11867, 840, 9, [(0, 1, 0), (0, 1, 3), (0, 1, 3), (1, 2, 3), (1, 2, 1), (3, 8, 5), (1, 3, 2), (1, 4, 3), (1, 4, 3)], 122506438824767213947356630564732928), (7, ![0, 0, 0, 1], (6048), 4032, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 10, -1), (1, 8, -3), (1, 10, -3)], 61980581417518801004057283795091456), (7, ![-2128, 1899, -2691, 515], 33287, 27629, 1, 0, [], 66908989173444571444130999340892160), (1, ![4, 1, 0, 4], (19040), 8960, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (1, 2, -1), (1, 4, -1), (3, 8, -7), (1, 3, -3)], 84065790570866838227937282918187008), (1, ![3, 0, 1, 4], (18200), 8960, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (1, 4, -1), (1, 4, -1), (3, 10, -9)], 77862498781123555615663002516193280), (1, ![3, 1, 0, 3], (13241), 8798, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (1, 4, -1), (1, 4, -1), (1, 4, -3)], 17773044832186683654937485410041856), (1, ![3, 0, 1, 3], (13241), 8798, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (1, 4, -1), (1, 4, -1), (1, 4, -3)], 17773044832186508410868785169301504), (2, ![2556, -1570, -1570, 2161], 33212, 28562, 1, 0, [], 1250604755926755647383772116025344)]⟩

theorem solution : CWBounds.UpperBound 31 10 13 10504 := by
  apply MomentCuts.proof 10504 data
  decide +kernel

#print axioms solution
