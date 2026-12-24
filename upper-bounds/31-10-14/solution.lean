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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[1518778, -20513493, -2352325788, -3497286095, -48665091666, -105275685706, -100379049381, -216553491142, -5643534566, -56016731181, 0, 0, 0, 0, -40509641], [-41562250607, -7546127428, 1843430244514, -7658209517095, 18075347612795, -18334748185602, 22598866334719, -6009417670755, 4702111595992, 1417121475038, 0, 0, 0, 0, 1144575566], [-1847877489, 2616066125346, -24260018714110, 63714355679198, -66709390816279, 4081466018044, 72685389755527, -22288959413000, 7054171785654, 2530976486060, 0, 0, 0, 0, 2734149124], [8359545789257, -58785506904237, 248386547614932, -260831431222033, -4584436181216, 527824066522490, 131004846507948, -324307210775853, 513935827113681, -14915239472200, 0, 0, 0, 0, 29976616797], [-90043450361310, 468223015097566, -991512063721698, -2138963589662296, -2745039841852436, -2409868584098953, -599756572133314, 1921362981143522, 3276251785258853, 405715408459588, 0, 0, 0, 0, 262611286814], [-14323087496373428, 69838405037489144, -110765989103831648, -131308162899252416, -34018152992130048, 50072770297493656, 26494156143095256, -62931259332687560, -98610753725701904, 154015257295205056, 0, 0, 0, 0, -383582448337890], [12694187116712126, -79863449935324576, 215810364039626688, -87892480994079904, -128488914270983552, -38407907374176424, 52970486999943696, 19203456356209576, -120660143657029632, 23259429668757036, 0, 0, 0, 0, 1476867128709638], [-23519392145599664, 78856323469005264, -159556462111277376, -242364502088615936, -68434357259248464, 91355172982161648, 135224206797399632, 48084077233248384, -149663803828977984, -503563181090265472, 0, 0, 0, 0, 7981017302611252], [-1103459715098516864, 3275932453429154304, 1437916914896598528, 409848835169217600, -45952836820392656, -104418869811472160, -13293421932439342, 71926843446621128, 58079283275787168, -111296554226970016, 0, 0, 0, 0, 233313718307074176], [3249915982875087872, 1225469552768460544, 260416986989748224, 8440814443844331, -27744462604344676, -5259688988056116, 21579425920729472, 18801340873008500, -24985559864711988, -84138083212745392, 0, 0, 0, 0, -3502255709709539840], [98093625946252197888, 24755502159897350144, 2672854454216678912, 7429339014990662, -18744915773657336, -15350292392609182, -28605896440501300, -31637470438034812, -53933483244338392, 32787441068129928, 0, 0, 0, 0, 99886268427035115520]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[16150340388, -5813757561, -94716812343, -941006781846, 3836003340421, -5949424776243, 1481658769545, 3396526531952, -3171539619557, 1108782654307], [-35966636390, -21583506508, 415493467996, -913014087418, -192990626665, 4009400017651, -7157135162606, 6837783284181, -3242096537058, 786336046276], [-122443181888, 812109287601, -4124880063915, 12655690759423, -19889919431430, 199314513569, 10668108038566, 4072690206307, -15153003798370, 10201142861902], [-856601922242, 3569634724595, -14626566297494, 30692404793675, 32157805630582, 48695956930114, 66189137773126, 60316005842189, 16373412766411, -51515284337368], [-2227276902656, -12313138252084, 92603581418825, -67868194058894, -109531011707084, -54820828849751, 56959032245409, 183426492943215, 276551966930940, 188106045688080], [-655127807487319, -685024959242206, 9647210812802844, -17286798499790738, 7979195765016146, 16036788654672676, 12791702013210114, -5127958691282717, -10116400407413080, 14281020782594982], [-147423589522086, 1638630479806168, -10007051223251268, 38532394976691552, 31898471973702456, 9551422708096024, -9006892917884736, -8080535732886220, 9550563850630378, 36857566065720024], [4838017521175762, 28001404753567592, -199037597330778720, -85513484560439936, -6228702347481453, 12159242882527462, 5224684402958015, 4588702021660529, 20003970469407236, 33472784842213212], [475286078881791808, -666334272643020032, -79982679509006528, -106132562005851, 3770235383962265, 16913167472266502, 13260000690266580, 5410921479882507, -6210224154863366, 8310340745953016], [6140673116862588928, 4291096654083945984, 743005641151824000, 24649058186988404, 5155631406117002, 3474695771149149, 660417611135443, 388997408356535, -3701698208992479, 5590885708214771]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[-296211760, 6909440779, -13829614818, -15200272585, 123001773190, -317860299009, 445395154203, -284694190596, 80680230030, -7532836802], [1132147944, 6723899884, -12214149713, -234888476321, 846041774903, -824384712917, -227886587952, 803626633757, -483407043364, 79705863414], [158551936858, 183512486420, 44046388256, -4079245012630, 4287225490686, 1718841677377, -2124807565233, -1990934055913, 4054919375142, -1170542084349], [343885000468, -2017422854237, 4889896855891, 3351459171219, 7150391524550, -688946161214, -13448786073494, -22842265067975, -16512372376131, 19475249484381], [-22819259217586, -123602528511143, 193550453682990, 81428223453501, 1820245175385786, 2793414124554373, 2249502133748020, 805687347381884, -1208640200880271, 829127742045873], [-271849464090087, -743244436538125, 867935514749313, 5617024717804280, 2513662689467609, -118761423866871, -834423540326740, 354165597510681, 2830924772445324, 55581041620135], [-271776513399980, 342506341014169, -1375549777317987, 1660332988400614, 1603025983561158, 755602722523706, -808688730135521, -2372833143846032, -4000731546858755, -7195483173214612], [130853548961259, -6956160148729372, 15616709295711288, -2152016892353832, -1212897019777716, -576572312228128, 777630711387290, 335323637888142, -1017445057633929, -3781078434986208], [135775701577722176, 139090692822964800, 61530546927997496, 14885825789128914, 3059707482061473, 594147304973807, 955260993182048, 1388605643170830, -1312452227803353, -5926918781860952], [-272377978765527616, 221119516678527744, 101273518143866304, 349637236827141, 149677249745176, 207353895917256, -367806776004798, -104122675705246, -98895171260540, 1719314219837892]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[158984646, 8707085, -1072697164, 8485299003, -33400341685, 61683430992, -54281863047, 23434343705, -3231962157, 445470819], [-63999222, 2022246272, 2399708393, 7317358422, -70011515724, 62410977160, 73294353560, -96877206347, 2007213596, 17150516633], [1032121727, 11676224913, 73008160378, -309410135153, 236263286612, 165518192930, -72204823227, -139483484330, 81338843006, -6268605315], [7844868103, -63086673994, 320428900585, -406745301702, -90126006654, 12181259723, 176377006822, 271491391537, -919647480918, 611361129939], [100986101275, -1626380945802, 2095464355768, 1484979157592, 1630244521981, 2427260746018, 3303183943376, 3591448476924, 3634839432535, 2832440443093], [234022158880, -4606679167614, 6869056717798, 7197801739521, 2950039613381, -2793275977215, -7210039592826, -7540901123814, 189153130749, 6914083433433], [-4108355682609, 33578142019158, -238452055916141, 375493070913221, 474534758714820, 312113035873874, 122736636623867, -56930750958165, -374697500974617, -131718868798782], [-56780250527852, 803801281565592, -1639993129208976, -100130251880910, 153139205760234, -125584230662306, -289299557396127, -132403951580544, 434120284086067, 1696983609157227], [-306387853555147, 10892483895715598, 5350103422764031, 2032661429418558, 509328837974803, 78289681084815, 91688812853708, 278997867372133, 294653766464572, 42580831346172], [-74659453927340064, -2667016105273272, 1162714550100171, -48347661483027, 5753458826577, 194601814017104, 34464349835170, 152104531789362, -24471962674017, -76098170739302]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 519662, 132320650, -105680234, -7628891, -1920126944, 4365297701, -2923883888, 47899462, 385679717], [0, 70947057, 1250151518, 1530635397, -11273564364, 11398812425, 2096574437, -4081739139, -2293170188, 2127674745], [0, 469655392, 2044905833, -10999783359, 7256189496, 10854084649, -9599949449, -22257519399, 30475105284, -13400279940], [0, -4187584683, 38607865618, -37122685558, -43143564828, -14062409467, 31708231081, 54670361487, 30584955335, -42500048761], [0, -53357559219, 103211662054, -235919681982, 267926083321, 251137080337, 151684443390, 88573973159, -79210179847, 120110246832], [0, -2941442364788, 16053001027761, -38614645067815, -12927657113298, -18535492595657, -23676296528737, -20800546940668, -25797670920997, 4871532217879], [0, -41967880449455, 110273916808421, 82912472910873, 51215294543102, 23468303625449, -2554380885573, -37359152789478, -87324957867562, -140673804359260], [0, -79435812389051, 199542852693985, 89073706055496, -1673296806908, -40076022506324, -37561791498639, -408779374354, 95802072292731, 166644658230856], [0, -850383004021230, -291096240670767, -50064289195139, -68430583602613, -12587947912602, 6415380086318, 1109575955199, 19135473447803, -43302015329095]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, -55962, -54974347, -259128033, 804194072, 215114337, -1106803396, 48422977, 348408617], [0, 0, -30896134, -27685434, -886022795, 1483905573, -1090136781, 936469910, -41136106, -434779907], [0, 0, 68654645, 2987156108, -3959029183, -1076732014, 1611773779, 976760999, -3170402857, 2560539257], [0, 0, -201234758, -3328138402, 550777299, 2575735513, 6191897708, 2062347956, -3246337768, -2881093500], [0, 0, 10720865025, 4513921430, -9245530011, -4306222308, 2605373710, -5269600037, 4877927357, -15249496368], [0, 0, -17872032242, 34409531722, 11142451292, 12953369067, 16096109223, 7023861709, 18871651130, -6433110566], [0, 0, 5127236268946, 4763729250458, 6181781432919, 2215128828874, -2573877866766, -1349620922781, -6818874043348, -1513302363353], [0, 0, -34020200736918, 1564968294424, -4007828090838, -8560785226032, -11196556654369, -15088772905171, -18946975328564, -21366219224746]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 12712408, 12806159, -290571983, 127070112, 172886692, -1898658], [0, 0, 0, 3500696, -719916472, 200639325, -62836742, 435861215, -55353252], [0, 0, 0, -146213971, -670647928, -158573320, 943365975, -899633564, -16454804], [0, 0, 0, -3827685310, 608743112, 740182004, 818080307, 885325504, 566171098], [0, 0, 0, -90447430, -1021951388, -1160708416, -1510961732, -699907105, 5282450321], [0, 0, 0, 1199360254896, 741266349619, 1473836293225, 1892307714010, 955854533757, 1155699526926]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, -15469730, -40544627, 26472266, 69307052], [0, 0, 0, 0, -78173866, -20067198, 85829351, -61971227], [0, 0, 0, 0, 88864528, 223244322, 189491831, 78055403], [0, 0, 0, 0, 266304845848, -182415391746, 129936435050, -96902287230]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 0, -22860573, -22456557], [0, 0, 0, 0, 0, -38553083, 39246692]])
def B9 : ℕ × ℕ × List Vec := (1, 0, [[0, -11129140977, 37414378409, 11589965383, -456470901505, 1540075411197, -2662108365069, 2273632603987, -920407254916, 135370416045], [0, -55635936312, 203849073477, 1899503124184, -7660979372672, 10915910394503, -1859520180750, -8032893206825, 7179168562002, -3082195536720], [0, 160224116885, -1222784188544, 9339641608941, -84651411213539, -45059404265973, 23594272990630, 72386549114379, 84712253804976, 50920487876371], [0, 42778081056213, -203091015135999, 1777781452293718, -7006600702667847, -1627798368880222, 377803189822520, -3070045844730628, -7447117108484747, 3158901648431356], [0, 225339670575491, -991282400304534, 6043150568181184, -960245985385214, 15419597600919134, 22811557794265548, 13271671196880908, -7719015476787612, -5679340485066372], [0, 905740781731516, -2745933026958620, 935380575370547, -12926539289416156, -15164590368180248, -3497685215458414, 4962142812332546, -2144108872057804, -37015177259113728], [0, 5996551215308830, -26841627770862732, 89878975821640736, 19074680431712148, -9834059079673226, -13241018898226010, -2066307021460136, 7586187683757748, 2311526038338911], [0, -76227857225168816, 276513318293301856, 84082971673308880, 7686976313771194, -16861317186961784, -3854300776778089, 4099160769318100, 243604577968938, -15130327368682454], [0, 3080010078433005056, 836701326687239680, 42042385383863624, 7681144740988550, 192725567774252, -1732494255146143, 686764565302319, 2243746095092002, 11723138350427062]])
def B10 : ℕ × ℕ × List Vec := (1, 1, [[0, 272459525, 2161694983, -59010519047, 235172546386, -377896329476, 295341932381, -70247714662, -13959294805, 11286230869], [0, -14314032851, 3143780471, 458626980874, -1175443591013, 274227649978, 1018942515692, -1469105236112, -43140132251, 211112309197], [0, -496382902556, 198214804475, 2826492475896, -3109677378580, -1832039234834, 1585857495026, 4205510483883, -2308749183957, 28191038962], [0, 463875810333, -447661260213, -1391081271599, 4233002759729, 3397923995846, -841835830473, -2629126700019, -15547665311617, 4805385920722], [0, -54215597212193, 21069623000949, -438991043890217, 324978420591740, 1090512712272802, 1190945959658588, 335513755381971, -424169257015338, -2157445288806773], [0, -157872753548846, 13149782786616, 1692244419943222, 2388675674455234, 3361637679390570, 3133564487352272, 1853277881706855, 1791534856473944, 3384523802235703], [0, 1791195079705065, -272696753000703, -12355960963529152, -5508269158788678, 589827005760914, 3378463225233198, 3592381060950986, 332534164770315, 4293158568713152], [0, -39687594852380208, 51855416598572504, -6857457669431188, 128722081113334, 1021437669747585, -1094049835229035, -1915535897095320, -602690935760547, 2651444289645524], [0, -156912380576496320, -122750213943576512, -17742988757516418, -2869423393313458, 13434560040916, -751535799124075, -1832750586704103, 1535501038940268, 4927446776606955]])
def B11 : ℕ × ℕ × List Vec := (1, 2, [[0, -200136907, 3962788446, -5348789182, 3815702939, -29892593139, 61824806709, -41424530292, 5186101267, 3549738965], [0, 6855824000, 6983899948, 9570535283, -172995863577, 233754367987, 35990588452, -130583715176, -6243392381, 19835494698], [0, -13507725640, -87159637913, 425236641261, -364569661149, -151464462791, 283725597869, 385404222295, -590339238622, 272156528073], [0, 87204445631, 243927312811, -1406162791449, -54213905266, 624004707724, 1086108811662, 1340388126168, 35425695745, -399382857149], [0, -11598959741897, -10297599563449, 54630294375071, -186223184929912, -92724509013795, 3576304521035, 63160926422254, 184773119352065, -82669922740396], [0, 40504671390869, 183270621557278, -587602849557524, -439966487686298, -384214684019132, -330163054636032, -205210320560640, -359523536035329, 30576773971675], [0, 250966195215800, -568798543896186, 328092794614980, 60534638051619, 24645895970205, 78572588448589, -319270365325420, -989221874321097, -2363061805656932], [0, -2796703471615881, 6622393105443490, 1646087885702676, 326749967882332, 246684625147345, 39341371178190, 153862296944309, -539940939903909, -1445018355961936], [0, -14709115097019962, -5736510363236041, -2200211678501916, -269581685076815, 228806344377810, 11540638609581, -461994134728882, -659864932393278, -152329812046223]])
def B12 : ℕ × ℕ × List Vec := (1, 3, [[0, 24505985, 493108482, -119526695, -3118614816, 1600973207, 5923359549, -6041329984, -122417556, 1137893301], [0, -80017255, -96923411, -7023965917, 4517941622, 17236910489, -11792125861, -8879738953, 4574235467, 2168591636], [0, -1371508068, 9971084420, 2038396934, -36872193457, 21280117140, -4292871122, 22451651044, -10471220774, 5348085818], [0, -699142990, -5242498038, -15316639418, 27476218014, 4279994403, 5335112380, 2008861317, -70706528733, 45246575549], [0, 1973201349, 139507655683, -128707168782, -26122393629, -81479245658, -30349902588, -20746750786, 11112683840, 18061012121], [0, 7880732340, -355765770491, -43872818900, -298715234761, -253117088369, -286785131790, -190040680427, -14364839790, 169193737244], [0, -4769082066768, -20802713957869, -29141361537209, 2042755205873, 3850343656584, 19978322728667, 21357186372623, 22601111138771, 18061235813479], [0, 41305159108117, -125445485295832, -207974378444886, -38278471664222, 25801118679877, 32582470777898, -2550037671754, -154977370563066, -309405502578509], [0, -1683568607154347, -782326723855, -10294642611561, -4646161452529, -37682570964260, -44205969169808, -88153613812254, -101733537212318, -173055943029938]])
def B13 : ℕ × ℕ × List Vec := (1, 4, [[0, -1138394, 7747484, 94832844, 416308128, -697811506, -536311086, 869288506, 79182622, -202900541], [0, -4597901, 103158188, -264506993, 475147396, 1224489887, -1776236147, -144826064, -114403535, 673856374], [0, 12157717, -122536483, -382575408, 1817767239, -1097842382, 75609490, -1575730290, 324235700, 497553206], [0, -18628781, 85750696, 2057371295, -55716763, -1349207558, 637351081, 582487537, -5493527677, 4157842488], [0, -58767216, -2106815657, -5112100668, 5126762633, 3720615261, 3362198450, 2824518537, -4801234588, -3405919930], [0, -1983419321, -20684722203, 23805690601, 9844837091, 9336806201, 3311755690, 1566792697, 5716924006, -1373755735], [0, 818442857086, 16399574023939, 4604021578781, 8874352174212, 7001443549806, 9365943457579, 7634622929210, 8144434350954, 8033697602818], [0, 2827178581177, 16725037367299, 15373249485728, 4713953280595, 1498352351119, -5499453523698, -10127610648056, -12243516103219, -21304695783041], [0, -620835535077750, 56530759294386, 1327495081984, 3023831311757, -4493821710486, -3921165316597, -12762526405115, -13705266937923, -21741040794076]])
def B14 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, -3940323, -1521731, 3451343, 112320629, 21366142, -139605791, -10147, 22134151], [0, 0, 427928, -2675453, -21414213, 103445126, -153418659, 61397130, 3194661, 13639250], [0, 0, -9444503, 7700261, -237374279, 109689206, 142251427, 97841838, -9321836, -40966956], [0, 0, 19640852, 441572183, -523987691, -374451600, -251412409, -285435160, 435109983, 458304153], [0, 0, -98352441, -204122275, 321533279, 258844750, 162475388, 136756565, 1730550971, -688681929], [0, 0, 259144611, -1910697566, -405292836, -262878010, -38523140, -80170288, 249646508, 843599649], [0, 0, -137088201770, 646927921252, 1174388672067, 844997770162, 1115262309459, 1251773108701, 462607497369, 2367879115518], [0, 0, -18646568264789, -1907666570682, -613658234846, -1152086331417, -799765374138, -383352340116, -556667876094, 845236974145]])
def B15 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 526225, 6784009, 24972758, 3712732, -20201451, -333487], [0, 0, 0, -778764, -4432442, -4175972, 38043772, 329765, -541125], [0, 0, 0, 1362605, -18817630, 29267313, 789723, 30038832, 142699], [0, 0, 0, -4434101, -71628756, -8416559, -9053544, -36229299, -531107], [0, 0, 0, 27957877, 359529, -2380614, -5030611, 3197480, -376537470], [0, 0, 0, -570421456, 23939927, 22038560, -7240171, 19790472, -42205439]])
def B16 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, -1074096, -4087890, 2592619, 7514001], [0, 0, 0, 0, 460123, 6823734, 7874327, 1061187], [0, 0, 0, 0, 1742679, 9191404, -9202277, 8424706], [0, 0, 0, 0, -37857169, 5791981, -2624496, -1354928]])
def B17 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 0, -3000191, -2953772], [0, 0, 0, 0, 0, -4409127, 4478417]])
def B18 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 2804004252, 25426296768, -75830811438, -43929688404, 374226309052, -461835983247, 254499543534, -52740151265], [0, 0, -73194643994, 119143207372, 378036802541, -1164619477412, 743773388523, 302056103919, -607366163034, 181710640682], [0, 0, -1875738276248, 7106212904897, -10007841694510, -1466185325295, 848818504756, 3278663005297, 563013386447, -1033951638290], [0, 0, -178474481701216, 158892600320295, 788295525771740, -1063443008339171, -470883614491400, 890639681256077, 2114529315321852, -1117185013297786], [0, 0, -479982031550713, 725313581535306, 1370921391485836, 3202338918277607, 3576604724331082, 2794640276951898, 759492250710263, 256823500319307], [0, 0, -3664589842336386, 9022570631548104, 5431663936548182, 1076037086329538, -2636345513042708, -3342574709439490, -985131669492028, 1258878487977692], [0, 0, 821855983498584, -74475619338569, -669743328234001, -1485440739000796, -956808025232732, 960776458050319, 5102018273439139, 11625496104207304], [0, 0, 81218110236428784, 30045817587882716, 7046960856906487, 739456088142277, 678849107783927, 1617805221489622, -727858031107242, -4807116289640515]])
def B19 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 4132284821, 944650980, -21314124761, -11035943932, 76794178309, -63618445682, 4550759722, 7742408480], [0, 0, -3153313746, -67730563072, 258035839508, -276677822666, 44883368072, 14665594337, 107851491476, -62146812230], [0, 0, 817667757081, -1922873695976, 24988408905, 307711992071, -221021469727, -334116397053, -343085461126, -45902691385], [0, 0, -6425246911712, 10834829420230, 11685969468698, 40571783077151, -76266216144148, -98985407748144, 110727056881527, -29867794132950], [0, 0, -15564170773141, -101436773436997, 119600653899497, 411455137599250, 385885914578853, 347262347523451, 355370651487248, -246511194559096], [0, 0, -129852156948620, 131582997254760, 811895065928617, 494572144720726, 68585164998156, -264611267679390, -379100009387838, 361552014210809], [0, 0, -400238647239270, 234064090570004, 157362218477592, 114510100916626, -41050435937185, -535182791481079, -1274849838894600, -2459566861988832], [0, 0, -10102796297833210, -4350982702939746, -1273984501298658, -242599937401675, -89350732832977, -214561498143408, 113380017461220, 1126547359726842]])
def B20 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 155241571, 102187225, -768371297, -1893968826, 6348799966, -4252134734, -525433795, 1014661722], [0, 0, 571945961, -329517207, -7548713219, 15212812445, -2394016538, -8372398774, 34433154, 2536724677], [0, 0, -3472848516, -20714604421, 35155118033, 4615383365, -7175725190, -18867696501, 4324482661, 5924102262], [0, 0, -47731796110, 8669889754, 27005400352, 25161942885, 10261493243, 34235759209, -167628805628, 66306995654], [0, 0, 78921870063, 102245944721, 317495791747, 458262232718, 445806269406, 325833671449, 72864269749, -312785973394], [0, 0, 34230373619949, 141824252207881, 52634959124958, -12479442815996, -47517152990785, -82316204561561, -44696785965748, -73745743248731], [0, 0, -249021400297584, 66888120996496, 2236815633317, 7965101205704, 6613023896842, -13737728454527, 67080315235019, -16286662761117], [0, 0, -98991530793520, -280072910735824, -117796203119622, -33636478589235, -17247547082262, -79942699400064, -201857308735950, -440263719006992]])
def B21 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -31598832, -68869206, -113953424, 782830485, 145073178, -1083169481, 132656093, 245843319], [0, 0, -59916569, 104964016, -1499914427, 988844337, 629129043, 742572027, -84703611, -876104043], [0, 0, -112308389, 541472814, -181212036, -1314711978, 2131795497, -717240061, -596846, -178125012], [0, 0, 677414430, 1923930311, -3394887082, -985743416, -944091276, 82182157, -2630144805, 4529715562], [0, 0, -129929440, -4627310228, 2636025441, 2060639110, 3321437097, 1571483765, -6035763890, 1567994141], [0, 0, 5700751090, -9610850283, -265463466, 3947010356, 10698763341, 11777142073, 22333869618, 18873680759], [0, 0, -1408561535210, 14296503883851, 8537230882324, 7639649525827, 3493109743762, 4652445153771, -849367935670, 2349789395898], [0, 0, -146363477136555, -10689653778689, -10012937774536, -5019325758215, -4124966070447, 8506348924256, 11273684694448, 23364011977760]])
def B22 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, -1878926, 345371, -133116, 49252196, 24916382, -104173434, 1505728, 22842180], [0, 0, 2101170, -1829388, 33012487, 72272564, -127317534, 8895391, 1500432, 23907014], [0, 0, -739194, -619055, 93768700, -147499760, -36312163, -47662207, -4483104, 141071318], [0, 0, 11291045, -45709521, -342769306, 38054381, -4833519, 82171078, 36734343, 295167846], [0, 0, -16509687, 162124162, -179742105, -196877038, -200280203, -171474390, 525410471, -178540601], [0, 0, -8545175, -1141831243, 275054882, 112249578, 170874945, 104683423, 596968606, 27805994], [0, 0, 693796987, 1238640657, 1015819399, 890499383, 996930951, 854616235, 1268770284, 850617010], [0, 0, 14989398657218, -1695594956882, -1247401347317, -1417843500778, -1266096297398, -1596557817031, -1475302597669, -1494407704279]])
def B23 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, -31702, 266779, 1746755, 2753659, 2974521, -14660688, -93384, -1111833], [0, 0, -86218, -480886, -3723498, -13276236, 16572672, 500177, 83681, -1108814], [0, 0, -588088, 101482, 8525687, -25129721, -17712385, -7616947, 1001333, 4163959], [0, 0, 64133, 773393, 44392159, 4235571, 13701008, 8255973, -1057640, 8296477], [0, 0, -1646621, 5823025, 27924682, -9319603, -10578001, 10099149, -6919314, -138652604], [0, 0, -1899411, -12051062, -3413157, -3869126, -2892044, -1460995, -160119610, 7193925], [0, 0, 2463340, 297474082, -9286667, -4551352, 3717187, 3432607, -21671723, 11947355], [0, 0, 2016608782, -17446256, 10409320, -33523797, -15340002, -11273355, -22488125, -18860493]])
def B24 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 12735, 81061, -861488, -685001, -2625743, -14706], [0, 0, 0, 10451, 448903, 2838723, 2075954, -1459026, -680], [0, 0, 0, 62151, -263738, 2861581, -3820888, 50404, -57297], [0, 0, 0, -438414, 10742053, -489943, -1103369, 778800, -126405], [0, 0, 0, -1095740, -561234, -232318, 550037, 171849, -46735982], [0, 0, 0, -74471611, -2986997, 775284, -458990, -597955, 1770425]])
def B25 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 45749, 676534, 663947, 565914], [0, 0, 0, 0, 155357, -708066, 941996, -271265], [0, 0, 0, 0, -81193, -1112256, -327285, 1720215], [0, 0, 0, 0, -4902543, -138499, 647492, -197757]])
def B26 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 0, -183852, -899613], [0, 0, 0, 0, 0, -1118810, 228649]])
def B27 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -106432504042, 310544578160, -188086066237, -350218395288, 280120467463, 179237719621, -108277614139], [0, 0, 0, -43492787800, 205451298054, -544561457337, 474552773291, 233079293519, -318007731382, 119594846620], [0, 0, 0, -932552177673, 2424272073892, -651280567181, 3650429739565, -2902777589406, 5959116627740, -451444871744], [0, 0, 0, 47304097568542, 49927741104129, -275363353289106, -194347296477783, -416559324987441, -134142279413152, -96086760315633], [0, 0, 0, -211897479891112, 711404433120170, 449187062259744, -38836684501436, -224327904676047, -322633613723551, 479546141106908], [0, 0, 0, -125573838518052, 415012183767923, 460952186254181, 366625481164405, 22285491625692, -455573965074171, -1369315042366177], [0, 0, 0, -4966164547877565, -1525525045570175, -293641735075801, -131290539784879, -384154529122524, -298962692851139, -47718635795083]])
def B28 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, -507981270, -7084553283, 12624629032, 5044899118, -12730807965, -1581977728, 4200161260], [0, 0, 0, 6916043936, -5999223558, -21933438569, 28706712121, -2736483304, -17503021496, 7276727006], [0, 0, 0, 20527598522, -53094539438, 17517046826, -23943049286, 47022262697, -34552318668, 18544761796], [0, 0, 0, 109951335725, -120004421293, 110361191469, 250304612548, 166258131818, 235702827295, -228771727385], [0, 0, 0, -7300383307395, -24406187702970, -19450464857259, -7257154273707, -7695581680895, 23601140274520, 10694023928993], [0, 0, 0, -92197553824553, 11559571947815, 23072398898230, 39639719245440, 51363707193737, 8592123194190, 50306390244428], [0, 0, 0, -302603720966600, -175420373164476, -58822021162731, -38304827869951, -60047218131267, -190215289020963, -363321233196399]])
def B29 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -71414455, -242853512, 1073055027, -357119971, -803173422, 8317546, 396991549], [0, 0, 0, 79713723, -88631655, 506561834, -1335404242, 1280780358, -337655763, -12098070], [0, 0, 0, 15685947, -4156283941, 1515252790, 3364492110, 1981441689, -2438649558, 451028831], [0, 0, 0, 1054300196, 1336547416, -2678056355, -858196179, -1073591551, -4991544616, 5406506908], [0, 0, 0, -11712020023, 8897462630, 4607145518, 3329406560, 890825676, -7828321799, -4155631602], [0, 0, 0, -9986941810, -20167798734, -15251628025, -16618748847, -16230352659, -15052888953, -20379951473], [0, 0, 0, 23729558362768, 8713044684544, 7107325612030, 2840885695883, -4184590075623, -12583964291240, -15258942749414]])
def B30 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -1427574, 13193172, -7311406, 73440173, -105029462, 703102, 28724287], [0, 0, 0, 1234949, 3652381, 99607319, -88016714, -56605129, 2332441, 41740377], [0, 0, 0, 699227, 156808039, -140924895, -104999469, -25895838, 3769922, 65816995], [0, 0, 0, 42193870, 304802362, 144835411, 28851975, -60031617, 5902168, -394448672], [0, 0, 0, -17224325, 141163437, 104944774, 95548254, 106818638, -740282045, 125427976], [0, 0, 0, -2330476311, 288923715, 204825549, 132348526, 157774616, 184575620, 37610103], [0, 0, 0, -1430372487, -3748235578, -3017797301, -3211684995, -3568851305, -2697802764, -3889607079]])
def B31 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -245836, -1513082, -8432170, -3425038, 12901595, 82036, 334929], [0, 0, 0, 320868, 1572965, 1978816, -19090014, -3621012, 202248, 1375887], [0, 0, 0, -74729, 1013658, -21586965, 886324, -13902739, 406951, 5554103], [0, 0, 0, -763306, 39793138, 1935696, 3385196, 6408243, -224993, 15767706], [0, 0, 0, -959746, -29840613, 14123831, 3295016, 4697122, 7393992, 71017855], [0, 0, 0, -2022684, -4762403, 277417, -883787, -159938, -119726799, 10433291], [0, 0, 0, -347577216, -2831118, 3205315, -5002321, -6055154, 5474000, -6461609]])
def B32 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -15814, 14741, -21815, 398710, 2134629, 5305, 147277], [0, 0, 0, -15890, -337656, -2096884, -2265092, 392575, 17076, 162992], [0, 0, 0, -53343, 359049, 2741888, -2525558, 520233, 12157, -338990], [0, 0, 0, -229853, 9479209, -1129663, -233538, -196733, -476171, 2360037], [0, 0, 0, 374604, -2368128, 873237, -278724, -237303, -22365800, 5406198], [0, 0, 0, -2411533, 5473273, -3408523, 765841, 1510075, -6827775, -25026020], [0, 0, 0, -62037471, -2703617, 498925, 593806, -902842, 511955, 5142770]])
def B33 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, -343, 27743, 169881, 133204, 416099, -276], [0, 0, 0, 7558, 2257, 43903, 620735, -216776, 9837], [0, 0, 0, -8506, -76729, 718512, -135971, -244709, 4840], [0, 0, 0, 26468, 2550580, 182087, -96227, -213608, -53318], [0, 0, 0, 87920, -145944, 35635, 91647, -38613, -6826921], [0, 0, 0, -18493501, 204292, -164279, 227677, -34834, -240139]])
def B34 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, -2631, 76193, -132521, 67277], [0, 0, 0, 0, 25353, -186851, -151115, -85061], [0, 0, 0, 0, -151534, 146067, -51964, -273710], [0, 0, 0, 0, -798130, -259791, 18626, 299694]])
def B35 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 0, -81494, 56387], [0, 0, 0, 0, 0, 72850, 105287]])
def B36 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -5472905457, 3387510712, 17865572297, -18847218680, -2536956209, 5467639448], [0, 0, 0, 0, -30445480590, 60409247446, -34312069889, -17533658906, 18725237353, -7537629595], [0, 0, 0, 0, -347659293613, 62632479688, 324708956289, 524297836650, 569732009844, 623844201588], [0, 0, 0, 0, 12403457006513, -26630283225943, -13815537770962, -29738242452402, 50987033061099, -4794661882005], [0, 0, 0, 0, -26956190174549, -37628348814776, -68529870585023, -32185904309718, -41990305586446, 89823181114397], [0, 0, 0, 0, -181710674715200, -96651891283643, 1596501414941, 10809967474566, -8363449099573, -93839091958097]])
def B37 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -513504713, 1164757349, 688440965, -1861248531, -42594702, 576821451], [0, 0, 0, 0, 1318627838, -3688853348, 3966564625, -824920212, -1625845759, 1106687565], [0, 0, 0, 0, -20420177541, 14277545679, 360438209, 17420868095, -53639541279, 4812461050], [0, 0, 0, 0, -5129051496383, 506679293877, 4776256010454, 2178062894388, 2460892222764, -4079916764713], [0, 0, 0, 0, -12505689257871, -16150901630037, -12794020084208, -15241427199365, -5727348886794, -12853128373506], [0, 0, 0, 0, -18744980441547, -9258431917556, -4729522843594, 5099982257302, 8515711695669, 24737718671481]])
def B38 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, -1662524, -21106649, -97909204, 150748453, -1540425, -23611663], [0, 0, 0, 0, -26289810, -131914535, 161945740, 74787947, -1398951, -74186860], [0, 0, 0, 0, 203310913, 205765665, 800842, -43326979, 35901735, -480534624], [0, 0, 0, 0, 837343964, -389445280, -67735950, -60465755, -63226360, 188128619], [0, 0, 0, 0, -159731852, -492031433, -350170136, -313524722, 1086074224, -169442123], [0, 0, 0, 0, -763303569, -1445391506, -1216457266, -1168300668, -1646564496, -961574131]])
def B39 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -1527200, -807939, -4869190, 16551678, 31265, 570317], [0, 0, 0, 0, -4465137, -16729419, 24150896, 6067926, -66499, -5562665], [0, 0, 0, 0, -2265288, 35131343, 19089563, 7562774, -2197875, -12681976], [0, 0, 0, 0, -2610075, -9870760, -19932256, -4530379, 723352, -59707620], [0, 0, 0, 0, 85442494, 982515, 12182421, 11552319, 116099537, -7434364], [0, 0, 0, 0, -120990675, 9617280, -9810338, -14069427, 91976358, 9155920]])
def B40 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 12395, -236998, -439146, -2008993, -18731, -103511], [0, 0, 0, 0, 236838, 2152025, 2509260, -787866, 8595, -254724], [0, 0, 0, 0, 365510, -3220834, 2703889, -234934, 72045, 493588], [0, 0, 0, 0, -15499391, -896165, 1751709, -166073, 932238, -4181257], [0, 0, 0, 0, 1193785, 282316, -453862, -140095, 21815360, 193582], [0, 0, 0, 0, -10515361, 4784398, -56918, -2579692, 157960, 38067511]])
def B41 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 21244, 64078, 94587, 363230, 2007, -7814], [0, 0, 0, 0, 2021, -25768, 565860, -141672, -854, 58059], [0, 0, 0, 0, -112508, 762682, 7272, -130937, 9003, -47837], [0, 0, 0, 0, -2571589, -312840, -1285, 215849, 118173, 491656], [0, 0, 0, 0, -589595, -309385, 310241, -63506, 170269, -3292949], [0, 0, 0, 0, -237665, 9982, 20496, 27240, -4422565, -185657]])
def B42 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, -14038, 16732, 25004, -109908, 834], [0, 0, 0, 0, 7866, 15531, -134975, -29336, 1459], [0, 0, 0, 0, 192, 193909, 15177, 32961, 1684], [0, 0, 0, 0, 571820, 6119, 47384, -61303, 2991], [0, 0, 0, 0, -5883, -12955, 9094, 10058, 1213339]])
def B43 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 733, -5003, -10406, 25473], [0, 0, 0, 0, 2863, 21246, -30203, -8249], [0, 0, 0, 0, 4847, 47555, 28247, 20740], [0, 0, 0, 0, -216137, 22593, -6751, 7900]])
def B44 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 0, 578, -15689], [0, 0, 0, 0, 0, -17716, -653]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 2056182875, -5839722264, 6867699824, 409901978, -3188004170], [0, 0, 0, 0, 0, -13685036328, 32011781543, 24935436012, -13617737280, -15499257851], [0, 0, 0, 0, 0, -3727817428, -24857686115, -12096132971, -83977866155, 6274020938], [0, 0, 0, 0, 0, -2064632010826, -1350929213251, -4793541589040, 500700241346, -9119052154030], [0, 0, 0, 0, 0, -18657400844543, -6327529428090, 2016309628137, 2728379691093, 4251488754607]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -89849429, 270609276, -406694446, 18933479, 184861276], [0, 0, 0, 0, 0, 736497331, -624853691, -483385048, 195061067, 189233091], [0, 0, 0, 0, 0, 987270918, 220184974, 337275589, -3396675586, 1247425259], [0, 0, 0, 0, 0, -385512858992, -356033800293, 4811122627, -7880401872, 345198304494], [0, 0, 0, 0, 0, -3048278715330, -3236776071902, -4745785899223, -4052982744956, -6769033545628]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -24792212, -12126182, 43302685, 446252, -6063086], [0, 0, 0, 0, 0, 2874434, 57980551, 16958517, -1527510, -6709233], [0, 0, 0, 0, 0, 114529697, -25432150, 53784909, -4799692, -33672725], [0, 0, 0, 0, 0, 42084027, 8276280, 56369459, 60007078, 218372531], [0, 0, 0, 0, 0, -3062445, 3622680, -16185297, 329941428, -86034478]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 100680, 335275, 4010380, 10723, 438867], [0, 0, 0, 0, 0, -3209356, -6875186, 557398, 51481, 893816], [0, 0, 0, 0, 0, -12234824, 5558572, -27796, 864100, -1206824], [0, 0, 0, 0, 0, 2483244, -1119508, 151488, 39484834, -2063497], [0, 0, 0, 0, 0, -5832812, 24389396, -21563885, 10521834, 179500058]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -87164, -64841, -512782, -180, -18933], [0, 0, 0, 0, 0, 77871, -870404, 97823, -13420, -26884], [0, 0, 0, 0, 0, -1841264, -144765, 312062, -64480, 521308], [0, 0, 0, 0, 0, -1022466, 52499, 304906, 364983, -3734159], [0, 0, 0, 0, 0, -32321, -109690, -3693, 5758270, 569829]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 22956, -62038, 104981, -608, -12378], [0, 0, 0, 0, 0, -33463, 131759, 84137, -1541, -8769], [0, 0, 0, 0, 0, -265759, -75937, 12073, -8845, -9443], [0, 0, 0, 0, 0, -33695, -3418, 10803, 1062795, -5898], [0, 0, 0, 0, 0, -59790, -31385, 261226, 7900, 2261637]])
def B51 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 15028, 7655, -23675, -82], [0, 0, 0, 0, 0, -10245, 33445, 4312, -420], [0, 0, 0, 0, 0, -52309, -11276, -36849, -293], [0, 0, 0, 0, 0, -1719, 3441, -1038, 304900]])
def B52 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -1427, 1532, 6619], [0, 0, 0, 0, 0, 2540, 8264, -1365], [0, 0, 0, 0, 0, -14487, 3792, -4000]])
def B53 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -1374173651, 1278884655, -116122384], [0, 0, 0, 0, 0, 0, -1134118175385, -1103523308768, 1267596159863], [0, 0, 0, 0, 0, 0, -4181648578566, -5247750555746, -8309822202392]])
def B54 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -31901663, 123862303, -1408178], [0, 0, 0, 0, 0, 0, 678165851, 175322586, 57692206], [0, 0, 0, 0, 0, 0, -107411292, -12865615, 1301706223]])
def B55 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 3015893, 11058612, 135246], [0, 0, 0, 0, 0, 0, 25492847, -6938707, -1118200], [0, 0, 0, 0, 0, 0, 4741949, -2830146, 125669247]])
def B56 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 379289, 1375165, 12841], [0, 0, 0, 0, 0, 0, 3375779, -930811, -29383], [0, 0, 0, 0, 0, 0, 94051, -180124, 16511269]])
def B57 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -34009, 229256, -2963], [0, 0, 0, 0, 0, 0, 453142, 67251, 2242], [0, 0, 0, 0, 0, 0, -15549, 27614, 2314879]])
def B58 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -11260, 32727, -185], [0, 0, 0, 0, 0, 0, 71680, 24656, -913], [0, 0, 0, 0, 0, 0, 4081, 3799, 422999]])
def B59 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 210, 6930, 39], [0, 0, 0, 0, 0, 0, 11337, -343, -49], [0, 0, 0, 0, 0, 0, -522, 736, -126599]])
def B60 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 831698683354]])
def B61 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 85710451]])
def B62 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 7517382]])
def B63 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, 2276132]])
def B64 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 354829029]])
def B65 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 22102]])
def data : Cert := ⟨⟨752445354937870039375032973930016421, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65],
  [], (fun a => Int.ofNat ((38358540061283048940399370977451573502595059324470923871852642993591173195778960621056401187721755071935499119971069087746154629091960669772225106641888271033292975651311173227659469979483615916913795634866081583350944285582295851270307262452349673703606993411643089287924896525199117392787124349175708056472717891411276983423300067231158899179314020326379635573802630068336007194508036537792157137097353046091872417425858407967230925367467871994222820778606265298581525102856590793232017340197376149141602160662161386423982093335223188373184033325056 >>> (122 * (a))) % 5316911983139663491615228241121378304) - 2658455991569831745807614120560689152), [(0, ![0, 1, 2, 3], ![0, 2, 9, 3], 22, [(2, false, 9)], 111410250537376803493640631410730467328), (1, ![0, 1, 2, 3], ![0, 2, 9, 3], 32, [(3, false, 9)], 20428599138057630139032955320937742336), (1, ![0, 0, 1, 2], ![9, 1, 4, 0], 4, [], 12776894841179037761382226529987067904), (0, ![0, 0, 1, 0], ![5, 9, 0, 0], 1383, [(1, false, 495), (1, false, 153), (1, false, 39), (1, false, 8)], 2591674688902195085284424663913463808), (0, ![0, 0, 1, 1], ![9, 5, 0, 0], 1383, [(0, false, 495), (0, false, 153), (0, false, 39), (0, false, 8)], 2591674688901940077494349703071924224), (0, ![0, 1, 2, 1], ![0, 5, 9, 0], 1383, [(2, false, 495), (2, false, 153), (2, false, 39), (2, false, 8)], 2591674688901940077494349703071924224), (0, ![0, 1, 2, 2], ![0, 9, 5, 0], 1383, [(1, false, 495), (1, false, 153), (1, false, 39), (1, false, 8)], 2591674688901940077494349703071924224), (1, ![0, 0, 1, 1], ![9, 5, 0, 0], 1383, [(0, false, 495), (0, false, 153), (0, false, 39), (0, false, 8)], 1980572987725899660514319023237758976), (2, ![0, 0, 1, 1], ![2, 12, 0, 0], 49, [(0, true, 8)], 568930024039969503666174255337308160), (2, ![0, 0, 1, 1], ![9, 5, 0, 0], 1383, [(0, false, 495), (0, false, 153), (0, false, 39), (0, false, 8)], 207780489527356168249983425973321728), (1, ![0, 1, 2, 1], ![0, 5, 9, 0], 494, [(2, false, 153), (2, false, 39), (2, false, 8)], 311223504590983468859660873878208512), (1, ![0, 1, 2, 2], ![0, 9, 5, 0], 494, [(1, false, 153), (1, false, 39), (1, false, 8)], 311223504590983468859660873878208512), (3, ![0, 1, 1, 0], ![9, 5, 0, 0], 4, [], 13177163727891225422177658034192384), (3, ![0, 1, 1, 2], ![3, 5, 6, 0], 4, [], 13177163727888243967166744727912448), (0, ![0, 1, 2, 3], ![0, 4, 9, 1], 861, [(1, true, 247), (3, false, 165), (1, true, 39), (3, false, 20), (2, false, 8)], 734968782666004447552469991424), (7, ![0, 1, 1, 0], ![2, 12, 0, 0], 1, [], 15728522588603329732904006763675648), (9, ![0, 0, 1, 1], ![9, 5, 0, 0], 1383, [(0, false, 495), (0, false, 153), (0, false, 39), (0, false, 8)], 93594453399836241866406802288017408), (8, ![0, 1, 1, 0], ![14, 0, 0, 0], 3, [], 20851687017044426744322454437494784), (8, ![0, 1, 2, 0], ![14, 0, 0, 0], 3, [], 20851687017044426744322454437494784), (9, ![0, 1, 1, 0], ![4, 10, 0, 0], 1, [], 30488141956126838395276489486499840)], []⟩

theorem solution : CWBounds.UpperBound 31 10 14 13289 := by
  apply MomentCuts.proof 13289 data
  decide +kernel

#print axioms solution
