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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-57670458, -113854573, -6391468618, -123114032407, -343604279080, -2883431826295, -6057515663307, -5773007224727, -11783604750552, -292511472665, -2932476526770, 0, 0, 0, 0, -2150762342], [-8268868696, 2439863958, -241482828251, 1690812910800, -1491307232687, -25267535123664, 44418124486747, -91599642943315, 29892477607690, -20666539021992, -4532345797250, 0, 0, 0, 0, -5909176231], [567941174968, 248243386987, -17317679301618, 124101813591881, -219152134332616, -22069470550343, 505004586181491, 51889867129879, -263216382223774, 549827655965481, -100276170356508, 0, 0, 0, 0, 16887808712], [-2094249472697, -476203323201, 344257978753, 137325726328726, -544883636909306, 770983024609380, -259076055576973, -315389011438473, 108656739438572, 104167532179929, 9036970167963, 0, 0, 0, 0, -26303197458], [-16117186743849, 41346723326112, -86527432325097, 547262013866355, -2622282749392408, -4743549590119998, -4403009517708434, -460001051937455, 3851733720541200, 4393323824544224, -966287360114148, 0, 0, 0, 0, 551185245929], [-46707733634269, 234607009456362, 74042764619457, -4788190161207944, 12866905456548076, 6811091464962756, -1733801134816507, -2922705252927812, 3487996237643194, 7571894339951933, -13439865535246128, 0, 0, 0, 0, -29877263082076], [-115754246310924464, -77088870288690736, 522892705055758, -43108996352764568, 6519284682846488, 4341445665339911, -2371018765992482, -10384301664714756, -3032028931774946, 19886291787873100, 30589702731244908, 0, 0, 0, 0, 2361918228118787584], [-4503428038603877, 22106285082386272, -119920214025949120, 434845815062399744, -1414774894607226368, -358395639416850816, 419988412221075456, 887566647042142848, 200345771217580928, -1557987983682455296, -2764374547524370432, 0, 0, 0, 0, 66528390777549000], [-127942268773559952, -217901345179261952, 2819129089699797504, -10743740325390964736, -3592956626806065152, -241926502187699392, 852325616960904192, 194710362236518656, -296312104124421824, 153812805236423648, 135339100577864928, 0, 0, 0, 0, -201452419188261664], [-4630091880538335232, -7444577127743493120, 51123367914612940800, 12623796431571841024, 2869225136841071104, -300559119386046272, -281308834726722816, 183483542422800192, 301312176242689984, -18762339197421220, -1670536704105954304, 0, 0, 0, 0, -235467013393132608], [55973454728013406208, -104335649440217595904, -9869769055259353088, -1222839594680307712, 125138934691789472, 137788276374041616, -351574961634959616, -96328620841448224, 461161530347599552, 371482842989331840, -1048125745145095936, 0, 0, 0, 0, -672623648982022912], [1460662277531912896512, 760276362676535427072, 236675096241521819648, 27268489112452669440, 583315401269594112, -162852505970843360, -100298830556422192, -236952910916192096, -212070194226052064, -341635305423298944, -138246925418514544, 0, 0, 0, 0, 96846305411262529536]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-10053263524, -7050161826, -55510392132, 327813006735, 2378138196085, -10996030872586, 18166825887025, -12089066402642, -2132698153432, 3601782047555, -1449295226870], [-88263631407, -21138850622, 14677138728, 316389765644, -6389562874550, 17386383579161, -32913173559, -40152267871479, 60426635095937, -36893559178335, 11577100575166], [221675680451, 364332407348, -4577710067383, 17797562784242, -46056965557853, 10614453466518, -72560118308662, -121129676274107, -116987999822943, -39021120483206, 24114536741755], [279729076362, -636112324089, -3257336351505, 24851082774563, -71661349236356, 186744854476552, 64223990782470, -41848831917440, -4185894976322, 107419199623603, -101467676162088], [4234748347922, 45634914207738, -50575587476749, -293149949498243, 644704506412487, -110681296987429, -417110144174761, -308368456966423, 85916955294246, 55942111789175, -810620265653379], [-684408346239564, 319238496207252, 6614927060176271, -34681444055366508, 76656687900073248, 94895229997563712, 105911726889385632, 51817258194283336, -91647773626085760, -186951870625627520, -36671275224321856], [1920976315959800, -14501402515713638, -1392357542941419, 178002593752489184, -395324566435695680, -236294386898000992, -2219533152639453, 112542257318503840, 38909454740939888, -225745646852972576, -400364067196547840], [70066577421455936, 406983433213167680, -1520068212396222976, 2232385548655141888, 936393470688498816, 120066099760120576, -40229183036757176, 51370523127524496, 42966598929677544, -60177793834990968, 40704702726404096], [-144122795786335328, -1519598353539392000, 3235039237964011008, 2071334414058105600, 977169444452263680, 100757596757296336, -196389467557102368, -129510543368208592, 25022155891096132, 43650890305851032, -117816366429695680], [-69944295916339183616, 42055009904559947776, 14013892669578002432, 4033764874874368000, 102503007216195456, -83830599125957776, -120338596042112640, 29243678887122548, 6500843004779122, 47582253660782984, -183216380486445760], [-59244133880285921280, -85276502661118476288, -37493451082548051968, -7948504928485794816, -400198281858321088, -64915827647253616, -40045603406794672, 15097503803943486, -13958323311527384, 47583454510668352, -189271013902888800]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[0, -60914162, -12855883140, 43192061582, 255772053129, -1353922573053, 1980457402216, -917012842524, -524455891414, 667817084908, -192562990380], [0, 526948477, 74621140531, -249898890600, -138612119429, 1036392167897, 370810790318, -4292402579828, 4364796210813, -1411001364391, -58534083302], [0, -59515506231, -2171893233782, 5055746489371, 4359786450282, -11353068562213, -135592310763, -1034827183635, -6818493473323, -28219264013540, 11132399503923], [0, -2645495624948, 11378894345455, -37423139988029, 73746829173380, -75407176265333, -57614725447732, 4384486954062, 33070141506889, 19165322638352, -18039250971976], [0, -549746673210, 44529674912317, -122448184813440, 134158003998728, 116370110208397, 88683705437583, 31034174826335, -32120544274350, -71380829798787, -66219579444812], [0, 231559130872569, -140409408871927, 814999043321912, -2034715634468727, -4738095117698753, 14457552121190146, 22623533942813352, 21709180861710248, -1594855681376996, 7101563392162943], [0, 2546903964361214, 25946664556114120, -60131089313359736, -11400576530474048, 3590630066458379, -1800251394721478, -12900065174283812, -9788476708495492, 20711415955834244, 85795166556826800], [0, 7286505760826519, 47131530818760896, -96726195341473216, -123360386014209296, -54852330889541192, -6147601127614180, 10859740783799088, -3408190182250823, -50292173137511336, -83103228975181744], [0, 1495775758877567232, 2150083373260922624, 942699893374629504, 171528542502512608, 8372500432410638, -29482506835327644, -10476168571842360, 16973303992222692, 13859396809603106, -15096190498698460], [0, -3347724572390427136, 2005459299607643904, 742798214656908928, -22543038381328152, 10548046143035852, 15589829953411384, 2737717412952890, 1628895900855114, -16597792678691950, 14975573496859814]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 0, 492565141, 14081029021, -9302803118, -57109482041, -7316088697, 255082868054, -290296413857, 88261914296, 4071401606], [0, 0, 12807458245, -4261938430, 160349437523, -756991005944, 718274504648, -37713018359, 6213385402, -289341463727, 130298814965], [0, 0, -234082828545, -267617481213, 2099671811658, -585992896984, -2041828587112, 2601476272952, 1811741525717, -1920339769402, 1683797827991], [0, 0, 777997860935, 952485880839, -4090654655057, 3618164666841, 5722193542068, 6446734070630, 5448692105880, 1540807214535, -507048324849], [0, 0, -187993966870177, 132660164560554, 899346463354972, -1020544430362835, -276359398592690, -3267870906876, 944659908482538, 2506490027571532, 30400015608829], [0, 0, -743999226973503, -673564872082835, 4567424554266380, 4299669845232144, 3231317015672775, -861867016855726, -1518045593310553, 975466832817955, 3586252556800881], [0, 0, 371294926188003, 3163137114819260, -8231147210525925, -1755933822492396, -1864325320847195, -2167826586849154, -338648593004264, 1851102661184498, 13771471649585068], [0, 0, -14788223888506292, 48583667258687064, 7305072664410057, 2324690024017096, 339963763278458, -951030426941389, -788408661841224, -4954364624750116, -5554867492748275], [0, 0, -136975785013624432, -38055301918947496, -24390545010082968, -3619953589438293, 3697445293578913, 3788665127140430, 2211740531903827, -1387423102078094, -1268008148944419]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 0, 176357459, 737766427, -8023173347, 21502594641, -26180305628, 13878575507, -1400686596, -882574293], [0, 0, 0, 1979135864, -582932482, -30581552700, 42820156912, 20190138282, -44983046371, 3453277260, 9407691591], [0, 0, 0, 7846441154, -103922848039, 151136946381, 25914591598, -99901965658, -122838183817, 173471946328, -71369421844], [0, 0, 0, -151801729581, -81362667598, 309522404433, 124313503161, -41563337746, -114173331390, -374084347142, 147823889500], [0, 0, 0, -121110805426, -151630123840, 409553962950, 613235726227, 702498142208, 665598002401, 379822357887, 91702618771], [0, 0, 0, -1094038715203, -957032503610, -579281536104, -554509487465, -347061213915, 130517561362, 741409495713, 1908461714881], [0, 0, 0, 379146647611662, 1841589428799361, 698207303668234, 96099474762915, -274511059004258, -234594850413308, 597786324388275, 1114589229269293], [0, 0, 0, -3651074233265366, 1565267437491941, -212912328071691, 44756676866760, 2242166191789, -274982054723911, 462780494876214, -1520263467612678]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 0, -419921373, -2535526988, 5789084184, 3576165846, -9567529927, -339241317, 3820099738], [0, 0, 0, 0, -4057273793, -421265436, 18389532901, -17226741924, 2282524031, 6470835241, -6175608961], [0, 0, 0, 0, -2781482023, 23591368282, -12332688884, -13035587526, -17080774168, 10346467404, 4384722024], [0, 0, 0, 0, 17250448280, 52842435034, 47749537554, 67180717860, 63131556914, 100780589025, 68781913709], [0, 0, 0, 0, 23506728861923, -55416309612231, -27851240512893, -35486110150293, -1489657738577, 35097724202364, 40614927412071], [0, 0, 0, 0, -32068722333958, 34611968366945, 23037957568160, -50468078272315, 43749361763697, -107306010142580, 131823122540750], [0, 0, 0, 0, -319089554266168, -70962427849440, -58400072202603, 37054083740609, 16198426394151, 71956076373658, 18596664788782]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 0, -1244290905, 2277264386, 1267361937, -1685568934, 100910025], [0, 0, 0, 0, 0, 9447309578, 3986957720, -3268345207, -3905477577, 2329492992], [0, 0, 0, 0, 0, 13234086016, 5107182177, 17770354071, 9168310835, -22108820769], [0, 0, 0, 0, 0, 3995717942146, -13208218715157, 12174006665983, -11377035989076, 4407792859672], [0, 0, 0, 0, 0, -4514946413084, -7372902905099, -16162738165200, -20326847127119, -25826179794674]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, 0, -356128729, -80292270, 610441690], [0, 0, 0, 0, 0, 0, -734674815, 666889277, -340888832], [0, 0, 0, 0, 0, 0, -1815004146, -2723878126, -1417140231]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 0, 0, 0, 619338807]])
def B9 : ℕ × ℕ × List Vec := (1, 0, [[0, 490411223, -267354517913, 2006244698090, -5395791353187, 946002308771, 15404296911947, -31158233237398, 13221604763947, 71997271581, -4157716808899], [0, -6533689436, 894668610417, -6789934237602, 12158668397371, -7366021472644, -29922877093400, -3494668041439, 41209518968039, -58541605932518, 24569388015033], [0, 690256760100, -4234866392282, 26059112394501, -122885251337993, 129232796060263, -111515365359944, -25426289351966, 12100632145169, 29764920998678, 18107637729120], [0, 2895479743412, 3817912340542, -46863280478617, 119698276318209, 99381807591911, -69035418334197, 70152378471233, 187052994419358, 37249030302945, -341613860607122], [0, 460008844910, 13089366494660, -100776584193207, 446570651248646, 207649948402526, -303386776529932, -447821532039381, -557235061185202, -184411329399429, -125019958854648], [0, -870523939743503, 3230418850755518, -18533175819558892, 104802880497024848, 201567425316219264, 122754512050674272, 48347513784178520, 34127694295123492, -318208590398362, 101706400018613824], [0, 589940848440954, -5280582522989492, 37792944929750552, -205352879445000672, 96239580007849984, 185714383918531840, 92187929389214896, -153402086117185568, -347233059558358080, -189651433269336480], [0, 150421124847861216, 256468822510850016, -2943384402706881536, -692614947561735168, -1050063435305192, 117342185491952992, -63981999244700816, -90013047854297648, 120637481468579936, 91944032259875136], [0, -13297569805810712576, 16942827252874987520, 878274245804888576, -362578390361342848, 47935608727064856, -60390070645954328, -28716908087993016, 18948790980397192, 67351569349289520, -132909726733468960], [0, -77492675573827534848, -60352695275743158272, -9158613856106207232, -273992213797278656, 22864699424692976, -13989706861916548, -9264940585990782, 3368256777752914, 32557372440646568, -157963562357693728]])
def B10 : ℕ × ℕ × List Vec := (1, 1, [[0, -185663201, 18214326428, -24997719278, -951003961430, 3518634827337, -3634351992889, 1100518739609, 1435501613087, -395439333629, -176383101865], [0, -26425199006, 1262036595547, -3106519840421, 5099037151325, -6058708316704, -6692828878997, 16914671292922, -12831152877560, -5804990826486, 4243326547400], [0, 284584169009, -21920569485282, 52428463358118, -10582411374190, -47614834855162, -57589794828911, -41993823332493, -1986947887186, -15025023933069, 39633050031283], [0, -5369452850727, -23046433913309, 41202247915691, 46479436283120, -60673943859892, -54830870730964, 36720128173841, 24553673661095, 97963022125151, -130092060436612], [0, 20586019405052, 2665805598992761, -6620933701887215, 6544387402267287, -14411860074876074, 1651318281483670, 11072689529298978, 32500723160828892, -12372358155998390, 5736587904060007], [0, -1119080138193221, 7579959580449622, -21229708882929568, 24139703657754456, -1422756354614609, -14319808859626760, -28091014258925928, -7638052879871328, -31736965048777796, -25966220937826436], [0, 1611693610359361, 29773445589807088, -65810129637118152, 13307905098597372, -14841931238982310, -32684189264758720, -23689392412995284, 1664074141859389, 63727944149757880, 40884721506022064], [0, -4678532602614058, -30591154993385196, 54971200081093696, 159786762994169504, 65055461012534944, 17344392857201844, -5873040926080240, 9355524999681182, 21657242107729296, 58876436255127992], [0, 2146653347846500608, 2808363488436283392, 1282838564695914752, 198626218573088672, 16238011142734494, -18520162876546412, 1819302466587750, 12383444744103550, -13873767505249798, -116219620256409216], [0, -5439895077935362048, 3493624458203734016, 1461455632090597120, -13438734303736810, 1983971669672289, 13344410006851392, -2109985981930818, 5853573528882484, -8920110757643904, 50922809272966624]])
def B11 : ℕ × ℕ × List Vec := (1, 2, [[0, 115017298, -16591432291, -76264680819, 197514922932, -57426613030, 157606195160, -697793587128, 563344929862, -20830977748, -89488224417], [0, 997859700, 19632678904, -135222292486, 514983731631, -1006612620360, 1223588553234, 89285851798, -530846219207, -108548467371, 36474933803], [0, -3167885278, -106005421950, -260326514127, 1700367792773, -63145805368, -949146752603, 639357859003, 511506087514, -3260942160270, 1357029400791], [0, -43393367857, -104333954792, -2097443046596, 4580861361178, -1498461103039, -2768399977959, 2115073874334, 1023120629432, 2841769147858, -2709876940667], [0, -1834935606960, 35286113173120, -117272533335108, 49962742138227, 61436343761409, -130994636798325, -276877563728457, -373165714897393, -135299409478248, -225128751759130], [0, -27595223933603, -138306106256729, -1333496614573159, 2516932053293584, 5875366734799243, 3518417421050668, 1093645915550173, -160587406511651, 282921455172760, -461009378745521], [0, 8739360818501, 1620739925166112, -2385984373774734, -4116770298951800, -746581620532446, 1847897243961285, 3307986407328860, 3308053342531026, -4503006237726147, -7541187910040732], [0, 680610008474727, -16278004874348068, 56437964984770664, 15824322761645692, 2622193933158178, 1694688070182619, 1687649562864495, -795601338842108, -6661998110758053, -25467856559369712], [0, 9337818973591076, 201684108630719232, 53308605822266440, 28863395594152044, 6398369391468654, -2234064643548858, -1851172749716928, 3208584413538920, 7304032854090076, 5786463053528936], [0, 1909904865261603584, -76192268669995840, -43346120270681648, -5813548418585998, 1312380868371484, -3202546920589828, 1295242366422567, -3805305119795298, 1529787409085112, -202915308723160]])
def B12 : ℕ × ℕ × List Vec := (1, 3, [[0, 0, 62606583, 1867139903, -358977684, -10749627646, 462356483, 28584783083, -25006198468, -2567433024, 5610686581], [0, 0, 2009926304, -857469518, -21976534056, 5748818740, 92359049252, -51008294962, -72334623300, 73518665373, -26613088530], [0, 0, 2065824660, 24894618082, 97783144092, -221203855249, 126562007882, -50406849265, 53642557902, -87319800681, 19639773991], [0, 0, 327270521, -71292516284, -19073743231, 125617985459, 91293058989, -71603541144, -79827458991, -195920385807, 175016038084], [0, 0, 49955675070, -554395775821, 623010178227, 215539909450, 137543554708, 187252431438, 10561487474, 32556073074, -266607060798], [0, 0, -127247887621, 1185139096235, -399535836845, 1098483422449, 1878467198535, 1531889758459, 1335625267324, -343913435992, -477893877007], [0, 0, -18933321663611, -1027219664888794, -616946312142843, -361848987696777, 293447290475863, 401056608188855, 686797496349199, 762242968058932, 951638470884696], [0, 0, -161047545542874, 1795443566817877, 2348922997620326, 742152425664406, -125824919485428, -80408688333120, 53791460939891, 1698296779824451, 2413400811192996], [0, 0, -28104111735578116, -1591361667157495, 647155183393402, -285428962042347, -93097789321345, -377237613507843, -716947003951418, -264364406915499, -1049016138446076]])
def B13 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 0, 58850458, 249808168, 1930571719, -4013919301, -1444398814, 4214901328, -193450869, -841304871], [0, 0, 0, -15116873, -349675049, -247796104, 4364638149, -6885992476, 1954387388, 634742329, -29783345], [0, 0, 0, 64137670, -6747497054, 18715907506, -151000228, -2964009493, -8432492220, -1335876463, 4818960235], [0, 0, 0, 340271389, 3444750189, 6908558311, -553890593, 2919375478, -3053512773, 48920309670, -12016312946], [0, 0, 0, -14350257230, -37782414940, 9228697155, 25026797007, 23402546958, 22602315308, -7032746124, -35774603651], [0, 0, 0, -54378045608, 127790137215, 61887509572, 47286878314, 21288251848, 7973772213, -27363774050, -39760981556], [0, 0, 0, -50010023780402, -9695317851207, -25968217054881, -57350060605056, -60369641253818, -84073472072064, -23277872084087, -104552466032776], [0, 0, 0, -494731399794876, -74401746675297, -62117175602200, -47981498986528, -4922538867190, 43096667274469, 77894541806084, 236133675604069]])
def B14 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 0, 40379321, -92896581, -405679910, -258857857, 1163081851, -29742585, -262093993], [0, 0, 0, 0, -3410166, -62899132, 872676245, -1163947095, 79056234, -54064573, 177539114], [0, 0, 0, 0, -276465162, -3417078903, 1314157746, 1174166067, 494635564, 879797269, 69960276], [0, 0, 0, 0, -564381985, 962567777, -1610385133, -1814132171, -777220776, 8872411570, -599651993], [0, 0, 0, 0, -15973548145, 4128382905, 4911609247, 2652149911, 1723277889, -316056659, -6462838447], [0, 0, 0, 0, 9808022515487, 8214582521177, 12128675941530, 8000585580546, 5231170861882, 3671502966665, -5278106627194], [0, 0, 0, 0, -17618213120409, 18703426368469, 8319159316383, 18199232068464, 26394843884889, 9520288483706, 75855916412613]])
def B15 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 0, 35377732, 163250910, -46604672, -178084152, -3547874], [0, 0, 0, 0, 0, 43262292, -90197597, -286469215, 776558, 5127854], [0, 0, 0, 0, 0, -567639915, -266558203, -3200252, -355794540, -24568570], [0, 0, 0, 0, 0, 652546532, -615997829, 262755196, -472138670, -1590190510], [0, 0, 0, 0, 0, 1428668804731, -1480148176284, 708009545391, -1291404504272, 1660050234164]])
def B16 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 0, 20150469, -5766737, -65479107], [0, 0, 0, 0, 0, 0, 6483093, 97654183, -6605292], [0, 0, 0, 0, 0, 0, -139231214, 6307601, -43402371]])
def B17 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 0, 0, 0, 50461142]])
def B18 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -468582595, 2370520589, -84415779725, 439751833366, -953320376764, 1032742454473, -533483553562, 53581875210, 40124528996], [0, 0, -14093021103, 11821021558, -603386270614, 2189924480661, -2293668047449, -1474390959825, 3006286609543, -1434808006197, 68700246412], [0, 0, -668344012808, 456332849521, 6476000870513, -13479090956226, -3757993679621, 6407178342184, 6322139479804, -10375047255121, 5031126659677], [0, 0, -6196229347110, 6252975524350, 13132289748595, -25073540614036, -19913926086616, 15334876472284, 46548903833347, 68113522328215, -37905078679527], [0, 0, -6996477878656, 4804644648143, 151530516728682, 58626538588268, -5877572263029, -26665805994510, 303786848235, 69694219599716, 133563930340944], [0, 0, -2662471441047078, 2619137864320193, 8641774176770112, -12902143762826988, -23348618711538692, -24726128660385072, -18950155439503032, -725873148109266, -9916792626189042], [0, 0, 12649327923590706, -10363153248296420, -68741759203853176, -35869076409974800, -24134586525718348, -16205083804669504, 2075259879761382, 36942519089620568, 71189588393596952], [0, 0, -369029596861549120, 511860230187982464, -94116891384852016, 11275933798364768, 29781626545923060, 6420480655890058, -9343112680658948, -5812143142146997, 69730355456620656], [0, 0, -2491296899529679360, -1827708625523521024, -119494019313438976, 4157853982923882, 18068679833548348, -1645833002290942, -12949775972484520, 14644406979736502, 61843288583312224]])
def B19 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, -1825406778, -20066561705, 18234523525, 36337925685, 102765029660, -361991312873, 283272064444, -10782198307, -43077993796], [0, 0, -25119257358, 29189358111, -206656878335, 883789018077, -1241407945690, 163392212663, 540419417264, 202341732052, -185917614965], [0, 0, -277945279426, -533104882925, 3450140379810, -991909695119, -156884979604, 1843131604231, 2372974400555, -256302072213, 689763056101], [0, 0, 64819288595454, 57797658412810, -726697114762251, 11000244718080, 697959486473456, 758519055462052, 722608101780008, 558599959789823, -425022104251256], [0, 0, -355143391406667, -329347591812965, 2560198587690366, 1392121259959353, 696964605554608, -873059856112668, -1691620215587473, 5133501182959561, -983043723000608], [0, 0, 158661910616153, 298241467037597, -1398342481753715, -8998603359088825, -5038390418789787, -1568414690988084, 647437451854055, 3092832289339279, -3684652267781256], [0, 0, 2302945935566188, -7634184495410986, 6998590698439670, 4223161668427808, 2258095659624914, 2068741567377376, -4414651224621950, -11756770651478174, -28100933045841136], [0, 0, -28108951881873268, 96143743817834368, 16066392487263354, 2984301577954794, 4377908577912338, 566445401675026, 960051800033938, -8632690525012319, -20118739354417724], [0, 0, -266836485997659904, -74584941501260720, -32004573851240388, -5183965174884212, 3203931884146955, 1929947526844435, -4171897028878882, -8462518644197681, -5759870107894099]])
def B20 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -70073200, -2321613041, -138604513, 13086731926, -2359140236, -32349307473, 23498859483, 5794840346, -7776921867], [0, 0, 63472639, 1558709928, -9556734646, -15131426129, 69606840689, -29637583620, -29055100891, 18935768745, 2724927780], [0, 0, 621740792, -35314965325, -52869314856, 175115006440, -18734560178, -20016886778, -113317477607, -25076949387, 34015600368], [0, 0, -15857477578, 49153734980, -154321509738, 27277202974, 143092809500, 37628513036, 194132344547, -261791343888, 225715477696], [0, 0, -387104323, -409861683098, 624617750165, 302360034514, 374396023477, 263336514630, 195765343106, -66374502701, -46866451133], [0, 0, -11814528185, -289039781226, -665316850851, 275708030118, 112584451276, 645246579804, 534909010002, 1266999267733, 404417979398], [0, 0, -29929369641061, -1205209746915876, 317821992484726, -684619012001341, -532827932435050, -638502948866448, -251457025526792, 94604372183668, 1330611133660501], [0, 0, -133731439681619, 3323235729841652, 2375932897931650, 917344670704964, -200706507002403, -355136986702156, -144840631317066, 1252611413083926, 2544304362858822], [0, 0, -63160054948881856, -769684363331720, -63644029247174, -126110275767911, -416880784308065, 79847173772971, -1088129507418742, 495024880870008, -2536935142451675]])
def B21 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 6519691, 41651770, 236899152, 1585022961, -3872757726, -440305679, 3554612767, -233224692, -935876010], [0, 0, 3310218, 282648346, -1374085352, 7106060677, 1043274197, -10297293220, -1956384738, 808005692, 4595176548], [0, 0, -11313456, 582164821, 354899321, -5527655380, 5884167579, -6768764187, 6765347092, 3956534131, -5700983148], [0, 0, 24810359, 3265985617, -2100538628, -7311357247, 4369756787, -1170658582, 10658416571, -16601103140, 14318862567], [0, 0, 68878175, 3298872868, 18180770800, -14991663873, -12539883794, -7992807251, -6282492168, 6417457326, 9549774200], [0, 0, -2951641968, -26928857489, 94644400165, 44013680132, 40571999398, 11108728349, 15258802721, -26661420610, -11237097905], [0, 0, -9394036541, -60467180482, -7439923436, 13808954964, 26780757097, 53754246984, 65355394080, 116090861308, 101935903291], [0, 0, 25828841089067, 255465475637441, 35538188961450, 61312697683832, 41234576391977, 56956384642193, 28425771092663, 60913346014893, 19742310025825], [0, 0, -15047321325714104, 1573494531008270, -72425572955331, 97535945876835, -60723067991590, 19632996767614, -166484301254161, -91330236094044, -255473413030233]])
def B22 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 0, 5209797, 2205, 2124114, 226881074, -495315825, 259685450, -6921252, 35636426], [0, 0, 0, -16470035, -22083071, -41170043, 530848737, -34474094, -550981353, -3061872, 160477861], [0, 0, 0, 10136931, -19294415, 667154623, -515062324, -392060732, -372651190, 31403357, 510252327], [0, 0, 0, 14643, -19578952, -1228853324, -290360375, 127787616, 279517778, -179443995, 1626257857], [0, 0, 0, 81644756, -439677842, 1367508740, 894079387, 984239376, 924402429, -2465779990, 679371556], [0, 0, 0, -708550437, 6846904869, -627988397, -596363187, -753009770, -886481642, -2599892109, -573908122], [0, 0, 0, -3334742254, -6265137938, -5466919594, -4815783414, -5062608582, -4915594694, -8960859325, -4812280275], [0, 0, 0, 233598949999839, 1757521834945, -23517338166493, -15154432060983, -18032896737365, -23974940602921, -32397732734620, -18494232919711]])
def B23 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 0, -354300, -16766297, -6775361, -35939146, 89004231, 721430, 6678085], [0, 0, 0, 0, 3500429, 22493630, 87599832, -96792847, -29103754, -2200011, 12756300], [0, 0, 0, 0, -616345, 96142844, -147708996, -98666155, -34685909, 19985433, 20628160], [0, 0, 0, 0, -3990541, 253759355, 76079462, 102943135, 93485080, -12324211, 23460091], [0, 0, 0, 0, -37266918, -75040731, 37024353, 91140325, -23131078, 423816601, 600173481], [0, 0, 0, 0, 92205140, 49496349, 59379473, -15775664, 36044908, 648575011, -445959963], [0, 0, 0, 0, -2400987033, 10875439, 52883513, -69421458, -13753345, 160079671, -254017756]])
def B24 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 0, -868833, 3742604, 8963341, 18153916, 144587], [0, 0, 0, 0, 0, -3633533, -16501854, -18541837, 12379943, 382757], [0, 0, 0, 0, 0, 176161, -27052146, 20891248, -4733342, 496860], [0, 0, 0, 0, 0, 131756970, -8451444, -9547211, 12642503, 15002988], [0, 0, 0, 0, 0, -27586604, 6404183, 1348540, -5307116, 251204750]])
def B25 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 0, 2394127, 6636179, 5760088], [0, 0, 0, 0, 0, 0, -3027403, -8100983, 10591428], [0, 0, 0, 0, 0, 0, -17995154, 6584996, -107033]])
def B26 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 0, 0, 0, 9690475]])
def B27 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -11846622208, 44485544037, -157651946865, 397049745224, -690793617593, 574359974076, -271816785822, 76910523971], [0, 0, 0, -80279657403, 35542229220, 507546717061, -798404092599, 58572570864, 615388472516, -288438865735, 40231647056], [0, 0, 0, -159974286363, 901370937774, -3189768656727, 965778743637, 4202027694028, 3203283862883, -392333087269, 363078821722], [0, 0, 0, 81030107429101, -1001091181416380, 879867112993877, 533967310832426, -34245954068848, 1619020266300472, 3139361307092751, -1664675008224698], [0, 0, 0, -394506487134842, 942189375910341, -5131369153182381, -4397947429425599, -2502159071793532, -382686812243825, 1823833001259133, -1589911313178861], [0, 0, 0, -4224800737015930, 11929699761383640, 2697161041954728, 1183599086944456, -581876713722575, -175501564164855, 3831136111357975, 1491702600907841], [0, 0, 0, -758856055695257, 6688977208938933, 1848657656114556, 3270557309915086, 2037616458741946, -2104728077791002, -12777164788710330, -28218322838014084], [0, 0, 0, -81351739721908624, -26621814904327812, -3585179296996807, 3743879453345221, 1430830131787560, -3590947905919591, -4868753684806767, -1348036516236649]])
def B28 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 991779648, -276913911, -402382033, -15644105222, 32755882603, -21907666030, 1673974627, 2226665199], [0, 0, 0, -1902582041, -21208284, 30299598426, -48101784420, -546785252, 32094048394, 6862935406, -12982888476], [0, 0, 0, 4571679631, 60571590432, -105431651987, -31855434714, 52065832930, 96692262590, -124953528315, 41979352606], [0, 0, 0, -47021332112, -108332675878, 264032777397, 62275208570, 11471522064, -36024383468, -260446646755, 165327514472], [0, 0, 0, 248499194136, -1303273783603, -589316963004, -471687938504, -261989089586, 39581663189, 80751183897, 489536058038], [0, 0, 0, -147369479082, -717055033708, 644355723812, 2037541881144, 2535993748292, 2670607953210, 2268821474648, 1671789877324], [0, 0, 0, -161434767428185, 1431115325304596, 55839964664545, -833943709622317, -934296171001169, -498222463982141, 932515167879146, 2542082630767358], [0, 0, 0, -12476949867355576, -1369585809395261, -1961407558204786, -661363113118369, -60659484302055, -137736764437092, 435504675175902, -404237500011353]])
def B29 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, 59188464, 427295052, 1268424779, -4500794026, 231299162, 4159082327, -143562198, -1292218296], [0, 0, 0, -277303459, 1656172391, -10564303809, 2376374976, 7610739427, 4011303805, -1491262535, -3673178585], [0, 0, 0, 577100873, -317171503, 2825588617, -8727337704, 14899741077, -8914527690, 373053500, 7025991371], [0, 0, 0, -1381871489, 2057931421, 868026314, -1060639173, 1843104817, -4904687263, 22397882797, -12781030302], [0, 0, 0, 2824164952, 22127584354, -17938494734, -13868640347, -14571391737, -6969269557, 5012007425, 12546468655], [0, 0, 0, -23440655587, 75608406784, 39014913080, 23141722330, 17120962610, -1977593065, -21649489391, -19273694877], [0, 0, 0, -87105980964, -27068521545, -24947534682, -49155403263, -26092226045, -62561099246, -53627666069, -66289579148], [0, 0, 0, 330103558195800, 26651600349461, 10944703545850, -44150173448052, -18279460999557, -122375156281880, -121289144284592, -195217827279956]])
def B30 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -5818809, -9139711, 33486641, 310475310, -99919206, -483292230, 109235, 191410791], [0, 0, 0, -812259, 8750422, 274654308, -516757234, 382603876, -318971820, -20757725, 184908607], [0, 0, 0, -28821594, 10747067, -750243127, 324718196, 971728196, -151198826, -177823217, -270218965], [0, 0, 0, 113122679, 115802943, -1917321606, -902149764, -502606392, -24702538, 1452738130, 1482148754], [0, 0, 0, 181007616, -631885806, -551226504, -96481321, -225643611, 762243036, -2894194099, 2036708270], [0, 0, 0, -178491649, 4713416257, -1331131577, -1437859020, -1614477016, -1371358970, -2043302298, -1519379806], [0, 0, 0, 1422136651, 10983759599, 5056966818, 6019670118, 5575345099, 6007119328, 3300550099, 7994749706], [0, 0, 0, 665122188116808, -12321150149503, -5998278268446, -7510561582566, -5259419252579, -35490360876560, -5120158680838, -59489122172496]])
def B31 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -99835, 1363309, 6649813, 29966916, 21458010, -64637655, -271269, -857597], [0, 0, 0, 91710, 1396381, 24053475, 23670540, -87055170, -15539044, 166000, 8757434], [0, 0, 0, -2055378, -524850, 17346788, -113439742, -12784462, -55534047, 7751452, 33304798], [0, 0, 0, 152905, 3856441, 193952690, 18345865, 56579213, 46522173, -5777316, 62174651], [0, 0, 0, -7955261, 19466522, 117063211, -65856605, -14216343, -18510272, -5061647, -320615206], [0, 0, 0, -7881090, 5461611, -11164032, -26219977, -7563960, -13659237, -518695719, 11149499], [0, 0, 0, 48346093, 1492430031, -58245486, -8039586, 8370950, 23490097, 17356706, 67798429], [0, 0, 0, 12216223945, -377809970, 120564396, -219227362, -21291403, -119370279, -182515254, -226285543]])
def B32 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 0, 64372, 382810, 101376, -799014, -11044415, -57976, -819719], [0, 0, 0, 0, 13584, 1599156, 13087334, 10120826, -483770, 996, -980811], [0, 0, 0, 0, 31948, -452925, 12239508, -15774339, 1299027, 186167, -834930], [0, 0, 0, 0, 1502851, -45444552, 2277982, 3409383, -1213053, 1345163, -7897379], [0, 0, 0, 0, -1979101, 7290431, -2926735, 226503, 1542727, 104509147, -25510878], [0, 0, 0, 0, -25848053, 21438068, -11430862, -1623940, 11207261, -36703056, -140253087], [0, 0, 0, 0, -367373801, -21804281, 6426201, 1153289, -7477904, 9670642, 60707234]])
def B33 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 0, -42000, -737678, -669930, -2401392, -3456], [0, 0, 0, 0, 0, 320641, -451637, 3386011, -811527, 28800], [0, 0, 0, 0, 0, -419968, 4718584, 302469, -1526660, 92285], [0, 0, 0, 0, 0, -16946604, -1506085, 1480261, 345022, 742793], [0, 0, 0, 0, 0, -1578087, 468193, 470322, -195761, -35900618]])
def B34 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, 0, -346105, 1292905, -417157], [0, 0, 0, 0, 0, 0, -1160692, -745259, -1346804], [0, 0, 0, 0, 0, 0, -5851136, 51479, 5014093]])
def B35 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 0, 0, 0, 1486011]])
def B36 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, 5869501254, -41899849427, 17971762499, 97426103738, -77179949471, -9114712140, 22941827716], [0, 0, 0, 0, 83023963320, -251383562429, 318796124135, -189037281695, -20447131372, -59740252725, -19834028097], [0, 0, 0, 0, 382236838379, -479269121171, -327646548042, 56995193967, 223382286147, 540169210254, 7621148114], [0, 0, 0, 0, -1707508964278, -1321344309355, -877926153744, -354169085463, 76289908104, -494681422888, 275499639823], [0, 0, 0, 0, -272877996636358, 97205388991730, 141845314811671, -136702646975396, -268905270334032, 490905879948883, 7153548124107], [0, 0, 0, 0, -626537152966742, -14270191212357, 808867166500408, 873010144969942, 1212155716291980, 327909877357772, 1382507907976], [0, 0, 0, 0, -287241314837574, -331379081314786, -171313395049720, 432534026143470, -330556078020317, -56083555253268, -3368674868525624]])
def B37 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 176244978, 1712906342, -3096618144, -2992535008, 6062589259, -336723722, -1409668028], [0, 0, 0, 0, 1385790269, -349708302, -9217101958, 11857211824, 1104679296, -4325664082, 608451922], [0, 0, 0, 0, 6252125396, 11279490391, -32824702718, -15358492635, -27959712839, 20942577803, -6051853435], [0, 0, 0, 0, 48652836020, -64806455928, -6284990256, 174488035, 19980224689, 42138698084, 16635319692], [0, 0, 0, 0, -79346138423, -27284161432, 15240690349, 60085949060, 21150837810, 95299366789, -135907311130], [0, 0, 0, 0, -29925929409912, -103628433589381, -35134120614548, -53992717836035, -33111742273258, -91034733874208, -58522559356143], [0, 0, 0, 0, -399420675625974, -118501849392671, -125003084945451, -32622077806258, 44923764436111, 114445341484963, 315782818927806]])
def B38 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 6547305, -301257, 73900101, -503852876, 445623468, -21410366, -9931006], [0, 0, 0, 0, -6549834, 50835305, 558675615, -353755644, -484460398, 28020715, 300264471], [0, 0, 0, 0, -9298101, -963407262, 927404161, 455256005, 347168442, -62576414, -460299914], [0, 0, 0, 0, 64649352, 1069006883, 440262433, -262554451, -384186554, 628266637, -1986553728], [0, 0, 0, 0, 63899408, 2116115294, 1227322359, 986531795, 748285872, -3439009022, 50087989], [0, 0, 0, 0, 11365132342, 2585466609, 2149631703, 2541744321, 2598316511, 3902097594, 2633206056], [0, 0, 0, 0, -9552505575, 6837487066, 5073285634, 5734011889, 6335470253, 8941514104, 5337633986]])
def B39 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 498828, 7518684, 10053206, 31128016, -67905361, 80381, -1280987], [0, 0, 0, 0, 2369538, 14485072, 58825502, -80377208, -26693333, -1475453, 9363373], [0, 0, 0, 0, 1524114, -44701776, 121568175, 62278450, 42363541, -4643429, -40334938], [0, 0, 0, 0, 3329540, -204495406, -47985814, -61286394, -56481846, -6175201, -71106688], [0, 0, 0, 0, -3738913, -119138064, 32985145, 35181298, 2372924, 4890643, 287561645], [0, 0, 0, 0, -5456810, 12597363, -13054692, 4111164, 379460, -539237963, 15310518], [0, 0, 0, 0, -2029032493, -14025418, 35469419, -32098679, -25287694, 18162993, -32434266]])
def B40 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -63583, 316508, 507444, 3918621, 9023741, 134087, 543201], [0, 0, 0, 0, -65000, -1114564, -6926480, -10271270, 4846503, 129816, 665792], [0, 0, 0, 0, 143962, -1696623, -15862969, 9474734, -3304678, 47867, 2360017], [0, 0, 0, 0, -884481, 45051133, -4200373, -1928391, -1097292, -3105964, 10476707], [0, 0, 0, 0, -863427, 4422382, 862345, -366236, -1705725, 85557659, 6374736], [0, 0, 0, 0, -247368989, 25556097, -21992196, 6677377, 3785764, 6641525, -136000818], [0, 0, 0, 0, 521084159614, 208730652988, -138558370693, 31317786736, 42610851424, 62445647761, -880386971479]])
def B41 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 391, 143387, 364819, 587832, 1719941, 9226, -1668], [0, 0, 0, 0, 24796, -21516, 268014, 2593017, -941154, 12110, 205216], [0, 0, 0, 0, 31668, 149801, -3284769, 505400, 512021, -47364, 266822], [0, 0, 0, 0, -195872, -11200602, -233555, 117822, 933009, 2206082, 1814344], [0, 0, 0, 0, 560097, -1520774, -1173900, 1240722, -87359, 4544262, -15040003], [0, 0, 0, 0, 90910, -4280363, -201667, 564031, 297921, -17869516, -4902451], [0, 0, 0, 0, -93483908, 1143821, -986613, 1172115, -269869, 214991, -3356821]])
def B42 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 0, -39725, -114796, 301830, -464923, 7099], [0, 0, 0, 0, 0, -19573, 38573, -556259, -368922, 3588], [0, 0, 0, 0, 0, 206676, -995290, -159001, 124445, -27609], [0, 0, 0, 0, 0, -2781426, -517843, -125731, 281442, -160607], [0, 0, 0, 0, 0, -277126, -191332, -49925, 125162, 5674638]])
def B43 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 0, 16186, -113218, 152340], [0, 0, 0, 0, 0, 0, -210570, 144999, 130135], [0, 0, 0, 0, 0, 0, -265893, -246843, -155202]])
def B44 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 0, 0, 0, 153423]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -2949169305, 2740507646, 10311052075, -13942215939, -2029883538, 5698659469], [0, 0, 0, 0, 0, -16094751371, 31285191496, -10332890160, -1795981065, 3259506259, -7911338213], [0, 0, 0, 0, 0, 137533308580, 154394233992, 229126671865, 171996243812, 191842495730, 71487002528], [0, 0, 0, 0, 0, -24024621055128, 19129572221008, 50496592158165, 61811124540344, -113127475997551, -2071006487369], [0, 0, 0, 0, 0, -134333711424530, -82145551273583, 114057977488707, 15020027261336, 76909495109916, -172247581426465], [0, 0, 0, 0, 0, -350147887444968, -105955419526807, -41807846635803, 152961046560546, 114757533697172, 360500482716134]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -164081623, 510505119, 578533176, -1741461196, -56006970, 592977941], [0, 0, 0, 0, 0, 493667876, 1922045543, -2181901754, -262160595, 66992275, -152957093], [0, 0, 0, 0, 0, 4897381336, -1957595442, -589722696, -926756355, -913598044, 807835832], [0, 0, 0, 0, 0, -302421338, -2719664996, -2123721706, -1395108765, 7853988050, 974361499], [0, 0, 0, 0, 0, -18640754908994, -22983234601219, -24390074902700, -9816700833492, -17994673977144, 7895218406671], [0, 0, 0, 0, 0, -1770765729249, 13797625321957, 1781914107064, 33666741176920, 648141095122, 84826796127643]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, 17855467, 21483895, 67107456, -122702264, -503607, -6184945], [0, 0, 0, 0, 0, -33646611, -86309552, 146487433, 61256374, 564072, -22833234], [0, 0, 0, 0, 0, -4013935, 246369729, 101942086, 98821759, -37661688, -7162916], [0, 0, 0, 0, 0, 535778641, -51856795, -21711902, 83411464, -138773206, -512442257], [0, 0, 0, 0, 0, 589869608, -16945551, 145746956, 135187581, 479576333, 504403532], [0, 0, 0, 0, 0, -294094280, 166673253, -58985076, -19704158, 1024912794, -602615961]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 687273, -1373162, -196053, -13339736, -5750, -1145066], [0, 0, 0, 0, 0, -1619528, -17560104, -14240043, 1754228, -26105, 2087938], [0, 0, 0, 0, 0, 3489404, -19652236, 24196271, 1767247, -1879283, 939967], [0, 0, 0, 0, 0, 82290736, 4182145, -8589092, 470788, 19057371, 40266333], [0, 0, 0, 0, 0, 15766685, 8648805, -7589753, -2801145, -144641415, 33750084], [0, 0, 0, 0, 0, 932768036316, -115285811279, -199038011293, 216592051650, -316516518645, -1789474556327]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -73339, -384655, -608097, -1796568, -11821, -26151], [0, 0, 0, 0, 0, 137450, -250093, 2812767, -906409, 13402, 151084], [0, 0, 0, 0, 0, -501211, 3891221, 112406, -847226, 105603, -287658], [0, 0, 0, 0, 0, -11402291, -899819, 278162, 468123, 194401, 6496438], [0, 0, 0, 0, 0, -7706222, -2088118, 1100671, 558474, 5369261, -14062924], [0, 0, 0, 0, 0, -3448867, -290400, 602078, 209683, -19728888, -5544056]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 57749, 35281, -126635, 506253, -4142, -52901], [0, 0, 0, 0, 0, 13581, 74787, -578635, -151646, 3792, -1676], [0, 0, 0, 0, 0, 107320, -907222, -120331, 20933, -15705, 1704], [0, 0, 0, 0, 0, -2468983, -269961, -142761, 197836, 10940, -641167], [0, 0, 0, 0, 0, -655, -69294, 3841, 51092, 4049669, 115704], [0, 0, 0, 0, 0, -6434990, -473341, -1135971, 3215195, -797488, 26210314]])
def B51 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -4332, 44839, 53033, -101312, -662], [0, 0, 0, 0, 0, 11370, 57628, -131749, -43956, 1518], [0, 0, 0, 0, 0, 63972, 255359, 68387, 146126, -6760], [0, 0, 0, 0, 0, -1093191, 217989, -38098, 122310, 147817], [0, 0, 0, 0, 0, 165036, -11372, 25897, -6697, 1249518]])
def B52 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 0, 5628, 3760, -34792], [0, 0, 0, 0, 0, 0, 109, 45248, 4907], [0, 0, 0, 0, 0, 0, -67186, 1325, -10724]])
def B53 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 249909056, -2844409616, 2820080436, -489234152], [0, 0, 0, 0, 0, 0, 8989699531, -2756858392, -3496635899, 464904894], [0, 0, 0, 0, 0, 0, -13906712471420, -21182759784982, -15506620483248, 26668447265646], [0, 0, 0, 0, 0, 0, -24339755747880, -34538882660460, -44088520587692, -65762313733540]])
def B54 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 196895371, 4257457, -375773440, -5035537], [0, 0, 0, 0, 0, 0, 151471830, -595808715, 72923121, -22857494], [0, 0, 0, 0, 0, 0, -823439771, -263514390, -434780856, 24966171], [0, 0, 0, 0, 0, 0, -131593732, 102294993, -19539904, -3600827898]])
def B55 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -895223, 16498261, 27938789, 540459], [0, 0, 0, 0, 0, 0, 22598246, 37182067, -21197093, -1827835], [0, 0, 0, 0, 0, 0, 87381921, -38530078, 25546872, 290375], [0, 0, 0, 0, 0, 0, -5861000, -8203959, 11972669, -378192881]])
def B56 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -613708, -829708, -3848074, -5472], [0, 0, 0, 0, 0, 0, -564463, -6344229, 1457951, -5074], [0, 0, 0, 0, 0, 0, 13096368, -1567562, -1750705, 21982], [0, 0, 0, 0, 0, 0, -85126, -37783, -41834, 44691266]])
def B57 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -151038, 309880, -585510, 11060], [0, 0, 0, 0, 0, 0, -63407, 781771, 430071, -1966], [0, 0, 0, 0, 0, 0, -1880265, -323863, 310813, -149142], [0, 0, 0, 0, 0, 0, -515592, -132999, 198670, 7203012]])
def B58 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -12311, -66640, 114141, -108], [0, 0, 0, 0, 0, 0, 110943, -142374, -71157, 1265], [0, 0, 0, 0, 0, 0, -243993, -136981, -106288, 2871], [0, 0, 0, 0, 0, 0, -5590, -12206, -9042, -1392216]])
def B59 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 5962, -7136, -27944, -162], [0, 0, 0, 0, 0, 0, 9197, 35636, -7136, -470], [0, 0, 0, 0, 0, 0, 65262, -13361, 17333, 800], [0, 0, 0, 0, 0, 0, -3133, 5888, -4824, 458592]])
def B60 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 910621832, -1436545692], [0, 0, 0, 0, 0, 0, 0, -11403541770840, -7228669542618]])
def B61 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 16128785, -144067661], [0, 0, 0, 0, 0, 0, 0, -275212813, -30810859]])
def B62 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, -6845605, -13688489], [0, 0, 0, 0, 0, 0, 0, -25547777, 12776428]])
def B63 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, -2998981, -2149563], [0, 0, 0, 0, 0, 0, 0, -3201436, 4466511]])
def B64 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 230984, -287758], [0, 0, 0, 0, 0, 0, 0, -564350, -453006]])
def B65 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 9065, -48723], [0, 0, 0, 0, 0, 0, 0, -77201, -14363]])
def data : Cert := ⟨⟨667556742323097463284379172229639519, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65],
  [], (fun a => Int.ofNat ((1058963654944719087229825079334336985841388363523879030057634377215921278938752840574319032172164412130016954297007230515244599685050085737857767183737674279062925525949884359045268942662883659672000485065047354726156156243437562975778127103737745078178330169196664117089041626298412438185661247653556675871867043270097584587273289972498138931479493323670359982036344082553389918505309822440289209818418854768763891277546595137573045693399274213008726969774611566695089620116603401505476626269541648844190351290319123321768835255699776017484123557760004352570988500770863298497203949807046873081518186296679219843196518400 >>> (129 * (a))) % 680564733841876926926749214863536422912) - 340282366920938463463374607431768211456), [(2, ![0, 1, 2, 3], ![1, 2, 9, 3], 16, [(0, false, 9)], 4843045760950524628018843318467610804224), (1, ![0, 1, 2, 3], ![0, 3, 10, 2], 46, [(1, true, 11)], 1096698329814006475562319742837851160576), (0, ![0, 1, 2, 3], ![0, 4, 10, 1], 516, [(2, false, 173), (1, true, 47), (1, true, 11)], 171399825222625922636790907175908147200), (1, ![0, 0, 1, 1], ![10, 5, 0, 0], 1638, [(0, false, 547), (0, false, 157), (0, false, 37), (0, false, 7)], 174048272226247512611347761006938947584), (0, ![0, 0, 1, 0], ![5, 10, 0, 0], 1638, [(1, false, 547), (1, false, 157), (1, false, 37), (1, false, 7)], 198289425825004584832328074683368865792), (0, ![0, 0, 1, 1], ![10, 5, 0, 0], 1638, [(0, false, 547), (0, false, 157), (0, false, 37), (0, false, 7)], 198289425825004547053396211726207156224), (0, ![0, 1, 2, 1], ![0, 5, 10, 0], 1638, [(2, false, 547), (2, false, 157), (2, false, 37), (2, false, 7)], 198289425825004547053396211726207156224), (0, ![0, 1, 2, 2], ![0, 10, 5, 0], 1638, [(1, false, 547), (1, false, 157), (1, false, 37), (1, false, 7)], 198289425825004547053396211726207156224), (1, ![0, 1, 2, 1], ![0, 5, 10, 0], 546, [(2, false, 157), (2, false, 37), (2, false, 7)], 111104973500515662428703473729305313280), (1, ![0, 1, 2, 2], ![0, 10, 5, 0], 546, [(1, false, 157), (1, false, 37), (1, false, 7)], 111104973500515662428703473729305313280), (1, ![0, 1, 2, 1], ![1, 5, 9, 0], 1164, [(1, true, 365), (2, false, 131), (2, false, 41), (2, false, 11), (1, false, 9)], 87606385969388274979856516354685272064), (1, ![0, 1, 2, 2], ![1, 9, 5, 0], 1164, [(1, false, 417), (1, false, 129), (1, false, 33), (2, true, 11), (2, false, 9)], 87606385969388274979856516354685272064), (1, ![0, 0, 1, 2], ![10, 3, 2, 0], 138, [(0, false, 47), (1, true, 11)], 88667997987649302202682141104448471040), (1, ![0, 0, 1, 2], ![10, 4, 1, 0], 816, [(0, false, 273), (2, false, 137), (0, false, 40), (0, false, 10)], 59219715393675158064257504971820367872), (1, ![0, 1, 2, 3], ![0, 4, 10, 1], 272, [(3, false, 137), (1, true, 40), (1, true, 10)], 23399319686946247050342299689914728448), (5, ![0, 1, 1, 0], ![11, 4, 0, 0], 1, [], 5776789485277665917247454300713517056), (5, ![0, 1, 1, 2], ![5, 4, 6, 0], 1, [], 5776789485277665917247454300713517056), (1, ![0, 1, 2, 3], ![0, 5, 10, 0], 287, [(2, false, 83), (2, false, 20), (1, true, 8)], 35895543265424114814935300674483650560), (1, ![0, 1, 2, 3], ![1, 4, 9, 1], 574, [(1, true, 165), (1, true, 39), (3, false, 20), (2, false, 8)], 35738019327967635203766834511136948224), (7, ![0, 1, 1, 0], ![1, 14, 0, 0], 1, [], 1069357973096423609194230535226916864), (6, ![0, 1, 1, 0], ![12, 3, 0, 0], 1, [], 720733419680573826601527100485664768), (6, ![0, 1, 1, 2], ![5, 3, 7, 0], 1, [], 209552804048648543452361046483795968), (1, ![0, 1, 2, 3], ![1, 3, 9, 2], 102, [(1, true, 23), (1, false, 20), (2, false, 8)], 28002453868552235296323257956424482816), (1, ![0, 0, 1, 0], ![5, 10, 0, 0], 637, [(1, false, 183), (1, false, 43), (1, false, 8)], 195852008742350925069279621655035904), (1, ![0, 0, 1, 2], ![10, 5, 0, 0], 861, [(0, false, 288), (0, false, 83), (0, false, 20), (1, true, 8)], 7581674981337921299937284429864501248), (1, ![0, 0, 1, 0], ![12, 3, 0, 0], 210, [(1, true, 46), (1, true, 8)], 378790428976014647914355736182784), (2, ![0, 1, 2, 3], ![0, 3, 10, 2], 39, [(1, false, 31), (3, false, 11)], 23648776776713154284340694001756667904), (1, ![0, 1, 2, 3], ![1, 5, 9, 0], 691, [(1, true, 248), (1, true, 77), (1, true, 20), (2, false, 8)], 176549316504060935490169124945920), (0, ![0, 1, 2, 3], ![0, 5, 10, 0], 1224, [(1, true, 409), (2, false, 137), (1, true, 40), (1, true, 10)], 148097832955182229318909684613120), (1, ![0, 1, 2, 3], ![0, 4, 9, 2], 287, [(1, true, 83), (1, true, 20), (2, false, 8)], 128160434020570362850364671131648), (1, ![0, 1, 2, 0], ![2, 4, 9, 0], 861, [(0, false, 288), (1, true, 83), (1, true, 20), (2, false, 8)], 108410516036568195733110994763776), (1, ![0, 1, 2, 0], ![2, 9, 4, 0], 861, [(0, false, 288), (2, true, 83), (2, true, 20), (1, false, 8)], 108410516036568195733110994763776), (1, ![0, 1, 1, 0], ![3, 12, 0, 0], 2839, [(1, true, 1218), (1, true, 497), (1, true, 192), (1, true, 70), (1, true, 24), (1, true, 8)], 31095370365308174188281310740480), (1, ![0, 1, 1, 2], ![1, 12, 2, 0], 2839, [(1, true, 1218), (1, true, 497), (1, true, 192), (1, true, 70), (1, true, 24), (1, true, 8)], 31095370365308174188281310740480), (1, ![0, 1, 2, 3], ![1, 4, 8, 2], 527, [(2, false, 227), (2, false, 88), (2, false, 30), (2, false, 9)], 62804554918834723899668743323648), (1, ![0, 1, 2, 3], ![1, 5, 7, 2], 1508, [(2, false, 755), (2, false, 349), (2, false, 146), (2, false, 54), (2, false, 17), (1, true, 7)], 45824841084776855503204012523520), (2, ![0, 1, 2, 3], ![0, 2, 10, 3], 4, [], 201375902047161163675802674397184)], [(9, ![1, 0, 0, 2], (12533), 8535, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 2, -1), (1, 3, -1), (1, 4, -1), (1, 5, -1), (1, 6, -1), (1, 7, -1)], 5496825871369526196155982825914368), (9, ![0, 1, 1, 0], (7840), 2240, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 6, -3), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 11338502031775776122103496580268032), (9, ![0, 4, 4, 1], (27720), 9240, 840, 9, [(0, 1, 0), (0, 1, 1), (3, 2, -1), (1, 1, -1), (2, 3, -2), (1, 2, -1), (2, 5, -2), (3, 8, -7), (3, 10, -5)], 912590537819096261647760948723712)]⟩

theorem solution : CWBounds.UpperBound 31 10 15 14979 := by
  apply MomentCuts.proof 14979 data
  decide +kernel

#print axioms solution
