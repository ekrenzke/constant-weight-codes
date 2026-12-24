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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-109436376, -1109976155, -5887001504, -39396803221, -104337700480, -86618255579, -192638446338, -5067878429, -45785307083, 0, 0, 0, 0, -29219386], [-1900897148, -3242146345, 98876744446, -683878064963, 1062179751894, -1954455484216, 486613624394, -415939246506, -148565120932, 0, 0, 0, 0, -94788973], [673136638381, -9743614390235, -11475357937969, -12041007698704, -67588390108207, -17021408708037, 49477403013034, -14642293527927, -8255670608404, 0, 0, 0, 0, -5497388505], [-463892645879, 4353144950383, 4940627133547, 86765052204525, -19658849126502, -67153577346926, 16218672002245, 138194096146335, 12909416168423, 0, 0, 0, 0, 10648671287], [-4266674785921, 64858574641146, -154698080694097, 1022497711042493, -18380623152175, -244731726894859, -90332751382886, -759481843603419, 107514668015128, 0, 0, 0, 0, -5502966488], [102811371161298, -691032567939746, 254460973099952, 533817099902279, 369573316325547, 271664428811783, 217592935887650, 94514160972785, -2757657573815498, 0, 0, 0, 0, -83779750241], [41067232085136, -215058287772184, 5884365974109781, 330528481080240, -813775419112401, -125569767157972, 142307779038597, -653956351548941, 529765627171284, 0, 0, 0, 0, 290506825210], [-1214556493194823, 15075230889425420, 762469549323642, -348911855581044, -916423310004392, 258521375129349, 1252415378069322, -81890590492997, -3821453360531425, 0, 0, 0, 0, 925386263817], [-282414685680044928, -23817061289002880, 1491666209395494, 1107593429312443, 687782411551025, 774674277384601, 264406003138842, -127378643507492, -4023751648429655, 0, 0, 0, 0, 90392966027060], [32281412901122868, -4319785546194412, -6057177084366861, -6177930946586672, -6161365953542586, -6265049320203321, -6263017136253168, -6101971935430801, -4646986029667091, 0, 0, 0, 0, 99797697228847988736]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-5261036752, 25353597403, -21058292774, -159138853236, 433305341329, -723750551188, 508602001804, -223086323585, 29351967704], [4831018373, -34184961791, 340286883613, -881738227883, 1009677851596, -220685742430, -1116438586095, 680873099236, -332675455249], [73147825120, -484768499950, 450974008226, -1966239994869, -3739142322295, -2958640301694, -2599417641748, -2218526645887, 520778630341], [-149649593714, 1052630780268, -7941177414531, 12646518483521, 837282276330, -7730858239741, -6785950526958, 2189174299118, -6828823457246], [10172186085309, -59012416718732, -25388910760886, -68174528256845, -25441408809421, 41248459513196, 49979703748961, -54551147099983, -223019755349377], [1501875757093, -11692650936711, -22043632047312, 54743531415443, 177605460555582, 109715939657320, -128163598458468, -335927474851071, 42415834827346], [31086212699114, -196173903713838, 751480368601386, 354699764767190, 4790634044878, -97752033713690, 2785605074099, -33981447878015, -150340479078369], [-430501077036077, 2505464156879356, 582865233793444, -85020787184801, -174878151197584, 55182181366845, 2175224355354, -294811262865399, -620206747827940], [49563986474116104, 8471679338019000, 167114535325473, -25693081768449, 7200963852955, -43009617440923, -18326498671622, -89554072579189, 16862278071013]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[-225048841, -88776341, 4299867940, -18639209218, 42616952148, -60955865353, 45430941750, -18619747682, 2778169470], [3083528782, -7155532487, -51449548961, 180040481510, -170090054087, -42508969715, 150326518319, -74444775233, 6848971841], [198479549766, -557464308623, 652489075074, -571028899523, -343746944173, 361620647362, 96425116328, -970399996916, 284033641702], [2466720601, -13961550996, 237699324767, -575523879551, -1272485731235, -1495726651903, -953959675219, 268841722588, -125574569116], [6096938042548, -16009089838756, 8217770712779, -805622330343, -1966664279606, 1102727772008, 9295282427146, 16028390487226, -8357480203480], [-10738893968166, 27432830891425, -1682897764737, -31966394447259, -19804242234589, 12301108946976, 28825616601771, 18587742630076, 15035759531972], [18447804435714, -35052296980794, -122399109904675, -64997824165785, -14647117515776, 13772406908128, 8697946812929, -32797207118464, -81447637976340], [-41072753364240, 96296014663000, 98612153072857, 5804755406092, -7397549987900, 16399413413163, 15226875404155, -43379865650918, -180374066754578], [3513967371248810, 1391272985631920, 118281783999446, 16196324164942, -781632710951, -2281871081038, 9693469884901, -7157011467268, 10146680462153]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[-61767606, 52294789, 183147190, 1593218968, -6255385137, 7077011409, -1957486181, -1299285085, 688438831], [211059499, -852523539, 9544689706, -25514801421, 16083828135, 14643097439, -13612221376, -4907437295, 4240722683], [4946545440, 6228259883, -43576441724, 24833580889, 26731632570, 9396147417, -34442785582, 2260615076, 6727282817], [23823233668, -483736184, -38848766111, 14669564891, -8160472924, -91646582913, 17349555784, -436039512746, 72917017843], [-232201743963, -330299576667, 2134749880259, 1286624613923, -141132789868, -1094152606609, -2475542418782, -186927723378, -967609181257], [-434695572033, -468865548432, 2711550297434, 3951018086662, 4113250586872, 3463614346607, 3164131725095, -965616645272, -924874465280], [1477663739717, -1116151917334, -5887077413505, -4096407173998, -280875052314, 2418558762595, 482622207595, -3633212420631, -21635453047318], [-58571411913106, 110721872198569, 6607709890201, -2024242362594, 791819625952, -401871407572, -73737786032, -5625281374791, -10239275187264], [-159276109148542, -82578945663742, -29648103120017, -5677500436676, 965187435448, -201150309976, -3412446046323, -5707789344499, 3371560882645]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[-16149483, -69689815, 25656545, 391618962, 79323825, -1220635861, 923372794, 27512252, -129070878], [30253209, 74808684, 123325817, -1261074780, 1930064956, -709467190, -574795397, 325190990, 6964188], [1198380529, -7575335444, 10571012304, -2345417690, -2835681657, -453275514, -627118810, 3309197801, -2311889570], [761673572, 4047638024, 8899714392, -17839271107, -2395601949, 2812105747, 12554853766, -31022703859, 499569216], [5208379937, -36190384505, 42420776318, 88943446318, 103148862305, 73500038663, 52603996577, -22989938920, 36912067553], [66410786045, -19821306098, 129962866024, 469391608907, 94809974973, -286574801405, -634298060815, -530513152241, -429989469621], [-73970160150, 1283565932925, 453966701972, 1752387661, 285480799759, 686954015494, 666881106386, 572519386720, -2016469707949], [-175165129177, 2942947995720, 2423283475592, 646295458305, -358055751508, -640593632058, -663285154631, 437568748144, 2061798983100], [-17964955067265, -1599872154905, 1030690703836, 66026340182, 237612650448, -40445817602, -615581972387, -671322371073, -501605082721]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[1607317, 431739, -29577341, -27143300, 73221186, 130416391, -202432761, 15335427, 36755984], [6791123, -10531812, 29630417, 72425841, -280517762, 198460158, 6672688, -2645788, -30345339], [9013010, 251315795, 269319054, -813857698, -23803055, 223817527, 191727809, -120355124, -28211230], [-1012933, 33456207, -529959607, -13077097, 386177373, 449371682, 338150264, 543257134, -1164511197], [471622188, -70442737, -4235113466, -3816387967, -4539485595, -4222337291, -2835305281, 4699879685, 202274040], [2777224040, -34267979363, 58591673743, -2821736520, -1396923682, -15107849363, -22153928314, 22707627774, -29752728912], [12682103845, -171467579830, -73536869592, -57433063810, -11466832832, -912343176, -2829000237, -128801363688, -35889712547], [-20138976779, -167218807584, -3957952015, -29470431018, 49893382425, 98221819478, 130453249318, 179681659016, 173498355979], [2488177250360, 58444774042, 19315908665, 79976654086, 116718720506, 66607439376, 119280680092, 72788765268, 122829135946]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[261501, 725326, 2568212, 7561853, -35205387, 18283157, 5662046, -1040713], [377048, -3151640, -15666655, 34880038, 13141937, 28092311, -48609622, -2830513], [-240152, -5316427, -53673, -53142475, 16185590, 53902502, -2120592, -2144046], [1189109, 9967060, -185807762, 11898010, 7930041, 14734285, 76121044, 39902998], [-14247130, 4294564, -32603140, 67052050, 62421761, 35414907, 120484955, -427783049], [-17802673, -207022561, 206955667, 289067868, 232448838, 214799484, 330914641, 172954396], [-960639406, 2225452608, 332339809, 277241421, 363914069, 398829946, 255536074, 230553600], [308997061693, 116010343483, 22439747714, 18757352717, 26469533742, 24424310418, 22128047064, 4220273658]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, -86397, 149621, 1228525, 5318913, -2929426, -5423142], [0, -302777, -285650, -6634609, 4472069, 5727395, -213676], [0, -14882, 1188363, -8958114, 667454, -10674684, 4424494], [0, -7378019, 18873498, 15548940, 23253648, 1384402, 26219526], [0, -900677, -43766009, 7187438, 13256878, -3680261, 15425130], [0, 8076491320, 473856939, 365542332, 973622944, 145287495, 843644220]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 78203, 575828, 1859629, 619915], [0, 0, 200732, 3515986, -753953, -1029541], [0, 0, 766790, -1240572, 2268050, -5748116], [0, 0, -21858376, 834973, 1495981, -2505807]])
def B9 : ℕ × ℕ × List Vec := (0, 9, [[0, 0, 0, -393482, -965677], [0, 0, 0, -5085265, 2072079]])
def B10 : ℕ × ℕ × List Vec := (1, 0, [[0, 13911721324, -47882740346, -92653715829, 430748216222, -967949186752, 1038732706969, -396161986181, 145099791079], [0, -36257412595, 226222461589, -376817997384, 2374594669641, -3707297498338, -3374047093254, 1962044799949, -2432011871517], [0, 1248864888578, 1379244384397, -4137291273911, 29284679796665, 14734652289024, -446998346663, -2468737900997, 5511348652585], [0, -2177414660736, 8579066340190, -27672594091884, -7583810048427, -16269029044522, -40520010519544, -57549517864171, 32300255004165], [0, -30213850947130, 122483842291344, -356952046341314, -53569046679448, 9575891927602, 66042509579149, 178379373980359, 52533608860175], [0, -70834204202226, 114604649029800, -300160225114242, -27898001663494, 224164190165600, 136186889196577, -496944811533696, -900578894525547], [0, -610529045044779, 1662597956282334, 621465154700431, 43295480588029, -42861690167921, 62314389375489, -28519114009572, 65615116068008], [0, -4729030209682836, -1687183125938406, -151136469442133, 202708819344395, 63482929532738, -45316298050692, 80448277462743, 165903074032001]])
def B11 : ℕ × ℕ × List Vec := (1, 1, [[0, 3370110575, 8274058456, -89938039922, 226749857113, -262223314160, 174449448159, -496400550, -8309451236], [0, 40945079280, -253810888326, 507452480206, -135911103020, -91740002385, 308451083424, 71834923607, -70923027322], [0, -157074835253, 429532846517, -240506813808, -405024127809, 285872270666, 816667715232, -532207982075, 70427632412], [0, -270481424132, 1146835360945, -684720682922, 17265127903284, 22843277844855, 11280670682491, 17030241229662, -5483143883518], [0, -5820228156063, 32741853894165, 35411042009800, 25763804234940, 3477085146616, -11069129140346, -21369578927140, 9177986286038], [0, -17846545271962, 81432270371816, 9280023487120, -41594123885463, -36041480807133, -331093381797, 73868904256721, -35618394751351], [0, -6163890928313, 7972422708129, 3508236777569, -15926279139104, -6758144216089, 22107576955979, 76303565199938, 205706277422618], [0, -932082433073480, -203877910867965, 3466478396714, 37203116836348, -15273117034970, -42553355078393, 5175016090670, -15054699072381]])
def B12 : ℕ × ℕ × List Vec := (1, 2, [[0, 1403374470, -522588832, -6842976760, 2974383363, 15256029946, -18621543219, 5744635896, 369722252], [0, -2402413208, 18201634440, -40511540464, 32677591379, -8020363941, 9499714828, -11229355956, 6045257457], [0, 7767704707, -51582667957, -138251708724, -93838964172, 393090220150, 414042953570, 179198499646, -57084067108], [0, 199088345432, -741334726902, -229024310282, 262755191591, -378360661248, 479673066, 495940448681, -225398731045], [0, 1205409957874, -3657500548103, -2579254619421, -2699087706761, 568539502451, -272627761933, -4767956123823, 1122729892896], [0, 879520139018, -3373555409407, 5200626470902, 7394131599215, 3561255920712, 1314755104209, -3455837998877, 1628732424478], [0, -5266335594101, 1139445000525, -151654556075, 2605270030044, 2862620226685, -1837954897346, -11435412749100, -35178386206554], [0, -142829965346552, -40086895952855, -7625026860130, 1340338066085, 1214020182658, -4312895013635, 3005167490447, 19563116979109]])
def B13 : ℕ × ℕ × List Vec := (1, 3, [[0, 85795096, -7453107, -326495844, -268896341, 1521686069, -1145815372, -97725105, 251994472], [0, -181584890, -335374445, 2626850808, -3507056254, 778980164, 1083853652, -327508669, -189576048], [0, 4429668, -4315681376, 5677039619, 2730867976, -1713156626, -4489836769, 1416015181, 619250846], [0, -15696515523, -16538351087, -75129846832, -110729962249, -109548180281, -95981204868, 18138806130, 21479733186], [0, -112518671364, 172324533304, 4932984051, -45363640178, 108396611496, -18364867791, 845027769831, -408967498903], [0, 233126611209, -1952106530725, -807890192048, -161323268542, 456064081072, 1132545734024, 1101153810674, 1466738204573], [0, 3417071285494, 2878477798112, 1160585996798, -88437201599, -557016847588, -238234159942, 1460759757758, 3177915046206], [0, -6779366004082, 2484997053648, 1039580703410, 645287220755, 125013302848, 94978914208, 722082496781, 4374121123671]])
def B14 : ℕ × ℕ × List Vec := (1, 4, [[0, -3490531, -15644946, -40757292, 118685244, 59586516, -159954094, -1862398, 42863131], [0, 1537387, -91722472, 294932841, 38074398, -274540442, -109671724, 23405822, 115069198], [0, -1239737, 45896237, 163197619, -359830837, 241132622, -180994475, -70337258, 154486250], [0, 62535388, 930354791, -468615678, -280891590, -572384529, -327210067, 428653840, 270114358], [0, 555531116, -242625634, -574587389, 31922440, -265525041, 423037546, -966952076, 1227706273], [0, -1591034056, 3782020217, 2083094643, 1973905152, 635637130, 859569807, -2878668296, -35020583], [0, -42169653387, -18428962544, -31685676836, -31343749715, -41486870500, -39400322987, -65695728018, -45713713706], [0, -794283561651, -142393308568, -117801340475, -7068077955, 30702919994, 170376812249, 214698606529, 393350845761]])
def B15 : ℕ × ℕ × List Vec := (1, 5, [[0, 647656, -1138825, 3426265, 9062665, -25880768, 13210524, -825372, 3112066], [0, 1293273, 2662277, 7751301, -29473660, 690072, 19820676, -837115, -619102], [0, 802625, 3175227, -42313470, 12006333, 13780268, 32834628, -4513204, -13360826], [0, 9494802, -133806610, 65575832, 39894832, 49912398, 47910951, -10322387, -30347251], [0, 22919690, -166421024, -139365616, -93240322, -68492796, -50806476, 196592518, 57497710], [0, 52751693, 101722315, 85988143, 50500904, 8243197, 27643866, 234027690, -202213539], [0, -134173633, 174563253, 153785310, 228771046, 305002118, 290877272, 370436554, 656254405], [0, 153363541806, 9465607385, -783500345, 6501337946, 9084373918, -1230867702, -13464778284, 30679098503]])
def B16 : ℕ × ℕ × List Vec := (1, 6, [[0, -9608, 198711, 1094244, 2861530, -130664, -3101286, -86310], [0, 105666, 18165, -997525, 3621638, -2847329, 3112111, -58117], [0, 13424, 285542, 4729703, -2078476, -4353095, -48966, 59013], [0, -287628, 20009, -7588290, -2974799, -6762434, -5142755, 273219], [0, -836388, 35252214, -1346843, -565376, 1139874, 1141821, 2680587], [0, -17479224, 6296497, -1086707, -2341714, -916146, 431565, -89092771], [0, -169451604, -6477601, 2898997, 3773954, 801893, 3672230, 32662119]])
def B17 : ℕ × ℕ × List Vec := (1, 7, [[0, -6842, -19696, -42890, -808719, -159169, -197332], [0, -2238, -67651, 11238, -302404, 1039555, 405209], [0, 6530, -50862, -1128299, -52907, -274927, 688670], [0, 43571, 103010, -1431111, 373882, 892143, -1952621], [0, -88101, 8895735, -93688, -397675, 241751, 570303], [0, -46002392, -416839, -584300, 498267, 194958, -435756]])
def B18 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 416, 13917, 251408, 49475], [0, 0, -24219, 227497, -77803, 331565], [0, 0, -93832, 577863, 45443, -392681], [0, 0, -2837082, -409550, 12283, 76659]])
def B19 : ℕ × ℕ × List Vec := (1, 9, [[0, 0, 0, -10814, -245253], [0, 0, 0, -315941, 13931]])
def B20 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 11825096768, -64547629700, 136399976286, -151362526623, 75990850075, -24769861816, 4169360214], [0, 0, 71285353429, -238862625082, 278295395609, 171974721825, -282732462004, 264526655313, -36590888789], [0, 0, 4251847425956, -25994728637601, -30354415326553, -20209483101285, -2867074826459, 17730258834330, 2459369135797], [0, 0, 7913224858895, -18839954620061, 1708260845206, 37976396599184, 61765398305091, 23528092018735, 22720513282519], [0, 0, -15383845837128, 64238862329210, 7800952924744, -28094409495428, 16603889460681, 85928205383774, -29122630452361], [0, 0, -7624751703900, 50060252682820, 14911602761951, -32329692722229, -49566265444862, 27709651746360, 203133020075930], [0, 0, -601753862347246, -137877038443352, 18341016598905, 30912395137093, 6845864866034, 7741367982996, 15579166901605]])
def B21 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 7635124434, -20329654704, 1759039230, 39945387028, -36444349584, 6428947021, 2541679954], [0, 0, -22973029604, 78454129660, -122064233166, 55323142199, 13972341050, 53495442482, -23428492668], [0, 0, 47709011050, -427040179281, -567298706050, -405820989754, -265205696775, -198133939962, -89988894050], [0, 0, 119497238138, -1726758617763, -1749624904238, 3961324672341, 4321840177040, -5899851206539, 1676337736690], [0, 0, -556325248139, 9476889971942, 176983458827, -1330885538698, -8188165495776, -8825249593279, 3181213537864], [0, 0, -36605845142938, -4381524911618, 6837325074096, 4267724961319, -3888065059789, -9556803003007, -28463684470663], [0, 0, -44704351306437, -10395634053487, -4745526849441, -4464828886709, -2569367047464, 13730310119286, 53024053092262]])
def B22 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 101111975, -504675193, -223862920, 2299015900, -1785103405, -429285608, 564962498], [0, 0, -963643187, -1528629866, 5998799811, -2164053704, -2647998826, -444736249, 1285406415], [0, 0, -5774315014, 10706662184, -719746429, -1060587393, -7139775211, 7732013064, -2056018188], [0, 0, -33750581257, -24246998014, 26497318706, 41589861845, 40734641089, 52655279568, -5643837967], [0, 0, 342129093969, -1157422976941, -538558632707, -545568322502, -725442350115, 872542995991, -717620252776], [0, 0, -2299016676516, -809279084354, -1039288000055, -575611834115, -122513607976, -698705716585, 701062435127], [0, 0, -1820876963035, 111619151590, 1175875076084, 1067844175265, -168423851705, -3100351860373, -6341841208336]])
def B23 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -27871617, -80010781, 250774962, -17096883, -182770260, -14734546, 74443785], [0, 0, 41447048, -143450519, 177136567, -232225391, 311861520, -103805373, -43585266], [0, 0, -33100468, 446970730, 118153700, -776338114, -203456625, 878455428, -433954514], [0, 0, -899207400, 1797135741, 363311260, -393453983, 50616747, -1255926035, 156324676], [0, 0, -1841586836, 164786906, 1685334528, 2532424550, 1264077445, 1012646566, -2304151481], [0, 0, -7224921354, -6688401421, -5080195362, -4409721696, -5707693951, -5831196445, -8960289923], [0, 0, 402643536423, 108252144527, 88852065906, 65835012040, -105405733686, -171104745420, -309748075992]])
def B24 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 223142, 2506080, -22593576, 6974062, 18486425, -762296, -5519839], [0, 0, 882074, -6290202, 12144729, -23886759, 22706938, -132310, -6644499], [0, 0, -999313, -29498884, 15186524, 27064662, 7682272, -1509759, -15462076], [0, 0, 11248809, 73891745, 28481724, 12629862, -9266284, -35397228, -92765585], [0, 0, 24820556, -19335811, -28858340, -26440784, -38885013, 132750406, -71622581], [0, 0, -336341714, 52528656, 28487828, 15361050, 23285108, 76105063, -19471595], [0, 0, -136200624, -256124628, -227852595, -216347859, -229180452, -275205176, -192037997]])
def B25 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, -123674, -446492, -1886306, 34322, 2900673, 21075, 308704], [0, 0, 96258, 880946, 1097497, -4243278, 873699, -31841, 283282], [0, 0, 60118, -4269689, 4693970, 779737, 2479280, 237909, -868278], [0, 0, 254121, -7150407, -4201944, -3391899, -3674120, 170746, -1027150], [0, 0, -3041059, -621815, 159219, -60074, 379934, -27600807, -2823805], [0, 0, -34675944, 3926855, -1392021, -1932669, 1001084, 6437858, -26349359], [0, 0, -45712976, -10189017, 5245067, 783178, -6271833, -714512, 57892733]])
def B26 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, -5533, 49848, 244438, 200817, 405506, -778], [0, 0, 12142, 92114, 441308, 182246, -367436, -3234], [0, 0, -11552, 21823, 383663, -706265, 115638, -6160], [0, 0, -69940, 1586056, -274927, -96253, 17450, -9897], [0, 0, -4139616, -213564, -1311, 98465, -89810, -6050355], [0, 0, -6405460, -231585, 95470, 86445, -150869, 4394377]])
def B27 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 2069, -10865, -118495, -5750, -49316], [0, 0, 4613, 17757, -1586, 153369, -17788], [0, 0, -583, 201829, -114252, 2119, 229781], [0, 0, -31262, 350147, 81607, -69656, -266414], [0, 0, -1718396, -90208, -46329, 67593, 51219]])
def B28 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 824, 11573, -40149, 12601], [0, 0, 1209, -37287, 11000, 69215], [0, 0, 4682, 98163, 42828, 45993], [0, 0, -602721, 19103, -311, 20872]])
def B29 : ℕ × ℕ × List Vec := (2, 9, [[0, 0, 0, 8717, -20104], [0, 0, 0, -39940, -17317]])
def B30 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -18459802541, 67319944890, -80617832068, 25286978258, 25490357694, -17673837815], [0, 0, 0, -51350067386, -1088396783713, -1028504706151, -111556845113, -244170127036, 87587139316], [0, 0, 0, -543069190886, -595873947840, -8632572295, -4033725818682, 4108285656210, -1509144675195], [0, 0, 0, -2812461816474, -6886168763165, 3163965715740, 13448706017496, 10743146454010, -2987878841895], [0, 0, 0, -32742635859935, 892045602239, 2657616004459, -2983399866193, 1418921281601, 23251964877813], [0, 0, 0, -32807924942790, -3259909513758, 6907331354119, -1720553677347, -23259077441863, -45664841287564]])
def B31 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, -3894722822, 8352695614, -2487055202, -3245241456, 2083608873, -483370951], [0, 0, 0, 677774007, -2095611027, 18405542398, -18470353244, 3511514973, 2768136779], [0, 0, 0, -22830633951, -198922228321, -46528033575, 35103145952, 653920478364, -430939671892], [0, 0, 0, -493053635144, 611703572581, 1327256781633, 1344216875240, 365437688384, 264478018226], [0, 0, 0, -4194776275853, -1621179049582, 318294979852, -267752753177, -1801006483380, -1818504363921], [0, 0, 0, -2711063504808, -2164662500972, -1620962041605, -171386321064, 2640178152959, 5310175586084]])
def B32 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, 112124395, -192009043, -167820189, 336825563, -6445701, -81098604], [0, 0, 0, -12630174, 397794827, -506819951, 24796862, -100845027, 200502822], [0, 0, 0, -1365561933, 543206902, 785215930, 1146073795, -1233320654, 59039724], [0, 0, 0, 1582633107, 5809688058, -426322085, -498528576, -536741053, -12712585090], [0, 0, 0, 15266919898, 10146212714, 10077964130, 7156305963, 912799211, 5880333911], [0, 0, 0, -79782279603, 48943429320, 9606885126, 63133651029, 174785546113, 2257278525]])
def B33 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -119705, 1175135, 22035739, -34308342, 389906, 7931844], [0, 0, 0, 5428778, 23491298, -33202453, -16011308, 1599304, 19508701], [0, 0, 0, 113104721, -56514160, -25981436, -25917298, 28341362, -31235969], [0, 0, 0, 13104138, -98427742, -4438019, 23671283, -83728384, 133613109], [0, 0, 0, -117531915, -123897197, -55712258, -25935186, 201504316, 49273092], [0, 0, 0, -342873500, -325187229, -387429542, -364381408, -447641116, -434752957]])
def B34 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -520227, -1011104, -1594523, 3343057, 2814, 80289], [0, 0, 0, -436232, -3952381, 3541454, 425551, -47421, 15096], [0, 0, 0, 954192, -4631570, -4631821, -3506768, 463275, 1866664], [0, 0, 0, 12341484, 1943881, 3142900, 3672766, -3397882, 14056154], [0, 0, 0, 15494201, -3499978, -2229678, 705261, -16341943, -16756254], [0, 0, 0, -18524849, 1095894, -1087402, -3294612, -28405641, 10350823]])
def B35 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 1669, -82397, -150503, -467977, -8285, -14602], [0, 0, 0, -58593, -647558, -288520, 204851, 7951, 51412], [0, 0, 0, 83671, -353977, 679385, -158426, 2759, 80328], [0, 0, 0, -2632180, 42007, 333355, -124120, 265444, -146461], [0, 0, 0, 569646, -351789, 171451, 58630, 3530550, -3599235], [0, 0, 0, -182265, -482232, 349943, 187648, -4494204, -4370427]])
def B36 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, -7779, -41814, -53090, -73269, 184], [0, 0, 0, 31898, -84942, -60277, 88758, -2723], [0, 0, 0, 12540, -100132, 111254, -24803, -766], [0, 0, 0, -480768, -80791, 2336, 95315, -56461], [0, 0, 0, -151360, -47464, -4569, 50087, 1441127]])
def B37 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 5771, -3070, -19890, 18224], [0, 0, 0, -4228, 29864, -16181, -11292], [0, 0, 0, -3363, -26228, -25651, -31349], [0, 0, 0, -81585, -7174, -5170, 18986]])
def B38 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 1004, 6754, -3878], [0, 0, 0, -608, 5651, 9686], [0, 0, 0, -21988, 1855, -2464]])
def B39 : ℕ × ℕ × List Vec := (3, 9, [[0, 0, 0, -291, -3216], [0, 0, 0, -12021, 1087]])
def B40 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -1797261364, 5314945627, -5030497456, 1196762153, 305966002], [0, 0, 0, 0, -20945101362, -4770542887, -24303064780, -127170653002, 57679197909], [0, 0, 0, 0, -442886180623, -2962022088719, -2734233482634, 891924653434, 408633244836], [0, 0, 0, 0, -4092228690015, -202778364892, 1768702661016, 1524131396925, 2602847789173], [0, 0, 0, 0, -5054594319038, -830328583372, -1290984482, -2188254000577, -6729344158985]])
def B41 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 187154128, -579588144, 564988767, -83894917, -86460534], [0, 0, 0, 0, 1362506920, -2026789454, -2206902413, 3339065986, -1125412917], [0, 0, 0, 0, -3636416046, -15868485375, -17403035908, -18673241775, 2899426700], [0, 0, 0, 0, -723403998891, -170512930079, 73949639462, 196609729787, -130401846764], [0, 0, 0, 0, -79871259459, -232707736293, 48968908606, 376068779650, 1342150322906]])
def B42 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 31200871, 10566653, -67258699, 217602, 27922301], [0, 0, 0, 0, 81112572, -120414575, 12198007, 26547539, -15892622], [0, 0, 0, 0, -205020673, -123337359, -38384764, 193450665, 181800274], [0, 0, 0, 0, 299590, -93765313, 101394516, -304132803, 281756195], [0, 0, 0, 0, -904524336, -773745600, -892927097, -838960262, -840786970]])
def B43 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 2680462, 1872808, -7303282, 35345, -338642], [0, 0, 0, 0, 3184774, -11056043, -1933907, 806909, 5856373], [0, 0, 0, 0, -10767751, -10348521, -5876515, 431364, -15680962], [0, 0, 0, 0, 21297201, -3140158, 7738505, 3010084, -15369208], [0, 0, 0, 0, -4359906, 3475040, -583066, 47309138, 2220444]])
def B44 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -78322, -76857, -634813, -5343, -51334], [0, 0, 0, 0, -349741, -1077478, 167460, -22506, 78288], [0, 0, 0, 0, 1872588, -652028, -118627, -151439, -398113], [0, 0, 0, 0, 235287, -246317, 8148, 5785698, -693139], [0, 0, 0, 0, 383507221, -26042343, -193624231, 202472025, 1827214484]])
def B45 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -26624, -14542, -105687, -244, 4668], [0, 0, 0, 0, 19501, -161930, 16713, -439, -14865], [0, 0, 0, 0, 395854, 37440, -105128, -11846, -6398], [0, 0, 0, 0, -35186, 82554, -46713, 39280, -999126], [0, 0, 0, 0, -30235, 3677, 7752, -1045835, -40110]])
def B46 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 15033, -26606, 3879, 476], [0, 0, 0, 0, 18690, 6333, -29066, 519], [0, 0, 0, 0, -37895, -25800, -30003, -772], [0, 0, 0, 0, -6443, 1037, 654, 256072]])
def B47 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, -2863, -71, 4509], [0, 0, 0, 0, 1158, -6914, 627], [0, 0, 0, 0, -8132, -1833, -5191]])
def B48 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, -1250, -1404], [0, 0, 0, 0, -1999, 1780]])
def B49 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -1960798429, 3877120044, -2421139131, 549738713], [0, 0, 0, 0, 0, -52569977265, -49951897322, -34910247591, 11037619926], [0, 0, 0, 0, 0, 648032373055, -143832387210, -717196336977, 167141539429], [0, 0, 0, 0, 0, -67127035522, -73938095402, -754325064963, -3040138171879]])
def B50 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 111984944, -238396756, -10560509, 115008229], [0, 0, 0, 0, 0, 417078531, -102028423, 298023425, -590240216], [0, 0, 0, 0, 0, -499027863, -61809889, 1693865274, 513323355], [0, 0, 0, 0, 0, 115917255367, 89490634958, 14987697373, 74008334089]])
def B51 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, 4897301, -22421673, 279723, 7985198], [0, 0, 0, 0, 0, 38847370, 6219963, -7247883, -6106031], [0, 0, 0, 0, 0, -24375804, -15875685, -122942194, -25321100], [0, 0, 0, 0, 0, -72884414, -531293363, 383875214, -1460568421]])
def B52 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, -459629, -1822323, -44448, -152979], [0, 0, 0, 0, 0, 3774055, -899912, -48617, -605134], [0, 0, 0, 0, 0, 94859, -353167, 13344724, 44698], [0, 0, 0, 0, 0, 828531753, -733510410, -46276002, 6261868102]])
def B53 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 34476, 203657, 1210, 14965], [0, 0, 0, 0, 0, 540094, -88323, 50102, -46319], [0, 0, 0, 0, 0, 113738, -114102, -217630, 1308379], [0, 0, 0, 0, 0, -155787, -10456, 1976547, 341401]])
def B54 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 10923, -36322, 693, 2851], [0, 0, 0, 0, 0, 75891, 22416, -3956, -4211], [0, 0, 0, 0, 0, -11842, -6084, -306893, 42501], [0, 0, 0, 0, 0, -15779, -40839, -60237, -445199]])
def B55 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -3100, 6235, 61], [0, 0, 0, 0, 0, 10159, 5051, -10], [0, 0, 0, 0, 0, 358, -564, 75380]])
def B56 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -903, -1389], [0, 0, 0, 0, 0, -2166, 1408]])
def B57 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 33777582533, -250999353023], [0, 0, 0, 0, 0, 0, -275958547611, -37136400972]])
def B58 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -246859138, -82532429], [0, 0, 0, 0, 0, 0, -4044366085, 12096926460]])
def B59 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, -6459082, -21314], [0, 0, 0, 0, 0, 0, -282876, 85725119]])
def B60 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -928176, -10990], [0, 0, 0, 0, 0, 0, -84920, 7171756]])
def B61 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -444792, -25336], [0, 0, 0, 0, 0, 0, -51182, 898541]])
def B62 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -20420, 477], [0, 0, 0, 0, 0, 0, 3455, 147807]])
def B63 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, -2498, -11], [0, 0, 0, 0, 0, 0, -167, 38136]])
def data : Cert := ⟨⟨586599593036163444661394835539754782, [], [(1451065118193276487374380990464, ⟨7, (fun i => if i = 7 then 1 else 0), 8⟩)]⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63],
  [], (fun a => Int.ofNat ((19282499415368260708640932848226527757993956658406390063580002831326975452540820250942013188905758372199615016585487007102224671974681886090620894335609283949671186329489552573215614923834073134527579753880046249574778317179659283117480468094552350422607816387767634000313607170100976296968843201116247593920573636299561830078951435440715426831400038575611277469899549027041954367853937612873654441191080442111216330443880864406505832692993807387589080803027451904 >>> (110 * (a))) % 1298074214633706907132624082305024) - 649037107316853453566312041152512), [(0, ![0, 0, 1, 0], ![5, 8, 0, 0], 1567, [(1, false, 604), (1, false, 202), (1, false, 56), (1, false, 12)], 320004711771613773945293835862016), (0, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 320004711771201064075441603608576), (0, ![0, 1, 2, 1], ![0, 5, 8, 0], 1567, [(2, false, 604), (2, false, 202), (2, false, 56), (2, false, 12)], 320004711771201064075441603608576), (0, ![0, 1, 2, 2], ![0, 8, 5, 0], 1567, [(1, false, 604), (1, false, 202), (1, false, 56), (1, false, 12)], 320004711771201064075441603608576), (1, ![0, 0, 0, 1], ![6, 7, 0, 0], 10, [], 131899380844141203279042834333696), (7, ![0, 1, 2, 1], ![0, 13, 0, 0], 4, [], 73030853590738543560441540378624), (7, ![0, 1, 2, 2], ![0, 0, 13, 0], 4, [], 73030853590751522934567622148096), (7, ![0, 0, 1, 1], ![0, 13, 0, 0], 4, [], 73030853590751522934567622148096), (1, ![0, 1, 1, 2], ![1, 6, 6, 0], 63, [(2, false, 10)], 32037723352940933699845566234624), (5, ![0, 0, 0, 1], ![3, 10, 0, 0], 1, [], 27015621767947858157692432416768), (0, ![0, 1, 2, 3], ![0, 0, 8, 5], 3, [], 5366006883909833192727533060096), (1, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 24644076535482180174226653184000), (8, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 10427730539758096433870190673920), (2, ![0, 1, 1, 2], ![1, 4, 8, 0], 2, [], 4156919268303231460823332290560), (2, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 6299549217606626670798214004736), (6, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 4843134534227402578867955695616), (1, ![0, 1, 1, 0], ![8, 5, 0, 0], 4, [], 213225166835240263284280000512), (1, ![0, 1, 1, 2], ![1, 5, 7, 0], 4, [], 213225166835240263284280000512), (7, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 1523027163458749557080804294656), (3, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 1601635233960920536283525152768), (4, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 1453864293022459628191452495872), (5, ![0, 0, 1, 1], ![8, 5, 0, 0], 1567, [(0, false, 604), (0, false, 202), (0, false, 56), (0, false, 12)], 1196484415585018223178264084480), (1, ![0, 1, 2, 3], ![0, 0, 8, 5], 4, [], 346028436493990992820752613376), (7, ![0, 1, 1, 0], ![2, 11, 0, 0], 1, [], 476403601502671171422429118464)], [(1, ![1600, -773, -2081, 2340], 34716, 27089, 1, 0, [], 49227440542237346278525632512), (1, ![1598, -778, -2077, 2343], 34716, 27056, 1, 0, [], 44686706301770647523481878528), (7, ![4, 0, 0, 1], (17944), 13296, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (1, 2, -1), (1, 4, -1), (1, 4, -1), (3, 10, -5)], 11241082349969546471255572480), (1, ![1656, -747, -2098, 2321], 34710, 27029, 1, 0, [], 3078635931598565579996266496), (7, ![1, 2, 2, 0], (9800), 6160, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, 1), (1, 2, -1), (1, 3, -1), (1, 4, -1), (1, 4, -1), (1, 5, -1), (1, 6, -1)], 3608729234105671025751490560), (2, ![1, 0, 0, 3], (18480), 3360, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (3, 8, -9), (3, 10, -9), (1, 4, -3)], 3496270804316477340252110848), (2, ![1, 0, 0, 4], (25200), 3360, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 2, -1), (1, 2, -1), (1, 2, -1), (1, 2, -3), (2, 5, -6), (1, 3, -3)], 3496270804316477340252110848), (7, ![3, 3, 4, 0], (19320), 6720, 840, 9, [(0, 1, 0), (0, 1, 3), (0, 1, 3), (1, 2, 3), (1, 2, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (1, 3, -1)], 3764684679813977722257932288), (7, ![3, 4, 3, 0], (19320), 6720, 840, 9, [(0, 1, 0), (0, 1, 3), (0, 1, 3), (1, 2, 3), (1, 2, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (1, 3, -1)], 3764684679813977722257932288), (8, ![0, 1, 1, 0], (6300), 2100, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -3), (1, 10, -3), (1, 12, -3)], 6502748776602966537235595264), (7, ![0, 1, 1, 0], (6048), 4032, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 10, -1), (1, 8, -3), (1, 10, -3)], 568815374164669099757535232), (7, ![1, 3, 3, 0], (14996), 11044, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 1, 0), (3, 4, -3), (1, 2, -1), (3, 8, -3), (3, 8, -3), (3, 10, -3), (1, 4, -1)], 2619643913360064171212800), (7, ![1, 4, 4, 0], (20695), 15426, 840, 9, [(0, 1, 0), (0, 1, 1), (3, 2, -1), (1, 1, -1), (2, 3, -2), (1, 2, -1), (1, 2, -1), (2, 5, -2), (1, 3, -1)], 5871683778073089833697280), (7, ![2, 3, 3, 0], (15680), 6160, 840, 9, [(0, 1, 0), (0, 1, 2), (1, 2, 3), (1, 2, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (3, 10, -3), (1, 4, -1)], 54769954980535598407745536), (1, ![3, 0, 1, 3], (12680), 15300, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (3, 10, -3), (1, 4, -1), (3, 14, -3)], 49769027151385707788894208)]⟩

theorem solution : CWBounds.UpperBound 32 10 13 16460 := by
  apply MomentCuts.proof 16460 data
  decide +kernel

#print axioms solution
