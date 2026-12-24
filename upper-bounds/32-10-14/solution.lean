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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[11698, 269087267, 2709998396, 12909647997, 65097699324, 152739706109, 124053279005, 241701088695, 8161885544, 52869855340, 0, 0, 0, 0, 29681044], [15750679, -616606530, -29425537464, 168890519713, -789159927514, 963507171924, -1668647188336, 475628425943, -362980427158, -54659918668, 0, 0, 0, 0, -38040599], [82212736980, -431522911640, 5905430996544, 28926508986293, -28676732505946, 91546053861076, 51063032601830, -78355667815830, -19825187010805, 4930560389093, 0, 0, 0, 0, -7202394538], [95564977117, -260098637381, 2011922905509, 19539409696450, -169309074624801, -68138873491053, 71691760391860, 52784478022724, -64379995814656, 856979623909, 0, 0, 0, 0, 119043618881], [-30816488520876, 80326746762875, 304848636532661, -318141697766554, 679209507797004, -154045802032848, -81621982304985, -75722645787584, -1856962735450901, 494749170468220, 0, 0, 0, 0, -54306650180], [-1153263300055478, 1963200645636267, 35674337678300728, -30504626797993552, -7567206705543650, 5462622865802487, 1427516565816739, -493887108976729, 7112046809136077, -3044193338605052, 0, 0, 0, 0, 1009525937961392], [-644629541323229, 3950002329371144, 12700845837762840, 8758385505485050, -1373615973850029, -3235705005980219, -2819709047101964, -1199045775728853, 5907167997275697, 19507744051598760, 0, 0, 0, 0, -164764245299710080], [-3059568532219724, 10337545458037606, -9353539445411020, -15371643451984278, -35183561746855944, -15812579183815158, -22981461097714336, -26176933513242856, 60691709067576040, 257390155425879040, 0, 0, 0, 0, 32559711481899460], [3409722426393202, -3729071745149750, -224168416880439040, -246313745677197696, -38233538687428248, 49973321532054584, 26040469841339736, -14969349372115712, -17630085508045282, -15567794191807090, 0, 0, 0, 0, -33950702387087552], [502622110335905472, -1682535577220660736, 85507643062356384, -47753945571510416, 7552154814579088, -7057514366784338, -10750194071806828, -5905626693989769, -32415469796587424, 84174023296632512, 0, 0, 0, 0, -29143671835205764], [22455766850674421760, 6723938290302362624, 296423350727028608, -70009614955772080, -1315887389207592, 7437212335683119, -6478697393336725, -6528888660861032, -22675310437533564, -3693679188518413, 0, 0, 0, 0, 91241970857936976]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[45290301, 10209542901, -79377466733, -110082245785, 828518369866, -1669649505986, 867376847793, 630782784401, -554655258173, 266582436313], [-818785666, 24703873432, -321305701643, -244247071759, 189074710899, -3281539161119, -9603091173440, -487904711996, -5508003804949, -397994772552], [16659513533, -929108405215, 10076963675156, -27718468617884, 8249034006550, -12547770442159, -4986990634259, -33578259480570, 18507926426732, 21550217936397], [-15702793509639, 38330408453276, -45113128008570, -48593022349871, 64044431699601, -128800633848630, -169839512533809, 202380985786176, 375498785693051, -185705884879784], [7039691937929, -90931224150559, 985540197423164, -2432724471266772, -2030738838921705, 1266270466692772, -974933088153222, 4925453281906977, 108025554872954, 5276980977306705], [23838748053551, -151066016804550, 729002994919003, -3578545190089808, 10784102981638126, 6308243206857762, -826667403357318, 1877743269176425, -1924115893368878, -1018206136492325], [-1175933406007296, 1119058440792217, 11137539034878524, -40901558205593352, -19142089789700780, -858266678435830, 9621105823300796, 4298688635160642, -13962005886965222, -30024604739942348], [11592488598349116, -34419287912066320, 87575827775368448, 25601843659133612, 4322740437050602, -6478458391724527, -4067503574275185, 6892891590042305, 4755733332092507, -9226246103176384], [-164409787300660640, 326416506780084672, 138501873867606352, 44866041480407440, 9173754187342892, 1389576740888704, 1423834862697480, -4232112260500695, -11801651461981714, 8312406987921745], [3015984924460026368, 1447287688669409792, 167591972365316736, 4997335168222356, 1493924569033254, 1597989046648069, 39350000973361, -13173731346093, -4361133067027482, -7779978995083301]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[1359461, -1379905285, 6547650113, -730154628, -47736816986, 93097976164, -88092336234, 22322982833, 2769225705, -3572821323], [-13834169, 8848377096, -44373096759, 5950362997, 143736558768, -198627107117, -209328877674, 348655754937, -190839715585, 9635645430], [258682959, 80314761493, -376208372768, 853232122664, -1034460665613, -631456521954, -296980598574, -509585837516, -602048446810, 144554517155], [10930575336, 488985537615, -2171192527533, 1970384875842, -1776302613030, 6005902910394, 8165790288514, 4641187520736, -7607638442696, -2575795490318], [2460298499902, -3300413087318, 7922342019098, -17376235977117, 31769964799857, 12403439416508, -16133231633257, -42636886451667, -51225332100194, 9749396469575], [96523082718983, -476271417528823, 1604138311080181, -405317936570103, -904079694442240, 75253841444015, 741812668162418, 809731877473994, -310702900423548, 3775084509968576], [116228952125210, 84908520575882, -1236201659367186, 4583699750959830, 3049711488210645, 1571329546028332, -210182206511092, -176495184767131, 1099533343935017, 1893866566017382], [-242663291530832, 3083736959785576, -11793589976944052, -5567585320562704, -374320289659837, 895517800590222, 14479080173551, -363683638267518, 1062869649257722, 4864050399990179], [-32215265022641404, 23994119038452496, 6903701518255292, 1081202851921854, 979299608662737, 466744318323865, -124358156365029, -519008997788728, -950217869705895, 1316124792811412], [-130239756902859344, -163458899080686880, -38975305061871416, -3235666060567599, -634097830614716, 19676545507945, -128547059769696, -822312379550776, -521451514809227, -1071476416214656]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[15661, 368681124, -560594286, 1568856563, -290180874, -14361212888, 24620552819, -10287417908, -4940398440, 3382745027], [-87672, -6820172080, 5682542385, 28433815637, -37450523225, -2431501746, 1818166566, 47676470157, -60239782908, 18742095071], [-83879465, 47400827197, -89707959326, 20667259893, 467962124437, -420515320615, -228716944182, 110348399570, -233564972968, -115607953565], [-1181669256, -7611662569, 525384479, 30020186362, 452861722195, 262373489841, 640389939349, 893418472505, 365035063772, -271066739166], [5078964844390, 40349680536075, -49460519030735, -839217961594, 27545019656925, 86190551640689, 23772121578530, -41934631476660, -83264363339632, -66080653617150], [-7927088250467, 22056206638570, -80974459509312, 291308545072177, -119741088487880, -88510124069066, -27415054502277, -21434603906284, 114229291161078, -235785063820508], [-18184263585047, -91791017084512, 53356628050935, 426762689619958, 286527753344222, 187060701403211, -3563086279006, -129152724992037, 25173103040484, 309579809651293], [17639410634983, -569869732193888, 938135237755755, 9143870478563, 107987461143449, 62734225479190, 25779096820622, -172005840228086, -213878063217659, -534149390039953], [2279185889736621, 4432832964051407, 2845973541279728, 595298471600491, 24454322845403, -149789627356527, -78686975287540, 100538860945051, 187410151745101, 230753257878111], [-17236022240600820, 6278102209546087, 4011511679081282, 197464886757837, 15376690432462, 62465311184791, 10310444400333, 51938454124918, -248550804090112, -124528456201112]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[-6124, 1398445, -28496374, 35791047, -260628154, 975194762, -1314617758, 617781993, 34673754, -81983218], [-5266, 24635682, 96629879, 108649754, -1558984986, 1679982905, 812335795, -1569196815, 224070787, 197994505], [90090, -305234795, -1410147612, 6410969555, -5745877314, -2548038643, 1053291433, 3519767729, -2389122577, -136007576], [-486043, 1134879995, -8460418455, 709494544, 10202576447, 6585287167, -3098683123, -8205507554, -39421530770, 20350596308], [8378651, 10455849536, -23251628321, -4823059006, 13241657873, 27494821764, 32751991179, 29209919695, -3375208487, -15390637543], [40342315, -9620980681, 782331245, 84477673294, 58094671158, 25887655419, 3082424728, -12124183634, 41547023038, 36476657676], [-343754855995, -943565105418, 2495049759428, -696805911347, -336552957531, 495100221645, 1060568471689, 1755141647324, -559925571, 1990784996180], [28651892811949, 46562690457512, -84951958143973, -38325647212445, -31730953263206, -23436988232394, -7061380545298, 17841924477921, 59651234336251, 108585240413169], [419166177791850, 462956874133788, 270400805780660, 75645801327493, 20798435152552, 10797597567521, 6419686531206, 11193904963798, -56075510953245, -33085232862501], [-808652124145801, 647954144011418, 139352003639385, 59890702516693, -7766380565365, -32689951383412, -32241982815915, -12996444994810, 13024551444029, 49244176150595]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 419811, 11122145, -16488738, -99271730, 86588861, 286441935, -338023325, -19699109, 94798384], [0, -1689241, -1191963, -5095259, 147025745, -422333939, 292197571, 96566106, -93809039, -19083969], [0, 24515614, 409613550, 207453089, -1350095986, 89018599, 538601703, 748995575, 8982093, -462065022], [0, 186936406, -1345531402, 2951862928, -316201087, 64062262, -289513055, -20398902, -1989558021, 669454035], [0, -849464248, 4272370314, -2409900119, -3079225510, -3385637666, -3976118225, -1926658660, -4502757909, 3159885677], [0, -970872266, 3286156993, -2172995543, 3990963475, 5524429427, 2762864699, 2955169287, -6705816286, -830377614], [0, 6747162595, 11661147571, 8564317669, 4150743371, -3264663918, -4829208469, -13016586513, -2886851157, -25001165956], [0, -4426903319013, 14459317463231, 11195577910446, 4949106684118, 827330042823, 1492089542148, 1713090451059, 8107094067450, 7981988764724], [0, -83396459102771, -12050279295084, 2956218482675, -3376861311022, -3306316349664, -2654966017642, -8799859238031, -1777101015193, -21943708336643]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, -4118823, -23318081, -29006778, 97834998, 6588006, -54712293, 5746996], [0, 0, -2176773, 47142159, -173243157, -43006290, 142252710, 14225584, 19792250], [0, 0, -6502877, 194310641, -139285084, 24047372, -227427197, 7038514, -928128], [0, 0, 492590757, 211588813, 128712262, -388387590, 19067819, -855097215, 310461023], [0, 0, -179658699, 1185711225, 699268396, 451162496, 638559173, -12846458, -323146586], [0, 0, 414348420164, 206252520615, 267612419126, 476057226659, 67779186556, 795145587819, 1872502905974], [0, 0, -3046446534592, 49888335121, 197814528785, -664774693222, -96680436534, -968582734106, 1224164238981]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 209817, -1489700, -12343596, 6409273, 9541011], [0, 0, 0, -1926810, -25058401, 10414133, 16402056, -1415221], [0, 0, 0, -5413695, 45560609, 9657829, 61003928, -21252563], [0, 0, 0, -99867492, 19866222, 48853901, -6133615, 72622642], [0, 0, 0, 281422279686, 65222208817, 196652258078, 28488785738, 239274245986]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 452649, 6484469, 1191932], [0, 0, 0, 0, 3904276, 1263329, -8355582], [0, 0, 0, 0, -13059810, 1978362, -5803280]])
def B9 : ℕ × ℕ × List Vec := (0, 9, [[0, 0, 0, 0, 0, 4016545]])
def B10 : ℕ × ℕ × List Vec := (1, 0, [[0, -1183248042, -2914055322, 47433884168, -176695788508, 345731203411, -421215997232, 322535884462, -131547159665, 27100084173], [0, 78262531293, -428833991618, -298690266291, 1579882475194, -4200375004897, -445667424106, 4016421779687, -1802169098639, 890685672876], [0, 497547591723, -2058530619403, 4085458575823, 9478602677540, 10975821866292, 12873366895882, 9892864521450, 119616043389, -2644074064093], [0, 964514536915, -5400188484549, 13323783338343, -16084735831156, -1728710480480, 10731707065803, -2472604360863, -17970222909366, 2321344687118], [0, -462533179335658, 1448222193996725, -3115585178378206, -8557135123529169, -604519220024871, 4862150914211320, 5503376567111881, 7791661687183283, 5402157221785765], [0, 1157033412720303, -5294874597656251, 16914402744856298, -5682056770684837, -7880173431124348, -3894252148477510, 5304113749558574, 14260273193923446, -21075206332254364], [0, -3907244578323050, 21849528956217012, -37368320895919568, -16268265237888768, -74741467505660, 12097861448850510, 8399221159571408, -19615239683580836, -44674691950514760], [0, -29667665208051436, 130749270856828464, 61317407960119656, 10599778075649768, -6817732095740544, 560405348039145, 3676674204060205, -2688958491618847, 13427630672306292], [0, -1079501309245507584, -238444027361609088, -11554935810195406, 7280167207485744, 2547781001406225, -373417051290194, -3728555526005732, -3208909469544644, -14588630890066070]])
def B11 : ℕ × ℕ × List Vec := (1, 1, [[0, 57831900, -84295785, 97516468, 45972542492, -197697173744, 199765793598, -108351351265, -29484179636, 20457334513], [0, -101497580619, 257535508055, 229763894769, -1181986979326, 578867705273, 430890487893, -673682314471, -188014154826, 203820133385], [0, -1054735583504, 1985729623960, -25080064238, -5156924329746, -4342088922031, 917750139490, 6725229825520, 6576411584548, 5775033948600], [0, 93899932891463, -229048895542812, 88273365264367, 602043563457943, 1245867904574614, 1577409643305830, 518491348339147, 1041867507419013, -470290904556193], [0, -124174222590807, 480360148455705, -841342764470604, 218930673038507, -147407190938315, -842750794738400, -1885157295814203, 2282072781222440, -376323785914255], [0, -972116396614298, 2809348257936326, -3583927669804890, 1245372542083853, 1199801656007955, 619318027810994, 200247000190085, -1285645311455625, 1987515053197025], [0, 767987116757964, -2262408688343516, 2393586995879448, 2498615850323756, 1568234313062018, -595326159095659, -1881689920452540, 488514857641978, 6068476081744408], [0, -4778820483255635, 10962045346999614, 10374888407734102, 4190226756387588, -75474643259504, -848592391012861, 23517183688121, 356974291131897, -1211050054226897], [0, 103740926117952720, 41221405081656216, 4502331062940093, -326611070021802, -921086314139086, 24556330431639, 1788106551441739, 311453992246589, 1367548462820077]])
def B12 : ℕ × ℕ × List Vec := (1, 2, [[0, 56891120, -1783843004, 9835935566, -21160174041, 21517090409, -18736451754, 11262002316, -1953394219, -622554683], [0, -4673042093, -6322192412, 61833467819, -59117357391, -37082969971, 69360345770, 15910390663, -28755592375, 12858300740], [0, 9873967004, 21315710860, -31489894994, -37337432426, 224805149506, 171886765173, -173786090091, 43599696352, 27515251979], [0, 501070217884, -817291453106, -1448915816590, 6469108822833, 5680940242320, 4614779655407, 8774894544021, -7686706394692, -67024093654], [0, -888909648162, -12555008658225, 37482026290495, 25363617299190, -12340648092506, -114778558263339, -198697521303681, -290258289818277, 110163545379126], [0, -105705946399979, -137403396660778, 873797320558852, 569591185306973, 162118054629267, -82639392272353, -120018681140121, 256047095774548, -54735544248019], [0, 57541004469672, -364677261314181, 5556599015354, -116341147686604, -12847731587686, 56056614668601, -312539172395733, -375865194160478, -1513277521487707], [0, -1991332888351457, 4335662933894697, 457632467890045, 88352061308219, 76077182729591, -69388405616752, 57176006242996, -514033213820082, -1013010967230481], [0, -6814096403440405, -2893629171976574, -1137443091838365, -249976645789678, 194438445902510, 137048493862710, -4946099007101, 84027180084566, 436840166053095]])
def B13 : ℕ × ℕ × List Vec := (1, 3, [[0, -8929229, -98712566, -31180251, 489834755, 336589623, -1875882651, 1391284665, -24078933, -168125361], [0, -91398368, -67803622, 107881506, 2464703682, -4271471544, 1148057420, 1730761679, -1166996015, 334102756], [0, 81759584, 3576364623, -9489133290, 5642389468, 2776619920, -1143518797, -3682919864, -4609092050, 4595561586], [0, -2243187314, 10708280327, -10577042129, 5011821061, -6121233079, -1328932715, -2624811896, 22920051005, -12035219114], [0, 7331922843, -30010002752, 38599222928, 53588605924, -3413499228, -30817491618, -62759430913, 2302979498, -16462200991], [0, 17881144863, -98109843842, -14308234176, 86186095473, 80249844099, 83426736964, 61389005378, 75118726960, 37480294559], [0, -8168842805796, 33051133418493, 19764701404456, 22899796289788, 26739659301441, 20933929383908, 11768387307509, -21092318767781, -35550964490912], [0, -38317326335124, 131054009565131, 121783550230013, 35267384486678, 11243641673042, -13652911581068, 792563502302, 77961579848975, 175491777731883], [0, -1331114579447644, -293202666465227, -78114268093108, 1680541082091, 14888672426910, -14441817591520, -55858664387986, -35090013659472, -4047103495432]])
def B14 : ℕ × ℕ × List Vec := (1, 4, [[0, 984411, 1753939, -40875165, -76366872, 241642668, 78607719, -293320278, 9996256, 69974354], [0, 8793572, -15121882, 11699270, 127670826, -361901722, 421082813, -221410001, 4173442, -5563844], [0, 8381598, 141490094, 313270748, -860293342, -46062900, 321459031, 200686004, -6381339, -119453324], [0, -1051413, -270019345, 356693306, 28046959, -43438303, -292870139, -377059952, 1515211202, -1072263986], [0, 217359557, -4421494949, 4945427737, 1065428790, 1029153107, 317499228, 64370703, -1360323362, 712887994], [0, -136670329, 6199570929, 2666471506, 6816196457, 8578659789, 9141004566, 7102793755, 2931222383, -1695573164], [0, -484352111862, -8702004893671, -8062847913428, -1377900427032, 2564101738737, 4098738958600, 3069750163413, -2410562833287, -6235554960123], [0, 658080681338, 9283788518498, 5969590878166, 3408272777113, 995729702939, -4057570034282, -7472205667851, -17140464979645, -20789149553895], [0, -251440329305351, 1037458007478, 11432231804195, 666661901141, -2906407182485, -346000050828, -5061019417939, -3644220882710, 648028995055]])
def B15 : ℕ × ℕ × List Vec := (1, 5, [[0, -115652, 835171, 242216, 7038355, 16056460, -48671277, 21258519, -508489, 4394640], [0, 176618, 2016579, 9587743, 10106701, -50915708, -74911, 36177256, -1528131, -7075115], [0, 926729, -2125132, -13958178, 82732254, -31950529, -24092478, -60754993, 17220791, 14490932], [0, -354148, -6632108, 218846906, -81297273, -44055935, -59162954, -85450934, 62691173, 45731333], [0, 15020305, 48021500, -68689126, -116787270, -124194143, -76827608, -98887347, -362562774, 221387626], [0, 9290426, 67201429, -307803551, -292004282, -185541811, -139008034, -81549200, 301225190, 39813414], [0, -34689338, 935698863, 85475166, 182435879, 159743030, 248754608, 230029208, 251085005, 612031533], [0, -347425557169, 2060453825132, 177668784700, -177558228073, -148475530878, -582946063525, -795663806203, -714894726391, -2273666886896], [0, -47254455391777, -3891521159992, -1059129045362, -370178233675, -815989485592, 191813517404, 369036770487, 110281186922, 3480513700931]])
def B16 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, -122969, -326954, 3685848, 3535779, 2929350, -8599943, -258273], [0, 0, -150628, 112946, -3313053, 9392198, -4255024, 1003873, -459887], [0, 0, 256097, 300673, 8646686, -1181052, -9359703, 11020, 201372], [0, 0, 766842, -9175853, 22812757, 14234202, 18975880, 22508692, -2583843], [0, 0, -3488229, 57959806, 7546830, 4772840, 8071373, 5892528, -3332041], [0, 0, -19582815, 3337261, 3448038, 7984496, 4186937, 2941953, 113142855], [0, 0, -400163052, -26973913, 4755386, -11472325, -7425473, 3570140, -67618140]])
def B17 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 100830, 357770, 1838185, 25058, -586164], [0, 0, 0, -31175, -357677, 460272, 1862163, 1299325], [0, 0, 0, 121877, -1871192, 891294, -1695093, 1601463], [0, 0, 0, 357403, 3211464, 152037, -1124470, 2450332], [0, 0, 0, -26492027, 1412525, 1597277, -1440906, 1252462]])
def B18 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 112729, 569414, 319597], [0, 0, 0, 0, 381179, 534148, -1086119], [0, 0, 0, 0, -3582019, 1108701, -711875]])
def B19 : ℕ × ℕ × List Vec := (1, 9, [[0, 0, 0, 0, 0, 723891]])
def B20 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -200458044, -1155341853, 16374670229, -53775356487, 84271342993, -69759875051, 29756129348, -4723140389], [0, 0, -19608063464, -14403159079, 265400449785, -432558639422, 45609340320, 311515260074, -316692037869, 66942017674], [0, 0, -158709735142, 617958381304, -761662264561, 287901515875, 920010912411, 542826853427, -332022605326, 242889350326], [0, 0, -67205049092, 718256831354, -4570032077125, -3558189856777, -2328354657956, -1546708300256, -1115984384542, -1234130690473], [0, 0, -205919676645120, 538010131367427, 686290665427096, 1115952769661787, -9754964625006, -1957738979800156, -2950252561260421, -294680258410947], [0, 0, -410069290720603, 1157556571471152, 870666221610082, 392910723323732, 915595416027077, 1626598661106275, 275129390923167, -7675675314432289], [0, 0, -2404603419473406, 7690876202730981, 2490963079991538, -866008609313588, -2296869113688720, -772573942268010, 2225762168790825, 1168615568278891], [0, 0, -61792864059481744, -18687085403136556, -2715765845642678, 798368106203049, -53011540006990, -467631762947348, 871761546094359, 141723051721624]])
def B21 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 9863403940, -26704679307, 4296685498, 26826279362, 7890280277, -66067112900, 58561353808, -13933698747], [0, 0, -4629443859, 36345471519, -91744361895, 50783899223, 55025211441, -42251569487, -47588166153, 28037514404], [0, 0, 18030103960, -582714515800, -708459808924, -969944039279, 1126701341257, 504590269378, 581504015746, -266845642621], [0, 0, -4688705413402, 28493897870432, 37125899643379, -18331962711685, 35966418680945, -20010064882261, -6878490417821, 4560999283199], [0, 0, -1034162342715, 23066651172113, 88369937186454, 244591400130140, 141839264116729, 191993522400617, 81353070075664, -34891889590257], [0, 0, 148709122398420, -880491763614390, 306675738526227, 139543685824902, 269127387010041, -114940239288174, -653782608758717, 105644672132593], [0, 0, -100660993635716, 253394323665630, -127192979828099, 83526972181912, 12894388260406, -232211005709719, -782605608865155, -2616150821215100], [0, 0, -6723435021962436, -1142926221288574, 100066967459746, 296332297648708, -80281731737200, -308189542991698, 162428723025230, 130960625194430]])
def B22 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -96314602, -81627372, 513219560, 577877622, -2340534156, 1476107457, 250910829, -350198231], [0, 0, -361726510, -828317500, 5220350572, -5961796396, 903699484, 1793361882, -14588029, -385937781], [0, 0, 2863879602, -14322522635, 13134491339, 9214955852, -1274791795, -13126946973, 12186221047, -1074147792], [0, 0, 9271631331, -47291464452, -15279968634, -35343815404, -60088171188, -60620511250, -85012242435, 12925370187], [0, 0, -4431815876198, 6753030005135, 49032852346506, 49898878950756, 24316675583058, 16286276102949, -60019440473676, 16968781171813], [0, 0, -13891128067346, 115400635699066, 44708419038940, -3549066308931, -38876965628200, -75533805027008, 6430543529366, -17353819609826], [0, 0, -13478471133662, 23957368065454, 8172646041488, -19581704177513, -38873788656096, 2706681694124, 62039131677097, 293457230332410], [0, 0, -666313125151617, -100345197047544, -30575550973988, 15751178236373, 3470153097694, -45685897086128, 8951365539297, -21520468568943]])
def B23 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 164103, -30876159, -140833340, 327406827, 47516512, -249493677, -15034313, 72947313], [0, 0, 18952851, -218444456, 403806681, -283017489, 338913521, -438895920, -47834334, 225622629], [0, 0, -118356787, -49799412, 652110670, 204081129, -917967016, -330273935, 591511514, -87549789], [0, 0, -551260039, -963290811, 1131578680, 1011397542, -171035192, 850543640, -1588477749, -68215365], [0, 0, -177221929, -2935260690, -185787404, 676950856, 1619846333, 1105882897, 2616854203, -1372496601], [0, 0, -1717064413, 5459436436, 3665188438, 2650755676, 4082985629, 839499113, 1677455439, -1949169774], [0, 0, -18160899260107, -962929058674, -4979288542407, -5470789006789, -844699450022, -7617284893426, -3630216501767, -11675995757189], [0, 0, -25009882673374, 483649558030, -3599382772205, -26087376805, 436554039769, 10330677365778, 9978618585147, 30534124491230]])
def B24 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 1170680, 3590278, 4743514, -28206865, -4353737, 34257782, -951891, -9269498], [0, 0, 1638009, -5194007, 7257986, 30973199, -53850182, 18584939, -162400, 1653169], [0, 0, 959232, 198016, 48010489, -32425416, -20267827, -26533062, 2056790, 34684809], [0, 0, -521367, -110128686, 114135017, 57117715, 73487137, 44004337, -61486333, -23694698], [0, 0, 18288442, -7035619, -83203602, -3020667, 11703473, 51570214, -158486943, 167567408], [0, 0, -36455070, 224767219, 87233928, 27220016, -18878401, -57850736, -226051861, -137457924], [0, 0, 173588085, 819872407, 418871477, 527028877, 474456138, 503589822, 518404980, 535155675], [0, 0, 6740954529881, -22589442707, 17723737385, -163198966740, -130592096411, -636909630103, -399221547756, -903255788593]])
def B25 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, -33898, 165013, 366097, 2967110, 1017426, -4566236, -25431, -387133], [0, 0, -69004, -40174, -1615454, -2901528, 5627101, -727652, 135073, -414597], [0, 0, 70291, -564446, -7465407, 5522306, 1078020, 3262777, -56512, -629404], [0, 0, 1704891, -5044307, 15710427, 11741907, 12278308, 11323057, -5939156, 1654338], [0, 0, -137635, -21644640, 2097266, 2133943, 1608903, -106592, 34668804, 12332844], [0, 0, 4465941, 40080236, 7868675, 7196407, 5905914, 8893896, 28122622, -11940000], [0, 0, 6115504, -21610387, 4503557, -2552803, -4102128, 1595692, 6199937, -55062672], [0, 0, 362130442, -6307639, -19839905, -14723768, -8069204, -19198894, -14372425, 40181753]])
def B26 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 3805, -14463, -53223, 462379, 190205, 794943, 4313], [0, 0, 4910, 48541, 180750, 874023, 112943, -522379, -11046], [0, 0, 3864, 17572, -167008, 258499, -1180486, 121236, -3622], [0, 0, -22366, 70046, 2078093, -198367, -302675, 328422, -19703], [0, 0, -45177, -11898228, 456945, 372537, -194382, -352107, -687177], [0, 0, -2012, -735187, 167687, 106913, -63361, -119572, 12978289], [0, 0, 65583116, -238693, 667256, -489470, 10454, 8650, -7811]])
def B27 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 119, 9613, 213157, 41580, 67481], [0, 0, 0, 4368, -65230, 61434, -272603, -16801], [0, 0, 0, 11891, -368136, -118212, 36794, 403155], [0, 0, 0, -154713, 578574, -146938, -205380, 508541], [0, 0, 0, -3541947, -546692, 119882, 123941, -370894]])
def B28 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, -10964, 111674, 9696], [0, 0, 0, 0, -43794, 9127, -154643], [0, 0, 0, 0, -270586, -33050, 74678]])
def B29 : ℕ × ℕ × List Vec := (2, 9, [[0, 0, 0, 0, 0, 143440]])
def B30 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 1096965752, -10631235707, 32051854104, -39443780284, 17831183761, 1653551792, -3446779916], [0, 0, 0, 35605559154, -98872866872, 85581218833, 59223058733, -85929327109, 22920427360, 850865764], [0, 0, 0, -257260075833, 911369806528, 1178512346428, 1037653971638, 739218342287, 19939504763, 25364805072], [0, 0, 0, 87946348328634, -336783231052400, -120444864589424, 171436377021781, 399221211901874, -86294994900886, 8764579188481], [0, 0, 0, -14962342902452, -12702571825655, -130142862602692, 27302031958193, 159436324424666, 988588741145801, -189151460122425], [0, 0, 0, -277608667287071, -63661407395354, -13112710171589, 137940390414980, -99520547643156, -437904596107747, -2317401225383702], [0, 0, 0, -4248927488628026, -1260725369946066, 32660295226351, 124796346424296, -171857765416569, 52960429855879, 548241966060420]])
def B31 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 895188955, -5722185034, 8456990838, -1102068753, -3122131977, -1137002971, 1426280724], [0, 0, 0, -1973647147, 2759198280, 3952671262, -10188704002, 8581658018, -488114744, -604962068], [0, 0, 0, 3159951416, -4919641308, -3515081869, 3173847972, 7352100189, -14053661163, 6464460198], [0, 0, 0, 150102894953, 273147636810, 95868851117, -19291903639, -126859106758, -145102192334, 24928730976], [0, 0, 0, -9577243387278, -19517025699285, -43200844428226, -62243365804869, -50571507433223, -21313139246189, 8078398473607], [0, 0, 0, 221822017759987, -45206617288959, -40720084874049, -49096206535841, 34438436951007, 100480840366588, 38405552799325], [0, 0, 0, -116350826725990, 87011991503093, 10436958573207, 5162926329044, -14308326878124, 138285162504837, 443136805019237]])
def B32 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -21498323, -85007062, 147513599, 250922297, -422723815, 51522048, 64238727], [0, 0, 0, -41373949, -126143030, 523001446, -357341943, 3556839, -122315638, 135560423], [0, 0, 0, -1296003208, 2169991765, 523975369, -480577640, -534866263, 729147010, -992718510], [0, 0, 0, 4505505413, 2420387002, -2314724687, -4023836620, -3575444834, 100186181, 2134958526], [0, 0, 0, -3377734805, 2689810316, -2394885299, 742663999, -2795508839, -15320349245, -1080780412], [0, 0, 0, 5505823067602, 5698382834341, 4427824132955, 5197713795628, 3369156754357, -1425479032856, 2226827791599], [0, 0, 0, -21154682243384, 7482085064840, -7739347756463, 2109946449760, 4523444005922, 3702629886989, 39148763572115]])
def B33 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, 2664328, 3472460, -40108440, 22355340, 30040569, -2198044, -16876666], [0, 0, 0, -3322128, 14535597, -18103371, 38737603, -47414219, 443997, 12347655], [0, 0, 0, -5038403, -54207169, 44590505, 58685998, 8458990, -14095835, -23290753], [0, 0, 0, 36440014, -33510171, -27570461, -1993918, 31747001, -198788109, 144139960], [0, 0, 0, -331050569, 197256204, 54641256, -48959499, -44498898, -288015694, -248084909], [0, 0, 0, 434838343, 601492230, 383621305, 246215424, 200996091, -64789876, -26934505], [0, 0, 0, 2088980586339, -620987806693, -497608412679, -802615964174, -1294709391377, -986859004464, -1854615676257]])
def B34 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -123400, -570158, -2838960, -1463256, 4793450, 3747, -35420], [0, 0, 0, 209601, 809196, 3607398, -5630024, 520321, 138412, 122047], [0, 0, 0, 57210, -6984313, 5379463, 2672796, 3153452, -276891, -2628135], [0, 0, 0, 530065, 13937080, 6640990, 6719513, 7607550, -4469184, -7000491], [0, 0, 0, -1606828, -2294839, 3519969, 1864677, 2517937, -28160760, 21153039], [0, 0, 0, 3872136, -6449129, -12514272, -11205012, -11708423, -26377258, -31057325], [0, 0, 0, -79051594, 886329, 915493, -2631827, -2244598, -1399257, -7424735]])
def B35 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 20272, 29478, 168327, -192896, -717067, -9070, -50906], [0, 0, 0, -10677, -125595, -738428, -550998, -33718, 3406, 43540], [0, 0, 0, -381, 33269, 575114, -803526, 355655, -6947, -42979], [0, 0, 0, 71757, -2039081, 261850, 98472, -33338, 131700, -213352], [0, 0, 0, -23061, 534413, -76421, -47453, -7453, 6992542, -913432], [0, 0, 0, -6141469, 385266, -494333, 129339, 194483, -957466, -6916123], [0, 0, 0, -12757524, -1332276, 1222895, -161045, -880060, 1499080, 10931680]])
def B36 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, -942, 14335, 71319, 62139, 90792, -46], [0, 0, 0, -5426, -5743, -45779, -131050, 126501, -2372], [0, 0, 0, -4817, 4456, 165695, -110951, -54975, 389], [0, 0, 0, 27755, -572688, 48691, 34259, 29034, 38915], [0, 0, 0, -327218, 106389, -22168, -11023, 5702, 1832215], [0, 0, 0, -2334587, -140026, -22589, 80074, -39379, -408476]])
def B37 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, -954, -224, 27339, -26842, 19100], [0, 0, 0, 85, 4699, -34891, -37186, -2257], [0, 0, 0, 2521, 44612, -20552, 21285, 59981], [0, 0, 0, 484, -122451, -37219, 15022, 72972], [0, 0, 0, -777972, 11651, -18842, 16660, 11667]])
def B38 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 2746, -13223, 7077], [0, 0, 0, 0, -11038, 8433, 20040], [0, 0, 0, 0, -44636, -18307, -16882]])
def B39 : ℕ × ℕ × List Vec := (3, 9, [[0, 0, 0, 0, 0, 9918]])
def B40 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -1003718150, 3688648406, -5686406184, 3345079208, -87762411, -519021649], [0, 0, 0, 0, 33302404225, -77759024696, 27740422652, 146536264063, -55849396087, 32911241703], [0, 0, 0, 0, -51816181283, 197691828457, 195516673747, 96973944397, 34915084452, -17805500244], [0, 0, 0, 0, 19647261486997, -57417616585835, -4691563015383, 54980635400188, 190817488115274, -72574241469543], [0, 0, 0, 0, -155334285446247, -11492370391524, -22318286842143, 2184891973705, 181242589164076, 446674474830814], [0, 0, 0, 0, -512098117867811, -168608756824538, 15874132198046, 33475517755236, -66190284605603, -154937145049817]])
def B41 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 286691418, -402516450, -605298565, 934690563, 4574076, -217152580], [0, 0, 0, 0, 385292386, -1451736438, 1099404104, -18871878, -80253028, 52192065], [0, 0, 0, 0, 1300014822, -10454529759, -14877632746, -15048114791, -6437941375, -2341880835], [0, 0, 0, 0, 1654865847554, -4264565720865, -3943454005291, -5678999713567, 30634940141412, -2717076441132], [0, 0, 0, 0, -50198226829000, -19729311349359, -10025938110196, 10546958626863, 4508847584150, 43736178531598], [0, 0, 0, 0, -50501093762985, -8821533686402, 8826200948754, 3358701594093, -2108106434916, -60511371707500]])
def B42 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 11529472, -29669538, -29043906, 74110166, 893204, -23824409], [0, 0, 0, 0, 28755995, 57121087, -100358288, -9538456, 3855161, 35599152], [0, 0, 0, 0, -162100555, 80600248, 43831188, 134921271, -179127063, 180726672], [0, 0, 0, 0, 314559470, -119694389, 56036272, -35962498, -238736169, 112155680], [0, 0, 0, 0, -112234466, -531535565, -110858898, -58369139, 371579409, 575138532], [0, 0, 0, 0, -3514778728, -3751356676, -3866946114, -3200528030, -4318722630, -2432818833]])
def B43 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -766916, -1467468, -3820093, 6676236, -59941, 315788], [0, 0, 0, 0, 2025986, 5882977, -7683013, -2968088, 305517, 2124788], [0, 0, 0, 0, 6285855, -17444159, -6012790, -7006982, 3510465, 10270365], [0, 0, 0, 0, 12746778, -6363984, -7378661, -2929519, 1905527, -25580539], [0, 0, 0, 0, -25117751, -1342432, -5856721, -5864140, 37195912, -7050496], [0, 0, 0, 0, -40803502, -14645040, -19386708, -18774018, -36303304, -11651144]])
def B44 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 46275, -83392, -63292, -812499, -14299, -45056], [0, 0, 0, 0, -110915, -550159, -955086, 123106, -7384, 28354], [0, 0, 0, 0, 1880, -1082246, 633059, 56097, 26388, 95769], [0, 0, 0, 0, 4537444, -83415, -399511, 217006, -465581, 1610316], [0, 0, 0, 0, 588984, 84887, -174025, -96878, 6800810, 280955], [0, 0, 0, 0, 68690041976, -17324826262, -1698781461, 16666799700, 2573768660, -196371132547]])
def B45 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -7173, -42899, -51740, -112044, -1226, 1988], [0, 0, 0, 0, -19141, 75115, -170411, 50809, 975, -19068], [0, 0, 0, 0, 14367, -181671, -54069, 93657, -362, 2669], [0, 0, 0, 0, -699700, -50940, 57286, 39037, 46947, 96176], [0, 0, 0, 0, -54973, 17322, -14180, 21931, -1297755, 242265], [0, 0, 0, 0, -206695, -96258, 135061, -35693, -272342, -1487758]])
def B46 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 3806, -12448, -36148, -3524, 233], [0, 0, 0, 0, 11913, -10784, 1259, 37996, -699], [0, 0, 0, 0, -1008, 44826, -16864, 13613, 825], [0, 0, 0, 0, -142256, -19508, -12154, 39277, -10388], [0, 0, 0, 0, -20516, -8843, 2055, 9978, 332872]])
def B47 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, -795, 2756, 3920, -6280], [0, 0, 0, 0, -959, -6118, 6723, 1633], [0, 0, 0, 0, 653, 11012, 7782, 9607], [0, 0, 0, 0, -28223, 1717, -3050, 2422]])
def B48 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 280, 2376, -1389], [0, 0, 0, 0, 121, 1695, 2923], [0, 0, 0, 0, -13081, 1389, -262]])
def B49 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -438525920, 1079025200, -857999558, 142283118, 76448442], [0, 0, 0, 0, 0, 6131956861, -6190221221, -9644941622, 10543763367, -5325529855], [0, 0, 0, 0, 0, -4357082719661, -8989550774603, -10476782827802, -10440207051589, 3736482817157], [0, 0, 0, 0, 0, -55279832402247, -18843360022049, 9492642804690, 29768960152134, -1519975547], [0, 0, 0, 0, 0, -23453134952100, 6156676435324, 2449853079917, -40441750165747, -118666452351470]])
def B50 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 1584368, 109519509, -178476151, -1683774, 73292068], [0, 0, 0, 0, 0, -253696772, 504273266, 230957754, 5561, -185631971], [0, 0, 0, 0, 0, -122420460, 6202087, 181675473, -1115437095, 410157680], [0, 0, 0, 0, 0, -1195973815007, -581339569014, -699197227086, -285410649483, -814654466709], [0, 0, 0, 0, 0, -4294794386562, -970116225455, 1372181815332, 2506499893509, 4941507420874]])
def B51 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -10859426, -2960361, 16021636, -101470, -2470478], [0, 0, 0, 0, 0, 11539581, -30340019, 2436339, 5473167, 1207451], [0, 0, 0, 0, 0, -37142507, -12832975, -22960101, 10930485, 29293535], [0, 0, 0, 0, 0, -21288258, -34971604, -23232936, -136522325, -9581102], [0, 0, 0, 0, 0, 327408188346, 150589588686, 380967772751, -214805074932, 859857152578]])
def B52 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 128931, -70785, -1721443, -13996, -147884], [0, 0, 0, 0, 0, -968433, -2527791, 12888, 29348, 212817], [0, 0, 0, 0, 0, 3914563, -1466626, 320846, -147337, 394020], [0, 0, 0, 0, 0, 590770, -229350, 106445, 13221739, -1865582], [0, 0, 0, 0, 0, -3257772, 6992456, -6389764, 9809255, 67264251]])
def B53 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 34637, 37857, 175462, 624, 7982], [0, 0, 0, 0, 0, 21663, 294714, -67880, 10389, -420], [0, 0, 0, 0, 0, -596956, 65822, 97569, 20368, 131831], [0, 0, 0, 0, 0, 184792, 12563, -84135, -1247463, 1085502], [0, 0, 0, 0, 0, -351405, 100351, 121682, -1380281, -1518133]])
def B54 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 10667, -12309, 34933, -308, -2672], [0, 0, 0, 0, 0, -4980, 46400, 17825, -378, -542], [0, 0, 0, 0, 0, -89112, -17557, 20488, -6032, -6331], [0, 0, 0, 0, 0, -18635, -2174, 6822, 317048, -11687], [0, 0, 0, 0, 0, -35588, -18220, 59981, 23159, 723441]])
def B55 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -1723, 8049, -3905, -136], [0, 0, 0, 0, 0, 6615, -1599, -6216, 59], [0, 0, 0, 0, 0, -12695, -8242, -11389, 14], [0, 0, 0, 0, 0, -576, 1215, -138, 82997]])
def B56 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 897, -384, -1584], [0, 0, 0, 0, 0, 663, 2027, -116], [0, 0, 0, 0, 0, -2613, 760, -1663]])
def B57 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, 504570233, -722561976, 152165388], [0, 0, 0, 0, 0, 0, 8637719899443, 6492543377907, 2187939278996], [0, 0, 0, 0, 0, 0, 3838557912750, -314382618718, -14221256310690]])
def B58 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 44051279, -98407303, -540810], [0, 0, 0, 0, 0, 0, 23993582, 8004495, 497858741], [0, 0, 0, 0, 0, 0, 1141186055653, 511190650187, -63216655476]])
def B59 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 1217767, 4860128, 87596], [0, 0, 0, 0, 0, 0, 8757472, -2186539, -430330], [0, 0, 0, 0, 0, 0, 1859579, -1263742, 44264712]])
def B60 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 250052, 552447, 12787], [0, 0, 0, 0, 0, 0, 1196246, -540165, -55611], [0, 0, 0, 0, 0, 0, 162952, -199808, 5446006]])
def B61 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -6489, -96567, 2774], [0, 0, 0, 0, 0, 0, 172043, -11351, 7315], [0, 0, 0, 0, 0, 0, -31325, 24356, 774575]])
def B62 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -6300, 11425, -96], [0, 0, 0, 0, 0, 0, 25118, 13844, -663], [0, 0, 0, 0, 0, 0, 2039, 2152, 122219]])
def B63 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, -420, 2312, 21], [0, 0, 0, 0, 0, 0, 3189, 580, -9], [0, 0, 0, 0, 0, 0, 146, -282, 34548]])
def B64 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 3534060486532]])
def B65 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 54528086]])
def B66 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 2667951]])
def B67 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, 587254]])
def B68 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 2021016577]])
def B69 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 8852]])
def data : Cert := ⟨⟨-9856840966725535926180671769651958442, [], [(133202086763374531009366238167040, ⟨7, (fun i => if i = 7 then 1 else 0), 22⟩)]⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65,B66,B67,B68,B69],
  [], (fun a => Int.ofNat ((1015342101265022852777556814246291013062111370877464544349394298568733023265698816992040638259327261484223888043956645373618371988908027332034596600291348338565763473876445664694148786897265962785299789380476059656143238471384868325881859841686712318348733072696450629607010881072273971780184846735160519543462969891082823674248002551767120041328159882696650947612949099523967341673673439921040000542854726857519707780572681954038807944818681714662770399011010084291595694783624072511790984471002907894495467612822585251079389184 >>> (117 * (a))) % 166153499473114484112975882535043072) - 83076749736557242056487941267521536), [(1, ![0, 0, 1, 1], ![1, 13, 0, 0], 9, [], 2418535665639196275772636894517526528), (0, ![0, 1, 2, 3], ![0, 2, 9, 3], 88, [(3, false, 23), (2, false, 9)], 1037212962235124417205873669138546688), (0, ![0, 1, 2, 3], ![0, 1, 9, 4], 4, [], 870004567647126208487786821757960192), (7, ![0, 1, 1, 0], ![2, 12, 0, 0], 1, [], 111474775325383283127698644740866048), (1, ![0, 0, 1, 2], ![9, 1, 4, 0], 20, [(2, false, 5)], 218804550635279948955464148623294464), (8, ![0, 1, 1, 2], ![1, 2, 11, 0], 1, [], 54506767408357869199905400817713152), (9, ![0, 1, 1, 0], ![4, 10, 0, 0], 1, [], 117570753970359042628620881248649216), (9, ![0, 1, 2, 0], ![4, 5, 5, 0], 1, [], 117570753970876289332447697075961856), (8, ![0, 0, 1, 1], ![1, 13, 0, 0], 9, [], 91050902575154943592366897050419200), (8, ![0, 0, 0, 1], ![3, 11, 0, 0], 1, [], 40187374215825636279116282860666880), (3, ![0, 1, 1, 0], ![10, 4, 0, 0], 1, [], 21710850116930780325128218834108416), (3, ![0, 1, 1, 2], ![3, 4, 7, 0], 1, [], 21710850116930780325128218834108416), (8, ![0, 0, 1, 2], ![2, 1, 11, 0], 1, [], 32033562758464408650630815010521088), (8, ![0, 1, 2, 3], ![1, 1, 1, 11], 1, [], 26865876278532550240340970114646016), (0, ![0, 1, 2, 3], ![0, 2, 8, 4], 42, [(2, false, 19), (2, false, 8)], 36201156835394015278007575723900928), (4, ![0, 0, 1, 1], ![1, 13, 0, 0], 9, [], 29681884789685971340139586318761984), (0, ![0, 0, 0, 1], ![10, 4, 0, 0], 873, [(0, true, 313), (0, true, 105), (0, true, 33), (0, true, 10)], 39836490083518839721672942345519104), (0, ![0, 1, 1, 0], ![4, 10, 0, 0], 873, [(1, true, 313), (1, true, 105), (1, true, 33), (1, true, 10)], 39836490083518839721672942345519104), (0, ![0, 1, 1, 2], ![0, 10, 4, 0], 873, [(1, true, 313), (1, true, 105), (1, true, 33), (1, true, 10)], 39836490083518839721672942345519104), (7, ![0, 1, 1, 0], ![14, 0, 0, 0], 1, [], 12261537875282091755300618095296512), (7, ![0, 1, 2, 0], ![14, 0, 0, 0], 1, [], 12261537875282091755300618095296512), (6, ![0, 0, 1, 1], ![1, 13, 0, 0], 9, [], 8463094672054493920800495825321984), (5, ![0, 1, 1, 0], ![12, 2, 0, 0], 1, [], 2212541325087635040492455423115264), (0, ![0, 1, 2, 3], ![0, 3, 7, 4], 224, [(2, false, 113), (2, false, 53), (2, false, 23), (2, false, 9)], 8587380509409329228103217544429568), (5, ![0, 1, 1, 2], ![5, 2, 7, 0], 1, [], 1265465391922712885082233396789248), (7, ![0, 0, 1, 1], ![1, 13, 0, 0], 9, [], 1515565338776099761397818179190784), (0, ![0, 1, 2, 3], ![0, 4, 6, 4], 527, [(2, true, 227), (2, true, 88), (2, true, 30), (2, true, 9)], 549468665016552052974773245837312), (0, ![0, 1, 2, 3], ![0, 5, 9, 0], 691, [(1, true, 248), (1, true, 77), (1, true, 20), (2, false, 8)], 10249547627078338329027900562472960), (0, ![0, 1, 2, 3], ![0, 3, 9, 2], 612, [(3, false, 307), (3, false, 103), (1, true, 23), (1, false, 20), (2, false, 8)], 233951726664004175734510840709120), (0, ![0, 1, 2, 3], ![0, 5, 5, 4], 691, [(1, true, 248), (1, true, 77), (1, true, 20), (2, true, 8)], 148224085132939833295002425884672), (0, ![0, 1, 2, 3], ![0, 3, 8, 3], 728, [(1, true, 157), (3, false, 40), (2, false, 18), (1, false, 16), (2, false, 7)], 55985345659079247300269313097728), (6, ![0, 1, 1, 0], ![2, 12, 0, 0], 18, [], 118105538538084101309955754164224), (0, ![0, 1, 2, 3], ![0, 4, 9, 1], 1148, [(1, true, 329), (3, false, 247), (3, false, 165), (1, true, 39), (3, false, 20), (2, false, 8)], 88825891701667662517996268107595776), (0, ![0, 1, 2, 3], ![0, 4, 8, 2], 3162, [(3, false, 1582), (3, false, 528), (2, false, 227), (2, false, 88), (2, false, 30), (2, false, 9)], 21795781587113986556245953216512), (9, ![0, 0, 1, 1], ![1, 13, 0, 0], 9, [], 41708342206019956472889380700160)], [(0, ![0, 2, 3, 4], (2497), 4269, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 2, 3), (1, 4, 7), (1, 4, 7), (1, 6, 11), (1, 6, 11), (1, 8, 15), (1, 10, 19)], 826008443459133071560565476818944), (0, ![0, 3, 2, 4], (2497), 4269, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 2, 3), (1, 4, 7), (1, 4, 7), (1, 6, 11), (1, 6, 11), (1, 8, 15), (1, 10, 19)], 826008443459133071560565476818944), (3, ![2601, -1507, -1507, 2061], 34700, 27214, 1, 0, [], 9782097533606132003441725145088), (8, ![4, 0, 0, 1], (21840), 11760, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (1, 2, -1), (1, 4, -1), (3, 8, -7), (1, 3, -3)], 10765272011481118223128395251712)]⟩

theorem solution : CWBounds.UpperBound 32 10 14 22115 := by
  apply MomentCuts.proof 22115 data
  decide +kernel

#print axioms solution
