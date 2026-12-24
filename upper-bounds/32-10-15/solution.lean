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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[865284668, 887209487, -116758996201, -1044741634852, -3638686604644, -22457879232287, -36841707574648, -41725130703468, -56857421555901, -4603834228561, -12671816994580, 0, 0, 0, 0, 260601772032638], [8230893444, 3795922979, 2036521903522, 38021378121262, 133436620928839, 563308371669489, 1456666855281751, 902249762023901, 2031524445828868, 36671840891268, 405152213383689, 0, 0, 0, 0, 864533173041450], [58265986158, 13256665633, -38927708443732, 97155271384427, 21686698292075, -2898938330766576, 3636494094184869, -7822606692279618, 2008384648012315, -1573038582210069, -304498808698232, 0, 0, 0, 0, -591944413225119], [-109691123807836, 115315307786490, -3540302883622610, 35289286987716228, -90949244207509680, 33048845485602132, 72183123248842144, -20711758014676320, -43831832295277544, 159321415548492864, -28351082429050476, 0, 0, 0, 0, 479426524636113], [-1729413255007952, -3361953215008918, 1840738260874382, -40808474880765944, -116154033638710320, 465640903996976128, -377192695522838080, -300771383597641984, 258992686407376512, 69731944693427560, 115216823930675680, 0, 0, 0, 0, 202581287758701], [19306905942800780, 4955563003905771, -75327987571473312, -243885719767821696, -732833163442855168, -1058487190652542720, -590156446915589504, 176896818150639776, 605564798136814080, 380412400767981760, 392551055288367040, 0, 0, 0, 0, 359451853191219], [77892239821665952, -62275982442795664, 319014949152647936, 403991086061696576, -677556314189299072, -98509110574115632, -557787254884147712, 260595774037904192, 1011898310639339904, -468166191730283904, -3284660870282146816, 0, 0, 0, 0, -533047502566564], [20169754489454676, -26942098097543868, 182474233778696544, -1223498621810396160, 3530247325629454848, -710297626135674624, -721114438400343936, -394312093904582592, 808175173871875968, 2776347817937310720, -894253946021755264, 0, 0, 0, 0, 68018528494545], [233638651750598688, -393563409931404544, 1155479407781555968, -11134583240552919040, -2548287099266633216, 1473946720404070912, 2152510712706818304, 179144204089380544, -1360065805407419904, -845530222688334464, -1412595318577228288, 0, 0, 0, 0, -54041811405215], [-6208271718411945984, 21612880880942792704, -74568225361649451008, -7295960051223483392, 1063592738917308288, 2655667881257385472, 479354364704559616, 335621283232960576, 660734120977274752, -1531805696686775040, -8628547818715652096, 0, 0, 0, 0, 31453784994778], [-119397272549227937792, 236821118457061048320, 78573048360647671808, -2568791371834614784, -3743023674766761472, -1774686670030849280, -667965333668380800, -85327631494174960, 990239643769095552, 1049167339079354880, 1081370718160279424, 0, 0, 0, 0, -1632729590330041], [-440237709760688947200, -213984050911320965120, -24322422151306276864, -3883317759801714176, -2720371743730822656, -4142784617558767616, -1602881527139107840, 1927646180511691008, 3144169492930926080, 47318937179293120, -7150187234448642048, 0, 0, 0, 0, 1906619789229529]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-201670005243, 288655887764, 39229783307840, -198044973483731, -108717518497257, 1760628356584878, -3119163252485631, 2188459367791968, 462566578882149, -776559167478954, 348160090459631], [131177228626171, 139626368859705, -631963581527853, 7086751248046013, -23609064811008004, 9444778842818142, 2871591635751480, -13557090129885178, 45734968599145792, 1482614922434674, 2455144312898570], [28052011108041, 194740596773687, 792910214543500, -5668674599614211, 25611071095533932, 28103774347047956, 37810745142079936, 41807466222263232, 19197831661100192, 24951518696951636, -31335405856601156], [135221794674896, 1893365779101997, -348401502319674, -29706930995534788, 112317460927399712, -62791619418385328, 13579947273924844, 11996662890442652, 79754239096855744, -107324467750092416, 36655091002260960], [-2977074292009158, -321581259020910, -4310782237744637, 31217378577416276, -109857456397284768, -202884774795876512, 15502704130453110, 188511938032246496, 30042533673315328, 60778485379870912, 59508464197210224], [-32447174243592336, 13957447519202286, -6708258016391180, -72796255822755088, -521273642456160384, 340034494477539072, 570477633779630208, 266270966606609952, -268690671619146336, -767112495962956928, 160151820472089824], [-67135495407356240, 16402654906028944, 3172735461758272, -322206387037396928, -303959548027802560, -394323871617438976, -244516559227792768, -40182152525302784, 53833942728534664, -394126223888068864, -1173185029087115264], [-100959309681242736, -320644992913201088, 1047053855775596928, -4019591844162444800, -583440983335831936, 51136095773999416, 71028340068486424, -218941807800433408, 177804782640049408, 900714271551536256, 940315233391908352], [-3863613356384889856, 5665430840835558400, -8561651983412229120, -2247747104745964288, -103797148671607328, 198464579860144288, -65264266638656312, -155653867723573248, 29673944506659128, 731582001677164288, 629187749636532352], [-37355384692480221184, 1857755575793655040, 16778037115288987648, 5087328390911047680, 1352077642613416192, 192089737078369184, -131422050042692080, -204172149422528160, 127182521918527120, 26960018163832092, 428103405561934016], [-16471968275636801536, -57101955872578682880, -29604249365741780992, -2625425326522776576, 362828097382252032, 534426762630097344, 72850127433303840, -61299933200110968, 243320957291700544, 196442606253449600, 443694701256960640]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[-1320342247, 894530215, 207387316623, 3165018150784, -28557755688086, 90074300379636, -144214673472712, 122730462698140, -47402273567097, 2237607568180, 2764084325186], [-456301994967, 927951747276, 75476999044512, -567771568746999, 1186982856640426, -300582559242618, -986683027940278, 19619651461467, 1685856717007868, -1369763189609350, 372643207455912], [13749383856111, -92198571169407, 253000577682570, -1646499401116029, 5482321376479399, -6599066926681511, 3260007741030542, 8901343212787955, -2688068099114076, 1634305801362800, 986029751127190], [-41310688135968, -22971676231359, -527305164245181, 2571907871216794, -1816174784901099, -11029204568346814, -7996028106765896, -5881562621615932, -10776422327110926, -7113570011063803, 2656928734860393], [578371244016187, -1863452965777454, 3327204773812906, -15694115171626882, 69434588601223512, 23070781216126192, -19315817386374776, -35320675992115372, -31048458389484796, 32839309777448144, -15250723662725438], [5474589493698830, 245018024087240, 4188441002493411, -21413347752552568, -33205932192013060, -72280706327540160, -59712873389815280, -4659614216984033, 49305385793788040, 75904850425343824, -87911443449554064], [14104382856312866, 9850087803121570, 3129627004154014, -53497716907395344, 4378186972341448, 35068255060812192, 56698058906273152, 28246802548050944, -59386630885236632, -156170829627720320, -224558533534281440], [-7042462894301413, -50837949253738840, 157422381361836224, -473999558038463232, -144219083528462144, 10544915959404466, 17614534852997200, -39886123094908928, -73257328165065728, 8236762031187644, 124355424566531008], [411571288068542080, 1782614276998025728, -2094223681221288960, -791373093472601088, -101439348496160784, 15084876674383534, -8544896669948210, -53840000089842256, -69024460811645448, 98564682064023328, 204544334833418752], [-5233617999577641984, 1255241466673279232, 54996500312202656, -105983784310237856, 807205427002964, -41037310866146480, -25789160682853872, 4068802720459391, -11161034625099744, -4861982365869676, -253704122570103072], [-1572142601791346944, -6438207615668023296, -5394293217043064832, -1072516778165344640, -145901576390413824, 27896713227462508, 27111898249048988, 16528080982129998, -5460410313757181, -55904942707939816, -150060560648323744]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 3402751662, 336588357547, -4476779484452, 19073457151226, -41182450322107, 54811817825626, -68699184051809, 57641976028670, -23924637629825, 2770437712182], [0, 6954485971, 55904649570, 11943205110308, -25267632072558, -43886866213257, 130328202430576, -20987224097088, -134009285631071, 87024156083506, -18310740391146], [0, -43418494948, -60721287341671, 107254858123919, 147165926369941, -455029167084130, -37461348991390, 296397767255299, -14497366588778, -87329766934837, 41996521193754], [0, 433929967428, -78979288287529, 33150003066836, 949092775941674, -52932868970327, -745058056361969, -1155768991613270, -1546036495393412, -1239945042443606, 282108565552994], [0, -25305277186108, -1289935751038712, 2081816558439005, 3742410986911800, 2081678459116279, 1343376685716777, 905102787611098, 417784368562920, 204396054878927, -2361687797331900], [0, 1236303703774076, -7015254119390406, 17413929825909668, -8996775946094003, -1550964057118792, -4463182672136864, -5803902853678590, 955597822917127, 769360735820511, -982377154911176], [0, 783871651494476, -851091896165141, 4313985436094574, -8515347658649716, 8099689545294673, 14564360749049170, 9653405009702256, -2098234351574242, -20056629362962368, 7781978529698779], [0, -4243633520969374, 8073903454085874, -16391061370004026, -28734103548000224, -14437867747699720, -4763902687098844, 1079481536619137, -5710363182431110, -32278308215066256, -83172030645807936], [0, 169453073851155776, 492751716880129664, 208062287116366368, 46136752309340648, -1497469243617262, -6198225033809323, 2307087817780177, 6206569249202028, -496660377204194, -17343556779090546], [0, -561397172117440448, 150436514821026144, 101961912905761200, 3132447030498603, 4399300563485608, -696976826197510, -4035565173868728, 3784831415083298, -547375374915723, 21247585191458832]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, -7379851884, 84452947062, -196965527529, 980949812852, -4073814857607, 6687366252569, -3878035739102, 355729462586, 270455473349], [0, 0, -296481546790, -3032230605542, 4239656512347, 12337893424034, -19060102841070, -3595379715130, 16131833418545, -5804778826677, 26447882489], [0, 0, -6280837769280, -6275703080134, 21268253345989, -118847019116872, -143950930656856, -142314979315674, -132729112206874, -41747093393341, -49320118363406], [0, 0, -69707564703485, 74276217181160, -31029161708533, 131335493769875, -36993746515081, -80831889339641, -45949147740695, 264679675504624, -89598857121359], [0, 0, 530174194025928, -266482081829796, -1316456971458182, 1884682997098488, 375232304283696, -779769278747890, -1277690933596432, -1141530755785528, 416765250251472], [0, 0, 550909091435514, -2860192456152834, 5973278435721539, 2119859698185723, 1511223632161934, -283888716744641, -1944595764875290, 140652611803957, -716057865816400], [0, 0, 5559783193973984, -6241076948181811, -2944033372191400, -1239766863437412, -595959938390721, 380028964507749, 1037719910307208, 2783874485371773, -2702222609694818], [0, 0, -1804816170743340, 1605743687424510, -790690600262798, 953107806480713, 1730920221679753, 1949021294428469, 666930782648358, -4387362956188291, -11369316273966924], [0, 0, -30045516852863448, -23849700270858424, -8205143613744330, -1479606867331921, 1205655831655599, 740745084006623, -281132639576435, -333313488497964, 2270420376358030]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, -30468590224, 137153705406, 275984993580, -483746517895, -1081164268092, 1619654167041, -57996077937, -381586638282], [0, 0, 0, 68563021292, 216227141806, -1464394640278, 2875348478568, -2150269449438, -346124035686, 839811811410, -136367345673], [0, 0, 0, -618667528007, -2341866341552, 6002639129914, 562813499367, -2494271452004, -2327235428339, 1807293080386, -249960975738], [0, 0, 0, -7540508051963, -324515280213, 1238792426257, 1318733758418, -4711104205107, 857139553575, -10397284587884, 18276175421434], [0, 0, 0, -6514019064472, -21755165517682, 36491135832530, 78636681383522, 72064955424084, 70830303360940, 16406228483225, 13366560285843], [0, 0, 0, 42414094566036, -119355313866629, 19465696704616, 86560780381638, -12109375299047, -24802362976048, -303465851035126, -166784547128587], [0, 0, 0, 253823371942, -1133464535207308, -464166956959196, -239684489866362, -47760095485174, 117399250552866, 254446904973412, 155672640741563], [0, 0, 0, -3018871488229700, 8138879223312, -340390847636729, -39032352665332, 223490145218478, -111455913770998, 135446540328474, -1079620947636743]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 50609924611, 360751958642, -515833080265, -121805221354, 227713726663, 9262989981], [0, 0, 0, 0, -327083577112, 654302474831, 536614097132, -892032777172, -232266680157, 167563596549], [0, 0, 0, 0, 2465149359918, 364032039142, -887915789737, 57259032991, -3191377746016, 2115120251609], [0, 0, 0, 0, 2646091808515, 1425378502565, 2794189402735, 1438062122944, 4090804172958, 3977111593191], [0, 0, 0, 0, -22274135450708, 38004655074792, 6922862647648, 43809851104819, -16018307105767, -3029568087565], [0, 0, 0, 0, -161709715115795, -71332975288597, -62709053233413, 2021895048724, 833002076693, 175625183905863]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, -8686495485, 99513893804, -32426686220, -53913541415], [0, 0, 0, 0, 0, -161339171881, 40538738548, 155542104287, 7269503930], [0, 0, 0, 0, 0, 1617098294, 253608765185, -88781807054, 521250280934], [0, 0, 0, 0, 0, -10215894304114, -3869218113749, -9601246603906, 278890420133]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 0, 0, -52733856426, 45824236976], [0, 0, 0, 0, 0, 0, 104136950235, 119839267269]])
def B9 : ℕ × ℕ × List Vec := (1, 0, [[0, -187422696834, -10892223467990, 135850927713239, -377531258552347, 726524923690526, -1149704687428640, 2703766115641070, -2497312320484361, 1434926788373660, -217329592067478], [0, -153218001981015, -1795526938172264, 8286791454515606, 2399546690254373, -7445297405962616, 48125313860893152, -16990102842048304, -44871317963370936, -6089135319654710, -14340776952136532], [0, -367224842239969, 3689212882372362, -14251330472076586, 24523177064949356, -36361056733198440, 47029826390841536, 49345681815307168, 35739015610058020, 31397923316051128, -11506225916277730], [0, -329425129606486, -4113837681041393, -8082492583125727, 10098812215047276, -119310711573379744, -35976374744300620, -794091884827862, -39861564855852872, -21748746123031140, 73649059746337648], [0, 5936399201234308, -5431736956097815, 76844176154629232, -227062327943930752, 3511712312154450, 83421529382320880, -179758696660084672, 29941839372660264, 422885860763266176, 224876904592886656], [0, -6623369012154640, 50465597892475584, -174515531669331872, 257860446271717152, -247676163697336448, -338048447876084928, -358033392202231424, -82351835944307424, 386956665852119168, -552247627173191936], [0, -52307529178760264, -10827410389922348, -37541337480489072, -1932160255499041536, -772369101015919616, -46394267283557048, 266532394924090656, 238952595265397344, -388252214933038592, -996360384264487040], [0, -275949946290886112, 433986215622245952, -3378952188224664064, -509029978627374400, 556034136680422784, 375624477578777856, -211683761820888416, -440169721811595392, -76257555180303968, 543206733394075584], [0, -317070669775213440, 17897820007656388608, 2452896697983273984, -224946680376172832, -263199915467509856, -7988722783071344, 20477557395561676, -334847683118334848, -571584646741570624, 518254729428278464], [0, -46132819863943266304, -1255093068274306560, 3402284673204710400, 1013307679858187136, 42857711673126536, -292972156612593600, 1010058760330948, 427501295149085504, 452366830206803712, 249270926359551904]])
def B10 : ℕ × ℕ × List Vec := (1, 1, [[0, 101996184538, 69886934622785, -238039610486723, -149823541032576, 1292027747214440, -1504160651271752, 304562040179069, 680294486817691, -259152098651991, -97237593862770], [0, 381889137727, -145941201647821, 575885839791194, 103378517734416, -1202399874093090, -2164146338758720, 2501942146594579, -3470834124228420, -583895925626667, 936298205654004], [0, -90478843386628, -1890015662266417, 7667923846620402, -22336714367678628, 6612911662472620, 1523276942052558, -3255759382007797, -7029067562238437, 8241645475048945, -2748369364267826], [0, 590801549769856, -350933835525278, 914167364473566, -258659249496704, 9698863872989450, 15707663196950190, 26929201273408376, 5907937353492774, 3455762966465897, 269582688175227], [0, -4872255222331629, 18922494830658516, -46339358118176480, 76763192830360976, 78344927099243760, 11067925477901392, -24613733977934816, -85775455287724016, 92548952115645648, -45309063119257872], [0, 2448561953602661, -5551523146607063, 32274527051462928, 17317840893285208, 109884609972686128, 66283876625933584, -48438325353471024, -65333475432553320, -134605960233846944, 74995063321279984], [0, 13542524013081396, -70081321718430024, 247898507624001600, 119584193143108208, 31869248486825448, -46400046765276312, -32689042024032056, 68819856298261520, 176145466254700672, 209383617990178176], [0, -9023978920605180, -107143465443988528, 409164346929815808, 155821309332031136, 11524607579530254, -18079603561978204, 18485843331642804, -7638145259635597, -149362199808898624, -483410812453127104], [0, -1660759138656668928, 3119370189134884864, 903750880152782592, -30675679440833520, -72725718915401504, -467512317711262, 50225520908680240, 109929859090526432, -21540562354346816, 99802693698189648], [0, -5526285101262963712, -2761363997652373504, -644363093156876032, 19672277152006500, 69221536532353200, 44876054384063896, 45832304541041312, 37162810294004696, 3613043507090193, 176157200914644512]])
def B11 : ℕ × ℕ × List Vec := (1, 2, [[0, -3111501261, 762512891704, -4623910788908, -15093330591247, 86240090834073, -102825701024612, 14756076007506, 60577426533036, -45972649924738, 7859220616079], [0, 11030919209, 41608898496857, -41729393637600, -196269278911312, 279703062832191, 2761519149371, -16244603753796, -266983711317422, 220791533489729, -58712584424131], [0, -2089476796487, 176705545700466, -557625093259802, 781009957597446, 64837783105260, -166452825326378, 911133920174744, -490289153080871, -69224087635315, -71136785311269], [0, 34220069638335, 465608194634761, -1672998295231445, 1689686841907001, 174788274067448, -747798142410293, -3042668755701118, -490117851783519, -127137933752039, -739422114850370], [0, 358973490009283, 1490132976987945, -4093018805825137, 1246041372703970, 3427075377440642, 5551203924331505, 1405495989310620, 8242875362360231, 4703459392055021, -3796828798148198], [0, -59839784258993, -276048267545928, -325913264368888, -1886536697986929, -8778771251770959, -10834828545583840, 1711078587620089, 2178475820715606, 10938489226558702, -5233540706970450], [0, -525754795555061, 11234630743232470, -35529247816462696, -37016823410871896, -17239671905932252, 2747322579827655, 4850620233431998, -2300054291666328, -27085731622795120, -17783033008200276], [0, -6917697096262858, 20010113509435776, -44967978551362848, -12861225786611130, -10436309682690288, -3989262648322089, -4819035129706753, 11384692535251662, 27894038366788304, 93688800543089168], [0, 155858964382668640, 323532023036263744, 108312455947588960, 7500203613288216, -15062736501689084, -9485824881265094, -1925843776462480, 4438843718652226, -10521193664637882, -4163264114672482], [0, -615837287705416320, 260720736059261568, 102851701660582000, 19276981945287836, 292444531821413, 2700538362870144, -3449032517530374, 11524612925687956, -11767441354373100, -47071017102608024]])
def B12 : ℕ × ℕ × List Vec := (1, 3, [[0, -41724528, 115477901470, 534415601463, 421145564549, -4643427617811, 1182493190347, 8905389478034, -7580257437693, -1197156167575, 1913594334347], [0, -3324310960, -1235935870118, 4795720127691, -676004902724, 9496592245286, -30911314163222, 15125966925798, 12783298698281, -19410042771472, 9131969488389], [0, -3125048777, 2438783458661, 13840590042236, -48120127946629, 33124182511010, 92904014062, -1168262225873, -23499284332655, 6033904417480, 3022553982253], [0, 74176393757, -13014941331589, -11402721433512, -35324409704988, -40612123108769, 68348900903639, -89167119167133, -24764035765584, -179837386401013, 75318267619022], [0, -153607612540, 45936190917948, 337862413314726, 12584851434818, -266438538010889, -263843312478077, -252919236787035, -148810201073749, 108825009387861, 72244382848869], [0, 25269662723714, 31991532616160, 720288867294464, -364732383725410, -306177329818284, 543006471599641, 373899414455232, 795528650113462, 124908352717927, 288092247686831], [0, 26507427258318, 974339230301448, 2208716425383099, 3738210441414420, 3388540433719622, 1430020988582618, -193542802504839, -1010504470192775, 291845987360225, 2920844026366546], [0, 913436031348962, -632792315886100, -8282270821369217, -2850285089557914, -2140313406448886, -2067189341961598, -1005420390685917, 1360891702281355, 6727283106603615, 13340808898207632], [0, 1143341054121840, 37200523258062152, -4995458811530304, -2581061484253272, -2364074279362426, -635570069949262, 430435273239227, 2009809238871762, -2610529264119360, -1300443327474644], [0, -122173984277748096, 3528507157067560, -2141630480678896, -1582969879778722, -1234831426783270, 217197439851314, 268050135841640, 1899203582041071, 2345991718941656, 5343773169919679]])
def B13 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 911433235, 9454562527, 45303382402, 424703216288, -1342831368518, 873900325749, 88767453852, 8657508031, -104895312668], [0, 0, -11947545785, -113149729978, 91359487927, 690775885964, -482730299510, -1229105445618, 1261489262306, -27796610810, -168918476054], [0, 0, 25540248935, 826140359748, 2311588991586, -4484546797921, -573750866893, 896353061056, 2987717220090, -1906436354013, 99493306792], [0, 0, 183191124773, 1425105427169, -1832504171784, -4546682715681, -1084960383520, -357699394092, 1426868082427, 11173050112781, -6031282445117], [0, 0, -1369305977919, 10101015172901, -13522426167221, -68924230649, 1423943696702, 2471637861356, 4927523630632, -3365387303796, 1034225341725], [0, 0, -3701961880480, 95503926314686, -55388376148570, -141615335585459, -212195497545192, -237292834548266, -231931761362111, -106715951306501, -54278847777632], [0, 0, -185569608912715, 894934580185588, 615921782989642, 326530569398606, 114083455849969, -17102276914822, -118236966593018, 135076906892483, -24716927507197], [0, 0, -74599436326158, 82046337856311, -41109863969744, -237894339352966, -325838273755797, -209185129889265, 32085952213138, 674525396271870, 1537128857396982], [0, 0, -8378971074072038, -1426830042282138, -227536855208835, -388423709001749, -85166849487460, 51322564489628, -12313703554324, -81686140650472, -371652887829266]])
def B14 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, -3912653104, -28315017187, -48631616985, 168377169616, 53302990219, -186821815373, 1601891856, 38694156363], [0, 0, 0, -2722449264, -1639340718, -3231750561, 152233344406, -235051171253, 73719362330, 2902342706, 11624785658], [0, 0, 0, -31202319862, 349664662505, -704840832387, 51114686680, 100617320410, 198705360097, -68050646688, -31971669060], [0, 0, 0, 139028024177, 409493184428, -122537336898, -551875797000, -531893722300, -608807994878, 167602789399, 347527937309], [0, 0, 0, -219884814306, 160578298240, -54723868922, 162432107554, 118355309145, 53146199979, 2264640271341, -680522799626], [0, 0, 0, -473801655811, 2582350003602, 1492950442236, 807641605698, 536170591322, 135942381020, -242661036641, 131489442005], [0, 0, 0, -139654892917625, 5281750321559, -7364030669576, -29362949202185, -49799793011404, -73476492876719, -60385125677546, -175394603304638], [0, 0, 0, -432584799866427, -73704044989372, -19490220466694, -36230172095729, 16733261117377, 60172933299421, 53439143084228, 300745344576338]])
def B15 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 3037303457, -7487035364, -49728961696, 12931847490, 43975574032, 781931757], [0, 0, 0, 0, -6157959363, -29876305175, 987246573, 65403699171, -22748660175, -1652175456], [0, 0, 0, 0, 3664088514, 99347276721, -44370449133, 31556758587, -42836019717, 2356506136], [0, 0, 0, 0, -337765508626, 106328016095, 125374713130, 75481970221, 156722461399, 241262409665], [0, 0, 0, 0, -251498290818, 85130461495, 67737838857, 38341302993, 106182808610, -505785885564], [0, 0, 0, 0, 6638612129274, 3576760002133, 5978555945154, 4141501657622, 5700189316646, -387676365654]])
def B16 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, -1707405835, -8531019234, -707938543, 8511017787], [0, 0, 0, 0, 0, 453173306, 5466223631, 13250640425, 6672157218], [0, 0, 0, 0, 0, 12055748736, 11317016144, -11527749887, 12803263065], [0, 0, 0, 0, 0, -51484785799, 24664181568, -15031956700, 13143373085]])
def B17 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 0, 0, -4567308425, -4108284228], [0, 0, 0, 0, 0, 0, -5595813437, 6221041302]])
def B18 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -602034766651, -3014542848036, 12313643236209, -128275818298552, 377397053265292, -622305258267252, 559636303277869, -245387907142156, 32164373417226], [0, 0, 26242110896793, -64555409807132, -172803507448749, 851398212154306, -1038115180009002, 39275190649647, 676937017186475, -587295396456320, 137788668992700], [0, 0, -450067743106204, 1297693531212934, -5038661189923860, 5100544718907311, -3459162945482001, -10383219654124072, -3936609385178334, 8471181903526525, -4797150618341865], [0, 0, -332574280972855, 3224505280725984, 1100229971549101, -23996958896064336, -19143131159253304, -344968534914114, 12960774344497412, 13907631887540638, 2707132064406666], [0, 0, 4536911094477292, -15831260772901362, 29402076688344612, -33214090396107496, -40880340965506712, -53923392720012656, -67328433716867568, -56654528301349320, 30493523022995748], [0, 0, 18667521224527988, -97614286287873184, 324130695654857088, 93858163813474832, -12306017787514648, -28795342312304280, 40735485216852624, 110693037420960032, -35569870215143976], [0, 0, -36632725374921248, 27983758335370108, 43827222227897272, -92380375720517248, -52715015597463568, 28188169870412500, 664096455531962, -157909863283247936, -435644192279279424], [0, 0, -258776559747109824, 1111719216264255232, 348303114475608640, 129433637033272464, -8360232475472202, -41043337656788192, -46136126233451864, -61300317146144672, 121270666570973968], [0, 0, -4225145557267830784, -995040596959121536, -47800195862185552, 4366198983421922, -17686378995295210, 2348494016264852, 13766098232575560, 51445995870641896, 269300433185679264]])
def B19 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 12706355923, -6781032633469, 22343940187741, -36064562546452, 59930872861821, -80630709489435, 66769777452745, -35000365250125, 5975047392531], [0, 0, 60774673319729, -1588341444842, -293638246040435, 224126027217983, 407295773695412, -289102444004253, -355596321522890, 252917525739126, -82398285698771], [0, 0, 20928333726290, -20673330513505, -349324274072877, 634608292751826, -788081250084869, -677682566933082, 327554999242170, -56286761377547, -117281393757742], [0, 0, 452608573700205, -55691724449112, -4149912452896882, -864577378413173, 858480279614800, 2044834020594932, 3090480826814944, 652598467844465, -1493075124605693], [0, 0, -173707673563394, 1393849515001720, -2876169570291717, -11069995625968628, -5187046221396258, -4689188383342180, -4284768244864463, 2559764971243754, -2854921307759680], [0, 0, 2924996694013035, -1213660568284457, -16063451623856454, -1724297236494816, 631237887062443, 1185603756825552, -12400607964283030, -32029918921231300, 8897025028755069], [0, 0, 17283512188484352, -45504757299345336, 22286153333027576, 5875096221297014, 2420990541488278, 4742950057539129, -12001830232064310, -27606049236461328, -87429177244986480], [0, 0, -70095093617442024, 134160879050803104, 8751794434264959, 18079988132130744, 14988911052950282, 2467236336000344, -2052552105709985, -34681250442340900, -68457071784154288], [0, 0, -323859926096449792, -161116862480290432, -42465685818583896, -3596768062137642, 7001406441354524, -1910718370487408, -10915226160957910, 4772098393272631, 8850253764515980]])
def B20 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 21802543922, 351226825795, 268699733244, -1358446483064, -2773513510461, 8555384798363, -4836375294645, -1134485589266, 1322724975567], [0, 0, -260081821087, -609145058479, 422237058250, 9644101425664, -15271910431878, 774391958693, 7835308093156, -2456714430417, -504661617407], [0, 0, 168102359556, -17569386999991, 46454229421425, -35647304739755, -10495952910615, -699151767288, 16888260935492, -7921475618205, -3914650976869], [0, 0, 17012107705580, -39099355115527, 13865307415886, -1184174380664, -72344572485654, -98457818628186, -135530778760062, -5989951860235, -9487804000870], [0, 0, -21730190650253, 155477593288814, -165531119717679, -208610429006770, -99203166881587, -63355865744824, 42618575347570, -152128949483957, 5580711904937], [0, 0, -115668561660903, 344313544973421, 418420748638009, 374568683926985, 277282014539958, -95384629278046, -136391194309095, -770677106539520, 248825898238066], [0, 0, -669234609227926, 5070677125612906, 2419449621337888, -49551376144148, -1010161434521367, -462590786162492, -563631800274377, 3401305048652588, -147455243479221], [0, 0, -771373015204336, -1912202624733932, -557223099779586, -1369668719450492, -1347610385584738, -2036292658214090, 1265435385679308, 3347928769623696, 17070432806371520], [0, 0, -60671838311226696, -9277494808029020, -2484196119479718, -420229244273993, -1126183465588430, -937027956579202, -3713151236364734, 2391001409004545, -4290035586330262]])
def B21 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -5212266434, -32294073202, 149002881843, 319514675571, -813665348737, -492824893097, 1141482041650, 10219353039, -284317119194], [0, 0, 33949850236, -23993290239, 243008006505, 12922737903, -1885042438462, 2072035308292, -422012232895, -303543856902, 241833872049], [0, 0, -1951923336, -498788094693, -899559770827, 3116973858556, -521869150248, -638199869537, -1339367104610, 458792134103, 327003364060], [0, 0, -148797738380, 1090892304126, -3570736393641, 726975714253, 972689953189, 649465658658, 2132251110403, -4872630824131, 3300504307129], [0, 0, 391072147331, 8155337352807, -11253058480673, -5163837660395, -4862755615568, -1991731241892, -499131123356, 9926665970161, 3087601201461], [0, 0, -913832731277, 3577508940325, 10172871010596, -3237855683629, -6481810806470, -10263311400741, -5882463302294, -2915608178024, 13921053536414], [0, 0, -8514662413170, -7047200823508, 30928796867624, 28487539926696, 39158589568015, 43545277449045, 51544874394998, 64465815319630, 70895462623930], [0, 0, 28810643072274, 481936547152515, 156346575817805, 166987161981025, 77033027123546, 63587254346578, -1637487462095, -43834473219383, -124496663885032], [0, 0, 15367842154492992, -737756166386740, 326023885601486, 26390850388132, 227699038857836, -129143095764131, 396421839473793, 125366698441017, 1170869763294818]])
def B22 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 5272894, -5572527166, -10881414957, -28224087023, 54943801633, 97336262217, -145593086632, 8517379278, 23473813573], [0, 0, 400549479, -309934796, 23934747298, -11617739828, -148203853116, 129302862194, 25276393865, 2823369960, -36472093307], [0, 0, 1072957305, 508520069, 11320209594, 183680930046, -146909408459, -90589233066, -129395060280, 18418541325, 136480139588], [0, 0, -1713773140, -18844963931, 228887998041, -140913769921, -106339627426, -262208174131, -238557822020, 582224080507, -422507753356], [0, 0, 12846515165, -104552945761, -670380617401, 491312838738, 61699058651, 99962487473, -29766415281, 54451934583, -508142956108], [0, 0, 15767891110, 819865104669, -991548493207, -199124867807, 102957394381, 444709327855, 711804430965, 1744306489069, 1192509217763], [0, 0, 346610623667, 1404463415666, 2441867124787, 2632056941642, 1630689875038, 1365459168295, 741164405079, 599367253148, -469402251067], [0, 0, -21761589583882, -75577110183207, 11779016845206, 12011076142037, 11277389555684, 12647747589946, 16319952228166, 22066011344770, 16339644783926], [0, 0, 2079616675264088, -525233587662459, 7174243258299, -41886392340185, 13119893827819, 20552465120468, 72647858892562, 107241636442379, 123553338927047]])
def B23 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 286254113, 4175104, -3343620827, -9037584218, -9055392884, 21238297560, 288947616, 1134499930], [0, 0, 0, -29869982, 13448709, 3841961362, 19658468896, -21848056690, -480274414, -64117473, 2552335961], [0, 0, 0, -656461397, 20911710, -31237418957, 20398103078, 12386865460, 9202053640, -1670196017, -2374705786], [0, 0, 0, 2773676457, -18695844541, 62943142624, 40402577866, 46286321952, 47943139194, -74219548805, -2433213568], [0, 0, 0, -2674640820, 172904709252, 10103612516, 4116869728, -1224012761, 6288987657, -27649268502, -57848553175], [0, 0, 0, -30273855208, 80990901429, -5274995943, 1074162028, 29329651882, -587215971, -15687652314, 249443833586], [0, 0, 0, -8712336745, -28064431068, -105910561297, -85670866223, -92860091147, -89339089853, -245380708540, 1460047020], [0, 0, 0, -1321208121953, -65543114241, 44100633268, 1423813320, -5791255947, 29808057361, 25405527086, -135792708815]])
def B24 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, -47001428, -1267983019, 495116004, 976870206, 4823116613, 63410539], [0, 0, 0, 0, 275476609, 63584461, 5512383939, -1235816731, -295271040, -68419183], [0, 0, 0, 0, 99800772, -832063227, -1313696679, -6155000778, 1164561618, -64636320], [0, 0, 0, 0, -125021831, -11274621429, 166030085, 888442184, -3162202828, -5181834], [0, 0, 0, 0, 12104087881, -44226582, -15234120, -525557869, -566668107, 59404663098], [0, 0, 0, 0, -77733304289, 885955382, 3498663339, -2407277520, -604084044, 15813165170]])
def B25 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 101124132, 1132090414, 744034754, 416822563], [0, 0, 0, 0, 0, -100665125, -1101554810, 1319357821, 661171603], [0, 0, 0, 0, 0, 974696851, -27966811, 1246340267, -2385247289], [0, 0, 0, 0, 0, -7488188126, 734885268, 1252112849, -2414301924]])
def B26 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 0, 0, -561419022, -725920363], [0, 0, 0, 0, 0, 0, -1307549565, 1011244808]])
def B27 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -33645987388458, 105123584038316, -13566957841711, -307954928374049, 308520355710586, 11737439623572, -70800799668087, 26383622517490], [0, 0, 0, -88044913347850, 362892655322670, -478289704897042, 11076142005618, -217699227140127, 465578516371017, -212629948959192, 93112858579170], [0, 0, 0, -308686965530107, 1016974682135789, -1248348883386880, 1977362389756674, 1826860748440859, -805549484833989, 1019861316081716, -274926141922066], [0, 0, 0, 2667057617189980, -8449502689444213, -10546249928456542, -625181167751034, 317836734972482, -7637398445569624, -9358272481295686, -1084730933337074], [0, 0, 0, -893912238720976, 9230299513617244, -6778388094521369, -10259577725819702, -11008358748587240, -14964944026829312, 11106917928486644, 4035958263810028], [0, 0, 0, -2620789824178292, 11156921584746082, 11098444092309276, 9041359244035254, -232346528157237, -10894925024850986, -17755776961605728, 23359474859606344], [0, 0, 0, -9284020503982180, 33747386420825872, 16842147813298074, 2262426084248634, -10922095429018740, -18381485565119392, -30872590383865412, -58186021245126872], [0, 0, 0, -176487254474048128, -45438403215967128, -4798975823232338, -3289286128849899, -7075617588435563, -6326412703006638, 915905432600024, 3129792479390904]])
def B28 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 116779774137, -407339904050, 2674900763680, -7817782847274, 9380534702713, -4445449226020, 707945267021, -91732191737], [0, 0, 0, 1689371045714, 1099687183342, -16339127857735, 13500923589733, 9777121493663, -13561811810495, -3042483009808, 3767110299253], [0, 0, 0, 1576169783165, -10809083713761, 6986579117844, 10873255996640, -8280169821060, -22732027361285, 50865703977788, -25482058319216], [0, 0, 0, 182787151481834, -187945744946556, 15440292496881, -65250618944899, -122650826311940, -124786452358698, -63771334777916, 91297879894953], [0, 0, 0, -523499399210130, 210597096934251, -60917708673752, -299299341277715, -522110420581813, -749739671572191, -786420104269416, -997446774730996], [0, 0, 0, 471955450631274, -503622180849727, -3167955493333366, -1979231967713467, -252847410136486, 1241195446582150, 764256411625649, -969824335839325], [0, 0, 0, -1353796060127042, 4577070035191059, -940667485911652, -2539979824201010, -3010760247785946, -2648588762079909, 2186778168941250, 4339200691186486], [0, 0, 0, -21215356731270520, -16219128990949642, -2350676992456176, -835796679232705, -770584459834256, -599299305145833, 1295308026004320, 7937133932982721]])
def B29 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -20275595970, 167785300594, 492485574034, -1436988417659, 45440449117, 1097449947898, -33471202928, -297188212980], [0, 0, 0, 97768013306, -56978753299, 65820116417, -874954673660, 1763582603868, -1234183634372, 273593423076, -17839175845], [0, 0, 0, 401212577868, 1905266940256, -4126617295207, 131315610537, 1568244284583, 1601963942541, -1224866608213, -131643202134], [0, 0, 0, -1243764861193, 6978671769414, -1556257177312, -631867663613, -3205528776074, -2581737226167, 8843057061026, -6518720478109], [0, 0, 0, -6265276826131, -17320136896625, 2553004231503, 14625793334662, 14881472600830, 12212311134836, 2083520566079, -28702103819921], [0, 0, 0, -7619691795230, -28863050053901, -21401274388965, -7068974917281, -624793049645, 11333102736339, 35752655446207, 20668222755995], [0, 0, 0, 14763654028851, 55100179568190, 55164267060952, 55296216494447, 56473545476423, 52535983406272, 46092200001302, 51591129347359], [0, 0, 0, 1917760506583554, -309697476279896, -61621501617333, -7546734298066, -133564956342973, 39877536716374, 263854096021740, -274192291662105]])
def B30 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -4359984384, -19021270046, -13857411027, 130107709852, -7979081741, -143049888694, 5010534589, 48014114732], [0, 0, 0, -130157356, -7751295204, -71194275763, 152817770982, -146640460889, 134815855688, 18247129845, -62344926656], [0, 0, 0, -15823853255, 35556153696, -236728099332, 72318709094, 256527446180, 37851473093, -45141976922, -91528102908], [0, 0, 0, 4401523734, 499492805277, -417886406613, -258697271991, -262306221314, -217111494512, 402447997335, 46249868627], [0, 0, 0, 113956952251, 88028691974, -438657160975, -205733648641, -347528372624, -8712515879, -986369763022, 495335747982], [0, 0, 0, -252035887572, 1667958343168, 896517667621, 486292282217, 73377234432, -129182830035, -763705497839, -714095879803], [0, 0, 0, -1033784756352, -1378856670519, -594309065693, -1087500867096, -1146575782917, -1745968776077, -919443797080, -3161165942034], [0, 0, 0, 913348867402378, 4477797510865, 19244570898608, 6056584422121, -2313472461306, -106103673322019, -22807108681598, -240268314999866]])
def B31 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, -310344054, 535252912, -31713247, 14973372455, 2650173803, -18123913359, -23238752, 379583002], [0, 0, 0, 361621306, 246089261, 9676039738, 7461771896, -23851554369, 2709378523, -36857206, 2302330508], [0, 0, 0, -521334764, 1125629040, 25243980361, -22296335627, 2391743439, -17825555705, 1808782799, 11913831244], [0, 0, 0, 1268783671, -5237308122, 61136639142, 26512630774, 31753765930, 25379111146, -26005712369, -43827403837], [0, 0, 0, 2286621258, -78787980120, -451024143, 21152992984, 16040895391, 19296656241, -66344554400, 83810891061], [0, 0, 0, 5754046083, -77893454228, 25284542239, 26155187542, 21290784077, 22379326847, 128542626489, 12679164227], [0, 0, 0, 246667843606, 330645456450, 68552505873, 138879691407, 120950927184, 143467852430, 75628369417, 273102559714], [0, 0, 0, 4300210814935, -1258905624420, -353442236649, -674704256713, -503256986685, -765553855668, -414718520866, -1188103041160]])
def B32 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -751081, -108888234, -296287363, -1298976924, -126324701, 2669803579, 24002037, 215163521], [0, 0, 0, 36814380, 27806105, 273582482, 3009179085, 1720341452, 1578211074, -32254656, -11382716], [0, 0, 0, -27070559, -65669154, 19626188, -1803541140, 3794705999, -699715120, -29594350, 18883761], [0, 0, 0, 67268714, -395174151, -6942283316, 675608843, 283025775, -390330068, 120951646, -684758903], [0, 0, 0, -40278405, 885149601, -1022971553, 48858129, -239703386, -209901909, -28201510383, 4943841215], [0, 0, 0, 1544999343, 33143770156, -4083569064, 373507826, 534727421, -918299743, 5485267708, 24506788009], [0, 0, 0, 2452335877, -36209820810, -1886133666, 2946436766, -129148667, -4086420718, 7152824223, 46706234649], [0, 0, 0, -309550994884, 1258975455, -4221010687, 4242087581, -163647350, 209101256, 3494777934, 16273751616]])
def B33 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 2934773, -21071218, -331855908, -163079396, -414497947, -1410137], [0, 0, 0, 0, 1145273, 126687043, -185775884, 697101150, -131985275, 6755663], [0, 0, 0, 0, 9696324, 57877280, 593085856, 53081438, -498607939, 3790190], [0, 0, 0, 0, -287836510, 2253360665, -83742606, -408861016, 111786170, -137320503], [0, 0, 0, 0, -2675742020, 138340080, -14112523, -104232124, -1554348, 8196378773], [0, 0, 0, 0, -10769391854, -1514108885, 132702820, 320403939, -219724859, -3485896094]])
def B34 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, -19186738, 188811041, -53238769, 91518714], [0, 0, 0, 0, 0, 12416700, 61016154, 247459620, 20675094], [0, 0, 0, 0, 0, -407284104, 154453316, 15362937, -395099970], [0, 0, 0, 0, 0, -751336551, -363379014, 74215794, 635339235]])
def B35 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 0, 0, 71365340, -134159469], [0, 0, 0, 0, 0, 0, -202541947, -107740996]])
def B36 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -6069364960520, 17682516556119, -10550431590446, -17873304017235, 18887509128182, -4565186574536, -905887274536], [0, 0, 0, 0, -7633972508966, 53027351761237, -62079364444558, 72525387472770, -17171133121382, 1866132755466, 10870007435477], [0, 0, 0, 0, 33344074434501, -373855791237871, 22197094859036, 504597407817975, 833550270482233, -57504120569899, -66117498479648], [0, 0, 0, 0, -524709271232681, 1521120394383130, 2287300407839448, 860500895081898, -43874565990098, -2216176580302296, -156237602863211], [0, 0, 0, 0, 794480585930932, -2359639988136394, -2790075389811306, -686613886697566, -934027894159501, -4941676686469793, 88761786530707], [0, 0, 0, 0, -7597904029340613, -1690107677432362, -1192175439578186, 486314821430515, -1448652598781528, 294500586518975, -9483388584305170], [0, 0, 0, 0, -13819589533012344, -3996634590089077, 204503605655817, -170498890244624, -218191853727228, -152381731531050, 11778400113168608]])
def B37 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -22228061222, 851230815728, -1182895375745, -1425669974420, 2251552350051, 34221273395, -537125963060], [0, 0, 0, 0, 473447862369, 535727644741, -3341251078168, 2946103606881, -34783132644, -798738646335, 171343700307], [0, 0, 0, 0, -12158155006461, 18307640386827, 5357167581060, 3073628229620, -2623984475703, -6280583446918, -1838742506903], [0, 0, 0, 0, -10133722207853, -20154993479358, 22159809102205, 24123393644282, 35520968671887, -24147081373790, 3006639913184], [0, 0, 0, 0, 24974709148970, -77021174612818, -88163564384268, -207295016782135, -127420398137436, -414064752319885, 60769911559366], [0, 0, 0, 0, -1204280317710774, -707521317374044, -445884801855188, -98127174789096, -226440027922668, 159998040252564, -768030896306900], [0, 0, 0, 0, -1048765135737637, -151204438516499, -401836149840585, -260782551285972, 163327589869512, 437969071238521, 2093457904173075]])
def B38 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 8664615544, 21733331227, 13723693671, -167777356329, 155284639257, -9259033179, -8937091163], [0, 0, 0, 0, -18131938682, 6417496425, 204286437648, -124286281894, -146113490688, 7340012804, 98601822779], [0, 0, 0, 0, -35852923228, -405258006126, 354788749266, 203715009479, 234744776648, -114843441126, -102093028937], [0, 0, 0, 0, -194673604971, -1259165590, 152467695452, -127103859717, -142075377916, 709473012324, -775165670620], [0, 0, 0, 0, -961119087962, 1394101523587, 621038039031, 455603408554, 205296452048, -934217241579, -606117001180], [0, 0, 0, 0, 3174510752738, 2284325881760, 1845943083044, 1786450652375, 1438612834023, 2009392393187, 844632773066], [0, 0, 0, 0, 175385147393756, -3282526388053, 7158113369634, -44885675225219, -74126571655759, -128424630894617, -139227593774022]])
def B39 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 3239170, 2554591688, 5009521555, 11525574790, -20718482956, 96879333, -379156006], [0, 0, 0, 0, 1156553739, 2338749361, 22643989300, -20856807303, -5911045143, -292209430, 3868420844], [0, 0, 0, 0, 41549951, 31664754633, -22603414169, -16449725248, -10848379133, 2387768725, 8068204187], [0, 0, 0, 0, 12222928420, 44295865022, 18574288953, 6752864344, 15097463905, -21861906815, -81333620851], [0, 0, 0, 0, -7039487263, 41637380758, 27592701930, 38283824608, 31505244625, -95896248186, 62722955448], [0, 0, 0, 0, 109954083830, 106480864681, 83042340846, 94621623531, 85387069904, 173949494381, 70429704675], [0, 0, 0, 0, -380041302486, 84631123062, 68289017573, 44009927881, 52108578197, 111149341730, -11975674737]])
def B40 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, 88284548, 222349478, 865528143, -810737963, -2740846347, -65429030, -165853536], [0, 0, 0, 0, -17643314, -244614685, -2154994558, -2909984942, 151749657, -16177417, 139974268], [0, 0, 0, 0, 53618392, -223718478, 3031068779, -2152717316, 1589384668, -373788, -195833814], [0, 0, 0, 0, 128160806, -8018947228, 100065174, 520569889, -721704414, 145229840, -835387688], [0, 0, 0, 0, -1099864090, -425046318, -101618998, 249279214, 436311576, -24266997421, -541206079], [0, 0, 0, 0, -44239791632, 1556340788, -695631906, -403403980, -156685418, 2453272843, -21499313171], [0, 0, 0, 0, -75023880805, -16282731950, 13493468206, -1252598127, -8356757787, 56933345, 152854522349]])
def B41 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 4418814, -44433617, -153429175, -212540629, -376349784, -4122940, -1500111], [0, 0, 0, 0, -2545358, -45478694, -533935790, -107952580, 283942962, -5107657, 22903930], [0, 0, 0, 0, 18774585, 3939291, -246895490, 601920669, -239740542, -2806317, 62775188], [0, 0, 0, 0, -204892233, 2275066478, -209770936, -144349650, -100047515, -386648994, 78210086], [0, 0, 0, 0, -399027164, 804328384, -161974578, -27406590, -71376333, 4988948170, -354954683], [0, 0, 0, 0, -1320247811, -241762038, 366502001, -373572499, 48367945, 344741641, 5633617355], [0, 0, 0, 0, -9570959960, -912397960, -133662563, 409757924, -164275772, -779171383, -2197167638]])
def B42 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 212115, -14747540, -65335063, -56453286, -86019836, 496441], [0, 0, 0, 0, 3190785, -14994704, -21475262, 119823258, -59742047, 1039756], [0, 0, 0, 0, -5337631, -34062156, 149799409, -23447349, -92539285, 4147416], [0, 0, 0, 0, 22732662, 452553093, 36603188, 7558542, -110254955, 6618519], [0, 0, 0, 0, 23774108, -11999777, -21831781, -3392443, 28663261, 1340950819], [0, 0, 0, 0, -3170849126, 157947745, -81169396, 77352243, -23682951, 57010754]])
def B43 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 1291055, 11853375, -25884955, 21014677], [0, 0, 0, 0, 0, -11363668, 39574627, 431913, -21092007], [0, 0, 0, 0, 0, -16050482, 20670628, 47969732, 48413768], [0, 0, 0, 0, 0, -133142235, -38918526, -25940749, -1820884]])
def B44 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 0, 0, -13216844, 9390244], [0, 0, 0, 0, 0, 0, 13073755, 18401414]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 2942052580634, -4698437387866, -650009635456, 3486610822255, -357598282203, -577404620060], [0, 0, 0, 0, 0, -105528967977, -2789044924831, 5572366566325, -2547351011816, -1440562006480, 1394360355567], [0, 0, 0, 0, 0, 1476424169885, -14921818261511, 5829859008093, -15734499104347, 66052399463836, -13537850835869], [0, 0, 0, 0, 0, 30234311907997, 312648078093939, 443601957169428, 449853938742709, 90960390033876, -229325664924596], [0, 0, 0, 0, 0, -1182597228555822, -338420262563781, -8502778274015, 721479125205173, 307801174895164, 903626002574307], [0, 0, 0, 0, 0, -2103048354456285, -1044065641016535, -171323074838572, -195241221668318, -778517032534355, -2723867967354644]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -94089793843, 190443434730, 181994793462, -481372054735, 7025464138, 151132065486], [0, 0, 0, 0, 0, 273503044129, -790365612539, 539964794949, -111272268466, -99618483970, 166209011624], [0, 0, 0, 0, 0, 731209692903, -536946491169, -1280246770990, -705834666196, 766906648735, 389716047726], [0, 0, 0, 0, 0, -1239030755498, -1074298394564, -2511258195047, -745311693885, -5198100225346, 1474178817530], [0, 0, 0, 0, 0, -255330878213536, -123077785788722, -31199329587495, -13166207815158, 99610100835420, -12864308959546], [0, 0, 0, 0, 0, -28289533803463, 50848938091180, 24247047953389, 143041927014921, 60968658073801, 341883859809424]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -3316347516, -21776577552, -18510515127, 44700808296, 239469687, -3721524163], [0, 0, 0, 0, 0, 12083260590, 30484071694, -49652915160, -4219597053, 872055142, 7195822260], [0, 0, 0, 0, 0, 157246314158, -58521929887, -704233949, -20255346285, 24850835089, -35877685920], [0, 0, 0, 0, 0, 50221565521, 116055341677, 60179350306, 77506060850, -124291462676, -100220108742], [0, 0, 0, 0, 0, -16786536364, 156162555597, 69542153400, 89930346252, 343621809907, -142423076859], [0, 0, 0, 0, 0, -275775102096, -223424772982, -283208185359, -305750195639, -71071576020, -715292413392]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 422170626, 374481169, 362433004, -4349468332, -47610208, -369022402], [0, 0, 0, 0, 0, -509482866, -6451182298, -411643868, -640604609, 174063084, -5761245], [0, 0, 0, 0, 0, 116670896, -576341583, 7859165853, 649473891, -55159540, -380445512], [0, 0, 0, 0, 0, 22834767068, -1934549320, -298422082, 1489638814, 123392763, 6293780533], [0, 0, 0, 0, 0, 1112266537, 950799755, 95220546, 154748069, 39138805342, -4542663388], [0, 0, 0, 0, 0, 3364781249868, -375552658459, -809228004788, 1316527822005, -1557128008877, -12642802671016]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 4089104, 175969432, 143888068, 460091136, 3600076, 11047489], [0, 0, 0, 0, 0, -96905157, 56529578, -706105227, 200367031, -3468992, -11379220], [0, 0, 0, 0, 0, -16381964, -792403498, 21480614, 294964024, -3974279, 65078265], [0, 0, 0, 0, 0, -3609657261, 53197043, 452354638, -140921983, 613696540, 265976789], [0, 0, 0, 0, 0, 471300027, -249364585, -12583829, 140805059, 4261841514, -3291435660], [0, 0, 0, 0, 0, -994168971, -295698913, 266103274, 189129967, -3795649655, -5027590435]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, -6550698, -49289620, -18983822, -108923694, 387781, 8121826], [0, 0, 0, 0, 0, 6837032, 601328, -142806831, 23695558, -436423, -6823099], [0, 0, 0, 0, 0, -47206458, 157075537, -12681873, -65770839, 5316720, 3218897], [0, 0, 0, 0, 0, -514331440, -119088190, -8263031, 80931954, -24343276, -70311540], [0, 0, 0, 0, 0, -38949403, -39201115, -1231206, 23898823, 1107794267, -4575315], [0, 0, 0, 0, 0, 28448596100, 4426645412, 9135785654, -23493618311, 666342532, -243946629137]])
def B51 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -5579487, 16397710, 13356056, -20402233, -173500], [0, 0, 0, 0, 0, -2883852, -15112313, 28669022, 7414489, -484096], [0, 0, 0, 0, 0, 29749159, 54154122, 19121126, 47919013, -1461015], [0, 0, 0, 0, 0, 121634190, -27529890, 10205384, -48657899, -6052106], [0, 0, 0, 0, 0, -13738160, 123764, -6934778, 1898809, -303630082]])
def B52 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -117804, -3723193, -873479, 5546832], [0, 0, 0, 0, 0, 525677, 2264886, -7613143, 332552], [0, 0, 0, 0, 0, 1827626, 8165794, 2815981, 5963374], [0, 0, 0, 0, 0, -50244989, 8317233, -803269, 4389166]])
def B53 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -412908319414, 878020351880, -467543658067, -8860414923], [0, 0, 0, 0, 0, 0, 5398565878809, -594402724332, -5968044027017, 4436663835389], [0, 0, 0, 0, 0, 0, -3806627594568, -9555167594925, -14281707789353, -15859472631464], [0, 0, 0, 0, 0, 0, -260360193475736, -153756639294502, -62822656808591, 211701842767030]])
def B54 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -31148822149, -79301412510, 140079559098, -1243876035], [0, 0, 0, 0, 0, 0, 197352475454, -152710704817, -42556644146, 1255342193], [0, 0, 0, 0, 0, 0, -326881092279, -345668952247, -265317167762, 344475886576], [0, 0, 0, 0, 0, 0, -606745898886, -652885257320, -519008365326, -1630644629774]])
def B55 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 3655467609, -6510792316, -9693786378, -252352197], [0, 0, 0, 0, 0, 0, 8515740418, 10914584786, -4112506813, -268747294], [0, 0, 0, 0, 0, 0, 24139110338, -12259422176, 17262868158, 2836240185], [0, 0, 0, 0, 0, 0, -5918850207, 4436940504, -8344873381, 120344728147]])
def B56 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, -181621854, -436616149, -1180695066, -9336864], [0, 0, 0, 0, 0, 0, -829411266, -1738247287, 770446714, -8202414], [0, 0, 0, 0, 0, 0, 3209940233, -1503239431, 62948296, -104898861], [0, 0, 0, 0, 0, 0, -345828497, 263160082, 69062026, -14312205720]])
def B57 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -63213363, 5575216, -175277495, 2637993], [0, 0, 0, 0, 0, 0, -2896711, 233515584, 8511138, 2577783], [0, 0, 0, 0, 0, 0, -661524237, -15833337, 236709567, -90613357], [0, 0, 0, 0, 0, 0, -247404299, -30916597, 120234448, 2125670040]])
def B58 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, 7230569, -22046596, 24164505, -90002], [0, 0, 0, 0, 0, 0, -36477293, 18229237, 27544395, -528402], [0, 0, 0, 0, 0, 0, -46985154, -48450890, -30142454, 781293], [0, 0, 0, 0, 0, 0, -238091, 3292636, 4417201, 360286801]])
def B59 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 4080700, -862817, -5556988, -38195], [0, 0, 0, 0, 0, 0, -876123, 7735929, -1843864, -93186], [0, 0, 0, 0, 0, 0, -10029017, -2788968, -6930990, -94495], [0, 0, 0, 0, 0, 0, -454345, 983999, -1246824, 110630711]])
def B60 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, -2273060345585, 1087661025179], [0, 0, 0, 0, 0, 0, 0, 48848945467519, 102087505477668]])
def B61 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 397581079, -50749080969], [0, 0, 0, 0, 0, 0, 0, -1389647875145, -10886851364]])
def B62 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, -1999286903, -4272007177], [0, 0, 0, 0, 0, 0, 0, -6712754387, 3141549480]])
def B63 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, -634036416, -691964086], [0, 0, 0, 0, 0, 0, 0, -1296311738, 1187791195]])
def B64 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, -121679814, 73676787], [0, 0, 0, 0, 0, 0, 0, 148267517, 244869037]])
def B65 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 5686156, -12825053], [0, 0, 0, 0, 0, 0, 0, -20091046, -8907629]])
def data : Cert := ⟨⟨380445120791325851245957770591592162, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65],
  [], (fun a => Int.ofNat ((246559189386833246618002904424056640324661597900978563804178506125766182547381532401375450550187276207317814283652650455324211029827084755278420326266636746977779314197081955329444368375303264728466933589243385303130710521443833772276600850654553578594435450104159020577959827556337088664686750725798097347018714628996763997217196904531955224235745606259537563064677935957272835928764131748775863961660450610538673253079692387423690503364723281336208154946273942327100882095307553305154255380810056346205546864481509139453380899102712597619604140967474835712106802980941783860771491074115341620014897643481202688 >>> (127 * (a))) % 170141183460469231731687303715884105728) - 85070591730234615865843651857942052864), [(7, ![0, 1, 1, 2], ![7, 1, 7, 0], 1, [], 268045115157406905837706302257937514496), (3, ![0, 1, 2, 1], ![0, 5, 10, 0], 42, [(2, false, 8)], 409642900856911814334839690420375519232), (3, ![0, 1, 2, 2], ![0, 10, 5, 0], 42, [(1, false, 8)], 409642900856788579459102724158878908416), (4, ![0, 1, 2, 1], ![0, 5, 10, 0], 7, [], 314271089727546424853428682249396551680), (4, ![0, 1, 2, 2], ![0, 10, 5, 0], 7, [], 314271089727546424853428682249396551680), (9, ![0, 1, 1, 0], ![3, 12, 0, 0], 1, [], 140614593278501178834691642951641071616), (9, ![0, 1, 2, 0], ![3, 6, 6, 0], 1, [], 140614593278501178834691642951641071616), (0, ![0, 1, 2, 3], ![0, 4, 9, 2], 910, [(2, false, 365), (2, false, 131), (2, false, 41), (2, false, 11), (1, false, 9)], 243776828762639096951987257895458701312), (1, ![0, 1, 2, 3], ![0, 3, 10, 2], 138, [(3, false, 47), (1, true, 11)], 222300583371394348221933476438905716736), (0, ![0, 0, 1, 0], ![11, 4, 0, 0], 1871, [(1, true, 500), (1, true, 108), (0, false, 39), (0, false, 13)], 241231487690879102116264644711756595200)], [(7, ![1, 0, 0, 1], (7621), 4139, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 8, -1), (1, 8, -1), (1, 10, -1), (1, 10, -3)], 52872953417238650096396534196207616), (9, ![4, 0, 0, 3], (25227), 15879, 840, 9, [(0, 1, 0), (0, 1, 3), (0, 1, 3), (1, 2, 3), (1, 2, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (1, 3, -1)], 45303488161691697497811814056984576)]⟩

theorem solution : CWBounds.UpperBound 32 10 15 26284 := by
  apply MomentCuts.proof 26284 data
  decide +kernel

#print axioms solution
