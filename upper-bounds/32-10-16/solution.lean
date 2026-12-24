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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-229255154, 181238726, -1133300816, -3446000391, -29061655614, -36845287674, -439673176477, 364350157576, -1302908784497, -11779751781, -16062803764, -189961036275, 0, 0, 0, 0, -130436603481262], [-3207821402, -3082973715, -2991174118, 1927221597693, 37422069093637, 75647132709850, 580411433802427, 934704432721219, 953020504210615, 1415897892679573, 82865738247039, 300122074295714, 0, 0, 0, 0, -9469989960927], [-11105038711, 20680700711, 92897146785, 8482399760550, 128215530713432, -925562604371624, 3866929267698513, -5469979239727123, 7747010313442741, -3236236454979048, 1681472006883012, -25348720846973, 0, 0, 0, 0, -105342710439379], [-2242756065091, -4892311411650, -6000234093550, -2695702889489092, 15146384202818192, -36354387678541664, 38807424031903896, -48350649261413, -26060670379561884, 3662800669702478, 16470344508891444, -6676792033888057, 0, 0, 0, 0, 143699729495181], [416942040038564, -142400512928502, 43382638618697, -12160891954328792, 119042492263865088, -127944743217204416, -19422537569708792, -60799701215236936, 17492512399918916, 23783968251960164, -265149974803890624, 149843079287908608, 0, 0, 0, 0, -456874047794798], [-524142806018457, 1397078343575579, 4708278836760206, -92806369688571040, 294982303388230720, -73210985132281488, -53276848147728336, 513133415661468672, 166158912320054208, -458184489101273664, 83550573049340480, 98082951162118752, 0, 0, 0, 0, -201188208460505], [-1362688601146092, -6617601748548308, -6972830042702120, 74339393970909664, -219443905395437216, 614469818342441984, 817875553901287424, 213031227585762560, -179015339902273952, -317976904415017088, -622522309449596800, -132705083047853664, 0, 0, 0, 0, -201611022048714], [8378624842423897, 32594080143341096, -49058305790043920, 403665972784588032, -1372353879753759488, -1297700723804710656, -226275516783792896, 583916833331967744, 429432198659821504, -240607583799084960, -647479929973913088, -935075872091858944, 0, 0, 0, 0, 229649396801966], [-503522402396339136, 1431115395697478, -248727901446365184, 2977580179553412096, -3313686092401166336, -597024785061912320, 727631657527830144, 366459738233053760, -926536710231835520, -1120376206222000768, 1627353639565808896, 5774538431746994176, 0, 0, 0, 0, 148336709789031], [2628190359310799360, 2189407139335378432, 3264900974524174848, -39815604150740942848, -17129186709777991680, -2440704695171090944, 2111312261807438592, -50073977510178296, -1648767781377404160, -1215892260141782016, 550410963058734976, 9899495057990862848, 0, 0, 0, 0, 365352698237375], [-28655390561626669056, 160958844969410920448, -208804755442513838080, -12752224518077470720, 4421026228845734912, 3393674695292560896, -74707577148911120, -1462598297333313280, -185242329435843680, 1213402878912255232, 180051315363991232, -1811851970555286272, 0, 0, 0, 0, 1005080605540369], [-296200014027524341760, -4691246081862939648, 38382774164164493312, -20099022459515973632, 1031457114665583872, -572825372391366080, -1287670345715702784, -773613522167108736, 1943388771441735168, 2361441601214776832, -4427286671493493248, -11047782385871376384, 0, 0, 0, 0, -167725536093446], [30873834612549242880, 413516392091247443968, 312019480591622078464, 45581658696454356992, 9973454507241435136, 3123495444170570752, 1609718677831507968, -263228909805228544, -802798039939505280, -64846580039537752, -302870391824894336, -1670424386019576576, 0, 0, 0, 0, -2165733827727706]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[0, -107278434038, 428023707555, 44705749080104, -217506380709862, -297062837158381, 1715406809552678, -2935709704204393, 714061290723153, 2010616501679067, -1702618617196788, 675233198289878], [0, 118813065718516, -104010755248670, 572721243537060, -3251471723301510, 10262904406658866, -2216333940414045, 19978546275709768, -22230317835119764, 24474149097209644, -17603840560254780, 2165394469433577], [0, -400697935960643, 28484045480276, 225388576057142, -14224148594431880, 43920001483604096, -7703314477973943, -10068520198958818, 5127090170539992, -35561260902329416, -39056351128370256, -7493674356087362], [0, 584027900814868, 246948072757792, -1424648908252988, 11353393465934448, -5170116809881645, -46263911480517848, -65705516491170240, -88720405600272320, -17441450559711040, 16407184214510376, 20469065044315944], [0, -664785791262303, 7260121616096574, -20918837822938100, 8386715704963537, 25590600550430760, -310665403876847872, -36985882165097176, 168736987179871936, 135129743042737856, -11149129871774802, 34848067416216896], [0, -16770479796300488, -49980897826544584, 135456466425504832, -185001024176401856, -747885522124001792, -196102498571448832, 108060299667973456, -31314173858453192, -231724647349741088, -541325971629816512, -71407616739584400], [0, 15983082060126014, -4016121489197567, -11840038215156722, 114017841271192256, 11697686229278980, 81038860905290096, 255019470943233504, 127480693778075824, -270202891744818304, -106145126843117136, 1347647785174344448], [0, 8366806387068480, -461863315963068608, 1185593557203927552, -1447026198179619072, 141908289034123648, -43445601346195992, -81376982845542688, -7717805015413265, 146751927180329024, 545461537408482432, 221262485620323456], [0, -1191383622019112192, 2484222665265975808, -4441255656638213632, -4145880533731614720, -520536034399716800, 106239202757587136, -1283434190533834, -261015665479377184, 49863705087573072, 731328341331203840, 423938820926889024], [0, -4847378687988140032, -44653441715980427264, -20929655061312884736, -2818316117737758208, -341355880782752128, 232258931186646944, -44983829604457064, -212920037430406656, 173386815582645312, 308220797062355456, 55670765895865728], [0, -60561237131268104192, 1435507403196419072, 9943685139841859584, 7341891387340598272, 1509777534209405184, 42030760590155752, -4542514581536226, 181887042313540992, 208634778849916544, -500089294990937344, 159198416565986848]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[0, 0, -674033617, -41011974218, -1071382037801, 10023795416192, -55821335670554, 151380158976435, -181999975553751, 106878318482985, -15712836332494, -2828687156427], [0, 0, 195570592494, 86780290338480, -386392170892188, 335736039160776, 973803465456030, -823132419857784, 160309543178229, 1820200070415102, -658052293947908, 181814033709877], [0, 0, 1347690216968, -11754078224038, -264769529957374, 1809298702406082, -2511212841562371, -855665681986025, 187834102161162, -211860704084862, -1901799434362502, 750236357879169], [0, 0, -41912311501355, 508448672742988, -4245433919776886, 15402611279077246, 14814565329348764, 9429876576192254, -1123617403525428, -9992449191988040, -6915341509309811, 1636616135582089], [0, 0, -1217850325590744, 1542713228399300, -3483178460810117, 1779643865967373, 6128245429100301, -28596890339876620, -33249312548769288, -12807211599452598, 3034587894822603, -5197340779052423], [0, 0, -3973936933823274, 13364242430534414, -40832559122706552, 61091509938097096, -20320090419977564, -2939572358777839, 12660471034162964, 19109999680962516, 75845237238124704, -38403779009830776], [0, 0, 11818412607941444, 26752570070002244, -53373716608598488, -54051633323603600, -14453439453502508, 17205218838790552, 26359522075895760, -13265042635667628, -152754080551129440, -314408368744582976], [0, 0, -92755841567332976, 297744788396239808, -676314220369404032, -297193639001322688, -48329690117303952, 63834992718293336, 3220972782362390, -91273724396394480, -56191024209022120, 224886836134433888], [0, 0, -2256419306482265088, 2053320854559839744, 1101698720161033088, 186694216411616672, 43426625023832768, 17658762294331498, 47934218924918720, 58057116646123056, -90495128644456896, -84716304267328192], [0, 0, -3499383734118486016, -3328029588351234560, -956601699672700160, -175967258511257056, -20121150592179200, 39141163695677064, 46945159406467928, 4016040452614404, -73765140549568176, -179401848329403584]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[0, 0, 0, -64193239638, 1325125998144, -8923191744248, 24266422476318, -37787308179236, 35736747477462, -22624554594182, 8144001647100, -1138013076115], [0, 0, 0, -1288393246953, -5630857897110, 17821350064153, 14173146881906, -84863684722881, -2504956094646, 116359442897234, -78530389659958, 19901695375258], [0, 0, 0, -64159142605947, 69342483088029, 265258848070941, -464237137922112, 121147551737898, 482524818302638, -199598464098455, -420678147477942, 192903373687267], [0, 0, 0, 123277707947543, -129953861015762, 336444063207692, -181167394114645, -1023285475225363, -1591009277871125, -1502255877752422, -997917134254158, 80824992839388], [0, 0, 0, 2767885871223242, -3217494559968595, 10978296036354742, 2611929068820313, -152349354891879, 174400564582384, 109190768259349, 3811232693266034, 1350724591820558], [0, 0, 0, -25875029935844, 269466101500678, 364478551746755, -13160847905667030, -8435165335927045, -770549781673156, 2038402229450250, 9017785506253652, -3279490678068730], [0, 0, 0, -600743078024696, -11742411841798686, 11267340440936678, 1894999785420834, 4054637345296771, 8328511982559065, 172709322051900, -18491485967449484, -70438074980973832], [0, 0, 0, -73889896828363232, 101813670725722912, 42107776297839328, 18408065586027148, -4807033581719673, -13033675881782846, 1391664950296356, 10964027262818234, -13804550795936430], [0, 0, 0, -272366811262174464, -196927007907371424, 744410734352921, 2058803844413710, -2661496212750118, -5421823515431764, -8059704205714735, 17798379345061778, 29839712069755444]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[0, 0, 0, 0, -50505680880, 289431873750, 653910502393, -4717276439207, 7528560315786, -3760180448425, -92264031153, 394623742498], [0, 0, 0, 0, 1704011559845, 1764001379737, -15935066760091, 14373146016393, 5995604251462, -8405622377186, -1741034713645, 2260772673344], [0, 0, 0, 0, -19696996377519, 49759209111967, -50086449797991, -34199798034206, 12407985586222, 64878447425685, -59838202210769, 2647916231644], [0, 0, 0, 0, 4149214673311, -30829650779055, -94279836114593, -147797130491333, -180736000947473, -197640663034750, -117595741840776, -50045731155037], [0, 0, 0, 0, -484342496191973, 1264803607834600, 1067742881738682, 803798561892716, 124423393583428, -594157074845418, -821306326019793, -1377638001337798], [0, 0, 0, 0, -1139296403628544, 3592359391709022, -1446977687737904, -1207779117559263, -976915045320024, -571951898806712, 4414464482958648, -600826838154116], [0, 0, 0, 0, -19944810025828, 3149418954245662, 2256729766519843, 487346310321884, -1190625595449362, -1664080064627916, -1313231994478956, 6324985943438533], [0, 0, 0, 0, -23407598107433944, -6856764595140354, -505694687723148, 1612614757178703, 266160263403337, -1470668100647013, 101863926674790, 3080898136687952]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, 0, 0, 0, 0, -2252249500, -807471974017, 961184802655, 1208476962984, -1766126071485, -45085227135, 458620493289], [0, 0, 0, 0, 0, 212637917964, 506024552284, -2854157236654, 2659991369884, 237953507860, -1401958179105, 643150755818], [0, 0, 0, 0, 0, -5371904518108, 10847560012176, -2102940016638, -3049694047537, -7333730994726, 1940184913479, 3464696851186], [0, 0, 0, 0, 0, -5549659413157, 43759593951432, 49222774364613, 55397063522296, 47534997580521, 34492217462729, 14329444137089], [0, 0, 0, 0, 0, 100781157492979, 143017693090888, 192499220348470, -56960626234138, 24475345722206, -404390117061041, 53448480865054], [0, 0, 0, 0, 0, -384568392448748, -388323490262421, -14141642925752, -222425576109215, 298140264685690, -48650780192391, 1073485175460352], [0, 0, 0, 0, 0, -1562280834331929, -244499926134030, 160505040673475, 222012208552266, 190493141799186, -508498243042982, -675957548263698]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 0, 0, 0, 0, -446934520165, 649588603589, -3340866613, -224704585669, -1743605112], [0, 0, 0, 0, 0, 0, 769530483255, 893235082966, -2464158028197, 1087739983805, 67592049678], [0, 0, 0, 0, 0, 0, 6348228739856, -18453858998529, -32664300825172, -65795673587478, 39606204649993], [0, 0, 0, 0, 0, 0, -102265010445246, -67858143354071, -54086739354422, 8395863229115, -45885158536282], [0, 0, 0, 0, 0, 0, -104826697827022, -23025754240400, 27645314586787, 139501492637497, 260619755707308]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 0, 0, 0, 0, -165848496346, 61746968731, 102242475122], [0, 0, 0, 0, 0, 0, 0, 25657290532, -234814842601, 183429907935], [0, 0, 0, 0, 0, 0, 0, -1064663018712, -995679179659, -1125682740550]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 0, 0, 0, 0, 129774014093]])
def B9 : ℕ × ℕ × List Vec := (1, 0, [[0, -108555307151, 429689740533, 44773435925150, -218097364105718, -296960196118771, 1714977321343213, -2937784626401384, 712384373878459, 2017456497460551, -1708031662810884, 676696032634363], [0, 119418070465813, -104154700643975, 570039252648799, -3189447146972015, 10020122264085412, -2232218793795620, 20012919263490044, -22003442889528372, 24473780696093812, -17396477315285852, 2161591859359590], [0, 418781019520202, -24054974028384, -262945425059168, 14725151576382002, -44668698283150800, 6769886395541305, 8310561984173266, -7346732185918209, 35238694232633624, 40122982849979408, 8032335237248411], [0, -565732937581716, -235536005316053, 1388146771387342, -10460115408259492, 1948100063566456, 47756174590710896, 67773077673593096, 90761892102303264, 20564411221321964, -13461676135001472, -20247061541127112], [0, -656781147778601, 7369108604132926, -21208547314084628, 9126966266840496, 24975421876357608, -310540738243122880, -37841365458062104, 167914114658311840, 135019207180042496, -9985173921607364, 33522282489479696], [0, -16647768759128116, -50981623162249944, 138065269173457168, -187277881428392096, -750418846173158016, -196576625370982976, 109721171955427728, -28672843139000472, -233437132923787488, -542134526020095424, -66494938134106152], [0, 16129970268836810, -6094219670018305, -6784445836895837, 108094855611986064, 17753062712797128, 77242995377257024, 251693379861812672, 129019940636824016, -264644840546465696, -98438959389333984, 1344720532310582016], [0, 6947323320105665, -456774882831330048, 1176046733210738944, -1445152006988942592, 145694667005497728, -45296934679317608, -84870672088806560, -8405438946705052, 151998803436448096, 548602195279069760, 207392017761484352], [0, -1194774479786667008, 2482117590626795520, -4457341652249788928, -4131367636338472448, -524426609274046016, 104466458781972176, -311168320830934, -261485375462526240, 48549292547756000, 724191759834807424, 423828040130264768], [0, -5048392851402583040, -44733720569776128000, -20876305173642100736, -2770608448986014208, -334246342043747968, 230020576601706848, -45421150450299400, -210836370778418208, 174849068513672768, 301847810010323648, 51650040782599720], [0, -60455230057021636608, 1661563787425701632, 10050902107368720384, 7364739273687996416, 1510487823146658816, 40951440417964336, -3001232810279938, 183517632627265344, 205755950698161888, -507879023204575936, 155364994639645024]])
def B10 : ℕ × ℕ × List Vec := (1, 1, [[0, 14177803981, -3947593326, -1877397785073, -1179966852485, 80954862665713, -247467133450022, 345156544398293, -196779807180864, 11646100355508, 31905573100597, -4890697791824], [0, -446641451753, -149281875162, 48640977305935, -544516775292326, 1641169348324160, -1182240831726121, -929296141854143, 381916247906304, 519680016002806, -1057332345650115, 488473634370990], [0, -7951387810928, -18916112838207, -333586587221812, 1321686991449478, -1161351555924713, -1644857771013066, -1811805244026953, -2113331512926532, -4432160336387030, -1394008814389027, 1330764684098788], [0, 32089179415775, -54902707063222, 17825380247146, 1365502137361536, -2041263273424176, -9497469694535036, -363703454277037, 11686084022754016, -4021906285589777, 8910052067163750, -871414169533502], [0, -26626481641429, -703436966159508, 4207415348146636, -12062301688773398, 11298199329215174, 5512865595278380, 1539935020495442, 235183166766756, -15019485991696226, 1703761701825568, -16069678912490526], [0, -665656166826351, -620077547171382, 6603161687672736, -10530487008172252, -15084471674141678, -17679942066233946, -23609528400670920, -21892068886083468, 16151755108591320, 12048059111518752, -23410938894763532], [0, -4938980150681640, 1026834722446524, 29211442984266360, -37302247288023048, -125109602773496896, -45437204697237688, 58632202029610824, 81403589987460496, 5140240782739078, -181798157508754784, -85206903590334416], [0, -37131548765918160, -24345476999183136, 268282374098350880, -532836952303143424, -188444663547042368, 15805451524761184, 44907362283158856, -16094126083559090, -53079592049346400, 93654005324941744, 407869956978705216], [0, -264962331623109280, 2133275736900127232, -3399909797772013056, -1608912219280006400, -404648137654308864, -75771241023518496, 511171471270720, -22460155956899668, -105977502387293360, 77707449307925328, 21089247775696724], [0, -2475369598187078144, 5322840779833702400, 2909389030764847104, 1215027107992969728, 399607402127553472, 76355206028699792, -31487598992088976, -16584738842835404, -14460051669418448, 30840032280318980, -58512101814941376], [0, -14087765423262849024, -5328734687677071360, -2224805116412100864, -82379718861296224, 127621471688554800, 43973138399885096, 15735488694174660, 58233353886901056, 39118489148814544, 34447683616901068, -189802459148698400]])
def B11 : ℕ × ℕ × List Vec := (1, 2, [[0, 0, 11270722396, -645939097380, -3113386219654, 34168198210638, -97840914939870, 126285089975451, -81950553384293, 21583577728288, 1662838869932, -4671472233552], [0, 0, -84140777010, -43832374251960, 72856756427211, 40420879931318, -100580004724210, -152490101550827, -6823103565575, 391684762687344, -232587416942353, 84034158876942], [0, 0, -2946872505382, -107590781327908, 274058937075992, 140539483380150, -836755178145100, -235856401515234, 546611194982447, -481215970970725, -124166873766218, 152846263636306], [0, 0, -151221133167444, 1027814650265727, -3018334855615076, 2976431590794211, -905980366004609, -1542711042562398, 379407948377099, 842005911499755, 1741839488733262, -1235437314168141], [0, 0, -116484244852704, -71153675171743, -803367577143790, 2059700903942852, 2432538841232256, 6225436400459164, 8206989178334682, 2643780669029094, -424079219959377, 1046746209102765], [0, 0, -132210184852691, 1116634481769448, -3582093560527044, 7795116827680245, 4028362685481698, 439826545839388, -2882553740789070, -6337022170176695, -11114263043896990, 4099274862532382], [0, 0, 324340373386445, 22210325598753736, -43337257546017624, -48018826671930536, -18265486891182388, 5680011129148417, 12858347990701114, -2309789215168446, -40655580552750168, -40014642551628664], [0, 0, -2759513336210290, 26788853605032532, -49330817206384672, -37436877987280384, -14660060013587076, -1195936657178188, -2428942096558316, 3627691797061417, 21356155449398864, 97033313143345328], [0, 0, 88654290558520544, 544725176644046848, 234252787752774208, 48278490674970464, 7277671922780714, 3004243238178300, 7957730476074600, 17268875086709520, -561112498748417, -9333835572107174], [0, 0, -1502939634049585920, 189657422310388288, 128159231821439744, -7909338669320894, 9771164663769896, 6445359846483185, -10159455655149924, 389244169956077, -14249749471874846, -28575784168836180]])
def B12 : ℕ × ℕ × List Vec := (1, 3, [[0, 0, 0, 6314300010, -388594465502, 166580173779, 118424965970, 3222889791482, -6338562418792, 3655978374065, 755296373750, -909511161216], [0, 0, 0, 104794037163, 532646127257, 543714999260, -8778335743430, 10653390562499, 1664658388059, -5804323088207, -377925223840, 1233534882557], [0, 0, 0, 381742443255, 3732482433311, -14545374494866, 12026414791619, 3782022810209, -4226696009444, -16752652799742, 22395478142215, -8574549591673], [0, 0, 0, 7560830128308, -86091910723642, 200748674112614, 11911431853139, 19882928035253, 60142964767587, 20162930899188, 128410977059429, -85850430220077], [0, 0, 0, 70243748882086, -114358707978660, 107451705815003, 41098197975328, -64557393670296, -158490672989507, -191795004339319, -41472662682158, 144768092915656], [0, 0, 0, -477330629041180, 669617713556403, 305084531993368, -1279246540416099, -1141915337224343, -796536346005672, -571660951557837, -88443210767518, -1266669763631653], [0, 0, 0, -945940813710813, 464021351999699, 898520659002461, 2493609685781600, 1471550799026875, 58775089208727, -1246178228025550, -2867354332532464, -2301141875104315], [0, 0, 0, -2373137040848092, 11236858267145878, 5670200049596563, 2369987868499610, 680703095720839, -645195471035053, -3599239203445, 2417869777546110, 5431637982770154], [0, 0, 0, -50463945532726688, -15967756488300546, -2546693983045568, 105361629199220, -319834116861897, -1303129833891772, -1628847353230872, 4752446306137785, 11366809900859964]])
def B13 : ℕ × ℕ × List Vec := (1, 4, [[0, 0, 0, 0, -88177808504, 52800352924, 609960557858, -597947106671, -889356417541, 1257839330653, -182923691941, -161671151533], [0, 0, 0, 0, -58458543693, -115501102671, -271524925910, 1594476652672, -1365068047914, -38096594354, 215238478786, 41840907832], [0, 0, 0, 0, 498265889708, 1573523082397, -4497707228365, 961974657405, 1236339933997, 3042473551779, -3560124658584, 613218829767], [0, 0, 0, 0, 793302723921, 2985179067460, -6107765351148, -3106278307210, -1485201659190, 1260709397573, 8426620359128, -2568324855180], [0, 0, 0, 0, 543816510601, -28935655657213, -4042244416612, 4990409453898, 9785681912620, 13124865022324, 7690012267648, -3872360256490], [0, 0, 0, 0, 2952793122011, 47570098890302, 41447683688703, 53071199594874, 49044936219266, 31421547858141, 15450494447454, -68796456428789], [0, 0, 0, 0, -262023957980111, 222614035187537, 174286075260873, 185328284517442, 249962166242711, 310293043817338, 380713258451349, 796071408033859], [0, 0, 0, 0, -3682633508382376, -87867111649736, -517832215567693, -169225353852830, 8292021746819, -223163859412610, -274680090575183, -819042997860633]])
def B14 : ℕ × ℕ × List Vec := (1, 5, [[0, 0, 0, 0, 0, 8979514909, 46270984472, -98949615762, -113832012443, 213874793897, -17053832356, -46681657442], [0, 0, 0, 0, 0, -48735249728, -72858813822, 366767726372, -465062840479, -49923107252, -78386043984, 74935935686], [0, 0, 0, 0, 0, 741000982920, -544027471782, -794553462288, -396553267548, -385350334263, -449984957478, 653353058503], [0, 0, 0, 0, 0, 636974283358, -319667100287, 933454657181, 942256349213, 765979236933, -2022192780479, -222479662408], [0, 0, 0, 0, 0, 31555957477220, 10642381317937, 13122290983593, 2792096912878, 6793947767898, 17446830689547, 6748557360708], [0, 0, 0, 0, 0, 4291845885038, 48499529438701, -6848258785264, -8433489530878, -21015141678029, -20850459795324, -4685684546366], [0, 0, 0, 0, 0, -99388622287184, 71688586302204, 16050884217802, 47170498082159, 76247827044546, -12626093779850, 256839849639653]])
def B15 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 0, 0, 0, 0, -6740331373, 65079000818, 5498573730, -65141843436, -4188436963], [0, 0, 0, 0, 0, 0, -57263373415, -15904094737, 79592270160, -2901067289, -5353702406], [0, 0, 0, 0, 0, 0, 183629972116, 17541310504, 113857391069, 29981153387, -339775972439], [0, 0, 0, 0, 0, 0, 370949294644, 484712344908, 407346632126, 454392208113, 402095900667], [0, 0, 0, 0, 0, 0, -9830400131080, 8331215860162, -5467087958647, 9258082402838, -5897756767251]])
def B16 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 0, 0, 0, 0, -6943206466, -1542654129, 16623020196], [0, 0, 0, 0, 0, 0, 0, -20034082056, 21226099999, -6398129583], [0, 0, 0, 0, 0, 0, 0, -784982752934, -863896482059, -408048039471]])
def B17 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 0, 0, 0, 0, 14226883379]])
def B18 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -663916016, -39868372425, -1076272364114, 10008654119112, -55766020897020, 151297807671186, -181991641313180, 106934154658485, -15725999511879, -2818784302291], [0, 0, 202744018671, 86750907253583, -388120343181025, 344852649951935, 962136845976150, -826781392754725, 162483507867930, 1818842939423039, -665946663965025, 184295247288348], [0, 0, 1331647564822, -13320724045787, -258221999533592, 1802663323473180, -2522027830271708, -844570813023841, 186595251583069, -233195815726508, -1896709599754348, 750219184985440], [0, 0, -47142419150906, 504086276122810, -4264793481102402, 15479487561679344, 15038115949431532, 9388003219248626, -1336427092918883, -10207053156456478, -7103189878457631, 1670219163441710], [0, 0, -1212882039182733, 1511014001420525, -3348090100957148, 1429635035223464, 5912640673167720, -28757653892675504, -33244382576691016, -12668089509132490, 3000855836493568, -5138682899487203], [0, 0, -3966908716216644, 13370780462193110, -40943002181083480, 61489685728470880, -19911830102082944, -2980809744776776, 12230990752699710, 18569062357036384, 75443298481320832, -38425939999348000], [0, 0, 11936209666399562, 26637042031742988, -53077580349683528, -54429117251497784, -14643126616445330, 17106254690716020, 26341754799784740, -13296096884727692, -153313993970817728, -315295042413390080], [0, 0, -93027603170495072, 297714302117956160, -676125087248526848, -297499056368020992, -48619754829864768, 63752181611519656, 3387441570392144, -91033089889795680, -56433241932618304, 224087424468853184], [0, 0, -2257551094267801088, 2050919150013288704, 1101503310010409344, 187051951192241984, 43634737697707688, 17674869765908692, 48022700288867888, 58270050747235752, -90325149989465216, -85509233255051552], [0, 0, -3500032512196015616, -3334119743839802368, -957587798207444992, -176551601656186784, -20777753958746668, 38930147412921864, 47152744974438240, 4430610748726255, -73292013853976816, -180028681109929152]])
def B19 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 11527642443, -676399733658, -3132417670586, 34577397500703, -98703703739906, 127204621460683, -82733620235746, 22331166854510, 1284940090399, -4627390371939], [0, 0, -89990403780, -44991977833404, 75570354413968, 40657127362933, -105518323633899, -156156798175410, -2328995661587, 391993337012463, -234574741863163, 85502746712525], [0, 0, -3196148213332, -107655044296385, 275185827121998, 150602794267457, -858422583931111, -240572849567933, 558603513065725, -512863178296441, -124337569921448, 155132023084375], [0, 0, -151968149552818, 1029610602158858, -3027484992901555, 2969078414780662, -895297846838784, -1518444608683596, 417940456840029, 888556949763908, 1780582645328339, -1249744972729964], [0, 0, -112266954260657, -107115966103269, -697230942461628, 1904575842147260, 2391699118819386, 6306492380515951, 8336676643739055, 2716064717057178, -315514051703732, 1032959432925531], [0, 0, -139574260156917, 1168601740849498, -3755618694619099, 7999864314538540, 4200591814765723, 596637555150748, -2696305024529340, -6204298317294550, -11176039295240954, 4113117916074983], [0, 0, 318556875289202, 22100398980229600, -43176619330416776, -47948831787044144, -18248325940958580, 5620398206455440, 12816395555838198, -2326398460876370, -40664309874646504, -40211618438065384], [0, 0, -2790065985085302, 26789676012669016, -49500552629017096, -37632690673435008, -14770937546784804, -1217646410234867, -2445465354637136, 3582461358190848, 21166970161314852, 96866743115504448], [0, 0, 88374183168551920, 545014233543808768, 234058996103297984, 47996519808666160, 7171381816571213, 2974454151081430, 7957923776377360, 17347793742577648, -471611627391289, -9136795436931084], [0, 0, -1503088011936367360, 188900973834601856, 128041551783616256, -7760139016493919, 9852813785837586, 6483434090295739, -10159590887102136, 331670915045808, -14297356906129502, -28680530001155812]])
def B20 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -131531441, 18989259344, 326135709042, -141888024558, 191355932551, -3963561521144, 7087556941868, -2707864463878, -1784221358305, 1233668783331], [0, 0, -257274735, -137413518265, -851785713563, 96169189138, 7068612393427, -9275282107555, -2735628729152, 6949553319419, -1035566132288, -1185104302220], [0, 0, 2022851962, -2015344021343, -8859310929116, 40952948078878, -26104044150388, -1989812017712, 9746062304937, 25402945922642, -3551163865220, -630102142926], [0, 0, 7957524573, -4944007809713, 28262815293196, -30993570171301, -7421012497062, 22438892523468, 11045280440412, 43609536734444, -45882827717081, 28189316386247], [0, 0, 595519995386, -3467601015382, 34841687038715, 38445248339965, -66418514728786, -81581237836685, -119950251831335, -94443205821225, -121288744710692, 49870694931154], [0, 0, 18133436637035, 71895774330776, -275424213981292, -646928962010923, -759280075703672, -408736574015071, -46725842256687, 184883239697052, 225531805186996, -197685951633897], [0, 0, 158082951430669, 433511149287539, -2357128617147314, -249162900612765, 408997366201828, 601917462361783, 61057552634277, -163225681396061, -1506447674772370, -429552800796443], [0, 0, 889739363467524, 1628514800119123, -6499125476197809, -170235548896081, 750510664802282, -778879389327589, -1350405941984456, 588973843805480, 5821323087536201, 16524981271456122], [0, 0, 13553999564509950, 84930752469926192, 16376059500116272, 4986987600660456, -367932074882056, -148613064809072, 767802294147679, 3607755411316330, -383477550420756, -2528703806294392], [0, 0, -222642820474999712, 37155939579907488, -7526578299276663, -977470742479898, -521923349016910, 524275749092654, -655540606178440, 1460162078114102, -2624175268426506, 6222911276571512]])
def B21 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 0, 2533449045, 53725201862, -84599784685, -412054897545, 774703944228, 317614141926, -894371079553, 94905640944, 147383236827], [0, 0, 0, 14409258410, 128661860552, -21732915081, -170033022077, -1080057984024, 1694367128008, -261536094663, -608044995665, 295259972684], [0, 0, 0, 1728283157, -502071837551, -758962120340, 2592100643165, -278743097661, -195205665514, -1379232694579, -8829312463, 516238085228], [0, 0, 0, -300152438428, 2067912792657, -3919168746545, 351745079445, 2818664123779, -309653620012, 2527558669963, -5245310600360, 2552148689298], [0, 0, 0, 8521929392, 3137282751925, -11925287381019, -2480173472157, -2854080049366, 1096195608848, 1671901586196, 9908575096648, 1481874701920], [0, 0, 0, -674800932966, 5708422864329, 5780606831017, -6291368804579, -9301756224674, -11316951656863, -6037060247287, 143830682958, 20213837907504], [0, 0, 0, 5481166069946, -35536712624711, -77516308459248, -69870565828570, -77716913742931, -81561012991319, -83530233860669, -84576203521887, -95131422069351], [0, 0, 0, -44822036854461, 496154885759477, 75175279399306, 101100202771593, -31129968549090, -28420606169287, -92633003296952, -3121898423333, -189523035531936], [0, 0, 0, 17459095061336866, 1574027573603158, 145768623304610, 340680965453291, 192489903762656, -209732822445109, 75160996458051, -216296806522281, 197821744304322]])
def B22 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 0, 0, 803145668, -1608281368, 8959337617, 49558741546, -118613627018, 63936119031, -11118023154, 7883558957], [0, 0, 0, 0, 4217038429, 12806227005, 14685559872, -113782553074, 15687836602, 119687305178, -7245953408, -44086040229], [0, 0, 0, 0, -11900355245, 7262914663, -208305796924, 140765006171, 93798288609, 103232677294, -29623739019, -113212194245], [0, 0, 0, 0, 6715558241, -26636084823, 54451539749, 70131352807, 197916702195, 164577455618, -499746259407, 429410172615], [0, 0, 0, 0, 4972106609, 603759476743, -452178001763, -243545208993, -180794324079, -98082191799, 51033574501, 314800445178], [0, 0, 0, 0, -1245732351168, 2095113410699, 1457924104337, 810032613440, 380895626265, -33380384784, -557267490171, -979035445799], [0, 0, 0, 0, -5745719037036, -2419441638952, -2187785546477, -2634388101360, -2329874958219, -2407256083058, -3907965821741, -1904163787687], [0, 0, 0, 0, 98221016634341, 18219528590864, -562505457778, -12594784396158, -24027869647661, -41391621739092, -77232528865909, -61222155559166]])
def B23 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 0, 0, 0, 180700351, -1680247428, 997059755, -18348887028, 16941213912, 357908713, 1693427058], [0, 0, 0, 0, 0, 415711765, 7655239033, 20259488366, -13861922256, -15687133669, -844396561, 2538116112], [0, 0, 0, 0, 0, 710211679, 34225344046, -25222891060, -10469840350, -6638644792, 3542701209, 954431708], [0, 0, 0, 0, 0, 2892342428, 57191781616, 37533433655, 34012548557, 45653591381, -90447891810, -34729654960], [0, 0, 0, 0, 0, -89438796723, -10598121948, -25149282486, 9522844883, -7784642207, -103588080617, 216790833039], [0, 0, 0, 0, 0, -83350089473, 122152401208, 117636463836, 110334672327, 113845873112, 192912210861, 76651221049], [0, 0, 0, 0, 0, -408187729964, -29593669654, -27084037750, -55746768067, -39147898670, -14960118719, -179095097519]])
def B24 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 0, 0, 0, 0, 394932543, -679970921, -4190749153, -2982422702, 1077163], [0, 0, 0, 0, 0, 0, -1419827761, -4731919898, -2044092816, 3763164864, 219411164], [0, 0, 0, 0, 0, 0, 217129623, 5496288851, -4212442917, 4694812243, 174596699], [0, 0, 0, 0, 0, 0, 25154704164, -4330914813, 224081133, 4004541270, 2780619423], [0, 0, 0, 0, 0, 0, -5682581341, 1667831203, 1186410891, -2778909748, 57911302973]])
def B25 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, 0, 0, 0, 0, 359198919, 1536199482, 967022255], [0, 0, 0, 0, 0, 0, 0, 1903213870, 705415085, -1827559441], [0, 0, 0, 0, 0, 0, 0, -3317957125, 2374059586, -2538951386]])
def B26 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 0, 0, 0, 0, 1578802567]])
def B27 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -63615177376, 1326268590172, -8928603692769, 24257447956405, -37752202627792, 35717250697188, -22653081710477, 8170872820891, -1146613029794], [0, 0, 0, -1282249390979, -5600220387274, 17683413380069, 14275526973154, -84725685531174, -2529895136395, 115927931109814, -78374630326217, 19849899241487], [0, 0, 0, -63825465572366, 69010879657956, 264527986283287, -462395754919669, 121198445703089, 481933651811886, -198449683594830, -419725902654876, 192730605471051], [0, 0, 0, -118987949231485, 125252982097192, -320548712138378, 168755017361478, 991150869789534, 1553448138001038, 1472546952159956, 987632167820134, -80091948944875], [0, 0, 0, -2840752920024451, 3309714672621504, -11291278867236300, -2815950741895678, 94973336492869, -155222472796253, -68466714230884, -3810118609046420, -1423953728526764], [0, 0, 0, -27337739537019, -205530270679594, -607588604398167, 13028110960376194, 8428755999068462, 828585859813992, -1962388528758688, -8976014664044301, 3214484781643125], [0, 0, 0, -476770831613329, -11888366626599724, 11193261289912400, 1839342463764372, 4057561471040858, 8368082710914767, 196087810220613, -18461061829246068, -70329947078046320], [0, 0, 0, -73912957102329632, 101886490528748400, 42143515526819272, 18448496647416728, -4761787117690335, -13005356235895796, 1350149410483070, 10771781337023044, -14177642425498054], [0, 0, 0, -272552558751392864, -196833969235880160, 718071490632496, 2073285649436689, -2672262383923618, -5452385039528935, -8079716902006346, 17727011587973202, 29809746251149612]])
def B28 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 6336107560, -387937535740, 166938252901, 111900451278, 3229312948338, -6335050671386, 3651220750004, 753499912074, -907671383764], [0, 0, 0, 104556502779, 534138366698, 545412300976, -8776935900815, 10636691395701, 1680217739186, -5803285635198, -388637556107, 1239856967252], [0, 0, 0, 381756742363, 3725228444977, -14520398221389, 11999346278235, 3801144734671, -4222601848900, -16750701759616, 22392547258876, -8578280356239], [0, 0, 0, 7149219908340, -85176504797261, 198931563572875, 11544341986158, 20281750047029, 60857053926416, 21286138325583, 127673073435260, -86512363174915], [0, 0, 0, 70291381909114, -115497174324025, 109366358678387, 41813512806682, -63848518663240, -157611145089399, -191573203831631, -40632287966341, 143645272019853], [0, 0, 0, -484105779082821, 675575605233130, 313319862842000, -1269275066299524, -1137805041030184, -799608831211557, -579806879356387, -100091687238491, -1273659123537838], [0, 0, 0, -933957725101480, 457138491167049, 880859492969898, 2492955503846804, 1480272470306201, 75779414092535, -1220147022927654, -2840875053939116, -2261474236813404], [0, 0, 0, -2355512874165698, 11197267438817076, 5672328681421261, 2381213169681004, 690479061695309, -634190601064040, 2580965463389, 2431020520154445, 5446048456394428], [0, 0, 0, -50391332692497424, -15960161113989032, -2541544950243733, 121828413628809, -301579676008227, -1284978129745229, -1612952968210981, 4761660291894243, 11377225403242220]])
def B29 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, 2525888035, 53617078848, -84590424512, -412015252547, 775035955110, 316533128556, -893601260754, 95054306012, 147130572889], [0, 0, 0, 14396668471, 128763467462, -22217003776, -169971268161, -1078528193010, 1693967809180, -263118867967, -607752578612, 295635083457], [0, 0, 0, 1712897621, -502479259689, -759361154259, 2593073743629, -276873989741, -196372876003, -1379498020634, -10875856978, 517545996333], [0, 0, 0, -299841192043, 2066416909183, -3919321675005, 347482649244, 2819362401553, -307214980252, 2532429547632, -5240014901434, 2547382847748], [0, 0, 0, 8681976498, 3133453918263, -11943243055478, -2501757260373, -2887798509592, 1067580040688, 1653714746962, 9929028393291, 1530023133961], [0, 0, 0, -685026883635, 5781621863630, 5873474685003, -6282882758017, -9308256861545, -11363847624813, -6074588259314, 66754157007, 20230980884439], [0, 0, 0, 5319560020486, -33436367365648, -77813355300391, -70013537832211, -78587300695937, -82517496072997, -84826768158624, -85583525113105, -97113099987923], [0, 0, 0, -45203896909684, 500035348121402, 77204343336050, 104338785346678, -28283704307539, -25230894774439, -90079368956769, -44725296755, -188674722607105], [0, 0, 0, 17445132042506600, 1572531407700676, 145539434611261, 340059621938808, 192345067663009, -209588884865274, 75487315470471, -215504585241901, 198800857692543]])
def B30 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -43198288, -5348079246, -10527399550, -19121537189, 73001303440, 48902686906, -118207597875, -389216811, 30360997917], [0, 0, 0, -443743844, 1933323165, -21712940033, -61787102817, 148564872024, -73966214132, 66538061115, -13460255831, -25293702894], [0, 0, 0, -58186514, 4171986029, -28742251526, 139392310159, 13937268071, -160426299639, -57352155275, 8182379266, 80257120025], [0, 0, 0, -737613180, 51312224483, 100508019615, -248256460624, -129030283140, -106960280809, -12241660180, -505705609330, 315917498809], [0, 0, 0, 12574783485, -85943605141, -468103831689, 440674243034, 123220237681, 295903222660, 118771083133, -550829151425, -217419905155], [0, 0, 0, 10565705560, 303113510303, 1083665476244, 781658781733, 667360947145, 707037396866, 670668209909, 19494297133, 789422224770], [0, 0, 0, -53840391504, -524592135257, 1443050086999, 348141686446, 127197334113, -436965733693, -598598241007, -683798744756, -1314222149103], [0, 0, 0, -5671346245886, -16995014241824, -188388347637, -582695215507, 91480205101, 648966979799, 2410065896867, 1249683250684, 4700081079020], [0, 0, 0, 2873998623939906, -884334316312891, 48507246540384, -48190502531973, 3009149009274, -3953378598129, 94230889690901, 63105624702609, 201603005104979]])
def B31 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 0, 345149843, -192380549, 995348390, -3657170531, -11665868706, 14215316517, -104716077, 416700695], [0, 0, 0, 0, -32321162, -263366410, -5330208728, -13547588032, 13123750411, 7723730473, 490951985, -2217057817], [0, 0, 0, 0, -119892181, -13074045, -19748361775, 16833327845, 3466367874, 8692560690, -2904076957, -5221244933], [0, 0, 0, 0, 2710774033, 2575805001, 40246354463, 15085441578, 15211691186, 14880974060, -27498522273, -53488995828], [0, 0, 0, 0, 2269054763, 17802259587, -11015331383, -7523898337, -16670961297, -12488144307, 73721152418, -55553000920], [0, 0, 0, 0, 8902443237, -130566999096, 36853231420, 36785884894, 32225915634, 31346591249, 65523170748, 16467780319], [0, 0, 0, 0, -4417553354, -147489147023, -84850279694, -83311507167, -85790323232, -85650731382, -91549362671, -95827067348], [0, 0, 0, 0, -876514898906, -25689498886, 33483576515, 15638881999, 5720291884, 28161820887, 29463329065, -21739069698]])
def B32 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 0, 0, -42050341, -469857683, -791171819, -353595624, 2556556585, 55241311, 205282532], [0, 0, 0, 0, 0, 128953672, -261980344, 3607496328, -1070167043, 925699876, 4866643, -42871835], [0, 0, 0, 0, 0, 184066281, 587517111, -1185257137, -4945942766, -954556369, 273408212, 109398777], [0, 0, 0, 0, 0, 52828707, -6205853783, -276539641, -439936317, -1229696585, 146276844, -741846681], [0, 0, 0, 0, 0, -270965700, -748341620, -258187656, -1090767847, -173195190, -20923926593, 3145317031], [0, 0, 0, 0, 0, -34531300220, 3358257846, -250076026, -2322632474, 2493698087, -4701731531, -34142339553], [0, 0, 0, 0, 0, -58732645103, -6034723935, 3585872994, -834902697, -5872336434, 9605710539, 57086994982]])
def B33 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 0, 0, 0, 1981337, 235442508, 216268277, 496837565, 2555988], [0, 0, 0, 0, 0, 0, -152743907, 30681814, -709441519, 294946276, -12465175], [0, 0, 0, 0, 0, 0, -38186711, -855658295, 118396241, 354088078, 1715965], [0, 0, 0, 0, 0, 0, 4087396217, -133118642, -713203392, 363512524, -1220714910], [0, 0, 0, 0, 0, 0, -2086834183, 64126082, 497610558, -200884323, -7345020488]])
def B34 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 0, 0, 0, 0, -105998475, -327697737, -97158071], [0, 0, 0, 0, 0, 0, 0, 285620752, -186447753, 317247369], [0, 0, 0, 0, 0, 0, 0, -1489894286, 71731202, 1383522420]])
def B35 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 0, 0, 0, 0, 577897624]])
def B36 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -50512247567, 291068564408, 649726275523, -4715235790983, 7529128219641, -3758009661841, -96675939590, 396377429349], [0, 0, 0, 0, 1699990923231, 1771788447412, -15929590972361, 14361119890851, 5982467831711, -8389998909763, -1739463910893, 2259134977765], [0, 0, 0, 0, -19577091532396, 49547724969233, -49836125825537, -34077508023504, 12258774270215, 64626158423710, -59597235051690, 2754729558212], [0, 0, 0, 0, 4186179375519, -30562966482983, -94268295324130, -147812039994642, -180759654414740, -197661024137300, -117267336266600, -49949903033318], [0, 0, 0, 0, -464675041655823, 1226370927001423, 1040073254262172, 781418414441697, 120857529960631, -576589063586685, -806080472700880, -1327846419895264], [0, 0, 0, 0, -1147293081701079, 3598928955482690, -1437132136233464, -1199547495330057, -969335814301068, -570485760555813, 4409748759602020, -623685792032172], [0, 0, 0, 0, -17576636882577, 3137970903714942, 2242509998497053, 478130464870620, -1193582159056673, -1659044959120614, -1285761275330184, 6334497010065906], [0, 0, 0, 0, -23395040248500384, -6841393663733854, -492811158672771, 1620793960343206, 267846696360304, -1477343837415239, 76913989666789, 3055440913746876]])
def B37 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -88350870643, 52548421351, 611105146529, -598646428563, -889900219107, 1258527464154, -183132319023, -161732236014], [0, 0, 0, 0, -58622659554, -115874646813, -270219246786, 1595408068200, -1367280284141, -39053842842, 217289588010, 41256853726], [0, 0, 0, 0, 499167088233, 1579193422154, -4509433787394, 970563051265, 1232772895153, 3051720903900, -3568051264767, 613206004540], [0, 0, 0, 0, 794403037192, 2981422406816, -6115498735048, -3114854614195, -1484917504001, 1267157998122, 8441367753583, -2570538983953], [0, 0, 0, 0, 551950564906, -28859469664614, -4003613675883, 5018216406064, 9794215302342, 13114585048955, 7660670104826, -3893944161543], [0, 0, 0, 0, 2963506065884, 49258949883915, 42778781744201, 54680229732804, 50519246101335, 32322706703640, 15943701280934, -70876531407778], [0, 0, 0, 0, -261726618262075, 222203318007124, 174061215935109, 185124524698249, 249627270216101, 310081642950693, 380407350484564, 796277858529035], [0, 0, 0, 0, -3683461670347281, -89176343688383, -518518560582786, -169743833069042, 8020420729722, -223131787139871, -274222023446745, -817634113129864]])
def B38 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 805812878, -1595104364, 8985543829, 49459856330, -118626330434, 64011804329, -11098922641, 7862721864], [0, 0, 0, 0, 4214991559, 12812401805, 14638401215, -113814433518, 15823117406, 119636200655, -7245789715, -44101650893], [0, 0, 0, 0, -11910672149, 7225266435, -208334448360, 140898568267, 93753925842, 103236406823, -29569089921, -113262473678], [0, 0, 0, 0, 6726376730, -27320552644, 54864965355, 70555458832, 198133503471, 164809098428, -499895144423, 429135288360], [0, 0, 0, 0, 4884866251, 603737468380, -452202801808, -243313940167, -180310706732, -97726917102, 50357215029, 315620760335], [0, 0, 0, 0, -1246154048119, 2095236896532, 1457690407663, 809378700605, 380021280939, -34421306674, -559450896065, -980450428909], [0, 0, 0, 0, -5725208527863, -2417345456322, -2187974772015, -2632622943377, -2329016404944, -2406682926829, -3907619441793, -1903932882382], [0, 0, 0, 0, 98622678578103, 18288839082294, -580488317489, -12585280607192, -24048978676023, -41424413465375, -77303545845854, -61275645867952]])
def B39 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 345384154, -192686168, 988889239, -3672671889, -11645608792, 14234060940, -104277764, 414150433], [0, 0, 0, 0, -33143333, -261922648, -5328936960, -13552780436, 13145492927, 7693747739, 492091053, -2218761440], [0, 0, 0, 0, -120338408, -12603074, -19768995208, 16819375200, 3469406661, 8685171127, -2908625479, -5226795630], [0, 0, 0, 0, 2710741578, 2594602383, 40181634958, 15054406926, 15160920958, 14826337599, -27403595524, -53652042474], [0, 0, 0, 0, 2271025874, 17789927420, -11012764929, -7455759712, -16624256450, -12422912353, 74012603569, -55298468319], [0, 0, 0, 0, 8910568318, -132073173821, 36318936915, 36308802827, 31759381369, 30836793296, 64717262296, 15892239964], [0, 0, 0, 0, -4816398952, -146826177143, -86857278925, -85378624031, -87878626826, -87607618720, -93483919843, -97644541824], [0, 0, 0, 0, -876484361519, -25497380164, 33674925481, 15865862597, 5942913517, 28381278259, 29680111369, -21482215934]])
def B40 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -4792116, 35904664, 16531236, -247676478, -1719141244, -1416104573, -25528466, -63107502], [0, 0, 0, 0, -11476374, -84150810, -356893849, -1774731518, -1142076355, 1681529965, 78434721, 172070187], [0, 0, 0, 0, -29198312, -20510397, -458331360, -2477024556, 1660159182, -1590463699, -102812522, 97720209], [0, 0, 0, 0, -74648874, 171581046, 5230321148, -955658228, 78543449, 116659958, -287498542, 582901212], [0, 0, 0, 0, -19336152, -744039645, -618558913, 113926758, -263702506, 601607850, -14721244199, -1392090422], [0, 0, 0, 0, -2293962385, -32828527950, 2907823844, -771624808, 178390639, -194508062, 3078853071, -16453740056], [0, 0, 0, 0, -25240855251, 31643993067, 4288106578, -4895338198, 740150490, 3408912391, 3821448613, -57946889785], [0, 0, 0, 0, 19813534234312, 2346340103034, 866996358938, -850079921092, 112258096564, 324998150550, 500689739436, -7159649835897]])
def B41 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 0, 1775541, -35922209, -114422848, -221349642, -283005733, -4235200, -5546550], [0, 0, 0, 0, 0, 5014591, 42536923, 69313878, 373235162, -325593355, 1395876, 13196827], [0, 0, 0, 0, 0, -3350138, 12971323, 502120713, -161485693, -77887163, 11099243, -33477097], [0, 0, 0, 0, 0, -106047381, 1509821415, -97898098, -163170601, -18639747, -262621599, -129353946], [0, 0, 0, 0, 0, 62950251, -426314741, 176881014, -12361441, 13049052, -3242661470, 1435716414], [0, 0, 0, 0, 0, -668535538, 580595164, 125666610, -258637681, -31888342, 1719876511, 4068748491], [0, 0, 0, 0, 0, -9051904874, -811705504, -45351248, 206286827, -66372892, -567390611, -1117658138]])
def B42 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 0, 0, 3132013, -8906940, 100645011, -3709382, 1548027], [0, 0, 0, 0, 0, 0, -2938564, -59199433, -8416428, -88331992, 860568], [0, 0, 0, 0, 0, 0, -60955653, 137646452, 10567783, -91132519, 9872390], [0, 0, 0, 0, 0, 0, -462194512, -132717337, 7359589, 103035493, -60085578], [0, 0, 0, 0, 0, 0, -109189169, -81543386, -18726468, 71170664, 1139776686]])
def B43 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 0, 0, 0, 11421828, -31473264, 20579702], [0, 0, 0, 0, 0, 0, 0, -58600862, 6924848, 43114159], [0, 0, 0, 0, 0, 0, 0, -46873396, -53093449, -55182737]])
def B44 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 0, 0, 0, 0, 32329704]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -2015748586, -807850168789, 961265582094, 1207091986666, -1764239495046, -45308393339, 458098720538], [0, 0, 0, 0, 0, 211397570886, 510612032419, -2860979466202, 2666016996314, 234823113592, -1402417858049, 645494908530], [0, 0, 0, 0, 0, -5381633787508, 10854370059411, -2090832431238, -3058863077279, -7348036244183, 1953206553777, 3459586009760], [0, 0, 0, 0, 0, -5223326674504, 44233116424010, 49626531528653, 55728032703757, 47724360636490, 34552417829555, 14216978537336], [0, 0, 0, 0, 0, 99862530706808, 142010321779200, 190454506750586, -56830053717625, 23451277569499, -402173510262617, 51512771746135], [0, 0, 0, 0, 0, -379552118918703, -383805737025974, -11380757797425, -220847499335193, 299160918731288, -48865074818841, 1074611332676922], [0, 0, 0, 0, 0, -1563586259436339, -245898749519740, 160878036954883, 223153267059215, 193861132755103, -504867494315564, -669444025287720]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 8994645777, 46309374913, -99020892181, -113782600424, 213874823755, -17063207902, -46693207880], [0, 0, 0, 0, 0, -48670583006, -73242323481, 367011031547, -465051815495, -49537317080, -78890667703, 74846156572], [0, 0, 0, 0, 0, 740261741894, -541614610586, -795870396141, -398014713672, -387132438506, -447217138820, 653298033121], [0, 0, 0, 0, 0, 643824818505, -319828841193, 930121661769, 943606174177, 765807187680, -2023302462703, -217946703310], [0, 0, 0, 0, 0, 32093566705878, 11251558754767, 13251127374004, 2719440789803, 6675324091823, 17591979081605, 6760460433933], [0, 0, 0, 0, 0, 3701702847472, 48485909118891, -7058036945533, -8521046068262, -21211402906585, -21208248936746, -4874729390153], [0, 0, 0, 0, 0, -99053083503309, 71938785089844, 16116954454480, 47079948933986, 76196258012875, -12356985611694, 256889816651622]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, 181233180, -1675380610, 1019127625, -18359899514, 16908189590, 355561227, 1693297651], [0, 0, 0, 0, 0, 414819661, 7656854619, 20253541635, -13827358921, -15716846340, -851374771, 2533066822], [0, 0, 0, 0, 0, 708595370, 34176182805, -25234253252, -10488938206, -6659549094, 3535303618, 953564118], [0, 0, 0, 0, 0, 2878350417, 57397220497, 37626861804, 34131245520, 45803874951, -90001743368, -34559352167], [0, 0, 0, 0, 0, -89516488201, -10462989266, -24995510572, 9670827559, -7615379076, -103480451739, 216901508991], [0, 0, 0, 0, 0, -77818098683, 120568537817, 115936780262, 108976783495, 112331006585, 191588460082, 77549535790], [0, 0, 0, 0, 0, -408998329038, -26860909995, -24395396939, -53126638967, -36522598627, -11129646788, -177126341055]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, -42052797, -469906621, -791551580, -353669398, 2556567471, 55216384, 205300907], [0, 0, 0, 0, 0, 128920788, -261561125, 3607121877, -1069341701, 926270202, 4492804, -42759596], [0, 0, 0, 0, 0, 183821780, 588356100, -1184115789, -4945917499, -954348914, 273423440, 109372114], [0, 0, 0, 0, 0, 52825776, -6205719586, -275863058, -441238609, -1229799490, 146145290, -741857051], [0, 0, 0, 0, 0, -276398154, -747045227, -259590303, -1090196665, -173665786, -20914353785, 3142169066], [0, 0, 0, 0, 0, -34534088681, 3357631781, -248867594, -2319506588, 2493216613, -4688013335, -34130550671], [0, 0, 0, 0, 0, -58746146463, -6038610346, 3589012691, -832070804, -5875369057, 9622307869, 57126178532]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 1772881, -35928110, -114414120, -221589485, -282736888, -4222210, -5551086], [0, 0, 0, 0, 0, 5019290, 42353704, 67543613, 373313890, -325541211, 1358898, 13259723], [0, 0, 0, 0, 0, -3330944, 13170464, 502366097, -160102310, -79018163, 11122761, -33416015], [0, 0, 0, 0, 0, -106013504, 1509884820, -97947208, -162944970, -18732456, -262471292, -129209975], [0, 0, 0, 0, 0, 62645123, -426210509, 177012032, -12460622, 12921317, -3243487246, 1436443241], [0, 0, 0, 0, 0, -666799197, 580185562, 125560540, -258167729, -31933817, 1720090223, 4067765023], [0, 0, 0, 0, 0, -9050414620, -810730781, -45261425, 205701643, -66293345, -565530524, -1114862777]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 206475, 15771900, 38976426, 29672426, 83065317, -771284, -4915758], [0, 0, 0, 0, 0, -2029928, 8841650, -5276692, -100796659, 36527675, -1979583, -4436303], [0, 0, 0, 0, 0, -3101382, -23676393, 128177432, -25686129, -46302143, 4775540, 2010045], [0, 0, 0, 0, 0, -8084611, -330909488, -32742428, 2089706, 74822698, -12330268, -42767692], [0, 0, 0, 0, 0, 5502089, -15714785, -21400802, -5397058, 19849298, 673020333, -22639007], [0, 0, 0, 0, 0, 1344703706, 141353643, 34832337, 3423536, -143504066, -56455038, -1609188169], [0, 0, 0, 0, 0, -2434875441, 278765957, -23716844, 95009893, -187930116, -35059052, -1992516696]])
def B51 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 0, -3808741, 516143, 18127920, -13519997, -291417], [0, 0, 0, 0, 0, 0, 1394597, -21339681, 11548448, 14278865, -92154], [0, 0, 0, 0, 0, 0, 13086498, -29785827, -19043292, -30383314, 1201786], [0, 0, 0, 0, 0, 0, -79676096, -18379657, -19229141, -4112312, 3408274], [0, 0, 0, 0, 0, 0, -6246414, -4611947, -6394853, -2465405, -209948472]])
def B52 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, 0, 0, -1323330, -2546031, 6248859], [0, 0, 0, 0, 0, 0, 0, -5683656, 5940728, 1216850], [0, 0, 0, 0, 0, 0, 0, -8246480, -6951750, -4578787]])
def B53 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -446585634811, 649867733160, -3932192884, -224536964063, -1776852234], [0, 0, 0, 0, 0, 0, 779049610815, 900676384679, -2486772137005, 1100332511528, 68267651995], [0, 0, 0, 0, 0, 0, 5721014904500, -18821560443235, -32970581902140, -65585218132057, 39116680777313], [0, 0, 0, 0, 0, 0, -102312434429758, -67440915759937, -53504653839840, 9604515278805, -46480877617000], [0, 0, 0, 0, 0, 0, -104735552811573, -23001354680921, 27608338377456, 139190536763334, 260895780666010]])
def B54 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -6237959676, 65192661640, 4731627941, -65161016495, -4091427448], [0, 0, 0, 0, 0, 0, -57453414246, -15322237502, 79605814818, -3707747356, -5435677336], [0, 0, 0, 0, 0, 0, 181806010162, 15949156247, 112275539338, 28148359324, -341509230837], [0, 0, 0, 0, 0, 0, 397799338673, 514879162199, 437309752580, 482471089650, 419356619989], [0, 0, 0, 0, 0, 0, -9819717762697, 8332144039006, -5453362754836, 9248768513746, -5869049631149]])
def B55 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 395505095, -678590335, -4189925900, -2983591375, 804317], [0, 0, 0, 0, 0, 0, -1419828121, -4730427202, -2048175216, 3764038216, 219616575], [0, 0, 0, 0, 0, 0, 218232956, 5499941784, -4211569752, 4692469062, 174221150], [0, 0, 0, 0, 0, 0, 25157542915, -4331917328, 224425835, 4005722251, 2775469545], [0, 0, 0, 0, 0, 0, -5675168001, 1668836044, 1185083747, -2780476720, 57962947798]])
def B56 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 1933891, 235361531, 215980922, 497079123, 2555304], [0, 0, 0, 0, 0, 0, -153134433, 29810254, -710163919, 295111232, -12451090], [0, 0, 0, 0, 0, 0, -37946254, -855814351, 119159784, 353582358, 1765410], [0, 0, 0, 0, 0, 0, 4088793878, -132991238, -714622313, 363851359, -1222706662], [0, 0, 0, 0, 0, 0, -2088264721, 63840023, 498226473, -200844298, -7341168306]])
def B57 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, 3134316, -8938063, 100643237, -3748072, 1546807], [0, 0, 0, 0, 0, 0, -2941580, -59193461, -8468094, -88330877, 860402], [0, 0, 0, 0, 0, 0, -60947893, 137635176, 10576020, -91121880, 9882088], [0, 0, 0, 0, 0, 0, -462207023, -132707514, 7370980, 103031040, -60199403], [0, 0, 0, 0, 0, 0, -109458423, -81699636, -18716438, 71295906, 1140249508]])
def B58 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, -3817438, 539424, 18111880, -13564330, -291275], [0, 0, 0, 0, 0, 0, 1382014, -21357121, 11587413, 14235897, -92237], [0, 0, 0, 0, 0, 0, 13134839, -29765585, -19084472, -30388653, 1195989], [0, 0, 0, 0, 0, 0, -79698456, -18414370, -19305098, -4153091, 3409307], [0, 0, 0, 0, 0, 0, -6243065, -4594719, -6387895, -2447642, -209912384]])
def B59 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 166913, 924785, -4579649, -1733605, 56403], [0, 0, 0, 0, 0, 0, 78559, 3080531, 2056070, -3783127, -76448], [0, 0, 0, 0, 0, 0, 1697323, 6907298, -568423, 5350377, 21129], [0, 0, 0, 0, 0, 0, 31117760, -5245431, 1199371, -2972180, -52465], [0, 0, 0, 0, 0, 0, -69309, -288437, -1115111, 547503, -68778643]])
def B60 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, -165760354827, 62037223032, 102003538603], [0, 0, 0, 0, 0, 0, 0, 24920739805, -234916557281, 183370516227], [0, 0, 0, 0, 0, 0, 0, -1030160280970, -960180504409, -1090087688346]])
def B61 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, -6935801141, -1550959454, 16624366353], [0, 0, 0, 0, 0, 0, 0, -20032105658, 21227938133, -6377086963], [0, 0, 0, 0, 0, 0, 0, -790742293751, -869677770466, -411039201032]])
def B62 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 359991254, 1536354924, 965090362], [0, 0, 0, 0, 0, 0, 0, 1902365125, 703073690, -1828850025], [0, 0, 0, 0, 0, 0, 0, -3317228510, 2372004020, -2538691608]])
def B63 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, -105864073, -327669875, -97066869], [0, 0, 0, 0, 0, 0, 0, 285621979, -186277619, 317311749], [0, 0, 0, 0, 0, 0, 0, -1486125546, 71441764, 1379646743]])
def B64 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 11405136, -31469425, 20539451], [0, 0, 0, 0, 0, 0, 0, -58579448, 6926292, 43140054], [0, 0, 0, 0, 0, 0, 0, -46885227, -52991929, -55156936]])
def B65 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, -1322319, -2547271, 6248966], [0, 0, 0, 0, 0, 0, 0, -5683496, 5941188, 1219149], [0, 0, 0, 0, 0, 0, 0, -8247460, -6950247, -4578347]])
def B66 : ℕ × ℕ × List Vec := (8, 0, [[0, 0, 0, 0, 0, 0, 0, 0, 129725606489]])
def B67 : ℕ × ℕ × List Vec := (8, 1, [[0, 0, 0, 0, 0, 0, 0, 0, 14240057051]])
def B68 : ℕ × ℕ × List Vec := (8, 2, [[0, 0, 0, 0, 0, 0, 0, 0, 1579353715]])
def B69 : ℕ × ℕ × List Vec := (8, 3, [[0, 0, 0, 0, 0, 0, 0, 0, 580648943]])
def B70 : ℕ × ℕ × List Vec := (8, 4, [[0, 0, 0, 0, 0, 0, 0, 0, 32333731]])
def data : Cert := ⟨⟨365965233302836230558096980786825251, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65,B66,B67,B68,B69,B70],
  [], (fun a => Int.ofNat ((5498453658872024100590119595592400939451171683012781085554750934256329172000630384385835406893523842982067863538266679902319448513036117033388510773926018585021068447887205446375576698190764688105934480735350341101486139410969555566361184604620469036467054859498261515187995027773795359579195416914638199587898127316977560894051153857211722535754245667097924660979634081532189314020570126950670236668007263875325415931500275512927037016287709032651685913822911526329347767211422945287342085520676836704194443499668069164375424139802764213996821765122559262759528013824531917086424560125751639557845643137202560910950965776515923335799185206446696809103360 >>> (128 * (a))) % 340282366920938463463374607431768211456) - 170141183460469231731687303715884105728), [(1, ![0, 1, 2, 3], ![0, 5, 10, 1], 1224, [(1, true, 409), (2, false, 137), (1, true, 40), (1, true, 10)], 883864351599671170403482081217069711360), (4, ![0, 0, 1, 2], ![11, 1, 4, 0], 6, [], 411604317059110328337538591911877541888), (4, ![0, 1, 2, 1], ![0, 5, 11, 0], 6, [], 207286673026696762912300875685361090560), (4, ![0, 1, 2, 2], ![0, 11, 5, 0], 6, [], 207286673026636996642093677455536553984), (0, ![0, 1, 2, 3], ![0, 5, 11, 0], 2121, [(1, true, 664), (1, true, 178), (1, true, 39), (2, false, 13)], 214945904695573301654071758167832788992), (1, ![0, 1, 2, 3], ![1, 6, 9, 0], 4275, [(1, true, 1711), (1, true, 612), (1, true, 189), (1, true, 48), (2, false, 20), (2, false, 8)], 98836353036283102114795047086570078208), (10, ![0, 1, 1, 0], ![16, 0, 0, 0], 1, [], 86677036309598493430305494710127427584), (10, ![0, 1, 2, 0], ![16, 0, 0, 0], 1, [], 86677036309598493430305494710127427584), (2, ![0, 1, 2, 3], ![1, 3, 10, 2], 92, [(0, false, 47), (1, true, 11)], 134668746522946550858674822376086044672), (2, ![0, 1, 2, 3], ![0, 4, 11, 1], 92, [(3, false, 47), (2, false, 11)], 134563573512623146676128990267296448512), (1, ![0, 1, 2, 3], ![0, 5, 11, 0], 516, [(1, true, 173), (2, false, 47), (2, false, 11)], 143325822398707750345350435733409628160), (1, ![0, 1, 2, 3], ![1, 4, 10, 1], 516, [(2, false, 173), (1, true, 47), (1, true, 11)], 142674396075061421078044251862171910144), (10, ![0, 1, 1, 0], ![4, 12, 0, 0], 1, [], 57567007253443739463301745976660721664), (10, ![0, 1, 2, 0], ![4, 6, 6, 0], 1, [], 57567007253443739463301745976660721664), (2, ![0, 1, 2, 3], ![0, 3, 11, 2], 16, [], 81077669063990779175863513444861870080), (7, ![0, 1, 1, 2], ![6, 3, 7, 0], 1, [], 17668233232279055962498743805199515648), (7, ![0, 1, 1, 2], ![0, 15, 1, 0], 1, [], 17565448750226081143134407326051598336), (1, ![0, 1, 2, 3], ![0, 7, 8, 1], 8580, [(1, true, 4005), (1, true, 1717), (1, true, 661), (1, true, 221), (1, true, 61), (1, true, 13)], 42069228772145729602771298450136891392), (1, ![0, 1, 2, 3], ![0, 4, 11, 1], 210, [(1, true, 57), (1, true, 13)], 46974852090801430402476301908319404032), (1, ![0, 1, 2, 3], ![1, 5, 10, 0], 1224, [(1, true, 409), (2, false, 137), (1, true, 40), (1, true, 10)], 86775565932126963841247769600343408640), (7, ![0, 1, 1, 0], ![13, 3, 0, 0], 1, [], 13780203925858385139325145756091809792), (7, ![0, 1, 1, 0], ![1, 15, 0, 0], 1, [], 13772837144839536972738935232988708864), (2, ![0, 1, 2, 3], ![0, 5, 11, 0], 102, [(2, false, 23), (1, true, 9)], 31581631021375238811027765744308846592), (2, ![0, 1, 2, 3], ![2, 3, 9, 2], 102, [(1, true, 23), (1, false, 20), (2, false, 8)], 31578054461762982689805240027936980992), (1, ![0, 1, 2, 3], ![1, 7, 8, 0], 8580, [(1, true, 4005), (1, true, 1717), (1, true, 661), (1, true, 221), (1, true, 61), (1, true, 13)], 22814622194303662476393498212927799296), (0, ![0, 1, 2, 3], ![0, 6, 10, 0], 8704, [(1, true, 3265), (1, true, 1089), (2, false, 409), (2, false, 137), (1, true, 40), (1, true, 10)], 31615490729227667206369007549840097280)], [(11, ![2, 0, 0, 3], (21000), 10080, 840, 9, [(0, 1, 0), (0, 1, 2), (0, 1, 2), (1, 2, 1), (1, 2, -1), (3, 8, -3), (1, 3, -1), (1, 4, -1), (1, 4, -1)], 42675942575648493216701673252061184), (11, ![0, 3, 3, 1], (21000), 10080, 840, 9, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3), (1, 3, -2), (1, 4, -1), (1, 4, -3)], 42653354850771915899331863308664832), (10, ![-1449, 2281, 2281, -1288], 34733, 26882, 1, 0, [], 10802914127325412968257510071861248), (10, ![1269, -2280, -2280, 1467], 34716, 27042, 1, 0, [], 10630200352025323737042024371585024), (10, ![1, 0, 0, 1], (8960), 1120, 840, 9, [(0, 1, 0), (0, 1, 1), (1, 2, -1), (1, 4, -1), (1, 6, -1), (1, 6, -1), (1, 8, -1), (1, 10, -1), (1, 12, -1)], 77390210990722133892969269297152000), (10, ![3, 0, 1, 3], (22960), 2240, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 1, 0), (1, 2, 1), (1, 3, 2), (1, 3, 2), (1, 4, 3), (1, 5, 4), (1, 5, 2)], 38695105495361066946484634648576000), (10, ![0, 4, 3, 0], (31920), 3360, 840, 9, [(0, 1, 0), (0, 1, 0), (3, 2, -3), (3, 4, -3), (1, 2, -1), (1, 2, -3), (3, 8, -9), (3, 10, -9), (3, 10, -9)], 17133037873049747630109644627640320), (10, ![0, 3, 4, 0], (31920), 3360, 840, 9, [(0, 1, 0), (0, 1, 0), (3, 2, -3), (3, 4, -3), (1, 2, -1), (1, 2, -3), (3, 8, -9), (3, 10, -9), (3, 10, -9)], 17133037873049747630109644627640320), (10, ![0, 3, 2, 0], (22960), 2240, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 1, -1), (1, 2, -1), (1, 3, -1), (1, 3, -3), (1, 4, -3), (1, 5, -3), (1, 5, -3)], 25699556809574622598085971548307456), (10, ![0, 2, 3, 0], (22960), 2240, 840, 9, [(0, 1, 0), (0, 1, 0), (1, 1, -1), (1, 2, -1), (1, 3, -1), (1, 3, -3), (1, 4, -3), (1, 5, -3), (1, 5, -3)], 25699556809574622598085971548307456), (8, ![0, 3, 2, 0], (21989), 11611, 840, 9, [(0, 1, 0), (0, 1, 2), (1, 1, -1), (1, 2, -1), (1, 2, -1), (1, 3, -1), (3, 8, -9), (3, 10, -9), (1, 4, -3)], 1015195630419438006389062571655168), (8, ![0, 2, 3, 0], (21989), 11611, 840, 9, [(0, 1, 0), (0, 1, 2), (1, 1, -1), (1, 2, -1), (1, 2, -1), (1, 3, -1), (3, 8, -9), (3, 10, -9), (1, 4, -3)], 1015195630419438006389062571655168), (8, ![3, 1, 0, 3], (21989), 11611, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 1, 0), (1, 2, 1), (1, 2, -1), (1, 3, 0), (3, 8, -3), (3, 10, -3), (1, 4, -1)], 990458190645151765562760567455744), (8, ![3, 0, 1, 3], (21989), 11611, 840, 9, [(0, 1, 0), (0, 1, 3), (1, 1, 0), (1, 2, 1), (1, 2, -1), (1, 3, 0), (3, 8, -3), (3, 10, -3), (1, 4, -1)], 990458190645151765562760567455744)]⟩

theorem solution : CWBounds.UpperBound 32 10 16 27324 := by
  apply MomentCuts.proof 27324 data
  decide +kernel

#print axioms solution
