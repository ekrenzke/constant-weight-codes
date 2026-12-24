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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-83094942, -20981148, -1096241915, -5367019329, -7672384713, -48292876557, -59309168167, 3245929100, -53360408913, 0, 0, 0, 0, 0, 262616996618436], [-294025535728, -625342650526, -168736944947316, -1149683585432899, -24971893490746, -9043813775747574, -9177243487428084, -2464518540221, -8297338099493672, 0, 0, 0, 0, 0, -5446466962474], [107230510572326, 1518363002167409, -26173366230951772, 117151405869667344, -307474091356582592, 409861385000812224, -415136615326112512, 25201770544139752, -2356854060027396, 0, 0, 0, 0, 0, -25872450129837], [7739573021486254, 7398737274013090, 10952566184637794, -373989131015025280, 951748683657525376, 236038322004963712, -549124242354196224, 514290582516990976, 398662781508639616, 0, 0, 0, 0, 0, 14249290811504], [8822965635650137, -21101742215409956, -29367245198395852, -158048411984632160, 298648590019142336, -320097910508817152, -719830953328408064, -2193356753801784064, 1167312793056238848, 0, 0, 0, 0, 0, 48237317074093], [147622526222882176, 185565529718478816, -1568316325380678400, 6779248375362033664, 1638492111353200384, -1472359704632277760, -607927690657978368, 895020595785990144, 1364559080383902720, 0, 0, 0, 0, 0, 38080135759326], [1688029935660360960, -3040763326259600896, -1147473349829957248, -5695195173160939520, -16129604748405305344, -14745204455137794048, -3507457230304881152, 12643005508773068800, 20808601127421493248, 0, 0, 0, 0, 0, -23973084718628], [-14412808430949746688, -4039592549190965248, 106462812188991471616, 21553882007680499712, 747491674496044416, -4840849490466792448, -5823302982796453888, 3214677563093742080, 6563241247287856128, 0, 0, 0, 0, 0, -9631616050162], [80461597686012641280, -158137488523954487296, 4860977346503957504, 6254109822851706880, 9410146183486928896, 7957453765165152256, 1542139000832436992, -5103807546366182400, -11362194263124045824, 0, 0, 0, 0, 0, 1856779935270], [1503409696108224184320, 771777772726440427520, 232275935860499120128, 4494649116756432896, -14303137417356562432, -1237568424513959680, -1239420479399367424, -7604605014368763904, -2692779713438404096, 0, 0, 0, 0, 0, 220299084216901]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[2034660571932736, 1718102816501972, -4476283615009744, -10256453516298976, -42107443314419616, 119646366841939296, -97868696597245504, -3161552368911743, 39443265852457512], [-12923067480421728, -5477654482373059, 9860215105346948, 184887842647623968, -323382836361449600, 34901465414062996, 163476322019586880, -52699411824269352, 407687785355837], [-822685120202316, 305003503706505, 61888001229322936, -300753991690502016, 78547495905833200, 215049870885528032, 365471633756059264, -247348364958258304, 247373909762041280], [53734135063975448, -66153087078614176, -36960270253307072, 232688446180544000, -5515216034682263, -513043958720746048, -366073601554032000, -633365379262231296, 647702214653111808], [-4551191958203133, -237127007951869280, 596441482946010496, -214005378522187648, -301697810041745408, -362771433409733632, 115014288182913920, 1363657739862086656, 1195633959604414464], [-175803254336788384, -546922828943309184, 2017558318388859904, -1976744497603699968, -1453266682725998336, -915554169430297600, -838987885504562176, -757855773415584000, -1168846447837356544], [988433800049796096, -5393934989034895360, 7822614412470643712, 5633181619634567168, 4229985405476989952, 2898873961364930048, 436334588529919488, -1144096865405049856, -750206074888135424], [-24159840109034405888, 25414696511332409344, 13933018108287137792, 5867520832896645120, 4019135821437058048, 818357016272102272, -1199867964475343872, -1352631470583516928, 1968809303662099456], [184990964815469608960, 138423155260636807168, 63828841100976799744, 11855831086647521280, -598961655971065984, -578410774419081984, 915650771551829248, -96526759360287296, -1866272498287465728]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[-2105438565228, -2082307343581, -495632610840277, 1589678632775248, 34137175694780, -3367629048734350, 2645981858886829, -2648129187525, -281221443270408], [177012014998286, -326456991686581, -8640398116286650, 30039845034349928, -16259999468795690, 8508742408754693, -7131832436369763, -1917424622247588, 14086727129082810], [2191530392028510, 161227544476016, 695140384201462, -4836822920734316, -14374434304230622, 37687695495648992, 50720161177210248, -10020575192184918, -4324694173012044], [-447618095656683, 14399208140874310, -26765375377613220, 24322684747700672, -12608237801540614, 20887655783533704, -1327931175817616, 111264942527345520, -80643237996309920], [-11777630399400782, -50431833283012928, 116573878061050672, -53303346080550904, -225732580061718976, -62991785617571120, -29207403548236044, -7153408261721829, -54118976421744840], [-36417537017497896, -60798673081207112, 140477909331825360, -112228787327190192, -10941034280056184, -20451767726207652, 114345285074211600, 384972622732142528, 434556841133851904], [-358367013314771712, 896702193121814656, -747497267800037248, -511934128686684544, -450445769718247424, -168758921623769024, -16994639365197580, -40934264049668376, 226305569642072832], [-3629983197886581760, 1131376448341256960, 1857053824219472384, 999631588840409856, 643286131300588288, 319106949686335616, 106901290890836832, -164463879143797952, -339291653745533632], [-9727414542556389376, -13390737916141514752, -9209687063691000832, -2889599225466373120, -518902175141384128, 67793573395469016, 52039729010196072, -188618773117053120, -314238455606143424]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[1345051401409, 1203040908370, 57648427088226, 35111166234307, -10892857438880, -626199637516734, 671002925062504, 4914303103221, -138548511063962], [-1340400015764, 54410554423, 1183557883194216, -1567103244103186, -16815814857259, 166491064468166, 153509207848347, -2259307861880, 87523445058482], [-15982826344896, -401832770739708, -820941859577345, -1815057629953876, 10033431763088922, -6123418197639593, -5139152079720313, -18224040716749, 1192031298319623], [749074494987836, 1674200921453002, -165783906714041, -1262145236379428, -10271302543803, -50064763227672, -3058569458815952, 6654025935092964, -14716849814992282], [-536537007515837, -1143419013409062, 4779041807392744, 1888119084139542, -13193184641256618, -12281444448519404, -10481215071631668, 15312342495069140, 8779395097420647], [7270104758013402, -5508050465784078, 11709577961077126, 3449927320424580, -22623005422931536, -21607947884236360, -24927483311445896, -48244751521565104, -17227635628773182], [-33562941725499388, 114655221723986784, -59496976408535896, -46707191025508608, -25098618924395768, -18196318788861760, -7679352088203068, -15805195094170430, 10540168556817984], [-293587495077462976, 121957352046666160, 231248447408195296, 174128229360304576, 65085585428426336, 22076029841027472, -11661327928401186, -15623983959612114, -23369086589175184], [-580192289225031552, -448573003299311680, -299198192274658432, -233420298396860736, -108208295297410640, -39569132630805624, -12344601778138176, -26916056152361208, -66566343019424392]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[-3764202062, -2763805682, 1016865993703, 13830015535337, 317242650064, 6622583394043, -47666134224150, 4097037909, 25665006970571], [-10062306723, -13279578840, -7354795670892, -25995836335517, -42577749401, 62045245922800, -10276842842036, -12112971187, -20796489232963], [-148376826624, 114026989599, -147545143594684, 249650413896006, -10592801487016, 65607502586102, 34597908814253, -324982468331, -81224076079364], [6690348539479, 7973311874025, 139138958087027, 3884595435213, 347604635767946, -273556722164630, -395346553224588, 16269456563447, -675569417432693], [-1394992125992, -1628004209865, 610426843852304, 217868088165758, -966942287353775, 36955485450439, -100713228764258, 16105939665319, -326222892551600], [110650699601047, 227309879944640, -1704839755568890, -865013003051166, -1113260939499927, -735631082049713, -530296268890724, 2859988079944860, -248048129699121], [-291494219996256, -161557996560820, 2602906046082977, 1346290477861510, 1777636440985289, 1197353397704304, 903155139970275, 3195155103507248, 517270072119826], [-1737060689824468, 21040149208267332, 862478651669702, 441458350687220, 491821914936107, 439367313765727, 353031576655460, -564400355019706, 266253600053328], [180238528680164800, 14194800419119516, 8543996217492863, 4561597664843802, 5109141058549924, 4407786423889555, 3524775471237834, 2370815929721814, 2576798712254814]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[0, -21742265, 4303903946, 10992707917, 1569920334, -2560729862881, 2448859928441, 107002329, 2083248906], [0, -238571398, -108766811895, -1076938987041, -5578290737, 2858952137301, 2998610939145, -1100076417, -4732313868902], [0, 295004284, -129097153526, -13680289421959, -42015666949, 3896743824285, 4129540706065, -8123497764, 8087082311112], [0, 61644048975, 21525616298862, -29217491235080, 3948615684212, -24244052581755, -25239964887197, 242419979249, -24490249194805], [0, -143680293434, 97239166644693, 21378842543053, -10324793795071, 19743442891737, 20370075523547, -1154784952452, 17747403918551], [0, -245301974430, 11751149209508, 10079760817525, 183296252302414, 9283362914389, 9516501594212, 49467826582, 8858473691037], [0, -5864226576784, 4887098875604, 2338248058253, -961758670231, 2385156347451, 2448275924056, 582128971752434, 2213958771269], [0, 4819650695785559, 4832074682353, 4661340501054, 5263460946981, 4069799949765, 4260431860293, 48452638459888, 3726020533177]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[0, 0, 5846218877, 18996318588, 720531948, 747707681825, 240765951711, 84842035, 23607765087], [0, 0, -6650029620, 39297348469, 1876693387, -314667424323, 969769092527, 43218033, 45870016615], [0, 0, 12534249198, -120517869192, -6500365857, -40036662916, -139945589733, -625938558, 2789366463743], [0, 0, -88034023970, 4779146073622, -11134896744, -55553630242, -221491157917, -4258507465, 194947494229], [0, 0, -23539283485982, -436307884982, 880119096657, 217007119555, -79193108336, -13773236336, 88114036397], [0, 0, 1099110194750, 83047664223, 29430249320085, -20922312814, -62586494537, -24658314509, 63787888239], [0, 0, -56472955039, 85892910330, 84983791332, -9766565920, -12840963801, 99309399821861, 25663687037]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[0, 0, 0, 7037378507, 28792682, 154993778964, 122363761790, 445784], [0, 0, 0, 146948797147, 3317358004, 378048812609, -487312935066, -40341741], [0, 0, 0, -1556042697148, 12261328560, 273509234972, -256956150422, -745510822], [0, 0, 0, -47364877648, -7604817494835, 34549161384, -39248648061, -11666854282], [0, 0, 0, -15912503671, -54392357476, 4362385556, -4727224542, 35548048293628]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, 0, 0, 0, 70398913, -86944207676, 38029578456], [0, 0, 0, 0, -101729375, 40868027063, 93433730749], [0, 0, 0, 0, -3235904056284, -3492912468, -1995404170]])
def B9 : ℕ × ℕ × List Vec := (0, 9, [[0, 0, 0, 0, 0, 62059218235]])
def B10 : ℕ × ℕ × List Vec := (1, 0, [[0, -14525841147593, -3920024348204158, 12785911597939880, -36004586516663, -30808354879943264, 28247834775690092, -143781961940514, -6103159180949199], [0, 22707916554770076, -79107549755254160, 182346686812892160, -59808204104760544, -216015343730602176, -389641343477479040, 282046853733147776, -286508095939371456], [0, -14958737819214812, -130856094591010240, 678153111173445248, -943596767839870336, 490950557604941824, 237514798662326144, 159749500906484384, 127620232144794256], [0, 27795748527184348, -98394995632219200, 344985412368144768, -576175160256642496, -641645002880828800, -842859133459027712, -1857248661651317248, 170915618540438304], [0, 422653772842229120, -806334357316448768, 1049279550429540352, 791611645147744640, -1096121501362513024, -916855590825639040, 1158739026247339776, 3972715328002066432], [0, -3789163177355869696, 7023212514124614656, -5429934164920056832, -6462606718296115200, -4295769170811238912, -722739451257465856, 2604041853103531520, 2438940849413603840], [0, -13992953035265601536, 13973149243781066752, 13911124831096721408, 9173263773689691136, 2900128811408837632, -1236528270557207552, -1668486127007702784, -175849712513976160], [0, -106824056241619468288, -80736087969780973568, -23494872908553256960, -4202403577217577984, -509663143351165888, -839801257409959808, 321856761277175040, 1592636866031335168]])
def B11 : ℕ × ℕ × List Vec := (1, 1, [[0, 819394208309, 596126855356598, -1700212398487258, -11382097719451, 4316188325823794, -3844933881947036, 21011386894086, 819901497947708], [0, 798148845207945, 13228809424250536, -39040276056054120, 19834914169970532, 28082733876432984, 50622433112411872, -16691071380443634, -314011276500856], [0, -4288641227436852, 23879974200694520, -82951395977399952, 125998196239921552, -97187868772743616, -65514415927317080, -58543544304823, 16771440472033012], [0, -39186635372611944, 31192078056389804, 13423917203333902, -72229897906408944, -49339627824551864, -802342856031397, -184816266220301472, 264905569278357760], [0, 173960652911996640, -169564717032331520, 81327281629534144, 87909225608657504, 17967904692777458, -103150870059541680, -489313070717071168, -272796435775337376], [0, -469342947775536896, 708390350444676352, -472973862887917184, -725568542352442880, -326815135319409664, -170903366473495296, -274246246341260800, -579428910306559744], [0, -1733363403267430400, 895451603105121792, 1417433050732299776, 1156261209130892800, 518782101079245440, 34980311955320140, -330804016386756928, -252467066382415360], [0, -11084517819045822464, -12431460061807493120, -4881847475049629696, -1197941471226177024, -69513572614231104, 39489252450647544, -375031605018731200, -529643791679636032]])
def B12 : ℕ × ℕ × List Vec := (1, 2, [[0, -10818780474, -5545724705469, -24998974826164, -237962656201, 175422847651814, -184404505758007, -40674263606, 39884751720597], [0, 1043105375472, -2117466715495651, 2120585103015242, 21113381104017, 513791584207854, 112462403568355, 2300040065366, -704969003898328], [0, 82288527934954, -2757953952478360, -1002802271658077, 10489131893453612, -7118501592044176, -6712582222531503, 700038442281456, -674971819392838], [0, 2141148541812994, 3027457938316098, -893283223514118, -6763709567371434, -2905171812570828, -5975193043835826, 10425143332588080, -15016341060819350], [0, 2700242643472740, -1284853520078932, -9489175013528766, 18965535404691200, 17121297021605046, 15615983383693768, 11917630850361882, -9104407408428098], [0, 15201661166765240, 588035038789047, -15556306999942880, 3938927768756551, 6738516248257018, -979783657913851, -63949787891034096, -43873814701951040], [0, -420557237486211648, 325231105308204544, 267127858114096544, 145776566118744704, 63939362444277080, -12392083152989370, -60181783611343840, -125168752518420672], [0, -589357698312132352, -386453480113539776, -400881511654248192, -153715109882378976, -35952474614685300, 15936754818043974, -8677023851651854, -74274100973864576]])
def B13 : ℕ × ℕ × List Vec := (1, 3, [[0, 2926340203, 1560426485507, 15315592500194, 158366602880, -3365261081421, -40138939937312, 5054909611, 25170155799993], [0, -12433027826, -8400517949586, -22222491942520, 128169652352, 71111697579637, -26820249056422, 91864310416, -19220724959719], [0, -8881596402, -108210484143129, 220705385403141, -4721501079824, 25568164678877, 3620804728078, 716077614351, -118364634539741], [0, -14021485509689, 28208396168291, 249001417518338, -714349561411426, 391015467090229, 413970957575198, -72682314068468, 563689030158359], [0, -16195255390422, -760092830159240, 23878396862593, 1043387119161460, 292200432420036, 443346513258950, -379113255022968, 772179292611028], [0, 141495844936714, -2387997067249064, -863071391616681, -628379699614556, -435412289746799, -58302786364040, 3663925715275335, 525218640505231], [0, -1859380203018009, 4332567376102474, 2300742310636261, 2952249397372959, 1907924944231679, 1330497086950894, 4093005761874822, 689099324382321], [0, -36081018064787016, -5712172750743579, -3128728765596396, -3669205185197190, -2671904421780530, -1912948908631798, -3882992877459575, -1121858124171014]])
def B14 : ℕ × ℕ × List Vec := (1, 4, [[0, 123564213, 21692703761, 70747078000, -644924473, 2405440005930, -2981979976724, -90563895, 314851556720], [0, 66124312, 45229335053, 319500478856, 135081067, -2285053302344, -1484651816770, 591897574, 3321476033675], [0, -600006528, -167870562707, 10776264900825, 44167606792, -3886247166695, -3434006408728, 11400979863, -5242858113639], [0, -2832648502, 4292384538078, 25208627043109, -2949260412647, 21956156763373, 20648251391996, -609415954304, 21851400071440], [0, -4055615091, 73235212739796, -3068244691193, 3842061444365, -3418030439282, -2750301973737, 405585327958, -4283172762250], [0, -72504063676, -5586278521715, 4367200190840, 121510308316517, 4304128129377, 3971895245367, 220358841581, 4387460656960], [0, -2774218504159, 1346574761488, -2274234146392, 971992431444, -2319066808436, -2147700298410, -327946387529883, -2296539642903], [0, 3852385018990866, 259020498420, 120939865761, 2375327607719, -141212958934, 33161750382, -32579508429149, -168471664110]])
def B15 : ℕ × ℕ × List Vec := (1, 5, [[0, -5530537, -2772652209, -13971123390, -127470348, -404531963055, 310821904789, -24820912, 70348514859], [0, 3989350, 2832739226, 24739048634, -5818265, 334076157258, 431452009975, 703213, 19804738487], [0, 19278723, 4601403499, -73045413720, -527896994, 85073878281, -104760005186, 162328824, 937745109811], [0, -32154266, 73083389553, -2838916514768, 2043033654, 119922250206, 79702202132, -47373411, -223469764114], [0, 596522898, -12753107116221, -325256268636, 178541268332, 113611408417, 13105814910, 11121042208, 28497882276], [0, 3482281711, 257404291041, 18811900651, 18428231102252, -5390180980, 1139071989, -98969217961, 11209657052], [0, -115734672228, 45465455277, 1104080700, 257646481470, -3006103065, 2249575174, 48087892349027, -7789920119], [0, 989545932382526, 45977231528, -9131614278, -174819134949, -14590246924, 3285814143, 2382460988612, -20100687908]])
def B16 : ℕ × ℕ × List Vec := (1, 6, [[0, 0, 13110103, 1983101280, 29853576, 60613943947, 50259965967, 1311605, 7248006174], [0, 0, -103008975, -1322705447, -28145873, 70603605419, -85175016429, 159020, 545763183], [0, 0, -371657043, -46597237496, -155134687, -22110825715, -15642525256, -29208333, 306130219503], [0, 0, 3810933805, 558090966496, -86970127, -12709857440, -18674478771, -133497020, 83081490198], [0, 0, 3342302218727, -22963680197, -336219302979, 1840307522, -2046225107, 3608712043, 420653734], [0, 0, -342551508973, 2130497269, -3405402549260, 381903712, 1812192341, 343688641, -1697091333], [0, 0, -11274215642, 2414430895, 2210940252, -279677744, -227924721, 10663118845686, 1340479766]])
def B17 : ℕ × ℕ × List Vec := (1, 7, [[0, 0, 0, 576939695, 889006, -23719822193, 4753908018, -53367], [0, 0, 0, -236322102, -12086966, 5399546117, 26969942972, -642701], [0, 0, 0, 167114297691, -113490281, 4190075889, 625398649, 67848708], [0, 0, 0, -595978316, -884307743071, -123173317, -376881569, -177297322], [0, 0, 0, -1344331222, -662945373, -25746534, 71979094, 3310963501716]])
def B18 : ℕ × ℕ × List Vec := (1, 8, [[0, 0, 0, 0, 1364048, -7335163410, 3763763274], [0, 0, 0, 0, -2483284, 6482987019, 12634634297], [0, 0, 0, 0, -351742827129, -79858046, -28157418]])
def B19 : ℕ × ℕ × List Vec := (1, 9, [[0, 0, 0, 0, 0, 6733130500]])
def B20 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 2141803411306621, -5082557369824380, -733880437035022, 12961443004059148, -9865710995794540, -18595253019354, 3064164662828385], [0, 0, -24901904848060340, 63265381024558520, -41939321962506528, -20893929439007776, -56903613213327688, 3956707785377506, 17492830920584694], [0, 0, 2933333010178942, -31790856901862448, 86535542226140720, -60642717788156544, -81145986743063296, 124977715628837056, -38045105004574992], [0, 0, 17964379416715792, -74793266359924176, 118675354863932672, -132569557441478672, -68709871863662440, -140390034201928464, 230498944744051072], [0, 0, 20939362979086508, -29139042585048516, 61511990999569200, -72756386194396928, -179754531443107584, -300244395076088000, -321055863887544768], [0, 0, -861701878626588160, 1102499089091342080, 1504899964217341440, 800351510783714816, 197154055390431456, -212959163218698208, 39463267405506048], [0, 0, -10817939241327859712, -5564654442802181120, -1902491561974702848, -428403155075964224, -3211646493242109, -152676580158055552, -323343842407692992]])
def B21 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 5614078095498, 34763344491167, 34549734055, -226688047741702, 239913696473072, 31201093129, -54249999776506], [0, 0, -5213963352546358, 4964553763574571, -114169613755280, 1732273108529450, 598771405167686, 12479103230593, -1948807526188223], [0, 0, 5308996336182278, 503539583713807, -15287154860583984, 10390203838171138, 9664172292193902, 894671585952114, 185103446103249], [0, 0, -5135061269004046, -3212705625883868, 13642924575927168, 10826682682334036, 15076705155106834, -27094835925770384, 18837630439361296], [0, 0, 2147948128273042, 12912352646219756, -32747343328827064, -23750207412909236, -24301591248000692, -41284566835373208, 223398002006370], [0, 0, -15906992085541776, 80130980186190016, -36209163495355472, -49153898902038528, -12012127797436934, 89397131319198336, 202001538945577600], [0, 0, -618868031353397248, -590462571632099968, -290411846602406528, -106112256713200448, 17941211485198554, 64400813169933872, 80181957205741200]])
def B22 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 229770543001, 3388792528252, 71207181977, 17895248241193, -36183042392677, -595233446, 15461478229259], [0, 0, -3361312731507, -47641401387916, -383065862160, 76540107796251, 17284928538160, 76670873045, -37644295089559], [0, 0, 172070449490839, -312703357174220, 18384788350323, -81255837389711, 29259984096869, -883707331141, 228416002565220], [0, 0, 107508564464725, 362093251364773, -781869252877755, 395354960760678, 467294509363149, 48484183902993, 558620858075420], [0, 0, -467912346527173, 366705359164426, 1331016638814504, 484188210848961, 631932018747860, 58830617813455, 838900121281180], [0, 0, -3132583849647290, -1195433509787272, -898899737428440, -550146833608407, -141446309366476, 101961672444917, 618438719309389], [0, 0, -119278067488501, 39293912600376, -43251103181801, 71438319033435, 99981343499464, -3937513337720788, 144501477970104]])
def B23 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 32995259057, 162018674391, -1109943634, -1698551453751, -2084859337577, 409230696, 3633594655196], [0, 0, 42250555572, 166547832611, -1115149419, 3513571892203, -3247859315143, -1144322464, -228898914279], [0, 0, 413531344142, -14980142243676, -135271037566, 6529722263895, 5804548860621, -46116495804, 7047022717171], [0, 0, -2358964920148, -29335276628234, 3667757717393, -21866114450765, -23610129043437, 633416400319, -22437838322853], [0, 0, -113072345243221, 1058769187013, -6624646498754, 3484944368184, 2087838626782, -809459090127, 3804633621987], [0, 0, 7973109562959, -5743909946013, -144979564658592, -5493088457249, -5682665437925, 206010979558, -5688941953595], [0, 0, -2114744358920, 1893676030828, 4213970438, 2291904373576, 2274443071433, 324273475676997, 2274628801505]])
def B24 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, -947342664, -10858806050, -153244302, -335294636957, -261262307144, -45773923, -18819418559], [0, 0, -222483235, -5356089105, -16104017, -286958651393, 361697140562, -1362083, 94383438865], [0, 0, 559644311, 29658223137, 52527664, -58715887002, 119975336957, -44969487, -636603109666], [0, 0, -14205479551, 2961878611740, 287396442, -68026823179, -45521843023, -3136686492, 135671689950], [0, 0, -14702916851298, -68820311448, 197396810530, 30421719154, 18127903090, 26388202591, -15506752301], [0, 0, -232051808644, 930241499, -17299533382767, 5570998446, 3880678462, 107513448211, -1378152975], [0, 0, -73086621018, -41545897260, -241586224689, 4788308680, 2767696060, -39030340421093, 817322285]])
def B25 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, -45483290, -773901894, -14966045, -41087150841, -42820125543, -395342, -8568610036], [0, 0, 204413672, 865626834, 17516315, -54752427605, 52370771113, 835179, 749104922], [0, 0, -571902849, -8672714745, -20551269, -13530845852, -16090034687, -7013440, 146074959329], [0, 0, 54333933, -431483735325, 123836885, 2580414992, 10176409706, -258681328, -24257748096], [0, 0, -146309775331, 705371931, 2588716917436, -204821630, -517623613, 32189945452, -241179587], [0, 0, 2644804498277, -336524393, 149451810778, 2839619373, -7538922520, 2224250338, 9788540109], [0, 0, -869938328, -3804850931, -78427340532, 17379995, 9237587, 6303260466226, 64923169]])
def B26 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, -10566962, -27422847, 1744543, 4294224346, -11751293519, -82553, 1116381757], [0, 0, 16651463, 219005138, 4680298, -12284718017, -4508666704, 250892, -199893154], [0, 0, -1216117, -504639289, 10848756, -1440027857, 2491398905, -881696, 31751765700], [0, 0, 134447388, -81383021719, 46170189, -1281010698, -403701614, 507192, -1319873574], [0, 0, -1438308807, -273871356, -479158777313, -151787088, -109387787, 3524377606, 161105360], [0, 0, -725179719858, -1178968147, 2158523911, -1091359170, 245346520, -2610305475, -116069746], [0, 0, -4820461262, 5131350, 9924966413, 21557434, 7467971, 1347387242966, 34312323]])
def B27 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 0, -407333, 224337, 2192956229, -2000371864, -16886], [0, 0, 0, 35772979, -378, -2266477762, -2484688567, 52591], [0, 0, 0, 26905461557, 11015162, 195596058, 208949457, -1276809], [0, 0, 0, 48479681, -118472059117, 6971587, -5650576, -342845464], [0, 0, 0, -19793230, 1181803378, -6230056, -3245997, -408381264965]])
def B28 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, 0, 0, 30582, 1048834435, 160274427], [0, 0, 0, 0, 149426, 199270201, -1304022465], [0, 0, 0, 0, -47074263433, 2146752, -5066129]])
def B29 : ℕ × ℕ × List Vec := (2, 9, [[0, 0, 0, 0, 0, 806998562]])
def B30 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, -104444243034642, -1472971682525, 582329899319982, -618688156632493, -593043181138, 143944320266414], [0, 0, 0, 6230489973235870, -18054531346809696, 12822866744151420, 10796759602380944, -3021134547644135, -1145985277342294], [0, 0, 0, -7703977975499397, 12844092554585656, 4952343610191517, 11889677864247758, -38788650445031336, 25450011574243864], [0, 0, 0, -37339305298037904, 49333149684055064, 52011018773167472, 53880972247275536, 43473695902522192, -5234519104088987], [0, 0, 0, -56539061191463184, 24282662024337808, 26811484184034176, -13168363172394464, -116715033611784832, -206321916674795584], [0, 0, 0, -542323986212548352, -294323588838558976, -126641141121088464, -9487567054056242, 40518553549977776, 75202399703645440]])
def B31 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 3972556740077, 53551556230, 32118386013259, -55913103347279, 6389268662, 19255893245997], [0, 0, 0, 130116896276361, 2920895588837, -209621905334197, -67558418369342, -110377148512, 126624298668988], [0, 0, 0, 619828261901303, -29606661929800, 41698597614344, -156043176535781, 18450120290817, -650449454103432], [0, 0, 0, 1039352531425978, -1262922585837917, 877662363169434, 881168298703592, -312653363621817, 883911099677914], [0, 0, 0, -1254185768218008, -3577154987053642, -1007081473345424, -945645531334106, 2531311724904236, -798219615507240], [0, 0, 0, -3306123758336186, -5528092414817375, -2872235801428148, -2840905457222944, -12523484152310796, -2756685627808124]])
def B32 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, 92556290739, -996455100, -3018328658441, -1842633736706, 260785619, 4701038276511], [0, 0, 0, -415959250518, -3444453563, -4672038691501, 6232952898911, 1102967624, -548432688265], [0, 0, 0, 19738758613002, 439949047219, -20777935828681, -16017489719788, 234597993519, -20007404672970], [0, 0, 0, 60387370922803, -1671200274651, 20877629830437, 21494598270783, -814745747060, 20640448087999], [0, 0, 0, -3470248433687, -240430209278407, -3098043025704, -2962140180256, -936957006125, -3132752990418], [0, 0, 0, -2588246456584, 1634623840886, -2612800475853, -2281970280008, -385660471691019, -2499312548055]])
def B33 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, 5034387083, -63098251, -338754904835, 478944341798, -27491488, 153561627776], [0, 0, 0, 18892162659, 126316837, 394271423671, 379733869624, -2158652, -315216196197], [0, 0, 0, -2679931302, -16397726, 418855565474, 92593339610, 104329592, 635287709468], [0, 0, 0, -5488625716385, 3777127612, 66495146379, 132392699335, 1585287244, -86291276866], [0, 0, 0, -17759483283, -26166415625673, 4663165108, 1363525943, 325696864042, -4077034330], [0, 0, 0, -12452717423, -520133320988, 4316284348, -577100081, -41788086420548, 4034972543]])
def B34 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 358356039, 11082608, 25986597588, 57503147343, 667934, 12811414782], [0, 0, 0, -965056034, -5547325, 73018625092, -35178991290, 2027062, 9814918080], [0, 0, 0, -2474033477, -11698194, -23597758658, -15779021679, -6886250, 118757811820], [0, 0, 0, 662556811334, -104974468, 2923588947, -8405993499, 121540340, 13266825226], [0, 0, 0, -489504824, -3229798728791, 87685119, 637629374, -54101083603, -229341346], [0, 0, 0, -1013287447, -90847282683, -204187574, -1192675, 5423530177898, 243697144]])
def B35 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, 63268306, 590424, 1726805157, -11015417777, 45669, 541489779], [0, 0, 0, -147408841, -1772150, 12692449389, 2026864868, -39929, 773243756], [0, 0, 0, 79255892, 8540233, -1403713795, 809495853, -538650, 20934570252], [0, 0, 0, 100480077556, -32276231, 1071144466, 728479160, -1638057, -336738891], [0, 0, 0, -146945306, -462636056570, -73127866, -27968443, 3591142236, 185558625], [0, 0, 0, -16133356, -6659874594, -1809656, -5235023, -857971364024, -19216680]])
def B36 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, -12455136, -50567, -1195849586, 1447823548, 10241, -11415869], [0, 0, 0, 8408440, 137257, -1665065553, -1373910822, 9394, 164926247], [0, 0, 0, 33103723, 146522, 277038784, 268805128, 152801, 5034514840], [0, 0, 0, -20379077529, -5907823, 32535228, -147337144, 4199962, 140076065], [0, 0, 0, 23690459, -81966681384, -2501177, -4699985, -579826768, 2635917], [0, 0, 0, -36100409, 1228054410, -799382, 343354, -173604239146, 5496291]])
def B37 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, -96281, -63023, 10020811, 435191627, 4439], [0, 0, 0, 2203678, 4680, 443399354, -10209315, -8888], [0, 0, 0, -6213233124, 2562704, 30831440, -2084130, -3992181], [0, 0, 0, -8542546, -20516007093, 192982, -2978725, 128382176], [0, 0, 0, -34953074, 341862080, 1252650, -544312, 54628645665]])
def B38 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, 0, 15150, 153650913, 52191474], [0, 0, 0, 0, 7300, -63698298, 187526827], [0, 0, 0, 0, -8625858442, 660267, 560067]])
def B39 : ℕ × ℕ × List Vec := (3, 9, [[0, 0, 0, 0, 0, 134306478]])
def B40 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, 37895068422, 41852089127758, -64878929984341, 1348597395, 23617170509898], [0, 0, 0, 0, 65781363231565, -1036972050031287, -317943278867880, -12333935823862, 964093085026965], [0, 0, 0, 0, 68882684173259, -1483342226080246, -1749075763927030, 48033138896848, -2176377057620340], [0, 0, 0, 0, -8452315229213550, -360165634386868, -200306390977444, -1689686708941719, 101646371460903], [0, 0, 0, 0, -2605639504274958, -96743388606451, 27311440917012, 13066600410692740, 249901625050634]])
def B41 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, 3844622739, -3588706741974, -7670441052564, -3249522999, 11876643457908], [0, 0, 0, 0, 37516355370, 32008421191027, -20695832200236, -26191121976, -3694440562930], [0, 0, 0, 0, 2593087071083, -71707586211106, -95970789556106, 3212233738064, -83649502225077], [0, 0, 0, 0, -801362280814175, -5398231534898, -8670697411623, 86412443638200, -6948007550047], [0, 0, 0, 0, -95711211057059, -10830678574084, -13606389985300, -890624856773766, -12272935069013]])
def B42 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, -241379917, -356441332564, -803305375385, -86939707, -275234798689], [0, 0, 0, 0, -139752143, -516862268986, -86514947116, 102826262, 921863892142], [0, 0, 0, 0, 289994225, -1022297128036, 629747232799, -180255583, -514071773079], [0, 0, 0, 0, -68239591674453, -1023164143, 23602266254, 4837617473458, -9243175117], [0, 0, 0, 0, -5211782453675, 7110624893, 2385943294, -73517563162292, 11620817359]])
def B43 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, -6171322, -28117003857, -92265405639, -392138, -29329533147], [0, 0, 0, 0, 15329601, -112515467987, 52081226957, 3158960, -55974221326], [0, 0, 0, 0, -5000408, -84597533169, -21821892080, 466289, 149747863343], [0, 0, 0, 0, -7172539428212, -450684211, 740775134, -285757169121, -385274515], [0, 0, 0, 0, -328636903600, 139917290, -66125650, 8248825501853, 32748466]])
def B44 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -1634342, -958701112, 14243485196, 32250, -166099046], [0, 0, 0, 0, -856139, 17019838350, 1224259986, 377094, 6747735646], [0, 0, 0, 0, -3223331, 8297369891, 313759959, 656981, -20985413253], [0, 0, 0, 0, -838481471454, -74109542, -100070806, 8104160889, 98245151], [0, 0, 0, 0, -10315289003, 30695036, 3069796, -1067251046398, -19645198]])
def B45 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, 161588, 491581269, -1949542750, 27266, 148729024], [0, 0, 0, 0, 34392, -2375567457, -555545222, 115529, 569662157], [0, 0, 0, 0, -100338, -702692526, -432948002, 53644, -3352540919], [0, 0, 0, 0, -121558190457, 1492401, -9360067, -456503994, 4526775], [0, 0, 0, 0, 600988874, -6983385, -3994980, -160031668302, -599026]])
def B46 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, -14067, -30419228, -332173696, 369, -6306499], [0, 0, 0, 0, 11197, 386244684, -35080064, 5266, -15316020], [0, 0, 0, 0, -151078, -34977172, 20856543, 7444, -929836685], [0, 0, 0, 0, -22200851827, 854917, 793902, 243166317, 3594750], [0, 0, 0, 0, 356118218, -439666, 57095, 32513250335, 220235]])
def B47 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, -4172, -16627108, -82703140, 419], [0, 0, 0, 0, -1500, 94703683, -19039765, 828], [0, 0, 0, 0, -5601048525, -30646, 288685, -4672901], [0, 0, 0, 0, -8651265, -77034, 68416, 10369614105]])
def B48 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, -1850, 34766739, -3083370], [0, 0, 0, 0, 1302, 3192340, 35995440], [0, 0, 0, 0, -2255351559, -111914, 91488]])
def B49 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, -12435105664448, -13020987255126, -1648132380, 24213710977962], [0, 0, 0, 0, 0, -98748160459644, 70987114914096, -149408156679, -12539248421344], [0, 0, 0, 0, 0, -138139369906802, -226173333718139, 1796929273642, -192567541574733], [0, 0, 0, 0, 0, -2724831691332, -9351017986726, -2090545130099445, -6570184607126]])
def B50 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, 1175321438266, 732518894808, -222143212, -2345573849311], [0, 0, 0, 0, 0, 308245902952, 4495388890560, -629986305, 1558358719279], [0, 0, 0, 0, 0, 5440588604820, -1189345857111, 371457632, 2354742328978], [0, 0, 0, 0, 0, -2253453347, 30951019516, 195152556313466, -9945600747]])
def B51 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -4460772846, 224687995852, 4537694, 66009916242], [0, 0, 0, 0, 0, 18525342380, -91896192808, -24304902, 314052948756], [0, 0, 0, 0, 0, -478749647973, -16392161700, -95112455, 23443886161], [0, 0, 0, 0, 0, -3082359850, -735607681, 15937657164865, 1200005975]])
def B52 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, -4239540966, 29231606955, -304837, -3107958445], [0, 0, 0, 0, 0, 19490709563, 6755039805, -808096, 36946763977], [0, 0, 0, 0, 0, -47948960762, -4183463461, -1891536, 26059622687], [0, 0, 0, 0, 0, -42232904, 19342927, 1840650920996, 59001370]])
def B53 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, 199582604, -3472545704, -38615, 771803666], [0, 0, 0, 0, 0, -2873114519, 732591074, 57902, 4039083775], [0, 0, 0, 0, 0, 4288026646, 888564283, -275716, 2889030785], [0, 0, 0, 0, 0, 11456037, -765072, 228257800009, 5015622]])
def B54 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 28843936, 478773325, 231, 1293739], [0, 0, 0, 0, 0, -706676177, 42046735, 6986, 195145281], [0, 0, 0, 0, 0, 228856482, -16036364, 14035, 832209211], [0, 0, 0, 0, 0, -167728, 25197, -34821654540, 633850]])
def B55 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, -4481275, -82407223, -1768, -2599000], [0, 0, 0, 0, 0, 128390618, -6951073, 2344, -975390], [0, 0, 0, 0, 0, -1366234, 7411997, -493, -232658623], [0, 0, 0, 0, 0, -139047, -145780, 7176738228, -19028]])
def B56 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -991061, 21049299, 202], [0, 0, 0, 0, 0, 30724554, 1446599, -4], [0, 0, 0, 0, 0, 1320, -21899, 2289193742]])
def B57 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -7163755050927, -4749900744, -7809369854817], [0, 0, 0, 0, 0, 0, 10707180135558, -6728952047, -9821993994576], [0, 0, 0, 0, 0, 0, 28509955561, 744638437605122, -479065158421]])
def B58 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 1032126052833, 62151628, 318490260746], [0, 0, 0, 0, 0, 0, -636946394329, 246005286, 2064141462335], [0, 0, 0, 0, 0, 0, 1577142024, -73688610404698, 9268910572]])
def B59 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 104301011359, -7393519, 63733830263], [0, 0, 0, 0, 0, 0, 86460991346, -605109, -141494223834], [0, 0, 0, 0, 0, 0, 359644417, 6720203206049, 191023748]])
def B60 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 12090926266, -237822, -2819086564], [0, 0, 0, 0, 0, 0, 3336375338, -465984, 14309552902], [0, 0, 0, 0, 0, 0, -18075037, -699052986240, -18549996]])
def B61 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, 1292041039, 3098, -82676122], [0, 0, 0, 0, 0, 0, -126736766, -88512, -1980609378], [0, 0, 0, 0, 0, 0, -454183, 86746235614, -3847555]])
def B62 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, 196897437, 141, 6960427], [0, 0, 0, 0, 0, 0, -13431438, -1831, 379950232], [0, 0, 0, 0, 0, 0, 11847, -13350851880, -63915]])
def B63 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 36694428, -305, 436696], [0, 0, 0, 0, 0, 0, 1117495, 1614, -93900136], [0, 0, 0, 0, 0, 0, 22291, 2748212933, 47500]])
def B64 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 390287822831937]])
def B65 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 47600109570039]])
def B66 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 3981162122517]])
def B67 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, 416787161580]])
def B68 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 52007971038]])
def B69 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 8196901286]])
def data : Cert := ⟨⟨4708097928436911487758945386064030131, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65,B66,B67,B68,B69],
  [], (fun a => Int.ofNat ((54747137798035360538140926417240237427832058925285561639657993829141663682518050422918620902054145928471187677027046573367430687635686699138248465082331385683328924915818584728109057747394874576657049376021743972220010518311037693447497925246115021703372348639087944212639826339854211072467400740651582534075197248841048373459325197541433822133922615934969563892910103874980184003517445462579234327901871836003197433502294853897173427974297343617391777274252788892840294925559826647431278318815676284241807713827875150056284681734859731089676952387706032918599647653147980559598238288793072304128 >>> (132 * (a))) % 5444517870735015415413993718908291383296) - 2722258935367507707706996859454145691648), [(0, ![0, 1, 2, 3], ![0, 3, 8, 3], 92, [(3, false, 24), (2, false, 11)], 14711395719183460541875920485281236516864), (4, ![0, 1, 1, 2], ![0, 7, 7, 0], 9, [], 1642584556893865558494621009056974766080), (1, ![0, 1, 2, 3], ![1, 1, 7, 5], 2, [], 4228071338301807947341621113816522686464), (0, ![0, 1, 2, 3], ![0, 2, 8, 4], 7, [], 3029962589489803992392294023258789904384), (7, ![0, 1, 2, 3], ![0, 0, 5, 9], 1, [], 1905106250194721101697950817436194308096), (7, ![0, 1, 2, 3], ![1, 0, 4, 9], 2, [], 1298662593077961637122631814642418057216), (1, ![0, 1, 2, 3], ![1, 2, 6, 5], 4, [], 2019331686729605604554191801569394032640), (1, ![0, 0, 1, 0], ![13, 1, 0, 0], 4, [], 1748501792160669463772313213233841307648)], [(2, ![-2700, -1070, -1070, 3108], 28519, 37327, 5642422330598267847734836706406301696), (1, ![3285, -2256, 174, 2128], 28321, 40281, 503117201058307977694009223934902272), (4, ![-2007, 951, -2478, 1296], 28358, 39466, 241198142774120389982765952700252160), (1, ![-2499, 679, -2260, 2066], 28435, 38224, 218847521662079568183634198609788928)]⟩

theorem solution : CWBounds.UpperBound 32 12 14 2123 := by
  apply MomentCuts.proof 2123 data
  decide +kernel

#print axioms solution
