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

def lastSum (a b t : ℕ) (f : ℕ → ℤ) :=
  sigma (fun j => if j ≤ a ∧ t-j ≤ b then bin a j * bin b (t-j) * f j else 0) t

lemma lastSum_eq : lastSum = oneSum := by
  funext a b t f
  rw [lastSum,oneSum,sigma_eq,sigma_eq]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : a < j
  · simp [not_le.mpr h,bin_eq,Nat.choose_eq_zero_of_lt h]
  by_cases k : b < t-j
  · simp [not_le.mpr k,bin_eq,Nat.choose_eq_zero_of_lt k]
  simp [le_of_not_gt h,le_of_not_gt k]

def smartFour (a b c z t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  roll a t fun j => roll b (t-j) fun k => lastSum c z (t-j-k) fun l => f j k l (t-j-k-l)

lemma smartFour_eq : smartFour = four := by
  unfold smartFour four
  rw [lastSum_eq]

def hit0 (s m a b t : ℕ) (f : ℕ → ℕ → ℤ) :=
  smartFour t (a-t) (b-t) (m+t-a-b) s fun i j k _ => f (i+j) (i+k)

lemma hit0_eq (R X Y : Finset (Fin n)) (s : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ T ∈ R.powersetCard s, f (I T X) (I T Y) = hit0 s R.card (I R X) (I R Y) (I R (X ∩ Y)) f := by
  rw [hit0,smartFour_eq]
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
  rw [j,b,c,z,card_sdiff_of_subset m]
  change _ = four (R ∩ A).card ((R ∩ X).card-(R ∩ A).card) ((R ∩ Y).card-(R ∩ A).card) (R.card+(R ∩ A).card-(R ∩ X).card-(R ∩ Y).card) s _
  rw [e];congr 1 <;> omega


def hit (s m a b t : ℕ) (f : ℕ → ℕ → ℤ) :=
  if s ≤ m ∧ m < 2*s then hit0 (m-s) m a b t fun i j => f (a-i) (b-j)
  else hit0 s m a b t f

lemma hit_eq (R X Y : Finset (Fin n)) (s : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ T ∈ R.powersetCard s, f (I T X) (I T Y) = hit s R.card (I R X) (I R Y) (I R (X ∩ Y)) f := by
  unfold hit
  split
  · rename_i h
    rw [←hit0_eq]
    have inv (T : Finset (Fin n)) (h : T ⊆ R) : R \ (R \ T) = T := by
      ext i; have := @h i; simp; tauto
    refine sum_bij' (fun S _ => R \ S) (fun S _ => R \ S) ?_ ?_ ?_ ?_ ?_
    · intro T ht
      obtain ⟨u,v⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset u,v]⟩
    · intro T ht
      obtain ⟨u,v⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset u,v];omega⟩
    · exact fun S hs => inv _ (mem_powersetCard.mp hs).1
    · exact fun S hs => inv _ (mem_powersetCard.mp hs).1
    · intro S hs
      have aux (A : Finset (Fin n)) : I R A - I (R \ S) A = I S A := by
        have e : (R \ S) ∩ A = (R ∩ A) \ (S ∩ A) := by ext; simp;tauto
        have v : S ∩ A ⊆ R ∩ A := inter_subset_inter (mem_powersetCard.mp hs).1 (Subset.refl _)
        have := card_le_card v
        unfold I;rw [e,card_sdiff_of_subset v];omega
      rw [aux,aux]
  · exact hit0_eq _ _ _ _ _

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
abbrev AuxH := ℕ × ℤ × (ℕ → ℤ)
abbrev Hole := ℕ × ℕ × ℕ × Route × AuxH
def okHole (n d w : ℕ) : Hole → Bool
  | (s,j,q,r,_) => decide (j ≤ s) && chk d r (quad s 0 0 (n-s)) (quad j 0 0 (w-j)) (q+1)

lemma hcap (hc : IsCode n d w C) (s : ℕ) (j : ℕ) (q : ℕ) (r : Route) (vs : AuxH)
    (ok : okHole n d w (s,j,q,r,vs)) (J : Finset (Fin n)) (hj : J.card = s) :
    (C.filter fun Z => I J Z = j).card ≤ q := by
  let A := C.filter fun Z => I J Z = j
  have sub : A ⊆ C := filter_subset _ _
  let b := j
  have e (Z) (hz : Z ∈ A) : I J Z = b := (mem_filter.mp hz).2
  have g (i) (Z) (hz : Z ∈ A) : I (part4 J J i) Z = quad b 0 0 (w-b) i := by
    change (fun u => I (part4 J J u) Z) i = _
    rw [part4_val,inter_self,e Z hz,hc.1 Z (sub hz),Nat.sub_self,show w+b-b-b = w-b by omega]
  have f : (fun i => (part4 J J i).card) = quad s 0 0 (n-s) := by
    funext i; fin_cases i <;> simp [part4,quad,hj,card_sdiff_of_subset]
  have k : A.card < q+1 := checked (P:=part4 J J) (t:=r) (subcode hc sub) g (fun X _ Y _ => le_of_eq (part4_exact J J (X \ Y))) (by rw [f];simp only [okHole,Bool.and_eq_true] at ok;exact ok.2)
  exact Nat.le_of_lt_succ k

def hg (m : ℕ) (vs : AuxH) (i j : ℕ) : ℤ :=
  let t := vs.2.1
  let r := vs.2.2
  (vs.1:ℤ)*(2*(m:ℤ)^2*r i*r j - (m:ℤ)*(2*t+1)*(r i+r j)+2*t*(t+1))

def hole (n w m a b c t : ℕ) : Hole → ℤ
  | (s,j,q,_,vs) => (q:ℤ)*hit s n w w c (hg m vs) - (m:ℤ)*
    meas j (s-j) n w (min a b) (max a b) c t (fun p u r v => hg m vs (p+u) (r+v))

def sel (Z : Finset (Fin n)) (s j : ℕ) := (univ.powersetCard s).filter fun J => I J Z = j

lemma sel_eq (Z X Y : Finset (Fin n)) (s j : ℕ) (js : j ≤ s) (f : ℕ → ℕ → ℤ) :
    ∑ J ∈ sel Z s j, f (I J X) (I J Y) =
    ∑ p ∈ marks Z j (s-j), f (I p.1 X + I p.2 X) (I p.1 Y + I p.2 Y) := by
  have d : Disjoint Z (univ \ Z) := disjoint_left.mpr (by simp)
  have e := split_sum _ _ d s (fun J => if I J Z = j then f (I J X) (I J Y) else 0)
  rw [union_sdiff_self_eq_union,union_eq_right.mpr (subset_univ Z)] at e
  rw [sel,sum_filter,e,marks,sum_product,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · refine sum_congr rfl fun U hu => sum_congr rfl fun V hv => ?_
    obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
    have v := (mem_powersetCard.mp hv).1
    have h (T : Finset (Fin n)) : I (U ∪ V) T = I U T + I V T := by
      rw [I,I,I,union_inter_distrib_right,card_union_of_disjoint (((d.mono u v).mono_left inter_subset_left).mono_right inter_subset_left)]
    have z : I (U ∪ V) Z = j := by simp [I,union_inter_distrib_right,inter_eq_left.mpr u,disjoint_iff_inter_eq_empty.mp (d.symm.mono_left v),cu]
    rw [if_pos z,h,h]
  · intro i _ ij
    refine sum_eq_zero fun U hu => sum_eq_zero fun V hv => ?_
    obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
    have v := (mem_powersetCard.mp hv).1
    simp [I,union_inter_distrib_right,inter_eq_left.mpr u,disjoint_iff_inter_eq_empty.mp (d.symm.mono_left v),cu,ij]

lemma hole_nn (hc : IsCode n d w C) (p : Hole) (ok : okHole n d w p) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, hole n w C.card (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) p := by
  obtain ⟨s,j,q,r,vs⟩ := p
  let G (J X Y : Finset (Fin n)) := hg C.card vs (I J X) (I J Y)
  let S (J : Finset (Fin n)) := ∑ X ∈ C, ∑ Y ∈ C, G J X Y
  have ne (J) : 0 ≤ S J := by
    let u := ∑ X ∈ C, vs.2.2 (I J X)
    have p := int_sq vs.2.1 u
    have g : 0 ≤ (vs.1:ℤ)*(2*(C.card:ℤ)^2)*(u*u-((2*vs.2.1+1)*u-vs.2.1*(vs.2.1+1))) := mul_nonneg (by positivity) (sub_nonneg.mpr p)
    refine le_trans g (le_of_eq ?_)
    unfold S G hg u
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul]
    ring
  have eq (Z X Y) (hz : Z ∈ C) (hx : X ∈ C) (hy : Y ∈ C) :
      hole n w C.card (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) (s,j,q,r,vs) =
      (q:ℤ)*(∑ J ∈ univ.powersetCard s, G J X Y) - C.card*(∑ J ∈ sel Z s j, G J X Y) := by
    have u := hit_eq (univ : Finset (Fin n)) X Y s (hg C.card vs)
    simp only [I,univ_inter,card_univ,Fintype.card_fin,hc.1 X hx,hc.1 Y hy] at u
    rw [hole,show (∑ J ∈ univ.powersetCard s, G J X Y) = hit s n w w (I X Y) (hg C.card vs) from u]
    have h (X Y) (hx : X ∈ C) (hy : Y ∈ C) :
        (∑ J ∈ sel Z s j, G J X Y) = meas j (s-j) n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) (fun p u r v => hg C.card vs (p+u) (r+v)) := by
      exact (sel_eq Z X Y s j (by simp only [okHole,Bool.and_eq_true,decide_eq_true_eq] at ok;exact ok.1) (hg C.card vs)).trans (meas_eq (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy) j (s-j) (fun p u r v => hg C.card vs (p+u) (r+v)))
    rcases le_total (I Z X) (I Z Y) with a|a
    · rw [min_eq_left a,max_eq_right a,h X Y hx hy]
    have e (J) : G J X Y = G J Y X := by
      unfold G hg;ring
    rw [min_eq_right a,max_eq_left a,sum_congr rfl (fun J _ => e J),h Y X hy hx,show I Y X = I X Y by simp [I,inter_comm],inter_comm Y X]
  simp_rw [sum_congr rfl (fun Z hz => sum_congr rfl (fun X hx => sum_congr rfl (fun Y hy => eq Z X Y hz hx hy)))]
  have f (P : Finset (Finset (Fin n))) : (∑ X ∈ C, ∑ Y ∈ C, ∑ J ∈ P, G J X Y) = ∑ J ∈ P, S J := by
    unfold S
    rw [sum_comm (s:=P)]
    exact sum_congr rfl (fun X _ => sum_comm)
  simp only [sum_sub_distrib,← mul_sum,f,sum_const,nsmul_eq_mul]
  have z (Z) : (∑ J ∈ sel Z s j, S J) = ∑ J ∈ univ.powersetCard s, if I J Z = j then S J else 0 := by
    rw [sel,sum_filter]
  simp_rw [z]
  rw [sum_comm (s:=C),mul_left_comm,← mul_sub]
  apply mul_nonneg (by positivity)
  rw [mul_sum,← sum_sub_distrib]
  apply sum_nonneg;intro J hj
  rw [← sum_filter,sum_const,nsmul_eq_mul,← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hcap hc s j q r vs ok J (mem_powersetCard.mp hj).2)) (ne J)

def holes (n w m a b c t : ℕ) : List Hole → ℤ
  | [] => 0
  | h::hs => hole n w m a b c t h + holes n w m a b c t hs
lemma holes_nn (hc : IsCode n d w C) (hs : List Hole) (ok : hs.all (okHole n d w)) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, holes n w C.card (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) hs := by
  induction hs with
  | nil => simp [holes]
  | cons p hs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [holes,sum_add_distrib]
    exact add_nonneg (hole_nn hc p ok.1) (ih ok.2)
lemma holes_sw (n w m a b c t : ℕ) (hs : List Hole) : holes n w m a b c t hs = holes n w m b a c t hs := by
  induction hs with
  | nil => rfl
  | cons p hs ih => obtain ⟨s,j,q,r,vs⟩ := p;rw [holes,holes,hole,hole,ih,min_comm,max_comm]

structure Cert where
  p : Pair
  blocks : Blocks
  ms : List Mark
  e : ℕ → ℤ
  cs : List Cell
  ps : List Clip
  hs : List Hole

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  tri n w a b c t s.blocks + terms n w a b c t s.ms + (s.e a + s.e b) + fees w a b c t s.cs + clipping n w a b c t s.ps + holes n w m a b c t s.hs +
    if c=w then val n w m s.p a - 2*m*s.e a else 0

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (ok : s.cs.all (ok1 n d w)) (okp : s.ps.all (okClip n d w)) (okh : s.hs.all (okHole n d w)) :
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
  have b5 := holes_nn hc s.hs okh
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
    unfold F; rw [holes_sw,clipping_sw,fees_sw,tri_sw,terms_sw _ _ _ _ _ _ g]; split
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

lemma reject (s : Cert) (ok : s.cs.all (ok1 n d w)) (okp : s.ps.all (okClip n d w)) (okh : s.hs.all (okHole n d w)) (hc : IsCode n d w C) (hne : 0 < C.card)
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
  have p := posF hc hne s ok okp okh
  have q : 0 < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : 0 < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  exact (not_lt_of_ge g) (add_pos (add_pos p q) u)
end MomentCuts
namespace MomentCuts
open CWBounds Finset

def check (n d w m : ℕ) (s : Cert) : Bool :=
  (s.cs.all (ok1 n d w) && (s.ps.all (okClip n d w) && s.hs.all (okHole n d w))) && (allowed w d).all fun a => (allowed w d).all fun b =>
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
  simp only [Bool.and_eq_true] at ok
  apply reject s ok.1 ok.2.1 ok.2.2 hc (by omega)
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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[3106749327405675, 3173979097210972, 146819136328631, 576236771597878, 647461242854189696, 302014457804871936, 2037565935930131, 881640138780454144, 0, 0, 0, 0, 0, 0, 2288354361341769], [-495372741681945664, -473562648712834944, -33734066046775788, -195637240007377760, 7111473393114158080, -19885182125682438144, 256144050097751904, 1592352517178911488, 0, 0, 0, 0, 0, 0, -15270867821495416], [1552451884961307136, -1812749008998767360, 533615200657953088, -1864684612420731904, 52199511820537217024, 15401185112733253632, 16018269636550828032, -43645200253712121856, 0, 0, 0, 0, 0, 0, 46959802885705184], [-1252109163809154560, 310772522627088512, -3507467074214720512, -23111831789906841600, 18380148638950799360, 4281792862324666880, -106481251658927685632, -14699347095797010432, 0, 0, 0, 0, 0, 0, -158975473030230240], [-6736692080383975424, 76733301420359778304, 631201639433690880, -347083898780641787904, -18386595164261068800, -2772607794220960256, 70363073175014400000, 14264853943751411712, 0, 0, 0, 0, 0, 0, -250251217603407168], [-44575737880828944384, 403318016838892912640, -829818149218197176320, 90036832880238608384, 14773514263606466560, -3391604444268134400, 13416263717093302272, -10933274338462357504, 0, 0, 0, 0, 0, 0, -338237468501731136], [-1893329999180319686656, 5473376482795067539456, 2892215027457431961600, 1182516120636009480192, 215989548863090425856, -38494774391763345408, -255967681351273938944, -159065700012575948800, 0, 0, 0, 0, 0, 0, -24012496817879015424], [15338889228613616402432, 4419487244039348027392, 1386153437665922383872, 612639482989890240512, 27000085038872281088, -484288362010420117504, -370913024078418083840, 77573486660912791552, 0, 0, 0, 0, 0, 0, -477873767702170959872], [18818136317547010588672, 7938933080953119047680, 2613534847176973221888, 606903288890710294528, -696847934210830368768, -1532966315887033843712, -1509330592335800041472, -842027418766675410944, 0, 0, 0, 0, 0, 0, 688357494328149669838848]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[-179993266625012256, 54638075404048704, -63941062771528312, -47255666729870624, 2244662381914689024, -2752768053723814400, -75531276110189536, 2662961009549160960], [-1749072607678363648, 2615783526488290304, 395697649514882944, 402148231738640576, -7798323417163079680, -1242539282241338624, -71503195666303032, 5131634462360510464], [-1599201146318853120, 3565318888701584896, 1473122253104511, -2176240299629659136, -4724880131345890304, -16957553744084490240, 19984326949456670720, -13199743735378675712], [-14200489986542862336, 40444616432829235200, -30878894184556318720, -22511286398402412544, 13500469840284344320, 16909665655082199040, 9001556681094510592, 3424858987580242944], [5641366797024499712, 1421100691098033664, -58204168811231559680, 74257569857127251968, -1475379871775425792, -4940739287903113216, 1401515747651856896, -3551649789974833152], [-10982010485051502592, -18023468362708185088, 57378221428050051072, 53764561085085106176, 34002016116122923008, 92371005843973046272, 142713218623527550976, 72832385693271408640], [246019004187106181120, -293839130932499513344, -297157187525081825280, -242366344151893016576, -101494530212101750784, 28584802737021972480, 131905291920013393920, 130063526562265333760], [3003510060492289736704, 1689769777614565670912, 659663069897935552512, 260449334257513103360, 30062959096801439744, -34247006781247631360, 30399389600268124160, 128921875756375080960]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[26506413891879120, 14835714971616898, -1336113876270602, -2086760315805205, -235523045935132416, 173758826603127808, -665640632902462, -30921805679645072], [160655945776226, 181138317453604256, 9055081086313598, 13304049299625858, -217681381458728960, -164682195284151040, -5505312567649530, 818496037748955392], [-696608440887204736, 657236653357206144, 41807728634932832, -249783064272937216, 976537173046367872, 1441298169022246400, -484266822545054848, 404729868520044864], [1782965302586375936, -1589593695676773120, 797081000007191424, -2358596321989969408, 129154425868959488, 80358731545770208, -2591102244325031936, 414045340401620096], [281488443632460672, 1288274246967415040, 922054740798140416, -3986076916850888704, 101756443588761856, -78282946376339264, 3286544309965724160, -197150911000776320], [2300519686431374080, 2098443160895868928, -6415797428873788416, -1161894564473860352, 327671118347089536, -211379053534236384, -664079944327311488, -334837319883068672], [-21627384851780943872, 15463244901766332416, 1327259797765917184, -10041215437790935040, -11125696769935749120, -14942417508441733120, -17332229040276727808, -9351258114717028352], [-70520296131647012864, -83254480333016694784, -50505926021890531328, -30482113668539441152, -9708166953447122944, 7311561031162863616, 17458411606801426432, 18499402359380508672]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[129890224862552, -56714734281943, 9496131467678, 12384820742465, 7272506855058760, -11045475572409278, -12895077738310, 4073222744307086], [-7221337170423422, -442481204653318, -1001581580766132, -1529310664554378, 40117688258108096, 11329339088441156, 707882474435919, -40672403553563512], [68684791341844520, -152137219126620160, -2365722704121258, -6173360944749398, 58046276686613328, 63441436117198616, -39578454825917544, 63988039235734712], [38068738927961504, -132605648814612352, 28420208794835296, 40243842662618248, -87146053620878416, -100537084447361248, 84820144772723328, -120015440444755760], [-54200093739341592, -11400491076531930, -15684608911328258, 307766771720621248, -29336342934696948, -35870099541352684, -270705729958229184, -45078195516394600], [71556921133151760, 29915823153077520, -437082925073573952, 225003699688015872, 48007587285671536, 52337986314372440, 244173555471968768, 55454165580805584], [-45499689596484096, 44429535171200848, 371546056358243648, 319369235324954560, 118164469523125136, 130663903106139328, 294620193477923584, 144514163805753632], [24747357881353777152, 10184410260050614272, 3755695040428760576, 1958378481986743808, 933168671191669760, -600496185466217088, -2736142803323277824, -3965232886252780032]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[7347349014849, 2464977592997, 195025972592, 146330376338, -731441831691775, -89910630250019, -910255689901, 806746473502227], [-66302910129988, -22291656298133, -308321605748, 1345303778293, -796476062569048, 1338213772576302, 5908578686830, -572309815937855], [-3265959449038553, 273808332575162, 80821443509037, 268275941838524, -5253515454534695, -5576403958031106, 414905003840669, -5355307076273253], [-2854095950130042, 20277079199485436, -187220825769924, -546195153732709, 795755444753470, 1017772049421272, -1409642693428774, 797497309760032], [4592846188698196, 2797673483871789, -2282080334886226, 632030615751872, -134328614110732, -1795731645280, 30847666218347080, -137124399755081], [-5006682142768473, -1643041207005651, 5003099104078833, -40101513937470160, 455795608141440, 241584865628591, 2090420285870510, 499215166644768], [-6406686864955354, -1883442309143770, -55678809874851728, -6193049458170273, 890088461774182, 592632785441294, -2859355482195786, 948512395717779], [335072431508965312, 50299483631996520, -34521454906142676, -53288248775236320, -73399393429099040, -58594596144065080, -56574460981096536, -76329446760291552]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[-365812734401, -289413262272, -32414216661, -62288345039, -105775365247287, 6131703701882, -3016526005, 28534439705339], [-223614666735, -658337736891, -38883264472, -48635906924, 40491508470993, 16299528636283, 63204839519, 146587205815918], [-2008493327920, -993204734405, -156737133627, -98604262617, -5525274824801, -212515636416906, 17891222065, 25148964260519], [-37911415874392, -2369916018500552, -6570163463208, -11941760329296, 3747895623788, 9824618687891, -112013944150431, -12786475680886], [-2859030251594782, 46457612665132, 3355298966275, 9122187824909, 8700646047514, 25459940294973, -12847378428886, -9377608716713], [20670252837503, 174936458113001, -212102376107279, 404773681751780, 28109739452, -1050203431677, -3739286101335184, 2616526707985], [-11199406168093, 43011532531465, -351607359911300, -4221569770552696, 2115142407739, 1804637640307, -435087766621769, -1915174987336], [-7453185400143, -4017701379050, -6089050495679236, 466353331307763, 1193959828885, 4076804041447, 395637576258777, -2443553759409]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[8354064009, -2196114232, 932168638, 849840555, -13269625951420, -1842039403805, -4607924831, -2183654719069], [89777317148, 52449211154, -3716419859, 3343039610, -3942482777351, 24118943158318, 2362091646, 3612224654438], [23439843497, -12975623222, 2717194811, 5462088727, -3949623456624, -4853418256895, -2221822689, 28095309565948], [-6304695464816, 345205193430136, -266762413455, -1976225035082, 37560745216, -725924418951, -15094612039372, 43784930682], [-471743180581498, -7648246747088, -1320723361019, 4510076146760, -617657241106, 1582206226705, 21482864872741, 577485217594], [-25379425824555, -24724770962291, 33542221772155, -109071434359419, 131319384810, 236365219177, -541164793781437, 44212245834], [250038919953, -1832696393752, -22529393338917, 570505231183045, 98993851851, -35271431079, -116309382286725, -111164181256], [-15433439534, 2800774038615, 843142657061620, 42199156003952, 37916423838, 128564781909, 43626880034479, -57451205099]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[-3188422525, -2111576310, -216639115, -42000382, 2521111267517, -95705489906, -238242565, -13557048091], [1647324348, -1080036143, -1107279861, -302107797, -155906650775, -4129157600721, -132248579, 156549523195], [24900435714, 18601444003, -2587004176, -7521732154, -49848181674, -276018885362, 1578127758, -7330095775005], [-105904153937, 66451861570824, 171013044486, 218118649319, 56232512289, -13307975091, 3053119676675, 168765715433], [341836855730, -175591522851, 2001911522649, 88267653048490, 808804477, -10200867570, -2579478207552, -90742934156], [-1895942061440, 4782994721547, -5751813872442, -2881410586742, -8678699779, 2949979529, -103639916385532, -11681248647], [-119974635157268, -291324152663, 347445890644, 518510349905, -156093674107, -57458550257, 2147676270182, -405261927358], [-251267184222, -4179762817, -138812166754522, 3371797521338, -9762813085, 38705805903, 7614462760457, 44914993682]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[0, -132709970, -11882108, -136679256, 509115721903, -7113309489, 40323508], [0, 665180159, 566273495, 260313823, -13368605586, -956839869012, -6241407], [0, 529098442100, 237444890827, -18733373340771, -4939609270, -4518397768, -117389712916], [0, 19036499087473, -6836819628, 542942357593, 5361662526, 13308224596, -857569703825], [0, -1321857730627, 6386988563042, 226910289429, 2225175959, 3082428699, -29250051511794], [0, -300899700519, -30551287966901, -353994933154, -615147117, -18334200251, -6660274192419]])
def B9 : ℕ × ℕ × List Vec := (0, 9, [[0, 0, -5605014, -53051216, -139170791279, 1471678633], [0, 0, -118066551, -4952123, -3495678923, -330573071692], [0, 0, 19025716161, 5245654113430, -2001062660, -64216825], [0, 0, -11014585537114, 39949559413, 469917778, 3928370810]])
def B10 : ℕ × ℕ × List Vec := (0, 10, [[0, 0, 0, 17410032, -70612767045], [0, 0, 0, -2644234335315, -651953003]])
def B11 : ℕ × ℕ × List Vec := (1, 0, [[0, 379715971608685376, -30369727488530220, -6986261274547122, -2569449395945680896, 1780660735929466880, 70229689943746856, -1946466487125281280], [0, -709485034718165504, 128500477131598560, 491414261969950272, -4180376547157908992, 7812240044161855488, -13960544694485145600, 12019231801533376512], [0, -20484330405675741184, 18475434038262321152, 35978199118641401856, 23748190510064353280, 47075669438154137600, 28894756200319209472, 8345696102489156608], [0, 4613245890987630592, 35108044956658458624, -82075755459425894400, 46745700132219592704, 40800306536892211200, -14862981441812568064, -24271738524514328576], [0, -61998417343910371328, 131460399750940409856, -53045756825037553664, -91277986612353974272, -43798840809218613248, 64547596779915313152, 68797914462460174336], [0, -129276550052151934976, 187214955333007998976, 138705853503876186112, 41203423247406899200, -97102799075180101632, -207921212918703816704, -179362229238782951424], [0, -1353328920075738546176, -748036194499122692096, -370942546030897135616, -64542028481529315328, 48351305648059310080, -9751568273993457664, -121924293309167812608]])
def B12 : ℕ × ℕ × List Vec := (1, 1, [[0, -134567549166273344, -18968678960576008, -18389602497070116, 823723888493639296, -397211982549030400, 21731290216996756, -44719465788024616], [0, 965358870293118080, 137484629652447200, 194691066467608512, -1569172117884263680, -3789655429666086400, 1475131151737129728, 2430581819838072832], [0, 2395192137473478144, -1817447102581449728, -4721707075487029248, -129516656652809104, -88285152065836144, 4945646984655083520, -3693089794255399936], [0, 1421084129263085312, -8912805973635385344, 7032230641409724416, -344311822200167488, -763920340694223360, 830288739318454016, -2540815098874174976], [0, 5273081113815018496, -5823667248535328768, -5121701477664181248, 2282881357602886912, 2464768725619965440, -4487503223069022720, 6685605995506148352], [0, 972527406827382784, 4267757434167730688, 11640256615070144512, 10372634552924043264, 19751289128896225280, 27295876473151041536, 19365811079706054656], [0, 144764174135946051584, 70840058760161607680, 51174458227704995840, 24997091648531664896, -51704708451216480, -21719822644202188800, -36363155836290035712]])
def B13 : ℕ × ℕ × List Vec := (1, 2, [[0, 29169967593040, 3978914084607, 5616805430282, 11495733381546124, -15666918560221312, 3259092645405, 5341532975376259], [0, -25049671780827716, -2039366044643482, -3618382307446013, 83286557607326864, 35446493625436976, 5830830884146443, -75139964573471664], [0, 13244843360791128, -4772053925359419, -12264308760017550, 100937978300138336, 129847494342014528, -75200822906786224, 163604838751140512], [0, 106592404419960208, -3899413973171660, -165197128242340672, 50010215702354552, 69182284749954400, 438379990120903040, 94612257347333280], [0, -44139639370112504, -62933595012559080, 601862154801312256, 40190243009165104, 54880269191087872, 207759385854841408, 73999112453444048], [0, -281185434507632320, 903899349892166784, 38402433071639568, -7274504377544593, 19702533472761412, 72583926701764928, 74221600316634192], [0, 18437292329937330176, 6150753543434827776, 3222441601458506240, 2279494719053928448, 350901281019394112, -2669666287977542656, -3983614725952881152]])
def B14 : ℕ × ℕ × List Vec := (1, 3, [[0, 94717352006, 32004997144, -190456641594, -966152539322834, -33175375559910, 570783164555, 1016513848906954], [0, -7150397462942, -251380327613, 470580821828, -902904030616008, 1757569232344427, 1851213324572, -800810815482986], [0, 160037183765856, -30481302813592, -115069812244194, 4684923252789583, 4503581424022294, -256244722410345, 4599906502965051], [0, -2026952385126136, 361226229802058, 134045606009672, -639219063999708, -577285775927140, -34099047706992432, -607041090684232], [0, -38256527972626784, -212398232798768, -896306719275956, 540925714598355, 360687537857536, 2242665493912154, 528042258751018], [0, 1179371369906776, -1109961287932624, -51448146194502296, -460697207758697, -428220476016470, -260009715473681, -461416799536209], [0, -345977769538662, 79854407605484912, -1739805461231258, 183593939601834, 184657445716596, 849936500455932, 177239468322172]])
def B15 : ℕ × ℕ × List Vec := (1, 4, [[0, 130832354580, 16590564164, 20351278946, 89730357199274, 3933395567918, -565897585, -49575999936962], [0, 207414363588, 16290696555, 20588810467, -60955251179795, 6835547283294, -4075640523, -109783397792684], [0, 197993493434, 14329007443, 7529134062, -1241212049470, 171902816991643, 14205618651, 11392884974515], [0, -1862106761500, 5169712746125, -47619944363957, -28232391607, -251740937728, 3194313566858560, -130267382325], [0, 3860981205877114, -7068124264705, -31504970358305, -1184542282114, -4959821750755, 1792418643548, 7636426390115], [0, -39746984927202, 77595171280956, -4892985619809451, 466064134035, 343606265644, -73092047699413, -1215877764694], [0, -15527155747547, -7921205524125647, -125654805411447, 634751478165, 788877531094, 10937494176682, -1532045832496]])
def B16 : ℕ × ℕ × List Vec := (1, 5, [[0, -3273655735, 341460493, 1188980598, 11573053397752, 1822163851358, 3876218927, 2936169702303], [0, 858104926, 1272895802, 2751524770, -4844079880677, 4695176649683, 755883679, 16179381624640], [0, 13257732396, 361771752, 1338761852, -1522030699158, 19536695536690, -1378799124, -6125146916055], [0, 886784183594, -384511588292, -10579328767116, 117496579212, -775391942, -388321650144075, 55327651588], [0, 458942136368268, 263715247702, 2627324991595, 146955945961, -269579442702, 976275091846, 97374930150], [0, 3065559937255, -4950664567768, -540469787318780, 21508175972, 62745436316, 14736331419533, 79683798049], [0, -460224319559, 884239294042207, -8120062106356, -4631477860, -34562760837, -655403521750, -59487352902]])
def B17 : ℕ × ℕ × List Vec := (1, 6, [[0, -526005890, -118271500, -131467983, 1741487194183, -145950711811, -475202488, 40907072952], [0, 1186375321, 4514957, 259709877, -226919316104, -2616995141594, -159414779, 323302583053], [0, -1371266913, 1579730, 126721177, -38203372108, 365204516481, -285896751, 2929363884595], [0, -378225352529, 24230260908, 1528181475414, -14877416223, 3906009577, -56283904189371, -6417292299], [0, 67084925046222, 10090568258, -808647220324, 22093179145, 31867744348, -472766007124, 27707183405], [0, 856779896886, -431942418298, 69965775793642, 6625783549, 6254021417, 1893717715999, -3133803590], [0, -8629270632, 119871664684161, 738206805976, 8176150469, -428951502, 71703905434, 66487864]])
def B18 : ℕ × ℕ × List Vec := (1, 7, [[0, -37882940, 2361734, -904881, -279262786556, 6733053327, -56553780, 8023106168], [0, -111099837, -48571232, -16030563, 10396542820, 449362260163, -25445131, -15233263467], [0, -280489220, -145727399, -243941412, -20483307826, -23040229613, -19543653, -693634861331], [0, -88172170624, -556651670, 768570157789, -2124489020, 635131802, 10543584643085, -489956346], [0, 31943374780, 41100232589, 11035897875421, 16911771, 228299650, -804188013599, -3888142845], [0, 12836400186456, 1677530055, -29185760521, -1840239809, 3044254171, 109472929654, -5230680503], [0, -2848854218, 20069531125663, -74266918044, 95378155, 2019717206, 6449108208, -4259271447]])
def B19 : ℕ × ℕ × List Vec := (1, 8, [[0, -7032580, -3012996, -413049, -54186851482, -448030014, 2694902], [0, -2738800, -8627884, 2520885, 813049702, -98333940077, 1003450], [0, -358273466, -3768053579, 2263382211457, -18017050, 58104870, -10850147510], [0, 31190461101, 605816204, 14699585948, 147982661, 31956888, 3065149395312], [0, -3737138019727, -1974476495, -412530647, 486126246, 108657058, 38030851939], [0, 2390203613, -4504972263008, -7495133714, 247002489, 397061952, 901998371]])
def B20 : ℕ × ℕ × List Vec := (1, 9, [[0, 0, 497912, 951586, -15609641050, -166663295], [0, 0, -204925, 2704077, -374040802, 35032579550], [0, 0, 257186169, 651699132142, 40269193, -49871561], [0, 0, -1590407199655, 627639746, -50586488, -9891735]])
def B21 : ℕ × ℕ × List Vec := (1, 10, [[0, 0, 0, 335782, -8088753755], [0, 0, 0, -325478549707, -13511349]])
def B22 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, -35127463282251708, -174511530402716032, 1980508498566671104, -623388995225069696, -515131902311374144, 732508034491647232], [0, 0, -10895430600186384, -125900681326915184, -1381645759011317760, -2039009941235575552, -1035131497239772032, 1241872661656259840], [0, 0, -107254811613055760, -753673756561763072, 530073486771089344, -3318722365368318464, 3794491481639977984, -1773767276138978048], [0, 0, 4547026638427265536, -19654913110922194944, -622371870732633344, 801311727170907520, -5913028417798866944, -6258131140336218112], [0, 0, -24895496611842551808, 5435186434074313728, 1831187061244964864, -6555358384906373120, -15624934783666898944, -21417014414249279488], [0, 0, -48824555657646981120, -26445564444945653760, -4964583612175578112, 13617996110406588416, 20295831872583950336, 30643487392339857408]])
def B23 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, 39897195724921, -7595813704289, 17908813216657410, -29638845072493460, 113944836290531, 11106182138128948], [0, 0, 10961776029641600, 23125191204271184, -242933411647359296, -73115045612279024, -34828623599492056, 196945305689948768], [0, 0, 2954229060398476, 79339242090472896, -216953421096829152, -235849014261158176, 454983915078384896, -284190583844655424], [0, 0, 187096843769387680, -1118331636450994048, 68005248180816544, 182447394889456448, 551992256795169152, 370134469879931584], [0, 0, 1787882723415521792, 1020653569633827456, 469347035475210240, 549897692654241088, 754750150733671424, 697206775013722752], [0, 0, -2895406434200801792, 1336235116227891456, 843014585732284544, 1200603660233282560, 1956857362887286784, 1835897292975511808]])
def B24 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, -33838281100, -33724066805, -1141092488956960, -113736772318369, 396025965816, 1271800323171586], [0, 0, 18401263979, 39428329759, 1030090229455391, -1829227321440279, -992945023852, 760636862533769], [0, 0, 693250322754, 50081292069664, -6066513842297710, -5899097502808449, 232732915799660, -5970660650642217], [0, 0, 10245208154965, 129437358080758, 604877517826663, 556960438404958, 44700285266468584, 578605225746822], [0, 0, -1377856458979218, 98803470002929376, 273753112607337, 269711315930647, -296377742563806, 272414240391966], [0, 0, -207611345389504832, -2894931880121792, -11992506839890, -16353499628486, 56563816859717, -17840689304990]])
def B25 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, -8645666053, -18671027562, -40777935223029, -3640803213638, -4614428314, 115021298184766], [0, 0, 2329678502, 20579621802, 157374723550335, 6793213911444, -7925412184, 56008317652457], [0, 0, -21492392073, -34251207622, 12560089152176, -259867056970608, -51599287337, -3772791513966], [0, 0, -183856584189, -20316215453894, 164587383678, -762531996365, 3880287872068275, 186571540296], [0, 0, 74555499860012, 8089057566552826, -1299780454187, -1155507078994, 42355600550396, 822992872230], [0, 0, -17258233971890814, 159066593721052, 540214053453, 1447502362125, 15410976385, -1034069660703]])
def B26 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, -100352845, -951770700, -7551267047779, -2114941861689, -3773901066, -10663823312841], [0, 0, 772004788, 2201158565, -13738965587788, -504710679806, -1020519271, 9828935688671], [0, 0, 22126661, -545580437, 2505839852931, -21135683240016, -1220144597, 2417376931026], [0, 0, 19676757857, -3339254059303, 79292685300, 40265940338, -387757715024273, 73389730501], [0, 0, -5509255115539, 793828612004706, 55075358529, -25280683751, -6836506096647, -102365838047], [0, 0, -1696835489929008, -11776075988185, -56270027064, -1604957214, 15305326280, 57178087753]])
def B27 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, 17037038, 17162987, -1875539140043, 155600457538, 136357998, -200949019812], [0, 0, -19036838, 43816348, 231775117592, 126887119907, 343242385, -2064999192209], [0, 0, 35579853, 66832656, -192640382234, -2552476609593, 136124173, -178462831986], [0, 0, 12102080362, -314021902257, 2654365655, 1707421441, 46597029368645, 8141384055], [0, 0, 328644347887, 84590640373009, 763433216, 2045549752, 569978693559, 2097984440], [0, 0, -189444902159300, 735650304029, -2070516533, -2558908499, 54159812127, 1381438085]])
def B28 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, 1667047, -23565222, 232764836885, -8031504218, -13255910, -14643557294], [0, 0, 17303476, 32391827, 9080315701, -202720497271, 3262058, 255520423008], [0, 0, 10342586, -2229936, 22118013850, 262596732680, -28204382, 207548582783], [0, 0, -1021629215, 22482263481, 418031242, 471973315, 6714827184851, 271086313], [0, 0, -25642270148, 11114814650227, 1091639805, 701882516, -37218074003, -888737191], [0, 0, -25602837629819, -59078920320, 266218087, -235853918, -3697607861, 1544745632]])
def B29 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 515898, -4264085, -36272350450, -396276096, 1029340, 303087834], [0, 0, -793637, 7601681, -597153841, 55624363912, 3787604, 1261882700], [0, 0, 19852885, 22589674, -727932542, 1911768589, -3753330, -84616217656], [0, 0, 273991661, 4556676038, -36840192, 83754241, -1264755585919, 59590872], [0, 0, 2158586818, 1743306238852, -198127309, -251238981, 6281282373, 461659863], [0, 0, -4285052853679, 5309342259, -69552460, -39767259, -909216309, -1004213047]])
def B30 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, -92067, -28712, -7412190514, -113575901, -200939], [0, 0, -75439, 1082624, 187744473, -12252579562, -292667], [0, 0, -246630909, 358754355835, -2225466, 31350676, 13223858003], [0, 0, 158378609, -13489072950, -9715932, -10082918, 365952434715], [0, 0, -958153052600, -673067343, 11801113, 6011390, 389865062]])
def B31 : ℕ × ℕ × List Vec := (2, 9, [[0, 0, -49538, -255728, 2183186320, -21399782], [0, 0, 171086, 103439, 43079737, 4394954031], [0, 0, 25801552, 103008438500, 12041555, -2543432], [0, 0, -339355765405, 85003038, -7560020, 13282475]])
def B32 : ℕ × ℕ × List Vec := (2, 10, [[0, 0, 0, 27145, -1080007368], [0, 0, 0, -51380862085, -1291419]])
def B33 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 245655652629948, 27684069113688944, -72418036144823808, -92881264462918, 50484723764530912], [0, 0, 0, 2379188793135762, 238998815317379104, -69970432406914184, 11895848338326762, -231417738139578048], [0, 0, 0, 54512733499886608, -514776755334831168, -432953307911881984, 1233603281252926464, -336761786325441088], [0, 0, 0, -3010050293704472576, 1091820085584855808, 1001180277606419968, 1173203897365516544, 854236452874277760], [0, 0, 0, -6493754379282605056, -5141682149208420352, -4871550203785562112, -4700085871908359168, -4145545852339688960]])
def B34 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, -560679253855, -2269422267767437, -639106866001362, -314566495342, 2879141565991952], [0, 0, 0, -2360088510426, 3378571080939228, -5386051131099200, -22133059982503, 1467497795222593], [0, 0, 0, 248213923154684, -22276132565249476, -19978908026987412, 3180714583871840, -21993176581479124], [0, 0, 0, -4130536795974882, 6120401021831328, 4985189158008763, 115590915509514144, 5942704697402089], [0, 0, 0, -326328180683837056, -1944643068471692, -1559658112934456, -11390875970466960, -1943827002442901]])
def B35 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -14472083320, -38947824049655, -18988186697592, -40103341292, 203865377581024], [0, 0, 0, 6929054444, 312786253641790, 69727983883486, -50074493677, 66251318396490], [0, 0, 0, 29405143584, -87820363927531, 376561918453827, 29407624262, 18295492730215], [0, 0, 0, 8113830625038, -794223418797, 365580206942, -6226285263198141, -1341909994002], [0, 0, 0, -23521404822459240, 371994397446, 1994837900940, -30651720705256, -1418908121623]])
def B36 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, 929846457, 3528720744155, 2211282393048, 5782849686, 18693596111587], [0, 0, 0, 1368214680, -31140721198685, -3687962549527, -9254361383, 6314573561634], [0, 0, 0, -115513472, -5242550872391, 38220730405219, -2356872428, -3531547169838], [0, 0, 0, -870467000923, 197682402894, 4687553129, -572220195964032, 139188910788], [0, 0, 0, -1914489509607489, -62827481322, -4364891006, 2912344522664, 106704577802]])
def B37 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 18801752, 116170183046, -87423690566, -319277956, 2348687576709], [0, 0, 0, -145647720, 2902339759115, -678167340656, -454212386, -168797833749], [0, 0, 0, 120063378, -768898429270, -3269812166825, 349726865, -83679016466], [0, 0, 0, -49901149381, 10138536381, 3504559223, 56833575471600, 7355270273], [0, 0, 0, -187969275509312, -10408206650, -4518954320, -165039325952, 1828901381]])
def B38 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -703306, -61699907618, -12520723483, -10105894, 278399674483], [0, 0, 0, 27397723, 312263790287, -22329941398, 44483744, 68200727948], [0, 0, 0, 5046713, -23281991008, -395688586122, 33469958, -22955499989], [0, 0, 0, 1905311482, -927813348, 619297408, 6721187322451, 66210558], [0, 0, 0, -19924118441879, 1655408760, -368456965, 5648316886, 300178315]])
def B39 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, -1253247, 39984493686, 995131923, -2545111, -2024733457], [0, 0, 0, 2426986, -2324020766, -1399669913, 54085, -46582750284], [0, 0, 0, 1885004, -1325052494, 50300166529, 4645646, -1445259779], [0, 0, 0, -392336243, 63713592, -87553584, 966479871550, 553732], [0, 0, 0, -2634902762807, -91818041, 92530594, -1069607194, -135480503]])
def B40 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, 644602, -6527103113, -183451093, 285241, -146162364], [0, 0, 0, -374848, -243227853, 8579453188, -1414243, 93475311], [0, 0, 0, 81051, -261291257, -136402675, -341219, 11839560525], [0, 0, 0, -94944558, -7028616, -30319694, -183081397566, -5780221], [0, 0, 0, -410542138879, -40037707, -19055775, 212908530, 1713459]])
def B41 : ℕ × ℕ × List Vec := (3, 8, [[0, 0, 0, -31221, -1335798047, 16980884, -17700], [0, 0, 0, -50786, -24281332, -1910086545, -48091], [0, 0, 0, 4563122, -717289, -1321819, 52857650085], [0, 0, 0, -84794328719, 2010095, 2228781, 7320251]])
def B42 : ℕ × ℕ × List Vec := (3, 9, [[0, 0, 0, 276, -383893020, 1665066], [0, 0, 0, -16068, 2932087, 676013929], [0, 0, 0, -24235493688, -19896, -575966]])
def B43 : ℕ × ℕ × List Vec := (3, 10, [[0, 0, 0, -893, -188278175], [0, 0, 0, -12132209494, 57567]])
def B44 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, -5259239351644840, -5418928672422134, 25083064849165, 10418769369682942], [0, 0, 0, 0, -10034986001644478, 9085642250277900, 36534419239705, -340046146061079], [0, 0, 0, 0, -14570248304815042, -17737849908068114, 249226604645768448, -17180525591554068], [0, 0, 0, 0, -394525265206981824, -451643933959843648, -85116565169459840, -433851054644169856]])
def B45 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -30555424294261, -33577941718953, -187072386794, 438208704858982], [0, 0, 0, 0, -1099678237079856, -672554150357924, -59930062237, -128213177358122], [0, 0, 0, 0, 813512096771864, -1321662579789497, -1758187032290, -44549162266052], [0, 0, 0, 0, -8361932888466, 16263451601717, -15938998661696232, -6141264813328]])
def B46 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 2751871970775, 3067424394655, 16008782826, 34096999534767], [0, 0, 0, 0, -3929434942381, 80235698811371, 1743329666, -6901007980069], [0, 0, 0, 0, -102439509026577, -4272682268451, -71954391625, 8652013354210], [0, 0, 0, 0, -831044263751, -104584180304, 1134493728281639, -456173048777]])
def B47 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 92087025666, -32630813532, -973437834, 3814425659366], [0, 0, 0, 0, -3059144262480, 7149267978776, 703183346, 135012360187], [0, 0, 0, 0, -7727801070970, -3309685009644, 1434517209, 158250271858], [0, 0, 0, 0, -20871127829, 1906696984, -105132151230665, -26309448750]])
def B48 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -14555938717, -9476110578, -8595211, 391258403183], [0, 0, 0, 0, 4722012813, -677297907141, 144480930, -16228188940], [0, 0, 0, 0, -766261725108, -4656478561, 173724955, -28619915722], [0, 0, 0, 0, -2324124539, -2219791732, -10371325662152, -368065045]])
def B49 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -1101603621, -17776473, 5995611, 49095688825], [0, 0, 0, 0, 11858601565, 78817037141, 18177931, 294617688], [0, 0, 0, 0, 84202543211, -12675936475, 3759058, 1884737188], [0, 0, 0, 0, -91486705, -267657729, 1222664820296, -151462643]])
def B50 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, 418319954, 324898431, 159377, 8408660431], [0, 0, 0, 0, -213453815, 10277266480, 536806, -386479615], [0, 0, 0, 0, -10950635725, -206652361, -2405132, 552764722], [0, 0, 0, 0, -38641051, -10063670, 176560570606, -1035332]])
def B51 : ℕ × ℕ × List Vec := (4, 7, [[0, 0, 0, 0, 1491672159, -915625427, -120299, 55302113], [0, 0, 0, 0, -925775179, -1507783588, 257110, 7017796], [0, 0, 0, 0, 52395046, -41983613, -135314, -2108373530], [0, 0, 0, 0, 4559192, 2901293, 33487635787, -2093686]])
def B52 : ℕ × ℕ × List Vec := (4, 8, [[0, 0, 0, 0, 354369299, 1507439, 3369], [0, 0, 0, 0, -1661472, 390579394, 6720], [0, 0, 0, 0, -91129, -166595, 9660868494]])
def B53 : ℕ × ℕ × List Vec := (4, 9, [[0, 0, 0, 0, -102757612, -1125843], [0, 0, 0, 0, -1511496, 137956829]])
def B54 : ℕ × ℕ × List Vec := (4, 10, [[0, 0, 0, 0, 50953149]])
def B55 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 394458861075989, -1479995401757, 1719175200593748], [0, 0, 0, 0, 0, 5077902357244529, 16416568809945, -1165093169884975], [0, 0, 0, 0, 0, 147126168077648, -51021477466999256, -77680723110883]])
def B56 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -4096164271759, -38854575700, -102254802895367], [0, 0, 0, 0, 0, 427062224570351, -247649481510, -17107337301091], [0, 0, 0, 0, 0, 2283397523081, 4050264936412922, -1630480840084]])
def B57 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -36791736668, -2665695958, 10071312167164], [0, 0, 0, 0, 0, 26080868646805, -6816936558, 95274802679], [0, 0, 0, 0, 0, -75521922929, -290015477742875, -77037793737]])
def B58 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, 22629717339, -52659995, -883042221824], [0, 0, 0, 0, 0, 2467605946795, 52825670, 63237318576], [0, 0, 0, 0, 0, -522637992, 26307695100707, -1582246259]])
def B59 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -314324448, -4726403, 88937215608], [0, 0, 0, 0, 0, 212346473453, -10118130, 750480436], [0, 0, 0, 0, 0, -122556400, -2582268976714, -137663025]])
def B60 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 172243771, 926364, 11716880056], [0, 0, 0, 0, 0, 25384866548, 2983086, -373169982], [0, 0, 0, 0, 0, 36310890, -306031195552, 23661762]])
def B61 : ℕ × ℕ × List Vec := (5, 6, [[0, 0, 0, 0, 0, 6071561, 207182, -1986995901], [0, 0, 0, 0, 0, 3264877503, 104162, 9976329], [0, 0, 0, 0, 0, -1423970, 44192461443, 4603548]])
def B62 : ℕ × ℕ × List Vec := (5, 7, [[0, 0, 0, 0, 0, -15855406, -25461, 493476447], [0, 0, 0, 0, 0, 556348612, -107331, 17875484], [0, 0, 0, 0, 0, -1598237, -8364851314, -482937]])
def B63 : ℕ × ℕ × List Vec := (5, 8, [[0, 0, 0, 0, 0, -123674430, -7628], [0, 0, 0, 0, 0, -149088, 2417235000]])
def B64 : ℕ × ℕ × List Vec := (5, 9, [[0, 0, 0, 0, 0, 43835678]])
def B65 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -192850930837, -435049805447168], [0, 0, 0, 0, 0, 0, -19134550253262588, 8482053735644]])
def B66 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, 8563576879, -48946003406727], [0, 0, 0, 0, 0, 0, -1665429179804220, -291382949053]])
def B67 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 273382376, -3476565496762], [0, 0, 0, 0, 0, 0, -118937314361886, -9352726309]])
def B68 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 5010863, -303341940245], [0, 0, 0, 0, 0, 0, -10644930383310, -175842097]])
def B69 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -2358664, -32176519828], [0, 0, 0, 0, 0, 0, -1049866605700, 76959310]])
def B70 : ℕ × ℕ × List Vec := (6, 5, [[0, 0, 0, 0, 0, 0, 196718, -4232972750], [0, 0, 0, 0, 0, 0, -125070017916, -5812341]])
def B71 : ℕ × ℕ × List Vec := (6, 6, [[0, 0, 0, 0, 0, 0, 6290, -695682716], [0, 0, 0, 0, 0, 0, -18045111001, -163165]])
def B72 : ℕ × ℕ × List Vec := (6, 7, [[0, 0, 0, 0, 0, 0, -12522, -174646868], [0, 0, 0, 0, 0, 0, -3407984433, 244348]])
def B73 : ℕ × ℕ × List Vec := (6, 8, [[0, 0, 0, 0, 0, 0, 987472595]])
def B74 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 427322384148483]])
def B75 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 34919837189524]])
def B76 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 2336502228475]])
def B77 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, 214383637631]])
def B78 : ℕ × ℕ × List Vec := (7, 4, [[0, 0, 0, 0, 0, 0, 0, 25262489886]])
def B79 : ℕ × ℕ × List Vec := (7, 5, [[0, 0, 0, 0, 0, 0, 0, 3194850151]])
def B80 : ℕ × ℕ × List Vec := (7, 6, [[0, 0, 0, 0, 0, 0, 0, 521808022]])
def B81 : ℕ × ℕ × List Vec := (7, 7, [[0, 0, 0, 0, 0, 0, 0, 133620756]])
def data : Cert := ⟨⟨611393460581450092008233898225445941097104377, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59,B60,B61,B62,B63,B64,B65,B66,B67,B68,B69,B70,B71,B72,B73,B74,B75,B76,B77,B78,B79,B80,B81],
  [], (fun a => Int.ofNat ((1391573673233000675466241485485076581949515516606695978346799343148646748284185314396318941627916195379937715560293821196690943926989307820748435988889229101160712241989704620732991317586190560814562606202856189877531117150991224633770211435386154904866929565991483710451455852634336393352459454966894311801338788521321632694340422344328799184721107537235424157317557075129136043862717115684518451995251042550015431284367144269237883627612979500085470402831030767266046833015332106371911588254583866202036027318072863163316213032436460004609808835486858033770390260137450467439541542268514573247701378112073402185269882082155643795087938996230598873317376 >>> (145 * (a))) % 44601490397061246283071436545296723011960832) - 22300745198530623141535718272648361505980416), [(6, ![0, 1, 2, 3], ![0, 0, 7, 7], 2, [], 3212681779702953271430322781407559024640000), (2, ![0, 1, 2, 3], ![0, 0, 7, 7], 2, [], 7078571007769666204605116237305983650496512), (5, ![0, 0, 0, 1], ![4, 10, 0, 0], 1, [], 1608226020339085422500420941407075721805824), (3, ![0, 1, 2, 3], ![0, 0, 7, 7], 2, [], 2197624296939582545271973120424089088950272), (2, ![0, 1, 2, 3], ![2, 2, 2, 8], 1, [], 1384096772592194000862677427989981618503680), (2, ![0, 0, 1, 2], ![7, 0, 7, 0], 2, [], 4203230481173301237926133657277454012645376)], [(6, ![1, 0, 3, 1], (6468), 16716, 840, 7, [(0, 1, 0), (0, 1, 1), (1, 1, 0), (3, 4, -3), (1, 2, -1), (1, 3, 0), (3, 10, -3)], 1005234543997458595454440718729216000000), (6, ![1, 3, 0, 1], (6468), 16716, 840, 7, [(0, 1, 0), (0, 1, 1), (1, 1, 0), (3, 4, -3), (1, 2, -1), (1, 3, 0), (3, 10, -3)], 1005234543997458595454440718729216000000), (1, ![1, 1, 0, 1], (2772), 6804, 840, 7, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (0, 1, 1), (1, 4, -1), (1, 6, -1), (1, 6, -1)], 1789157802414528147273178900857956073472), (1, ![1, 0, 1, 1], (2772), 6804, 840, 7, [(0, 1, 0), (0, 1, 1), (0, 1, 1), (0, 1, 1), (1, 4, -1), (1, 6, -1), (1, 6, -1)], 1789157802414528147273178900857956073472), (6, ![0, 3, 0, 2], (7603), 20075, 840, 7, [(0, 1, 0), (0, 1, 2), (1, 2, 3), (1, 2, 1), (1, 2, -1), (1, 2, -1), (3, 8, -3)], 172069684647419823270206055303297892352)], [(6, 6, 4, [], 50234118768440455676821504, (29136:ℤ), (fun i => Int.ofNat ((60566880166749173086701 >>> (11 * (i))) % 2048) - 1024))]⟩

theorem solution : CWBounds.UpperBound 35 14 14 804 := by
  apply MomentCuts.proof 804 data
  decide +kernel

#print axioms solution
