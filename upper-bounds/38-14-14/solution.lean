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

def B0 : ℕ × ℕ × List Vec := (0, 0, [[-6248005, -585361301, -864597006, 19488698, -17497192578, -10800827405, 247413444, -14720276968, 0, 0, 0, 0, 0, 0, 52331611213260], [-859491794706, -177341943621779, -271038008020554, -2384388337242, -5289593953078752, -3299662842289102, -1690881017268, -4450342729549366, 0, 0, 0, 0, 0, 0, -3707894603517], [26975652900783544, -76599579536186976, 13693568442983874, 433762321857261696, -632367670051897088, 784184846085368832, -108173422823904240, 172216155781347840, 0, 0, 0, 0, 0, 0, -1419115233414], [66783290434095264, -165545291765517632, -80817886793077856, 1032413925447929984, 150229032579031328, -195652359773086656, 1929880815532633344, -23275321396729068, 0, 0, 0, 0, 0, 0, -9386306504203], [-101710169175538192, 381929605905052416, -5527452006815121408, 4836847328935683072, -465257998658938368, -4224109753532284928, -3126447737027776512, 4004954960211195904, 0, 0, 0, 0, 0, 0, 25082952004249], [-642246450802691712, 1884000065442503680, -8598783099172242432, -442491499543906112, 2971955062106527744, 4422620499257089024, 200741804244823840, -6362619981938874368, 0, 0, 0, 0, 0, 0, -5109997829847], [-1241957918391189504, 1662890584727971072, -12212768339710171136, -19164488602863251456, -11291230256955260928, 400613068533646464, 11012557186848690176, 13807363920407703552, 0, 0, 0, 0, 0, 0, -36962577016883], [14821701761168019456, -49097722454368755712, -8624639746928333824, -4892440104683904000, 3552272646840756224, 504721766459626112, -2719258734296222720, -2113831952039169792, 0, 0, 0, 0, 0, 0, 22051864170805], [-645536227564073648128, -197000899262505713664, 8378252228421392384, 13283665706232963072, 6863075433020162048, 1092454796973965312, -1757145930545422080, -1509049231670653696, 0, 0, 0, 0, 0, 0, -43186106033637]])
def B1 : ℕ × ℕ × List Vec := (0, 1, [[8177769541337324, 365716112178534, -117503446469434096, 170903688469335552, -179918243657259168, 197160441175120832, -79919034519358976, 53955838650048208], [-27785661270363516, 31921473905695648, 168189330695479680, -315402950735003328, 55037210832910352, 365536391196506048, -126686568615143584, 29470732591679204], [-68057549168163408, 143697440573615760, -55320772387690688, -147051349144357728, -84750421487926256, -209145555391731328, -155534412842579872, 605905991384170880], [-276667086601176416, 528494167275836672, 29728087385724808, -503616592625332288, -1009675443539828096, -89874872246499840, 728411266251291776, -261195292356092480], [-288205214462772384, 755999042447817344, -1225748629299394304, -67345592846470560, 1006469406513210752, 556529325287934144, 888514025205692416, 221035211931094624], [633167588996401152, -1387460069905603840, 1325894178823035648, 630190460308369664, 41933458887041792, 782456061811268864, 2339456180271552512, 1550658328863510784], [-3540026732643282432, 6035988042507273216, 5617989268092595200, 4895078932058778624, 1556571717076233984, 495077599015418432, -282764261083507552, 187853738127340896], [93002204227297705984, 47990039496745992192, 7010950586448861184, 166203067249948032, -340796460433531584, -230742654920646560, -334321705676418304, -467716367685534976]])
def B2 : ℕ × ℕ × List Vec := (0, 2, [[1972817949285, 175752403732938, -658977478354884, 4955751927, 1620664494356609, -1401822552046290, -1976934346941, 246469276423196], [3024089892635888, -8504331962365394, 18066882594467580, -17515369770460698, 26629869636032124, 21939765287747940, -10463390087030436, 3940996130326300], [-10838285086003812, 21194369252007128, -34174783787657796, 27638827172745440, 8948841431559201, 32943335776648164, -25525831582461508, 21921796702745328], [38463161602499520, -40512772626555720, -11045843578041708, -29084916126886452, -41958264681400120, -43320158229350800, -113548407589634112, 27646998227949988], [103414682170752096, -97969233841854864, -105044257371991120, 36308469667306368, 33999392926516968, 50197910876731488, 2700836174022644, -149857930973540992], [80076173960926048, -175487770004820000, 173692650331958560, 321369427817164032, 42922323829475984, -31879887532922388, 17374199137309250, 125468335615261184], [-238150322773704064, 220659485914005344, 268962349710246144, 216250262487122880, 71821985036894400, -97762068146805488, -343998118390793344, -467388977710855424], [5652505320975901696, 4531583283162115584, 1333274476124850176, 294777720958988544, 68829622302983504, 47809034068196928, 75327143175485872, 108035155634726912]])
def B3 : ℕ × ℕ × List Vec := (0, 3, [[-34506069335, 578935415849, -1526617648210, 27998303115, 54826917175128, -80383249999363, -17740596238, 26369274509196], [333151849593, 336441996487522, -409458650029596, -3549325014017, 5390940605771, 30334758292346, 246616604563, 50175368397212], [283243981519235, -518237163679999, -615390388321757, 2874035623356626, -2906130896152026, -1929955344052373, 217358950957513, 132420656755022], [4769882539726670, 392599144992497, 296077195256909, -6110685110672421, -3887198668511622, -2295337729811242, 3328711567894124, 1108709002401226], [2922142367853773, -1016207195167637, 286938172738915, -232230090358313, -1224523901469077, 1835145014520773, -7407768642440244, 8178232951141444], [-16063824085508722, 11680196177385348, 6465297138893930, -15134299488466526, -13176622557145136, -14363339023437698, -26581757577469916, -16292919294305644], [-43268507646540680, 15711134280400012, 17278878613284292, -4809209151322800, -13530331898830714, 2241854273398231, 23675898571557936, 35586040702966092], [-97524986487743808, -175619344530810720, -143007440520160240, -78028534061756720, -19529417303663012, -7756211082383325, -2374331830056424, 12491819092804530]])
def B4 : ℕ × ℕ × List Vec := (0, 4, [[-12721387263, -3397870324177, -2701433740498, -23037170676, 6983870414881, 8023991033564, -145047252, -8878165466993], [-10684716128, -4160591149110, -296455515544, -16205688695, 13292383520634, -11100163285023, -19221341, 2106649938175], [-39827893327, -5444274719398, 44945014359065, -105417309529, -4683449445986, -9254481252393, 34885493217, -23640085108087], [-1216470091079, 87890759500754, -24234567400745, 2214488027246, 5900349669209, -35410862481098, 314877917670, -53630232366698], [-28143647292981, 136935355722527, 101937343567445, -522528650429533, 114604695313038, 103227680924941, -75258922286126, 101419971690879], [60171192882216, -144519987780157, -122087769349860, -267827516044238, -131836133218418, -123278717817077, 874363990629643, -122070702625244], [-1276339790976740, 233258624125530, 206829834214773, 255058285904519, 220316851441999, 212384060860178, 326465680130162, 214213863984809], [-2432378474823399, -2192445094831882, -1805052893395206, -1686221758617946, -1972609682034877, -1830966628967369, -1771859532560457, -1810305219782132]])
def B5 : ℕ × ℕ × List Vec := (0, 5, [[-118122538, 7506085923, 17883654317, -11730404, -838563660882, 460414842912, 22469049, 191921829979], [-410645207, -72841404339, -91823655881, 973982158, 337830473699, 1139271152882, -554472363, -1245591074219], [1413465483, -149647345257, -1197266654616, -1506522316, 1027209881646, 1276549303279, -629159992, 1543198937689], [-2494673908, 1959235754655, -3484103374457, -11658898956, -877028880132, -1052737479857, 958419180, -1058486841075], [2392511110, 5707216062983, 2376077723857, -80463959984, 929111065453, 1168491191145, 1711577654, 811765819973], [-2369638492416, -612800018407, -111369148294, -49512519340497, -67713711210, -76391005976, 1882278489916, -82962371504], [1780019796742, 9352147864, 2188762577, 3705445183332, 23060756030, 38136344142, 99716510263847, -1650548955], [-139424850670151, 89876520246, 63592520582, 6756252203615, 72510871432, 48812207607, 2237741080734, 104620645821]])
def B6 : ℕ × ℕ × List Vec := (0, 6, [[6804241, 3475077361, 2463389685, 16508896, 86115587626, 16352237650, 4544595, 5980978212], [38355647, 1061600988, -9204064717, -25237135, 30352130880, -151933035638, -7202999, -18452205637], [54984177, 53566206602, 64364163328, 135526136, 8461645613, 29884796750, 4993309, -261172368422], [125062007, -48123792437, -389537800631, 409372012, 12869277108, 38110211391, 203859038, -101091127026], [118928640, -521299367802, 87520802841, -4924156575, 23243557997, 5892383897, 329978544, -83924322625], [62791877335, 40818273704, -10666228429, -4573191041411, -919903592, 1101648495, -23175478789, 3479103807], [-916368036167, 8246016282, 4032189582, -72926349223, -888122382, -1450533816, 11920664629898, 2487349016], [-15096381057645, -2114561601, -4269417153, -201406323214, 2304902326, -2411952444, -1161720734831, -4992115704]])
def B7 : ℕ × ℕ × List Vec := (0, 7, [[888311, 101186789, 225449190, -58621, 11067964762, 815370406, -225062, 101864143], [5801828, 14157518, -124676213, -1597773, -1440584278, 19655228446, 427479, -542733879], [-2755915, 15100941837, -43258015362, -140701922, 795094828, -313704185, -5103422, -3139815950], [4461550, 6742816991, 6832771290, -51083254, 483950743, -1622031229, 2558107, -61420304383], [12122278, 65015850176, 21980906930, -632664528, -1150258691, 272410146, 35291228, 9567103771], [-311701879, 5333329284, 54798205, 552184523789, -51131264, 41307304, 2078039915, 130915714], [-1860070229268, 521896712, 361242365, 876787399, 85676745, 566442086, -513343549984, -74026935], [532401836992, 850818602, 458114193, 7552092555, -91372161, -116261050, -1929112885343, 98764375]])
def B8 : ℕ × ℕ × List Vec := (0, 8, [[-444882, -57202914, -50951438, -214003, 1989137289, -162243108, 3566], [470626, 51320386, 143149849, 460426, -300391092, -3745914406, 71104], [-123998, 1609473465, 6201079750, -758928, 224781184, 240998495, -326277], [1063649, -8607559299, 2241658405, -76778581, -191501088, -16914372, 621909], [-541967039, -704818986, 193150539, 84659322039, -5639928, 8512350, -137911806], [-308669190929, -18286584, 2229129, -1976997041, -72439608, -33389142, -502192100], [-753562921, 30616386, 15927710, 745129959, 1163634, 9667856, 460237439151]])
def B9 : ℕ × ℕ × List Vec := (0, 9, [[14547, -2816070, -4186839, 9762, 378152690, 1606014], [117377, 14252345, -1882489, 34788, -3962598, 953116919], [-7485, -115071867, 1088630912, 1217386, 11179530, 3917293], [102720, -1705991906, -180284494, 15481001, -14807419, 25092173], [117627751, 138150529, -2391142, 15200298014, 616607, -2637260], [-64659507984, 845261, -968387, 500362088, 2436252, 7940143]])
def B10 : ℕ × ℕ × List Vec := (0, 10, [[-7503, 1166260, 2449928, 813, 115016287], [6597, -17776266, -267038988, 95169, 5868369], [21450, 425537588, -28407360, 3862082, -3709860], [4183557, -33435256, 3553360, 3710354331, 237377], [-21413653193, 807696, -604794, 24152604, -1392360]])
def B11 : ℕ × ℕ × List Vec := (1, 0, [[0, 2695743920419130, -12634997122082714, 907246668115983, 43259872549506768, -48938125373042488, 282363573355960, 14614654280578350], [0, -47956683290413128, 190572460944857664, -48822262478058832, -281139682949714176, -449647180315012032, 582983101218616960, -508118838256697536], [0, 146980163414804384, -905375529077897216, 1526459228447836672, -1241920941289903872, -794730002833212416, -668579588451154432, 123233466369486352], [0, -330242922555122432, 1393935866083488256, -919536356632503040, -996291433225929984, -965973533811461632, -866437823480798976, 1054286266768301440], [0, -131252215391531072, 387646958300205888, 1328609003403832832, -399533204388744320, 581839573438471680, 3147058334476275200, 3347027058575615488], [0, -3112372720479703040, 9813612396324018176, 9441649846686347264, 4540236544492859904, 708229930782704768, -2163285130511356672, -2553639423723420160], [0, -53314076638005944320, -14033283401472045056, -2828616347098937856, -135767755237377120, 555295805613953920, 440998124546897792, 130058846029300880]])
def B12 : ℕ × ℕ × List Vec := (1, 1, [[0, 6632139534587944, -11791342870719454, -95668715729152, 7739545465656474, -80432409702323, 84377839765358, -1572961720578861], [0, 4829099843680274, -7335343475691924, 846444769086598, -14531663559918490, 46664948415354720, -13256067595462394, 698982230121395], [0, 55879248341188728, -93913649086572528, 94259410415908304, -201414274077355744, -80222970779386928, 13974283847677880, -52305120890054472], [0, -16393260141908162, -43748726687399048, 90099525552182192, 2481292190564840, -60539846968427592, -178184747329939072, 259098954570564000], [0, -114738383315134416, -46021518413641680, 291036447284612992, 61752657060005480, 119317365000368416, 363061359577789824, 160732645591893280], [0, -164386427337270080, 127106055475320960, 588974039422275968, 256172814594298464, 10507654012647652, -359705829846487808, -441120973770177920], [0, -3279905179710551040, -1956793359831429632, -888277149611391616, -271407264079270560, -112062500052502320, -289547976246487424, -451742640399935360]])
def B13 : ℕ × ℕ × List Vec := (1, 2, [[0, 15873068701002, 18315661030651, 60287838575, -142888552020032, 120457438993106, -714313177, -12002337199278], [0, -424336025267639, 942933597679516, 7990836144333, -439721257403364, -565605448224408, -1314251497568, 436179209046334], [0, 1465531007320109, -930788315940915, 64606396189159, -943539124853924, -1060190158442967, -4702269245605, 1110743448296624], [0, 1658038776945035, 1972392571123181, -3099274518357654, 3822865145742164, 4756739584620858, -4205444135454002, 7415305386746229], [0, -6800946045569611, -5192149372502151, 13723624159090594, -2077247110453839, -648325712523175, -15426764897826500, 1375401474025439], [0, -4374490895720739, 291580282278706, 54464943243515432, 13275857164547750, 19540379926815832, 50614829163933008, 32990859968002604], [0, -160509727732590720, -125997156979201232, -90872908591145728, -40403268332408264, 148722978569977, 44670412540135288, 77490382841864976]])
def B14 : ℕ × ℕ × List Vec := (1, 3, [[0, 2696196369229, 4296727564629, 4081440743, -92074561980, -19801062701126, -6675123850, 12728785170150], [0, -2114382687068, -3646123835876, -18068270298, 25641402356520, -8564428213213, 6893030146, -11458795614725], [0, -31307563039945, 79394842249346, -1700689172, -8361898816280, -7801953712987, 69661140024, -32366253713316], [0, -202052162858213, -21161024375035, 3671889140633, 48969553176980, 44851840557400, -3001840774662, 120065141899428], [0, -143738213275735, -156896043872989, 732893325581944, -160960783258388, -159311489893808, 39893118298745, -165797138511735], [0, -258051293219031, -254516833656328, -327181684123002, -251654124249439, -248711758629079, 1042837510300929, -247492995709604], [0, -945095732998938, -979872265679997, -971126689619853, -991711341794014, -979431429580149, -1488002328118588, -1000304075520060]])
def B15 : ℕ × ℕ × List Vec := (1, 4, [[0, -17869491147, -10901602081, -118625270, -937013949707, 268603925014, 88643376, 589140615822], [0, 18774866416, 12395796977, -335281061, 193731339874, -1187025351471, 65011500, 850118305923], [0, 19498425604, 538759722012, 4878471635, -1820513907657, -1777051416672, 2543130760, -2074719998054], [0, -336972148682, 6450638694679, -639058092, 531394868885, 627367095400, 628017975, 668281517247], [0, -11549692862074, -573756196524, -98586232892, 83253547153, -255352553335, -11324768943, -112119674218], [0, -510552777042, -33586448949, 59996004190626, 48610467222, 26450216373, -738757236313, 61338696865], [0, -107700537105, -27239610937, 1225502655040, 48394084773, 39868129198, 99609233296236, 40281324348]])
def B16 : ℕ × ℕ × List Vec := (1, 5, [[0, -555570373, -1405114637, -7272252, -89054742362, -14464839204, -4357008, -5053608134], [0, -662131665, -1364974273, 5367830, 22857699721, -131871882140, -2068441, -24892158151], [0, -8337297525, -11417938053, 27685778, -4924658149, -38821534861, 3409667, 201991655520], [0, -9509151622, 585561693855, -554995073, -8738531808, -13183340180, -299233381, 29960698664], [0, 1008724554883, 13937254741, -8755658253, -6515840729, -13815714506, -1001864865, 39610456769], [0, -48504938886, -6008023889, -5604108145545, 856947033, 501230885, -14360625495, -1456087713], [0, -9600836800, -5196285892, 25688620899, 581114211, 440870394, -9990063665793, -425994193]])
def B17 : ℕ × ℕ × List Vec := (1, 6, [[0, -22366410, 34389335, 11745, 10164485174, 1143859831, -40651, 382989341], [0, -193203499, -241390188, -1443158, 1749980770, -15670011126, -10716, 367171261], [0, -35707544, 1272397813, 5370830, -1216103436, 559409272, -1310380, 30488117091], [0, 1207632478, -56860047948, -66523466, 3042961, 916607762, -23892219, 2357737923], [0, -102088381703, -2149762217, -898510208, -355586950, 1250621696, -91838159, -66822988], [0, -5246350714, -815550885, 597569398764, -8706507, 19413666, 4955111626, -77867324], [0, -1048886958, -545389270, -10650227410, -868875, 23170105, 1283181585456, 78100498]])
def B18 : ℕ × ℕ × List Vec := (1, 7, [[0, 8179176, 16236348, 28082, -1430620647, 154456541, -5372, 26218455], [0, 21301060, 42493066, 117788, -236465245, -2202525934, 13702, 39602474], [0, 50852889, 963011318, -900253, 133828990, 113023977, -6359, 6024364292], [0, 72925555, 6438401217, -7785494, 65278272, 99335695, -1132685, -1033126795], [0, 12314918632, -155347563, -104768741, 78585860, 106170096, -6128812, -82873295], [0, 607245553, 77897360, 71299864789, 6738836, 10332807, -275709997, -7267124], [0, -106187145, -33805455, -770413929, -448999, -2804548, -199476263015, 6037141]])
def B19 : ℕ × ℕ × List Vec := (1, 8, [[0, 234969, -393700, -13, 204317713, -1408360, 859], [0, 2093420, 2265751, -6467, -2590049, -376035290, -2945], [0, -5467545, 902748762, 832262, 1782993, 5396659, 26438], [0, -1818494893, -10942433, -15537293, 1999888, -10203150, -268766], [0, -85371950, -9731542, 9999333905, 75220, -706381, -1059255], [0, -6985067, -1421843, 4922996, -195319, -414692, 47049209562]])
def B20 : ℕ × ℕ × List Vec := (1, 9, [[0, 131193, 216968, 470, 39902280, 521203], [0, -74037, 994892, -1509, -1320955, 100734275], [0, 115277, 161606982, -87123, -858119, -1607264], [0, 334631751, -243730, -2794237, -1101920, 233861], [0, -15335235, -978973, -1836461760, 77762, -28094]])
def B21 : ℕ × ℕ × List Vec := (2, 0, [[0, 0, 1071679376542743, 32922496851692, -5352658148525253, 4898411519344120, 2354794490090, -933793476019105], [0, 0, 11895761926113894, -68291895622314200, 63498809211414264, 79334173850386880, -84057372082478368, 63211169497692264], [0, 0, 87220372947909968, -157755988281531040, 13698170369147002, -17869906080946396, 75689201569162400, -77532123014536464], [0, 0, -79749481711587808, 43933040970883040, 136099957043466224, 185537040630346624, 309100330888458432, 103929416747077056], [0, 0, -157193120414551744, 108231167002737120, 247080589715862112, 205795249223118656, -115556493939192640, -513644206781112704], [0, 0, -2622465488502190592, -1483629687347509248, -769625282710683648, -254867376121957056, 21848526389002724, 12701122220346434]])
def B22 : ℕ × ℕ × List Vec := (2, 1, [[0, 0, -35124427841625, -27497221303, 312632645079096, -386926055682472, 127274939889, 110606123881126], [0, 0, -1209894269005798, -9721281958635, 1467012009799638, 922999824313150, -3025215948667, -1301916067015211], [0, 0, -4581348944383193, 7811193452331086, -8565577881500301, -10119372003819712, 12917051849596918, -12656766803425026], [0, 0, 14744023268349942, -24589594732084224, 4518256709517772, -125202165213866, 14619691292092322, -8549797945025740], [0, 0, -6346445491103992, -35154825559938688, -26563196240285544, -34684052935583248, -72998686043536336, -48191115748379448], [0, 0, -207848275948256640, -142241985948986208, -74510207219784368, -12321115833534886, 52595964618718528, 101403112646260208]])
def B23 : ℕ × ℕ × List Vec := (2, 2, [[0, 0, 838247999546, 3714174369, 14851555212856, -20540403958269, -843854327, 5033796320370], [0, 0, 5603503061666, 30264249991, -30943269582314, -12818070549992, -9878594183, 38056780894312], [0, 0, -220345021407404, -590495548067, 63215914039271, 62414667573648, -1206062490419, 104865743957384], [0, 0, -450339072747170, 755713853889569, -422461596724524, -426997968017543, 1030079190132112, -421340212790928], [0, 0, -55243065201993, 1361612512553597, -54153432456563, -54771554406599, -1090795646605946, -55710937236665], [0, 0, -1558015292894578, -1432771586207374, -1496710607870806, -1512652284008189, -1482907508128803, -1496273357916913]])
def B24 : ℕ × ℕ × List Vec := (2, 3, [[0, 0, 21554396527, 197898623, 1123580257630, 160417097668, -206474954, -1375210207748], [0, 0, 3577763839, 49403981, 1161182743675, -1881419036081, -38235476, 729304766348], [0, 0, 199137637774, 9333301039, -3333411871006, -3258813283464, 5957388566, -3100494895223], [0, 0, 17671302147032, -8203558044, 225947128135, 368646897462, 3157468142, 504576661888], [0, 0, -52973307047, -123545984569217, -102701662359, -112733139449, 14835407824483, -117896457155], [0, 0, -22602252721, 16309209088332, 111604453761, 99204983157, 135821590604297, 84356101422]])
def B25 : ℕ × ℕ × List Vec := (2, 4, [[0, 0, 429675691, 9285657, 126175832760, 24190633524, 12255232, 18168789631], [0, 0, 557517510, 8940664, -39641285272, 137448817650, 12368040, 92276835859], [0, 0, -3453571566, 743794, -2340756036, -109572616677, -1242469, 162226644719], [0, 0, -1389172039278, -41395065, 3708062083, 18247920566, 465281930, -17194785585], [0, 0, 106073038, -10217587292900, 630646456, 594753142, -603863574036, 455293102], [0, 0, -3863699965, 679720660706, 834002687, 932445119, -11501114821663, 468380085]])
def B26 : ℕ × ℕ × List Vec := (2, 5, [[0, 0, -19202654, 219714, 13071295917, 2705795144, -97942, 2101530613], [0, 0, 61515253, 1397168, -3544130085, 17151870771, -13860, -38969022], [0, 0, -256952671, -1774932, 3925339675, 754340306, -259588, -25388781055], [0, 0, 119534388484, -6363310, 431821845, -342101690, 38721472, -1153174419], [0, 0, -42766511, -917990523842, -10354566, 72927442, -16131119052, 65340431], [0, 0, -398727565, -21563424817, 8623594, 5947622, 1227133506218, -5493931]])
def B27 : ℕ × ℕ × List Vec := (2, 6, [[0, 0, -3608618, -65983, 1534537946, -229500460, -15820, -46753324], [0, 0, -19713237, -187762, 299442627, 2033937642, -11848, -154264968], [0, 0, 16255299, -88414, 135079144, 230591139, 43899, 3300399503], [0, 0, 11820460258, -378251, 41216732, 103406082, -2039245, -67130392], [0, 0, -2732263, -93123128087, -5245787, -7975703, 981738650, -1722319], [0, 0, -26301455, -1605722571, -1761449, -860825, -152311404652, 2244672]])
def B28 : ℕ × ℕ × List Vec := (2, 7, [[0, 0, 216506, 5949, 163834941, -2770272, -400, -1401592], [0, 0, -194921, -9072, -4451651, -261163788, -724, -4197700], [0, 0, 79279, -23084, 5276887, -10332736, -20431, 637260928], [0, 0, -1347096014, 30888, 1798051, 972056, -21115, 168459], [0, 0, -249213, -10920742440, 399839, 379144, -27573072, -393601], [0, 0, -374251, -60083534, 65932, -76941, 23797006752, 759018]])
def B29 : ℕ × ℕ × List Vec := (2, 8, [[0, 0, -32630, 99, -21329406, -646277, 110], [0, 0, -121272, 442, 1286614, -42456668, 139], [0, 0, -191405577, -62819, 275996, 555087, 1520], [0, 0, 523611, -1595620503, -7685, -18334, -581069], [0, 0, -45625, 2056431, -28384, -19244, -5647022664]])
def B30 : ℕ × ℕ × List Vec := (3, 0, [[0, 0, 0, 5538526519695, 1217997559997216, -1822821277713546, -16823743803474, 707450788757166], [0, 0, 0, -5353527369491659, 10090431218372402, 17089670744989384, -25804504350953700, 26089188726959140], [0, 0, 0, 44131527496000816, -46141347671653232, -18214046830644372, -6908192846262306, 32000037063604500], [0, 0, 0, -23710205194150200, -31808432616989188, -42996463654427080, -94723684388607936, -58088228258409328], [0, 0, 0, -163112909764964640, -97143544396887552, -37328379213995000, 45366781624611680, 73424584811041424]])
def B31 : ℕ × ℕ × List Vec := (3, 1, [[0, 0, 0, 8368801545, 22992982591653, -43542729464389, -7662473946, 20373807810098], [0, 0, 0, -22963090788593, 499898100583252, 14356668854765, 13301627084213, -533465603521148], [0, 0, 0, -166720288209725, -1839843920491384, -1763893681196280, 2892093747936235, -1692255596421699], [0, 0, 0, -6714372764267835, 1061345241780830, 1195649125548157, 1813709473176286, 1360983805937450], [0, 0, 0, -6677586244068892, -6482571139051258, -6350675730105144, -12044224651135452, -6258452825052608]])
def B32 : ℕ × ℕ × List Vec := (3, 2, [[0, 0, 0, -304253477, -1849436207312, -763772954996, 72003079, 2565401818036], [0, 0, 0, -295894980, 3251735499984, -3767516616721, -46681898, 1222557013177], [0, 0, 0, 1417243865, -5461963291963, -6632752720100, 10245640116, -5912317524620], [0, 0, 0, -1849681165761, -136359566929, -159420656028, -255742311011850, -138807901948], [0, 0, 0, -417814656067065, -21218079965, -7313674489, 3021937480041, -67110977087]])
def B33 : ℕ × ℕ × List Vec := (3, 3, [[0, 0, 0, -7859921, -116280267215, -135955673991, -18672744, -207888951446], [0, 0, 0, -5276312, -215007678681, -93763775761, -12977356, 181581886296], [0, 0, 0, 12454955, -185381111972, 276153218201, -7972157, -76908520182], [0, 0, 0, 200068241614, -1425860084, -567822288, 19449842394037, -585679974], [0, 0, 0, -30523672288674, 136658457, 1497063096, 313977789886, 70354505]])
def B34 : ℕ × ℕ × List Vec := (3, 4, [[0, 0, 0, 70964, -19613476869, -11882609213, 667627, -12064656467], [0, 0, 0, 358661, -14167611493, 25490404121, 7883, -2073526967], [0, 0, 0, -1346373, 14673095867, 5753926012, 315250, -29521112474], [0, 0, 0, -16780893140, -27482283, -17338591, -1745013312966, -34908463], [0, 0, 0, -2413917034117, -61576158, 6319715, 23213394565, 80965808]])
def B35 : ℕ × ℕ × List Vec := (3, 5, [[0, 0, 0, -26798, -2363100244, 975619108, -3903, 169757337], [0, 0, 0, -105593, 1004265912, 2581537228, 1201, -856611147], [0, 0, 0, 11063, 602146578, 876200371, -104408, 3346511620], [0, 0, 0, -4210417734, 625521, 1216368, 179048742136, 5169060], [0, 0, 0, -214451836850, -538557, -7677700, -5042938645, 2658720]])
def B36 : ℕ × ℕ × List Vec := (3, 6, [[0, 0, 0, 3381, -247398825, 10030641, -48, 8450490], [0, 0, 0, 3936, 12145420, 301457804, 453, -2254573], [0, 0, 0, 11764, -16274381, -2882083, 8751, -473032167], [0, 0, 0, -19350051084, -273820, 273413, -9756191354, -653957], [0, 0, 0, -9796800212, -129325, 104828, 19430593115, 119636]])
def B37 : ℕ × ℕ × List Vec := (3, 7, [[0, 0, 0, -1138, -24617430, -1651616, -114, -364861], [0, 0, 0, 451, 2434671, -36277219, 362, -52931], [0, 0, 0, 4037, 1225534, 204245, -1877, -83612261], [0, 0, 0, -2609991672, 124099, -23890, 5271121, -124387], [0, 0, 0, 6974669, -17381, 33530, 3453500938, -77356]])
def B38 : ℕ × ℕ × List Vec := (4, 0, [[0, 0, 0, 0, 33994645896889, -105437897135055, 7497831272, 71787942038674], [0, 0, 0, 0, -503826965313805, 105609894762566, -2728616727711, 393697383650425], [0, 0, 0, 0, -2182962237279464, -2170763894444004, 8063830882034131, -2155406726999908], [0, 0, 0, 0, -10087705315805508, -10215531308278496, -8214223397523273, -10226154412988618]])
def B39 : ℕ × ℕ × List Vec := (4, 1, [[0, 0, 0, 0, -3978323773140, -3202144862700, -502982864, 8248849529855], [0, 0, 0, 0, -18081875572122, 12736547389310, 11403840373, -3776439346072], [0, 0, 0, 0, -16658267468559, -29417686499451, 75930766778, -19453820367744], [0, 0, 0, 0, -939566619484, -895559303594, -770294229561854, -847761328991]])
def B40 : ℕ × ℕ × List Vec := (4, 2, [[0, 0, 0, 0, 5248878171, 45863716714, 52428323, 528295349152], [0, 0, 0, 0, 179538085175, 865199305960, 149166988, -76895693463], [0, 0, 0, 0, 1211202781943, -250474455398, 157106180, 9710903938], [0, 0, 0, 0, -6824396286, -6288047893, 42812010566755, -3634989879]])
def B41 : ℕ × ℕ × List Vec := (4, 3, [[0, 0, 0, 0, 11370742043, 15186650475, 558232, 52268249671], [0, 0, 0, 0, -14527952905, 68471415702, -1007716, -16734018412], [0, 0, 0, 0, -97921871206, -14538070996, 213389, 25526566298], [0, 0, 0, 0, -10451842, 39469266, 3628751209596, -47949706]])
def B42 : ℕ × ℕ × List Vec := (4, 4, [[0, 0, 0, 0, -163019777, -1316929869, -116864, 5223439731], [0, 0, 0, 0, -1242512531, 5864908148, -72922, 1439878506], [0, 0, 0, 0, -7197746544, -1384062128, 96080, -573585212], [0, 0, 0, 0, -3106572, -2678938, -318463522933, -7897327]])
def B43 : ℕ × ℕ × List Vec := (4, 5, [[0, 0, 0, 0, -81351625, -456378206, 10781, 302351885], [0, 0, 0, 0, -77320391, 318985963, 4264, 460682102], [0, 0, 0, 0, 638522519, -29354282, -8255, 127494458], [0, 0, 0, 0, -525562, -362447, -32242344315, 461188]])
def B44 : ℕ × ℕ × List Vec := (4, 6, [[0, 0, 0, 0, -8237129, -59566939, -1135, -3626474], [0, 0, 0, 0, 64810562, -9116281, 680, 2530287], [0, 0, 0, 0, -3718909, -4334272, 1402, 79640013], [0, 0, 0, 0, 47783, 64440, -3970936230, 75646]])
def B45 : ℕ × ℕ × List Vec := (5, 0, [[0, 0, 0, 0, 0, 87079829500407, -100646954366, 50898052719334], [0, 0, 0, 0, 0, 71363552406931, 102563524980, -122093387102645], [0, 0, 0, 0, 0, 1401309478333, 2828006027833532, 3194707744062]])
def B46 : ℕ × ℕ × List Vec := (5, 1, [[0, 0, 0, 0, 0, -414356910375, -137438768, -2257856749687], [0, 0, 0, 0, 0, 4387969579414, -549207972, -805270503770], [0, 0, 0, 0, 0, 18885260280, 171252576115264, -13890155426]])
def B47 : ℕ × ℕ × List Vec := (5, 2, [[0, 0, 0, 0, 0, -21903264100, 4067189, -152005981476], [0, 0, 0, 0, 0, 313497046960, -14876155, -45173279420], [0, 0, 0, 0, 0, 566032595, 11261157538670, 219749855]])
def B48 : ℕ × ℕ × List Vec := (5, 3, [[0, 0, 0, 0, 0, -1829043858, -309132, 14749618066], [0, 0, 0, 0, 0, 23419882109, -225142, 2904210215], [0, 0, 0, 0, 0, -6399722, -926415157427, -20210006]])
def B49 : ℕ × ℕ × List Vec := (5, 4, [[0, 0, 0, 0, 0, -74255647, -4540, 1207091950], [0, 0, 0, 0, 0, 1858510072, -548, 114328380], [0, 0, 0, 0, 0, -4997, -79270018774, -298431]])
def B50 : ℕ × ℕ × List Vec := (5, 5, [[0, 0, 0, 0, 0, 8694417, 1424, 136565591], [0, 0, 0, 0, 0, 174995317, -102, -11141036], [0, 0, 0, 0, 0, 646, -8061202996, 84039]])
def B51 : ℕ × ℕ × List Vec := (6, 0, [[0, 0, 0, 0, 0, 0, -1468943220, -6649248857302], [0, 0, 0, 0, 0, 0, -768727672392873, 169826295632]])
def B52 : ℕ × ℕ × List Vec := (6, 1, [[0, 0, 0, 0, 0, 0, -47526973, -877524484384], [0, 0, 0, 0, 0, 0, -77701295896097, 4208324047]])
def B53 : ℕ × ℕ × List Vec := (6, 2, [[0, 0, 0, 0, 0, 0, 2408471, -59450805231], [0, 0, 0, 0, 0, 0, -4749894659817, -192427697]])
def B54 : ℕ × ℕ × List Vec := (6, 3, [[0, 0, 0, 0, 0, 0, 34107, -4684694710], [0, 0, 0, 0, 0, 0, -368468539298, -2682628]])
def B55 : ℕ × ℕ × List Vec := (6, 4, [[0, 0, 0, 0, 0, 0, -7129, -430196807], [0, 0, 0, 0, 0, 0, -32049024487, 531079]])
def B56 : ℕ × ℕ × List Vec := (7, 0, [[0, 0, 0, 0, 0, 0, 0, 4603051022078]])
def B57 : ℕ × ℕ × List Vec := (7, 1, [[0, 0, 0, 0, 0, 0, 0, 2205214242932]])
def B58 : ℕ × ℕ × List Vec := (7, 2, [[0, 0, 0, 0, 0, 0, 0, 41841419776]])
def B59 : ℕ × ℕ × List Vec := (7, 3, [[0, 0, 0, 0, 0, 0, 0, 3249183720]])
def data : Cert := ⟨⟨4189359028068705488060326770004189359, [], []⟩,
  [B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48,B49,B50,B51,B52,B53,B54,B55,B56,B57,B58,B59],
  [], (fun a => Int.ofNat ((1670750054871684586735257764198005292597720775952495929664289119929418235711683014550781655002614503317332873723807312601376583249532429350256254708031032917111789723293922097515297060148757628274026205094535799378365968888116895857560919144279469128442088153434154750263596335409523406792030805781902645798136535553777766181825929800941666087345178228825386110326506366502949851079550437112563524361618263651235584575647479598163928912769852094104509599821167116509831113530544351327191401371804710324550730193644258928967571479726238901476585814029131120702075887732359927721051396321050624 >>> (131 * (a))) % 2722258935367507707706996859454145691648) - 1361129467683753853853498429727072845824), [(1, ![0, 1, 1, 0], ![11, 3, 0, 0], 1, [], 39188420768710747756739579750860978126848), (0, ![0, 1, 2, 3], ![0, 2, 2, 10], 1, [], 17091908795620129234416849041597965271040), (0, ![0, 1, 2, 3], ![0, 0, 7, 7], 4, [], 2702388974627181371562175380223588040704), (0, ![0, 1, 2, 3], ![0, 1, 4, 9], 1, [], 1744217938997800710937172822430501044224), (0, ![0, 1, 2, 3], ![0, 0, 5, 9], 1, [], 1707342807669036223574314351203652206592), (0, ![0, 1, 2, 3], ![0, 0, 4, 10], 1, [], 1694670743216146523035978015992245649408), (0, ![0, 0, 1, 0], ![14, 0, 0, 0], 5, [], 1641450610471991618046313812485138808832), (0, ![0, 0, 1, 1], ![0, 14, 0, 0], 5, [], 1641450610471991920277768716142432485376), (0, ![0, 1, 2, 1], ![0, 14, 0, 0], 5, [], 1641450610471991920277768716142432485376), (0, ![0, 1, 2, 2], ![0, 0, 14, 0], 5, [], 1641450610471991920277768716142432485376), (3, ![0, 1, 2, 3], ![1, 0, 0, 13], 1, [], 1089462092961128375515127117832410628096)], [(1, ![1823, -1681, -1681, 1452], 32119, 37074, 1017494427619537533828920681170993152)]⟩

theorem solution : CWBounds.UpperBound 38 14 14 2386 := by
  apply MomentCuts.proof 2386 data
  decide +kernel

#print axioms solution
