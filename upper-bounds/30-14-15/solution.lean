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
def Hf : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, z =>
     2 * ((if a*z = 0 then 0 else ((a*z:ℕ):ℤ) * Hf k (a-1) b c (z-1)) -
          (if b*c = 0 then 0 else ((b*c:ℕ):ℤ) * Hf k a (b-1) (c-1) z))

lemma Hf_eq (k a b c z : ℕ) : Hf k a b c z = H k a b c z := by
  induction k generalizing a b c z with
  | zero => rfl
  | succ k ih =>
    have eq (u v : ℕ) (r : ℤ) : (if u*v = 0 then 0 else ((u*v:ℕ):ℤ) * r) = u*(v:ℤ)*r := by
      rw [←Nat.cast_mul]; split_ifs with h
      · simp [h]
      · rfl
    rw [Hf, H, eq, eq, ih, ih]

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
/-
  Adapted from limits/27-10-7: nonmultiples of 3 vs the ternary rank.  All counts of edges are ordered.
-/
open CWBounds Finset
namespace Singletons

abbrev W (n : ℕ) := Finset (Fin n)
variable {n : ℕ} {C R : Finset (W n)} {x y : W n}

def edge (x y : W n) := if ((x ∩ y).card % 3 ≠ 2 ∧ (x ∩ y).card ≠ 15) then 1 else 0
def deg (C : Finset (W n)) (x : W n) := ∑ y ∈ C, edge x y
def indep (R : Finset (W n)) := ∀ x ∈ R, ∀ y ∈ R, edge x y = 0
def alpha (C : Finset (W n)) (h : ℕ) := ∀ R ⊆ C, indep R → R.card ≤ h

lemma hit (hc : IsCode n 14 15 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    (x ∩ y).card ≤ 8 := by
  have h := (hc.2 x hx y hy hne).trans (card_union_le _ _)
  have h₁ := card_sdiff_add_card_inter x y
  have h₂ := card_sdiff_add_card_inter y x
  rw [inter_comm] at h₂
  rw [hc.1 x hx] at h₁
  rw [hc.1 y hy] at h₂
  omega

lemma diag (hc : IsCode n 14 15 C) (hx : x ∈ C) : edge x x = 0 := by
  simp [edge, hc.1 x hx]

def vec (x : W n) : Option (Fin n) → ZMod 3
  | none => 1
  | some i => if i ∈ x then 1 else 0

def dot (v w : Option (Fin n) → ZMod 3) := ∑ i, v i * w i

lemma dot_vec (x y : W n) : dot (vec x) (vec y) = ((x ∩ y).card : ZMod 3) + 1 := by
  have eq : univ.filter (fun i => i ∈ x ∧ i ∈ y) = x ∩ y := by ext; simp
  unfold dot; rw [Fintype.sum_option, add_comm, ← eq, ← sum_boole]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ x <;> simp [vec, hi]
lemma off (hc : IsCode n 14 15 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (h : edge x y = 0) :
    dot (vec x) (vec y) = 0 := by
  rw [dot_vec]
  unfold edge at h
  have := hit hc hx hy hne
  interval_cases (x ∩ y).card <;> revert h <;> decide

lemma orth (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R)
    (f : ↥R → ZMod 3) (z : ↥R) :
    dot (∑ y : ↥R, f y • vec y.val) (vec z.val) = f z := by
  calc
    _ = ∑ y : ↥R, f y * dot (vec y.val) (vec z.val) := by
      simp only [dot, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have e := Finset.sum_apply (M:=fun _ : Option (Fin n) => ZMod 3) i (univ : Finset ↥R) (fun y => f y • vec y.val)
      exact (congrArg (· * vec z.val i) e).trans (by rw [sum_mul]; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
    _ = _ := by
      rw [sum_eq_single_of_mem z (mem_univ _)]
      · rw [dot_vec, inter_self, hc.1 _ (hr z.property), show (↑(15:ℕ) : ZMod 3)+1 = 1 by decide, mul_one]
      intro y _ h
      rw [off hc (hr y.property) (hr z.property) (fun he => h (Subtype.ext he))
          (hi _ y.property _ z.property), mul_zero]

lemma lin (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R) :
    LinearIndependent (ZMod 3) (fun z : ↥R => vec z.val) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f hf z
  rw [← orth hc hr hi f z, hf]
  simp [dot]

lemma rank (hc : IsCode n 14 15 C) : alpha C (n+1) := by
  intro R hr hi
  simpa [Module.finrank_pi] using (lin hc hr hi).fintype_card_le_finrank

def E (F : Finset (W n)) := ∑ x ∈ F, deg F x

lemma convex (q z : ℕ) : (2*q+1)*z ≤ z*z+q*(q+1) := by
  rcases le_or_gt z q with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ z from h)
    nlinarith

/- Turán via closed neighborhoods of minimum-degree vertices. -/
lemma turan {h : ℕ} (ha : alpha C h) (hdiag : ∀ x ∈ C, edge x x = 0) (k : ℕ) :
    2*k*C.card ≤ k*(k+1)*h + E C := by
  induction C using Finset.strongInductionOn generalizing h with
  | _ C ih =>
    by_cases h0 : C = ∅
    · simp [h0]
    obtain ⟨x,hx,hd⟩ := exists_min_image C (deg C) (nonempty_iff_ne_empty.mpr h0)
    let N := insert x (C.filter (fun y => ((x ∩ y).card % 3 ≠ 2 ∧ (x ∩ y).card ≠ 15)))
    have hxN : x ∈ N := mem_insert_self ..
    have hn : N ⊆ C := insert_subset hx (filter_subset _ _)
    have hN : N.card = deg C x + 1 := by
      unfold N
      have hh := hdiag x hx
      rw [card_insert_of_notMem, card_filter]
      · rfl
      intro h
      unfold edge at hh; rw [ite_eq_left (mem_filter.mp h).2] at hh; omega
    have calcN (R) (hr : R ⊆ C \ N) (hi : indep R) : R.card + 1 ≤ h := by
      have hnr (y) (hy : y ∈ R) := mem_sdiff.mp (hr hy)
      have hxr : x ∉ R := fun h => (hnr x h).2 hxN
      have hip : indep (insert x R) := by
        have he (y) (hy : y ∈ R) : edge x y = 0 := by
          apply ite_eq_right
          intro H
          exact (hnr y hy).2 (mem_insert_of_mem (mem_filter.mpr ⟨(hnr _ hy).1,H⟩))
        intro y hy z hz
        rcases mem_insert.mp hy with rfl|hy1 <;> rcases mem_insert.mp hz with rfl|hz1
        · exact hdiag _ hx
        · exact he _ hz1
        · rw [show edge y z = edge z y by simp only [edge, inter_comm y z]]
          exact he _ hy1
        · exact hi _ hy1 _ hz1
      rw [← card_insert_of_notMem hxr]
      exact ha _ (insert_subset hx (Subset.trans hr sdiff_subset)) hip
    have hp : 1 ≤ h := calcN ∅ (empty_subset _) (by simp [indep])
    have recu := ih (C \ N) (sdiff_ssubset hn ⟨x,hxN⟩) (h := h-1)
      (fun R hR hi => Nat.le_sub_of_add_le (calcN R hR hi)) (fun y hy => hdiag y (mem_sdiff.mp hy).1)
    have drop : E (C \ N) + N.card * deg C x ≤ E C := by
      unfold E
      conv => rhs; rw [← sum_sdiff hn]
      apply Nat.add_le_add
      · exact sum_le_sum fun _ _ => sum_le_sum_of_subset sdiff_subset
      · rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun _ hy => hd _ (hn hy)
    have step : 2*k*N.card ≤ k*(k+1) + N.card*deg C x := by rw [hN]; nlinarith [convex k (deg C x + 1)]
    rw [← card_sdiff_add_card_eq_card hn, mul_add]
    have e := congrArg (k*(k+1)*·) (Nat.sub_add_cancel hp)
    rw [mul_add, mul_one] at e
    omega

variable {F : Finset (W n)}
def inc (C R : Finset (W n)) := ∑ y ∈ C, deg R y

lemma symm_edge (x y : W n) : edge x y = edge y x := by
  simp only [edge, inter_comm x y]

lemma inc_comm (C R : Finset (W n)) : inc C R = inc R C := by
  unfold inc deg
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl (fun _ _ => symm_edge _ _)

lemma inc_sdiff (R : Finset (W n)) (hs : F ⊆ C) : inc (C \ F) R + inc F R = inc C R :=
  sum_sdiff hs
def wedge (x y : W n) := edge x y + (if (x ∩ y).card = 1 then 1 else 0)
def wdeg (R : Finset (W n)) (x : W n) := ∑ y ∈ R, wedge x y
def wE (R : Finset (W n)) := ∑ x ∈ R, wdeg R x
lemma deg_le (R : Finset (W n)) (x : W n) : deg R x ≤ wdeg R x := by
  exact sum_le_sum fun _ _ => Nat.le_add_right _ _
def winc (C R : Finset (W n)) := ∑ y ∈ C, wdeg R y

lemma symm_wedge (x y : W n) : wedge x y = wedge y x := by
  simp only [wedge,edge, inter_comm x y]

lemma winc_comm (C R : Finset (W n)) : winc C R = winc R C := by
  unfold winc wdeg
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl (fun _ _ => symm_wedge _ _)

lemma winc_sdiff (R : Finset (W n)) (hs : F ⊆ C) : winc (C \ F) R + winc F R = winc C R :=
  sum_sdiff hs
def priv (C R : Finset (W n)) := (C \ R).filter (fun y => wdeg R y = 1)

def pvec (R : Finset (W n)) (y : W n) := vec y -
  ∑ z ∈ R.filter (fun z => (y ∩ z).card % 3 ≠ 2 ∧ (y ∩ z).card ≠ 15), dot (vec y) (vec z) • vec z

lemma priv_deg (hy : y ∈ priv C R) : deg R y = 1 := by
  have h := (mem_filter.mp hy).2
  have hh := deg_le R y
  by_contra bad
  have eq : deg R y = 0 := by omega
  have eq' : wdeg R y = 0 := by
    refine sum_eq_zero fun z hz => ?_
    have he : edge y z ≤ deg R y := single_le_sum (f:=edge y) (fun _ _ => Nat.zero_le _) hz
    have he0 : edge y z = 0 := by omega
    have hne : (y ∩ z).card ≠ 1 := by intro he'; simp [edge,he'] at he0
    simp [wedge,he0,hne]
  omega
lemma priv_data (hy : y ∈ priv C R) : y ∈ C ∧ y ∉ R ∧
    ∃ z ∈ R, edge y z = 1 ∧ (y ∩ z).card ≠ 1 ∧ pvec R y = vec y - dot (vec y) (vec z) • vec z := by
  have h := priv_deg hy
  obtain ⟨hy,hw⟩ := mem_filter.mp hy
  have h' : (R.filter (fun z => (y ∩ z).card % 3 ≠ 2 ∧ (y ∩ z).card ≠ 15)).card = 1 := by rw [card_filter]; exact h
  obtain ⟨z,hz⟩ := card_eq_one.mp h'
  have hmem := mem_filter.mp (show z ∈ R.filter (fun z => (y ∩ z).card % 3 ≠ 2 ∧ (y ∩ z).card ≠ 15) by simp [hz])
  have he : wedge y z ≤ wdeg R y := single_le_sum (f:=wedge y) (fun _ _ => Nat.zero_le _) hmem.1
  have hne : (y ∩ z).card ≠ 1 := by
    intro he'; simp [wedge,edge,he',hw] at he
  exact ⟨(mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2,z,hmem.1,ite_eq_left hmem.2,hne,by simp [pvec,hz]⟩

lemma p_sign (hc : IsCode n 14 15 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y)
    (he : edge x y = 1) (h : (x ∩ y).card ≠ 1) :
    dot (vec x) (vec y) = 1 ∧ (x ∩ y).card ≤ 6 ∨ dot (vec x) (vec y) = -1 ∧ 4 ≤ (x ∩ y).card := by
  have := hit hc hx hy hne
  rw [dot_vec]
  unfold edge at he
  interval_cases (x ∩ y).card <;> revert he h <;> decide

lemma miss (hc : IsCode n 14 15 C) (x y u : W n) (h1 : x ∈ C) (h3 : y ∈ C)
    (hu : (x ∩ u).card ≤ 6) (bad : x ≠ y) : ∃ i ∈ x, i ∉ y ∧ i ∉ u := by
  by_contra! h
  have cover : x ⊆ (x ∩ u) ∪ (x ∩ y) := by
    intro i hi
    by_cases hi' : i ∈ y <;> simp [hi,hi']; exact h i hi hi'
  have le := (card_le_card cover).trans (card_union_le _ _)
  have hxy := hit hc h1 h3 bad
  have hh := hc.1 _ h1
  omega

lemma pv_inj (hc : IsCode n 14 15 C) (hr : R ⊆ C) : Set.InjOn (pvec R) ↑(priv C R) := by
  intro x hx y hy eq
  obtain ⟨h1,h2,u,hu,he,he',hx'⟩ := priv_data hx
  obtain ⟨h3,h4,v,hv,_,_,hy'⟩ := priv_data hy
  rw [hx',hy'] at eq
  have same : dot (vec x) (vec u) = dot (vec y) (vec v) := by simpa [vec] using congrFun eq none
  rw [← same] at eq
  by_contra bad
  rcases p_sign hc h1 (hr hu) (fun h => h2 (h.symm ▸ hu)) he he' with ⟨s,hh⟩|⟨s,hh⟩
  · obtain ⟨i,hix,hiy,hiu⟩ := miss hc x y u h1 h3 hh bad
    rw [s] at eq
    have ei := congrFun eq (some i)
    by_cases hiv : i ∈ v <;> simp [vec,hix,hiy,hiu,hiv] at ei
    revert ei; decide
  rw [s] at eq
  have comp (i : Fin n) (hi : i ∈ u) : (i ∈ y ∨ i ∈ v) ∧ (i ∈ x → i ∈ y ∧ i ∈ v) := by
    have ei := congrFun eq (some i)
    by_cases hix : i ∈ x <;> by_cases hiy : i ∈ y <;> by_cases hiv : i ∈ v <;>
      simp [vec,hix,hiy,hi,hiv] at ei ⊢ ; revert ei ; decide
  by_cases huv : u = v
  · rw [huv] at eq
    apply bad; ext i
    have hi := congrFun (sub_left_inj.mp eq) (some i)
    by_cases hix : i ∈ x <;> by_cases hiy : i ∈ y <;> simp [vec,hix,hiy] at hi ⊢
  have cov : u ⊆ (u ∩ y) ∪ (u ∩ v) := fun i hi => by simpa [hi] using (comp i hi).1
  have cov' : x ∩ u ⊆ (u ∩ y) ∩ (u ∩ v) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    obtain ⟨c,d⟩ := (comp i b).2 a
    simp [b,c,d]
  have := card_union_add_card_inter (u ∩ y) (u ∩ v)
  have := card_le_card cov
  have := card_le_card cov'
  have := hc.1 u (hr hu)
  have := hit hc (hr hu) (hr hv) huv
  have := hit hc (hr hu) h3 (fun h => h4 (h ▸ hu))
  omega

lemma pv_neg (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hx : x ∈ priv C R) (hy : y ∈ priv C R) :
    pvec R x ≠ -pvec R y := by
  obtain ⟨h1,h2,u,hu,he,he',hx'⟩ := priv_data hx
  obtain ⟨h3,h4,v,hv,hf,hf',hy'⟩ := priv_data hy
  have hne : x ≠ v := fun h => h2 (h.symm ▸ hv)
  intro eq
  rw [hx',hy'] at eq
  have en := congrFun eq none
  rcases p_sign hc h1 (hr hu) (fun h => h2 (h.symm ▸ hu)) he he' with ⟨s,hh⟩|⟨s,hh⟩ <;>
    rcases p_sign hc h3 (hr hv) (fun h => h4 (h.symm ▸ hv)) hf hf' with ⟨t,_⟩|⟨t,_⟩ <;>
    rw [s,t] at en eq <;> simp [vec] at en
  · obtain ⟨i,hix,hiv,hiu⟩ := miss hc x v u h1 (hr hv) hh hne
    have ei := congrFun eq (some i)
    by_cases hiy : i ∈ y <;> simp [vec,hix,hiy,hiu,hiv] at ei
    revert ei; decide
  all_goals revert en; decide
lemma dot_add (f g h : Option (Fin n) → ZMod 3) : dot (f + g) h = dot f h + dot g h := by
  simp [dot, add_mul, sum_add_distrib]

lemma pv_ok (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R)
    (hy : y ∈ priv C R) (z : W n) (hz : z ∈ R) : dot (pvec R y) (vec z) = 0 := by
  obtain ⟨hyc,hyr,x,hx,hxy,_,e⟩ := priv_data hy
  have eq (f g h : Option (Fin n) → ZMod 3) (s : ZMod 3) : dot (f - s • g) h = dot f h - s * dot g h := by
    simp [dot, sub_mul, sum_sub_distrib, mul_assoc, mul_sum,-Fintype.sum_option]
  rw [e,eq]
  by_cases h : x = z
  · subst z
    rw [dot_vec x, inter_self, hc.1 _ (hr hx),show (↑(15:ℕ) : ZMod 3)+1 = 1 by decide,mul_one,sub_self]
  have ez : edge y z = 0 := by
    have hsum : deg R y = 1 := priv_deg hy
    have hh := sum_erase_add R (edge y) hx
    have hz' := single_le_sum (f:=edge y) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hz⟩)
    rw [hxy] at hh
    unfold deg at hsum
    omega
  rw [off hc (hr hx) (hr hz) h (hi x hx z hz),off hc hyc (hr hz) (fun h => hyr (h.symm ▸ hz)) ez,mul_zero,sub_zero]

lemma packing (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R) :
    (priv C R).card * 3^R.card ≤ 3^(n+1) := by
  let enc (v : ↥(priv C R)) (f : ↥R → ZMod 3) := pvec R v.val + ∑ y : ↥R, f y • vec y.val
  have dec1 v f (z : ↥R) : dot (enc v f) (vec z.val) = f z := by
    dsimp only [enc]
    rw [dot_add,orth hc hr hi,pv_ok hc hr hi v.property _ z.property,zero_add]
  let code (z : ↥(priv C R) × (↥R → ZMod 3)) := enc z.1 z.2
  have inj : Function.Injective code := by
    rintro ⟨v,f⟩ ⟨w,g⟩ (e : enc v f = enc w g)
    have hf : f = g := funext fun z => by rw [← dec1 v f z,e,dec1]
    subst g
    have hv : v = w := Subtype.ext (pv_inj hc hr v.property w.property (add_right_cancel e))
    subst w; rfl
  have H := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_option,Fintype.card_fin,ZMod.card] using H
lemma ins_indep (hi : indep R) (hx : edge x x = 0) (h : ∀ y ∈ R, edge x y = 0) :
    indep (insert x R) := by
  intro y hy z hz
  rcases mem_insert.mp hy with rfl|hy' <;> rcases mem_insert.mp hz with rfl|hz'
  · exact hx
  · exact h _ hz'
  · rw [symm_edge]; exact h _ hy'
  · exact hi _ hy' _ hz'

lemma maximal_ind (C : Finset (W n)) : ∃ R ⊆ C, indep R ∧ alpha C R.card := by
  classical
  obtain ⟨R,hr,hm⟩ := exists_max_image (C.powerset.filter (fun S => indep S)) Finset.card
    (by use ∅; exact mem_filter.mpr ⟨by simp,by simp [indep]⟩)
  exact ⟨R,mem_powerset.mp (mem_filter.mp hr).1,(mem_filter.mp hr).2,
    fun _ hs hi => hm _ (mem_filter.mpr ⟨mem_powerset.mpr hs,hi⟩)⟩

lemma dominated (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (hx : x ∈ C \ R) : 1 ≤ deg R x := by
  obtain ⟨hx,hxr⟩ := mem_sdiff.mp hx
  by_contra! bad
  have h := ha _ (insert_subset hx hr) (ins_indep hi (diag hc hx) (fun y hy => by
    have he : edge x y ≤ deg R x := single_le_sum (f:=edge x) (fun _ _ => Nat.zero_le _) hy
    omega))
  rw [card_insert_of_notMem hxr] at h
  omega
end Singletons
open CWBounds Finset
namespace Singletons
variable {n : ℕ} {C R : Finset (W n)} {x y : W n}

abbrev V (n : ℕ) := Option (Fin n) → ZMod 3

def signZ (a : ZMod 3) : ℤ := if a = 0 then 2 else -1

lemma dot_comm (u v : V n) : dot u v = dot v u := by
  unfold dot; simp_rw [mul_comm]

lemma dot_sub (f g h : V n) (s : ZMod 3) : dot (f - s • g) h = dot f h - s * dot g h := by
  simp [dot, sub_mul, sum_sub_distrib, mul_assoc, mul_sum,-Fintype.sum_option]

lemma cancelChar (u : V n) : (∑ v : V n, signZ (dot u v)) = if u = 0 then 2*3^(n+1) else 0 := by
  by_cases h : u = 0
  · subst u; simp [dot,signZ,V,ZMod.card,mul_comm]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let f := fun v => signZ (dot u v)
  let e : V n := fun j => if i = j then 1 else 0
  have eq : (∑ v, f v) = ∑ v, f (e+v) := Equiv.sum_comp (Equiv.addLeft e) f |>.symm
  have eq' : (∑ v, f v) = ∑ v, f (e+e+v) := Equiv.sum_comp (Equiv.addLeft (e+e)) f |>.symm
  have hh (v : V n) : f v + f (e+v) + f (e+e+v) = 0 := by
    have he : dot e u = u i := by simp [dot,e]
    unfold f
    rw [dot_comm u,dot_comm u,dot_comm u,dot_add,dot_add,dot_add e e,he]
    exact (show ∀ a b, a ≠ 0 → signZ b + signZ (a+b) + signZ (a+a+b) = 0 by decide) _ _ hi
  have hs := sum_eq_zero (s:=univ) (fun v _ => hh v)
  rw [sum_add_distrib,sum_add_distrib] at hs
  rw [← eq,← eq'] at hs
  rw [ite_eq_right h]; change (∑ v, f v) = 0; linarith only [hs]

lemma cancelZ (u w : V n) : (∑ v : V n, signZ (dot u v)*signZ (dot w v)) ≤
    (if u = w then 2*3^(n+1) else 0) + (if u = -w then 2*3^(n+1) else 0) := by
  have hh : ∀ a b, signZ a * signZ b = signZ (a-b) + signZ (a+b) := by decide
  have sub (v : V n) : dot (u-w) v = dot u v - dot w v := by simp [dot,sub_mul,sum_sub_distrib]
  simp only [hh,← sub,← dot_add, sum_add_distrib,cancelChar,sub_eq_zero, add_eq_zero_iff_eq_neg, le_refl]

def fourier (D : Finset (V n)) (v : V n) := ∑ u ∈ D, signZ (dot u v)

lemma parseval (D : Finset (V n)) (hne : ∀ x ∈ D, -x ∉ D) : ∑ v, (fourier D v)^2 ≤ (D.card:ℤ)*(2*3^(n+1)) := by
  simp only [fourier,sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ D, (2:ℤ)*3^(n+1) := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      refine (sum_le_sum (fun w _ => cancelZ x w)).trans ?_
      rw [sum_add_distrib]
      have hxx (w : V n) : x = -w ↔ w = -x := by constructor <;> intro h <;> rw [h, neg_neg]
      simp_rw [hxx]
      simp [hx,hne x hx]
    _ = _ := by simp

lemma packingF (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R) :
    let D := (priv C R).image (pvec R)
    (3:ℤ)^R.card * (∑ v ∈ D, fourier D v ^ 2) ≤ D.card * (2*3^(n+1)) := by
  intro D
  let enc (v : ↥(priv C R)) (f : ↥R → ZMod 3) := pvec R v.val + ∑ y : ↥R, f y • vec y.val
  have dec1 v f (z : ↥R) : dot (enc v f) (vec z.val) = f z := by
    dsimp only [enc]
    rw [dot_add,orth hc hr hi,pv_ok hc hr hi v.property _ z.property,zero_add]
  let code (z : ↥(priv C R) × (↥R → ZMod 3)) := enc z.1 z.2
  have inj : Function.Injective code := by
    rintro ⟨v,f⟩ ⟨w,g⟩ (e : enc v f = enc w g)
    have hf : f = g := funext fun z => by rw [← dec1 v f z,e,dec1]
    subst g
    have hv : v = w := Subtype.ext (pv_inj hc hr v.property w.property (add_right_cancel e))
    subst w; rfl
  have constf (z : ↥(priv C R) × (↥R → ZMod 3)) : fourier D (code z) = fourier D (pvec R z.1.val) := by
    apply sum_congr rfl
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    have hv : dot (∑ t : ↥R, z.2 t • vec t.val) (pvec R y) = 0 := by
      simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
      rw [sum_comm]
      apply sum_eq_zero
      intro t _
      rw [← mul_sum, show (∑ i, vec t.val i * pvec R y i) = 0 from (dot_comm _ _).trans
        (pv_ok hc hr hi hy _ t.property), mul_zero]
    unfold code enc
    rw [dot_comm,dot_add,hv,add_zero,dot_comm]
  have hpow : (∑ z, fourier D (code z)^2) ≤ (D.card:ℤ)*(2*3^(n+1)) := by
    refine le_trans ?_ (parseval D (by
      intro x hx hn
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,h⟩ := mem_image.mp hn
      exact pv_neg hc hr hz hy h))
    rw [← sum_image (f:=fun v => fourier D v ^ 2) (s:=univ) (Set.injOn_of_injective inj)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [constf,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,ZMod.card,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat, ← mul_sum] at hpow
  rw [show (∑ v ∈ D, fourier D v^2) = ∑ v ∈ priv C R, fourier D (pvec R v)^2 from sum_image (pv_inj hc hr),← (priv C R).sum_attach]
  exact hpow

lemma fourier_bound (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R) (A : ℕ)
    (hval : 2*3^(n+1) ≤ 3^R.card * A ^ 2) :
    let D := (priv C R).image (pvec R)
    ∑ v ∈ D, fourier D v ≤ D.card * (A : ℤ) := by
  intro D
  let a : ℤ := A
  have hv : 2*(3:ℤ)^(n+1) ≤ (3:ℤ)^R.card * a ^ 2 := by unfold a; exact_mod_cast hval
  have hp := packingF hc hr hi
  let W := (3:ℤ)^R.card
  have hw : 0 < W := by unfold W; positivity
  have hle : (∑ v ∈ D, fourier D v^2) ≤ D.card * a^2 := by
    apply le_of_mul_le_mul_left _ hw
    rw [mul_left_comm W]
    exact hp.trans (mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg _))
  have hh := sum_nonneg (s:=D) fun v _ => sq_nonneg (a - fourier D v)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  have ha : 0 < a := by
    by_contra! h
    have h' : a = 0 := by unfold a at *; omega
    rw [h'] at hv
    simp at hv
    exact (not_lt_of_ge hv) (by positivity)
  change _ ≤ _ * a
  apply le_of_mul_le_mul_left _ ha
  nlinarith
end Singletons
open CWBounds Finset
namespace Singletons
variable {n : ℕ} {C R : Finset (W n)} {x y : W n}
lemma priv_erase {u : W n} (hx : x ∈ priv C R) (hu : u ∈ R) (hxu : edge x u = 1) :
    ∀ y ∈ R.erase u, edge x y = 0 := by
  intro y hy
  have he := sum_erase_add R (edge x) hu
  have hs : deg R x = 1 := priv_deg hx
  unfold deg at hs
  rw [hxu] at he
  have := single_le_sum (f:=edge x) (fun _ _ => Nat.zero_le _) hy
  omega
lemma priv_fourier (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (hx : x ∈ priv C R) (hy : y ∈ priv C R) :
    2 - 3*(edge x y : ℤ) ≤ signZ (dot (pvec R x) (pvec R y)) := by
  obtain ⟨hxc,hxr,u,hu,hxu,_,hu'⟩ := priv_data hx
  obtain ⟨hyc,hyr,v,hv,hyv,_,hv'⟩ := priv_data hy
  by_cases hn : x = y
  · subst y
    have hdot : dot (vec x) (vec u) * dot (vec x) (vec u) = 1 := by
      have hh := hit hc hxc (hr hu) (fun h => hxr (h.symm ▸ hu))
      rw [dot_vec]; unfold edge at hxu
      interval_cases (x ∩ u).card <;> revert hxu <;> decide
    have heq : dot (pvec R x) (pvec R x) = 0 := by
      calc
        _ = dot (vec x) (pvec R x) := by
          conv => lhs; lhs; rw [hu']
          rw [dot_sub,dot_comm (vec u),pv_ok hc hr hi hx u hu,mul_zero,sub_zero]
        _ = 0 := by rw [dot_comm,hu',dot_sub,dot_comm (vec u),hdot,dot_vec,inter_self,hc.1 _ hxc];decide
    simp [heq,signZ,diag hc hxc]
  by_cases h : edge x y = 1
  · rw [h]; unfold signZ; split <;> decide
  have h0 : edge x y = 0 := by
    have hle : edge x y ≤ 1 := by unfold edge; split <;> decide
    omega
  have hne : u ≠ v := by
    intro hh;subst v
    have hj : indep (R.erase u) := fun _ h1 _ h2 => hi _ (mem_erase.mp h1).2 _ (mem_erase.mp h2).2
    have hk := ins_indep hj (diag hc hyc) (priv_erase hy hu hyv)
    have hl := ins_indep hk (diag hc hxc) (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz'
      · exact h0
      · exact priv_erase hx hu hxu z hz')
    have hm := ha _ (insert_subset hxc (insert_subset hyc (Subset.trans (erase_subset _ _) hr))) hl
    rw [card_insert_of_notMem,card_insert_of_notMem] at hm
    · have := card_erase_add_one hu; omega
    · exact fun h => hyr (mem_erase.mp h).2
    · simp [hn,hxr]
  have hxv := priv_erase hx hu hxu v (mem_erase.mpr ⟨Ne.symm hne,hv⟩)
  rw [hu',dot_sub,dot_comm (vec u),pv_ok hc hr hi hy u hu,mul_zero,sub_zero,dot_comm,hv',dot_sub,
      dot_comm (vec y),dot_comm (vec v), off hc hxc hyc hn h0,
      off hc hxc (hr hv) (fun h => hxr (h.symm ▸ hv)) hxv,mul_zero,sub_zero,h0]
  decide

lemma private_edges (hc : IsCode n 14 15 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (A : ℕ) (hval : 2*3^(n+1) ≤ 3^R.card * A ^ 2) :
    let s := (priv C R).card
    2*s*s ≤ s * A + 3*E (C \ R) := by
  intro s
  let D := (priv C R).image (pvec R)
  have hd : D.card = s := card_image_of_injOn (pv_inj hc hr)
  have sumD (f : V n → ℤ) : ∑ v ∈ D, f v = ∑ x ∈ priv C R, f (pvec R x) := sum_image (pv_inj hc hr)
  have row (y) (hy : y ∈ priv C R) : (s:ℤ)*2 - 3*deg (priv C R) y ≤ fourier D (pvec R y) := by
    have le := sum_le_sum (s:=priv C R) fun x hx => priv_fourier hc hr hi ha hx hy
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at le
    have eq : (deg (priv C R) y : ℤ) = ∑ x ∈ priv C R, (edge x y:ℤ) := by
      simp only [deg,Nat.cast_sum]; exact sum_congr rfl fun _ _ => congrArg _ (symm_edge _ _)
    rw [eq,fourier,sumD]; exact le
  have all := sum_le_sum row
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum] at all
  have hp : E (priv C R) ≤ E (C \ R) := by
    have sub : priv C R ⊆ C \ R := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset (f:=deg (C \ R)) sub)
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset sub
  have hm := fourier_bound hc hr hi A hval
  change ∑ v ∈ D, fourier D v ≤ _ at hm
  rw [sumD,hd] at hm
  have HH : (s:ℤ)*((s:ℤ)*2) - 3*(E (priv C R) : ℤ) ≤ s*A := all.trans hm
  have hh := HH.trans (le_refl _)
  rw [show (s:ℤ)*((s:ℤ)*2) = 2*s*s by ring] at hh
  exact_mod_cast (show (2:ℤ)*s*s ≤ s*A + 3*(E (C \ R):ℤ) by omega)
end Singletons
open CWBounds Finset
namespace Singletons
variable {n : ℕ} {C R : Finset (W n)} {x y : W n}

def amp (r : ℕ) := [115,67,39,23,13,8,5,3,2][r-23]?.getD 1

def passes (L M r : ℕ) :=
  let W := L-r
  let k := W/r
  let T := 2*k*W - k*(k+1)*r
  let S := (4*W+T+2-M)/2
  let A := amp r
  decide (r = 0 ∨ M ≤ 2*W+T ∨ (3^31 < S*3^r) ∨
    2*3^31 ≤ 3^r*A^2 ∧ A+6 ≤ 4*S ∧ 3*M+(A+6)*S ≤ 12*W+2*S*S)

lemma quad (A S s : ℕ) (h : A+6 ≤ 4*S) (hS : S ≤ s) :
    2*S*S + (A+6)*s ≤ 2*s*s + (A+6)*S := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hS
  nlinarith [Nat.mul_le_mul_right d h]

lemma stage (L M : ℕ) (hpos : 0 < L) (hc : IsCode n 14 15 C) (hn : n = 30) (hs : C.card = L)
    (test : ∀ r : Fin 32, passes L M r.val = true) : M ≤ wE C := by
  obtain ⟨R,hr,hi,ha⟩ := maximal_ind C
  have hd : ∀ y ∈ C \ R, 1 ≤ wdeg R y := fun _ hy => (dominated hc hr hi ha hy).trans (deg_le _ _)
  have hc' : IsCode n 14 15 (C \ R) :=
    ⟨fun y hy => hc.1 y (mem_sdiff.mp hy).1,
     fun y hy z hz => hc.2 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1⟩
  have he := card_sdiff_add_card_eq_card hr
  have ha' : alpha (C \ R) R.card := fun _ hs' => ha _ (Subset.trans hs' sdiff_subset)
  have tt := turan ha' (fun y hy => diag hc' hy) ((L-R.card)/R.card)
  have ht : (C \ R).card * 2 ≤ winc (C \ R) R + (priv C R).card := by
    have HH (y) (hy : y ∈ C \ R) : 2 ≤ wdeg R y + if wdeg R y = 1 then 1 else 0 := by
      have := hd y hy
      split <;> omega
    have ht := sum_le_sum HH
    rw [sum_const,smul_eq_mul,sum_add_distrib, sum_boole] at ht
    exact ht
  have hm : (C \ R).card ≤ winc (C \ R) R := by simpa [winc] using sum_le_sum hd
  have edge_lb : E (C \ R) + 2 * winc (C \ R) R ≤ wE C := by
    have ha1 : winc (C \ R) C + winc R C = wE C := winc_sdiff C hr
    have hb : wE (C \ R) + winc R (C \ R) = winc C (C \ R) := winc_sdiff (C \ R) hr
    have hf : winc R (C \ R) ≤ winc R C := sum_le_sum fun _ _ => sum_le_sum_of_subset sdiff_subset
    rw [winc_comm (C \ R) C] at ha1
    rw [winc_comm (C \ R) R]
    have hle : E (C \ R) ≤ wE (C \ R) := sum_le_sum fun x _ => deg_le _ x
    omega
  have cap := rank hc R hr hi
  have hp := packing hc hr hi
  subst n
  have test' := test ⟨R.card,by omega⟩
  let W := L-R.card
  let k := W/R.card
  let T := 2*k*W-k*(k+1)*R.card
  let S := (4*W+T+2-M)/2
  let A := amp R.card
  have hW : W = (C \ R).card := by unfold W;omega
  have hT : T ≤ E (C \ R) := by
    unfold T
    rw [hW]
    apply Nat.sub_le_iff_le_add.mpr
    rw [add_comm];exact tt
  have h := test'
  · unfold passes at h
    simp only [decide_eq_true_eq] at h
    change R.card = 0 ∨ M ≤ 2*W+T ∨ 3^31 < S*3^R.card ∨
        2*3^31 ≤ 3^R.card*A^2 ∧ A+6 ≤ 4*S ∧ 3*M+(A+6)*S ≤ 12*W+2*S*S at h
    by_contra! bad
    have hS : S ≤ (priv C R).card := by unfold S;omega
    rcases h with h|h|h|⟨h₁,h₂,h₃⟩
    · have hh : winc (C \ R) R = 0 := by simp [winc,wdeg,card_eq_zero.mp h]
      omega
    · omega
    · exact (not_lt_of_ge ((Nat.mul_le_mul_right _ hS).trans hp)) h
    · have hh := private_edges hc hr hi ha A h₁
      have hq := quad A S (priv C R).card h₂ hS
      simp only [add_mul,mul_comm A] at hq h₃
      dsimp only at hh
      omega

lemma strong_total (hc : IsCode n 14 15 C) (hn : n = 30) (hs : C.card = 102) : 376 ≤ wE C := by
  apply stage 102 376 (by decide) hc hn hs
  decide +kernel
end Singletons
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

structure Pair where
  K : ℤ
  v : ℕ
  r : ℕ
  q : ℤ
  rs : List (ℕ × ℕ)

def cost (n w m : ℕ) (p : Pair) :=
  p.K*m + p.v*(if n = 30 ∧ m = 102 then (376:ℤ) else 0) - 1

def val (n w m : ℕ) (p : Pair) (a : ℕ) : ℤ :=
  p.K + p.v*m*(((if a%3 ≠ 2 ∧ a ≠ 15 then (1:ℤ) else 0) + if a = 1 then (1:ℤ) else 0)) + lp n w a p.rs -
    if a = w then cost n w m p else 0

lemma diag (hx : X.card = w) (hy : Y.card = w) : I X Y = w ↔ X = Y := by
  constructor
  · intro e
    have h : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by change _ ≤ I X Y; omega)
    have g : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by change _ ≤ I X Y; omega)
    exact h.symm.trans g
  · rintro rfl; simp [I,hx]

lemma pair_pos (hd : d = 14) (hw : w = 15) (hc : IsCode n d w C) (hne : 0 < C.card) (p : Pair) :
    0 < ∑ X ∈ C, ∑ Y ∈ C, val n w C.card p (I X Y) := by
  have e (X) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then cost n w C.card p else 0) = cost n w C.card p := by
    calc
      _ = ∑ Y ∈ C, (if X = Y then cost n w C.card p else 0) :=
        sum_congr rfl fun Y hy => by simp only [diag (hc.1 X hx) (hc.1 Y hy)]
      _ = _ := by simp [hx]
  subst w d
  have f : (if n = 30 ∧ C.card = 102 then (376:ℤ) else 0) ≤ ∑ X ∈ C, ∑ Y ∈ C, (((if I X Y%3 ≠ 2 ∧ I X Y ≠ 15 then (1:ℤ) else 0) + if I X Y = 1 then (1:ℤ) else 0)) := by
    split
    · rename_i cond
      have hf := Singletons.strong_total hc cond.1 cond.2
      unfold Singletons.wE Singletons.wdeg Singletons.wedge Singletons.edge at hf
      unfold I
      exact_mod_cast hf
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> split <;> decide
  simp only [val,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [sum_congr rfl e]
  simp only [sum_add_distrib] at f
  simp only [sum_const,nsmul_eq_mul,cost]
  have h : (0:ℤ) < C.card := by omega
  linarith only [h, mul_le_mul_of_nonneg_left f (show (0:ℤ) ≤ p.v*C.card by positivity),lp_nn hc p.rs]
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

abbrev Mark := ℕ × ℕ × ℤ × Vec × ℕ

def marked (n i j : ℕ) := subs n i ×ˢ subs n j

def accept (Z X : Finset (Fin n)) (p : Finset (Fin n) × Finset (Fin n)) :=
  ind p.1 (Z ∩ X) * ind p.2 ((univ \ Z) ∩ X)

def countM (i j a w : ℕ) : ℤ := bin a i * (bin (w-a) j : ℤ)

lemma total (i j : ℕ) : ∑ p ∈ marked n i j, accept Z X p = countM i j (I Z X) X.card := by
  unfold countM
  rw [← diff]
  unfold I
  rw [←count_ind,←count_ind,sum_mul_sum,marked,sum_product]
  rfl

lemma overlap (p : Finset (Fin n) × Finset (Fin n)) :
    accept Z X p * accept Z Y p = accept Z (X ∩ Y) p := by
  simp only [accept,ind,subset_inter_iff]
  split_ifs <;> first | ring1 | tauto

def entry (i j : ℕ) (q : ℤ) (v : Vec) (n w a b c t : ℕ) : ℤ :=
  atV v a * atV v b * countM i j t c -
  if c = w then (2*q+1)*atV v a * countM i j a w -
    (if a = w then q*(q+1)*countM i j w n else 0) else 0

lemma entry_nn (hc : IsCode n d w C) (hz : Z ∈ C) (i j : ℕ) (q : ℤ) (v : Vec) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, entry i j q v n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) := by
  let f (X : Finset (Fin n)) p := atV v (I Z X) * accept Z X p
  have kp (p) : (2*q+1)*(∑ X ∈ C, f X p) - q*(q+1)*accept Z univ p ≤
        (∑ X ∈ C, f X p)*(∑ X ∈ C, f X p) := by
    by_cases h : accept Z univ p = 1
    · rw [h,mul_one];exact int_sq _ _
    have u (X) : accept Z X p = 0 := by
      simp only [accept,ind,subset_inter_iff,subset_univ,and_true] at h ⊢
      split_ifs at * <;> first | rfl | contradiction | tauto
    simp [f,u]
  have k := sum_le_sum (s:=marked n i j) (fun p _ => kp p)
  rw [sum_sub_distrib,← mul_sum,←mul_sum,total,show I Z univ = w by simp [I,hc.1 Z hz],
    card_univ,Fintype.card_fin,sum_comm] at k
  have g : ∑ X ∈ C, ∑ p ∈ marked n i j, f X p =
      ∑ X ∈ C, atV v (I Z X) * countM i j (I Z X) w := by
    exact sum_congr rfl fun X hx => by unfold f; rw [←mul_sum,total,hc.1 X hx]
  have e (X) (hx : X ∈ C) : ∑ Y ∈ C,
      (if I X Y = w then (2*q+1)*atV v (I Z X) * countM i j (I Z X) w -
       (if I Z X = w then q*(q+1)*countM i j w n else 0) else 0) =
      (2*q+1)*atV v (I Z X) * countM i j (I Z X) w -
       (if Z = X then q*(q+1)*countM i j w n else 0) := by
    rw [sum_eq_single_of_mem X hx]
    · simp [diag (hc.1 X hx) (hc.1 X hx),diag (hc.1 Z hz) (hc.1 X hx)]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [entry,sum_sub_distrib]
  rw [sub_nonneg,sum_congr rfl e,sum_sub_distrib,sum_ite_eq]
  simp only [hz,↓reduceIte]
  rw [g, mul_sum] at k
  simp only [←mul_assoc (2*q+1)] at k
  refine k.trans (le_of_eq ?_)
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  change _ = _ * countM i j _ (X ∩ Y).card
  rw [←total,mul_sum]
  exact sum_congr rfl fun p _ => by unfold f;rw [mul_mul_mul_comm,overlap]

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
    rw [terms,terms,ih,entry,entry,mul_comm (atV v a)]
    split
    · have : a = b := by unfold valid at g;omega
      rw [this]
    · rfl
def flux (w m : ℕ) (v : Vec) (a b c : ℕ) : ℤ :=
  atV v a + atV v b - (if c=w then 2*m*atV v a else 0)

lemma flux_sw (v : Vec) {m a b c t : ℕ} (g : valid n w a b c t) :
    flux w m v a b c = flux w m v b a c := by
  unfold flux
  rw [add_comm]
  split
  · have : a = b := by unfold valid at g; omega
    rw [this]
  · rfl

lemma flux_zero (hc : IsCode n d w C) (v : Vec) (Z : Finset (Fin n)) :
    ∑ X ∈ C, ∑ Y ∈ C, flux w C.card v (I Z X) (I Z Y) (I X Y) = 0 := by
  have red (X) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then 2*(C.card:ℤ)*atV v (I Z X) else 0) =
          2*(C.card:ℤ)*atV v (I Z X) := by
    rw [sum_eq_single_of_mem X hx]
    · simp [I,hc.1 X hx]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [flux,sum_sub_distrib,sum_add_distrib]
  rw [sum_congr rfl red]
  simp only [sum_const,nsmul_eq_mul,←mul_sum]
  ring
structure Cert where
  p : Pair
  blocks : Blocks
  ms : List Mark
  v : Vec

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  flux w m s.v a b c + (tri n w a b c t s.blocks + terms n w a b c t s.ms + if c=w then val n w m s.p a else 0)

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hd : d = 14) (hw : w = 15) (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) :
    0 < ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by
  simp only [Fword,F,sum_add_distrib]
  simp only [flux_zero hc, sum_const_zero,zero_add]
  refine add_pos_of_nonneg_of_pos (add_nonneg (sum_nonneg fun Z hz => tri_nn hc hz s.blocks) (sum_nonneg fun Z hz => terms_nn hc hz s.ms)) ?_
  refine lt_of_lt_of_eq (pair_pos hd hw hc hne s.p) ?_
  refine sum_congr rfl fun Z _ => sum_congr rfl fun X hx => ?_
  rw [sum_eq_single_of_mem X hx]
  · simp [I,hc.1 X hx]
  · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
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
    unfold F; rw [flux_sw _ g,tri_sw,terms_sw _ _ _ _ _ _ g]; split
    · have : i = j := by unfold valid at g; omega
      rw [this]
    · rfl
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

lemma reject (hd : d = 14) (hw : w = 15) (s : Cert) (hc : IsCode n d w C) (hne : 0 < C.card)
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
  have p := posF hd hw hc hne s
  have q : 0 < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : 0 < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  exact (not_lt_of_ge g) (add_pos (add_pos p q) u)
end MomentCuts
namespace MomentCuts
open CWBounds Finset

def check (n d w m : ℕ) (s : Cert) : Bool :=
  (allowed w d).all fun a => (allowed w d).all fun b =>
    if a ≤ b then (allowed w d).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ w+t ∧ 3*w+t ≤ n+a+b+c then decide (sym n w m s a b c t ≤ 0)
        else true
      else true
    else true

theorem proof {n d w : ℕ} (hd : d = 14) (hw : w = 15) (u : ℕ) (s : Cert) (ck : check n d w (u+1) s) :
    UpperBound n d w u := by
  intro C₀ h₀
  by_contra! hbad
  obtain ⟨C,sub,hm⟩ := exists_subset_card_eq hbad
  have hc : IsCode n d w C :=
    ⟨fun x hx => h₀.1 x (sub hx),fun x hx y hy => h₀.2 x (sub hx) y (sub hy)⟩
  change C.card = u + 1 at hm
  apply reject hd hw s hc (by omega)
  intro a ha b hb c h ab bc t v
  rw [hm]
  unfold valid at v
  unfold check at ck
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

def data : Cert := ⟨⟨1014283402292546036768141600191707778777855210487075665666309491217820622684802, 7130080548626255648557570044057732336529233589720759069184762393213402087424, 3, 0, []⟩, [(0, 0, [[-33873998303735243079680, -10138258167987591280852992, 3696987303165052325214552064, 3607939555096172723248824320, -663568758411592850067036601057280, -8152414880662785351411266614198272, -1175513409333602384199354094190592, 56508332308162893058498625536, 0, 0, 0, 0, 0, 0, 0, -508169520201992370860600749719552], [-1682453584391188305149952, -5185204868176020014010204160, 611552909675002686060823052288, 503540386054920692371919208448, -11778971556182756458659451288682496, 5824031451236933748390986006921216, -33029127779492201581438818913878016, 5850109262975225356214704537600, 0, 0, 0, 0, 0, 0, 0, -1648229904134919449579204259086336], [-320402706743501326621618783907741696, -652252979661669047347828727738269696, -246994878385302304455081065002827776, -267467061468815758566794328224563200, 4311384952708581410909561912985387008, -123517395403392972408287098228965376, -1560576597069555125844618685540466688, -18399081666859080622718657321278373888, 0, 0, 0, 0, 0, 0, 0, -40337257102091161297946675735691264], [-4297528898733287341532667013670895616, 7180963501340895948374203939984244736, 3737911584732634156431556661594816512, 5488749117653751948234069022135549952, -63903313883135105029071911888799924224, 2128085541493732327311406432144850944, 23402982475533818428035409680109928448, -17272600446255214969726130732140593152, 0, 0, 0, 0, 0, 0, 0, -4833536253428978591849251346428461056], [-11708981273020864077588419745392099328, 111592654552000332178214707842403794944, -31656823579590685071526529362424758272, -281117326966573875708307935483530313728, -8008021937102326559356744353447936000, 1968711947707356576024853997252771840, 4807144907595949653240336313550372864, -1467261834657099020665002270086135808, 0, 0, 0, 0, 0, 0, 0, -32249006256305209311303367320852758528], [10093950623778719358167028015120252928, -179790216799995590852257496470506176512, 368319360149657316492217337501097918464, -114985549153270516007880912524076384256, -9771260237026787351872949860771561472, -667851965823934937968271988092829696, 2487765073323261472061209468108537856, 389916456865708908853968439097688064, 0, 0, 0, 0, 0, 0, 0, 17720619663203790833352900399056551936], [-956301326851894076713023815171625189376, 649297065791430283069227974790695878656, 420321367195090008470033840153213009920, 239840946119990789542710756371702218752, 151308262710935953107347274456857837568, -6738724593855045228712476712944795648, -57280382844826293658441777390152581120, 24771001294225583378419137988542857216, 0, 0, 0, 0, 0, 0, 0, 43039010329273641678191625862457065472], [1620144386135016565378331230049363034112, 1649683832183363524016783046028025659392, 780165134529078777097405903730835980288, 310259107327140449245917138787432923136, 10801809126338886410071036759401037824, -88017685545341377047769901641775448064, -100761653852461261179530194985274048512, -93585802402964609494635241328139567104, 0, 0, 0, 0, 0, 0, 0, 1631019349115628101409497006289622925312], [4310201803167651031172428884649791455232, 3961817182317433179148780714194718687232, 3019226565813175940828689439970339848192, 2181445671621842452425219489321340370944, 1335575662657899157415770196860710420480, 505118957449618542229768116654655406080, 117881625983573107153826193431551016960, 34009231690799674229881525384092057600, 0, 0, 0, 0, 0, 0, 0, -10120119178745499926147720349050675920896]]), (0, 1, [[0, -759343913697548670337024, -403413585720698921958768640, 5599967328644761527080976384, 664103491509206098724223600033792, -1197723254340288689537834373087232, -606353718100473916418528280313856, -25492070712409670986584031232, 1138236193388694161287867675967488], [0, -295631968153161603779395584, 118416344118079210007922999296, 43289278390310206252827803648, 2022602134603986601234023002931200, -5924505958164628255335666600116224, 7354756230362772911983185723654144, 367751664807632634827098816512, -3496244385855408845550196250116096], [0, -180640487046138367796807902242537472, -131320652530457539905860691868778496, -107146718872140806685476383755337728, -876160243323432852305173768164081664, 1652422443293189175540341859646701568, 3537544026282566024727754416360259584, -2445062388605230140515995136829685760, 4134420501521815024052397900365299712], [0, 1110299748697751390346671553452703744, -660007817622430881889736301087817728, -7005837413648592314144804353383333888, 8977433997219641198376619280923885568, 2146228146553838188083351606649683968, -2886805645772347796827487818777362432, -13321644459188229542481767831305191424, -4517589493261103880168441731860135936], [0, 2257185270922420530431155795648315392, 2359985600401499921373825752847351808, 11049701150703557285325351198478303232, -13204280048018759188402318224671113216, -8192974921978757101832709446578470912, -4558372505933103716851633641173811200, -13835704573568269518201455139792879616, -3345797531361513914429600842783916032], [0, -1739010437796038358853962608219783168, 45514141037281774709780909054566072320, -30063891863468581353077589051313225728, -15159409536956671668494562818934177792, -6707139745703831622607347367962214400, -515448398427255389285022893109936128, 1712914173518809528526204228316692480, 1512696484737331322513287209975545856], [0, -97991958770309778350028153699302375424, 24818836244700438467940145648145268736, 30783558033564456795958818345429499904, 20022887776451513696929914210400337920, 7368098632278626134152845541932793856, -1927365057268821518967551888109600768, -8806997437226977861038659481567756288, -4956245961373538485884546282407591936], [0, -193136219721072174349030736246459072512, -258960074788653071338070832703499927552, -255950034231005348969627020964638228480, -203103168878098069175163849842312085504, -103438316660662184372548490831291482112, -30627453740382181531625178941186113536, -13303942185974278272272898247767359488, -6658578078160152531836490664384659456]]), (0, 2, [[0, 0, 4397031930877397925101568, 32788057552228161719107584, -2563424937656285836798798594048, 293120087650276887138201900154880, 36906277174267707712229137711104, -700534539613732804692541440, -339002440183643036482032627613696], [0, 0, -2425260457285160032796672, -26990353993248772028628992, 97787964043738436020172098633728, -574699763170940584163001772277760, 697084249020513433793218171895808, -41160751826058009374621696, -421766676585697076662060722421760], [0, 0, 3337235990049159322271744, -489470562786892482833547264, -1172735191336498715010461467672576, 205205075398516600198423621140480, 477888556657766559894174890459136, 3683436461637599960282169344, 238325823866910233035980176097280], [0, 0, 7456665356561628578327147355045888, 3626588062577296967728473260949504, 209894573704688883239268624279535616, 231023258803259345889012186534117376, 300729547018658501161339252071464960, -908158379967822864446905847390404608, 230909704388902879511882648724176896], [0, 0, -81087892999130376584968058987085824, 3943292949937081096545911115811389440, -928092959131565836016907652199088128, -1021504851712415998677317229670825984, -1329713074129751961567113190198738944, -1159200508390040278643660522682056704, -1020990625098283500242556639172886528], [0, 0, 2048566843696580561752146744340119552, 5082752034086590771458591305729310720, 3029223574385658953499917496912707584, 3334119077993415276173562706208489472, 4340091433864630742375009908751859712, 3869889122292239931068785717814493184, 3332442594229269948765967419797667840], [0, 0, -13616945556593384941711617685303853056, 1347453576201541896685069754995572736, 999008172460100165396956309213937664, 1099560017496247716471332943830188032, 1431319894862086002684539987298353152, 1157586177315035205599839854910242816, 1099007158128931355546550225594220544]]), (1, 0, [[0, -759342769909154445262848, -403413216257475172586487808, 5599926253313015034897498112, 664103252136642834034915123658752, -1197722863562219223287480318951424, -606353333644967686838546358861824, -25492371173666163524422860800, 1138235658055560171685982081384448], [0, -295631785430293976243503104, 118416299737091479880750596096, 43289231760511293374376968192, 2022601426022238257825964120604672, -5924504284395596931740685102481408, 7354755278137593005508645860933632, 367750324116244057136235020288, -3496244387622605774890066688081920], [0, -180640583255978051912194675527647232, -131320700532769268068184289731149824, -107146839606845626464019929613991936, -876160210555287038176588981453455360, 1652422843665541985784894161309138944, 3537544697932719474070662021749145600, -2445062667670038972602339579773583360, 4134421258913629686717467437161250816], [0, 1110300122443786625687117542281183232, -660007156395674439852763640397561856, -7005833352838768859503334541100056576, 8977429322917099798740509477805490176, 2146225795254697220826701079959830528, -2886806302237443165851785832463073280, -13321645616496699275119055363343646720, -4517589592266681847164391363247603712], [0, 2257184918103967046734319562033987584, 2359985663782213356458497946909933568, 11049704160638944408551870132010352640, -13204283814337866775871137074529697792, -8192975392350806136643427904010584064, -4558370545062174334514564066883665920, -13835699079659373666365003523696885760, -3345794785430268808200275726360903680], [0, -1739011749993456538276623994253737984, 45514141709977421138907672435694239744, -30063891474683496820667043775674056704, -15159409456998818530030173386260348928, -6707139762404290614024912162978267136, -515448487165849907537859315022954496, 1712913349084127839165682922985357312, 1512696372765997967134783896815665152], [0, -97991964376411915690343825768089387008, 24818835438208310606343779162458685440, 30783561778523868684875049321204023296, 20022889326877525172639535670237331456, 7368098909700219664506505681621221376, -1927365718627803853589993140592312320, -8806997836727863979942826738083430400, -4956246926398850251701532865857585152], [0, -193136218889934011090971208520847851520, -258960074040873441214852749061139726336, -255950034147037517221699803777335296000, -203103168692949304291385832749460881408, -103438316644818399259463721917790289920, -30627453849534771522014843624746909696, -13303946052593836126044713087903203328, -6658578227728936615939664862844551168]]), (1, 1, [[0, 19425612844916331471962112, 132138061072307939476242432, 550409193602257039820587008, 19525606709322517400726760587264, -503009778042630601542641228185600, 37366828609412402800193557233664, -2245444749488898722502803456, 436850285071875168661057468104704], [0, -29199886023526007105912832, 90419715834045117342154752, 1168886262546098991254208512, -919046345221704433263686834978816, 73658553938222734288541655760896, 522535922240802430525768074264576, -7105033335059632308956954624, 81195781023166320534316877086720], [0, -239562756707476400225910784, 444935605782255768455610368, 112411021940751221473148928, 348097822316554128381670974291968, -602510812200079058238992283598848, 818268687901507812663150990327808, 4336818759456510916050288640, -779309911265367986059254316400640], [0, 46250464609904069032788101320146944, 40411234681346438382241638038634496, 96666926521718366887603962688569344, 336601811882564064662353981191749632, 370469579909372268153989097198714880, 482244775551726623171446527789891584, -1316769149115554898132206748914679808, 370274435063750564020217113959464960], [0, -110178541051282592142907219153780736, -13913342719067318856125208885985280, 2969513504149233180922403372694241280, -748518325549057610640996287807225856, -823857931359867780575315517602004992, -1072438800961714626533188140252790784, -833745792908357834121672258100396032, -823447297104702024231154940219752448], [0, 1345142794320882811313936654726594560, -8487580451823793594691828911131590656, 2280326443983474366680733557270249472, 1287810895722389329398678376138407936, 1417427471371340250151465702226132992, 1845100887507641976872882931140395008, 1756275394090051047076387567477719040, 1416716035510183503884685036591513600], [0, -2701139008605374749656556998353747968, -4879926408096376633378619098893647872, -5009859531275562085676411507953369088, -2659505840141896231455246912216629248, -2927193491941020332566605088715440128, -3810387880522080294004677312384073728, -4334025432466586052399463636385398784, -2925722366331529262488200773374050304], [0, -27999979415112909109580051409191043072, -255478786883342377378388246318284800, 3937221649380150025705538322792710144, 2918795081883372620458535959627038720, 3212573365415018506822142388378533888, 4181869305993435834493529762322972672, 3382153278102720335620474715947139072, 3210956773954873214216953918029561856]]), (2, 0, [[0, 0, 4397175130824213950103552, 32788132131754398026039296, -2563422677760372493525087944704, 293120088174518689992640638746624, 36906277840175834819943649509376, -700551783648687931493711872, -339002443607823508044070042730496], [0, 0, -2427058856318600216576000, -26993063258329831371177984, 97787884131588163371532992643072, -574699743256818043365688919195648, 697084269705193728325496604721152, -40888089947536183196123136, -421766651118091223733217452359680], [0, 0, 3336786434720803984506880, -489468331797936011051270144, -1172735228022987300267185269637120, 205205149459175311326445425393664, 477888488681573014925647907127296, 3683272409496861649957552128, 238325871811810148953173618851840], [0, 0, 7456709844142198469569142629335040, 3626627484885399699784812764069888, 209895028389058782517354870370992128, 231023758845337362706851518933368832, 300730198408332828199511656279048192, -908159905812132922881119961460244480, 230910204293747671958933078963912704], [0, 0, -81087893917190462849283122020745216, 3943293165234167344656019124022935552, -928092812951908626264400106977492992, -1021504690850241668057454665510420480, -1329712864724553114268689353962160128, -1159200750659830421046126268534226944, -1020990464321536631723853367251828736], [0, 0, 2048567086290182931163126293466185728, 5082752008004938255328747159671537664, 3029223574003733432127162429315481600, 3334119077630342032096233621009989632, 4340091433403035356661381774165671936, 3869891242544801323841922708126302208, 3332442593883565568612632889695141888], [0, 0, -13616945679995302587093185707236130816, 1347453487337246837095398758078742528, 999008213652099234737597517783891968, 1099560062828299143122678952853766144, 1431319953881287277025757678318649344, 1157586411781852162101307498165174272, 1099007203445304673048721602184740864]])], [], [-287097153695846963762830018041164182609346040820754613902852424354853447270400, -248593268357930333344050608181550750155644697769133057401715477520202617323520, -195857668268197104281392713372255022009020965726782075505372242808649906388992, -129926644490337186032283483258955821601880207793465008164762101330134532358144, -78793784031805664858005486064888170319667498447072377997174597023316723105792, -33246501093318645133053333160519958322458984726254287448214049702689959313408, 420436821524011282009679172165681127082866939873381680748448712288892878848, 8526784676069909009737967470825267660046490216306560347459054410873129926656, 7827727087107385182970765593892157494748590843852336373583450839127477452800, 0, 0, 0, 0, 0, 0, 0]⟩
theorem solution : CWBounds.UpperBound 30 14 15 101 := by
  apply MomentCuts.proof rfl rfl 101 data
  decide +kernel
