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

def edge (x y : W n) := if ((x ∩ y).card % 3 ≠ 0 ∧ (x ∩ y).card ≠ 13) then 1 else 0
def deg (C : Finset (W n)) (x : W n) := ∑ y ∈ C, edge x y
def indep (R : Finset (W n)) := ∀ x ∈ R, ∀ y ∈ R, edge x y = 0
def alpha (C : Finset (W n)) (h : ℕ) := ∀ R ⊆ C, indep R → R.card ≤ h

lemma hit (hc : IsCode n 14 13 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    (x ∩ y).card ≤ 6 := by
  have h := (hc.2 x hx y hy hne).trans (card_union_le _ _)
  have h₁ := card_sdiff_add_card_inter x y
  have h₂ := card_sdiff_add_card_inter y x
  rw [inter_comm] at h₂
  rw [hc.1 x hx] at h₁
  rw [hc.1 y hy] at h₂
  omega

lemma diag (hc : IsCode n 14 13 C) (hx : x ∈ C) : edge x x = 0 := by
  simp [edge, hc.1 x hx]

def vec (x : W n) (i : Fin n) : ZMod 3 := if i ∈ x then 1 else 0

def dot (v w : Fin n → ZMod 3) := ∑ i, v i * w i

lemma dot_vec (x y : W n) : dot (vec x) (vec y) = ((x ∩ y).card : ZMod 3) := by
  have eq : univ.filter (fun i => i ∈ x ∧ i ∈ y) = x ∩ y := by ext; simp
  rw [← eq, ← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ x <;> simp [vec, hi]
lemma off (hc : IsCode n 14 13 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (h : edge x y = 0) :
    dot (vec x) (vec y) = 0 := by
  rw [dot_vec]
  unfold edge at h
  have := hit hc hx hy hne
  interval_cases (x ∩ y).card <;> revert h <;> decide

lemma orth (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R)
    (f : ↥R → ZMod 3) (z : ↥R) :
    dot (∑ y : ↥R, f y • vec y.val) (vec z.val) = f z := by
  calc
    _ = ∑ y : ↥R, f y * dot (vec y.val) (vec z.val) := by
      simp only [dot, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have e := Finset.sum_apply (M:=fun _ : Fin n => ZMod 3) i (univ : Finset ↥R) (fun y => f y • vec y.val)
      exact (congrArg (· * vec z.val i) e).trans (by rw [sum_mul]; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
    _ = _ := by
      rw [sum_eq_single_of_mem z (mem_univ _)]
      · rw [dot_vec, inter_self, hc.1 _ (hr z.property), show (↑(13:ℕ) : ZMod 3) = 1 by decide, mul_one]
      intro y _ h
      rw [off hc (hr y.property) (hr z.property) (fun he => h (Subtype.ext he))
          (hi _ y.property _ z.property), mul_zero]

lemma lin (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R) :
    LinearIndependent (ZMod 3) (fun z : ↥R => vec z.val) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f hf z
  rw [← orth hc hr hi f z, hf]
  simp [dot]

lemma rank (hc : IsCode n 14 13 C) : alpha C n := by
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
    let N := insert x (C.filter (fun y => ((x ∩ y).card % 3 ≠ 0 ∧ (x ∩ y).card ≠ 13)))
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
def priv (C R : Finset (W n)) := (C \ R).filter (fun y => deg R y = 1)

def pvec (R : Finset (W n)) (y : W n) := vec y -
  ∑ z ∈ R.filter (fun z => (y ∩ z).card % 3 ≠ 0 ∧ (y ∩ z).card ≠ 13), dot (vec y) (vec z) • vec z

lemma priv_data (hy : y ∈ priv C R) : y ∈ C ∧ y ∉ R ∧
    ∃ z ∈ R, edge y z = 1 ∧ pvec R y = vec y - dot (vec y) (vec z) • vec z := by
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  have h' : (R.filter (fun z => (y ∩ z).card % 3 ≠ 0 ∧ (y ∩ z).card ≠ 13)).card = 1 := by rw [card_filter]; exact h
  obtain ⟨z,hz⟩ := card_eq_one.mp h'
  have hmem := mem_filter.mp (show z ∈ R.filter (fun z => (y ∩ z).card % 3 ≠ 0 ∧ (y ∩ z).card ≠ 13) by simp [hz])
  exact ⟨(mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2,z,hmem.1,ite_eq_left hmem.2,by simp [pvec,hz]⟩

lemma pv_inj (hc : IsCode n 14 13 C) (hr : R ⊆ C) : Set.InjOn (pvec R) ↑(priv C R) := by
  intro x hx y hy eq
  obtain ⟨h1,h2,u,hu,_,hx'⟩ := priv_data hx
  obtain ⟨h3,h4,v,hv,_,hy'⟩ := priv_data hy
  rw [hx',hy'] at eq
  by_contra bad
  have miss (x y u : W n) (h1 : x ∈ C) (h3 : y ∈ C) (hu : u ∈ R) (h2 : x ∉ R) (bad : x ≠ y) :
      ∃ i ∈ x, i ∉ y ∧ i ∉ u := by
    by_contra! h
    have cover : x ⊆ (x ∩ u) ∪ (x ∩ y) := by
      intro i hi
      by_cases hi' : i ∈ y <;> simp [hi,hi']; exact h i hi hi'
    have le := (card_le_card cover).trans (card_union_le _ _)
    have hu' := hit hc h1 (hr hu) (fun h => h2 (h.symm ▸ hu))
    have hxy := hit hc h1 h3 bad
    have hh := hc.1 _ h1
    omega
  obtain ⟨i,hix,hiy,hiv⟩ := miss x y v h1 h3 hv h2 bad
  obtain ⟨j,hjy,hjx,hjv⟩ := miss y x v h3 h1 hv h4 (Ne.symm bad)
  have ei := congrFun eq i
  have ej := congrFun eq j
  generalize dot (vec x) (vec u) = s at ei ej
  by_cases hiu : i ∈ u <;> by_cases hju : j ∈ u <;>
    simp [vec,hix,hiy,hiv,hjy,hjx,hjv,hiu,hju] at ei ej
  revert ei ej; revert s; decide

lemma dot_add (f g h : Fin n → ZMod 3) : dot (f + g) h = dot f h + dot g h := by
  simp [dot, add_mul, sum_add_distrib]

lemma pv_ok (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R)
    (hy : y ∈ priv C R) (z : W n) (hz : z ∈ R) : dot (pvec R y) (vec z) = 0 := by
  obtain ⟨hyc,hyr,x,hx,hxy,e⟩ := priv_data hy
  have eq (f g h : Fin n → ZMod 3) (s : ZMod 3) : dot (f - s • g) h = dot f h - s * dot g h := by
    simp [dot, sub_mul, sum_sub_distrib, mul_assoc, mul_sum]
  rw [e,eq]
  by_cases h : x = z
  · subst z
    rw [dot_vec x, inter_self, hc.1 _ (hr hx),show (↑(13:ℕ) : ZMod 3) = 1 by decide,mul_one,sub_self]
  have ez : edge y z = 0 := by
    have hsum : deg R y = 1 := (mem_filter.mp hy).2
    have hh := sum_erase_add R (edge y) hx
    have hz' := single_le_sum (f:=edge y) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hz⟩)
    rw [hxy] at hh
    unfold deg at hsum
    omega
  rw [off hc (hr hx) (hr hz) h (hi x hx z hz),off hc hyc (hr hz) (fun h => hyr (h.symm ▸ hz)) ez,mul_zero,sub_zero]

lemma packing (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R) :
    (priv C R).card * 3^R.card ≤ 3^n := by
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
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,ZMod.card] using H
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

lemma dominated (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (hx : x ∈ C \ R) : 1 ≤ deg R x := by
  obtain ⟨hx,hxr⟩ := mem_sdiff.mp hx
  by_contra! bad
  have h := ha _ (insert_subset hx hr) (ins_indep hi (diag hc hx) (fun y hy => by
    have he : edge x y ≤ deg R x := single_le_sum (f:=edge x) (fun _ _ => Nat.zero_le _) hy
    omega))
  rw [card_insert_of_notMem hxr] at h
  omega
lemma total (hc : IsCode n 14 13 C) (hn : n = 31) (hs : C.card = 126) : 488 ≤ E C := by
  obtain ⟨R,hr,hi,ha⟩ := maximal_ind C
  have hd : ∀ y ∈ C \ R, 1 ≤ deg R y := fun _ hy => dominated hc hr hi ha hy
  have hc' : IsCode n 14 13 (C \ R) :=
    ⟨fun y hy => hc.1 y (mem_sdiff.mp hy).1,
     fun y hy z hz => hc.2 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1⟩
  have he := card_sdiff_add_card_eq_card hr
  have ha' : alpha (C \ R) R.card := fun _ hs' => ha _ (Subset.trans hs' sdiff_subset)
  have tt := turan ha' (fun y hy => diag hc' hy) 3
  have ht : (C \ R).card * 2 ≤ inc (C \ R) R + (priv C R).card := by
    have HH (y) (hy : y ∈ C \ R) : 2 ≤ deg R y + if deg R y = 1 then 1 else 0 := by
      have := hd y hy
      split <;> omega
    have ht := sum_le_sum HH
    rw [sum_const,smul_eq_mul,sum_add_distrib, sum_boole] at ht
    exact ht
  have hm : (C \ R).card ≤ inc (C \ R) R := by simpa [inc] using sum_le_sum hd
  have edge_lb : E (C \ R) + 2 * inc (C \ R) R ≤ E C := by
    have ha1 : inc (C \ R) C + inc R C = E C := inc_sdiff C hr
    have hb : E (C \ R) + inc R (C \ R) = inc C (C \ R) := inc_sdiff (C \ R) hr
    have hf : inc R (C \ R) ≤ inc R C := sum_le_sum fun _ _ => sum_le_sum_of_subset sdiff_subset
    rw [inc_comm (C \ R) C] at ha1
    rw [inc_comm (C \ R) R]
    omega
  have ht0 := turan ha (fun _ hx => diag hc hx) 4
  have cap := rank hc R hr hi
  have hp := packing hc hr hi
  subst n
  by_cases h : R.card ≤ 26
  · omega
  by_cases h' : R.card = 27
  · rw [h'] at hp
    norm_num at hp
    omega
  have hp' := (Nat.mul_le_mul_left (priv C R).card (Nat.pow_le_pow_right (by decide : 0 < 3) (show 28 ≤ R.card by omega))).trans hp
  norm_num at hp'
  omega
end Singletons
open CWBounds Finset
namespace Singletons
variable {n : ℕ} {C R : Finset (W n)} {x y : W n}

abbrev V (n : ℕ) := Fin n → ZMod 3

def signZ (a : ZMod 3) : ℤ := if a = 0 then 2 else -1

lemma dot_comm (u v : V n) : dot u v = dot v u := by
  unfold dot; simp_rw [mul_comm]

lemma dot_sub (f g h : V n) (s : ZMod 3) : dot (f - s • g) h = dot f h - s * dot g h := by
  simp [dot, sub_mul, sum_sub_distrib, mul_assoc, mul_sum]

lemma cancelChar (u : V n) : (∑ v : V n, signZ (dot u v)) = if u = 0 then 2*3^n else 0 := by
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
    (if u = w then 2*3^n else 0) + (if u = -w then 2*3^n else 0) := by
  have hh : ∀ a b, signZ a * signZ b = signZ (a-b) + signZ (a+b) := by decide
  have sub (v : V n) : dot (u-w) v = dot u v - dot w v := by simp [dot,sub_mul,sum_sub_distrib]
  simp only [hh,← sub,← dot_add, sum_add_distrib,cancelChar,sub_eq_zero, add_eq_zero_iff_eq_neg, le_refl]

def fourier (D : Finset (V n)) (v : V n) := ∑ u ∈ D, signZ (dot u v)

lemma parseval (D : Finset (V n)) : ∑ v, (fourier D v)^2 ≤ (D.card:ℤ)*(4*3^n) := by
  simp only [fourier,sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ D, (4:ℤ)*3^n := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      refine (sum_le_sum (fun w _ => cancelZ x w)).trans ?_
      rw [sum_add_distrib]
      have hxx (w : V n) : x = -w ↔ w = -x := by constructor <;> intro h <;> rw [h, neg_neg]
      simp_rw [hxx]
      by_cases hn : -x ∈ D <;> simp [hx,hn]; linarith [pow_pos (by decide : (0:ℤ)<3) n]
    _ = _ := by simp

lemma packingF (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R) :
    let D := (priv C R).image (pvec R)
    (3:ℤ)^R.card * (∑ v ∈ D, fourier D v ^ 2) ≤ D.card * (4*3^n) := by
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
  have hpow : (∑ z, fourier D (code z)^2) ≤ (D.card:ℤ)*(4*3^n) := by
    refine le_trans ?_ (parseval D)
    rw [← sum_image (f:=fun v => fourier D v ^ 2) (s:=univ) (Set.injOn_of_injective inj)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [constf,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,ZMod.card,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat, ← mul_sum] at hpow
  rw [show (∑ v ∈ D, fourier D v^2) = ∑ v ∈ priv C R, fourier D (pvec R v)^2 from sum_image (pv_inj hc hr),← (priv C R).sum_attach]
  exact hpow

lemma fourier_bound (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R) (A : ℕ)
    (hval : 4*3^n ≤ 3^R.card * A ^ 2) :
    let D := (priv C R).image (pvec R)
    ∑ v ∈ D, fourier D v ≤ D.card * (A : ℤ) := by
  intro D
  let a : ℤ := A
  have hv : 4*(3:ℤ)^n ≤ (3:ℤ)^R.card * a ^ 2 := by unfold a; exact_mod_cast hval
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
  have hs : deg R x = 1 := (mem_filter.mp hx).2
  unfold deg at hs
  rw [hxu] at he
  have := single_le_sum (f:=edge x) (fun _ _ => Nat.zero_le _) hy
  omega
lemma priv_fourier (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (hx : x ∈ priv C R) (hy : y ∈ priv C R) :
    2 - 3*(edge x y : ℤ) ≤ signZ (dot (pvec R x) (pvec R y)) := by
  obtain ⟨hxc,hxr,u,hu,hxu,hu'⟩ := priv_data hx
  obtain ⟨hyc,hyr,v,hv,hyv,hv'⟩ := priv_data hy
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

lemma private_edges (hc : IsCode n 14 13 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (A : ℕ) (hval : 4*3^n ≤ 3^R.card * A ^ 2) :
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

def amp (r : ℕ) := [162,94,54,32,18,11,6,4,2][r-23]?.getD 1

def passes (L M r : ℕ) :=
  let W := L-r
  let k := W/r
  let T := 2*k*W - k*(k+1)*r
  let S := (4*W+T+2-M)/2
  let A := amp r
  decide (r = 0 ∨ M ≤ 2*W+T ∨ (3^31 < S*3^r) ∨
    4*3^31 ≤ 3^r*A^2 ∧ A+6 ≤ 4*S ∧ 3*M+(A+6)*S ≤ 12*W+2*S*S)

lemma quad (A S s : ℕ) (h : A+6 ≤ 4*S) (hS : S ≤ s) :
    2*S*S + (A+6)*s ≤ 2*s*s + (A+6)*S := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hS
  nlinarith [Nat.mul_le_mul_right d h]

lemma stage (L M : ℕ) (hpos : 0 < L) (hc : IsCode n 14 13 C) (hn : n = 31) (hs : C.card = L)
    (test : ∀ r : Fin 32, passes L M r.val = true ∨ r.val = 31)
    (ex : ∀ F ⊆ C, F.card + 31 = L → M ≤ E F + 4 * F.card - 2) : M ≤ E C := by
  obtain ⟨R,hr,hi,ha⟩ := maximal_ind C
  have hd : ∀ y ∈ C \ R, 1 ≤ deg R y := fun _ hy => dominated hc hr hi ha hy
  have hc' : IsCode n 14 13 (C \ R) :=
    ⟨fun y hy => hc.1 y (mem_sdiff.mp hy).1,
     fun y hy z hz => hc.2 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1⟩
  have he := card_sdiff_add_card_eq_card hr
  have ha' : alpha (C \ R) R.card := fun _ hs' => ha _ (Subset.trans hs' sdiff_subset)
  have tt := turan ha' (fun y hy => diag hc' hy) ((L-R.card)/R.card)
  have ht : (C \ R).card * 2 ≤ inc (C \ R) R + (priv C R).card := by
    have HH (y) (hy : y ∈ C \ R) : 2 ≤ deg R y + if deg R y = 1 then 1 else 0 := by
      have := hd y hy
      split <;> omega
    have ht := sum_le_sum HH
    rw [sum_const,smul_eq_mul,sum_add_distrib, sum_boole] at ht
    exact ht
  have hm : (C \ R).card ≤ inc (C \ R) R := by simpa [inc] using sum_le_sum hd
  have edge_lb : E (C \ R) + 2 * inc (C \ R) R ≤ E C := by
    have ha1 : inc (C \ R) C + inc R C = E C := inc_sdiff C hr
    have hb : E (C \ R) + inc R (C \ R) = inc C (C \ R) := inc_sdiff (C \ R) hr
    have hf : inc R (C \ R) ≤ inc R C := sum_le_sum fun _ _ => sum_le_sum_of_subset sdiff_subset
    rw [inc_comm (C \ R) C] at ha1
    rw [inc_comm (C \ R) R]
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
  rcases test' with h|h
  · unfold passes at h
    simp only [decide_eq_true_eq] at h
    change R.card = 0 ∨ M ≤ 2*W+T ∨ 3^31 < S*3^R.card ∨
        4*3^31 ≤ 3^R.card*A^2 ∧ A+6 ≤ 4*S ∧ 3*M+(A+6)*S ≤ 12*W+2*S*S at h
    by_contra! bad
    have hS : S ≤ (priv C R).card := by unfold S;omega
    rcases h with h|h|h|⟨h₁,h₂,h₃⟩
    · have hh : inc (C \ R) R = 0 := by simp [inc,deg,card_eq_zero.mp h]
      omega
    · omega
    · exact (not_lt_of_ge ((Nat.mul_le_mul_right _ hS).trans hp)) h
    · have hh := private_edges hc hr hi ha A h₁
      have hq := quad A S (priv C R).card h₂ hS
      simp only [add_mul,mul_comm A] at hq h₃
      dsimp only at hh
      omega
  · change R.card = 31 at h
    rw [h] at hp
    norm_num at hp
    have := ex (C \ R) sdiff_subset (by omega)
    omega

lemma weak (hc : IsCode n 14 13 C) (hn : n = 31) (hs : C.card = 94) : 210 ≤ E C := by
  obtain ⟨R,hr,hi,ha⟩ := maximal_ind C
  have cap := rank hc R hr hi
  have ht := turan ha (fun _ hx => diag hc hx) 3
  by_cases hr' : R.card ≤ 29
  · omega
  have hd : ∀ y ∈ C \ R, 1 ≤ deg R y := fun _ hy => dominated hc hr hi ha hy
  have hc' : IsCode n 14 13 (C \ R) :=
    ⟨fun y hy => hc.1 y (mem_sdiff.mp hy).1,
     fun y hy z hz => hc.2 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1⟩
  have he := card_sdiff_add_card_eq_card hr
  have ha' : alpha (C \ R) R.card := fun _ hs' => ha _ (Subset.trans hs' sdiff_subset)
  have tt := turan ha' (fun y hy => diag hc' hy) 2
  have ht2 : (C \ R).card * 2 ≤ inc (C \ R) R + (priv C R).card := by
    have HH (y) (hy : y ∈ C \ R) : 2 ≤ deg R y + if deg R y = 1 then 1 else 0 := by
      have := hd y hy
      split <;> omega
    have ht2 := sum_le_sum HH
    rw [sum_const,smul_eq_mul,sum_add_distrib, sum_boole] at ht2
    exact ht2
  have hm : (C \ R).card ≤ inc (C \ R) R := by simpa [inc] using sum_le_sum hd
  have edge_lb : E (C \ R) + 2 * inc (C \ R) R ≤ E C := by
    have ha1 : inc (C \ R) C + inc R C = E C := inc_sdiff C hr
    have hb : E (C \ R) + inc R (C \ R) = inc C (C \ R) := inc_sdiff (C \ R) hr
    have hf : inc R (C \ R) ≤ inc R C := sum_le_sum fun _ _ => sum_le_sum_of_subset sdiff_subset
    rw [inc_comm (C \ R) C] at ha1
    rw [inc_comm (C \ R) R]
    omega
  have hp := packing hc hr hi
  subst n
  have hp' := (Nat.mul_le_mul_left (priv C R).card (Nat.pow_le_pow_right (by decide : 0 < 3) (show 30 ≤ R.card by omega))).trans hp
  norm_num at hp'
  omega

lemma strong_total (hc : IsCode n 14 13 C) (hn : n = 31) (hs : C.card = 125) : 584 ≤ E C := by
  apply stage 125 584 (by decide) hc hn hs
  · decide +kernel
  intro F hF h
  have hc' : IsCode n 14 13 F := ⟨fun _ hx => hc.1 _ (hF hx), fun _ hx _ hy => hc.2 _ (hF hx) _ (hF hy)⟩
  have := weak hc' hn (by omega)
  omega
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
  p.K*m + p.v*(if n = 31 ∧ m = 125 then (584:ℤ) else 0) - 1

def val (n w m : ℕ) (p : Pair) (a : ℕ) : ℤ :=
  p.K + p.v*m*(if a%3 ≠ 0 ∧ a ≠ 13 then (1:ℤ) else 0) + lp n w a p.rs -
    if a = w then cost n w m p else 0

lemma diag (hx : X.card = w) (hy : Y.card = w) : I X Y = w ↔ X = Y := by
  constructor
  · intro e
    have h : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by change _ ≤ I X Y; omega)
    have g : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by change _ ≤ I X Y; omega)
    exact h.symm.trans g
  · rintro rfl; simp [I,hx]

lemma pair_pos (hd : d = 14) (hw : w = 13) (hc : IsCode n d w C) (hne : 0 < C.card) (p : Pair) :
    0 < ∑ X ∈ C, ∑ Y ∈ C, val n w C.card p (I X Y) := by
  have e (X) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then cost n w C.card p else 0) = cost n w C.card p := by
    calc
      _ = ∑ Y ∈ C, (if X = Y then cost n w C.card p else 0) :=
        sum_congr rfl fun Y hy => by simp only [diag (hc.1 X hx) (hc.1 Y hy)]
      _ = _ := by simp [hx]
  subst w d
  have f : (if n = 31 ∧ C.card = 125 then (584:ℤ) else 0) ≤ ∑ X ∈ C, ∑ Y ∈ C, (if I X Y%3 ≠ 0 ∧ I X Y ≠ 13 then (1:ℤ) else 0) := by
    split
    · rename_i cond
      have hf := Singletons.strong_total hc cond.1 cond.2
      unfold Singletons.E Singletons.deg Singletons.edge at hf
      unfold I
      exact_mod_cast hf
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide
  simp only [val,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [sum_congr rfl e]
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

lemma posF (hd : d = 14) (hw : w = 13) (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) :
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

lemma reject (hd : d = 14) (hw : w = 13) (s : Cert) (hc : IsCode n d w C) (hne : 0 < C.card)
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

theorem proof {n d w : ℕ} (hd : d = 14) (hw : w = 13) (u : ℕ) (s : Cert) (ck : check n d w (u+1) s) :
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

def data : Cert := ⟨⟨1012741553484930859793185688406326023260024202374394205460175474560213901639680, 7990193519682735162928473022039421528723459839131449335457087111643424358400, 4, 0, []⟩, [(0, 0, [[4862145227320600031687344128, 11834214112860859580354134016, -635109278591795517118193577492480, -7680954893013058907643398129188864, -1487222553657478151448867847012352, 188012523195605147061170733056, 0, 0, 0, 0, 0, 0, 0, -378037224417433912478331884797952], [-175913196133531077369638420480, -354990268461816488715112939520, -7598341485441300165293778250235904, 5945275949321727069189484392218624, -27234681737148969904325535637438464, -4688191867321787042477067206656, 0, 0, 0, 0, 0, 0, 0, -887709351331057365119253723742208], [-1055564328828403156873319131711012864, -1880860787050334435353183529264480256, 4358831484736974080761120497889968128, -114666327631101138860058560623017984, -1231028262589966993834873162450337792, -27431386892679584294939172119120969728, 0, 0, 0, 0, 0, 0, 0, -163897267935039452859379466333323264], [4031635141034251666051457141310488576, 38110076482250854675011719994812661760, -96526540304172952166826068613137432576, 2767240503806257257190815268220174336, 27627065217259394217859482173579460608, -19341130926323289579751339950434418688, 0, 0, 0, 0, 0, 0, 0, -2753454673713921712262855355891974144], [159086602806456924000962690190718009344, -272739598968343963962705016549728583680, -92049669558411311502584278545770479616, 3294268159555730351115845135771893760, 27008165839651918840133419235247390720, -3162638521003968635187165610012311552, 0, 0, 0, 0, 0, 0, 0, -18547718584939698779988551956604911616], [1171962607589651465487276073313332363264, 566224023121207424451751901768791883776, 244845507061490009000686179381162278912, -22744630247987509293370086941085663232, -85961685584646381186090857865383247872, -43386505921333240456838067999685476352, 0, 0, 0, 0, 0, 0, 0, 388970227145117295360075587457269104640], [2624681877842067681126789476402509905920, 1908236722053921619838789400781266092032, 1231227341409487673221969742356537147392, 435673160667500702920457738875631042560, 123314516301844287873249415816143699968, 24593541349897968131610513189550161920, 0, 0, 0, 0, 0, 0, 0, -11405506355334002121871011572903449722880]]), (0, 1, [[2726735466541862414419230720, 14916878782746050509710295040, 1280700134471971835645719977394176, -2864911783316555305849003184226304, -226181248200825560762351049768960, 298487331067716108835105013760, 1898757923472698315667293484351488], [81174597164394884858445299712, -28582329960918576113618255872, -1070480883277897463618405522210816, 5697940276775710038806064980295680, -12918890650114168750173050332250112, -2412361386490179878822476775424, 7780376305877386727140778028564480], [198942954595722755505818376595308544, 309022358240892986208301871005696000, 655955241756672095669538139121123328, -2092587429759870140071370244694736896, -3389508346862954290865195177536913408, 3794403645648110623434352014754054144, -4004165680989440083301322774798139392], [-1775486715910108956048384864769015808, -3500442934897871422191747816581234688, 8131562618651389801159240100024942592, -76120100191167735310621116261728256, -4391488715849923049740180182806822912, -11451624198596296258844291372221988864, -6120826538753832837409704083852361728], [9252263027739560141214348425312600064, 7566271297489340333258069037662863360, -15957271878239641073558206978470182912, -9075108205764476486405643662398586880, -4784905478519955864718567195862368256, -11313295251470334106816096689195057152, -3498034806420934370873253088880230400], [-28421154251931618000002889860536860672, 30253839990590229345912479439749382144, 869798158351453161845218040302534656, -294044898789123268644962614982475776, -885231191531219632522459258814464000, -3275322430818170282206102935532732416, -1135469738699891635321238579732021248], [-240856700495422739910418853174995582976, -223927909514567962470986063019209916416, -182349820349625586472072046935747330048, -83023699300273047250467949672061206528, -24643037007831454911794879034795491328, -10906244469814020508654756522115465216, -5206917264730621716982988319735414784]]), (0, 2, [[1031640645990930779851456512, 1860064242819086608827940864, -10011304371076014853255409434624, 166554347755899449050164392624128, 86714388261462782481002078928896, -6971057343709498897808228352, -275510178137945705388094512955392], [879477877290918338204008448, 1440316092942624269606584320, 23013354468386273474545518116864, 266589626787843260584807314227200, -296698403571548136506666866704384, -2070950283847596651688493056, 66942162684402876487042450063360], [-7264568024082768391997227008, -10631633546182037862132744192, -752199883416255618183283655835648, 223181919785192748031123906363392, 192464996719653517560356223844352, 76652486889923155667034570752, 222829898216799611001253729927168], [-8033728680890185584146726881591296, -13103908240328291785135637879848960, -99005046546510525633363966070620160, -112785371722204594456107477914091520, -133044186426165818058499821825687552, 401645652993166568358432392339259392, -106469395654275406048306149401296896], [127535888105973247238128228913643520, 1563554462724018833210148077545979904, -409144532671105952403746820473225216, -465851563762499195771765174615146496, -549503949446371074083385672105721856, -476679909243051055666238352032530432, -439682735866507673976770841880297472], [-3801776904556931413093019617459175424, 1139087665051234861291561076236746752, 474985759178318624350191891087622144, 540819098614217948298745258010738688, 637938242544798512561528470933340160, 576695916655105294688483552366952448, 510446282406900091110340958691000320], [-3521521077726854934130226122857644032, -4327326606878458148820313344810418176, -2570173196723903627102709333270462464, -2926534755104152069638188437065433088, -3452147284071318155168378778307002368, -3542704468245468440445819177729523712, -2762272275697914172978437419371069440]]), (0, 3, [[54275346340932239753216, -25677449259308063653888, -284311257449216140908959891456, -4020230877398323076014142390272, -267984125771408550381760806912, -1070268802293484992069632, 10758885346446618511129819742208], [-550853069821015723343872, -1346099168241443948986368, -2147563878245571671316051787776, 28137834524079748065028130996224, -2229786195760955740613167284224, 9533806627014504051900416, 10401864475932651789673631318016], [5968152859951893678391296, 19668829887398943018450944, -4755455233324925337879802019840, 4283219601137962778619067498496, 74123159902431749415897640468480, -72371113833213691955249152, 3321099843826668907410315280384], [-6117767200027584346718208, 9096439382366389404696576, 95156025561705706671942878101504, 5905657109372334844117379973120, 5545854826392702636871848558592, 250459039509287859415678976, 4859447212027957855211386568704], [439768694566588671573194361012224, 2544667104728869607984170815979520, -194326499540883901345200865280, -31715220971896470828482560000, 60601156842555746375998373888, 73312761191307306634219503262629888, -8179819574611315376682696704], [-1600273577290535263381188746674176, 304548930127166268074064373358788608, 3182533969332880837728796672, 10577761731155648881623040000, -91467513438761130298557071360, -10561215830160742738253117822861312, 1442676239936620362985373696], [-581569061136492578560045031431864320, -2931389712792205531235138154790912, -48583278231056244894750212096, -12103272163929345612897583104, 48750409384795155586699231232, 3590306428234959586159606483648512, -1308146758534922932982906880]]), (0, 4, [[-800835852565479948288, -556155230124728385536, -2242412652112789429131673600, -58442815452873497976781144064, -4444127881611617072408690688, -150448100582457901056, -1053942791691489447341639860224], [-245202125918526406656, 13973562982503637057536, -20112174445019567459328327680, -2590958413702101152523471552512, -54427662798158454031042740224, -624054422499352555552768, 143945087819035014823585775616], [13047947425679587409920, 180026263741679907373056, 221823970469052799218054332416, -137919905437426581022862999552, 6430792846651406494166138486784, 1795079380294877516398592, -19940607074231481103657467904], [91118925447739582971904, -488987170696705244921856, 11652387610990484352842967547904, -82996107809377951105941504000, -403775150221016380199657275392, -745768279279019464065024, -18487252766278160311646158848], [-1060727767449660190815758057472, 47366816365012319317895390691328, -354229423941112742706937856, 1592752777270886103194271744, 1940512741943584898047541248, -6791449218801921281278539747819520, -94804242555376515030188032], [1809222387151632937663974080512, 39081366333577090784483997235806208, 1616169174078660968588509184, 156724764417879533363920896, -1222621377184734046400282624, 272571865544718225479035521073152, -27637014356334761652256768], [-96743026030797355663985385154805760, 4372999764741546285749537603584, 763519825287854361921191936, 76551771589365620277248, 165826419612807462568067072, 15140384000835804065753355780096, 71177506200030845744447488]]), (0, 5, [[-68884314816031604736, -63765352919271800832, 1115920920487671329980416, -455510988579133782382084096, 2139417658250992304839983104, -1548279585717261172736, 192081020675444039945436528640], [55583497940923154432, 1280203217243153891328, -149491271670999910728073216, -394959898466234557678187708416, -358797269722654927315009536, 77316930913206689333248, -932631392390568047141715968], [-3219839334956097601536, 3220910124719755755520, -8349656250381427903664488448, -891114822596644727884349440, 1013763166693384780814145814528, 15143679793288162836480, -11293460475781643388036579328], [-4300875586420894334976, -23897748606102206939136, 1823476087198423451882775117824, -703398163377795696500408320, 15016075632566111147602739200, 269970115181862199492608, -179512363849187073137311744], [1023534297457900811914963845120, 5463239342458792939932927131648, -160535024719802465863598080, 212731357143121485293944832, -17271714077180799718785024, 1086332928621649072010794352246784, 9456415768748435018088448], [-1932269085656607985499119812608, 7170609043307140473926706129797120, 99491906845567865359171584, 16159372877673779190300672, -21389808857708852437581824, -36059641256382712545189050712064, 2365066505947514086096896], [-23860742038104304721677253515149312, -6316556534260714106440011218944, -59063116730125792684539904, 1138473957511453076357120, -76670193989343690933403648, 22513168895636986194614055600128, -7520591544209326208974848]]), (1, 0, [[0, 390300162720604234691863642112, 2502175911035754167466751395102720, -5605041718328663007838617187909632, -414080679716782990092259226025984, -84164253598667834097196335104, 3165689399624856137801337254445056], [0, -149356649969475658627504094052352, -26793138019491071163952088636981248, 185558229701957889744133456239001600, -495459616737340385260165359386755072, 3931100479681535503865223667777536, 284911999762277990357580373248966656], [0, 397366381572608304847595603725647872, 986181464458275339324393182168350720, -2221430796629366112721396223407292416, -3851672549059793969022487577518669824, 4211281948413550993319422976851968000, -5216404248516829689370668812925403136], [0, 1485853683544748707949201464290705408, 1880524875789799870040047967818219520, -3079229616925152929555068186494238720, -5818652723094062407936490687824920576, -17064512348924555733524387965729505280, -7700067585868057387459278516386791424], [0, -35837599955742111386677715182735589376, 33785418447704892680146818119726268416, 13112814591496104818272781712343695360, 1175162848054257344347795248694427648, -661997376665034737015656677535383552, -3329020029518732023688506494773362688], [0, -234651217100348683282784718978784690176, -211520031937656394561133375218954272768, -96178027667420335838781140091862515712, -28532773734978677239853806734194769920, -13586218441801652897916783724087738368, -6806087248230417069061681833945595904]]), (1, 1, [[0, 1048627186858599752558182400, -747789973160064285800448173015040, 632106347035308847015576572264448, 249567703402888029044495397945344, 7204672923186314257291542528, -323959809849590766582888197521408], [0, -1653093635686036282976239616, -128687228397480682672570161430528, 531919666067094625285128027373568, -873313793449633314560759094575104, 40725448274815198760181694464, 662149723798431304580573566074880], [0, -2394131267538685310101685796864, 58341309996263847469040647203192832, 47316595963351909663628219689992192, -28571232814102049948387505455759360, 791771537562195723993306581958656, -64354826212019907781816625037049856], [0, 5685408236294433555272900305485824, -181993277852774396252480180198572032, -216800293777628971653492273982734336, -258255399717910451050625086491983872, 639605135286975749393939197448945664, -201863577759238115539655699376111616], [0, -3898068988245089756322738221401243648, 783607745231096701001370180335435776, 940246296504892091276670785508343808, 1146583260100597052910570620076425216, 1326205714649144942989302025458548736, 909116644439111857908023342942650368], [0, -6077652874587952495846325978079952896, -3480347865724806756153806484435632128, -4175567064368829539435243058491293696, -5090062766146679549042211991022731264, -5680343789849365385094833071697428480, -4035055398701801081122133434485964800]]), (2, 0, [[0, 0, -18213914097106411635253333458944, -259594067773063073024951170629632, 16828948279894973079186143444992, 8164119371004585545618685952, 253368897147399292998611871203328], [0, 0, -50541354464567816145926291980288, -423681693147327683659341884293120, 746556482856931610478226175950848, -1850573168771674615318577152, -487311472981406630819610685865984], [0, 0, -3491846331173963464760873285844992, 992511867670926408816258101280768, 792436999010606095298240421298176, 251931587316254846591468306432, 713245085059044145845717086240768], [0, 0, -191878964082976502416523593210920960, -247354790227817651495547063024746496, -314190565549542550909396116890976256, 785634356328725742945488688631513088, -246382334552797265668555847476707328], [0, 0, -2880363562477139474743503820716769280, -3711747922030014311700234126116257792, -4714490660563712318600291984770859008, -4916856507740252307955815303190937600, -3696706207322497288930033136876650496]])], [], [-164200914710635788142138966652639548692219049039484212582548953830030133166080, -111098967283351910314082909758666604643058056083880885927426673548094926225408, -68590536816786462796862057002441309815454507688326115035663491376296050556928, -27156543704897147337315219724428336777974302828355386652951152985037263077376, -74178911893848724847448577384019219256915683364143681566861836663700586496, 9657717860401803470388278345921393469892270993752762401733750069236055670784, 6016294577193748518113078761425877328820453558900948724907971602429348151296, 0, 0, 0, 0, 0, 0, 0]⟩
theorem solution : CWBounds.UpperBound 31 14 13 124 := by
  apply MomentCuts.proof rfl rfl 124 data
  decide +kernel
