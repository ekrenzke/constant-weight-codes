import CWBounds
/-
  Singleton intersections vs the binary rank.  All counts of edges are ordered.
-/
open CWBounds Finset
namespace Singletons

abbrev W (n : ℕ) := Finset (Fin n)
variable {n : ℕ} {C R : Finset (W n)} {x y : W n}

def edge (x y : W n) := if (x ∩ y).card = 1 then 1 else 0
def deg (C : Finset (W n)) (x : W n) := ∑ y ∈ C, edge x y
def indep (R : Finset (W n)) := ∀ x ∈ R, ∀ y ∈ R, edge x y = 0
def alpha (C : Finset (W n)) (h : ℕ) := ∀ R ⊆ C, indep R → R.card ≤ h

lemma hit (hc : IsCode n 10 7 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    (x ∩ y).card ≤ 2 := by
  have h := (hc.2 x hx y hy hne).trans (card_union_le _ _)
  have h₁ := card_sdiff_add_card_inter x y
  have h₂ := card_sdiff_add_card_inter y x
  rw [inter_comm] at h₂
  rw [hc.1 x hx] at h₁
  rw [hc.1 y hy] at h₂
  omega

lemma diag (hc : IsCode n 10 7 C) (hx : x ∈ C) : edge x x = 0 := by
  simp [edge, hc.1 x hx]

def vec (x : W n) (i : Fin n) : ZMod 2 := if i ∈ x then 1 else 0

def dot (v w : Fin n → ZMod 2) := ∑ i, v i * w i

lemma dot_vec (x y : W n) : dot (vec x) (vec y) = ((x ∩ y).card : ZMod 2) := by
  have eq : univ.filter (fun i => i ∈ x ∧ i ∈ y) = x ∩ y := by ext; simp
  rw [← eq, ← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ x <;> simp [vec, hi]

lemma off (hc : IsCode n 10 7 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    dot (vec x) (vec y) = (edge x y : ZMod 2) := by
  rw [dot_vec]
  unfold edge
  have := hit hc hx hy hne
  interval_cases (x ∩ y).card <;> decide

lemma orth (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
    (f : ↥R → ZMod 2) (z : ↥R) :
    dot (∑ y : ↥R, f y • vec y.val) (vec z.val) = f z := by
  calc
    _ = ∑ y : ↥R, f y * dot (vec y.val) (vec z.val) := by
      simp only [dot, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have e := Finset.sum_apply (M:=fun _ : Fin n => ZMod 2) i (univ : Finset ↥R) (fun y => f y • vec y.val)
      exact (congrArg (· * vec z.val i) e).trans (by rw [sum_mul]; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
    _ = _ := by
      rw [sum_eq_single_of_mem z (mem_univ _)]
      · rw [dot_vec, inter_self, hc.1 _ (hr z.property), show (↑(7:ℕ) : ZMod 2) = 1 by decide, mul_one]
      intro y _ h
      rw [off hc (hr y.property) (hr z.property) (fun he => h (Subtype.ext he)),
          hi _ y.property _ z.property, Nat.cast_zero, mul_zero]

lemma lin (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) :
    LinearIndependent (ZMod 2) (fun z : ↥R => vec z.val) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f hf z
  rw [← orth hc hr hi f z, hf]
  simp [dot]

lemma rank (hc : IsCode n 10 7 C) : alpha C n := by
  intro R hr hi
  simpa [Module.finrank_pi] using (lin hc hr hi).fintype_card_le_finrank

lemma rank' (hc : IsCode n 10 7 C) (hx : x ∈ C) (hd : deg C x ≤ 1) :
    alpha (C.erase x) (n-1) := by
  intro R hr hi
  have hs : R ⊆ C := Subset.trans hr (erase_subset _ _)
  have hrank := rank hc R hs hi
  by_contra bad
  have he : R.card = n := by omega
  have hn : Nonempty ↥R := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
    exact ⟨⟨z,hz⟩⟩
  have ht := (lin hc hs hi).span_eq_top_of_card_eq_finrank (by simp [he])
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
    (Submodule.eq_top_iff'.mp ht (vec x))
  have hne (z : ↥R) : x ≠ z.val := Ne.symm (mem_erase.mp (hr z.property)).1
  have F (z : ↥R) : f z = (edge x z.val : ZMod 2) := by
    rw [← orth hc hs hi f z, hf, off hc hx (hs z.property) (hne z)]
  by_cases H : ∃ z : ↥R, edge x z.val = 1
  · obtain ⟨z,hz⟩ := H
    rw [sum_eq_single_of_mem z (mem_univ _), F, hz, Nat.cast_one, one_smul] at hf
    · apply hne z
      ext i
      have := congrFun hf i
      by_cases hi : i ∈ x <;> by_cases hj : i ∈ z.val <;> simp [vec,hi,hj] at this ⊢
    · intro y _ hy
      have hy' : y.val ∈ C.erase z.val := mem_erase.mpr ⟨fun e => hy (Subtype.ext e),hs y.property⟩
      have heq := sum_erase_add C (edge x) (hs z.property)
      have le := single_le_sum (f := edge x) (fun _ _ => Nat.zero_le _) hy'
      unfold deg at hd
      rw [F, show edge x y.val = 0 by omega, Nat.cast_zero, zero_smul]
  · push Not at H
    have hzero : f = 0 := by
      ext z
      rw [F, show edge x z.val = 0 by specialize H z; unfold edge at H ⊢; split at H <;> simp_all]
      simp
    have hz : vec x = 0 := by simpa [hzero] using hf.symm
    have : dot (vec x) (vec x) = 0 := by simp [hz, dot]
    rw [dot_vec, inter_self, hc.1 _ hx] at this
    exact (by decide : (↑(7:ℕ) : ZMod 2) ≠ 0) this

/- A deletion argument in the singleton graph. Charge A per directed edge,
   plus 2B per vertex incident to some edge, A ≥ B. -/
def cost (A B k : ℕ) := A * k + 2 * B * min 1 k
def budget (C : Finset (W n)) (A B : ℕ) := ∑ y ∈ C, cost A B (deg C y)

variable {A B h : ℕ}

lemma drop (hx : x ∈ C) (hxx : edge x x = 0) {r : ℕ}
    (hc : ∀ y ∈ C, cost A B (deg (C.erase x) y) + r * edge x y ≤ cost A B (deg C y)) :
    budget (C.erase x) A B + r * deg C x + cost A B (deg C x) ≤ budget C A B := by
  have H := sum_le_sum (s := C.erase x) (fun y hy => hc y (erase_subset _ _ hy))
  have hs : (∑ y ∈ C.erase x, edge x y) = deg C x := by
    simpa only [hxx,add_zero,deg] using sum_erase_add C (edge x) hx
  rw [sum_add_distrib, ← mul_sum, hs] at H
  exact (Nat.add_le_add_right H _).trans_eq (sum_erase_add C (fun y => cost A B (deg C y)) hx)

lemma erase_deg (hx : x ∈ C) (y : W n) :
    deg (C.erase x) y + edge x y = deg C y := by
  rw [show edge x y = edge y x by simp only [edge, inter_comm x y]]
  exact sum_erase_add C (edge y) hx

lemma drop_many (A B : ℕ) (hx : x ∈ C) (hxx : edge x x = 0) :
    budget (C.erase x) A B + A * deg C x + cost A B (deg C x) ≤ budget C A B := by
  apply drop hx hxx
  intro y _
  have h := erase_deg hx y
  unfold cost
  rw [← h, mul_add A, add_right_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_min_left _ (Nat.le_add_right _ _))) _

lemma drop_one (A B : ℕ) (hx : x ∈ C) (hxx : edge x x = 0) (hd : ∀ y ∈ C, deg C y ≤ 1) :
    budget (C.erase x) A B + (A+2*B) * deg C x + cost A B (deg C x) ≤ budget C A B := by
  apply drop hx hxx
  intro y hy
  have h := erase_deg hx y
  specialize hd y hy
  unfold cost
  rw [min_eq_right hd, min_eq_right (show deg (C.erase x) y ≤ 1 by omega), ← h]
  exact le_of_eq (by ring)

lemma independent (h : ∀ y ∈ C, ¬ 1 ≤ deg C y) : indep C := by
  intro x hx y hy
  specialize h x hx
  unfold deg at h
  have := single_le_sum (f := edge x) (fun _ _ => Nat.zero_le _) hy
  omega

lemma graph (hc : alpha C h) (hdiag : ∀ x ∈ C, edge x x = 0) (hab : B ≤ A) :
    2*(A+2*B) * C.card ≤ 2*(A+2*B) * h + budget C A B := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    have step (x) (hx : x ∈ C) :
        2*(A+2*B) * (C.erase x).card ≤ 2*(A+2*B) * h + budget (C.erase x) A B :=
      ih _ (erase_ssubset hx) (fun R hr => hc _ (Subset.trans hr (erase_subset _ _)))
        (fun y hy => hdiag y (erase_subset _ _ hy))
    by_cases H : ∃ x ∈ C, 2 ≤ deg C x
    · obtain ⟨x,hx,hd⟩ := H
      have e := drop_many A B hx (hdiag x hx)
      unfold cost at e
      rw [min_eq_left (show 1 ≤ deg C x by omega), mul_one] at e
      have d := Nat.mul_le_mul_left A hd
      have g := step x hx
      rw [← card_erase_add_one hx, mul_add, mul_one]
      omega
    push Not at H
    by_cases H' : ∃ x ∈ C, 1 ≤ deg C x
    · obtain ⟨x,hx,hd⟩ := H'
      have e := drop_one A B hx (hdiag x hx) (fun y hy => Nat.le_of_lt_succ (H y hy))
      specialize H x hx
      unfold cost at e
      rw [show deg C x = 1 by omega, min_self, mul_one, mul_one, mul_one] at e
      have g := step x hx
      rw [← card_erase_add_one hx, mul_add, mul_one]
      omega
    exact (Nat.mul_le_mul_left _ (hc _ (Subset.refl _) (independent (fun x hx hd => H' ⟨x,hx,hd⟩)))).trans
      (Nat.le_add_right _ _)

lemma strict (hc : IsCode n 10 7 C) (hgt : n < C.card) :
    2 * C.card < 2 * n + budget C 1 0 := by
  by_cases H : ∃ x ∈ C, 1 ≤ deg C x
  · obtain ⟨x,hx,hd⟩ := H
    have e := drop_many 1 0 hx (diag hc hx)
    simp [cost] at e
    have step (h) (ha : alpha (C.erase x) h) :
        2 * (C.erase x).card ≤ 2 * h + budget (C.erase x) 1 0 :=
      graph (A:=1) (B:=0) ha (fun y hy => diag hc (erase_subset _ _ hy)) (by decide)
    have eq := card_erase_add_one hx
    by_cases hh : deg C x ≤ 1
    · have g := step _ (rank' hc hx hh)
      have hn := (hc.1 x hx).symm.trans_le (card_le_univ x)
      rw [Fintype.card_fin] at hn
      omega
    have g := step _ (fun R hr => rank hc R (Subset.trans hr (erase_subset _ _)))
    omega
  exact False.elim (hgt.not_ge (rank hc C (Subset.refl _) (independent (fun x hx hd => H ⟨x,hx,hd⟩))))

/- Split the budget over the links of the points. -/
def bit (x : W n) (i : Fin n) : ℕ := if i ∈ x then 1 else 0

def link (C : Finset (W n)) (i : Fin n) := C.filter (fun x => i ∈ x)

lemma overlaps (x y : W n) : (∑ i, bit x i * bit y i) = (x ∩ y).card := by
  have eq : univ.filter (fun i => i ∈ x ∧ i ∈ y) = x ∩ y := by ext; simp
  rw [← eq]
  conv => rhs; rw [card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ x <;> simp [bit,hi]

lemma split_deg (C : Finset (W n)) (x : W n) :
    deg C x = ∑ i, if i ∈ x then deg (link C i) x else 0 := by
  have e (i : Fin n) : (if i ∈ x then deg (link C i) x else 0) =
      ∑ y ∈ C, bit x i * bit y i * edge x y := by
    unfold deg link
    rw [sum_filter]
    by_cases hi : i ∈ x
    · simp only [hi, ite_true]
      apply sum_congr rfl
      intro y _
      by_cases hj : i ∈ y <;> simp [bit,hi,hj]
    simp [bit,hi]
  simp_rw [e]
  rw [sum_comm]
  unfold deg
  apply sum_congr rfl
  intro y _
  rw [← sum_mul, overlaps]
  by_cases h : (x ∩ y).card = 1 <;> simp [edge,h]

lemma split_cost (C : Finset (W n)) (A B : ℕ) :
    budget C A B ≤ ∑ i, budget (link C i) A B := by
  unfold budget
  simp only [link, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [split_deg]
  let g (i : Fin n) := if i ∈ x then deg (link C i) x else 0
  calc
    _ ≤ ∑ i, cost A B (g i) := by
      apply le_sum_of_subadditive_on_pred (cost A B) (fun _ => True)
        (by simp [cost]) _ (by intros; trivial) g (by intros; trivial)
      intro a b _ _
      have := Nat.mul_le_mul_left (2*B) (show min 1 (a+b) ≤ min 1 a + min 1 b by omega)
      unfold cost
      rw [mul_add A]
      rw [mul_add] at this
      omega
    _ = _ := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ x <;> simp [g, link, hi, cost]

lemma weights (hc : IsCode n 10 7 C) : (∑ i, (link C i).card) = 7 * C.card := by
  unfold link
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_boole]
  simpa using hc.1 _ hx

/- For a link F at a position i, edge count E and size m,
   ∑ column-sums² (other than i) + E = m² + 5m. -/
variable {i : Fin n} {F : Finset (W n)}

def col (F : Finset (W n)) (j : Fin n) := ∑ x ∈ F, bit x j

def E (F : Finset (W n)) := ∑ x ∈ F, deg F x

lemma rest_sum (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) :
    (∑ j ∈ univ.erase i, col F j) = 6 * F.card := by
  unfold col
  rw [sum_comm, mul_comm]
  apply sum_const_nat
  intro x hx
  obtain ⟨hx,hi⟩ := mem_filter.mp (hf hx)
  have eq := sum_erase_add univ (bit x) (mem_univ i)
  have tot : (∑ j, bit x j) = 7 := by simp [bit, hc.1 _ hx]
  rw [tot, show bit x i = 1 by simp [bit,hi]] at eq
  omega

lemma rest_pairs (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) (hx : x ∈ F) (hy : y ∈ F) :
    (∑ j ∈ univ.erase i, bit x j * bit y j) + edge x y = 1 + if x = y then 5 else 0 := by
  obtain ⟨hx,hi⟩ := mem_filter.mp (hf hx)
  obtain ⟨hy,hj⟩ := mem_filter.mp (hf hy)
  have eq := sum_erase_add univ (fun j => bit x j * bit y j) (mem_univ i)
  rw [overlaps, show bit x i * bit y i = 1 by simp [bit,hi,hj]] at eq
  by_cases h : x = y
  · subst y
    rw [inter_self,hc.1 _ hx] at eq
    rw [diag hc hx, ite_eq_left rfl]
    omega
  have hh := hit hc hx hy h
  rw [ite_eq_right h]
  unfold edge
  split <;> omega

lemma second_moment (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) :
    (∑ j ∈ univ.erase i, col F j * col F j) + E F = F.card * F.card + 5 * F.card := by
  have eq : (∑ j ∈ univ.erase i, col F j * col F j) =
      ∑ x ∈ F, ∑ y ∈ F, ∑ j ∈ univ.erase i, bit x j * bit y j := by
    simp only [col, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_comm
  rw [eq, E, ← sum_add_distrib, mul_comm 5, ← mul_add]
  apply sum_const_nat
  intro x hx
  unfold deg
  rw [← sum_add_distrib]
  refine (sum_congr rfl (fun y hy => rest_pairs hc hf hx hy)).trans ?_
  simp [sum_add_distrib, hx]

lemma convex (q z : ℕ) : (2*q+1)*z ≤ z*z+q*(q+1) := by
  rcases le_or_gt z q with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ z from h)
    nlinarith

lemma count (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) (q : ℕ) :
    E F + (2*q+1)*(6*F.card) ≤ F.card * F.card + 5 * F.card + (n-1)*(q*(q+1)) := by
  have h := sum_le_sum (s := univ.erase i) (fun j _ => convex q (col F j))
  rw [sum_add_distrib, ← mul_sum, rest_sum hc hf, sum_const, smul_eq_mul,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  have h' := second_moment hc hf
  omega

/- Tabulate a linear majorant of each link's budget. -/
def lhs (n m : ℕ) := (2*((6*m)/(n-1))+1)*(6*m)
def rhs (n m : ℕ) :=
  let q := (6*m)/(n-1)
  m*m + 5*m + (n-1)*(q*(q+1))

def cap (n m A B : ℕ) :=
  let s := rhs n m - lhs n m
  A*s + 2*B*min 1 s * m

theorem local_bound (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) (A B : ℕ) :
    budget F A B ≤ cap n F.card A B := by
  let s := rhs n F.card - lhs n F.card
  have h : E F + lhs n F.card ≤ rhs n F.card := count hc hf ((6*F.card)/(n-1))
  have hs : E F ≤ s := Nat.le_sub_of_add_le h
  have L (x) (hx : x ∈ F) : deg F x ≤ s :=
    (single_le_sum (f := deg F) (fun _ _ => Nat.zero_le _) hx).trans hs
  calc
    _ ≤ ∑ x ∈ F, (A * deg F x + 2*B*min 1 s) :=
      sum_le_sum fun x hx => Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (min_le_min_left _ (L x hx))) _
    _ = A * E F + 2*B*min 1 s * F.card := by
      rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm F.card]
      rfl
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left A hs) _

theorem envelope (hc : IsCode n 10 7 C) (M A B d e : ℕ)
    (hmax : rhs n (M+1) < lhs n (M+1))
    (hlin : ∀ m : Fin (M+1), cap n m.val A B + d * m.val ≤ e) :
    budget C A B + d * (7 * C.card) ≤ n * e := by
  have hM (j : Fin n) : (link C j).card < M+1 := by
    by_contra! bad
    obtain ⟨F,hf,hs⟩ := exists_subset_card_eq bad
    have h : E F + lhs n F.card ≤ rhs n F.card := count hc hf ((6*F.card)/(n-1))
    rw [hs] at h
    omega
  refine (Nat.add_le_add_right (split_cost C A B) _).trans ?_
  rw [← weights hc, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin n, e := by
      apply sum_le_sum
      intro j _
      exact (Nat.add_le_add_right (local_bound hc (Subset.refl (link C j)) A B) _).trans
        (hlin ⟨_,hM j⟩)
    _ = _ := by simp

end Singletons
open Singletons

theorem s25_10_7 : CWBounds.UpperBound 25 10 7 31 := by
  intro C hc
  have upper := envelope hc 9 1 0 8 72 (by decide) (by decide)
  have lower := graph (A:=1) (B:=0) (rank hc) (fun _ hx => diag hc hx) (by decide)
  omega

namespace CWJohnson
open CWBounds Finset

/-- After fixing one coordinate to a given bit, the remaining code inherits
the corresponding upper bound on its cardinality. -/
theorem slice {n d w u k : ℕ} (h : UpperBound n d w u)
    {C : Finset (Finset (Fin (n+1)))} (hc : IsCode (n+1) d (w+k) C) (p : Fin (n+1)) :
    (C.filter (fun A => (if p ∈ A then 1 else 0) = k)).card ≤ u := by
  let S := C.filter (fun A => (if p ∈ A then 1 else 0) = k)
  let f (A : Finset (Fin (n+1))) := univ.filter (fun i : Fin n => p.succAbove i ∈ A)
  have fe (A : Finset (Fin (n+1))) : (f A).map p.succAboveEmb = A.erase p := by
    ext x
    rw [mem_map, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succAbove_ne p i, (mem_filter.mp hi).2⟩
    · rintro ⟨hxp,hx⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have heq {A B} (ha : A ∈ S) (hb : B ∈ S) : p ∈ A ↔ p ∈ B := by
    have hea := (mem_filter.mp ha).2
    have heb := (mem_filter.mp hb).2
    by_cases hpa : p ∈ A <;> by_cases hpb : p ∈ B <;> simp_all only [ite_true,ite_false] <;> omega
  have inj : Set.InjOn f ↑S := by
    intro A ha B hb he
    change f A = f B at he
    have hm : A.erase p = B.erase p := by rw [← fe, ← fe, he]
    ext x
    by_cases hxp : x = p
    · simpa [hxp] using heq ha hb
    · simpa [hxp] using (show x ∈ A.erase p ↔ x ∈ B.erase p by rw [hm])
  rw [← card_image_iff.mpr inj]
  apply h
  constructor
  · intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hA,hk⟩ := mem_filter.mp ha
    have hw := hc.1 A hA
    rw [← card_map (f:=p.succAboveEmb), fe]
    by_cases hp : p ∈ A
    · rw [card_erase_of_mem hp]; simp [hp] at hk; omega
    · rw [erase_eq_of_notMem hp]; simp [hp] at hk; omega
  · intro X hx Y hy hne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    have hd := hc.2 A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 (fun h => hne (congrArg f h))
    rw [← card_map (f:=p.succAboveEmb), map_union, Finset.map_sdiff, Finset.map_sdiff, fe, fe]
    have hm : (A.erase p \ B.erase p) ∪ (B.erase p \ A.erase p) = (A \ B) ∪ (B \ A) := by
      ext x
      by_cases hx : x = p
      · simp [hx,heq ha hb]
      · simp [hx]
    rwa [hm]

theorem j1 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(w+1)) :
    UpperBound (n+1) d (w+1) v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∈ A)).card = C.card * (w+1) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∈ A)).card) u
    (fun p _ => by simpa using slice (k:=1) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

theorem j2 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(n+1-w)) :
    UpperBound (n+1) d w v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∉ A)).card = C.card * (n+1-w) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter]
    have hf : univ.filter (· ∉ A) = univ \ A := by ext; simp
    rw [hf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∉ A)).card) u
    (fun p _ => by simpa using slice (k:=0) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

end CWJohnson

theorem solution : CWBounds.UpperBound 26 10 8 100 := by
  apply CWJohnson.j1 (u:=31) _ (by decide)
  exact s25_10_7
