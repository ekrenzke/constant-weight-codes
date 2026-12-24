import CWBounds

open Finset CWBounds
namespace Marked36
abbrev P := Fin 36
abbrev Word := Finset P
abbrev Fam := Finset Word

def inc (u : Word) (x : P) : ℤ := if x ∈ u then 1 else 0
def dot (u v : Word) : ℤ := (u ∩ v).card
def deg (C : Fam) (x : P) : ℤ := ∑ u ∈ C, inc u x
def star (C : Fam) (x : P) : Fam := C.filter fun u => x ∈ u
def pair (C : Fam) (x y : P) := deg (star C x) y

theorem eq_at {α : Type} {S : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ S, f i ≤ g i) (e : ∑ i ∈ S, f i = ∑ i ∈ S, g i)
    {a : α} (ha : a ∈ S) : f a = g a := by
  by_contra ne
  exact (ne_of_lt (sum_lt_sum h ⟨a,ha, lt_of_le_of_ne (h a ha) ne⟩)) e

theorem star_card (C : Fam) (x : P) : ((star C x).card : ℤ) = deg C x := by
  simp [star, deg, inc]

theorem deg_sum {C : Fam} (hw : ∀ u ∈ C, u.card = 8) :
    ∑ x, deg C x = 8 * C.card := by
  unfold deg
  rw [sum_comm]
  have hu (u : Word) (h : u ∈ C) : ∑ x, inc u x = 8 := by
    simp [inc]; exact_mod_cast hw u h
  rw [sum_congr rfl hu]
  simp [mul_comm]

theorem pair_diag (C : Fam) (x : P) : pair C x x = deg C x := by
  rw [pair, ← star_card, ← star_card]
  simp [star, filter_filter]

theorem pair_sum {C : Fam} (h : IsCode 36 12 8 C) (x : P) :
    ∑ y, pair C x y = 8 * deg C x := by
  rw [← star_card]; exact deg_sum (fun u hu => h.1 u (mem_filter.mp hu).1)

theorem gram (C : Fam) (x y : P) :
    ∑ z, pair C x z * pair C y z =
      ∑ u ∈ star C x, ∑ v ∈ star C y, dot u v := by
  have g (u v : Word) : ∑ z, inc u z * inc v z = dot u v := by
    simp [dot, inc, ← filter_mem_eq_inter, inter_comm v u]
  simp only [pair, deg, sum_mul, mul_sum]
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro u _; rw [sum_comm]
  exact sum_congr rfl fun v _ => g v u

def cap (u v : Word) : ℤ := 2 + if u = v then 6 else 0

theorem dot_le {C : Fam} (h : IsCode 36 12 8 C) (x : P)
    (u : Word) (hu : u ∈ star C x) (v : Word) (hv : v ∈ star C x) : dot u v ≤ cap u v := by
  have a := (mem_filter.mp hu).1
  have b := (mem_filter.mp hv).1
  by_cases huv : u = v
  · subst v; simp [dot, cap, h.1 u a]
  have d := (h.2 u a v b huv).trans (card_union_le _ _)
  rw [card_sdiff, card_sdiff, inter_comm v u] at d
  have m := card_le_card (inter_subset_left (s₁ := u) (s₂ := v))
  have := h.1 u a; have := h.1 v b
  simp [cap, huv, dot]; omega

theorem caps (C : Fam) (x : P) :
    ∑ u ∈ star C x, ∑ v ∈ star C x, cap u v = 2*(deg C x)^2 + 6*deg C x := by
  have c (u : Word) (hu : u ∈ star C x) : ∑ v ∈ star C x, cap u v =
      2 * deg C x + 6 := by
    simp [cap, sum_add_distrib, hu, star_card, mul_comm]
  rw [sum_congr rfl c, sum_const, nsmul_eq_mul, star_card]; ring

theorem upper {C : Fam} (h : IsCode 36 12 8 C) (x : P) :
    ∑ y, pair C x y * pair C x y ≤ 2*(deg C x)^2 + 6*deg C x := by
  rw [gram, ← caps]
  exact sum_le_sum fun u hu => sum_le_sum (dot_le h x u hu)


def loss (C : Fam) (x : P) := 15 - deg C x
def edge (C : Fam) (x y : P) := 3 - pair C x y + (if x = y then deg C x - 3 else 0)

theorem edge_sym (C : Fam) (x y : P) : edge C x y = edge C y x := by
  by_cases e : x=y
  · rw [e]
  have p : pair C x y = pair C y x := by
    simp [pair, ← star_card, star, filter_filter, and_comm]
  simp [edge,p,e,Ne.symm e]

theorem edge_diag (C : Fam) (x : P) : edge C x x = 0 := by
  simp [edge,pair_diag]

theorem edge_sum {C : Fam} (h : IsCode 36 12 8 C) (x : P) :
    ∑ y, edge C x y = 7 * loss C x := by
  unfold edge
  rw [sum_add_distrib,sum_sub_distrib,pair_sum h]
  simp [P,loss]; ring

theorem squares {C : Fam} (h : IsCode 36 12 8 C) (x : P) :
    ∑ y, (edge C x y)^2 = ∑ y, pair C x y * pair C x y - 2*(deg C x)^2 -
      6*deg C x + (loss C x)^2 + 6*loss C x := by
  have a (y : P) (_ : y ∈ univ) :
      (edge C x y)^2 = pair C x y * pair C x y - 6*pair C x y + 9 -
        if x=y then (deg C x-3)^2 else 0 := by
    unfold edge
    split
    · subst y; rw [pair_diag]; ring
    · ring
  rw [sum_congr rfl a,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,pair_sum h]
  simp [P,loss];ring

theorem sq_le {C : Fam} (h : IsCode 36 12 8 C) (x : P) :
    ∑ y, (edge C x y)^2 ≤ (loss C x)^2 + 6*loss C x := by
  rw [squares h]; linarith [upper h x]

theorem deg_bound {C : Fam} (h : IsCode 36 12 8 C) (x : P) : 0 ≤ loss C x := by
  let t := loss C x
  have a (y : P) (_ : y ∈ univ) : 14*t*edge C x y - t^2 ≤ 49*(edge C x y)^2 := by
    nlinarith [sq_nonneg (t-7*edge C x y)]
  -- Cauchy on all 36 entries.
  have s := sum_le_sum a
  rw [sum_sub_distrib,← mul_sum,edge_sum h,← mul_sum] at s
  norm_num [P,t] at s
  nlinarith [sq_le h x,sq_nonneg (loss C x)]

theorem incident {C : Fam} (h : IsCode 36 12 8 C) (x y : P) (hy : loss C y = 0) :
    edge C x y = 0 := by
  have s := sq_le h y
  rw [hy] at s
  have t := single_le_sum (f := fun i => (edge C y i)^2) (fun i _ => sq_nonneg _) (mem_univ x)
  rw [edge_sym]; nlinarith

theorem losses {C : Fam} (h : IsCode 36 12 8 C) (hc : 66 ≤ C.card) :
    ∑ x, loss C x ≤ 12 := by
  unfold loss; rw [sum_sub_distrib,deg_sum h.1]; norm_num [P]; omega

theorem small {C : Fam} (h : IsCode 36 12 8 C) (hc : 66 ≤ C.card) (x : P) :
    loss C x = 0 ∨ loss C x = 1 := by
  have a (y : P) (_ : y ∈ univ) :
      3*edge C x y - 2*loss C y + (if x=y then 2*loss C x else 0) ≤ (edge C x y)^2 := by
    split
    · subst y; rw [edge_diag]; nlinarith
    · by_cases hy : loss C y = 0
      · rw [incident h x y hy,hy]; norm_num
      have hf : 1 ≤ loss C y := by have := deg_bound h y; omega
      by_cases e : edge C x y ≤ 1
      · nlinarith
      · have : 2 ≤ edge C x y := by omega
        nlinarith
  have v := (sum_le_sum a).trans (sq_le h x)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,edge_sum h] at v
  have s := losses h hc
  have b := (single_le_sum (f := loss C) (fun y _ => deg_bound h y) (mem_univ x)).trans s
  simp only [sum_ite_eq, mem_univ, ↓reduceIte] at v
  have := deg_bound h x
  by_contra! e
  have : 2 ≤ loss C x := by omega
  nlinarith

theorem equality {C : Fam} (h : IsCode 36 12 8 C) (hc : 66 ≤ C.card) (x : P) :
    (∀ y, edge C x y = 0 ∨ edge C x y = 1) ∧
    ∑ y, pair C x y * pair C x y = 2*(deg C x)^2 + 6*deg C x := by
  have a (y : P) (_ : y ∈ univ) : edge C x y ≤ (edge C x y)^2 := by
    by_cases e : edge C x y ≤ 0
    · exact e.trans (sq_nonneg _)
    · have : 1 ≤ edge C x y := by omega
      nlinarith
  have e : ∑ y, edge C x y = ∑ y, (edge C x y)^2 := by
    apply le_antisymm (sum_le_sum a)
    rw [edge_sum h]
    exact (sq_le h x).trans (by rcases small h hc x with t|t <;> rw [t] <;> norm_num)
  constructor
  · intro y
    have v := eq_at a e (mem_univ y)
    have : edge C x y * (edge C x y - 1) = 0 := by nlinarith
    simpa [sub_eq_zero] using mul_eq_zero.mp this
  · rw [edge_sum h,squares h] at e
    rcases small h hc x with t|t <;> rw [t] at e <;> linarith
theorem even_dot {C : Fam} (h : IsCode 36 12 8 C) (hc : 66 ≤ C.card)
    {u v : Word} (hu : u ∈ C) (hv : v ∈ C) : (2:ℤ) ∣ dot u v := by
  by_cases z : (u ∩ v).Nonempty
  · rcases z with ⟨x,hx⟩
    have a : u ∈ star C x := mem_filter.mpr ⟨hu,(mem_inter.mp hx).1⟩
    have b : v ∈ star C x := mem_filter.mpr ⟨hv,(mem_inter.mp hx).2⟩
    have t := (equality h hc x).2
    rw [gram, ← caps] at t
    have s := eq_at (fun w hw => sum_le_sum (dot_le h x w hw)) t a
    rw [eq_at (dot_le h x u a) s b]; unfold cap; split <;> norm_num
  · simp [dot, not_nonempty_iff_eq_empty.mp z]


def mark (C : Fam) (x y : P) := loss C y - edge C x y - if x=y then 1 else 0

theorem marks {C : Fam} (h : IsCode 36 12 8 C) (hc : 66 ≤ C.card) (x : P)
    (hx : loss C x = 1) (y : P) : mark C x y = 0 ∨ mark C x y = 1 := by
  unfold mark; split
  · subst y; rw [edge_diag,hx]; norm_num
  rcases small h hc y with t|t
  · rw [incident h x y t,t]; norm_num
  have := (equality h hc x).1 y
  omega

theorem even_total {C : Fam} (h : IsCode 36 12 8 C) (hc : 66 ≤ C.card) (u : Word)
    (hu : u ∈ C) (S : Fam) (hs : S ⊆ C) : (2:ℤ) ∣ ∑ y ∈ u, deg S y := by
  unfold deg; rw [sum_comm]; apply dvd_sum
  intro v hv
  have e := even_dot h hc hu (hs hv)
  simpa [dot,inc] using e

theorem even_mark {C : Fam} (h : IsCode 36 12 8 C) (hc : 66 ≤ C.card)
    (x : P) (hx : loss C x = 1) (u : Word) (hu : u ∈ C) :
    (2:ℤ) ∣ ∑ y ∈ u, mark C x y := by
  have d : deg C x = 14 := by unfold loss at hx; omega
  have a (y : P) (_ : y ∈ u) : mark C x y =
      12 * (if x=y then 0 else 1) - deg C y + deg (star C x) y := by
    unfold mark loss edge pair
    rw [d]; split <;> ring
  rw [sum_congr rfl a,sum_add_distrib,sum_sub_distrib,← mul_sum]
  apply dvd_add
  · exact dvd_sub (dvd_mul_of_dvd_left (by norm_num) _) (even_total h hc u hu C (Subset.refl _))
  · exact even_total h hc u hu _ (filter_subset _ _)

theorem obstruction {C : Fam} (h : IsCode 36 12 8 C) (hc : 66 ≤ C.card)
    (x : P) (hx : loss C x = 1) (z : P) (hz : mark C x z = 1) : False := by
  have s : ∑ y, mark C x y ≤ 4 := by
    unfold mark
    rw [sum_sub_distrib,sum_sub_distrib,edge_sum h,hx]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    linarith [losses h hc]
  have pos (y : P) (_ : y ∈ univ) : 0 ≤ mark C x y := by
    have := marks h hc x hx y; omega
  have b (u : Word) (hu : u ∈ star C z) : 2 ≤ ∑ y ∈ u, mark C x y := by
    have ht := even_mark h hc x hx u (mem_filter.mp hu).1
    have a := single_le_sum (f := mark C x) (fun y _ => pos y (mem_univ _)) (mem_filter.mp hu).2
    omega
  have t := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,star_card] at t
  have q (u : Word) : ∑ y ∈ u, mark C x y = ∑ y, inc u y * mark C x y := by
    simp [inc,ite_mul]
  simp_rw [q] at t
  rw [sum_comm] at t
  simp_rw [← sum_mul] at t
  have a (y : P) (_ : y ∈ univ) : pair C z y * mark C x y ≤
      3 * mark C x y + (if z=y then deg C z - 3 else 0) := by
    split
    · subst y; rw [pair_diag,hz]; linarith
    next ne =>
      have e := (equality h hc z).1 y
      simp only [edge,ite_eq_right ne] at e
      have g : pair C z y ≤ 3 := by omega
      exact (mul_le_mul_of_nonneg_right g (pos y (mem_univ _))).trans_eq (add_zero _).symm
  have v := t.trans (sum_le_sum a)
  rw [sum_add_distrib,← mul_sum] at v
  simp only [sum_ite_eq, mem_univ, ↓reduceIte] at v
  have := small h hc z
  unfold loss at this
  omega

end Marked36
open Marked36

theorem solution : CWBounds.UpperBound 36 12 8 65 := by
  intro C h
  by_contra! hc
  have g : 66 ≤ C.card := hc
  have t : ∑ y, loss C y = 540 - 8*C.card := by
    unfold loss; rw [sum_sub_distrib,deg_sum h.1]; norm_num [P]
  obtain ⟨x,hx⟩ : ∃ x, loss C x = 1 := by
    by_contra! ne
    have s : ∑ y, loss C y = 0 := sum_eq_zero fun y _ => (small h g y).resolve_right (ne y)
    omega
  have s : ∑ y, mark C x y = 0 := sum_eq_zero fun y _ =>
    (marks h g x hx y).resolve_right (obstruction h g x hx y)
  unfold mark at s
  rw [sum_sub_distrib,sum_sub_distrib,edge_sum h,hx,t] at s
  simp only [sum_ite_eq, mem_univ, ↓reduceIte] at s
  omega

#print axioms solution
