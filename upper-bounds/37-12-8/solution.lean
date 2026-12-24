import CWBounds

open Finset CWBounds
namespace Marked37
abbrev P := Fin 37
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

theorem pair_sum {C : Fam} (h : IsCode 37 12 8 C) (x : P) :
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

theorem dot_le {C : Fam} (h : IsCode 37 12 8 C) (x : P)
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

theorem upper {C : Fam} (h : IsCode 37 12 8 C) (x : P) :
    ∑ y, pair C x y * pair C x y ≤ 2*(deg C x)^2 + 6*deg C x := by
  rw [gram, ← caps]
  exact sum_le_sum fun u hu => sum_le_sum (dot_le h x u hu)

theorem deg_bound {C : Fam} (h : IsCode 37 12 8 C) (x : P) : deg C x ≤ 16 := by
  let r := deg C x
  have hi := upper h x
  have j (y : P) (_ : y ∈ univ) :
      504*r*pair C x y - 49*r^2 + (if x=y then 841*r^2 else 0) ≤
        1296*(pair C x y * pair C x y) := by
    split
    · subst y; rw [pair_diag]; dsimp [r]; nlinarith
    · nlinarith [sq_nonneg (7*r-36*pair C x y)]
  have v := sum_le_sum j
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, pair_sum h, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at v
  norm_num [r] at v
  by_contra! k
  have : 17 ≤ deg C x := by omega
  nlinarith [mul_self_nonneg (deg C x - 17)]

theorem regular {C : Fam} (h : IsCode 37 12 8 C) (hc : 74 ≤ C.card) (x : P) :
    deg C x = 16 := by
  have b (y : P) (_ : y ∈ univ) := deg_bound h y
  apply eq_at b _ (mem_univ x)
  have := sum_le_sum b
  rw [deg_sum h.1] at *
  norm_num [P] at *
  omega

def extra (C : Fam) (x y : P) : ℤ := pair C x y - 3 - if x = y then 13 else 0

theorem tight {C : Fam} (h : IsCode 37 12 8 C) (hc : 74 ≤ C.card) (x : P) :
    (∀ y, 0 ≤ extra C x y) ∧
    (∑ y, pair C x y * pair C x y = 2*(deg C x)^2 + 6*deg C x) := by
  have b (y : P) (_ : y ∈ univ) :
      7*pair C x y - 12 + (if x=y then 156 else 0) ≤ pair C x y * pair C x y := by
    split
    · subst y; rw [pair_diag, regular h hc]; norm_num
    · by_cases q : 4 ≤ pair C x y
      · nlinarith
      · have : pair C x y ≤ 3 := by omega
        nlinarith
  have s : ∑ y, (7*pair C x y - 12 + (if x=y then 156 else 0)) =
      2*(deg C x)^2 + 6*deg C x := by
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,pair_sum h, regular h hc]
    norm_num [P]
  have e := le_antisymm (sum_le_sum b) ((upper h x).trans_eq s.symm)
  refine ⟨?_,e.symm.trans s⟩
  intro y
  have q := eq_at b e (mem_univ y)
  unfold extra
  by_cases p : x=y
  · subst y; simp [pair_diag,regular h hc]
  rw [ite_eq_right p] at *
  nlinarith [mul_self_nonneg (pair C x y - 3)]

theorem even_dot {C : Fam} (h : IsCode 37 12 8 C) (hc : 74 ≤ C.card)
    {u v : Word} (hu : u ∈ C) (hv : v ∈ C) : (2:ℤ) ∣ dot u v := by
  by_cases z : (u ∩ v).Nonempty
  · rcases z with ⟨x,hx⟩
    have a : u ∈ star C x := mem_filter.mpr ⟨hu,(mem_inter.mp hx).1⟩
    have b : v ∈ star C x := mem_filter.mpr ⟨hv,(mem_inter.mp hx).2⟩
    have t := (tight h hc x).2
    rw [gram, ← caps] at t
    have s := eq_at (fun w hw => sum_le_sum (dot_le h x w hw)) t a
    rw [eq_at (dot_le h x u a) s b]; unfold cap; split <;> norm_num
  · simp [dot, not_nonempty_iff_eq_empty.mp z]

theorem rows {C : Fam} (h : IsCode 37 12 8 C) (hc : 74 ≤ C.card) (x : P) :
    ∑ z, extra C x z = 4 := by
  unfold extra
  rw [sum_sub_distrib, sum_sub_distrib, pair_sum h, regular h hc]
  norm_num [P]

theorem common {C : Fam} (h : IsCode 37 12 8 C) (hc : 74 ≤ C.card) (x y : P) :
    (if x = y then (0:ℤ) else 1) ≤ ∑ z, extra C x z * extra C y z := by
  have nn : 0 ≤ ∑ z, extra C x z * extra C y z :=
    sum_nonneg fun z _ => mul_nonneg ((tight h hc x).1 z) ((tight h hc y).1 z)
  split
  · exact nn
  next ne =>
    have e : (2:ℤ) ∣ ∑ z, pair C x z * pair C y z := by
      rw [gram]
      exact dvd_sum fun u hu => dvd_sum fun v hv =>
        even_dot h hc (mem_filter.mp hu).1 (mem_filter.mp hv).1
    have a (z : P) : pair C x z * pair C y z =
        extra C x z * extra C y z + 3*extra C x z + 3*extra C y z + 9 +
        (if x=z then 13*(pair C y z) else 0) + (if y=z then 13*(pair C x z) else 0) := by
      unfold extra; split_ifs
      · exact (ne (by grind)).elim
      all_goals ring
    have g : ∑ z, pair C x z * pair C y z =
        (∑ z, extra C x z * extra C y z) + 357 + 13*pair C y x + 13*pair C x y := by
      simp only [a, sum_add_distrib, ← mul_sum, rows h hc]
      norm_num [P]; ring
    have sym : pair C x y = pair C y x := by
      simp [pair, ← star_card, star, filter_filter, and_comm]
    rw [g,sym] at e
    omega

end Marked37
open Marked37

theorem solution : CWBounds.UpperBound 37 12 8 73 := by
  intro C h
  by_contra! hc
  have g : 74 ≤ C.card := hc
  let x : P := 0
  have a := sum_le_sum (s := univ) (fun y _ => common h g x y)
  have l : ∑ y, (if x=y then (0:ℤ) else 1) = 36 := by
    have p (y : P) : (if x=y then (0:ℤ) else 1) = 1 - (if x=y then 1 else 0) := by split <;> norm_num
    simp [p,sum_sub_distrib,P]
  have q (z : P) : ∑ i, extra C i z = 4 := by
    have sym (i : P) : extra C i z = extra C z i := by
      simp [extra,pair,← star_card,Marked37.star,filter_filter,and_comm,eq_comm]
    simp_rw [sym]; exact rows h g z
  rw [l,sum_comm] at a
  simp_rw [← mul_sum,q] at a
  rw [← sum_mul,rows h g] at a
  norm_num at a

#print axioms solution
