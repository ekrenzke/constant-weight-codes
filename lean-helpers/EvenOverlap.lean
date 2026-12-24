import CWBounds

open Finset CWBounds
namespace EvenOverlap
variable {n w : ℕ} {r q T : ℤ}
abbrev P (n : ℕ) := Fin n
abbrev Word (n : ℕ) := Finset (P n)
abbrev Fam (n : ℕ) := Finset (Word n)

def inc (u : Word n) (x : P n) : ℤ := if x ∈ u then 1 else 0
def dot (u v : Word n) : ℤ := (u ∩ v).card
def deg (C : Fam n) (x : P n) : ℤ := ∑ u ∈ C, inc u x
def star (C : Fam n) (x : P n) : Fam n := C.filter fun u => x ∈ u
def pair (C : Fam n) (x y : P n) := deg (star C x) y

theorem eq_at {α : Type} {S : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ S, f i ≤ g i) (e : ∑ i ∈ S, f i = ∑ i ∈ S, g i)
    {a : α} (ha : a ∈ S) : f a = g a := by
  by_contra ne
  exact (ne_of_lt (sum_lt_sum h ⟨a,ha, lt_of_le_of_ne (h a ha) ne⟩)) e

theorem star_card (C : Fam n) (x : P n) : ((star C x).card : ℤ) = deg C x := by
  simp [star, deg, inc]

theorem deg_sum {C : Fam n} (hw : ∀ u ∈ C, u.card = w) :
    ∑ x, deg C x = w * C.card := by
  unfold deg
  rw [sum_comm]
  have hu (u : Word n) (h : u ∈ C) : ∑ x, inc u x = w := by
    simp [inc]; exact_mod_cast hw u h
  rw [sum_congr rfl hu]
  simp [mul_comm]

theorem pair_diag (C : Fam n) (x : P n) : pair C x x = deg C x := by
  rw [pair, ← star_card, ← star_card]
  simp [star, filter_filter]

theorem pair_sum {C : Fam n} (h : IsCode n (2*w-4) w C) (x : P n) :
    ∑ y, pair C x y = w * deg C x := by
  rw [← star_card]; exact deg_sum (fun u hu => h.1 u (mem_filter.mp hu).1)

theorem gram (C : Fam n) (x y : P n) :
    ∑ z, pair C x z * pair C y z =
      ∑ u ∈ star C x, ∑ v ∈ star C y, dot u v := by
  have g (u v : Word n) : ∑ z, inc u z * inc v z = dot u v := by
    simp [dot, inc, ← filter_mem_eq_inter, inter_comm v u]
  simp only [pair, deg, sum_mul, mul_sum]
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro u _; rw [sum_comm]
  exact sum_congr rfl fun v _ => g v u

def cap (w : ℕ) (u v : Word n) : ℤ := 2 + if u = v then ((w : ℤ)-2) else 0

theorem dot_le {C : Fam n} (h : IsCode n (2*w-4) w C) (x : P n)
    (u : Word n) (hu : u ∈ star C x) (v : Word n) (hv : v ∈ star C x) : dot u v ≤ cap w u v := by
  have a := (mem_filter.mp hu).1
  have b := (mem_filter.mp hv).1
  by_cases huv : u = v
  · subst v; simp [dot, cap, h.1 u a]
  have d := (h.2 u a v b huv).trans (card_union_le _ _)
  rw [card_sdiff, card_sdiff, inter_comm v u] at d
  have m := card_le_card (inter_subset_left (s₁ := u) (s₂ := v))
  have := h.1 u a; have := h.1 v b
  simp [cap, huv, dot]; omega

theorem caps (w : ℕ) (C : Fam n) (x : P n) :
    ∑ u ∈ star C x, ∑ v ∈ star C x, cap w u v = 2*(deg C x)^2 + ((w : ℤ)-2)*deg C x := by
  have c (u : Word n) (hu : u ∈ star C x) : ∑ v ∈ star C x, cap w u v =
      2 * deg C x + ((w : ℤ)-2) := by
    simp [cap, sum_add_distrib, hu, star_card, mul_comm]
  rw [sum_congr rfl c, sum_const, nsmul_eq_mul, star_card]; ring

theorem upper {C : Fam n} (h : IsCode n (2*w-4) w C) (x : P n) :
    ∑ y, pair C x y * pair C x y ≤ 2*(deg C x)^2 + ((w : ℤ)-2)*deg C x := by
  rw [gram, ← caps]
  exact sum_le_sum fun u hu => sum_le_sum (dot_le h x u hu)



def loss (r : ℤ) (C : Fam n) (x : P n) := r - deg C x
def edge (q : ℤ) (C : Fam n) (x y : P n) := q - pair C x y + (if x = y then deg C x - q else 0)
def j (n w : ℕ) (q i : ℤ) :=
  i^2 + (w-2:ℤ)*i - (2*q-1)*(w-1:ℤ)*i + q*(q-1)*(n-1:ℤ)
def e (n w : ℕ) (q r : ℤ) := (w-1:ℤ)*r - q*(n-1:ℤ)
def budget (w : ℕ) (C : Fam n) (x : P n) :=
    ∑ u ∈ star C x, ∑ v ∈ star C x, (cap w u v - dot u v)

variable {C : Fam n}

theorem edge_sym (q : ℤ) (C : Fam n) (x y : P n) : edge q C x y = edge q C y x := by
  by_cases e : x=y
  · rw [e]
  have p : pair C x y = pair C y x := by
    simp [pair, ← star_card, star, filter_filter, and_comm]
  simp [edge,p,e,Ne.symm e]

theorem edge_diag (q : ℤ) (C : Fam n) (x : P n) : edge q C x x = 0 := by
  simp [edge,pair_diag]

theorem edge_sum (h : IsCode n (2*w-4) w C) (x : P n) :
    ∑ y, edge q C x y = -e n w q (deg C x) := by
  unfold edge
  rw [sum_add_distrib,sum_sub_distrib,pair_sum h]
  simp [P,e]; ring

theorem squares (h : IsCode n (2*w-4) w C) (x : P n) :
    budget w C x + (∑ y, (edge q C x y)^2) - ∑ y, edge q C x y = j n w q (deg C x) := by
  have a (y : P n) (_ : y ∈ univ) :
      (edge q C x y)^2 = pair C x y * pair C x y - 2*q*pair C x y + q^2 -
        if x=y then (deg C x-q)^2 else 0 := by
    unfold edge
    split
    · subst y; rw [pair_diag]; ring
    · ring
  rw [sum_congr rfl a,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,pair_sum h,
      edge_sum h]
  simp only [budget,sum_sub_distrib,caps,← gram]
  simp [P,j,e];ring

theorem budget_nn (h : IsCode n (2*w-4) w C) (x : P n) : 0 ≤ budget w C x := by
  exact sum_nonneg fun u hu => sum_nonneg fun v hv => sub_nonneg.mpr (dot_le h x u hu v hv)

theorem edge_sq (q : ℤ) (C : Fam n) (x y : P n) : edge q C x y ≤ (edge q C x y)^2 := by
  by_cases h : edge q C x y ≤ 0
  · exact h.trans (sq_nonneg _)
  · have : 1 ≤ edge q C x y := by omega
    nlinarith

theorem local_bound (q : ℤ) (h : IsCode n (2*w-4) w C) (x : P n) :
    budget w C x ≤ j n w q (deg C x) := by
  rw [← squares h]; linarith [sum_le_sum (s:=univ) (fun y _ => edge_sq q C x y)]

structure Scenario (C : Fam n) (w : ℕ) (r q T : ℤ) : Prop where
  code : IsCode n (2*w-4) w C
  even : (2:ℤ) ∣ w
  nn : ∀ x, 0 ≤ loss r C x
  total : ∑ x, loss r C x = T
  tight : j n w q r = 0

variable (h : Scenario C w r q T)
include h

theorem rigid (x : P n) (hx : j n w q (deg C x) = 0) :
    (∀ y, edge q C x y = 0 ∨ edge q C x y = 1) ∧ budget w C x = 0 := by
  have b := budget_nn h.code x
  have c := local_bound q h.code x
  rw [hx] at c
  have z := le_antisymm c b
  refine ⟨?_,z⟩
  intro y
  rw [← squares h.code,z,zero_add,sub_eq_zero] at hx
  have p := eq_at (fun i _ => edge_sq q C x i) hx.symm (mem_univ y)
  have : edge q C x y * (edge q C x y - 1) = 0 := by nlinarith
  simpa [sub_eq_zero] using mul_eq_zero.mp this

theorem even_dot (hb : ∀ x, budget w C x = 0)
    {u v : Word n} (hu : u ∈ C) (hv : v ∈ C) : (2:ℤ) ∣ dot u v := by
  by_cases z : (u ∩ v).Nonempty
  · rcases z with ⟨x,hx⟩
    have a : u ∈ star C x := mem_filter.mpr ⟨hu,(mem_inter.mp hx).1⟩
    have b : v ∈ star C x := mem_filter.mpr ⟨hv,(mem_inter.mp hx).2⟩
    have t := hb x
    simp only [budget,sum_sub_distrib,sub_eq_zero] at t
    have s := eq_at (fun u hu => sum_le_sum (dot_le h.code x u hu)) t.symm a
    rw [eq_at (dot_le h.code x u a) s b]; unfold cap; have := h.even; split <;> omega
  · simp [dot, not_nonempty_iff_eq_empty.mp z]

-- Regular case: the graph of high multiplicities has small degree but every
-- pair of its vertices has a common neighbor, by squaring the Gram matrix mod 2.
section Regular
variable (ht : T = 0)
include ht

theorem regular (x : P n) : deg C x = r := by
  have p := single_le_sum (f:=loss r C) (fun y _ => h.nn y) (mem_univ x)
  rw [h.total,ht] at p
  have := h.nn x; unfold loss at *; omega

def extra (q r : ℤ) (C : Fam n) (x y : P n) : ℤ :=
  pair C x y - (q-1) - if x=y then (r-q+1) else 0

theorem nonneg (x y : P n) : 0 ≤ extra q r C x y := by
  unfold extra
  by_cases p : x=y
  · subst y; rw [pair_diag,regular h ht]; simp
  have z := (rigid h x (by rw [regular h ht,h.tight])).1 y
  simp only [edge,ite_eq_right p] at z ⊢; omega

theorem rows (x : P n) : ∑ z, extra q r C x z = e n w (q-1) r := by
  unfold extra
  rw [sum_sub_distrib, sum_sub_distrib, pair_sum h.code, regular h ht]
  simp [P,e]; ring

variable (odd : (n:ℤ)*(q-1)^2 % 2 = 1)
include odd

theorem common (x y : P n) :
    (if x = y then (0:ℤ) else 1) ≤ ∑ z, extra q r C x z * extra q r C y z := by
  have nn : 0 ≤ ∑ z, extra q r C x z * extra q r C y z :=
    sum_nonneg fun z _ => mul_nonneg (nonneg h ht x z) (nonneg h ht y z)
  split
  · exact nn
  next ne =>
    have hb (z : P n) := (rigid h z (by rw [regular h ht,h.tight])).2
    have a2 : (2:ℤ) ∣ ∑ z, pair C x z * pair C y z := by
      rw [gram]
      exact dvd_sum fun u hu => dvd_sum fun v hv =>
        even_dot h hb (mem_filter.mp hu).1 (mem_filter.mp hv).1
    have a (z : P n) : pair C x z * pair C y z =
        extra q r C x z * extra q r C y z + (q-1)*extra q r C x z + (q-1)*extra q r C y z + (q-1)^2 +
        (if x=z then (r-q+1)*(pair C y z) else 0) + (if y=z then (r-q+1)*(pair C x z) else 0) := by
      unfold extra; split_ifs
      · exact (ne (by grind)).elim
      all_goals ring
    have g : ∑ z, pair C x z * pair C y z =
        (∑ z, extra q r C x z * extra q r C y z) + 2*((q-1)*e n w (q-1) r) + (n:ℤ)*(q-1)^2 +
        (r-q+1)*pair C y x + (r-q+1)*pair C x y := by
      simp only [a, sum_add_distrib, ← mul_sum, rows h ht]
      simp [P]; ring
    have sym : pair C x y = pair C y x := by
      simp [pair, ← star_card, star, filter_filter, and_comm]
    rw [g,sym] at a2
    omega

theorem regular_no (l : e n w (q-1) r ^ 2 < (n:ℤ)-1) : False := by
  let x : P n := ⟨0,by have := sq_nonneg (e n w (q-1) r); omega⟩
  have a := sum_le_sum (s := univ) (fun y _ => common h ht odd x y)
  have s : ∑ y, (if x=y then (0:ℤ) else 1) = (n:ℤ)-1 := by
    have p (y : P n) : (if x=y then (0:ℤ) else 1) = 1 - (if x=y then 1 else 0) := by split <;> norm_num
    simp [p,sum_sub_distrib,P]
  have f (z : P n) : ∑ i, extra q r C i z = e n w (q-1) r := by
    have sym (i : P n) : extra q r C i z = extra q r C z i := by
      simp [extra,pair,← star_card,star,filter_filter,and_comm,eq_comm]
    simp_rw [sym]; exact rows h ht z
  rw [s,sum_comm] at a
  simp_rw [← mul_sum,f] at a
  rw [← sum_mul,rows h ht] at a
  linarith
end Regular

omit h in
-- Row of the word Gram matrix; an odd sum requires at least one singleton.
def singles (w : ℕ) (C : Fam n) (u : Word n) := ∑ v ∈ C, dot u v * (cap w u v - dot u v)

theorem excess (u : Word n) (hu : u ∈ C) :
    0 ≤ singles w C u ∧ (2:ℤ) ∣ singles w C u - ∑ x ∈ u, deg C x := by
  have cnt : ∑ x ∈ u, deg C x = ∑ v ∈ C, dot u v := by
    unfold deg; rw [sum_comm]
    apply sum_congr rfl; intro v hv
    simp [inc,dot]
  rw [cnt]; unfold singles; rw [← sum_sub_distrib]; constructor
  · apply sum_nonneg; intro v hv
    by_cases z : (u ∩ v).Nonempty
    · rcases z with ⟨x,hx⟩
      have a : u ∈ star C x := mem_filter.mpr ⟨hu,(mem_inter.mp hx).1⟩
      have b : v ∈ star C x := mem_filter.mpr ⟨hv,(mem_inter.mp hx).2⟩
      exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (dot_le h.code x u a v b))
    · simp [dot, not_nonempty_iff_eq_empty.mp z]
  · apply dvd_sum; intro v _
    have even : (2:ℤ) ∣ cap w u v := by unfold cap; have := h.even; split <;> omega
    rcases even with ⟨a,ha⟩
    rcases (show ∃ b : ℤ, dot u v = 2*b ∨ dot u v = 2*b+1 from ⟨dot u v / 2,by omega⟩) with ⟨b,hb⟩
    rw [ha]; rcases hb with hb|hb
    · exact ⟨b*(2*a-2*b-1),by rw [hb];ring⟩
    · exact ⟨(2*b+1)*(a-b-1),by rw [hb];ring⟩

omit h in
theorem total (w : ℕ) (C : Fam n) : ∑ u ∈ C, singles w C u = ∑ x, budget w C x := by
  have a (u v : Word n) : dot u v = ∑ x, inc u x * inc v x := by
    simp [dot, inc, ← filter_mem_eq_inter, inter_comm v u]
  unfold singles
  -- Rewrite only the leading factor, then transpose.
  conv_lhs =>
    arg 2; ext u; arg 2; ext v; lhs; rw [a]
  simp only [sum_mul]
  simp_rw [show ∀ u, (∑ v ∈ C, ∑ x, inc u x * inc v x * (cap w u v - dot u v)) =
      ∑ x, ∑ v ∈ C, inc u x * inc v x * (cap w u v - dot u v) from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  simp only [budget,star,sum_filter,inc,ite_mul,one_mul,zero_mul]
  apply sum_congr rfl; intro u _
  split <;> simp


theorem single_no (ht : T = 1) (hl : j n w q (r-1) < r-1) : False := by
  have d := h.total.trans ht
  have hd (x : P n) : loss r C x ≤ 1 :=
    (single_le_sum (f := loss r C) (fun y _ => h.nn y) (mem_univ x)).trans_eq d
  have lo (u : Word n) (hu : u ∈ C) : (∑ x ∈ u, loss r C x) ≤ singles w C u := by
    have t := sum_le_sum_of_subset_of_nonneg (subset_univ u)
      (f := loss r C) (fun x _ _ => h.nn x)
    rw [d] at t
    have ⟨ne,ev⟩ := excess h u hu
    unfold loss at t ⊢
    rw [sum_sub_distrib,sum_const,h.code.1 u hu,nsmul_eq_mul] at t ⊢
    have := dvd_mul_of_dvd_left h.even r
    omega
  have lhs : r-1 ≤ ∑ u ∈ C, ∑ x ∈ u, loss r C x := by
    have f (u : Word n) : ∑ x ∈ u, loss r C x = ∑ x, inc u x * loss r C x := by
      simp [inc,ite_mul]
    simp_rw [f]
    rw [sum_comm]
    calc
      r-1 = ∑ x, (r-1) * loss r C x := by rw [← mul_sum,d]; ring
      _ ≤ _ := by
        apply sum_le_sum; intro x _; rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (by change r-1 ≤ deg C x; have := hd x; unfold loss at this; omega) (h.nn x)
  have a := lhs.trans (sum_le_sum lo)
  rw [total] at a
  have c (x : P n) (_ : x ∈ univ) : budget w C x ≤ j n w q (r-1)*loss r C x := by
    apply (local_bound q h.code x).trans
    have := hd x; have p := h.nn x
    have b : loss r C x = 0 ∨ loss r C x = 1 := by omega
    unfold loss at this p
    rcases b with b|b
    · rw [b,show deg C x = r from by unfold loss at b; omega,h.tight];simp
    · rw [b,show deg C x = r-1 from by unfold loss at b; omega];simp
  have b := a.trans (sum_le_sum c)
  rw [← mul_sum,d] at b
  omega

section Constant
variable (he : e n w q r = 0) (hr : r = q*(w-1:ℤ)-(w-2:ℤ))
include he hr

omit hr in
theorem edge_rows (x : P n) : ∑ y, edge q C x y = (w-1:ℤ)*loss r C x := by
  rw [edge_sum h.code]; unfold e at he ⊢; unfold loss; linarith

omit he in
theorem shifted (x : P n) : j n w q (deg C x) = (loss r C x)^2 - loss r C x := by
  have t := h.tight
  unfold j at t ⊢; unfold loss
  linear_combination t + 2 * (deg C x-r) * hr

theorem sq_le (x : P n) : ∑ y, (edge q C x y)^2 ≤
    (loss r C x)^2 + (w-2:ℤ)*loss r C x := by
  have t := squares (q:=q) h.code x
  rw [edge_rows h he x,shifted h hr x] at t
  linarith [budget_nn h.code x]

theorem incident (x y : P n) (hy : loss r C y = 0) : edge q C x y = 0 := by
  have s := sq_le h he hr y
  rw [hy] at s
  have t := single_le_sum (f := fun i => (edge q C y i)^2) (fun i _ => sq_nonneg _) (mem_univ x)
  rw [edge_sym]; nlinarith

variable (ht : T < 2*(w:ℤ)-1)
include ht

theorem small (x : P n) : loss r C x = 0 ∨ loss r C x = 1 := by
  have a (y : P n) (_ : y ∈ univ) :
      3*edge q C x y - 2*loss r C y + (if x=y then 2*loss r C x else 0) ≤ (edge q C x y)^2 := by
    split
    · subst y; rw [edge_diag]; nlinarith
    · by_cases hy : loss r C y = 0
      · rw [incident h he hr x y hy,hy]; norm_num
      have hf : 1 ≤ loss r C y := by have := h.nn y; omega
      by_cases z : edge q C x y ≤ 1
      · nlinarith
      · have : 2 ≤ edge q C x y := by omega
        nlinarith
  have v := (sum_le_sum a).trans (sq_le h he hr x)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,edge_rows h he,h.total] at v
  have b := (single_le_sum (f := loss r C) (fun y _ => h.nn y) (mem_univ x)).trans_eq h.total
  simp only [sum_ite_eq, mem_univ, ↓reduceIte] at v
  have := h.nn x
  by_contra! z
  have a2 : 2 ≤ loss r C x := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr a2) (sub_nonneg.mpr b),
    mul_pos (show 0 < loss r C x by omega) (show 0 < 2*(w:ℤ)-1-T by omega)]

theorem equality (x : P n) :
    (∀ y, edge q C x y = 0 ∨ edge q C x y = 1) ∧ budget w C x = 0 := by
  apply rigid h; rw [shifted h hr]; rcases small h he hr ht x with a|a <;> rw [a] <;> norm_num

def mark (r q : ℤ) (C : Fam n) (x y : P n) := loss r C y - edge q C x y - if x=y then 1 else 0

theorem marks (x : P n)
    (hx : loss r C x = 1) (y : P n) : mark r q C x y = 0 ∨ mark r q C x y = 1 := by
  unfold mark; split
  · subst y; rw [edge_diag,hx]; norm_num
  rcases small h he hr ht y with t|t
  · rw [incident h he hr x y t,t]; norm_num
  have := (equality h he hr ht x).1 y
  omega

theorem even_total (u : Word n)
    (hu : u ∈ C) (S : Fam n) (hs : S ⊆ C) : (2:ℤ) ∣ ∑ y ∈ u, deg S y := by
  unfold deg; rw [sum_comm]; apply dvd_sum
  intro v hv
  have e := even_dot h (fun x => (equality h he hr ht x).2) hu (hs hv)
  simpa [dot,inc] using e

variable (hp : (2:ℤ) ∣ r-q)
include hp

theorem even_mark
    (x : P n) (hx : loss r C x = 1) (u : Word n) (hu : u ∈ C) :
    (2:ℤ) ∣ ∑ y ∈ u, mark r q C x y := by
  have d : deg C x = r-1 := by unfold loss at hx; omega
  have a (y : P n) (_ : y ∈ u) : mark r q C x y =
      (r-q) * (if x=y then 0 else 1) - deg C y + deg (star C x) y := by
    unfold mark loss edge pair
    rw [d]; split <;> ring
  rw [sum_congr rfl a,sum_add_distrib,sum_sub_distrib,← mul_sum]
  apply dvd_add
  · exact dvd_sub (dvd_mul_of_dvd_left hp _) (even_total h he hr ht u hu C (Subset.refl _))
  · exact even_total h he hr ht u hu _ (filter_subset _ _)

variable (hpq : 0 ≤ q) (limit : (T-w-1)*q < r-1)
include hpq limit

theorem obstruction
    (x : P n) (hx : loss r C x = 1) (z : P n) (hz : mark r q C x z = 1) : False := by
  have s : ∑ y, mark r q C x y ≤ T-w := by
    unfold mark
    rw [sum_sub_distrib,sum_sub_distrib,edge_rows h he,hx]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    linarith [h.total]
  have pos (y : P n) (_ : y ∈ univ) : 0 ≤ mark r q C x y := by
    have := marks h he hr ht x hx y; omega
  have b (u : Word n) (hu : u ∈ star C z) : 2 ≤ ∑ y ∈ u, mark r q C x y := by
    have ht := even_mark h he hr ht hp x hx u (mem_filter.mp hu).1
    have a := single_le_sum (f := mark r q C x) (fun y _ => pos y (mem_univ _)) (mem_filter.mp hu).2
    omega
  have t := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,star_card] at t
  have f (u : Word n) : ∑ y ∈ u, mark r q C x y = ∑ y, inc u y * mark r q C x y := by
    simp [inc,ite_mul]
  simp_rw [f] at t
  rw [sum_comm] at t
  simp_rw [← sum_mul] at t
  have a (y : P n) (_ : y ∈ univ) : pair C z y * mark r q C x y ≤
      q * mark r q C x y + (if z=y then deg C z - q else 0) := by
    split
    · subst y; rw [pair_diag,hz]; linarith
    next ne =>
      have e := (equality h he hr ht z).1 y
      simp only [edge,ite_eq_right ne] at e
      have g : pair C z y ≤ q := by omega
      exact (mul_le_mul_of_nonneg_right g (pos y (mem_univ _))).trans_eq (add_zero _).symm
  have v := t.trans (sum_le_sum a)
  rw [sum_add_distrib,← mul_sum] at v
  simp only [sum_ite_eq, mem_univ, ↓reduceIte] at v
  have := small h he hr ht z
  unfold loss at this
  have : r-1 ≤ deg C z := by omega
  linarith [mul_le_mul_of_nonneg_left s hpq]


theorem constant_no (pos : 0 < T) (ne : T ≠ w) : False := by
  obtain ⟨x,hx⟩ : ∃ x, loss r C x = 1 := by
    by_contra! z
    have s : ∑ y, loss r C y = 0 := sum_eq_zero fun y _ => (small h he hr ht y).resolve_right (z y)
    rw [h.total] at s; omega
  have s : ∑ y, mark r q C x y = 0 := sum_eq_zero fun y _ =>
    (marks h he hr ht x hx y).resolve_right (obstruction h he hr ht hp hpq limit x hx y)
  unfold mark at s
  rw [sum_sub_distrib,sum_sub_distrib,edge_rows h he,hx,h.total] at s
  simp only [sum_ite_eq, mem_univ, ↓reduceIte] at s
  omega
end Constant

omit h

/-- Three parity obstructions to equality or near equality in rounded
second moments of column multiplicities. All arithmetic here is signed. -/
theorem bound (n w m : ℕ) (r q p T : ℤ)
    (even : (2:ℤ) ∣ w)
    (degree : 0 ≤ r ∧ j n w p (r+1) < 0)
    (total : (n:ℤ)*r-(w:ℤ)*(m+1:ℤ) = T)
    (tight : j n w q r = 0)
    (cases : (T=0 ∧ (n:ℤ)*(q-1)^2 % 2 = 1 ∧ e n w (q-1) r ^ 2 < (n:ℤ)-1) ∨
             (T=1 ∧ j n w q (r-1) < r-1) ∨
             (e n w q r = 0 ∧ r = q*(w-1:ℤ)-(w-2:ℤ) ∧ T < 2*(w:ℤ)-1 ∧
              (2:ℤ) ∣ r-q ∧ 0 ≤ q ∧ (T-w-1)*q < r-1 ∧ 0 < T ∧ T ≠ w)) :
    UpperBound n (2*w-4) w m := by
  intro D hd
  by_contra! large
  obtain ⟨C,sub,c⟩ := exists_subset_card_eq (show m+1 ≤ D.card from large)
  have code : IsCode n (2*w-4) w C :=
    ⟨fun u hu => hd.1 u (sub hu), fun u hu v hv => hd.2 u (sub hu) v (sub hv)⟩
  have nn (x : P n) : 0 ≤ loss r C x := by
    unfold loss; rw [← star_card]; apply sub_nonneg.mpr
    by_contra! ne
    have hr := degree.1
    obtain ⟨D,hd,cd⟩ := exists_subset_card_eq (show r.toNat+1 ≤ (star C x).card by omega)
    have sb : D ⊆ C := hd.trans (filter_subset _ _)
    have code' : IsCode n (2*w-4) w D :=
      ⟨fun u hu => code.1 u (sb hu), fun u hu v hv => code.2 u (sb hu) v (sb hv)⟩
    have st : star D x = D := filter_true_of_mem (fun _ hu => (mem_filter.mp (hd hu)).2)
    have b := (budget_nn code' x).trans (local_bound p code' x)
    rw [← star_card,st,cd,show ((r.toNat+1:ℕ):ℤ) = r+1 by omega] at b
    exact degree.2.not_ge b
  have ht : ∑ x, loss r C x = T := by
    unfold loss; rw [sum_sub_distrib,deg_sum code.1,c]; simpa [P] using total
  have p : Scenario C w r q T := ⟨code,even,nn,ht,tight⟩
  rcases cases with ⟨z,a,b⟩ | ⟨z,a⟩ | ⟨a,b,c,d,f,g,k,l⟩
  · exact regular_no p z a b
  · exact single_no p z a
  · exact constant_no p a b c d f g k l

theorem bound36 : UpperBound 36 12 8 65 := by
  apply bound 36 8 65 15 3 4 12 <;> decide +kernel

theorem bound37 : UpperBound 37 12 8 73 := by
  apply bound 37 8 73 16 4 4 0 <;> decide +kernel

theorem bound41 : UpperBound 41 12 8 127 := by
  apply bound 41 8 127 25 5 5 1 <;> decide +kernel

/-- An infinite family. The ordinary rounded column bound is larger by two. -/
theorem family (k : ℕ) (hk : 7 ≤ k) :
    UpperBound (4*k^2) (2*(2*k+2)-4) (2*k+2) (4*k^3+6*k-(6*k^2+8)) := by
  have kl : (7:ℤ) ≤ k := by exact_mod_cast hk
  have hm : 6*k^2+8 ≤ 4*k^3+6*k := by
    nlinarith [Nat.mul_le_mul_right (k^2) hk]
  apply bound _ _ _ ((k:ℤ)*(2*k-1)) k (k+1) (2*(k:ℤ)+14)
  · exact ⟨(k:ℤ)+1,by push_cast;ring⟩
  · unfold j; push_cast
    constructor
    · nlinarith
    · linarith
  · rw [Nat.cast_sub hm]; push_cast;ring
  · unfold j; push_cast;ring
  · right;right
    unfold e; push_cast
    refine ⟨by ring,by ring,by omega,?_,by omega,?_,by omega,by omega⟩
    · exact ⟨(k:ℤ)^2-k,by ring⟩
    · nlinarith

#print axioms family
#print axioms bound
#print axioms bound36
#print axioms bound37
#print axioms bound41
end EvenOverlap
