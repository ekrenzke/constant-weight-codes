import CWBounds
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000
-- The degree bound and its equality case.
abbrev P := Fin 29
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

theorem pair_sum {C : Fam} (h : IsCode 29 12 8 C) (x : P) :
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

theorem dot_le {C : Fam} (h : IsCode 29 12 8 C)
    (u : Word) (a : u ∈ C) (v : Word) (b : v ∈ C) : dot u v ≤ cap u v := by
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

theorem upper {C : Fam} (h : IsCode 29 12 8 C) (x : P) :
    ∑ y, pair C x y * pair C x y ≤ 2*(deg C x)^2 + 6*deg C x := by
  rw [gram, ← caps]
  exact sum_le_sum fun u hu => sum_le_sum fun v hv => dot_le h u (mem_filter.mp hu).1 v (mem_filter.mp hv).1


def loss (C : Fam) (x : P) := 8 - deg C x
def edge (C : Fam) (x y : P) := 2 - pair C x y + (if x = y then deg C x - 2 else 0)

theorem edge_sym (C : Fam) (x y : P) : edge C x y = edge C y x := by
  by_cases e : x=y
  · rw [e]
  have p : pair C x y = pair C y x := by
    simp [pair, ← star_card, star, filter_filter, and_comm]
  simp [edge,p,e,Ne.symm e]

theorem edge_diag (C : Fam) (x : P) : edge C x x = 0 := by
  simp [edge,pair_diag]

theorem edge_sum {C : Fam} (h : IsCode 29 12 8 C) (x : P) :
    ∑ y, edge C x y = 7 * loss C x := by
  unfold edge
  rw [sum_add_distrib,sum_sub_distrib,pair_sum h]
  simp [P,loss]; ring

theorem squares {C : Fam} (h : IsCode 29 12 8 C) (x : P) :
    ∑ y, (edge C x y)^2 = ∑ y, pair C x y * pair C x y - 2*(deg C x)^2 -
      6*deg C x + (loss C x)^2 + 6*loss C x := by
  have a (y : P) (_ : y ∈ univ) :
      (edge C x y)^2 = pair C x y * pair C x y - 4*pair C x y + 4 -
        if x=y then (deg C x-2)^2 else 0 := by
    unfold edge
    split
    · subst y; rw [pair_diag]; ring
    · ring
  rw [sum_congr rfl a,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,pair_sum h]
  simp [P,loss];ring

theorem sq_le {C : Fam} (h : IsCode 29 12 8 C) (x : P) :
    ∑ y, (edge C x y)^2 ≤ (loss C x)^2 + 6*loss C x := by
  rw [squares h]; linarith [upper h x]

theorem deg_bound {C : Fam} (h : IsCode 29 12 8 C) (x : P) : 0 ≤ loss C x := by
  let t := loss C x
  have a (y : P) (_ : y ∈ univ) : 14*t*edge C x y - t^2 ≤ 49*(edge C x y)^2 := by
    nlinarith [sq_nonneg (t-7*edge C x y)]
  -- Cauchy on all 29 entries.
  have s := sum_le_sum a
  rw [sum_sub_distrib,← mul_sum,edge_sum h,← mul_sum] at s
  norm_num [P,t] at s
  nlinarith [sq_le h x,sq_nonneg (loss C x)]

theorem incident {C : Fam} (h : IsCode 29 12 8 C) (x y : P) (hy : loss C y = 0) :
    edge C x y = 0 := by
  have s := sq_le h y
  rw [hy] at s
  have t := single_le_sum (f := fun i => (edge C y i)^2) (fun i _ => sq_nonneg _) (mem_univ x)
  rw [edge_sym]; nlinarith

theorem two_full {C : Fam} (h : IsCode 29 12 8 C) (hc : 26 ≤ C.card) :
    ∃ x y, x ≠ y ∧ loss C x = 0 ∧ loss C y = 0 := by
  have low : ∑ x, loss C x ≤ 24 := by
    unfold loss; rw [sum_sub_distrib,deg_sum h.1]; norm_num [P]; omega
  have oth (x : P) : ∃ y, x ≠ y ∧ loss C y = 0 := by
    by_contra! no
    have a (y : P) (_ : y ∈ univ) : 1 - (if x = y then 1 else 0) ≤ loss C y := by
      have := deg_bound h y
      split
      · omega
      next ne => have := no y ne; omega
    have b := (sum_le_sum a).trans low
    simp [sum_sub_distrib,P] at b
  obtain ⟨x,_,hx⟩ := oth 0
  obtain ⟨y,hxy,hy⟩ := oth x
  exact ⟨x,y,hxy,hx,hy⟩

theorem fullCard {C : Fam} {x : P} (hx : loss C x = 0) : (star C x).card = 8 := by
  unfold loss at hx; have := star_card C x; omega

theorem joint {C : Fam} (h : IsCode 29 12 8 C) {x : P} (hx : loss C x = 0)
    (y : P) : pair C x y = 2 + (if x=y then 6 else 0) := by
  have t := incident h y x hx
  rw [edge_sym] at t
  unfold edge at t; unfold loss at hx
  by_cases e : x=y <;> simp only [e, ↓reduceIte] at t hx ⊢ <;> linarith

theorem joint_card {C : Fam} (h : IsCode 29 12 8 C) {x : P} (hx : loss C x = 0)
    {y : P} (ne : x ≠ y) : (star (star C x) y).card = 2 := by
  have := joint h hx y
  rw [pair,← star_card,ite_eq_right ne] at this
  omega

theorem exact_full {C : Fam} (h : IsCode 29 12 8 C) {x : P} (hx : loss C x = 0)
    {u v : Word} (hu : u ∈ star C x) (hv : v ∈ C) (ne : u ≠ v) : (u ∩ v).card = 2 := by
  have same (w : Word) (_ : w ∈ star C x) : dot w v = ∑ z ∈ v, inc w z := by
    simp [dot,inc,← filter_mem_eq_inter, inter_comm w v]
  have t : ∑ w ∈ star C x, dot w v = ∑ w ∈ star C x, cap w v := by
    rw [sum_congr rfl same,sum_comm]
    change ∑ z ∈ v, pair C x z = _
    simp [joint h hx,cap,sum_add_distrib,fullCard hx,h.1 v hv]
    simp [star,hv]
  have r := eq_at (fun w hw => dot_le h w (mem_filter.mp hw).1 v hv) t hu
  simp [dot,cap,ne] at r; omega

theorem basic {C : Fam} (h : IsCode 29 12 8 C) {u v : Word}
    (hu : u ∈ C) (hv : v ∈ C) (ne : u ≠ v) : (u ∩ v).card ≤ 2 := by
  simpa [dot,cap,ne] using dot_le h u hu v hv


def D (u v : Word) := cap u v - dot u v
def E2 (C : Fam) (x y : P) := 6 * (if x=y then (1:ℤ) else 0) + 2 - pair C x y
def low (C : Fam) := univ.filter fun x => loss C x = 2
structure One (C : Fam) (x : P) : Prop where
  h : IsCode 29 12 8 C
  hc : C.card = 25
  hx : loss C x = 0
  uniq : ∀ y, y ≠ x → loss C y ≠ 0
end K8
