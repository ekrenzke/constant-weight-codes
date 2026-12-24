import CWBounds

open Finset CWBounds
namespace Marked41
abbrev P := Fin 41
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

theorem pair_sum {C : Fam} (h : IsCode 41 12 8 C) (x : P) :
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

theorem dot_le {C : Fam} (h : IsCode 41 12 8 C) (x : P)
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

theorem upper {C : Fam} (h : IsCode 41 12 8 C) (x : P) :
    ∑ y, pair C x y * pair C x y ≤ 2*(deg C x)^2 + 6*deg C x := by
  rw [gram, ← caps]
  exact sum_le_sum fun u hu => sum_le_sum (dot_le h x u hu)

theorem deg_bound {C : Fam} (h : IsCode 41 12 8 C) (x : P) : deg C x ≤ 25 := by
  let r := deg C x
  have hi := upper h x
  have j (y : P) (_ : y ∈ univ) :
      560*r*pair C x y - 49*r^2 + (if x=y then 1089*r^2 else 0) ≤
        1600*(pair C x y * pair C x y) := by
    split
    · subst y; rw [pair_diag]; dsimp [r]; nlinarith
    · nlinarith [sq_nonneg (7*r-40*pair C x y)]
  have v := sum_le_sum j
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, pair_sum h, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at v
  norm_num [r] at v
  have rb : deg C x ≤ 26 := by
    by_contra! k
    have : 27 ≤ deg C x := by omega
    nlinarith [mul_self_nonneg (deg C x - 27)]
  by_contra! k
  have e : deg C x = 26 := by omega
  have b (y : P) (_ : y ∈ univ) :
      9*pair C x y - 20 + (if x=y then 462 else 0) ≤ pair C x y * pair C x y := by
    split
    · subst y; rw [pair_diag,e]; norm_num
    · by_cases q : 5 ≤ pair C x y
      · nlinarith
      · have : pair C x y ≤ 4 := by omega
        nlinarith
  have s := sum_le_sum b
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,pair_sum h,e] at s
  norm_num [P] at s
  rw [e] at hi
  omega

def budget (C : Fam) (x : P) :=
    (∑ u ∈ star C x, ∑ v ∈ star C x, (cap u v - dot u v))

theorem bound {C : Fam} (h : IsCode 41 12 8 C) (hc : 128 ≤ C.card) (x : P) :
    24 ≤ deg C x ∧ budget C x ≤ 8*(25 - deg C x) := by
  have hi := deg_bound h x
  have lo : 24 ≤ deg C x := by
    have a := sum_le_sum (s := univ) (fun (y : P) _ => deg_bound h y)
    have b : 25 - deg C x ≤ ∑ y, (25 - deg C y) :=
      single_le_sum (f := fun y => 25 - deg C y) (fun y _ => sub_nonneg.mpr (deg_bound h y)) (mem_univ x)
    rw [sum_sub_distrib,deg_sum h.1] at b
    norm_num [P] at b
    omega
  refine ⟨lo,?_⟩
  have b (y : P) (_ : y ∈ univ) :
      9*pair C x y - 20 + (if x=y then (deg C x)^2 - 9*deg C x + 20 else 0) ≤
        pair C x y * pair C x y := by
    split
    · subst y; rw [pair_diag]; nlinarith
    · by_cases q : 5 ≤ pair C x y
      · nlinarith
      · have : pair C x y ≤ 4 := by omega
        nlinarith
  have s := sum_le_sum b
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,pair_sum h] at s
  norm_num [P] at s
  simp only [budget, sum_sub_distrib, caps, ← gram]
  interval_cases deg C x <;> norm_num at * <;> omega

-- Row of the word Gram matrix; an odd sum requires at least one singleton.
def singles (C : Fam) (u : Word) := ∑ v ∈ C, dot u v * (cap u v - dot u v)

theorem excess {C : Fam} (h : IsCode 41 12 8 C) (u : Word) (hu : u ∈ C) :
    0 ≤ singles C u ∧ (2:ℤ) ∣ singles C u - ∑ x ∈ u, deg C x := by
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
      exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (dot_le h x u a v b))
    · simp [dot, not_nonempty_iff_eq_empty.mp z]
  · apply dvd_sum; intro v _
    have even : (2:ℤ) ∣ cap u v := by unfold cap; split <;> norm_num
    rcases even with ⟨a,ha⟩
    rcases (show ∃ b : ℤ, dot u v = 2*b ∨ dot u v = 2*b+1 from ⟨dot u v / 2,by omega⟩) with ⟨b,hb⟩
    rw [ha]; rcases hb with hb|hb
    · exact ⟨b*(2*a-2*b-1),by rw [hb];ring⟩
    · exact ⟨(2*b+1)*(a-b-1),by rw [hb];ring⟩

theorem total (C : Fam) : ∑ u ∈ C, singles C u = ∑ x, budget C x := by
  have a (u v : Word) : dot u v = ∑ x, inc u x * inc v x := by
    simp [dot, inc, ← filter_mem_eq_inter, inter_comm v u]
  unfold singles
  -- Rewrite only the leading factor, then transpose.
  conv_lhs =>
    arg 2; ext u; arg 2; ext v; lhs; rw [a]
  simp only [sum_mul]
  simp_rw [show ∀ u, (∑ v ∈ C, ∑ x, inc u x * inc v x * (cap u v - dot u v)) =
      ∑ x, ∑ v ∈ C, inc u x * inc v x * (cap u v - dot u v) from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  simp only [budget,star,sum_filter,inc,ite_mul,one_mul,zero_mul]
  apply sum_congr rfl; intro u _
  split <;> simp

end Marked41
open Marked41

theorem solution : CWBounds.UpperBound 41 12 8 127 := by
  intro C h
  by_contra! hc
  have g : 128 ≤ C.card := hc
  have d : ∑ x, (25 - deg C x) = 1 := by
    have a := sum_le_sum (s := univ) (fun (y : P) _ => deg_bound h y)
    rw [deg_sum h.1] at a
    rw [sum_sub_distrib,deg_sum h.1]
    norm_num [P] at *
    omega
  have lo (u : Word) (hu : u ∈ C) : (∑ x ∈ u, (25 - deg C x)) ≤ singles C u := by
    have t := sum_le_sum_of_subset_of_nonneg (subset_univ u)
      (f := fun x => 25 - deg C x) (fun x _ _ => sub_nonneg.mpr (deg_bound h x))
    rw [d] at t
    have ⟨ne,ev⟩ := excess h u hu
    rw [sum_sub_distrib,sum_const,h.1 u hu] at t ⊢
    norm_num at *
    omega
  have lhs : 24 ≤ ∑ u ∈ C, ∑ x ∈ u, (25 - deg C x) := by
    have q (u : Word) : ∑ x ∈ u, (25 - deg C x) = ∑ x, inc u x * (25 - deg C x) := by
      simp [inc,ite_mul]
    simp_rw [q]
    rw [sum_comm]
    calc
      24 = ∑ x, 24 * (25 - deg C x) := by rw [← mul_sum,d];norm_num
      _ ≤ _ := by
        apply sum_le_sum; intro x _; rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (bound h g x).1 (sub_nonneg.mpr (deg_bound h x))
  have a := lhs.trans (sum_le_sum lo)
  rw [total] at a
  have b := a.trans (sum_le_sum fun x _ => (bound h g x).2)
  rw [← mul_sum,d] at b
  omega

#print axioms solution
