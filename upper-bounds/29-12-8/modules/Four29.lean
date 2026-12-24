import Gram29
import Reg29
import NoFull29
open Finset CWBounds
namespace K8
namespace Four
variable {C : Fam} {x : P}
structure Data (C : Fam) (x : P) : Prop where
  h : IsCode 29 12 8 C
  hc : C.card = 25
  hn : ∀ z, loss C z ≠ 0
  hx : loss C x = 4

theorem regular (o : Data C x) {z : P} (hz : z ≠ x) : loss C z = 1 := by
  have s (y : P) (_ : y ∈ univ) : (if y = x then (3:ℤ) else 0) ≤ loss C y - 1 := by
    by_cases a : y = x
    · simp [a,o.hx]
    · rw [ite_eq_right a]; have := o.hn y; have := deg_bound o.h y; omega
  have t := eq_at s (by rw [NF.total o.h o.hc]; simp) (mem_univ z)
  rw [ite_eq_right hz] at t; omega

-- x occurs exactly once with each other point.
theorem once (o : Data C x) {z : P} (hz : z ≠ x) : E2 C z x = 1 ∧ pair C z x = 1 := by
  have b (y : P) (_ : y ∈ univ) : E2 C x y ≤ 1 + (if y = x then (3:ℤ) else 0) := by
    by_cases a : y = x
    · have := o.hx; unfold loss at this; simp [a,E2,pair_diag]; omega
    · rw [ite_eq_right a,E2_sym]; rcases (reg o.h (regular o a)).1 x with e | e <;> omega
  have t := eq_at b (by rw [E2_sum o.h,o.hx]; norm_num [sum_add_distrib,P]) (mem_univ z)
  rw [ite_eq_right hz,E2_sym] at t
  constructor
  · omega
  · simp [E2,hz] at t; omega

theorem boundD (o : Data C x) {u v : Word} (hu : u ∈ C) (hv : v ∈ C) :
    D u v ≤ inc u x * inc v x := by
  have outside {a b : Word} (ha : a ∈ C) (hb : b ∈ C) (ax : x ∉ a) : D a b ≤ 0 := by
    have s := single_le_sum (f := D a) (fun y hy => sub_nonneg.mpr (dot_le o.h a ha y hy)) hb
    rw [NF.row o.h o.hc ha] at s
    exact s.trans (le_of_eq (sum_eq_zero fun y hy => sub_eq_zero.mpr
      (regular o (show y ≠ x from by rintro rfl; contradiction))))
  by_cases a : x ∈ u
  · by_cases b : x ∈ v
    · have := NF.meet o.h o.hc o.hn hu hv
      by_cases e : u = v
      · subst v; simp [D,cap,dot,inc,a,o.h.1 u hu]
      · simp [D,cap,e,inc,a,b]; omega
    · have d := outside hv hu b
      simpa [D,cap,dot,inter_comm v u,eq_comm (a:=v),inc,b] using d
  · simpa [inc,a] using outside hu hv a

theorem overlap (o : Data C x) {y z : P} (hy : y ≠ x) (hz : z ≠ x) (e : E2 C y z = 1) :
    7 ≤ ∑ i, E2 C y i * E2 C z i := by
  have a : ∑ u ∈ star C y, ∑ v ∈ star C z, D u v ≤ pair C y x * pair C z x := by
    unfold pair deg
    rw [sum_mul]
    simp only [mul_sum]
    exact sum_le_sum fun u hu => sum_le_sum fun v hv =>
      boundD o (mem_filter.mp hu).1 (mem_filter.mp hv).1
  rw [(once o hy).2,(once o hz).2] at a
  rw [gram2 o.h,regular o hy,regular o hz,e]
  omega

-- Among ordinary points, E2 = 1 is transitive: two sets of eight
-- overlapping the same set of eight in at least seven share at least six.
theorem trans (o : Data C x) {y z w : P} (hy : y ≠ x) (hz : z ≠ x) (hw : w ≠ x)
    (e : E2 C y z = 1) (f : E2 C y w = 1) : E2 C z w = 1 := by
  have i (t : P) (_ : t ∈ univ) :
      E2 C y t * E2 C z t + E2 C y t * E2 C w t ≤ E2 C y t + E2 C z t * E2 C w t := by
    rcases (reg o.h (regular o hy)).1 t with a | a <;>
      rcases (reg o.h (regular o hz)).1 t with b | b <;>
      rcases (reg o.h (regular o hw)).1 t with c | c <;> norm_num [a,b,c]
  have t := sum_le_sum i
  rw [sum_add_distrib,sum_add_distrib,E2_sum o.h,gram2 o.h z w,
      regular o hy,regular o hz,regular o hw] at t
  have nn : 0 ≤ ∑ u ∈ star C z, ∑ v ∈ star C w, D u v := by
    exact sum_nonneg fun u hu => sum_nonneg fun v hv => sub_nonneg.mpr
      (dot_le o.h u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
  have := overlap o hy hz e; have := overlap o hy hw f
  rcases (reg o.h (regular o hz)).1 w with g | g <;> omega

-- Every block containing x sees at most two members of each neighborhood
-- including x, by transferring to an ordinary member in the block.
theorem few (o : Data C x) {y : P} (hy : y ≠ x) (u : Word) (hu : u ∈ star C x) :
    ∑ t ∈ u, E2 C y t ≤ 2 := by
  by_cases a : ∃ z ∈ u, z ≠ x ∧ E2 C y z = 1
  · obtain ⟨z,hz,b,e⟩ := a
    have eq : ∑ t ∈ u, E2 C z t = 2 := by
      rw [ae o.h (mem_filter.mp hu).1, regular o b, sum_eq_zero]
      · norm_num
      · exact (reg o.h (regular o b)).2 u (mem_filter.mpr ⟨(mem_filter.mp hu).1,hz⟩)
    rw [← eq]
    apply sum_le_sum
    intro t _
    by_cases tx : t = x
    · rw [tx,(once o hy).1,(once o b).1]
    rcases (reg o.h (regular o hy)).1 t with g | g
    · rcases (reg o.h (regular o b)).1 t with l | l <;> omega
    · rw [g,trans o hy b tx e g]
  · push Not at a
    have s (t : P) (ht : t ∈ u) : E2 C y t = if t = x then (1:ℤ) else 0 := by
      by_cases tx : t = x
      · simp [tx,(once o hy).1]
      · rw [ite_eq_right tx]; exact ((reg o.h (regular o hy)).1 t).resolve_right (a t ht tx)
    rw [sum_congr rfl s]; simp [(mem_filter.mp hu).2]

end Four

theorem loss4 {C : Fam} (h : IsCode 29 12 8 C) (hc : C.card = 25) (hn : ∀ x, loss C x ≠ 0)
    {x : P} (hx : loss C x = 4) : False := by
  have o : Four.Data C x := ⟨h,hc,hn,hx⟩
  obtain ⟨y,hy⟩ := exists_ne x
  have s := sum_le_sum (Four.few o hy)
  have a (u : Word) (_ : u ∈ star C x) : ∑ t ∈ u, E2 C y t =
      ∑ t, E2 C y t * inc u t := by simp [inc]
  rw [sum_congr rfl a,sum_comm] at s
  have b (t : P) (_ : t ∈ univ) : ∑ u ∈ star C x, E2 C y t * inc u t =
      E2 C y t + (if t = x then (3:ℤ) else 0) := by
    rw [← mul_sum]
    change E2 C y t * pair C x t = _
    by_cases tx : t = x
    · rw [tx,pair_diag,(Four.once o hy).1]; unfold loss at hx; simp; omega
    · have e : pair C x t = pair C t x := by
        simp [pair, ← star_card, star, filter_filter, and_comm]
      rw [e,(Four.once o tx).2,ite_eq_right tx]; ring
  rw [sum_congr rfl b,sum_add_distrib,E2_sum h,Four.regular o hy,sum_const,
      nsmul_eq_mul,star_card] at s
  unfold loss at hx
  simp at s; omega
end K8
#print axioms K8.loss4
