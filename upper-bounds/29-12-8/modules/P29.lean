import Inter29
import Split29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000
variable {C : Fam} {x : P}

private theorem budget (o : One C x) :
    16 ≤ (∑ y, corr C y y) + ∑ u ∈ C, ((u ∩ low C).card : ℤ) * ((u ∩ low C).card - (1:ℤ)) := by
  have lim : (∑ u ∈ C, ∑ v ∈ C, D u v) = 16 := by
    rw [NF.rows o.h o.hc]
    obtain ⟨hl,h,_⟩ := lows o
    have f (y : P) (_ : y ∈ univ) : deg C y * (loss C y - 1) =
        (if loss C y = 2 then 6 else 0) - (if y = x then 8 else 0) := by
      have g : deg C y = 8 - loss C y := by unfold loss; omega
      rw [g]
      by_cases e : y = x
      · subst y; norm_num [o.hx]
      rcases h y e with a|a <;> norm_num [e,a]
    rw [sum_congr rfl f,sum_sub_distrib]
    unfold low at hl
    simp [← sum_filter,hl]
  have starSum (y : P) (_ : y ∈ univ) : corr C y y =
      ∑ u ∈ C, ∑ v ∈ C, inc u y * inc v y * D u v := by
    simp [corr,star, sum_filter, inc, ite_mul]
    apply sum_congr rfl
    intro u _
    by_cases hx : y ∈ u <;> simp [hx]
  rw [← lim,sum_congr rfl starSum, sum_comm (s := univ) (t := C), ← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  rw [sum_comm (s := univ) (t := C)]
  have g (v : Word) (_ : v ∈ C) : ∑ y, inc u y * inc v y * D u v = dot u v * D u v := by
    rw [← sum_mul]
    simp [dot, inc, ← filter_mem_eq_inter, inter_comm v u]
  rw [sum_congr rfl g]
  have pos (v : Word) (hv : v ∈ C) : 0 ≤ D u v := sub_nonneg.mpr (dot_le o.h u hu v hv)
  by_cases e : ∃ v ∈ C, D u v = 2
  · obtain ⟨v,hv,d⟩ := e
    obtain ⟨k,_,row,_,_⟩ := splitLow o hu hv d
    have z : 0 ≤ ∑ w ∈ C, dot u w * D u w := sum_nonneg fun w hw =>
      mul_nonneg (by unfold dot; positivity) (pos w hw)
    rw [sum_eq_single_of_mem v hv row,d,k]
    norm_num; omega
  push Not at e
  refine le_add_of_le_of_nonneg ?_ ?_
  · apply sum_le_sum
    intro v hv
    apply le_mul_of_one_le_left (pos v hv)
    by_cases h : u = v
    · subst v; simp [dot,o.h.1 u hu]
    have t := e v hv
    simp only [D,cap,h,↓reduceIte,dot] at t
    unfold dot; omega
  · by_cases h : (u ∩ low C).card = 0
    · simp [h]
    exact mul_nonneg (by positivity) (by omega)

private theorem squeeze (o : One C x) : (∑ y ∈ low C, L C y) ≤ 16 + ∑ y, corr C y y := by
  have b := budget o
  have eql (u : Word) : ∑ y ∈ low C, inc u y = ((u ∩ low C).card : ℤ) := by
    simp [inc,← filter_mem_eq_inter, inter_comm u]
  have h (y : P) (hy : y ∈ low C) : deg C y = 6 := by
    have a := (mem_filter.mp hy).2
    unfold loss at a; omega
  have sz := (lows o).1
  have single : ∑ u ∈ C, ((u ∩ low C).card : ℤ) = 24 := by
    simp_rw [← eql]
    rw [sum_comm]
    change ∑ y ∈ low C, deg C y = _
    rw [sum_congr rfl h]; simp [sz]
  have double (y z : P) : pair C y z = ∑ u ∈ C, inc u y * inc u z := by
    simp only [pair,deg,star,sum_filter,inc,ite_mul,one_mul,zero_mul]
  have sq : (∑ y ∈ low C, ∑ z ∈ low C, pair C y z) =
      ∑ u ∈ C, ((u ∩ low C).card : ℤ) * ((u ∩ low C).card : ℤ) := by
    simp_rw [double, sum_comm (s := low C) (t := C)]
    simp_rw [← mul_sum,← sum_mul,eql]
  have line (y : P) (hy : y ∈ low C) : L C y = 14 - ∑ z ∈ low C, pair C y z := by
    simp [L,E2,sum_sub_distrib,sum_add_distrib,hy,sz]
  rw [sum_congr rfl line,sum_sub_distrib,sq,sum_const,nsmul_eq_mul,sz]
  simp only [mul_sub,mul_one,sum_sub_distrib,single] at b
  omega

private theorem cheapRow (o : One C x) {y z : P} (ne : y ≠ z) (bad : 1 < E2 C y z) :
    corr C y y + 2 ≤ loss C y * (loss C y - 1) := by
  have big : 1 < edge C y z := by simpa [edge,E2,ne] using bad
  have e : ∑ w, edge C y w + 2 ≤ ∑ w, (edge C y w)^2 := by
    rw [← add_sum_erase _ _ (mem_univ z),← add_sum_erase _ (fun w => (edge C y w)^2) (mem_univ z),add_right_comm]
    apply add_le_add
    · have h : 2 ≤ edge C y z := by omega
      nlinarith
    apply sum_le_sum
    intro w _
    rcases le_or_gt (edge C y w) 0 with a | a
    · exact a.trans (sq_nonneg _)
    · have : 1 ≤ edge C y w := a; nlinarith
  rw [edge_sum o.h, squares o.h, gram] at e
  simp only [corr,D, sum_sub_distrib, caps]
  linarith

theorem lbound (o : One C x) : ∑ y ∈ low C, L C y ≤ 20 := by
  obtain ⟨hl,h,_⟩ := lows o
  by_cases b : ∀ y ∈ low C, ∀ z ∈ low C, y ≠ z → E2 C y z ≤ 1
  · have row (y : P) (hy : y ∈ low C) : L C y ≤ 5 := by
      have eq := (mem_filter.mp hy).2
      unfold loss at eq
      have k : E2 C y y = 2 := by simp [E2,pair_diag];omega
      unfold L
      rw [← add_sum_erase _ _ hy,k]
      have d : ∑ z ∈ (low C).erase y, E2 C y z ≤ ∑ _z ∈ (low C).erase y, (1:ℤ) := by
        apply sum_le_sum; intro z hz
        exact b y hy z (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm
      simp [card_erase_of_mem hy,hl] at d
      omega
    have t := sum_le_sum row
    simpa [hl] using t
  push Not at b
  obtain ⟨y,_,z,_,ne,bad⟩ := b
  have bound : ∑ w, loss C w * (loss C w - 1) = 8 := by
    have f (w : P) (_ : w ∈ univ) : loss C w * (loss C w - 1) = if loss C w = 2 then 2 else 0 := by
      by_cases e : w = x
      · subst w; norm_num [o.hx]
      rcases h w e with a|a <;> norm_num [a]
    rw [sum_congr rfl f];unfold low at hl; simp [← sum_filter, hl]
  have t : ∑ w, (corr C w w + (if w = y then 2 else 0) + (if w = z then 2 else 0)) ≤ 8 := by
    rw [← bound]
    apply sum_le_sum; intro w _
    by_cases a : w = y
    · subst w; simpa [ne] using cheapRow o ne bad
    by_cases d : w = z
    · subst w; rw [E2_sym] at bad; simpa [a] using cheapRow o ne.symm bad
    simpa [a,d,corr] using NF.upperStar o.h w
  simp [sum_add_distrib] at t
  have := squeeze o
  omega
end K8
#print axioms K8.lbound
