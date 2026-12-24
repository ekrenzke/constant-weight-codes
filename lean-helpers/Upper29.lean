import Valid29
namespace P29
open Finset
open scoped Classical

def score (v : R → K) :=
  let z := ct v 0
  let p := ct v 1
  let q := ct v 2
  z^3+p^3+q^3+6*z*p*q+9*(z^2+p^2+q^2)

lemma all_zero (v : R → K) (hz : ct v 0 = 21) : v = 0 := by
  have h : color v 0 = univ := eq_univ_of_card _ (by change ct v 0 = _; simpa [R] using hz)
  funext i
  change v i = 0
  exact mem_color.mp (by rw [h]; exact mem_univ i)

namespace Design
variable (D : Design)

lemma min_support (v : D.rel) (h : v ≠ 0) : ct v.val 0 ≤ 9 := by
  have he : ct v.val 0 ≠ 21 := fun e => h (Subtype.ext (all_zero v.val e))
  have h0 := D.valid _ v.property
  have h1 := ct_sum v.val
  unfold Valid at h0
  omega

noncomputable def big (a : K) : Finset D.rel := univ.filter (fun v => ct v.val a = 15)

lemma big_color (a : K) (ha : a ≠ 0) (v : D.rel) (hv : v ∈ D.big a) :
    (color v.val 0).card = 6 ∧ ∀ i, v.val i ≠ 0 → v.val i = a := by
  have h0 := D.valid _ v.property
  have h1 := ct_sum v.val
  have h2 : ct v.val a = 15 := (mem_filter.mp hv).2
  have hs : ct v.val 0 = 6 := by
    unfold Valid at h0
    rcases (show ∀ j : K, j ≠ 0 → j=1 ∨ j=2 by decide) a ha with rfl | rfl <;> omega
  have ht : color v.val 0 ∪ color v.val a = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint]
    · change ct v.val 0 + ct v.val a = _
      simp [hs,h2,R]
    · exact disjoint_left.mpr fun _ e f => ha ((mem_color.mp f).symm.trans (mem_color.mp e))
  refine ⟨hs,fun i hi => ?_⟩
  have h : i ∈ color v.val 0 ∪ color v.val a := by rw [ht];exact mem_univ i
  simpa [hi] using h

lemma few_big (a : K) (ha : a ≠ 0) : (D.big a).card ≤ 3 := by
  have hd : (D.big a : Set D.rel).PairwiseDisjoint (fun v => color v.val 0) := by
    intro u hu v hv huv
    obtain ⟨su,eu⟩ := D.big_color a ha u hu
    obtain ⟨sv,ev⟩ := D.big_color a ha v hv
    have he := D.min_support (u-v) (sub_ne_zero.mpr huv)
    have h : (univ \ (color u.val 0 ∪ color v.val 0)) ⊆ color (u-v).val 0 := by
      intro i hi
      simp only [mem_sdiff,mem_univ,mem_union,mem_color,not_or,true_and] at hi
      apply mem_color.mpr
      change u.val i - v.val i = 0
      rw [eu i hi.1, ev i hi.2,sub_self]
    have hh := (card_le_card h).trans he
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hh
    have hm := card_union_add_card_inter (color u.val 0) (color v.val 0)
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    change (color u.val 0 ∩ color v.val 0).card = 0
    unfold R at hh
    omega
  have h := card_le_card (subset_univ ((D.big a).biUnion fun v => color v.val 0))
  rw [card_biUnion hd,sum_congr rfl (fun v hv => (D.big_color a ha v hv).1),sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
  unfold R at h
  omega
end Design
end P29
namespace P29.Design
open Finset
open scoped Classical
variable (D : Design)

lemma score_cap (v : D.rel) : score v.val ≤ 4482 + (if v=0 then 8748 else 0) + (if v ∈ D.big 1 then 1458 else 0) + (if v ∈ D.big 2 then 1458 else 0) := by
  have h1 := ct_sum v.val
  by_cases hv : v = 0
  · subst v
    have h0 : ct ((0 : D.rel).val) 0 = 21 := by simp [ct,R]
    have hp : ct ((0 : D.rel).val) 1 = 0 := by omega
    have hq : ct ((0 : D.rel).val) 2 = 0 := by omega
    simp only [score,h0,hp,hq,ite_true]
    omega
  have hh := D.min_support v hv
  have h := D.valid _ v.property
  unfold Valid at h
  simp only [score,hv,ite_false,big,mem_filter,mem_univ,true_and]
  rcases h with e|e|e|e|e|e|e|e|e <;>
    obtain ⟨e1,e2⟩ := e <;> first | omega | (have ez : ct v.val 0 = 21-(ct v.val 1 + ct v.val 2) := (by omega); simp only [ez,e1,e2]; decide)

theorem score_upper (hn : 243 ≤ Fintype.card D.rel) :
    3 * ∑ v : D.rel, score v.val ≤ 13662 * Fintype.card D.rel := by
  have h := sum_le_sum (s := (univ : Finset D.rel)) (fun i _ => D.score_cap i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ,filter_mem_eq_inter,univ_inter,filter_eq',mem_univ,ite_true,card_singleton] at h
  have hp := D.few_big 1 (by decide)
  have hq := D.few_big 2 (by decide)
  omega
end P29.Design
