import Two29
import Reg29
import Gram29
open Finset CWBounds
namespace K8

-- Complete a seven-row star by adding the row of singles (including x).
-- This is a code on its own; no constraint on the remaining words is needed
-- except that exact outside words also meet the new row twice.
private theorem completeStar {C : Fam} (h : IsCode 29 12 8 C) {x : P} (hx : loss C x ≤ 1) :
    ∃ S : Fam, IsCode 29 12 8 S ∧ loss S x = 0 ∧
      ∀ u ∈ C, x ∉ u → (∀ v ∈ star C x, D v u = 0) →
        ∀ v ∈ star S x, (u ∩ v).card = 2 := by
  have old (u : Word) (xu : x ∉ u) (d : ∀ v ∈ star C x, D v u = 0)
      (v : Word) (hv : v ∈ star C x) : (u ∩ v).card = 2 := by
    have ne : v ≠ u := fun e => xu (e ▸ (mem_filter.mp hv).2)
    have t := d v hv
    simp [D,cap,ne,dot,inter_comm v u] at t
    omega
  by_cases full : loss C x = 0
  · exact ⟨C,h,full,fun u _ => old u⟩
  have one : loss C x = 1 := by have := deg_bound h x; omega
  obtain ⟨binary,exactRows⟩ := reg h one
  let b : Word := univ.filter fun y => E2 C x y = 1
  have bi (y : P) : E2 C x y = inc b y := by
    rcases binary y with t|t <;> simp [inc,b,t]
  have cb : b.card = 8 := by
    have t := E2_sum h x
    simp_rw [bi,one] at t
    simp [inc] at t
    omega
  have xb : x ∈ b := by
    simp [b,E2,pair_diag]; unfold loss at one; omega
  have meet (u : Word) (hu : u ∈ C) (d : ∀ v ∈ star C x, D v u = 0) :
      (u ∩ b).card = 2 := by
    have z (v : Word) (hv : v ∈ star C x) : D u v = 0 := by
      simpa [D,cap,dot,eq_comm,inter_comm] using d v hv
    have t := AE2 h hu x
    rw [sum_eq_zero z,one] at t
    simp_rw [bi] at t
    simp [inc] at t
    omega
  have mb (u : Word) (hu : u ∈ star C x) := meet u (mem_filter.mp hu).1 (fun v hv => exactRows v hv u hu)
  have nb : b ∉ star C x := by
    intro hb
    simpa [cb] using mb b hb
  let S := insert b (star C x)
  have wt (u : Word) (hu : u ∈ S) : u.card = 8 := by
    rcases mem_insert.mp hu with rfl|a
    · exact cb
    · exact h.1 u (mem_filter.mp a).1
  refine ⟨S,⟨wt,?_⟩,?_,?_⟩
  · intro u hu v hv ne
    have le : (u ∩ v).card ≤ 2 := by
      rcases mem_insert.mp hu with rfl|a
      · rw [inter_comm]; exact (mb v ((mem_insert.mp hv).resolve_left ne.symm)).le
      rcases mem_insert.mp hv with rfl|c
      · exact (mb u a).le
      exact basic h (mem_filter.mp a).1 (mem_filter.mp c).1 ne
    rw [card_union_of_disjoint disjoint_sdiff_sdiff,card_sdiff,card_sdiff,
      inter_comm v u,wt u hu,wt v hv]
    omega
  · have eq : star S x = S := by
      apply filter_true_of_mem
      intro u hu
      rcases mem_insert.mp hu with rfl|a
      · exact xb
      exact (mem_filter.mp a).2
    rw [loss,← star_card,eq,card_insert_of_notMem nb,Nat.cast_add,star_card]
    unfold loss at one; omega
  · intro u hu xu d v hv
    rcases mem_insert.mp (mem_filter.mp hv).1 with rfl|a
    · exact meet u hu d
    exact old u xu d v a

theorem layout24 {C : Fam} (h : IsCode 29 12 8 C) {x : P} (hx : loss C x ≤ 1) :
    ∃ f : Word → Graph, (∀ u ∈ C, x ∉ u → (∀ v ∈ star C x, D v u = 0) → good (f u)) ∧
      ∀ u ∈ C, x ∉ u → ∀ v ∈ C, x ∉ v → (f u ∩ f v).card = (u ∩ v).card := by
  obtain ⟨S,hs,full,meet⟩ := completeStar h hx
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨L⟩ := construct hs full hy.symm
  refine ⟨L.graph,?_,fun u _ xu v _ _ => L.graph_inter u v xu⟩
  intro u hu xu d i
  have row : through i = L.graph (L.row i) := by ext; simp [through,L.inc]
  rw [row,L.graph_inter u _ xu]
  exact meet u hu xu d _ (L.valid i)
end K8
#print axioms K8.layout24
