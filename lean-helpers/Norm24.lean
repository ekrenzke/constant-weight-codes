import Pencil24
import Match24
import HH24

namespace Rook
open Finset SmallLeave
set_option maxHeartbeats 4000000
namespace Pencil24
variable {x y : Y} {f g : R → Word}

-- Common intersection of any subfamily. With at least two lines on
-- one side, the intersection collapses to their distinguished point.
def common (f : R → Word) (I : Finset R) : Word := univ.filter fun t => ∀ i ∈ I, t ∈ f i

theorem common_empty : common f ∅ = univ := by simp [common]
theorem common_one (i) : common f {i} = f i := by ext; simp [common]

theorem common_many (P : Pencil24 x y f) {I : Finset R} {i : R} (hi : i ∈ I) (ne : I ≠ {i}) :
    common f I = {x} := by
  have : ∃ j ∈ I, j ≠ i := by
    by_contra! h
    exact ne (Subset.antisymm (fun j hj => mem_singleton.mpr (h j hj)) (singleton_subset_iff.mpr hi))
  obtain ⟨j,hj,n⟩ := this
  ext t
  simp only [common,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun h => P.only j i n (h j hj) (h i hi), by rintro rfl k _; exact P.near k⟩

theorem eq_len {x' y' : Y} {f' : R → Word} (P : Pencil24 x y f) (P' : Pencil24 x' y' f') (I) :
    #(common f I) = #(common f' I) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · rw [common_empty,common_empty]
  by_cases e : I = {i}
  · rw [e,common_one,common_one,P.sz,P'.sz]
  rw [P.common_many hi e,P'.common_many hi e,card_singleton,card_singleton]

theorem eq_both {x' y' : Y} {f' g' : R → Word} (P : Pencil24 x y f) (Q : Pencil24 y x g)
    (P' : Pencil24 x' y' f') (Q' : Pencil24 y' x' g')
    (eq : ∀ i j, #(f i ∩ g j) = #(f' i ∩ g' j)) (I J : Finset R) :
    #(common f I ∩ common g J) = #(common f' I ∩ common g' J) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simpa [common_empty] using Q.eq_len Q' J
  rcases J.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · simpa [common_empty] using P.eq_len P' I
  have a : x ∉ common g J := fun h => Q.far j ((mem_filter.mp h).2 j hj)
  have a' : x' ∉ common g' J := fun h => Q'.far j ((mem_filter.mp h).2 j hj)
  by_cases e : I = {i}
  · rw [e,common_one,common_one]
    by_cases d : J = {j}
    · rw [d,common_one,common_one,eq]
    rw [Q.common_many hj d,Q'.common_many hj d]
    simp [P.far,P'.far]
  rw [P.common_many hi e,P'.common_many hi e]
  simp [a,a']

theorem eq_union (S : Finset (R ⊕ R)) :
    univ.filter (fun t => ∀ i ∈ S, t ∈ Sum.elim f g i) =
      common f (univ.filter fun i => Sum.inl i ∈ S) ∩ common g (univ.filter fun j => Sum.inr j ∈ S) := by
  ext t
  simp only [common,mem_inter,mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,
         fun ⟨a,b⟩ s => by cases s with | inl i => exact a i | inr j => exact b j⟩

theorem relabel (P : Pencil24 x y f) (p : Equiv.Perm R) : Pencil24 x y (f ∘ p) :=
  ⟨fun _ => P.sz _,fun _ => P.near _,fun _ => P.far _,fun _ _ h => P.apart _ _ (p.injective.ne h)⟩

theorem standard : ∀ k : Fin 3,
    (∀ i, #(grow k i) = 5 ∧ (21 : Y) ∈ grow k i ∧ (22 : Y) ∉ grow k i) ∧
    (∀ i, #(gcol k i) = 5 ∧ (22 : Y) ∈ gcol k i ∧ (21 : Y) ∉ gcol k i) ∧
    (∀ i j, i ≠ j → #(grow k i ∩ grow k j) ≤ 1 ∧ #(gcol k i ∩ gcol k j) ≤ 1) ∧
    (∀ i j, #(grow k i ∩ gcol k j) = if holes24 k i j then 0 else 1) := by decide +kernel
end Pencil24

open Pencil24

/-- The five lines at each of two nonadjacent full points give a 5x5
    grid with either five or six holes. Their intersections determine
    the ten lines up to a single permutation of the point set. -/
theorem lay24 {L : Code} (p : Pack24 L) : ∃ k, Rel24 L (grid24 k) := by
  obtain ⟨x,y,ne,hx,hy,h⟩ := hh24 p
  obtain ⟨f,P,hf⟩ := exists_lines p hx h
  obtain ⟨g,Q,hg⟩ := exists_lines p hy (by rw [pair_comm]; exact h)
  have sep (i j) : #(f i ∩ g j) ≤ 1 := p.sep _ (hf i) _ (hg j) (by
    intro e; exact Q.far j (e ▸ P.near i))
  let H := univ.filter (fun t : R × R => #(f t.1 ∩ g t.2) = 0)
  obtain ⟨lo,hi⟩ := P.bound Q ne sep
  obtain ⟨k,u,v,r⟩ := hole24 H lo hi (by
    intro i; obtain ⟨j,hj⟩ := P.miss Q i; exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩) (by
    intro j; obtain ⟨i,hi⟩ := Q.miss P j
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [inter_comm]; exact hi⟩⟩)
  obtain ⟨a,b,c,d⟩ := standard k
  have A : Pencil24 21 22 (grow k) :=
    ⟨fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2,fun i j n => (c i j n).1⟩
  have B : Pencil24 22 21 (gcol k) :=
    ⟨fun i => (b i).1,fun i => (b i).2.1,fun i => (b i).2.2,fun i j n => (c i j n).2⟩
  have eq (i j) : #(grow k i ∩ gcol k j) = #((f ∘ u.symm) i ∩ (g ∘ v.symm) j) := by
    have z := r (u.symm i) (v.symm j)
    simp only [H,mem_filter,mem_univ,true_and,Equiv.apply_symm_apply] at z
    rw [d,Function.comp_apply,Function.comp_apply]
    have := sep (u.symm i) (v.symm j)
    split
    · next h => exact (z.mpr h).symm
    · next h => have hn := mt z.mp h; omega
  obtain ⟨e,t⟩ := match24 (Sum.elim (grow k) (gcol k)) (Sum.elim (f ∘ u.symm) (g ∘ v.symm)) (by
    intro S; rw [eq_union,eq_union]
    exact A.eq_both B (P.relabel _) (Q.relabel _) eq _ _)
  refine ⟨k,e,?_⟩
  intro W hW
  rcases mem_union.mp hW with w|w
  · obtain ⟨i,_,rfl⟩ := mem_image.mp w
    have q : (grow k i).map e.toEmbedding = f (u.symm i) := t (.inl i)
    rw [q]; exact hf _
  · obtain ⟨j,_,rfl⟩ := mem_image.mp w
    have q : (gcol k j).map e.toEmbedding = g (v.symm j) := t (.inr j)
    rw [q]; exact hg _
end Rook
#print axioms Rook.lay24
