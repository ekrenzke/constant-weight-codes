import Arc85
import Lay24

namespace Rook
open Finset SmallLeave

private def back85 (e : Equiv.Perm Y) : Word ↪ Word :=
  ⟨map e.symm.toEmbedding, map_injective _⟩

private lemma back85_deg (e : Equiv.Perm Y) (L : Code) (T : Word) :
    deg (L.map (back85 e)) T = deg L (T.map e.toEmbedding) := by
  unfold deg
  rw [filter_map,card_map]
  congr 1
  apply filter_congr
  intro A _
  change T ⊆ A.map e.symm.toEmbedding ↔ _
  rw [← map_subset_map (f := e.toEmbedding),map_map]
  have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl Y := by
    ext; simp
  simp [he]

theorem reindex85 {L C M : Code} (p : Pack24 L) (a : Arc85 L C) (h : Rel24 L M) :
    ∃ L1 C1 : Code, Pack24 L1 ∧ Arc85 L1 C1 ∧ M ⊆ L1 := by
  obtain ⟨e,h⟩ := h
  refine ⟨L.map (back85 e), C.map (back85 e), ?_, ?_, ?_⟩
  · refine ⟨(card_map _).trans p.card, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨B,hB,rfl⟩ := mem_map.mp hA
      exact (card_map _).trans (p.size B hB)
    · intro A hA B hB ne
      obtain ⟨X,hX,rfl⟩ := mem_map.mp hA
      obtain ⟨Y,hY,rfl⟩ := mem_map.mp hB
      change #((X.map e.symm.toEmbedding) ∩ (Y.map e.symm.toEmbedding)) ≤ 1
      rw [← map_inter,card_map]
      exact p.sep X hX Y hY (fun he => ne (congrArg _ he))
    · intro x
      rw [back85_deg,map_singleton]
      exact p.high _
  · refine ⟨(card_map _).trans a.card, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨B,hB,rfl⟩ := mem_map.mp hA
      exact (card_map _).trans (a.size B hB)
    · intro A hA B hB
      obtain ⟨X,hX,rfl⟩ := mem_map.mp hA
      obtain ⟨Y,hY,rfl⟩ := mem_map.mp hB
      change #((X.map e.symm.toEmbedding) ∩ (Y.map e.symm.toEmbedding)) ≤ 2
      rw [← map_inter,card_map]
      exact a.arc X hX Y hY
    · intro x
      rw [back85_deg,back85_deg,map_singleton]
      exact a.one _
    · intro x y ne
      rw [back85_deg,back85_deg,map_insert,map_singleton]
      exact a.two _ _ (e.injective.ne ne)
    · intro T hT
      rw [back85_deg]
      exact a.three _ ((card_map _).trans hT)
  · intro A hA
    refine mem_map.mpr ⟨_, h A hA, ?_⟩
    change (A.map e.toEmbedding).map e.symm.toEmbedding = A
    have he : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl Y := by
      ext; simp
    simp [map_map,he]

#print axioms reindex85
end Rook
