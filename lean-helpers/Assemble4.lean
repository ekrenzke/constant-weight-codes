import Frame4
import Model23

namespace Rook
open Finset
variable {P : Base4}

namespace Frame4

/-- Number the frame in model order, reversing the row index of d. -/
def labels (F : Frame4 P) (x n : Y) : Y :=
  if n.val = 0 then P.b else
  if n.val < 4 then F.a ⟨(n.val-1)%3, by omega⟩ else
  if n.val < 13 then F.u ⟨((n.val-4)/3)%3, by omega⟩ ⟨(n.val-4)%3, by omega⟩ else
  if n.val < 22 then F.d (-⟨((n.val-13)/3)%3, by omega⟩) ⟨(n.val-13)%3, by omega⟩ else x

set_option maxHeartbeats 1000000 in
lemma labels_inj (F : Frame4 P) (x : Y) (hx : x ∉ insert P.b (P.A ∪ P.H)) :
    Function.Injective (F.labels x) := by
  simp only [mem_insert, mem_union, not_or] at hx
  have ba (i) : P.b ≠ F.a i := fun e => P.ba (e ▸ F.am i)
  have bu (i j) : P.b ≠ F.u i j := fun e => P.bh (e ▸ F.um i j)
  have bd (i j) : P.b ≠ F.d i j := fun e => P.bh (e ▸ F.dm i j)
  have xa (i) : x ≠ F.a i := fun e => hx.2.1 (e ▸ F.am i)
  have xu (i j) : x ≠ F.u i j := fun e => hx.2.2 (e ▸ F.um i j)
  have xd (i j) : x ≠ F.d i j := fun e => hx.2.2 (e ▸ F.dm i j)
  have au (i j k) : F.a i ≠ F.u j k := fun e => disjoint_left.mp P.ah (F.am i) (e ▸ F.um j k)
  have ad (i j k) : F.a i ≠ F.d j k := fun e => disjoint_left.mp P.ah (F.am i) (e ▸ F.dm j k)
  intro m n e
  unfold labels at e
  split_ifs at e
  all_goals try solve
    | exact (ba _ e).elim | exact (ba _ e.symm).elim
    | exact (bu _ _ e).elim | exact (bu _ _ e.symm).elim
    | exact (bd _ _ e).elim | exact (bd _ _ e.symm).elim
    | exact (hx.1 e).elim | exact (hx.1 e.symm).elim
    | exact (xa _ e).elim | exact (xa _ e.symm).elim
    | exact (xu _ _ e).elim | exact (xu _ _ e.symm).elim
    | exact (xd _ _ e).elim | exact (xd _ _ e.symm).elim
    | exact (au _ _ _ e).elim | exact (au _ _ _ e.symm).elim
    | exact (ad _ _ _ e).elim | exact (ad _ _ _ e.symm).elim
    | exact (F.ud _ _ _ _ e).elim | exact (F.ud _ _ _ _ e.symm).elim
  all_goals apply Fin.ext
  · omega
  · have := congrArg Fin.val (F.ai e); dsimp at this; omega
  · have h1 := congrArg Fin.val (F.ui e).1
    have h2 := congrArg Fin.val (F.ui e).2
    dsimp at h1 h2
    omega
  · have h1 := congrArg Fin.val (neg_inj.mp (F.di e).1)
    have h2 := congrArg Fin.val (F.di e).2
    dsimp at h1 h2
    omega
  · omega

end Frame4

set_option maxHeartbeats 2000000 in
theorem assemble4 (F : Frame4 P) (h : F.Last) (x : Y) (hx : x ∉ insert P.b (P.A ∪ P.H)) :
    ∃ e : Equiv.Perm Y, e 22 = x ∧ ∀ w ∈ model4, w.map e.toEmbedding ∈ P.line := by
  have hi := F.labels_inj x hx
  let e := Equiv.ofBijective (F.labels x) ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  refine ⟨e, rfl, ?_⟩
  intro w hw
  simp only [model4, mem_insert, mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [map_insert, map_singleton]
  · exact F.rowB 0
  · rw [Finset.pair_comm]; exact F.rowA 0 0
  · rw [Finset.pair_comm]; exact F.rowA 0 1
  · rw [Finset.pair_comm]; exact F.rowA 0 2
  · exact F.rowB 1
  · rw [Finset.pair_comm]; exact F.rowA 1 0
  · rw [Finset.pair_comm]; exact F.rowA 1 1
  · rw [Finset.pair_comm]; exact F.rowA 1 2
  · exact F.rowB 2
  · rw [Finset.pair_comm]; exact F.rowA 2 0
  · rw [Finset.pair_comm]; exact F.rowA 2 1
  · rw [Finset.pair_comm]; exact F.rowA 2 2
  · exact h 0 0
  · exact h 0 1
  · exact h 0 2
  · exact h 2 0
  · exact h 2 1
  · exact h 2 2
  · exact h 1 0
  · exact h 1 1
  · exact h 1 2

end Rook
#print axioms Rook.assemble4
