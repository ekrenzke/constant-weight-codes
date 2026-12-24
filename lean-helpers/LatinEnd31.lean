import LatinConj31
import LatinSearch31

namespace Cap31
open Search

private theorem checked {f : Fin 6 → Fin 6} (hf : Canon f) : search f = true := by
  have h : readRow (List.ofFn f) = f := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  simp only [Canon, canonRows, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h1|h1|h1|h1|h1 <;> rw [h1]
  · exact run1
  · exact run2
  · exact run3
  · exact run4
  · exact run5

/-- In any Latin square of order six, all cells admitting four transversals
    disjoint outside the cell share a row, a column, or a symbol. -/
theorem shared (L : Fin 6 → Fin 6 → Fin 6) (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective fun i => L i j) :
    (∃ i, ∀ x y, Good L x y → x = i) ∨ (∃ j, ∀ x y, Good L x y → y = j) ∨
    (∃ k, ∀ x y, Good L x y → L x y = k) := by
  change Shared L
  by_contra n
  obtain ⟨M, a, b, c, d, e, u⟩ := normalize L hr hc n
  obtain ⟨K, ha, hb, hc', hd, he, hu, canon⟩ := conjNorm M a b c d e u
  exact hu (search_shared ha hb hc' hd he (checked canon))

#print axioms shared
end Cap31
