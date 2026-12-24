import Latin31
namespace Cap31

def rowMask (f : Fin 6 → Fin 6) : ℕ :=
  2^(f 0).val ||| 2^(6+(f 1).val) ||| 2^(12+(f 2).val) |||
  2^(18+(f 3).val) ||| 2^(24+(f 4).val) ||| 2^(30+(f 5).val)

private theorem row_hit {f : Fin 6 → Fin 6} {k : ℕ} (h : (rowMask f).testBit k = true) :
    ∃ x : Fin 6, 6 * x.val + (f x).val = k := by
  simp only [rowMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩

theorem row_mask {f g : Fin 6 → Fin 6} (h : ∀ x, f x ≠ g x) : rowMask f &&& rowMask g = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_contra hn
  obtain ⟨hf,hg⟩ := Bool.and_eq_true _ _ |>.mp (Bool.eq_true_of_not_eq_false hn)
  obtain ⟨x,hx⟩ := row_hit hf
  obtain ⟨y,hy⟩ := row_hit hg
  have : x = y := by omega
  subst y
  exact h x (by omega)
end Cap31
#print axioms Cap31.row_mask
