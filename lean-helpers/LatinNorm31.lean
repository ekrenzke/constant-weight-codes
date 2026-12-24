import Latin31

namespace Cap31

/-- Transport good cells through independent relabelings. -/
theorem transport (L : Fin 6 → Fin 6 → Fin 6) (a b p : Equiv.Perm (Fin 6))
    (hn : ¬ Shared L) :
    let M := fun x y => p (L (a.symm x) (b.symm y))
    (∀ x y, Good L x y → Good M (a x) (b y)) ∧ ¬ Shared M := by
  let M := fun x y => p (L (a.symm x) (b.symm y))
  have cell (x y : Fin 6) : M (a x) (b y) = p (L x y) := by simp [M]
  have good (x y : Fin 6) (g : Good L x y) : Good M (a x) (b y) := by
    obtain ⟨t, ht, hu, hv, hw⟩ := g
    refine ⟨fun k r => b (t k (a.symm r)), ?_, ?_, ?_, ?_⟩
    · exact fun k => b.injective.comp ((ht k).comp a.symm.injective)
    · intro k r s he
      apply a.symm.injective
      apply hu k
      apply p.injective
      simpa only [M, Equiv.symm_apply_apply] using he
    · intro k
      simp only [Equiv.symm_apply_apply, hv k]
    · intro r h
      exact b.injective.comp (hw (a.symm r) (fun e => h (a.symm_apply_eq.mp e)))
  refine ⟨good, ?_⟩
  · intro hs
    apply hn
    rcases hs with ⟨u, hu⟩ | ⟨v, hv⟩ | ⟨w, hw⟩
    · exact .inl ⟨a.symm u, fun x y g => a.eq_symm_apply.mpr
        (hu _ _ (good x y g))⟩
    · exact .inr (.inl ⟨b.symm v, fun x y g => b.eq_symm_apply.mpr
        (hv _ _ (good x y g))⟩)
    · refine .inr (.inr ⟨p.symm w, fun x y g => ?_⟩)
      apply p.eq_symm_apply.mpr
      rw [← cell]
      exact hw _ _ (good x y g)

/-- Choose a good cell as the new origin. Rename its symbol to zero, and use the
    symbols along the two axes to label the remaining rows and columns. -/
theorem normalize (L : Fin 6 → Fin 6 → Fin 6)
    (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective fun i => L i j) (hn : ¬ Shared L) :
    ∃ M : Fin 6 → Fin 6 → Fin 6, (∀ i, Function.Injective (M i)) ∧
      (∀ j, Function.Injective fun i => M i j) ∧ (∀ i, M 0 i = i) ∧
      (∀ i, M i 0 = i) ∧ Good M 0 0 ∧ ¬ Shared M := by
  have someGood : ∃ i j, Good L i j := by
    by_contra h
    exact hn (.inl ⟨0, fun x y g => False.elim (h ⟨x, y, g⟩)⟩)
  obtain ⟨i, j, hij⟩ := someGood
  let p := Equiv.swap (L i j) 0
  let a : Equiv.Perm (Fin 6) := Equiv.ofBijective (fun x => p (L x j))
    (Finite.injective_iff_bijective.mp (p.injective.comp (hc j)))
  let b : Equiv.Perm (Fin 6) := Equiv.ofBijective (fun y => p (L i y))
    (Finite.injective_iff_bijective.mp (p.injective.comp (hr i)))
  have ai : a i = 0 := Equiv.swap_apply_left _ _
  have bj : b j = 0 := Equiv.swap_apply_left _ _
  let M := fun x y => p (L (a.symm x) (b.symm y))
  have cell (x y : Fin 6) : M (a x) (b y) = p (L x y) := by simp [M]
  obtain ⟨good, n⟩ := transport L a b p hn
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => p.injective.comp ((hr (a.symm x)).comp b.symm.injective)
  · exact fun y => p.injective.comp ((hc (b.symm y)).comp a.symm.injective)
  · intro y
    obtain ⟨z, rfl⟩ := b.surjective y
    rw [← ai, cell]
    rfl
  · intro x
    obtain ⟨z, rfl⟩ := a.surjective x
    rw [← bj, cell]
    rfl
  · have h := good i j hij
    rw [ai, bj] at h
    exact h
  · exact n

end Cap31
#print axioms Cap31.normalize
