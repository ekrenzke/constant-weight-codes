import Cap781
import Cap881
import Grid31
import Trans31
import LatinEnd31
import TD31

open Finset ExtendPlane
namespace Cap31

/-- With three full pencils on the line at infinity the remaining full
    points all lie on one other line by the Latin-square computation. -/
theorem noSeven {C : Finset (Finset (Fin 43))} (hc : Pack C)
    (h : 7 ≤ #{i : Fin 43 | deg C i = 7}) : False := by
  let D : Finset P43 := {i : P43 | deg C i = 7}
  change 7 ≤ #D at h
  by_cases ht : ∃ A ∈ C, 3 ≤ #(A ∩ D)
  · obtain ⟨A, ha, hA⟩ := ht
    obtain ⟨G⟩ := getGrid hc ha hA
    have cancel (B : Finset P43) (hb : B ∈ C)
        (cover : ∀ i j, Good G.f i j → G.x i j ∈ B) : False := by
      have sub : D ⊆ (A ∩ D) ∪ (B ∩ D) := by
        intro a had
        by_cases haa : a ∈ A
        · exact mem_union_left _ (mem_inter.mpr ⟨haa, had⟩)
        obtain ⟨i,j,rfl⟩ := G.onto a haa
        exact mem_union_right _ (mem_inter.mpr ⟨cover i j (fullTrans hc ha G i j
          (mem_filter.mp had).2), had⟩)
      have h1 : #(A ∩ D) < 4 := lt_of_not_ge (notFour hc ha)
      have h2 : #(B ∩ D) < 4 := lt_of_not_ge (notFour hc hb)
      exact (by have := (card_le_card sub).trans (card_union_le _ _); omega)
    rcases shared G.f G.row G.col with ⟨i,hr⟩ | ⟨j,hc'⟩ | ⟨k,hs⟩
    · apply cancel _ (G.rr i).1
      intro x y hg
      rw [← hr x y hg]
      exact (G.hit x y).1
    · apply cancel _ (G.cc j).1
      intro x y hg
      rw [← hc' x y hg]
      exact (G.hit x y).2.1
    · apply cancel _ (G.ss k).1
      intro x y hg
      rw [← hs x y hg]
      exact (G.hit x y).2.2
  · obtain ⟨V, hv, hv7⟩ := exists_subset_card_eq h
    have hp : ∀ B ∈ C, #(B ∩ V) ≤ 2 := by
      intro B hb
      have hh : #(B ∩ D) < 3 := lt_of_not_ge fun he => ht ⟨B, hb, he⟩
      have : B ∩ V ⊆ B ∩ D := fun _ hx => mem_inter.mpr
        ⟨(mem_inter.mp hx).1, hv (mem_inter.mp hx).2⟩
      exact (card_le_card this).trans (by omega)
    obtain ⟨_, hw, hf, hp'⟩ := toEight hc hv7 (fun _ hi => (mem_filter.mp (hv hi)).2) hp
    exact noEight hc hw hf hp'
end Cap31
