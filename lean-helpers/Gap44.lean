import Many44
import Few44
import Bd44
import Part44
import Tot44
import Two44
namespace Cap44
open Finset

/-- The maximal number of high gaps at a low point is at most one. -/
theorem tle44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41) :
    ∀ i ∈ lows C, #(gaps C i \ lows C) ≤ 1 := by
  intro j hj
  obtain ⟨i, hi, hm⟩ := exists_max_image (lows C) (fun i => #(gaps C i \ lows C)) ⟨j,hj⟩
  refine (hm j hj).trans ?_
  let S := gaps C i \ lows C
  let D := C.filter (i ∈ ·)
  have size : #D = 6 := (mem_filter.mp hi).2
  have bd := bd44 C hc (dis44 C hc hs) i hi
  have part := part44 C hc hs i hi hm
  have tot := tot44 C hc hs i hi hm
  have two := two44 C hc hs i hi hm
  have small := many44 C hc S D Disjoint size part tot bd
  exact few C hc S D Disjoint part size tot bd two small

#print axioms tle44
end Cap44
