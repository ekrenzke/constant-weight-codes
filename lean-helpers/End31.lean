import Aug31
import NoSeven31
import Tuples31
import Count31
import Tuple31

open Finset
namespace Cap31

theorem State.impossible (P : State) : False := by
  obtain ⟨i,hi,hs⟩ := P.someFive noSeven
  obtain ⟨B,hb,dis,_,hx⟩ := P.off hi hs
  obtain ⟨x,hx',f,hi',hd,hs',hp⟩ := P.tuples hi hs hb dis (P.cap hb) hx
  exact noTuples x hx' f hi' hd hs' hp

theorem main : CWBounds.UpperBound 42 12 7 30 := by
  intro C ⟨hw,hd⟩
  by_contra hc
  obtain ⟨T,ht,ts⟩ := exists_subset_card_eq (show 31 ≤ #C by omega)
  let o : Fin 43 := 0
  let f := o.succAboveEmb
  let D := T.image (fun A => A.map f)
  refine State.impossible ⟨D,o,?_,?_,?_⟩
  · intro A ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    intro he
    obtain ⟨x,_,eq⟩ := mem_map.mp he
    exact Fin.succAbove_ne o x eq
  · constructor
    · intro A ha
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      rw [card_map, hw _ (ht hb)]
    · intro A ha B hb hn
      obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
      rw [← map_inter, card_map]
      have d := hd _ (ht hx) _ (ht hy) (fun h => hn (by rw [h]))
      have b := card_union_le (X \ Y) (Y \ X)
      have l := card_sdiff_add_card_inter X Y
      have r := card_sdiff_add_card_inter Y X
      rw [inter_comm] at r
      have := hw _ (ht hx)
      have := hw _ (ht hy)
      omega
  · rw [show D = _ from rfl, card_image_of_injective _ (map_injective f), ts]
end Cap31
#print axioms Cap31.main
