import Aux44
import Ker44
import Gap44
import Eigen44
import Frob44
import Upper44
open Finset Module
namespace Cap44

theorem forb (P : State) : False := by
  obtain ⟨K,hd,he⟩ := P.eigen
  have h := frob (fun i j : ↥P.L => P.B i j) K hd he
  have e : (∑ i ∈ P.L, ∑ j ∈ P.L, P.B i j ^ 2) =
      ∑ i : ↥P.L, ∑ j : ↥P.L, P.B i j ^ 2 := by
    rw [sum_subtype P.L (p:=fun i => i ∈ P.L) (fun i => Iff.rfl)]
    apply sum_congr rfl
    intro i _
    exact sum_subtype P.L (p:=fun j => j ∈ P.L) (fun j => Iff.rfl) _
  exact (not_lt_of_ge (e.symm ▸ h)) P.upper

theorem forty : CWBounds.UpperBound 44 12 7 40 := by
  intro C hc
  by_contra h
  have hs : #C = 41 := by have := Cap31.seven44 C hc; omega
  obtain ⟨K,hd,hk⟩ := ker44 C hc hs
  have d := deg44 C hc hs
  have lo (i : Pt) (hi : i ∈ lows C) : deg C i = 6 := (mem_filter.mp hi).2
  have high (i : Pt) (hi : i ∉ lows C) : deg C i = 7 :=
    (d i).resolve_left (fun eq => hi (mem_filter.mpr ⟨mem_univ _,eq⟩))
  apply forb
  exact {
    L := lows C, size := size44 C hc hs, G := gaps C,
    loop := fun i hi => (mem_filter.mp hi).2.1 rfl,
    sym := gapsym C,
    low := fun i hi => by have := gapcard C hc i; rw [lo i hi] at this; omega
    high := fun i hi => by have := gapcard C hc i; rw [high i hi] at this; omega
    K := K, dimK := hd, tle := tle44 C hc hs,
    zeroL := fun x hx => zero44 C d x (hk x hx),
    loK := fun x hx i hi => by
      have hv := gapvan C hc x (hk x hx) i
      rw [lo i hi] at hv
      push_cast at hv
      linarith
    hiK := fun x hx i hi => by
      have hv := gapvan C hc x (hk x hx) i
      rw [high i hi] at hv
      push_cast at hv
      linarith }
end Cap44
#print axioms Cap44.forty
