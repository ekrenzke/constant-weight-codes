import Checked31
import OracleZero
import OracleOne
import Mask31
namespace Cap31
set_option Elab.async false
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem zeroChecked : Cover.check (cols false) (compat false) oZero = true := by decide +kernel
theorem oneChecked : Cover.check (cols true) (compat true) oOne = true := by decide +kernel

theorem noTuples (x : Fin 5 → Fin 7) (hx : 4 ≤ #(univ.image x))
    (f : Fin 30 → Fin 5 → Fin 7) (hi : ∀ z, Function.Injective (f z))
    (hd : ∀ z i, f z i ≠ x i) (hs : ∀ z i j, f z i = x j → f z j ≠ x i)
    (hp : ∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) : False := by
  obtain ⟨b,g,gi,gd,gs,gp⟩ := twin x hx f hi hd hs hp
  obtain ⟨Y,sm,hit,ok⟩ := maskOf b g gi gd gs gp
  cases b
  · exact Cover.sound _ _ Y sm hit ok _ zeroChecked
  · exact Cover.sound _ _ Y sm hit ok _ oneChecked
#print axioms noTuples
end Cap31
