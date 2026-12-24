import Dis29
import Gram29
import Reg29
open Finset CWBounds
namespace K8
structure Duo (C : Fam) (u v : Word) : Prop where
  hu : u ∈ C
  hv : v ∈ C
  d : D u v = 2

def N (C : Fam) (y : P) := univ.filter fun z => E2 C y z = 1
def L (C : Fam) (y : P) := ∑ a ∈ low C, E2 C y a
def corr (C : Fam) (y z : P) := ∑ r ∈ star C y, ∑ w ∈ star C z, D r w
end K8
