import Label37
import Cluster37
import Group37
import Perm37

namespace Cap37.State
open Finset
variable (P : State)

theorem one (hv : #P.V = 1) (bad : P.Bad) : False := by
  obtain ⟨S,n,no,inv,meet⟩ := labelGrid (P.cluster hv bad) (P.groups hv)
  exact Cap37.cycleFalse S n no inv meet

end Cap37.State
