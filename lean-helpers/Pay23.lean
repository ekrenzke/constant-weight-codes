import Bound23
namespace Rook
open Finset CWBounds SmallLeave
def RP (C : Code) (x y : Y) := if deg C {x} = 21 then min 3 (D C x y) - 1 else 0
def r (C : Code) (y : Y) := ∑ x, RP C x y
def jPay (C : Code) (y : Y) := ∑ x, if deg C {x} = 21 then I C x y else 0
end Rook
