import Finish72

open Packing72.Wedge

theorem solution : CWBounds.UpperBound 72 14 8 89 := assemble tightBound

#print axioms solution
