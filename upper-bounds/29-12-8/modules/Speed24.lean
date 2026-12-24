import Search29
namespace K8
set_option maxHeartbeats 1000000
def forceN (x : Nat) (f : Nat → Bool) : Bool := Nat.casesOn (motive := fun _ => Bool) (Nat.add x 1) false f

def branchF (E C : Nat → Nat) (fuel : Nat) : Nat → Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → Bool) (fun _ _ _ _ => false)
    (fun _ go k s t P => forceN s fun s =>
      Bool.rec (Nat.beq (Ext24.dropBits (Nat.sub k 1) s) 0 ||
        ((forceN (lowIdx s) fun i => go (Nat.sub k 1) (Nat.land (del s) (E i)) (Nat.land t (C i)) (i :: P)) && go k (del s) t P))
        (extTest E C t P) (Nat.beq k 0)) fuel

def checkF (E C : Nat → Nat) (x y allowed : Nat) : Bool :=
  let r := E x &&& E y &&& allowed
  branchF E C 600 6 ((r >>> y) <<< y) (C x &&& C y) [x,y]

theorem branchF_eq (E C : Nat → Nat) (f : Nat) : branchF E C f = branch24 E C f := by
  rfl

theorem checkF_eq : checkF = checkPair := by
  funext E C x y allowed
  unfold checkF checkPair
  rw [branchF_eq]
end K8
