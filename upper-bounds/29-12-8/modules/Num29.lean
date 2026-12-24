import Mask29
namespace K8
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def maskPos (x : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | k+1,l,r => let i := (l+r)/2; if mask i < x then maskPos x k (i+1) r else maskPos x k l i

def findMask (x : Nat) := maskPos x 12 0 3507
def num (a : Graph) := findMask (plain a)

def checkNum (m : Nat) : Bool :=
  let x := cmp m; let i := findMask x
  x != 0 && i < 3507 && mask i == x

theorem checkNum_all : allG.all checkNum = true := by decide +kernel

theorem num_spec {a : Graph} (h : good a) : num a < 3507 ∧ mask (num a) = plain a := by
  have q := List.all_eq_true.mp checkNum_all _ (all_mem h)
  simp only [checkNum, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq,cmp_bits] at q
  have hh := plain_le a
  have lt : plain a < 268435455 := by
    by_contra! hn
    rw [le_antisymm hh hn,Nat.mod_self] at q
    exact q.1.1 rfl
  rw [Nat.mod_eq_of_lt lt] at q
  exact ⟨q.1.2,q.2⟩

theorem num_lt {a : Graph} (h : good a) : num a < 3507 := (num_spec h).1
theorem num_plain {a : Graph} (h : good a) : mask (num a) = plain a := (num_spec h).2
theorem num_inj {a b : Graph} (h : good a) (g : good b) : num a = num b → a = b := by
  intro e; apply plain_inj; rw [← num_plain h, ← num_plain g,e]
private theorem maskPos_bounds (x k l r : Nat) (h : l ≤ r+1) :
    l ≤ maskPos x k l r ∧ maskPos x k l r ≤ r+1 := by
  induction k generalizing l r with
  | zero => exact ⟨Nat.le_refl _, h⟩
  | succ k ih =>
    simp only [maskPos]
    split
    · have := ih ((l+r)/2+1) r (by omega); omega
    · have := ih l ((l+r)/2) (by omega); omega

private theorem maskPos_mono {x y : Nat} (h : x ≤ y) (k l r : Nat) (hl : l ≤ r+1) :
    maskPos x k l r ≤ maskPos y k l r := by
  induction k generalizing l r with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [maskPos]
    split <;> split
    · exact ih _ _ (by omega)
    · omega
    · exact Nat.le_trans (maskPos_bounds x k l ((l+r)/2) (by omega)).2
        (maskPos_bounds y k ((l+r)/2+1) r (by omega)).1
    · exact ih _ _ (by omega)

theorem num_le {a b : Graph} (_ha : good a) (_hb : good b) (h : plain a ≤ plain b) :
    num a ≤ num b := maskPos_mono h 12 0 3507 (by decide)
end K8
