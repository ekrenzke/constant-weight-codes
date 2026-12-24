import Plane29
import Num29

namespace K8
open Finset

-- Saturated unary addition, one counter per candidate extension.
def adjCount (x : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0,0,0)
  | k+1 =>
    let t := adjCount x k
    let p := plane k
    Bool.rec t (p ||| t.1, (p &&& t.1) ||| t.2.1, (p &&& t.2.1) ||| t.2.2) (x.testBit k)

def adjC (i : Nat) := (2^3507-1 : Nat) ^^^ (adjCount (mask i) 28).2.2
def adjE (i : Nat) := adjC i &&& (adjCount (mask i) 28).2.1

private def overlap (x y k : Nat) := ((range k).filter (fun i => x.testBit i && y.testBit i)).card

private theorem adjCount_spec {j : Nat} (hj : j < 3507) (x k : Nat) (hk : k ≤ 28) :
    ((adjCount x k).1.testBit j = true ↔ 1 ≤ overlap x (mask j) k) ∧
    ((adjCount x k).2.1.testBit j = true ↔ 2 ≤ overlap x (mask j) k) ∧
    ((adjCount x k).2.2.testBit j = true ↔ 3 ≤ overlap x (mask j) k) := by
  induction k with
  | zero => simp [adjCount,overlap]
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    have step : overlap x (mask j) (k+1) = overlap x (mask j) k +
        (if x.testBit k && (mask j).testBit k then 1 else 0) := by
      unfold overlap
      rw [range_add_one,filter_insert]
      split <;> simp
    rw [step,adjCount]
    cases h : x.testBit k <;> cases g : (mask j).testBit k <;>
      simp [Nat.testBit_and,Nat.testBit_or,plane_bit (show k < 28 by omega) hj,g,a,b,c] <;> omega

private theorem overlap_plain (a b : Graph) : overlap (plain a) (plain b) 28 = (a ∩ b).card := by
  unfold overlap
  rw [← card_image_of_injective (a ∩ b) Fin.val_injective]
  congr 1
  ext i
  simp only [mem_filter,mem_range,Bool.and_eq_true,mem_image,mem_inter]
  constructor
  · rintro ⟨h,ha,hb⟩
    exact ⟨⟨i,h⟩, ⟨(plain_bit a _).mp ha,(plain_bit b _).mp hb⟩,rfl⟩
  · rintro ⟨e,⟨ha,hb⟩,rfl⟩
    exact ⟨e.isLt,(plain_bit a e).mpr ha,(plain_bit b e).mpr hb⟩

theorem adjC_bit {a b : Graph} (h : good a) (g : good b) :
    (adjC (num a)).testBit (num b) = true ↔ (a ∩ b).card ≤ 2 := by
  have t := (adjCount_spec (num_lt g) (mask (num a)) 28 le_rfl).2.2
  rw [num_plain h,num_plain g,overlap_plain] at t
  simp [adjC,num_plain h,num_lt g,← Bool.not_eq_true,t]
  omega

theorem adjE_bit {a b : Graph} (h : good a) (g : good b) :
    (adjE (num a)).testBit (num b) = true ↔ (a ∩ b).card = 2 := by
  have t := (adjCount_spec (num_lt g) (mask (num a)) 28 le_rfl).2.1
  rw [num_plain g,num_plain h,overlap_plain] at t
  rw [adjE,Nat.testBit_and,Bool.and_eq_true,adjC_bit h g,num_plain h,t]
  omega
end K8
