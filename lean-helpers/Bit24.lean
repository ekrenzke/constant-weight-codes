import Rook24
namespace Rook
set_option maxHeartbeats 0

def trim (n z : Nat) : Nat := Nat.rec z (fun _ t => t &&& (t-1)) n

private theorem removeLow (z : Nat) (hz : z ≠ 0) :
    let l := (z - (z &&& (z-1))).log2
    z.testBit l ∧ ∀ i, z.testBit i → l ≤ i ∧ (i ≠ l → (z &&& (z-1)).testBit i) := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    dsimp
    by_cases ho : z % 2 = 1
    · have h : z &&& (z-1) = z-1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases i with
        | zero => simp [show (z-1)%2 = 0 by omega]
        | succ i => rw [Nat.testBit_succ, Nat.testBit_succ,show (z-1)/2 = z/2 by omega]; simp
      rw [h, show z-(z-1)=1 by omega,show Nat.log2 1=0 by decide]
      refine ⟨by simp [ho],fun i hi => ⟨Nat.zero_le _,?_⟩⟩
      intro hn
      cases i with
      | zero => contradiction
      | succ i => rwa [Nat.testBit_succ,show (z-1)/2=z/2 by omega, ← Nat.testBit_succ]
    let y := z/2
    have hy : y ≠ 0 := by dsimp [y]; omega
    have h := ih y (by dsimp [y];omega) hy
    have hval : z &&& (z-1) = 2 * (y &&& (y-1)) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases i with
      | zero => simp [ho]
      | succ i =>
        rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,show (z-1)/2 = y-1 by dsimp [y];omega]
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.testBit_and]
    have hdiff : z - (z &&& (z-1)) = 2 * (y - (y &&& (y-1))) := by
      rw [hval]; have : z = 2*y := by dsimp [y];omega
      omega
    have hd : y - (y &&& (y-1)) ≠ 0 := by
      have hh : y &&& (y-1) ≤ y-1 := Nat.and_le_right
      omega
    rw [hdiff,Nat.log2_two_mul hd]
    constructor
    · rw [Nat.testBit_succ];exact h.1
    · intro i hi
      cases i with
      | zero => simp [ho] at hi
      | succ i =>
        rw [Nat.testBit_succ] at hi
        obtain ⟨hl,hm⟩ := h.2 i hi
        refine ⟨by omega, fun hn => ?_⟩
        rw [hval,Nat.testBit_succ,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact hm (by omega)

theorem low24 {z : Nat} (hz : z ≠ 0) : z.testBit (z - (z &&& (z-1))).log2 :=
  (removeLow z hz).1

theorem keep {z i : Nat} (h : z.testBit i) (hne : i ≠ (z - (z &&& (z-1))).log2) :
    (z &&& (z-1)).testBit i := ((removeLow z (by rintro rfl; simp at h)).2 i h).2 hne

theorem low_le {z i : Nat} (h : z.testBit i) : (z - (z &&& (z-1))).log2 ≤ i :=
  ((removeLow z (by rintro rfl; simp at h)).2 i h).1

theorem trim_nonzero (n z : Nat) (s : Finset Nat) (h : ∀ i ∈ s, z.testBit i) (hc : n < s.card) : trim n z ≠ 0 := by
  have aux : ∀ k ≤ n, ∃ t : Finset Nat, s.card ≤ t.card + k ∧ ∀ i ∈ t, (trim k z).testBit i := by
    intro k hk
    induction k with
    | zero => exact ⟨s,le_rfl,h⟩
    | succ k ih =>
      obtain ⟨t,ht,hb⟩ := ih (by omega)
      let i := (trim k z - (trim k z &&& (trim k z - 1))).log2
      refine ⟨t.erase i,?_,?_⟩
      · by_cases hi : i ∈ t
        · rw [Finset.card_erase_of_mem hi];omega
        · rw [Finset.erase_eq_of_notMem hi];omega
      · intro j hj
        obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
        exact keep (hb j hj) hn
  obtain ⟨t,ht,hb⟩ := aux n le_rfl
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  intro he
  specialize hb i hi
  simp [he] at hb
#print axioms trim_nonzero
end Rook
