import Trip44
namespace Cap44
open Finset

theorem many44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (S : Finset Pt) (D : Fam)
    (R : Finset Pt → Finset Pt → Prop) [DecidableRel R]
    (hd : #D = 6)
    (he : ∀ A ∈ D, ∑ B ∈ C.filter (R A), #(B ∩ S) = #S)
    (ht : ∑ A ∈ D, #(C.filter (R A)) = 7 + #S)
    (hr : ∀ B ∈ C, 0 < #{A ∈ D | R A B} → #(B ∩ S) ≤ 3 ∧ #{A ∈ D | R A B} + #(B ∩ S) ≤ 5) : #S ≤ 4 := by
  let r (B : Finset Pt) := #{A ∈ D | R A B}
  have cnt (f : Finset Pt → ℕ) : ∑ B ∈ C, r B * f B = ∑ A ∈ D, ∑ B ∈ C.filter (R A), f B := by
    simp only [sum_filter]
    rw [sum_comm (s := D)]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
  have hr1 : ∑ B ∈ C, r B = 7 + #S := by simpa [ht] using cnt (fun _ => 1)
  have hr2 : ∑ B ∈ C, r B * #(B ∩ S) = 6 * #S := by
    rw [cnt (fun B => #(B ∩ S)), sum_congr rfl he, sum_const, hd, smul_eq_mul]
  have h3 (A) (ha : A ∈ D) : #S ≤ #(C.filter (R A)) * 3 := by
    rw [← he A ha, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun B hb => (hr B (mem_filter.mp hb).1 ?_).1
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,(mem_filter.mp hb).2⟩⟩
  have hu := sum_le_sum h3
  rw [sum_const, smul_eq_mul, hd, ← sum_mul, ht] at hu
  have h6 : #S ≤ 6 := by
    by_contra! hn
    have aux := sum_le_sum (s:=D) (f:=fun _ => 3) (g:=fun A => #(C.filter (R A))) (fun A ha => by have := h3 A ha; omega)
    rw [sum_const, smul_eq_mul, hd, ht] at aux
    omega
  let F := C.filter fun B => #(B ∩ S) = 3
  have hb := tripleBound C hc S F (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hp : ∑ B ∈ C, r B * #(B ∩ S) ≤ ∑ B ∈ C, (r B * 2 + if #(B ∩ S) = 3 then 2 else 0) := by
    refine sum_le_sum fun B hB => ?_
    by_cases hz : r B = 0
    · simp [hz]
    have hh : #(B ∩ S) ≤ 3 ∧ r B + #(B ∩ S) ≤ 5 := hr B hB (Nat.pos_of_ne_zero hz)
    split_ifs with h
    · rw [h]; omega
    · exact le_trans (Nat.mul_le_mul_left (r B) (by omega : #(B ∩ S) ≤ 2)) (Nat.le_add_right _ _)
  rw [hr2, sum_add_distrib, ← sum_mul, hr1, ← sum_filter, sum_const, smul_eq_mul] at hp
  change 6 * #S ≤ (7 + #S) * 2 + #F * 2 at hp
  by_contra! h
  rcases (by omega : #S = 5 ∨ #S = 6) with h5|h5 <;> rw [h5] at hb <;> omega

#print axioms many44
end Cap44
