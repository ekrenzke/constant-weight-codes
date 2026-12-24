import DualCheck33_1
import DualCheck33_2
import DualCheck33_3
import DualCheck33_4
import DualCheck33_5
import DualCheck33_6
import DualCheck33_7
import DualCheck33_8
import DualCheck33_9
import DualCheck33_10
import DualCheck33_11
import DualCheck33_12
import DualCheck33_13
import DualCheck33_14
import DualCheck33_15
import DualCheck33_16
import DualCheck33_17
import DualCheck33_18
import DualCheck33_19
import DualCheck33_20
import DualCheck33_21
import DualCheck33_22
import DualCheck33_23
import DualCheck33_24
import DualCheck33_25
namespace P33.Z
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem z1_0 : cover 1 0 := by
  intro j
  by_cases h133 : j < 133
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 133)), by simp <;> omega, z1_0_0⟩
  by_cases h173 : j < 173
  · exact ⟨(fun j : ℕ => decide (133 ≤ j ∧ j < 173)), by simp <;> omega, z1_0_133⟩
  exact ⟨(fun j : ℕ => decide (173 ≤ j)), by simp <;> omega, z1_0_173⟩
theorem z1_2 : cover 1 2 := by
  intro j
  by_cases h133 : j < 133
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 133)), by simp <;> omega, z1_2_0⟩
  by_cases h146 : j < 146
  · exact ⟨(fun j : ℕ => decide (133 ≤ j ∧ j < 146)), by simp <;> omega, z1_2_133⟩
  exact ⟨(fun j : ℕ => decide (146 ≤ j)), by simp <;> omega, z1_2_146⟩
theorem z1_3 : cover 1 3 := by
  intro j
  by_cases h135 : j < 135
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 135)), by simp <;> omega, z1_3_0⟩
  by_cases h150 : j < 150
  · exact ⟨(fun j : ℕ => decide (135 ≤ j ∧ j < 150)), by simp <;> omega, z1_3_135⟩
  exact ⟨(fun j : ℕ => decide (150 ≤ j)), by simp <;> omega, z1_3_150⟩
theorem z1_11 : cover 1 11 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_11_0⟩
theorem z1_12 : cover 1 12 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_12_0⟩
theorem z1_14 : cover 1 14 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_14_0⟩
theorem z1_15 : cover 1 15 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_15_0⟩
theorem z1_17 : cover 1 17 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_17_0⟩
theorem z1_18 : cover 1 18 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_18_0⟩
theorem z1_19 : cover 1 19 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_19_0⟩
theorem z1_20 : cover 1 20 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_20_0⟩
theorem z2_0 : cover 2 0 := by
  intro j
  by_cases h116 : j < 116
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 116)), by simp <;> omega, z2_0_0⟩
  by_cases h138 : j < 138
  · exact ⟨(fun j : ℕ => decide (116 ≤ j ∧ j < 138)), by simp <;> omega, z2_0_116⟩
  exact ⟨(fun j : ℕ => decide (138 ≤ j)), by simp <;> omega, z2_0_138⟩
theorem z2_2 : cover 2 2 := by
  intro j
  by_cases h113 : j < 113
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 113)), by simp <;> omega, z2_2_0⟩
  by_cases h124 : j < 124
  · exact ⟨(fun j : ℕ => decide (113 ≤ j ∧ j < 124)), by simp <;> omega, z2_2_113⟩
  by_cases h152 : j < 152
  · exact ⟨(fun j : ℕ => decide (124 ≤ j ∧ j < 152)), by simp <;> omega, z2_2_124⟩
  exact ⟨(fun j : ℕ => decide (152 ≤ j)), by simp <;> omega, z2_2_152⟩
theorem z2_3 : cover 2 3 := by
  intro j
  by_cases h111 : j < 111
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 111)), by simp <;> omega, z2_3_0⟩
  by_cases h118 : j < 118
  · exact ⟨(fun j : ℕ => decide (111 ≤ j ∧ j < 118)), by simp <;> omega, z2_3_111⟩
  by_cases h132 : j < 132
  · exact ⟨(fun j : ℕ => decide (118 ≤ j ∧ j < 132)), by simp <;> omega, z2_3_118⟩
  exact ⟨(fun j : ℕ => decide (132 ≤ j)), by simp <;> omega, z2_3_132⟩
theorem z2_11 : cover 2 11 := by
  intro j
  by_cases h151 : j < 151
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 151)), by simp <;> omega, z2_11_0⟩
  exact ⟨(fun j : ℕ => decide (151 ≤ j)), by simp <;> omega, z2_11_151⟩
theorem z2_12 : cover 2 12 := by
  intro j
  by_cases h171 : j < 171
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 171)), by simp <;> omega, z2_12_0⟩
  exact ⟨(fun j : ℕ => decide (171 ≤ j)), by simp <;> omega, z2_12_171⟩
theorem z2_14 : cover 2 14 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_14_0⟩
theorem z2_15 : cover 2 15 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_15_0⟩
theorem z2_16 : cover 2 16 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_16_0⟩
theorem z2_17 : cover 2 17 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_17_0⟩
theorem z2_110 : cover 2 110 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_110_0⟩
theorem z2_114 : cover 2 114 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_114_0⟩
theorem z2_115 : cover 2 115 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_115_0⟩

theorem all_cover (k i : ℕ) (hk : k = 1 ∨ k = 2) (hi : i < fcnt k) (hl : i ≤ lead k i) : cover k i := by
  have ids : ∀ k : Fin 3, k.val ≠ 0 → ∀ i : Fin (fcnt k), i.val ≤ lead k i → (k.val = 1 ∧ i.val = 0) ∨ (k.val = 1 ∧ i.val = 2) ∨ (k.val = 1 ∧ i.val = 3) ∨ (k.val = 1 ∧ i.val = 11) ∨ (k.val = 1 ∧ i.val = 12) ∨ (k.val = 1 ∧ i.val = 14) ∨ (k.val = 1 ∧ i.val = 15) ∨ (k.val = 1 ∧ i.val = 17) ∨ (k.val = 1 ∧ i.val = 18) ∨ (k.val = 1 ∧ i.val = 19) ∨ (k.val = 1 ∧ i.val = 20) ∨ (k.val = 2 ∧ i.val = 0) ∨ (k.val = 2 ∧ i.val = 2) ∨ (k.val = 2 ∧ i.val = 3) ∨ (k.val = 2 ∧ i.val = 11) ∨ (k.val = 2 ∧ i.val = 12) ∨ (k.val = 2 ∧ i.val = 14) ∨ (k.val = 2 ∧ i.val = 15) ∨ (k.val = 2 ∧ i.val = 16) ∨ (k.val = 2 ∧ i.val = 17) ∨ (k.val = 2 ∧ i.val = 110) ∨ (k.val = 2 ∧ i.val = 114) ∨ (k.val = 2 ∧ i.val = 115) := by decide +kernel
  have h := ids ⟨k, by omega⟩ (by simp <;> omega) ⟨i,hi⟩ hl
  dsimp only at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z1_0
  · exact z1_2
  · exact z1_3
  · exact z1_11
  · exact z1_12
  · exact z1_14
  · exact z1_15
  · exact z1_17
  · exact z1_18
  · exact z1_19
  · exact z1_20
  · exact z2_0
  · exact z2_2
  · exact z2_3
  · exact z2_11
  · exact z2_12
  · exact z2_14
  · exact z2_15
  · exact z2_16
  · exact z2_17
  · exact z2_110
  · exact z2_114
  · exact z2_115
