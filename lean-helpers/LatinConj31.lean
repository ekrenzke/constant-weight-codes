import LatinNorm31

/-! The second row is a derangement sending 0 to 1. Up to simultaneous
conjugation by the 24 permutations fixing 0 and 1, there are five options. -/
namespace Cap31

def canonRows : List (List (Fin 6)) := [[1,2,3,4,5,0],[1,0,3,4,5,2],[1,2,3,0,5,4],
    [1,2,0,4,5,3],[1,0,3,2,5,4]]

def Canon (f : Fin 6 → Fin 6) := List.ofFn f ∈ canonRows

private def raw (a b c d e : Fin 6) : Fin 6 → Fin 6
  | 0 => 1
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e

private def names : Fin 24 → Fin 6 → Fin 6
  | 0 => ![0,1,2,3,4,5]
  | 1 => ![0,1,2,3,5,4]
  | 2 => ![0,1,2,4,3,5]
  | 3 => ![0,1,2,4,5,3]
  | 4 => ![0,1,2,5,3,4]
  | 5 => ![0,1,2,5,4,3]
  | 6 => ![0,1,3,2,4,5]
  | 7 => ![0,1,3,2,5,4]
  | 8 => ![0,1,3,4,2,5]
  | 9 => ![0,1,3,4,5,2]
  | 10 => ![0,1,3,5,2,4]
  | 11 => ![0,1,3,5,4,2]
  | 12 => ![0,1,4,2,3,5]
  | 13 => ![0,1,4,2,5,3]
  | 14 => ![0,1,4,3,2,5]
  | 15 => ![0,1,4,3,5,2]
  | 16 => ![0,1,4,5,2,3]
  | 17 => ![0,1,4,5,3,2]
  | 18 => ![0,1,5,2,3,4]
  | 19 => ![0,1,5,2,4,3]
  | 20 => ![0,1,5,3,2,4]
  | 21 => ![0,1,5,3,4,2]
  | 22 => ![0,1,5,4,2,3]
  | _ => ![0,1,5,4,3,2]

private def invIdx : Fin 24 → Fin 24
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 12
  | 9 => 18
  | 10 => 13
  | 11 => 19
  | 12 => 8
  | 13 => 10
  | 14 => 14
  | 15 => 20
  | 16 => 16
  | 17 => 22
  | 18 => 9
  | 19 => 11
  | 20 => 15
  | 21 => 21
  | 22 => 17
  | _ => 23

private theorem namesInv : ∀ k i, names (invIdx k) (names k i) = i := by decide +kernel
private theorem invNames : ∀ k i, names k (names (invIdx k) i) = i := by decide +kernel
private def rename (k : Fin 24) : Equiv.Perm (Fin 6) :=
  ⟨names k, names (invIdx k), namesInv k, invNames k⟩
private theorem fixed : ∀ k, rename k 0 = 0 ∧ rename k 1 = 1 := by decide +kernel

private abbrev ok (a b c d e : Fin 6) := ∃ k, List.ofFn
  (fun i => names k (raw a b c d e (names (invIdx k) i))) ∈ canonRows

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem covers : ∀ a : Fin 6, a ≠ 1 → ∀ b : Fin 6, b ≠ 1 → b ≠ 2 → b ≠ a →
    ∀ c : Fin 6, c ≠ 1 → c ≠ 3 → c ≠ a → c ≠ b →
    ∀ d : Fin 6, d ≠ 1 → d ≠ 4 → d ≠ a → d ≠ b → d ≠ c →
    ∀ e : Fin 6, e ≠ 1 → e ≠ 5 → e ≠ a → e ≠ b → e ≠ c → e ≠ d → ok a b c d e := by
  unfold ok
  decide +kernel

private theorem derangement (f : Fin 6 → Fin 6) (hf : Function.Injective f)
    (h0 : f 0 = 1) (hn : ∀ i, f i ≠ i) : ∃ p : Equiv.Perm (Fin 6),
    p 0 = 0 ∧ p 1 = 1 ∧ Canon (fun i => p (f (p.symm i))) := by
  have n1 (i : Fin 6) (hi : i ≠ 0) : f i ≠ 1 := h0 ▸ hf.ne hi
  obtain ⟨k, hk⟩ := covers (f 1) (hn _) (f 2) (n1 _ (by decide)) (hn _) (hf.ne (by decide))
    (f 3) (n1 _ (by decide)) (hn _) (hf.ne (by decide)) (hf.ne (by decide))
    (f 4) (n1 _ (by decide)) (hn _) (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
    (f 5) (n1 _ (by decide)) (hn _) (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
    (hf.ne (by decide))
  have he : raw (f 1) (f 2) (f 3) (f 4) (f 5) = f := by
    funext i; fin_cases i; exact h0.symm; all_goals rfl
  rw [he] at hk
  exact ⟨rename k, (fixed k).1, (fixed k).2, hk⟩

theorem conjNorm (L : Fin 6 → Fin 6 → Fin 6) (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective fun i => L i j) (r : ∀ i, L 0 i = i) (c : ∀ i, L i 0 = i)
    (g : Good L 0 0) (n : ¬ Shared L) : ∃ M : Fin 6 → Fin 6 → Fin 6,
    (∀ i, Function.Injective (M i)) ∧ (∀ j, Function.Injective fun i => M i j) ∧
    (∀ i, M 0 i = i) ∧ (∀ i, M i 0 = i) ∧ Good M 0 0 ∧ ¬ Shared M ∧ Canon (M 1) := by
  have hn (j) : L 1 j ≠ j := by
    intro h
    exact (show (1 : Fin 6) ≠ 0 by decide) (hc j (h.trans (r j).symm))
  obtain ⟨p,p0,p1,hp⟩ := derangement (L 1) (hr 1) (c 1) hn
  have q0 : p.symm 0 = 0 := p.symm_apply_eq.mpr p0.symm
  have q1 : p.symm 1 = 1 := p.symm_apply_eq.mpr p1.symm
  let M := fun i j => p (L (p.symm i) (p.symm j))
  obtain ⟨good,bad⟩ := transport L p p p n
  refine ⟨M, fun i => p.injective.comp ((hr _).comp p.symm.injective),
    fun j => p.injective.comp ((hc _).comp p.symm.injective), ?_, ?_, ?_, bad, ?_⟩
  · intro i; simp [M,q0,r]
  · intro i; simp [M,q0,c]
  · have h := good 0 0 g
    rw [p0] at h; exact h
  · simp only [M,q1]; exact hp

#print axioms conjNorm
end Cap31
