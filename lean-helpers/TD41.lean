import Search33
/-
After fixing f₀ and f₁, we need four more permutations (false) and six
transversals (true). Each candidate is a 36-bit graph with a Boolean tag.
Within each family, disjointness forces every value at argument 0 to
occur exactly once. These ten outstanding requirements are the search
columns. Each column is a bitset of candidates, and m records candidates
compatible with previous choices. Branch on taking or not taking one
candidate in the first column. Soundness requires neither a correctness
proof for the branching heuristic nor a fuel estimate: exhaustion returns
false, which cannot certify nonexistence.
-/
namespace P41.TD
open P33.C
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev Tag := Bool × ℕ
def link (x y : Tag) : Bool := if x.1 == y.1 then (x.2 &&& y.2) == 0 else fits x.2 y.2
def has (t y : Tag) : Bool := (t.1 == y.1) && y.2.testBit t.2
def bits (p : Tag → Bool) : List Tag → ℕ
  | [] => 0
  | y::ys => (if p y then 1 else 0) ||| (bits p ys <<< 1)
def mat (P : List Tag) := P.map fun y => bits (link y) P
def sel (t : ℕ) := if t >>> 128 == 0 then pick t else 128 + pick (t >>> 128)
def dfs (A : List ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _+1, [], _ => false
  | n+1, t::ts, m =>
    let r := t &&& m
    if r == 0 then true else
      let i := sel r
      dfs A n ts (m &&& A.getD i 0) && dfs A n (remove t i :: ts) m
def test (P T : List Tag) := dfs (mat P) 300 (T.map (fun t => bits (has t) P)) (2^P.length-1)
def idc := code (Equiv.refl V)
def once (x y : ℕ) := (x &&& y != 0) && fits x y
def candidates (x : ℕ) :=
  (((ders.map mask).filter fun y => x &&& y == 0).map (Prod.mk false)) ++
  (((reps.map mask).filter fun y => once idc y && once x y).map (Prod.mk true))
def tags (x : ℕ) :=
  (((List.range 6).filter fun j => !(idc.testBit j || x.testBit j)).map (Prod.mk false)) ++
  ((List.range 6).map (Prod.mk true))
def checkTD (x : ℕ) := test (candidates x) (tags x)

theorem bits_spec (p : Tag → Bool) (P : List Tag) (j : ℕ) (hj : j < P.length) :
    (bits p P).testBit j = p P[j] := by
  induction P generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    cases j with
    | zero => cases he : p y <;> simp [bits,he]
    | succ j =>
      have hj' : j < ys.length := by simpa using hj
      rw [bits,Nat.testBit_or,Nat.testBit_shiftLeft]
      cases he : p y <;> simp [ih j hj',Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem dfs_sound (A : List ℕ) (n : ℕ) (ts : List ℕ) (m : ℕ) (I : List ℕ)
    (ht : List.Forall₂ (fun t i => t.testBit i = true) ts I)
    (hm : ∀ i ∈ I, m.testBit i = true)
    (ha : I.Pairwise (fun i j => (A.getD i 0).testBit j = true))
    (h : dfs A n ts m = true) : False := by
  induction n generalizing ts m I with
  | zero => simp [dfs] at h
  | succ n ih =>
    cases ht with
    | nil => simp [dfs] at h
    | @cons t i ts I ht hs =>
      have hi : (t &&& m).testBit i = true := by simp [Nat.testBit_and,ht,hm i (by simp)]
      have hn : t &&& m ≠ 0 := by intro e; simp [e] at hi
      simp only [dfs,beq_eq_false_iff_ne.mpr hn,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at h
      by_cases he : sel (t &&& m) = i
      · rw [he] at h
        obtain ⟨hl,hr⟩ := List.pairwise_cons.mp ha
        apply ih _ _ I hs _ hr h.1
        intro j hj; rw [Nat.testBit_and,hm j (by simp [hj]),hl j hj]; rfl
      exact ih _ _ _ (.cons ((remove_bit ..).mpr ⟨ht,he⟩) hs) hm ha h.2

theorem test_sound (P T : List Tag) (hn : T.Nodup) (w : Tag → Tag)
    (hw : ∀ t ∈ T, w t ∈ P ∧ has t (w t) = true)
    (hl : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → link (w t) (w u) = true)
    (h : test P T = true) : False := by
  have idx : ∀ t, ∃ i : ℕ, t ∈ T → ∃ hi : i < P.length, P[i] = w t := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (hw t ht).1
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  choose f hf using idx
  refine dfs_sound (mat P) 300 _ _ (T.map f) ?_ ?_ ?_ h
  · suffices ∀ S : List Tag, S ⊆ T → List.Forall₂ (fun t i : ℕ => t.testBit i = true)
        (S.map (fun t => bits (has t) P)) (S.map f) from this T (by simp)
    intro S
    induction S with
    | nil => exact fun _ => .nil
    | cons t ts ih =>
      intro sub
      have ht : t ∈ T := sub (by simp)
      obtain ⟨hi,e⟩ := hf t ht
      exact .cons (by rw [bits_spec _ _ _ hi,e]; exact (hw t ht).2) (ih (by grind))
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    simpa [Nat.testBit_two_pow_sub_one] using (hf t ht).choose
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ hn
  intro t u ht hu ne
  obtain ⟨hi,e⟩ := hf t ht
  obtain ⟨hj,d⟩ := hf u hu
  simpa [mat,List.getElem?_eq_getElem hi,bits_spec _ _ _ hj,e,d] using hl t ht u hu ne
end P41.TD
