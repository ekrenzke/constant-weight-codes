import LP24
namespace Rook

/-- A decision tree for evaluating dual covers. `node t w l r` counts weight `w`
for mask `t`, skips subtree `l` when `t` is absent, and always visits `r`.
Skipping arbitrary terms is sound because weights are nonnegative. -/
inductive Cover24 where
  | leaf (cs : List (ℕ × ℕ))
  | node (t w : ℕ) (l r : Cover24)

namespace Cover24

def coeff : Cover24 → List (ℕ × ℕ)
  | leaf cs => cs
  | node t w l r => (t,w) :: (coeff l ++ coeff r)

def score (a : ℕ) : Cover24 → ℕ
  | leaf cs => lpScore a cs
  | node t w l r => (if t &&& a == t then w + score a l else 0) + score a r

private theorem score_append (a : ℕ) (l r : List (ℕ × ℕ)) :
    lpScore a (l ++ r) = lpScore a l + lpScore a r := by
  induction l with
  | nil => simp [lpScore]
  | cons x l ih => cases x; simp [lpScore, ih, Nat.add_assoc]

theorem lower (a : ℕ) (d : Cover24) : d.score a ≤ lpScore a d.coeff := by
  induction d with
  | leaf cs => exact Nat.le_refl _
  | node t w l r hl hr =>
    simp only [score, coeff, lpScore, score_append]
    split <;> omega

theorem sound {L C : Code} {arcs : List ℕ} (h : Arc24 L C)
    (ha : ∀ w ∈ C, mask w ∈ arcs) (scale : ℕ) (d : Cover24)
    (cost : lpCost (lpCap24 L) d.coeff < scale * (65 + 1))
    (ok : arcs.all (fun a => decide (scale ≤ d.score a)) = true) : False := by
  apply lpSound24 h ha scale d.coeff
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true cost, ?_⟩
  simp only [List.all_eq_true, decide_eq_true_eq] at ok ⊢
  exact fun a ha => (ok a ha).trans (lower a d)

end Cover24
-- Split kernel computations to bound peak memory.
theorem splitDual24 (ls : List ℕ) (n : ℕ) (f : ℕ → Bool)
    (h : ((ls.drop n).take 100).all f = true)
    (t : (ls.drop (n + 100)).all f = true) : (ls.drop n).all f = true := by
  rw [← List.take_append_drop 100 (ls.drop n), List.all_append, h, List.drop_drop, t]
  rfl

end Rook
