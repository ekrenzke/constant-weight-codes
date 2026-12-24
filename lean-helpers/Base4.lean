import Bound23
namespace Rook
open Finset

/-- Link at a saturated vertex with four low neighbours. `b` has deficit two,
`A` consists of three points with deficit one, `H` is the set of full points.
`miss z` for a full point `z` is the unique low point missing it. -/
structure Base4 where
  b : Y
  A : Word
  H : Word
  line : Code
  miss : Y → Y
  a3 : A.card = 3
  h18 : H.card = 18
  ba : b ∉ A
  bh : b ∉ H
  ah : Disjoint A H
  l21 : line.card = 21
  size : ∀ W ∈ line, W.card = 5
  sub : ∀ W ∈ line, W ⊆ insert b (A ∪ H)
  uniq : ∀ {W T : Word} {i j : Y}, W ∈ line → T ∈ line → i ∈ W → i ∈ T → j ∈ W → j ∈ T → i ≠ j → W = T
  db : (line.filter (b ∈ ·)).card = 3
  da : ∀ i ∈ A, (line.filter (i ∈ ·)).card = 4
  dh : ∀ z ∈ H, (line.filter (z ∈ ·)).card = 5
  aa : ∀ {W : Word} {i j : Y}, W ∈ line → i ∈ W → j ∈ W → i ∈ A → j ∈ A → i = j
  both : ∀ i ∈ A, ∃ W ∈ line, b ∈ W ∧ i ∈ W
  hh : ∀ i ∈ H, ∀ j ∈ H, ∃ W ∈ line, i ∈ W ∧ j ∈ W
  ml : ∀ z ∈ H, miss z ∈ insert b A
  mb : (H.filter (miss · = b)).card = 9
  ma : ∀ i ∈ A, (H.filter (miss · = i)).card = 3
  hit : ∀ z ∈ H, ∀ i ∈ insert b A, (∃ W ∈ line, i ∈ W ∧ z ∈ W) ↔ miss z ≠ i

end Rook
