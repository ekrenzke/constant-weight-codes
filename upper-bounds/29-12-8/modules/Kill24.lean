import Num29
open Finset
namespace K8
namespace Cut
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
def move (p : Equiv.Perm V) (a : ℕ) : List E → ℕ := List.rec 0 fun e _ r =>
  Bool.rec r (Nat.lor (2 ^ (swapE p e).val) r) (a.testBit e.val)
def moved (p : Equiv.Perm V) (a : Nat) := move p a (List.finRange 28)
theorem move_bit (p : Equiv.Perm V) (a : ℕ) (l : List E) (j : ℕ) :
    (move p a l).testBit j = true ↔ ∃ e ∈ l, a.testBit e.val = true ∧ (swapE p e).val = j := by
  induction l with
  | nil => change (0:ℕ).testBit j = true ↔ _; simp
  | cons e l ih =>
    change (Bool.rec (motive := fun _ => ℕ) (move p a l)
      (2^(swapE p e).val ||| move p a l) (a.testBit e.val)).testBit j = true ↔ _
    cases h : a.testBit e.val <;> simp [h,Nat.testBit_two_pow,ih]
theorem moved_eq (p : Equiv.Perm V) (s : Graph) :
    moved p (plain s) = plain (s.image (swapE p)) := by
  apply Nat.eq_of_testBit_eq
  intro i; apply Bool.eq_iff_iff.mpr
  rw [moved,move_bit,show plain (s.image (swapE p)) = mk Fin.val (s.image (swapE p)) from rfl,
    mk_bit Fin.val_injective]
  simp [mem_image,plain_bit]

def perm (w : Nat) :=
  let s := fun (i : V) => Equiv.swap i (⟨(w >>> (14 + 3*i.val)) % 8, Nat.mod_lt _ (by decide)⟩ : V)
  ((((((s 6).trans (s 5)).trans (s 4)).trans (s 3)).trans (s 2)).trans (s 1)).trans (s 0)
def earlier (a b s t : Nat) : Bool := Nat.blt s a || (Nat.beq s a && Nat.blt t b)
def bad (x y w : Nat) : Bool :=
  let t := moved (perm w) (mask (if w.testBit 12 then y else x))
  let r := moved (perm w) (mask (w % 4096))
  if w.testBit 13 then earlier (mask x) (mask y) r t else earlier (mask x) (mask y) t r

def forbidden (x y : Nat) : List Nat → Nat := List.rec 0 fun w _ m =>
   Bool.rec m (Nat.lor (2 ^ (w % 4096)) m) (bad x y w)
def allowed (x y : Nat) (l : List Nat) := Nat.xor (2^3507-1) (forbidden x y l)

theorem survives (x y z : Nat) (hz : z < 3507) (l : List Nat)
    (h : ∀ w, w % 4096 = z → bad x y w ≠ true) : (allowed x y l).testBit z = true := by
  have aux : (forbidden x y l).testBit z = false := by
    induction l with
    | nil => simp [forbidden]
    | cons w l ih =>
      change (Bool.rec (motive := fun _ => Nat) (forbidden x y l)
        (2^(w % 4096) ||| forbidden x y l) (bad x y w)).testBit z = false
      cases e : bad x y w
      · exact ih
      · have ne : w % 4096 ≠ z := fun f => h w f e
        simp [Nat.testBit_two_pow, ne, ih]
  simp [allowed,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,aux,hz]

theorem keeps {W : Finset Graph} {a b c : Graph} (A : good a) (B : good b) (C : good c)
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (ca : c ≠ a) (cb : c ≠ b)
    (m : ∀ i ∈ W, ∀ p : Equiv.Perm V, plain a ≤ plain (i.image (swapE p)))
    (n : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ p : Equiv.Perm V, i.image (swapE p) = a → plain b ≤ plain (j.image (swapE p)))
    (l : List Nat) : (allowed (num a) (num b) l).testBit (num c) = true := by
  apply survives _ _ _ (num_lt C)
  intro w hw
  have r (i : Graph) (hi : i ∈ W) (j : Graph) (hj : j ∈ W) (ne : i ≠ j) :
      earlier (plain a) (plain b) (plain (i.image (swapE (perm w)))) (plain (j.image (swapE (perm w)))) ≠ true := by
    intro zz
    simp only [earlier,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at zz
    rcases zz with (lt|⟨e,lt⟩)
    · exact (m i hi _).not_gt lt
    · exact (n i hi j hj ne _ (plain_inj e)).not_gt lt
  cases e : w.testBit 12 <;> cases f : w.testBit 13 <;>
    simp only [bad,e,f,Bool.false_eq_true,ite_false,ite_true,hw,num_plain A,num_plain B,num_plain C,moved_eq]
  · exact r a ha c hc ca.symm
  · exact r c hc a ha ca
  · exact r b hb c hc cb.symm
  · exact r c hc b hb cb
end Cut
end K8
