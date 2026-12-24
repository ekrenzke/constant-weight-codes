import Ext29
namespace K8
open Finset
set_option maxHeartbeats 2000000

def branch24 (E C : Nat → Nat) (fuel : Nat) : Nat → Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → Bool) (fun _ _ _ _ => false)
    (fun _ go k s t P =>
      let i := lowIdx s
      Bool.rec (Nat.beq (Ext24.dropBits (Nat.sub k 1) s) 0 ||
        (go (Nat.sub k 1) (Nat.land (del s) (E i)) (Nat.land t (C i)) (i :: P) && go k (del s) t P))
        (extTest E C t P) (Nat.beq k 0)) fuel

def checkPair (E C : Nat → Nat) (x y allowed : Nat) : Bool :=
  let r := E x &&& E y &&& allowed
  branch24 E C 600 6 ((r >>> y) <<< y) (C x &&& C y) [x,y]

theorem branch24_sound (E C : Nat → Nat) (S T : Finset Nat)
    (hs : S.card = 12) (ht : T.card = 8) (hst : T ⊆ S)
    (hE : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (E i).testBit j = true)
    (hC : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (C i).testBit j = true)
    (hb : (∑ i ∈ S, ∑ j ∈ S, if i = j ∨ (E i).testBit j = true then 0 else 1 : Nat) ≤ 8)
    (f k s t : Nat) (P : List Nat)
    (h : branch24 E C f k s t P = true) (hp : P.Nodup) (hpT : P.toFinset ⊆ T)
    (hk : P.length + k = 8)
    (he : ∀ i ∈ T, i ∉ P → s.testBit i = true)
    (hc : ∀ i ∈ S, i ∉ P → t.testBit i = true) : False := by
  induction f generalizing k s t P with
  | zero => exact Bool.false_ne_true h
  | succ f ih =>
    cases k with
    | zero =>
      exact extTest_sound E C t P S h hp (hpT.trans hst) (by omega) hc hC hb
    | succ k =>
      change (Nat.beq (Ext24.dropBits k s) 0 ||
        (branch24 E C f k (del s &&& E (lowIdx s)) (t &&& C (lowIdx s)) (lowIdx s :: P) &&
        branch24 E C f (k+1) (del s) t P)) = true at h
      have h0 : s ≠ 0 := Ext24.enough 0 s P T (by omega) he
      have hn := Ext24.enough k s P T (by omega) he
      simp only [Bool.or_eq_true,Nat.beq_eq,hn,false_or,Bool.and_eq_true] at h
      by_cases ha : lowIdx s ∈ T ∧ lowIdx s ∉ P
      · refine ih k _ _ _ h.1 (List.nodup_cons.mpr ⟨ha.2,hp⟩) ?_ (by simp; omega) ?_ ?_
        · rw [List.toFinset_cons]; exact insert_subset ha.1 hpT
        · intro i hi hi'; simp at hi'
          rw [Nat.testBit_and,Bool.and_eq_true,del_bit h0]
          exact ⟨⟨he i hi hi'.2,Ne.symm hi'.1⟩,hE _ ha.1 i hi (Ne.symm hi'.1)⟩
        · intro i hi hi'; simp at hi'
          rw [Nat.testBit_and,Bool.and_eq_true]
          exact ⟨hc i hi hi'.2,hC _ (hst ha.1) i hi (Ne.symm hi'.1)⟩
      · refine ih _ _ _ _ h.2 hp hpT hk ?_ hc
        intro i hi hi'; rw [del_bit h0]; exact ⟨he i hi hi',fun h' => ha (h'.symm ▸ And.intro hi hi')⟩

theorem checkPair_sound (E C : Nat → Nat) (x y allowed : Nat) (S T : Finset Nat)
    (h : checkPair E C x y allowed = true)
    (hs : S.card = 12) (ht : T.card = 8) (hst : T ⊆ S)
    (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y) (hm : ∀ i ∈ T, i ≠ x → y ≤ i)
    (allow : ∀ i ∈ T, i ≠ x → i ≠ y → allowed.testBit i = true)
    (hE : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (E i).testBit j = true)
    (hC : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (C i).testBit j = true)
    (hb : (∑ i ∈ S, ∑ j ∈ S, if i = j ∨ (E i).testBit j = true then 0 else 1 : Nat) ≤ 8) : False := by
  unfold checkPair at h
  dsimp only at h
  refine branch24_sound E C S T hs ht hst hE hC hb _ _ _ _ _ h (by simp [hn]) (by simp [Finset.insert_subset_iff,hx,hy]) rfl ?_ ?_
  · intro i hi hi'; simp at hi'
    have hm' := hm i hi hi'.1
    rw [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.add_sub_of_le hm']
    simp [Nat.testBit_and,hm',hE _ hx i hi (Ne.symm hi'.1),hE _ hy i hi (Ne.symm hi'.2),allow i hi hi'.1 hi'.2]
  · intro i hi hi'; simp at hi'
    simp [Nat.testBit_and,hC _ (hst hx) i hi (Ne.symm hi'.1),hC _ (hst hy) i hi (Ne.symm hi'.2)]
end K8
#print axioms K8.checkPair_sound
