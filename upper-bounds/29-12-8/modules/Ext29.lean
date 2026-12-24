import LoBit29
open Finset
namespace K8
namespace Ext24
set_option maxHeartbeats 1000000

def penalty (E : Nat → Nat) (i j : Nat) :=
  Bool.rec (motive := fun _ => Nat) 1 0 (Nat.beq i j || (E i).testBit j)

def addList (f : Nat → Nat) : List Nat → Nat :=
  List.rec 0 (fun i _ r => Nat.add (f i) r)

def total (E : Nat → Nat) (P : List Nat) := addList (fun i => addList (penalty E i) P) P

theorem add_eq (f : Nat → Nat) (P : List Nat) (h : P.Nodup) :
    addList f P = ∑ i ∈ P.toFinset, f i := by
  induction P with
  | nil => simp; rfl
  | cons i P ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,sum_insert (by simpa)]
    exact congrArg (f i + ·) (ih b)

theorem total_eq (E : Nat → Nat) (P : List Nat) (h : P.Nodup) :
    total E P = ∑ i ∈ P.toFinset, ∑ j ∈ P.toFinset,
      if i = j ∨ (E i).testBit j = true then 0 else 1 := by
  rw [total,add_eq _ P h]; apply sum_congr rfl; intro i _
  rw [add_eq _ P h]; apply sum_congr rfl; intro j _
  by_cases hi : i = j <;> cases he : (E i).testBit j <;>
    simp [penalty,show Nat.beq i j = decide (i = j) by apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq],he,hi]

-- If a solution remains, at least k bits of t are set.
def dropBits (k t : Nat) := Nat.rec (motive := fun _ => Nat) t (fun _ q => del q) k

theorem enough (k t : Nat) (P : List Nat) (S : Finset Nat)
    (hc : S.card > P.length + k) (ht : ∀ i ∈ S, i ∉ P → t.testBit i = true) :
    dropBits k t ≠ 0 := by
  induction k generalizing P t with
  | zero =>
    intro he
    change t = 0 at he; subst t
    have hs : S ⊆ P.toFinset := by
      intro i hi; rw [List.mem_toFinset]; by_contra h; simpa using ht i hi h
    have hh := (card_le_card hs).trans (List.toFinset_card_le P); omega
  | succ k ih =>
    have h0 : t ≠ 0 := by
      intro he; subst t
      have hs : S ⊆ P.toFinset := by
        intro i hi; rw [List.mem_toFinset]; by_contra h; simpa using ht i hi h
      have hh := (card_le_card hs).trans (List.toFinset_card_le P); omega
    have step : dropBits (k+1) t = dropBits k (del t) := by
      clear ih; induction k with
      | zero => rfl
      | succ k ih => exact congrArg del (ih (by omega))
    rw [step]; apply ih (del t) (Nat.log2 (low24 t) :: P) (by simp; omega)
    intro i hi h; rw [del_bit h0]; simp at h; exact ⟨ht i hi h.2,Ne.symm h.1⟩

-- A run out of fuel never certifies a contradiction.
def visit (E C : Nat → Nat) (n : Nat) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool)
    (fun _ _ _ => false)
    (fun _ prev k t P =>
      Bool.rec
        (Nat.beq (dropBits (Nat.sub k 1) t) 0 ||
          (prev (Nat.sub k 1) (Nat.land (del t) (C (Nat.log2 (low24 t)))) (Nat.log2 (low24 t) :: P) && prev k (del t) P))
        (Nat.ble 9 (total E P)) (Nat.beq k 0)) n

theorem sound (E C : Nat → Nat) (n k t : Nat) (P : List Nat) (S : Finset Nat)
    (h : visit E C n k t P = true) (hp : P.Nodup) (hs : P.toFinset ⊆ S)
    (hc : S.card = P.length + k) (ht : ∀ i ∈ S, i ∉ P → t.testBit i = true)
    (hC : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (C i).testBit j = true)
    (hb : (∑ i ∈ S, ∑ j ∈ S, if i = j ∨ (E i).testBit j = true then 0 else 1 : Nat) ≤ 8) : False := by
  induction n generalizing k t P with
  | zero => exact Bool.false_ne_true h
  | succ n ih =>
    cases k with
    | zero =>
      change Nat.ble 9 (total E P) = true at h
      have he := eq_of_subset_of_card_le hs (by rw [hc,List.toFinset_card_of_nodup hp]; omega)
      rw [Nat.ble_eq,total_eq E P hp,he] at h
      omega
    | succ k =>
      change (Nat.beq (dropBits k t) 0 ||
        (visit E C n k (del t &&& C (Nat.log2 (low24 t))) (Nat.log2 (low24 t) :: P) && visit E C n (k+1) (del t) P)) = true at h
      have h0 : t ≠ 0 := enough 0 t P S (by omega) ht
      have hk := enough k t P S (by omega) ht
      simp only [Bool.or_eq_true,Nat.beq_eq,hk,false_or,Bool.and_eq_true] at h
      by_cases ha : Nat.log2 (low24 t) ∈ S ∧ Nat.log2 (low24 t) ∉ P
      · refine ih k _ _ h.1 (List.nodup_cons.mpr ⟨ha.2,hp⟩) ?_ (by simp; omega) ?_
        · rw [List.toFinset_cons]; exact insert_subset ha.1 hs
        · intro i hi h; simp at h
          rw [Nat.testBit_and,Bool.and_eq_true,del_bit h0]
          exact ⟨⟨ht i hi h.2,Ne.symm h.1⟩,hC _ ha.1 i hi (Ne.symm h.1)⟩
      · refine ih _ _ _ h.2 hp hs hc ?_
        intro i hi h; rw [del_bit h0]; exact ⟨ht i hi h,fun (he : Nat.log2 (low24 t) = i) => ha (he.symm ▸ And.intro hi h)⟩
end Ext24

def extTest (E C : Nat → Nat) (t : Nat) (P : List Nat) : Bool := Ext24.visit E C 128 4 t P

theorem extTest_sound (E C : Nat → Nat) (t : Nat) (P : List Nat) (S : Finset Nat)
    (h : extTest E C t P = true) (hp : P.Nodup) (hs : P.toFinset ⊆ S)
    (hc : S.card = P.length + 4) (ht : ∀ i ∈ S, i ∉ P → t.testBit i = true)
    (hC : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (C i).testBit j = true)
    (hb : (∑ i ∈ S, ∑ j ∈ S, if i = j ∨ (E i).testBit j = true then 0 else 1 : Nat) ≤ 8) : False :=
  Ext24.sound E C 128 4 t P S h hp hs hc ht hC hb
end K8
#print axioms K8.extTest_sound
