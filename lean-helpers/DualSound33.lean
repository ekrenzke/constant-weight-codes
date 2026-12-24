import DualSearch33
namespace P33.Z
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem cut_bit (m a j : ℕ) : (cut m a).testBit j = true ↔ m.testBit j = true ∧ a.testBit j = false := by
  rw [cut,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp

theorem remove_bit (m i j : ℕ) : (remove m i).testBit j = true ↔ m.testBit j = true ∧ i ≠ j := by
  simp [remove,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp [Nat.testBit_two_pow]

def part (X : Finset ℕ) (s : ℕ) := X.filter fun j => s.testBit j = true

theorem part_all {X : Finset ℕ} {s : ℕ} (h : ∀ j ∈ X, s.testBit j = true) : part X s = X :=
  filter_true_of_mem h

theorem part_remove {X : Finset ℕ} {s i : ℕ} (h : i ∉ X) : part X (remove s i) = part X s := by
  ext j; simp only [part,mem_filter,remove_bit]; grind

theorem small_sound (P : ℕ → ℕ) (f n w : ℕ) (Y : Finset ℕ)
    (pl : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (P i).testBit j = true)
    (yw : ∀ j ∈ Y, w.testBit j = true) (sz : n ≤ Y.card)
    (h : small P f n w = true) : False := by
  induction f generalizing n w Y with
  | zero => simp [small] at h
  | succ f ih =>
    by_cases hn : n = 0
    · simp [small,hn] at h
    have wn : w ≠ 0 := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Y.card by omega)
      rintro rfl; simpa using yw j hj
    rw [small,ite_eq_right (by simpa),ite_eq_right (by simpa)] at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    let i := pick w
    by_cases hi : i ∈ Y
    · have zz := card_erase_of_mem hi
      refine ih (n-1) _ (Y.erase i) ?_ ?_ (by omega) h₂
      · exact fun a ha b hb => pl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      intro j hj
      obtain ⟨he,hj⟩ := mem_erase.mp hj
      simp [Nat.testBit_and,remove_bit,yw j hj,← show i = pick w from rfl,he.symm, pl i hi j hj he.symm]
    · refine ih n _ Y pl ?_ sz h₁
      intro j hj; rw [remove_bit]; exact ⟨yw j hj,show i ≠ j by grind⟩

-- The search must succeed on all possible first branch choices. We can
-- therefore shard the calculation without re-proving a coloring bound.
def Covers (H : (ℕ → Bool) → Bool) := ∀ j, ∃ G, G j = true ∧ H G = true

-- Color k independent sets greedily. The remaining search set s still
-- hits every sufficiently large clique. t is the pool of vertices that
-- could still join the color being formed.
def Inv (X : Finset ℕ) (n k s t : ℕ) : Prop :=
  if n ≤ 5 then part X s = X ∧ k = 0 ∧ t = 0
  else k < (part X s).card ∧ (k+1 < (part X s).card ∨ ∀ j ∈ X, t.testBit j = false)

theorem sound (A C P : ℕ → ℕ) (f n m w k s t : ℕ) (X Y : Finset ℕ)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (A i).testBit j = true)
    (cp : ∀ i ∈ X, ∀ j ∈ Y, (C i).testBit j = true)
    (pl : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (P i).testBit j = true)
    (xm : ∀ j ∈ X, m.testBit j = true) (yw : ∀ j ∈ Y, w.testBit j = true)
    (sz : n ≤ X.card+1 ∨ n ≤ X.card+Y.card) (sx : n ≤ X.card+5) (pos : 0 < n)
    (inv : Inv X n k s t) (h : Covers (fail A C P f n m w k s t)) : False := by
  induction f generalizing n m w k s t X with
  | zero => obtain ⟨G,_,h⟩ := h 0; simp [fail] at h
  | succ f ih =>
    by_cases hn : n = 1
    · obtain ⟨G,_,h⟩ := h 0; simp [fail,hn] at h
    by_cases ns : s = 0
    · subst s
      have hx : part X 0 = ∅ := by simp [part]
      by_cases nl : n ≤ 5
      · have hX : X = ∅ := by simp [Inv,nl,hx] at inv; exact inv.1.symm
        subst X; simp at sz
        obtain ⟨G,_,h⟩ := h 0
        simp [fail,hn,nl] at h
        exact small_sound P _ n w Y pl yw (by omega) h
      simp [Inv,nl,hx] at inv
    by_cases nt : t ≠ 0
    · have nl : ¬n ≤ 5 := by intro nl; simp [Inv,nl,nt] at inv
      rw [Inv,if_neg nl] at inv
      obtain ⟨ct,co⟩ := inv
      let i := pick t
      let s' := cut s (t &&& 2^i)
      let t' := cut (remove t i) (A i)
      have h' : Covers (fail A C P f n m w k s' t') := by
        intro j; obtain ⟨G,hG,he⟩ := h j
        refine ⟨G,hG,?_⟩; rw [fail] at he; simpa [hn,ns,nt] using he
      refine ih n m w k s' t' X cl cp xm yw sz sx pos ?_ h'
      rw [Inv,if_neg nl]
      have sub : (part X s).erase i ⊆ part X s' := by
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        obtain ⟨hj,hb⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,(cut_bit ..).mpr ⟨hb,by simp [Nat.testBit_and,hne.symm]⟩⟩
      by_cases hi : i ∈ X ∧ t.testBit i = true
      · have cc := co.resolve_right (by intro h; simpa [hi.2] using h i hi.1)
        have hh := card_le_card sub
        rw [card_erase_eq_ite] at hh
        refine ⟨by split at hh <;> omega, .inr ?_⟩
        intro j hj
        by_cases he : i = j
        · simp [t',cut_bit,←Bool.not_eq_true,remove_bit,he]
        simp [t',←Bool.not_eq_true,cut_bit]; exact fun _ => cl i hi.1 j hj he
      · have hh : part X s' = part X s := by
          ext j
          simp only [part,s',mem_filter,cut_bit,Nat.testBit_and,Nat.testBit_two_pow]
          by_cases he : i = j
          · subst j; by_cases hx : i ∈ X <;> simp_all only [false_and,not_false_eq_true,decide_true, Bool.and_true, and_true, true_and, Bool.not_eq_true]
          simp [he]
        refine ⟨hh.symm ▸ ct, ?_⟩
        rw [hh]; refine co.imp_right fun hh j hj => ?_
        simp [t',←Bool.not_eq_true,cut_bit,remove_bit,hh j hj]
    have ht := not_ne_iff.mp nt; subst t
    by_cases nk : k ≠ 0
    · have nl : ¬n ≤ 5 := by intro nl; simp [Inv,nl,nk] at inv
      rw [Inv,if_neg nl] at inv
      refine ih n m w (k-1) s s X cl cp xm yw sz sx pos ?_ ?_
      · rw [Inv,if_neg nl]; exact ⟨by omega, .inl (by omega)⟩
      intro j; obtain ⟨G,hG,he⟩ := h j
      refine ⟨G,hG,?_⟩; rw [fail] at he; simpa [hn,ns,nk] using he
    have hk := not_ne_iff.mp nk; subst k
    let i := pick s
    let r := remove m i &&& A i
    by_cases hi : i ∈ X
    · have inr : ∀ j ∈ X.erase i, r.testBit j = true := by
        intro j hj
        obtain ⟨he,hj⟩ := mem_erase.mp hj
        simp [r,Nat.testBit_and,remove_bit,he.symm,xm j hj]; exact cl i hi j hj he.symm
      have zz := card_erase_of_mem hi
      refine ih (n-1) r (w &&& C i) (n-7) r 0 (X.erase i) ?_ ?_ inr ?_ (by omega) (by omega) (by omega) ?_ ?_
      · exact fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      · exact fun a ha => cp a (mem_of_mem_erase ha)
      · intro j hj; simp [Nat.testBit_and, yw j hj, cp i hi j hj]
      · rw [Inv,part_all inr]; split
        · exact ⟨rfl, by omega, rfl⟩
        exact ⟨by omega,.inr (by simp)⟩
      intro j; obtain ⟨G,hG,he⟩ := h i
      refine ⟨fun _ => true,rfl,?_⟩
      rw [fail] at he; simp [hn,ns,← show i = pick s from rfl,hG] at he; exact he.2
    refine ih n (remove m i) w 0 (remove s i) 0 X cl cp ?_ yw sz sx pos ?_ ?_
    · intro j hj; rw [remove_bit]; exact ⟨xm j hj,by grind⟩
    · rwa [Inv,part_remove hi,← Inv]
    intro j; obtain ⟨G,hG,he⟩ := h j
    refine ⟨G,hG,?_⟩; rw [fail] at he; simp [hn,ns] at he; exact he.1

theorem tailbit {i j n k : ℕ} (h : j < n) (hl : i ≤ lead k j) (hne : i ≠ j) :
    (tails k i n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tails,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : j = n
    · subst n; right; simp [hl,hne,Nat.testBit_two_pow]
    exact .inl (ih (by omega))

theorem noDual (k : ℕ) (hc : ∀ i, i < fcnt k → i ≤ lead k i → cover k i)
    (X Y : Finset ℕ) (sx : 10 ≤ X.card) (sz : 14 ≤ X.card ∨ 15 ≤ X.card+Y.card)
    (leadX : ∀ i ∈ X, ∃ a ∈ X, a ≤ lead k i)
    (bound : ∀ i ∈ X, i < fcnt k)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (ff k i).testBit j = true)
    (cp : ∀ i ∈ X, ∀ j ∈ Y, (fp k i).testBit j = true)
    (pl : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (pp k i).testBit j = true) : False := by
  have hX : X.Nonempty := card_pos.mp (by omega)
  let i := X.min' hX
  have hi := X.min'_mem hX
  have hl (j) (hj : j ∈ X) : i ≤ lead k j := by
    obtain ⟨a,ha,e⟩ := leadX j hj
    exact (X.min'_le a ha).trans e
  let m := tails k i (fcnt k) &&& ff k i
  have inr : ∀ j ∈ X.erase i, m.testBit j = true := by
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    simp only [m,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨tailbit (bound j hj) (hl j hj) ne.symm, cl i hi j hj ne.symm⟩
  have c : (X.erase i).card = X.card - 1 := card_erase_of_mem hi
  refine sound (ff k) (fp k) (pp k) 1600 14 m (fp k i) 8 m 0 (X.erase i) Y ?_ ?_ pl inr (cp i hi) (by omega) (by omega) (by decide) ?_ (hc i (bound i hi) (hl i hi))
  · exact fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  · exact fun a ha => cp a (mem_of_mem_erase ha)
  rw [Inv,if_neg (by decide),part_all inr]
  exact ⟨by omega,.inr (by simp)⟩

#print axioms noDual
