import Model24
open Finset
namespace Rook.Check24
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def allowPair (i j : ℕ) : List ℕ → ℕ
| [] => 8388607
| v :: vs => if (v >>> i)%2 == 1 && (v >>> j)%2 == 1 then
             allowPair i j vs &&& (8388607 ^^^ v) else allowPair i j vs

def allowNext (ms : List ℕ) (i : ℕ) : List ℕ → ℕ
| [] => 8388607
| j :: l => allowPair i j ms &&& allowNext ms i l

/-- Search by high bits to avoid scanning the entire arc list at each leaf. -/
def lookup (arcs : List (List ℕ)) (t : ℕ) := (arcs[t >>> 17]?.getD []).contains t

lemma lookup_sound {arcs : List (List ℕ)} {t : ℕ} (h : lookup arcs t = true) : t ∈ arcs.flatten := by
  unfold lookup at h
  cases e : arcs[t >>> 17]? with
  | none => simp [e] at h
  | some l =>
    rw [e] at h
    exact List.mem_flatten.mpr ⟨l, List.mem_of_getElem? e, by simpa using h⟩

def arcScan (ms : List ℕ) (arcs : List (List ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
| 0, k, _, t, _ => k != 0 || lookup arcs t
| n+1, k, m, t, l =>
    if k == 0 then lookup arcs t else if m == 0 || n+1 < k then true else
    arcScan ms arcs n k m t l && ((m >>> n)%2 == 0 ||
      arcScan ms arcs n (k-1) (m &&& allowNext ms n l &&& (2^n-1)) (t+2^n) (n::l))

lemma fullBit {x : ℕ} (h : x < 23) : (8388607 : ℕ).testBit x = true := by
  change (2^23 - 1 : ℕ).testBit x = true
  generalize 23 = n at *; simp [h]

lemma shiftEq (n k : ℕ) : ((n >>> k)%2 == 1) = n.testBit k := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

lemma allowPair_bit {w : Word} (x y z : Y) (h : x.val < 23) (e : x < y) (f : y < z)
    (hx : x ∈ w) (hy : y ∈ w) (hz : z ∈ w) {ms : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 2) :
    (allowPair y.val z.val ms).testBit x.val = true := by
  induction ms with
  | nil => exact fullBit h
  | cons v vs ih =>
    obtain ⟨a,rfl,ha⟩ := hs v (by simp)
    have p := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    rw [allowPair]
    split
    · next hh =>
        simp only [Bool.and_eq_true,shiftEq,bit_mask] at hh
        have ne : x ∉ a := by
          intro nh
          have sb : ({x,y,z} : Word) ⊆ w ∩ a := by
            simp [insert_subset_iff, hx,hy,hz,nh,hh.1,hh.2]
          have ht := (card_le_card sb).trans ha
          simp [e.ne, f.ne, (e.trans f).ne] at ht
        have q : (mask a).testBit x.val = false := Bool.eq_false_iff.mpr (fun g => ne ((bit_mask _ _).mp g))
        simp [Nat.testBit_and,Nat.testBit_xor,p,fullBit h,q]
    · exact p

lemma allowNext_bit {w : Word} (x y : Y) (h : x.val < 23) (e : x < y)
    (hx : x ∈ w) (hy : y ∈ w) {ms l : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 2)
    (hl : ∀ j ∈ l, ∃ z ∈ w, z.val = j ∧ y < z) :
    (allowNext ms y.val l).testBit x.val = true := by
  induction l with
  | nil => exact fullBit h
  | cons j l ih =>
    obtain ⟨z,hz,rfl,f⟩ := hl j (by simp)
    rw [allowNext, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨allowPair_bit x y z h e f hx hy hz hs, ih fun i hi => hl i (List.mem_cons_of_mem _ hi)⟩

lemma arcScan_aux {w : Word} {ms : List ℕ} {arcs : List (List ℕ)}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 2)
    (n m t : ℕ) (l : List ℕ) (S : Word) (sb : S ⊆ w) (hn : n ≤ 23)
    (hb : ∀ x ∈ S, x.val < n ∧ m.testBit x.val = true)
    (hl : ∀ j ∈ l, ∃ z ∈ w, z.val = j ∧ n ≤ z.val)
    (ht : t + mask S = mask w)
    (chk : arcScan ms arcs n S.card m t l = true) : mask w ∈ arcs.flatten := by
  induction n generalizing S m t l with
  | zero =>
    have h : S = ∅ := eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ (hb _ hx).1
    subst S
    simp [mask] at ht
    rw [show mask w = t from ht.symm]; apply lookup_sound; simpa [arcScan] using chk
  | succ n ih =>
    rw [arcScan] at chk
    split at chk
    · next hh =>
        have h : S = ∅ := by simpa using hh
        subst S; simp [mask] at ht
        rw [show mask w = t from ht.symm]; apply lookup_sound; simpa using chk
    next hnz =>
      split at chk
      · next h =>
          simp at h
          rcases h with hm|hc
          · subst m
            have he : S = ∅ := eq_empty_of_forall_notMem fun x hx => by simpa using (hb _ hx).2
            simp [he] at hnz
          · let p : S → Fin (n+1) := fun i => ⟨i.val.val,(hb _ i.property).1⟩
            have hpi : Function.Injective p := by
              intro i j e; exact Subtype.ext (Fin.ext (congrArg (fun z : Fin (n+1) => z.val) e))
            have := Fintype.card_le_of_injective p hpi
            simp at this; omega
      next =>
        obtain ⟨lo,hi⟩ := Bool.and_eq_true _ _ |>.mp chk
        let y : Y := ⟨n,by omega⟩
        have val : y.val = n := rfl
        by_cases hy : y ∈ S
        · have h1 : (m >>> n)%2 = 1 := by simpa [← shiftEq,val] using (hb _ hy).2
          simp only [h1, Bool.false_or, Nat.reduceBEq] at hi
          have he : (S.erase y).card = S.card-1 := card_erase_of_mem hy
          rw [← he] at hi
          apply ih _ _ _ (S.erase y) ((erase_subset _ _).trans sb) (by omega) _ _ _ hi
          · intro x hx
            obtain ⟨ne,mem⟩ := mem_erase.mp hx
            obtain ⟨lt,bit⟩ := hb x mem
            have xy : x.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => ne (Fin.ext e))
            have ok := allowNext_bit x y (lt_of_lt_of_le lt hn) xy (sb mem) (sb hy) (l:=l) hs (by
              intro j hj
              obtain ⟨z,hz,e,le⟩ := hl j hj
              exact ⟨z,hz,e,le⟩)
            rw [val] at ok
            simp [Nat.testBit_and,bit,ok,xy]
          · intro j hj
            rcases List.mem_cons.mp hj with rfl|hj
            · exact ⟨y,sb hy,rfl,le_rfl⟩
            obtain ⟨z,hz,e,le⟩ := hl j hj
            exact ⟨z,hz,e,by omega⟩
          · have e : mask S = 2^n + mask (S.erase y) := (add_sum_erase S (fun x => 2^x.val) hy).symm
            omega
        · apply ih _ _ _ S sb (by omega) _ _ ht lo
          · intro x hx
            exact ⟨lt_of_le_of_ne (Nat.le_of_lt_succ (hb x hx).1) (fun e => hy ((show x = y from Fin.ext e) ▸ hx)),(hb x hx).2⟩
          · intro j hj
            obtain ⟨z,hz,e,le⟩ := hl j hj
            exact ⟨z,hz,e,by omega⟩

lemma arcScan_sound {w : Word} {ms : List ℕ} {arcs : List ℕ} {buckets : List (List ℕ)} {model : Code}
    (hm : ∀ v ∈ ms, ∃ a ∈ model, mask a = v)
    (chk : buckets.flatten = arcs ∧ arcScan ms buckets 23 6 8388607 0 [] = true)
    (h : w.card = 6) (hw : ∀ a ∈ model, (w ∩ a).card ≤ 2) : mask w ∈ arcs := by
  obtain ⟨rfl,chk⟩ := chk
  rw [← h] at chk
  apply arcScan_aux _ _ _ _ _ w (Subset.refl _) le_rfl _ (by simp) (zero_add _) chk
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := hm _ hv
    exact ⟨a,rfl,hw a ha⟩
  · intro x hx
    exact ⟨x.isLt,fullBit x.isLt⟩
end Rook.Check24
#print axioms Rook.Check24.arcScan_sound
