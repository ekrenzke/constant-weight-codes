import CandDefs24
open Finset SmallLeave
namespace Rook
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem grid24_card (k : Fin 3) : (grid24 k).card = 10 := by
  fin_cases k <;> decide +kernel
lemma grid24_cent (k : Fin 3) : deg (grid24 k) {21} = 5 ∧ deg (grid24 k) {22} = 5 := by
  fin_cases k <;> decide +kernel


lemma fullCellBit {x : ℕ} (h : x < 22) : (4194303 : ℕ).testBit x = true := by
  change (2^22 - 1 : ℕ).testBit x = true
  generalize 22 = n at *; simp [h]

lemma shiftCellEq (n k : ℕ) : ((n >>> k)%2 == 1) = n.testBit k := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

private def allowCell (i : ℕ) : List ℕ → ℕ
| [] => 4194303
| v :: vs => if (v >>> i)%2 == 1 then
             allowCell i vs &&& (4194303 ^^^ v) else allowCell i vs

def cellScan (ms arcs : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
| 0, k, _, t, _ => k != 0 || arcs.contains t
| n+1, k, m, t, l =>
    if k == 0 then arcs.contains t else if m == 0 || n+1 < k then true else
    cellScan ms arcs n k m t l && ((m >>> n)%2 == 0 ||
      cellScan ms arcs n (k-1) (m &&& allowCell n ms &&& (2^n-1)) (t+2^n) (n::l))


private lemma allowCell_bit {w : Word} (x y : Y) (h : x.val < 22) (e : x < y)
    (hx : x ∈ w) (hy : y ∈ w) {ms : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 1) :
    (allowCell y.val ms).testBit x.val = true := by
  induction ms with
  | nil => exact fullCellBit h
  | cons v vs ih =>
    obtain ⟨a,rfl,ha⟩ := hs v (by simp)
    have p := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    rw [allowCell]
    split
    · next hh =>
        simp only [shiftCellEq,bit_mask] at hh
        have ne : x ∉ a := by
          intro nh
          have sb : ({x,y} : Word) ⊆ w ∩ a := by
            simp [insert_subset_iff, hx,hy,nh,hh]
          have ht := (card_le_card sb).trans ha
          simp [e.ne] at ht
        have q : (mask a).testBit x.val = false := Bool.eq_false_iff.mpr (fun g => ne ((bit_mask _ _).mp g))
        simp [Nat.testBit_and,Nat.testBit_xor,p,fullCellBit h,q]
    · exact p


lemma cellScan_aux {w : Word} {ms arcs : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 1)
    (n m t : ℕ) (l : List ℕ) (S : Word) (sb : S ⊆ w) (hn : n ≤ 22)
    (hb : ∀ x ∈ S, x.val < n ∧ m.testBit x.val = true)
    (hl : ∀ j ∈ l, ∃ z ∈ w, z.val = j ∧ n ≤ z.val)
    (ht : t + mask S = mask w)
    (chk : cellScan ms arcs n S.card m t l = true) : mask w ∈ arcs := by
  induction n generalizing S m t l with
  | zero =>
    have h : S = ∅ := eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ (hb _ hx).1
    subst S
    simp [mask] at ht
    rw [show mask w = t from ht.symm]; simpa [cellScan] using chk
  | succ n ih =>
    rw [cellScan] at chk
    split at chk
    · next hh =>
        have h : S = ∅ := by simpa using hh
        subst S; simp [mask] at ht
        rw [show mask w = t from ht.symm]; simpa using chk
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
        · have h1 : (m >>> n)%2 = 1 := by simpa [← shiftCellEq,val] using (hb _ hy).2
          simp only [h1, Bool.false_or, Nat.reduceBEq] at hi
          have he : (S.erase y).card = S.card-1 := card_erase_of_mem hy
          rw [← he] at hi
          apply ih _ _ _ (S.erase y) ((erase_subset _ _).trans sb) (by omega) _ _ _ hi
          · intro x hx
            obtain ⟨ne,mem⟩ := mem_erase.mp hx
            obtain ⟨lt,bit⟩ := hb x mem
            have xy : x.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => ne (Fin.ext e))
            have ok := allowCell_bit x y (lt_of_lt_of_le lt hn) xy (sb mem) (sb hy) hs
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


private def gm24 (k : Fin 3) : List ℕ := (List.finRange 5).map (fun i => mask (grow k i)) ++
    (List.finRange 5).map (fun i => mask (gcol k i))

private theorem checked24 (k : Fin 3) : cellScan (gm24 k) (cand24 k) 21 5 4194303 0 [] = true := by
  fin_cases k <;> decide +kernel

theorem cand24_lt {L : Code} (p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L) (w : Word)
    (hw : w ∈ L \ grid24 k) (x : Y) (hx : x ∈ w) : x.val < 21 := by
  by_contra! hg
  have hd : deg (grid24 k) {x} = 5 := by
    have : x = 21 ∨ x = 22 := by rw [Fin.ext_iff, Fin.ext_iff]; change x.val = 21 ∨ x.val = 22; omega
    rcases this with rfl|rfl
    · exact (grid24_cent k).1
    · exact (grid24_cent k).2
  have ht : deg (grid24 k) {x} < deg L {x} := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ h, fun ht => (mem_sdiff.mp hw).2 ?_⟩
    exact (mem_filter.mp (ht (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,singleton_subset_iff.mpr hx⟩))).1
  exact not_lt_of_ge (p.high x) (hd ▸ ht)

theorem mem_cand24 {L : Code} (p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L) (w : Word)
    (hw : w ∈ L \ grid24 k) : mask w ∈ cand24 k := by
  obtain ⟨hwL,hnw⟩ := mem_sdiff.mp hw
  have chk := checked24 k
  rw [← p.size w hwL] at chk
  apply cellScan_aux _ _ _ _ _ w (Subset.refl _) (by decide) _ (by simp) (zero_add _) chk
  · intro v hv
    have prep (a : Word) (ha : a ∈ grid24 k) : #(w ∩ a) ≤ 1 :=
      p.sep w hwL a (h ha) (by rintro rfl; contradiction)
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact ⟨_,rfl,prep _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact ⟨_,rfl,prep _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩
  · intro x hx
    have hlt := cand24_lt p k h w hw x hx
    exact ⟨hlt,fullCellBit (by omega)⟩
#print axioms mem_cand24
end Rook
