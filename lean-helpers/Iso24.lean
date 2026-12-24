import Map24
namespace Rook
open Finset
namespace Iso
set_option linter.style.longLine false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

def perm (c : ℕ) (x : Y) : Y := ⟨(c >>> (5*x.val)) % 32 % 23, by omega⟩

def place (c : ℕ) (w : List Y) : ℕ := w.foldr (fun x t => 2^(perm c x).val ||| t) 0

def target (k : Fin 3) (s : ℕ) : List ℕ :=
  gridMs24 k ++ (((cand24 k).zipIdx.filter fun t => s.testBit t.2).map Prod.fst)

def valid (k : Fin 3) (p : ℕ × Fin 5 × ℕ × ℕ) : Bool :=
  let (s,j,c,d) := p
  (List.finRange 23).all (fun x => perm c (perm d x) == x) &&
    (source24 j).all fun w => (target k s).contains (place c w)

lemma src (j : Fin 5) : model24 j = ((source24 j).map List.toFinset).toFinset := by
  fin_cases j <;> decide +kernel

lemma grid (k : Fin 3) : ((gridMs24 k).map unmask).toFinset = grid24 k := by
  fin_cases k <;> decide +kernel

lemma cert (k : Fin 3) : (certs24 k).map Prod.fst = sols24 k := by
  fin_cases k <;> decide +kernel

lemma bits (s : Finset ℕ) (i : ℕ) : (∑ j ∈ s, 2^j : ℕ).testBit i = true ↔ i ∈ s := by
  suffices ∀ n (w : Finset ℕ), (∀ j ∈ w, j < n) → (∑ j ∈ w, 2^j : ℕ) < 2^n ∧
      ((∑ j ∈ w, 2^j : ℕ).testBit i = true ↔ i ∈ w) from
    (this (s.sup id + 1) s (fun j h => Nat.lt_succ_of_le (le_sup (f := id) h))).2
  intro n
  induction n with
  | zero =>
    intro w hw
    have : w = ∅ := eq_empty_of_forall_notMem fun x h => Nat.not_lt_zero _ (hw x h)
    simp [this]
  | succ n ih =>
    intro w hw
    by_cases hn : n ∈ w
    · obtain ⟨lt,b⟩ := ih (w.erase n) (by
        intro j hj
        obtain ⟨ne,e⟩ := mem_erase.mp hj
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (hw j e)) ne)
      rw [← add_sum_erase _ _ hn]
      constructor
      · rw [pow_succ]; omega
      · rw [show 2^n + (∑ j ∈ w.erase n, 2^j : ℕ) = 2^n ||| (∑ j ∈ w.erase n, 2^j : ℕ) by
              simpa using Nat.two_pow_add_eq_or_of_lt lt 1]
        simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, b, mem_erase]
        grind
    · obtain ⟨lt,b⟩ := ih w (fun j hj => lt_of_le_of_ne (Nat.le_of_lt_succ (hw j hj)) (by grind))
      exact ⟨lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),b⟩

lemma placed (c : ℕ) (w : List Y) (y : Y) :
    y ∈ unmask (place c w) ↔ ∃ x ∈ w, perm c x = y := by
  induction w with
  | nil => simp [unmask, place]
  | cons x w ih =>
    rw [show place c (x::w) = 2^(perm c x).val ||| place c w from rfl]
    simp only [unmask, mem_filter, mem_univ, true_and, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj, List.mem_cons] at ih ⊢
    grind

lemma mem {L : Code} (k : Fin 3) (h : grid24 k ⊆ L) (s : Finset ℕ)
    (eq : L \ grid24 k = s.image (fun i => unmask ((cand24 k)[i]?.getD 0)))
    (a : ℕ) (ha : a ∈ target k (∑ j ∈ s, 2^j)) : unmask a ∈ L := by
  rcases List.mem_append.mp ha with hg|hg
  · apply h
    rw [← grid k]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,hg,rfl⟩)
  obtain ⟨⟨b,i⟩,ht,rfl⟩ := List.mem_map.mp hg
  obtain ⟨hi,hb⟩ := List.mem_filter.mp ht
  have e : (cand24 k)[i]? = some b := List.mem_zipIdx_iff_getElem?.mp hi
  apply (sdiff_subset : L \ grid24 k ⊆ L)
  rw [eq]
  exact mem_image.mpr ⟨i,(bits s i).mp hb,by simp [e]⟩

lemma checked (k : Fin 3) : (certs24 k).all (valid k) = true := by
  fin_cases k <;> decide +kernel

end Iso

/-- Each completed clique has one of five forms, up to permutation of the 23 points.
`certs24` gives the model index and two point permutations packed in 5-bit fields. -/
theorem iso24 {L : Code} (_p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L) (s : Finset ℕ)
    (_hs : s.card = 12) (eq : L \ grid24 k = s.image (fun i => unmask ((cand24 k)[i]?.getD 0)))
    (hm : (∑ i ∈ s, 2^i) ∈ sols24 k) : ∃ j : Fin 5, Rel24 L (model24 j) := by
  rw [← Iso.cert k] at hm
  obtain ⟨⟨a,j,c,d⟩,hm,ha⟩ := List.mem_map.mp hm
  change a = _ at ha
  subst a
  have hv := List.all_eq_true.mp (Iso.checked k) _ hm
  unfold Iso.valid at hv
  obtain ⟨hp,ht⟩ := Bool.and_eq_true _ _ |>.mp hv
  have bij : Function.Bijective (Iso.perm c) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
    exact fun y => ⟨Iso.perm d y, eq_of_beq (List.all_eq_true.mp hp y (List.mem_finRange y))⟩
  let e : Equiv.Perm Y := Equiv.ofBijective (Iso.perm c) bij
  refine ⟨j,e,?_⟩
  intro A hA
  rw [Iso.src j, List.mem_toFinset] at hA
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hA
  have hw' := List.all_eq_true.mp ht w hw
  rw [show w.toFinset.map e.toEmbedding = unmask (Iso.place c w) by
    ext y
    simp only [Iso.placed, mem_map, List.mem_toFinset]
    rfl]
  exact Iso.mem k h s eq _ (List.contains_iff_mem.mp hw')

#print axioms iso24
end Rook
