import Search33
namespace P33.Six
open C Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
-- X is a clique of n full permutations, with a further compatible permutation
-- in mask z. Require the latter only at leaves (without forcing disjointness).
def hunt (A B : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | f+1, z, n, m, k, s, t =>
    if s == 0 then true else if t != 0 then
      let i := pick t
      hunt A B f z n m k (cut s (t &&& 2^i)) (cut (remove t i) (A.getD i 0))
    else if k != 0 then hunt A B f z n m (k-1) s s
    else
      let i := pick s
      let r := remove m i &&& A.getD i 0
      hunt A B f z n (remove m i) 0 (remove s i) 0 &&
        (let w := z &&& B.getD i 0
         if n ≤ 1 then w == 0 else hunt A B f w (n-1) r (n-2) r 0)

def L := ders.map mask
def test (x : ℕ) :=
  let P := pool x
  let m := 2^P.length-1
  hunt (G P) (P.map (fun v => edges v L)) 400 (edges x L) 11 m 10 m 0

theorem hunt_sound (A B : List ℕ) (u z f n m k s t : ℕ) (X : Finset ℕ)
    (hz : z.testBit u = true) (hu : ∀ i ∈ X, (B.getD i 0).testBit u = true)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (A.getD i 0).testBit j = true)
    (xm : ∀ j ∈ X, m.testBit j = true) (sz : n ≤ X.card)
    (ct : k < (part X s).card)
    (co : k+1 < (part X s).card ∨ ∀ j ∈ X, t.testBit j = false)
    (h : hunt A B f z n m k s t = true) : False := by
  induction f generalizing z n m k s t X with
  | zero => simp [hunt] at h
  | succ f ih =>
    have ns : s ≠ 0 := by rintro rfl; simp [part] at ct
    rw [hunt,ite_eq_right (by simpa)] at h
    by_cases nt : t ≠ 0
    · rw [ite_eq_left (by simpa)] at h
      let i := pick t
      let s' := cut s (t &&& 2^i)
      let t' := cut (remove t i) (A.getD i 0)
      have sub : (part X s).erase i ⊆ part X s' := by
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        obtain ⟨hj,hb⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,(cut_bit ..).mpr ⟨hb,by simp [Nat.testBit_and,hne.symm]⟩⟩
      by_cases hi : i ∈ X ∧ t.testBit i = true
      · have cc := co.resolve_right (by intro h; simpa [hi.2] using h i hi.1)
        have hh := card_le_card sub
        rw [card_erase_eq_ite] at hh
        refine ih z n m k s' t' X hz hu cl xm sz (by split at hh <;> omega) (.inr ?_) h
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
        refine ih z n m k s' t' X hz hu cl xm sz (hh.symm ▸ ct) ?_ h
        rw [hh]; refine co.imp_right fun hh j hj => ?_
        simp [t',←Bool.not_eq_true,cut_bit,remove_bit,hh j hj]
    · have ht := not_ne_iff.mp nt; subst t
      rw [ite_eq_right (by simp)] at h
      by_cases nk : k ≠ 0
      · rw [ite_eq_left (by simpa)] at h
        exact ih z n m (k-1) s s X hz hu cl xm sz (by omega) (.inl (by omega)) h
      have hk := not_ne_iff.mp nk; subst k
      rw [ite_eq_right (by simp)] at h
      let i := pick s
      let r := remove m i &&& A.getD i 0
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      by_cases hi : i ∈ X
      · have inr : ∀ j ∈ X.erase i, r.testBit j = true := by
          intro j hj
          obtain ⟨he,hj⟩ := mem_erase.mp hj
          simp [r,Nat.testBit_and,remove_bit,he.symm,xm j hj]; exact cl i hi j hj he.symm
        have zz := card_erase_of_mem hi
        have he : (z &&& B.getD i 0).testBit u = true := by rw [Nat.testBit_and,hz,hu i hi]; rfl
        dsimp only at h₂
        split at h₂
        · rw [beq_iff_eq] at h₂; rw [h₂] at he; simp at he
        refine ih _ (n-1) r (n-2) r 0 (X.erase i) he (fun j hj => hu j (mem_of_mem_erase hj)) ?_ inr (by omega) ?_ (.inr (by simp)) h₂
        · exact fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
        rw [part_all inr]; omega
      · refine ih z n (remove m i) 0 (remove s i) 0 X hz hu cl ?_ sz ?_ (.inr (by simp)) h₁
        · intro j hj; rw [remove_bit]; exact ⟨xm j hj,by grind⟩
        rw [part_remove hi]; exact ct

end P33.Six
