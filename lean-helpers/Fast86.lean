import Adj86
import Bit24
namespace Rook
open Finset SmallLeave
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Prep86
def rowsAux (q : List ℕ) (L : List ℕ) := L.foldr (fun x z => (z <<< 256) ||| adj86 q x) (0:ℕ)
def rows (q : List ℕ) := rowsAux q q
lemma rows_aux (q L : List ℕ) (i j : ℕ) (hi : i < L.length) (hj : j < q.length)
    (h : clash86 (L[i]?.getD 0) (q[j]?.getD 0) = false) : (rowsAux q L).testBit (i*256+j) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    change (((rowsAux q L) <<< 256) ||| adj86 q x).testBit _ = true
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [adj86_bit q x j hj h]
    | succ i =>
      have hz := ih i (by simpa using hi) h
      rw [Nat.testBit_shiftLeft]
      have le : 256 ≤ (i+1)*256+j := by omega
      rw [show (i+1)*256+j-256 = i*256+j by omega,hz]
      simp [le]
end Prep86

def fastRun86 (A : Nat) : Nat → Nat → Nat → Bool
| 0, _, _ => false
| f+1, z, r =>
  if r == 0 then false else
  if trim (r-1) z == 0 then true else
  let y := z &&& (z-1)
  let i := (z-y).log2
  fastRun86 A f (y &&& (A >>> (i*256))) (r-1) && fastRun86 A f y r

theorem fastSound86 (A f z r : Nat) (s : Finset Nat)
    (hit : ∀ i ∈ s, z.testBit i)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A >>> (i*256)).testBit j)
    (h : fastRun86 A f z r = true) : s.card < r := by
  induction f generalizing z r s with
  | zero => simp [fastRun86] at h
  | succ f ih =>
    rw [fastRun86] at h
    by_cases hr0 : r = 0
    · simp [hr0] at h
    by_contra! hsize
    have hnz := trim_nonzero (r-1) z s hit (by omega)
    simp only [beq_iff_eq, hr0, hnz, ↓reduceIte, Bool.and_eq_true] at h
    let y := z &&& (z-1)
    let i := (z-y).log2
    by_cases hi : i ∈ s
    · have hh := ih _ _ (s.erase i) (fun j hj => by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        rw [Nat.testBit_and,keep (hit j hj) hne,he i hi j hj hne.symm];rfl)
        (fun j hj k hk => he j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)) h.1
      rw [card_erase_of_mem hi] at hh
      omega
    · exact (not_lt_of_ge hsize) (ih y r s (fun j hj => keep (hit j hj) (by rintro rfl; contradiction)) he h.2)

def fastOK86 (k : ℕ) (q : List ℕ) := fastRun86 (Prep86.rows q) (q.length+1) (2^q.length-1) (k+1)

theorem fast86 {L C : Code} (h : Arc86 L C) (k : ℕ) (q : List ℕ) (hq : fastOK86 k q = true) :
    (C.filter fun w => q.contains (mask w)).card ≤ k := by
  let T := C.filter fun w => q.contains (mask w)
  let f (w : Word) := q.idxOf (mask w)
  have lt (w) (hw : w ∈ T) : f w < q.length := List.idxOf_lt_length_of_mem (by simpa using (mem_filter.mp hw).2)
  have eq (w) (hw : w ∈ T) : q[f w]?.getD 0 = mask w := by
    rw [List.getElem?_eq_getElem (lt w hw)]
    exact List.getElem_idxOf (lt w hw)
  have inj : Set.InjOn f T := by
    intro x hx y hy e
    have he := eq x hx
    rw [e,eq y hy] at he
    ext i; simp only [← bit_mask,he]
  change #T ≤ _
  rw [← card_image_of_injOn inj]
  apply Nat.le_of_lt_succ; refine fastSound86 _ _ _ (k+1) _ ?_ ?_ hq
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    simp [lt w hw]
  intro i hi j hj hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  rw [Nat.testBit_shiftRight]
  apply Prep86.rows_aux q q _ _ (lt _ ha) (lt _ hb)
  rw [eq _ ha,eq _ hb]
  by_contra! hc
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (clash_sound86 a b (by simpa using hc))
  apply hn; congr 1
  exact card_le_one.mp (h.three s hc) a (mem_filter.mpr ⟨(mem_filter.mp ha).1,hs.trans inter_subset_left⟩)
    b (mem_filter.mpr ⟨(mem_filter.mp hb).1,hs.trans inter_subset_right⟩)
#print axioms fast86
end Rook
