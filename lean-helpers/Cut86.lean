import Arc86
import LP24
namespace Rook
open Finset SmallLeave

def clash86 (x y : ℕ) : Bool :=
  let z := x &&& y
  let t := z &&& (z-1)
  t &&& (t-1) != 0

def cutAll86 : List ℕ → Bool
  | [] => true
  | x::xs => xs.all (clash86 x) && cutAll86 xs

lemma clash_sound86 (a b : Word) (h : clash86 (mask a) (mask b)) : 3 ≤ #(a ∩ b) := by
  let z := mask a &&& mask b
  let t := z &&& (z-1)
  let u := t &&& (t-1)
  have hu : u ≠ 0 := bne_iff_ne.mp h
  have f : u ≤ t-1 := Nat.and_le_right
  have g : t ≤ z-1 := Nat.and_le_right
  have aux (x : ℕ) (hx : x ≠ 0) (s : Word) (e : x = mask s) :
      ∃ s' : Word, x &&& (x-1) = mask s' ∧ #s' < #s := by
    let s' := bits24 (x &&& (x-1))
    have sub : s' ⊆ s := by
      intro i hi
      apply (bit_mask _ _).mp
      rw [← e]
      have p : (x &&& (x-1)).testBit i.val = true := (mem_filter.mp hi).2
      rw [Nat.testBit_and] at p
      exact (Bool.and_eq_true _ _ |>.mp p).1
    have eq : x &&& (x-1) = mask s' := by
      apply Nat.eq_of_testBit_eq; intro i
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hp
        have p := hp
        rw [Nat.testBit_and,e] at p
        obtain ⟨j,hj,rfl⟩ := (mask_iff _ _).mp (Bool.and_eq_true _ _ |>.mp p).1
        exact (bit_mask _ _).mpr (mem_filter.mpr ⟨mem_univ _,hp⟩)
      · intro hp
        obtain ⟨j,hj,rfl⟩ := (mask_iff _ _).mp hp
        exact (mem_filter.mp hj).2
    refine ⟨s',eq,card_lt_card ⟨sub,fun rev => ?_⟩⟩
    rw [Subset.antisymm sub rev,← e] at eq
    have : x &&& (x-1) ≤ x-1 := Nat.and_le_right
    omega
  have ez : z = mask (a ∩ b) := by
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    simp only [z,Nat.testBit_and,Bool.and_eq_true,mask_iff,mem_inter]
    grind [Fin.ext]
  obtain ⟨s,p,q⟩ := aux z (by omega) _ ez
  obtain ⟨v,r,m⟩ := aux t (by omega) s p
  obtain ⟨_,_,l⟩ := aux u hu v r
  omega

def cutStep86 (p : List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x::xs => p (xs.filter fun y => !clash86 x y) && cutStep86 p xs

def cutOK86 : ℕ → List ℕ → Bool
  | 0 => List.isEmpty
  | 1 => cutAll86
  | k+2 => cutStep86 (cutOK86 (k+1))

theorem cut86 {L C : Code} (h : Arc86 L C) (k : ℕ) (q : List ℕ) (hq : cutOK86 k q = true) :
    (C.filter fun w => q.contains (mask w)).card ≤ k := by
  have aux (a b : Word) (ha : a ∈ C) (hb : b ∈ C) (hc : clash86 (mask a) (mask b)) : a = b := by
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (clash_sound86 _ _ hc)
    have le := h.three s hc
    exact card_le_one.mp le a (mem_filter.mpr ⟨ha,hs.trans inter_subset_left⟩) b (mem_filter.mpr ⟨hb,hs.trans inter_subset_right⟩)
  induction k generalizing q with
  | zero =>
    cases q <;> simp_all [cutOK86]
  | succ k prev =>
    induction q with
    | nil => simp
    | cons x xs ih =>
      have hh : (∀ u ∈ xs, clash86 x u = true) ∨ cutOK86 k (xs.filter fun y => !clash86 x y) = true := by
        cases k with
        | zero => exact Or.inl (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hq).1)
        | succ k => exact Or.inr (Bool.and_eq_true _ _ |>.mp hq).1
      have ht : cutOK86 (k+1) xs := by
        cases k <;> exact (Bool.and_eq_true _ _ |>.mp hq).2
      by_cases hx : ∃ w ∈ C, mask w = x
      · obtain ⟨a,ha,rfl⟩ := hx
        let ys := xs.filter fun y => !clash86 (mask a) y
        have hy : cutOK86 k ys := by
          rcases hh with h|h
          · have hnil : ys = [] := by
              rw [List.eq_nil_iff_forall_not_mem]
              intro z hz
              obtain ⟨hz1,hz2⟩ := List.mem_filter.mp hz
              simp [h _ hz1] at hz2
            rw [hnil]
            match k with
            | 0 | 1 | _+2 => rfl
          · exact h
        refine le_trans (b := #(insert a (C.filter fun w => ys.contains (mask w)))) (card_le_card ?_)
          (le_trans (card_insert_le ..) (Nat.add_le_add_right (prev ys hy) 1))
        intro b hb
        simp only [mem_filter,List.contains_iff,List.mem_cons] at hb
        obtain ⟨hb,hb'⟩ := hb
        rcases hb' with he|he
        · apply mem_insert.mpr; left; ext i; simp [← bit_mask,he]
        by_cases hc : clash86 (mask a) (mask b)
        · exact mem_insert.mpr (Or.inl (aux _ _ ha hb hc).symm)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hb,List.contains_iff.mpr
            (List.mem_filter.mpr ⟨he,by simp [hc]⟩)⟩))
      · refine le_trans (card_le_card ?_) (ih ht)
        intro b hb
        simp only [mem_filter,List.contains_iff,List.mem_cons] at hb ⊢
        exact ⟨hb.1,hb.2.resolve_left (fun h => hx ⟨b,hb.1,h⟩)⟩
#print axioms cut86
end Rook
