import Base4
open Finset
namespace Rook.Base4
variable (P : Base4)

theorem away4 (W : Word) (hw : W ∈ P.line) :
    (P.line.filter (Disjoint W ·)).card = (if P.b ∈ W then 2 else 0) + (W ∩ P.A).card := by
  let F (i : Y) := (P.line.filter (i ∈ ·)).erase W
  have hd : (↑W : Set Y).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro T hta htb
    obtain ⟨ne,h⟩ := mem_erase.mp hta
    exact ne (P.uniq (mem_filter.mp h).1 hw (mem_filter.mp h).2 ha
      (mem_filter.mp (mem_erase.mp htb).2).2 hb hab)
  have hc (i) (hi : i ∈ W) : (F i).card + (if i = P.b then 2 else 0) +
      (if i ∈ P.A then 1 else 0) = 4 := by
    unfold F
    rw [card_erase_of_mem (mem_filter.mpr ⟨hw,hi⟩)]
    by_cases e : i = P.b
    · subst i; simp [P.db, P.ba]
    rcases mem_union.mp ((mem_insert.mp (P.sub W hw hi)).resolve_left e) with h|h
    · simp [e,h,P.da i h]
    · simp [e,P.dh i h, disjoint_left.mp P.ah.symm h]
  have he : P.line.filter (Disjoint W ·) = (P.line.erase W) \ W.biUnion F := by
    ext T
    by_cases h : T = W
    · subst T; simp [disjoint_self, ← card_eq_zero, P.size W hw]
    · by_cases ht : T ∈ P.line <;> simp [ht,h,F,disjoint_left]
  have hl : W.biUnion F ⊆ P.line.erase W := by
    intro T ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1, (mem_filter.mp (mem_erase.mp hi).2).1⟩
  rw [he,card_sdiff_of_subset hl,card_erase_of_mem hw,P.l21,card_biUnion hd]
  have h := sum_congr rfl hc
  rw [sum_add_distrib,sum_add_distrib,← card_filter,show W.filter (· ∈ P.A) = W ∩ P.A by ext; simp,
    sum_const,P.size W hw] at h
  simp at h
  omega

theorem miss4 {W T : Word} {z : Y} (hw : W ∈ P.line) (ht : T ∈ P.line)
    (hd : Disjoint W T) (hz : z ∈ P.H) (hm : z ∈ W) : P.miss z ∈ T := by
  by_contra hn
  have hh (i) (hi : i ∈ T) : ∃ U ∈ P.line, i ∈ U ∧ z ∈ U := by
    have h := P.sub T ht hi
    by_cases e : i ∈ P.H
    · exact P.hh i e z hz
    apply (P.hit z hz i (by simpa [e] using h)).mpr
    exact fun he => hn (he.symm ▸ hi)
  choose! f hf hi hz' using hh
  have hle : T.card ≤ ((P.line.filter (z ∈ ·)).erase W).card := by
    apply card_le_card_of_injOn f
    · intro i h
      exact mem_erase.mpr ⟨fun he => disjoint_left.mp hd (he ▸ hi i h) h,
        mem_filter.mpr ⟨hf i h,hz' i h⟩⟩
    · intro i h j g e
      by_contra ne
      have eq := P.uniq (hf i h) ht (hi i h) h (show j ∈ f i by rw [e]; exact hi j g) g ne
      exact disjoint_left.mp hd hm (eq ▸ hz' i h)
  rw [P.size T ht,card_erase_of_mem (mem_filter.mpr ⟨hw,hm⟩),P.dh z hz] at hle
  omega
end Rook.Base4
#print axioms Rook.Base4.away4
#print axioms Rook.Base4.miss4
