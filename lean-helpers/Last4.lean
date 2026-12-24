import Frame4
import Dis4

namespace Rook.Frame4
open Finset
variable {P : Base4} (F : Frame4 P)

private def stripe (k t : Fin 3) : Word :=
  {F.a k, F.u k t, F.d 0 t, F.d 1 (t-k), F.d 2 (t-2*k)}

private lemma stripe_iff (k t i j : Fin 3) : F.d i j ∈ F.stripe k t ↔ t = j + i*k := by
  have ha : F.d i j ≠ F.a k := fun e => disjoint_left.mp P.ah (F.am k) (e ▸ F.dm i j)
  have hd (a b : Fin 3) : F.d i j = F.d a b ↔ i = a ∧ j = b :=
    ⟨fun e => F.di e, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [stripe, mem_insert, mem_singleton, ha, Ne.symm (F.ud k t i j), hd, false_or]
  clear hd ha
  revert k t i j
  decide +kernel

private lemma aAll (y : Y) (hy : y ∈ P.A) : ∃ k, F.a k = y := by
  have e : univ.image F.a = P.A := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => F.am i) (by rw [card_image_of_injective _ F.ai, P.a3]; decide)
  rw [← e, mem_image] at hy
  exact ⟨hy.choose, hy.choose_spec.2⟩

private lemma no_b {i j : Fin 3} {W : Word} (hw : W ∈ P.line) (hm : F.d i j ∈ W) : P.b ∉ W := by
  have hn (y) (hy : y ∈ P.A) : P.miss (F.d i j) ≠ y := by
    obtain ⟨k,rfl⟩ := F.aAll y hy
    apply (P.hit _ (F.dm i j) _ (mem_insert_of_mem hy)).mp
    exact ⟨_, F.rowA k (j+i*k), mem_insert_self .., (F.stripe_iff _ _ _ _).mpr rfl⟩
  intro hb
  have nb := (P.hit _ (F.dm i j) _ (mem_insert_self ..)).mp ⟨_, hw, hb, hm⟩
  exact hn _ ((mem_insert.mp (P.ml _ (F.dm i j))).resolve_left nb) rfl

private lemma no_a {i j : Fin 3} {W : Word} (hw : W ∈ P.line)
    (h1 : F.d i (j+1) ∈ W) (h2 : F.d i (j+2) ∈ W) : Disjoint W P.A := by
  apply disjoint_left.mpr
  intro y hy ha
  obtain ⟨k,rfl⟩ := F.aAll y ha
  let t := j+1+i*k
  have neq : F.a k ≠ F.d i (j+1) := fun e => disjoint_left.mp P.ah ha (e ▸ F.dm i _)
  have e : W = F.stripe k t := P.uniq hw (F.rowA k t) hy (mem_insert_self ..) h1
    ((F.stripe_iff k t _ _).mpr rfl) neq
  rw [e, F.stripe_iff] at h2
  have hh := add_right_cancel h2
  exact (show (1 : Fin 3) ≠ 2 by decide) (add_left_cancel hh)

private lemma get_u {i j : Fin 3} {W : Word} (hw : W ∈ P.line)
    (h1 : F.d i (j+1) ∈ W) (h2 : F.d i (j+2) ∈ W) (k : Fin 3) : F.u k (j+k*i) ∈ W := by
  have nb := F.no_b hw h1
  have na := F.no_a hw h1 h2
  have zero := P.away4 W hw
  rw [ite_eq_right nb, disjoint_iff_inter_eq_empty.mp na, card_empty, add_zero, card_eq_zero] at zero
  have hit : ¬ Disjoint W {P.b, F.a (k+1), F.u k 0, F.u k 1, F.u k 2} := by
    intro e
    have hm := mem_filter.mpr ⟨F.rowB k, e⟩
    rw [zero] at hm
    exact notMem_empty _ hm
  obtain ⟨y, hy, m⟩ := not_disjoint_iff.mp hit
  simp only [mem_insert, mem_singleton] at m
  obtain ⟨t,ht⟩ : ∃ t, F.u k t ∈ W := by
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact (nb hy).elim
    · exact (disjoint_left.mp na hy (F.am _)).elim
    · exact ⟨_,hy⟩
    · exact ⟨_,hy⟩
    · exact ⟨_,hy⟩
  have avoid (s) (hs : F.d i s ∈ W) : t ≠ s+i*k := by
    intro e
    have eq : W = F.stripe k t := P.uniq hw (F.rowA k t) ht
      (mem_insert_of_mem (mem_insert_self ..)) hs ((F.stripe_iff _ _ _ _).mpr e) (F.ud _ _ _ _)
    exact disjoint_left.mp na (eq.symm ▸ (show F.a k ∈ F.stripe k t from mem_insert_self ..)) (F.am k)
  have tri : ∀ t j i k : Fin 3, t ≠ j+1+i*k → t ≠ j+2+i*k → t = j+k*i := by decide +kernel
  rwa [← tri _ _ _ _ (avoid _ h1) (avoid _ h2)]

/-- Every two d-points in one row determine a line with no low points.
Thus this line must intersect each of the three lines through b, and the
stripes force the label of each intersection. -/
theorem last : F.Last := by
  intro i j
  obtain ⟨W, hw, h1, h2⟩ := P.hh _ (F.dm i (j+1)) _ (F.dm i (j+2))
  have h0 := F.get_u hw h1 h2 0
  have h3 := F.get_u hw h1 h2 1
  have h4 := F.get_u hw h1 h2 2
  rw [zero_mul, add_zero] at h0
  rw [one_mul] at h3
  have hd : F.d i (j+1) ≠ F.d i (j+2) := fun e =>
    (show (1 : Fin 3) ≠ 2 by decide) (add_left_cancel (F.di e).2)
  have du (a b c) : F.d i a ≠ F.u b c := Ne.symm (F.ud b c i a)
  have uu (a b c d) : F.u a b = F.u c d ↔ a = c ∧ b = d :=
    ⟨fun e => F.ui e, by rintro ⟨rfl,rfl⟩; rfl⟩
  suffices ({F.d i (j+1), F.d i (j+2), F.u 0 j, F.u 1 (j+i), F.u 2 (j+2*i)} : Word) = W by
    rwa [this]
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,h1,h2,h0,h3,h4]
  rw [P.size _ hw]
  simp [card_insert_of_notMem, hd, du, uu]

end Rook.Frame4
#print axioms Rook.Frame4.last
