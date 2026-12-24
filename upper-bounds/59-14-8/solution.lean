import Regular59
import Valid58
import Large58
import More58
import One58
import Four58
import Five58
open Finset
namespace P58

lemma mkDesign (R : Row → Finset Pt) (lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1) (reg : ∀ x, (R x).card = 8) :
    Nonempty Design := by
  let T := fun y => univ.filter (fun x => y ∈ R x)
  have h (x y) : y ∈ R x ↔ x ∈ T y := by simp [T]
  have dual : ∀ x y, x ≠ y → (T x ∩ T y).card ≤ 1 := by
    intro y z hne
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    simp [T] at ha hb
    exact hne (card_le_one.mp (lin a b hab) _ (mem_inter.mpr ⟨ha.1,hb.1⟩)
      _ (mem_inter.mpr ⟨ha.2,hb.2⟩))
  have ht (y : Pt) : (T y).card ≤ 8 := by
    let u := fun x => (R x).erase y
    have hd : (↑(T y) : Set Row).PairwiseDisjoint u := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro z hza hzb
      exact (mem_erase.mp hza).1 (card_le_one.mp (lin a b hab) _ (mem_inter.mpr
        ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
        (mem_inter.mpr ⟨(h a y).mpr ha, (h b y).mpr hb⟩))
    have hcard (x) (hx : x ∈ T y) : (u x).card = 7 := by
      rw [show u x = (R x).erase y from rfl, card_erase_of_mem ((h x y).mpr hx), reg]
    have hlt := card_le_univ ((T y).biUnion u)
    rw [card_biUnion hd, sum_congr rfl hcard, sum_const] at hlt
    simp [Pt] at hlt
    omega
  exact ⟨⟨R,T,h,reg,ht,lin,dual⟩⟩

theorem design_of_code (C : Finset (Finset Pt)) (hc : CWBounds.IsCode 59 14 8 C)
    (h : 58 ≤ C.card) : Nonempty Design := by
  obtain ⟨D, hd, he⟩ := exists_subset_card_eq h
  let e : Row ≃ D := (Fintype.equivFinOfCardEq (by simpa using he)).symm
  let R := fun i => (e i).val
  have hm i : R i ∈ C := hd (e i).property
  have hr i := hc.1 _ (hm i)
  apply mkDesign R _ hr
  intro a b hab
  have hne : R a ≠ R b := fun h => hab (e.injective (Subtype.ext h))
  have ht := (hc.2 _ (hm a) _ (hm b) hne).trans (card_union_le _ _)
  have h1 := card_sdiff_add_card_inter (R a) (R b)
  have h2 := card_sdiff_add_card_inter (R b) (R a)
  rw [inter_comm] at h2
  rw [hr] at h1 h2
  omega


namespace Design
variable (P : Design)

lemma extend (hm : P.low.card = 8) (hs : ∀ i ∈ P.low, P.low.erase i ⊆ P.gap i) : False := by
  have hl (x : Row) : (P.low ∩ P.R x).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    by_contra he
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    have h := hs i hi (mem_erase.mpr ⟨Ne.symm he,hj⟩)
    exact disjoint_left.mp (mem_filter.mp h).2.2 ((P.inc x i).mp hi') ((P.inc x j).mp hj')
  let B : Pt → Finset Pt := Fin.lastCases P.low P.R
  have hb : ∀ x, (B x).card = 8 := by
    intro x; refine Fin.lastCases ?_ (fun i => ?_) x
    · simpa only [B,Fin.lastCases_last] using hm
    · simpa [B] using P.row i
  have lin : Configuration.Linear B := by
    intro x y
    revert y
    refine Fin.lastCases ?_ (fun i => ?_) x
    · intro y; refine Fin.lastCases ?_ (fun j => ?_) y
      · simp
      · intro _; simpa only [B,Fin.lastCases_last,Fin.lastCases_castSucc] using hl j
    · intro y; refine Fin.lastCases ?_ (fun j => ?_) y
      · intro _; simpa only [B,Fin.lastCases_last,Fin.lastCases_castSucc,inter_comm] using hl i
      · intro h; simpa [B] using P.lin i j (fun e => h (congrArg Fin.castSucc e))
  obtain ⟨Q⟩ := Configuration.mkPlane B lin hb
  exact Q.impossible

lemma eight (hm : P.low.card = 8) (hd : P.M.det = 0) : False := by
  have hu : ∀ i ∈ P.low, P.d i = 1 := by
    have h : ∑ i ∈ P.low, P.d i = ∑ _i ∈ P.low, 1 := by
      rw [sum_subset (subset_univ P.low) (by intro i _ hi; simpa [low] using hi)]
      simp [hm, P.sum_d]
    have hle (i) (hi : i ∈ P.low) : 1 ≤ P.d i := (mem_filter.mp hi).2
    intro i hi; exact ((sum_eq_sum_iff_of_le hle).mp h.symm i hi).symm
  by_cases h : ∑ i ∈ P.low, (P.gap i ∩ P.low).card ≤ 53
  · exact P.more hm hu h hd
  by_cases h' : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54
  · exact P.oneCovered hm hu h' hd
  have hle (i) (hi : i ∈ P.low) : (P.gap i ∩ P.low).card ≤ 7 := by have := P.max_counts i hi; omega
  have he : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = ∑ _i ∈ P.low, 7 := by
    have he := sum_le_sum hle
    obtain ⟨k,hk⟩ := P.gap_even
    simp only [sum_const,smul_eq_mul,hm] at he ⊢
    omega
  apply P.extend hm; intro i hi j hj
  have he' := (sum_eq_sum_iff_of_le hle).mp he i hi
  have hc := P.max_counts i hi
  by_contra hn
  have hp : 0 < (P.low \ insert i (P.gap i)).card := card_pos.mpr
    ⟨j,mem_sdiff.mpr ⟨(mem_erase.mp hj).2, by simp [hn,(mem_erase.mp hj).1]⟩⟩
  omega

include P in
theorem impossible : False := by
  by_cases h : 6 ≤ P.low.card
  · exact P.eight (P.large h P.squareM.1) P.squareM.1
  generalize hm : P.low.card = m at h
  obtain ⟨Z,hz⟩ := P.valid hm (by omega)
  interval_cases m
  · have := Z.tot; simp at this
  · have hs := hz.2 0
    let : IsEmpty {j : Fin 1 // j ≠ 0} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
    rw [Matrix.det_isEmpty,show Z.X = 0 by simp [Plan.X,Z.ad]] at hs
    norm_num at hs
  · exact Z.small2 hz
  · exact Z.small3 hz
  · exact Z.small4 hz
  · exact Z.small5 hz
end Design
end P58

theorem solution : CWBounds.UpperBound 59 14 8 57 := by
  intro C hc
  by_contra hn
  obtain ⟨P⟩ := P58.design_of_code C hc (by omega)
  exact P.impossible

#print axioms solution
