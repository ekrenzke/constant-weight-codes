import Base58

/-! With few low columns the leave on high columns is a matching.
The isolated vertices in this matching are also sparse. -/
open Finset
namespace P58.Design
variable (P : Design)

private theorem mh_high (i : Pt) : i ∈ P.high ↔ (P.T i).card = 8 := by
  have := P.col i
  simp [high, low, d]
  omega

private theorem mh_swap (A : Finset Row) (B : Finset Pt) :
    ∑ x ∈ A, (B ∩ P.R x).card = ∑ i ∈ B, (A ∩ P.T i).card := by
  simp_rw [← filter_mem_eq_inter, card_filter, P.inc]
  rw [sum_comm]

private theorem mh_avoid {α β : Type} [DecidableEq β] (F : α → Finset β) (A : Finset α)
    (B : Finset β) (h : ∀ x ∈ A, (B ∩ F x).card ≤ 1) :
    (A.filter (fun x => Disjoint B (F x))).card + ∑ x ∈ A, (B ∩ F x).card = A.card := by
  rw [card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ A, 1 := by
      apply sum_congr rfl
      intro x hx
      split
      · rename_i h'
        rw [disjoint_iff_inter_eq_empty.mp h', card_empty, add_zero]
      · rename_i h'
        have he : 0 < (B ∩ F x).card := card_pos.mpr <| by
          obtain ⟨i, hi, hj⟩ := not_disjoint_iff.mp h'
          exact ⟨i, mem_inter.mpr ⟨hi,hj⟩⟩
        have := h x hx
        omega
    _ = A.card := by simp

theorem twoGapHigh {i : Pt} (hi : i ∈ P.high) : (P.gap i).card = 2 := by
  have hh := (P.mh_high i).mp hi
  have h := mh_avoid P.T (univ.erase i) (P.T i)
    (fun j hj => P.dualLin i j (mem_erase.mp hj).1.symm)
  have he : (univ.erase i).filter (fun j => Disjoint (P.T i) (P.T j)) = P.gap i := by
    ext j; simp [gap, ne_comm]
  have hd (x) (hx : x ∈ P.T i) : (univ.erase i ∩ P.R x).card = 7 := by
    rw [show univ.erase i ∩ P.R x = (P.R x).erase i by ext; simp, card_erase_of_mem ((P.inc x i).mpr hx), P.row]
  rw [he, ← P.mh_swap, sum_congr rfl hd, card_erase_of_mem (mem_univ i)] at h
  simp [Pt,hh] at h
  omega

def pureRows := univ.filter (fun x => Disjoint P.low (P.R x))

private theorem mh_pure {x : Row} (hx : x ∈ P.pureRows) {i : Pt} (hi : i ∈ P.R x) :
    i ∈ P.high := by
  exact mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp (mem_filter.mp hx).2 h hi⟩

theorem matePure {x : Row} (hx : x ∈ P.pureRows) :
    ∃ y, Disjoint (P.R x) (P.R y) ∧ ∀ z, Disjoint (P.R x) (P.R z) → z = y := by
  have h := mh_avoid P.R (univ.erase x) (P.R x)
    (fun y hy => P.lin x y (mem_erase.mp hy).1.symm)
  have hd (i) (hi : i ∈ P.R x) : (univ.erase x ∩ P.T i).card = 7 := by
    rw [show univ.erase x ∩ P.T i = (P.T i).erase x by ext; simp, card_erase_of_mem ((P.inc x i).mp hi), (P.mh_high i).mp (P.mh_pure hx hi)]
  rw [P.mh_swap, sum_congr rfl hd, card_erase_of_mem (mem_univ x)] at h
  simp only [sum_const, smul_eq_mul, P.row] at h
  have hu : (univ : Finset Row).card = 58 := by simp [Row]
  rw [hu] at h
  have hyc := Nat.add_right_cancel (show _ + 8 * 7 = 1 + 8 * 7 from h)
  obtain ⟨y,hy⟩ := card_eq_one.mp hyc
  refine ⟨y, (mem_filter.mp (hy.symm ▸ mem_singleton_self y : y ∈ (univ.erase x).filter (fun z => Disjoint (P.R x) (P.R z)))).2, ?_⟩
  intro z hz
  have hn : z ≠ x := by
    rintro rfl
    have : P.R z = ∅ := by simpa using hz
    have := P.row z
    simp_all
  exact mem_singleton.mp (show z ∈ ({y} : Finset Row) by rw [← hy]; exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem_univ _⟩,hz⟩)

/-- Off a row, the number of rows through a high point avoiding the row
is the number of points on it missed by that high point. -/
theorem avoidEq {i : Pt} (hi : i ∈ P.high) {x : Row} (hx : i ∉ P.R x) :
    ((P.T i).filter (fun y => Disjoint (P.R x) (P.R y))).card = (P.gap i ∩ P.R x).card := by
  have h := mh_avoid P.R (P.T i) (P.R x)
    (fun y hy => P.lin x y (by rintro rfl; exact hx ((P.inc _ _).mpr hy)))
  have h' := mh_avoid P.T (P.R x) (P.T i)
    (fun j hj => P.dualLin i j (by rintro rfl; contradiction))
  have he : (P.R x).filter (fun j => Disjoint (P.T i) (P.T j)) = P.gap i ∩ P.R x := by
    ext j
    simp [gap, and_comm, and_left_comm]
    grind
  rw [he, P.row] at h'
  rw [P.mh_swap, (P.mh_high i).mp hi] at h
  omega

/-- High points lie on many pure rows, more if isolated. -/
theorem pureThrough {i : Pt} (hi : i ∈ P.high) :
    (P.gap i ∩ P.low).card + 8 ≤ (P.pureRows ∩ P.T i).card + P.low.card := by
  have he : P.pureRows ∩ P.T i = (P.T i).filter (fun x => Disjoint P.low (P.R x)) := by
    ext; simp [pureRows,and_comm]
  have hi' := (mem_sdiff.mp hi).2
  have h := mh_avoid P.T P.low (P.T i)
    (fun j hj => P.dualLin i j (by rintro rfl; contradiction))
  have hs : P.low.filter (fun j => Disjoint (P.T i) (P.T j)) = P.gap i ∩ P.low := by
    ext j; simp [gap]; grind
  rw [hs, ← P.mh_swap] at h
  have hb : 8 ≤ ((P.T i).filter (fun x => Disjoint P.low (P.R x))).card + ∑ x ∈ P.T i, (P.low ∩ P.R x).card := by
    rw [card_filter, ← sum_add_distrib, ← (P.mh_high i).mp hi]
    calc
      _ = ∑ _x ∈ P.T i, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        split
        · omega
        · rename_i hn
          obtain ⟨j,hj,hk⟩ := not_disjoint_iff.mp hn
          exact le_add_left (card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,hk⟩⟩)
  rw [he]
  omega

/-- Every high point missed by a point on a pure row lies on its mate. -/
theorem missedOnMate {x y : Row} (hx : x ∈ P.pureRows) (hy : Disjoint (P.R x) (P.R y))
    {i j : Pt} (hi : i ∈ P.R x) (hj : j ∈ P.gap i ∩ P.high) : j ∈ P.R y := by
  obtain ⟨hg,hh⟩ := mem_inter.mp hj
  obtain ⟨hn,hd⟩ := (mem_filter.mp hg).2
  have hno : j ∉ P.R x := fun h => disjoint_left.mp hd ((P.inc _ _).mp hi) ((P.inc _ _).mp h)
  have hp : 0 < (P.gap j ∩ P.R x).card := card_pos.mpr ⟨i,mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hn.symm,hd.symm⟩, hi⟩⟩
  rw [← P.avoidEq hh hno] at hp
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨w,_,hw⟩ := P.matePure hx
  have he := (hw z (mem_filter.mp hz).2).trans (hw y hy).symm
  rw [← he]
  exact (P.inc z j).mpr (mem_filter.mp hz).1

/-- Two high neighbours would force the same mate for all the pure rows
through i, yet i misses just two points on that mate. -/
theorem highMatch (hm : P.low.card ≤ 5) : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1 := by
  intro i hi
  by_contra! hbad
  have h := P.pureThrough hi
  have h3 : 3 ≤ (P.pureRows ∩ P.T i).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P.pureRows ∩ P.T i).card by omega)
  obtain ⟨hxp,hxt⟩ := mem_inter.mp hx
  obtain ⟨y,hy,_⟩ := P.matePure hxp
  have hs : P.gap i ∩ P.high ⊆ P.R y := fun _ hj => P.missedOnMate hxp hy ((P.inc x i).mpr hxt) hj
  have hno : i ∉ P.R y := disjoint_left.mp hy ((P.inc x i).mpr hxt)
  have hsub : P.pureRows ∩ P.T i ⊆ (P.T i).filter (fun z => Disjoint (P.R y) (P.R z)) := by
    intro z hz
    obtain ⟨hzp,hzt⟩ := mem_inter.mp hz
    obtain ⟨w,hw,_⟩ := P.matePure hzp
    have he : w = y := by
      by_contra hn
      have hsub' : P.gap i ∩ P.high ⊆ P.R w ∩ P.R y := fun _ hj =>
        mem_inter.mpr ⟨P.missedOnMate hzp hw ((P.inc z i).mpr hzt) hj, hs hj⟩
      exact (not_le.mpr hbad) ((card_le_card hsub').trans (P.lin w y hn))
    rw [← he]
    exact mem_filter.mpr ⟨hzt, hw.symm⟩
  have hn := card_le_card hsub
  rw [P.avoidEq hi hno] at hn
  have h2 := (card_le_card (inter_subset_left (s₁ := P.gap i) (s₂ := P.R y))).trans_eq (P.twoGapHigh hi)
  omega

/-- Each high point of the disjoint row misses a high point of the pure row. -/
private theorem onMateMisses {x y : Row} (hx : x ∈ P.pureRows) (hy : Disjoint (P.R x) (P.R y))
    (j : Pt) (hj : j ∈ P.R y ∩ P.high) :
    ∃ i ∈ P.R x \ P.iso, i ∈ P.gap j ∩ P.high ∧ j ∈ P.gap i ∩ P.high := by
  obtain ⟨hr,hh⟩ := mem_inter.mp hj
  have hn : j ∉ P.R x := disjoint_right.mp hy hr
  have hp : 0 < (P.gap j ∩ P.R x).card := by
    rw [← P.avoidEq hh hn]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(P.inc y j).mp hr,hy⟩⟩
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨hg,hR⟩ := mem_inter.mp hi
  have he := (mem_filter.mp hg).2
  have hg' : j ∈ P.gap i := mem_filter.mpr ⟨mem_univ _,he.1.symm,he.2.symm⟩
  exact ⟨i,mem_sdiff.mpr ⟨hR,fun h => (mem_sdiff.mp hh).2 ((mem_filter.mp h).2 hg')⟩,
    mem_inter.mpr ⟨hg,P.mh_pure hx hR⟩,mem_inter.mpr ⟨hg',hh⟩⟩

theorem isoToLow (hh : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1)
    {x y : Row} (hx : x ∈ P.pureRows) (hy : Disjoint (P.R x) (P.R y)) :
    (P.iso ∩ P.R x).card ≤ (P.low ∩ P.R y).card := by
  choose! f hf hg using P.onMateMisses hx hy
  have hle : (P.R y ∩ P.high).card ≤ (P.R x \ P.iso).card := by
    apply card_le_card_of_injOn f (fun j hj => hf j hj)
    intro j hj k hk he
    have hm := (hg j hj).2
    have hh' := hh (f j) (mem_inter.mp (hg j hj).1).2
    exact card_le_one.mp hh' j hm k (he.symm ▸ (hg k hk).2)
  rw [show P.R y ∩ P.high = P.R y \ P.low by ext; simp [high]] at hle
  rw [inter_comm, inter_comm P.low]
  have h1 := card_inter_add_card_sdiff (P.R x) P.iso
  have h2 := card_inter_add_card_sdiff (P.R y) P.low
  rw [P.row] at h1 h2
  omega

/-- Two pure rows disjoint from the same row would share all partners
of its high points. -/
theorem injMate (hm : P.low.card ≤ 6) (hh : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1)
    {x y z : Row} (hx : x ∈ P.pureRows) (hy : y ∈ P.pureRows)
    (hxz : Disjoint (P.R x) (P.R z)) (hyz : Disjoint (P.R y) (P.R z)) : x = y := by
  choose! f hf hg using P.onMateMisses hx hxz
  have hle : (P.R z ∩ P.high).card ≤ (P.R x ∩ P.R y).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      obtain ⟨i,hi,hi',_⟩ := P.onMateMisses hy hyz j hj
      have he := card_le_one.mp (hh j (mem_inter.mp hj).2) (f j) (hg j hj).1 i hi'
      exact mem_inter.mpr ⟨(mem_sdiff.mp (hf j hj)).1, he.symm ▸ (mem_sdiff.mp hi).1⟩
    · intro j hj k hk he
      have hh' := hh (f j) (mem_inter.mp (hg j hj).1).2
      exact card_le_one.mp hh' j (hg j hj).2 k (he.symm ▸ (hg k hk).2)
  rw [show P.R z ∩ P.high = P.R z \ P.low by ext; simp [high]] at hle
  have h1 := card_inter_add_card_sdiff (P.R z) P.low
  have h2 : (P.R z ∩ P.low).card ≤ P.low.card := card_le_card inter_subset_right
  rw [P.row] at h1
  by_contra hn
  have := P.lin x y hn
  omega

private theorem sumLow58 : ∑ x, (P.low ∩ P.R x).card = 8*P.low.card - 8 := by
  have h := P.mh_swap univ univ
  simp only [univ_inter, P.row, sum_const, smul_eq_mul, card_univ, Row, Fintype.card_fin] at h
  have hg := sum_sdiff (f := fun i => (P.T i).card) (subset_univ P.low)
  rw [← h] at hg
  change ∑ i ∈ P.high, _ + _ = _ at hg
  rw [sum_congr rfl (fun i hi => (P.mh_high i).mp hi), sum_const, smul_eq_mul, high,
      card_sdiff_of_subset (subset_univ _), card_univ, show Fintype.card Pt = 59 by simp [Pt]] at hg
  rw [P.mh_swap]
  simp only [univ_inter]
  have hn : P.low.card ≤ 59 := by simpa [Pt] using card_le_univ P.low
  omega

theorem isoBound (hm : P.low.card ≤ 6) (hh : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) :
    (10 - P.low.card) * P.iso.card ≤ 8 * P.low.card - 8 := by
  choose! f hf _ using fun x (hx : x ∈ P.pureRows) => P.matePure hx
  calc
    _ = ∑ _i ∈ P.iso, (10 - P.low.card) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ P.iso, (P.pureRows ∩ P.T i).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hh',hs⟩ := mem_filter.mp hi
      have h := P.pureThrough hh'
      rw [inter_eq_left.mpr hs, P.twoGapHigh hh'] at h
      omega
    _ = ∑ x ∈ P.pureRows, (P.iso ∩ P.R x).card := (P.mh_swap _ _).symm
    _ ≤ ∑ x ∈ P.pureRows, (P.low ∩ P.R (f x)).card :=
      sum_le_sum (fun x hx => P.isoToLow hh hx (hf x hx))
    _ = ∑ y ∈ P.pureRows.image f, (P.low ∩ P.R y).card := by
      rw [sum_image]
      intro x hx y hy he
      exact P.injMate hm hh hx hy (hf x hx) (he.symm ▸ hf y hy)
    _ ≤ ∑ y, (P.low ∩ P.R y).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = _ := P.sumLow58

end P58.Design

#print axioms P58.Design.highMatch
#print axioms P58.Design.isoBound
