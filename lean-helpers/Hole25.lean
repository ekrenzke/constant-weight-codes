import Sat25
open Finset
namespace Shell25

/-! For a hole B (size 10), consider a graph on the other 15 positions.
Edges are tops U containing B. Each contains a unique codeword X which
misses two points of B. Edges missing any one specified point of B
are a matching. Vertex degrees are the t-values of mids containing B. -/
namespace HoleGraph
variable {C : Fam} {B S U X Y : W}

lemma bsize (hb : B ∈ holes C) : B.card = 10 :=
  (mem_powersetCard.mp (mem_filter.mp hb).1).2
lemma ssize (hs : S ∈ mids C) : S.card = 11 :=
  (mem_powersetCard.mp (mem_filter.mp hs).1).2
lemma usize (hu : U ∈ tops C) : U.card = 12 :=
  (mem_powersetCard.mp (mem_filter.mp hu).1).2

variable (hc : CWBounds.IsCode 25 6 10 C)
include hc

lemma uniqueWord (hx : X ∈ C) (hy : Y ∈ C) (hu : (X ∪ Y).card ≤ 12) : X = Y := by
  by_contra h
  have ha := hc.2 X hx Y hy h
  have hd := card_union_le (X \ Y) (Y \ X)
  have hu' := card_union_add_card_inter X Y
  have hi := card_sdiff_add_card_inter X Y
  have hj := card_sdiff_add_card_inter Y X
  rw [inter_comm Y] at hj
  have h1 := hc.1 X hx
  have h2 := hc.1 Y hy
  omega

def near (C : Fam) (B : W) := C.filter fun X => (B ∩ X).card = 8

omit hc in lemma nsize (hx : X ∈ near C B) : (B ∩ X).card = 8 := (mem_filter.mp hx).2
omit hc in lemma ncode (hx : X ∈ near C B) : X ∈ C := (mem_filter.mp hx).1
lemma outsize (hx : X ∈ near C B) : (X \ B).card = 2 := by
  have hi := card_sdiff_add_card_inter X B
  rw [inter_comm, nsize hx, hc.1 X (ncode hx)] at hi
  omega

lemma matching (hb : B ∈ holes C) (p : Pt) (hp : p ∈ B) :
    ((near C B).filter fun X => p ∉ X).card ≤ 7 := by
  let A := (near C B).filter fun X => p ∉ X
  have dis : (↑A : Set W).PairwiseDisjoint (fun X => X \ B) := by
    intro X hx Y hy hxy
    obtain ⟨hx, px⟩ := mem_filter.mp (show X ∈ A from hx)
    obtain ⟨hy, py⟩ := mem_filter.mp (show Y ∈ A from hy)
    apply disjoint_left.mpr
    intro z zx zy
    apply hxy
    apply uniqueWord hc (ncode hx) (ncode hy)
    have hsub : X ∪ Y ⊆ B.erase p ∪ ((X \ B) ∪ (Y \ B)) := by
      intro a ha
      simp only [mem_union, mem_sdiff, mem_erase] at ha ⊢
      grind
    have ca := card_le_card hsub
    have cb := card_union_le (B.erase p) ((X \ B) ∪ (Y \ B))
    have cc := card_union_add_card_inter (X \ B) (Y \ B)
    have cd : 0 < ((X \ B) ∩ (Y \ B)).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨zx,zy⟩⟩
    rw [outsize hc hx, outsize hc hy] at cc
    rw [card_erase_of_mem hp, bsize hb] at cb
    omega
  have hsub : A.biUnion (fun X => X \ B) ⊆ univ \ B := by
    intro z hz
    obtain ⟨X, _, hx⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have he := card_le_card hsub
  rw [card_biUnion dis, card_sdiff_of_subset (subset_univ B), bsize hb] at he
  have heq : (∑ X ∈ A, (X \ B).card) = ∑ _X ∈ A, (2 : ℕ) := by
    apply sum_congr rfl
    intro X hx
    exact outsize hc (mem_filter.mp hx).1
  rw [heq] at he
  change A.card ≤ 7
  simp [Pt] at he
  omega

lemma nearLe (hb : B ∈ holes C) : (near C B).card ≤ 35 := by
  have htot : (near C B).card * 2 ≤ 10 * 7 := calc
    _ = ∑ X ∈ near C B, (B \ X).card := by
      trans ∑ _X ∈ near C B, (2 : ℕ)
      · simp
      apply sum_congr rfl
      intro X hx
      have h := card_sdiff_add_card_inter B X
      rw [nsize hx, bsize hb] at h
      omega
    _ = ∑ p ∈ B, ((near C B).filter fun X => p ∉ X).card := by
      have eq {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
          (s.filter p).card = ∑ a ∈ s, if p a then (1 : ℕ) else 0 := by simp
      simp only [sdiff_eq_filter, eq]
      rw [sum_comm]
    _ ≤ ∑ _p ∈ B, (7 : ℕ) := sum_le_sum fun p hp => matching hc hb p hp
    _ = _ := by simp [bsize hb]
  omega

lemma edgesLe (hb : B ∈ holes C) : ((tops C).filter fun U => B ⊆ U).card ≤ 35 := by
  have hsub : ((tops C).filter fun U => B ⊆ U) ⊆ (near C B).image (fun X => B ∪ X) := by
    intro U hu
    obtain ⟨hu,hb'⟩ := mem_filter.mp hu
    obtain ⟨X,hx,hx'⟩ := (mem_filter.mp hu).2
    have hle := (mem_filter.mp hb).2 X hx
    have hsub := union_subset hb' hx'
    have hu' := card_le_card hsub
    have he := card_union_add_card_inter B X
    rw [bsize hb, hc.1 X hx] at he
    rw [usize hu] at hu'
    exact mem_image.mpr ⟨X, mem_filter.mpr ⟨hx, by omega⟩,
      eq_of_subset_of_card_le hsub (by rw [usize hu]; omega)⟩
  exact (card_le_card hsub).trans (card_image_le.trans (nearLe hc hb))

lemma tEdges (hs : S ∈ mids C) :
    t C S = ((tops C).filter fun U => S ⊆ U).card := by
  unfold t
  apply congrArg (Nat.cast : ℕ → ℤ)
  refine card_bij (fun X _ => S ∪ X) ?_ ?_ ?_
  · intro X hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    have he := card_union_add_card_inter S X
    rw [hi, ssize hs, hc.1 X hx] at he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by omega⟩,
      X, hx, subset_union_right⟩, subset_union_left⟩
  · intro X hx Y hy he
    obtain ⟨hx, hi⟩ := mem_filter.mp hx
    apply uniqueWord hc hx (mem_filter.mp hy).1
    have hsub : X ∪ Y ⊆ S ∪ X := union_subset subset_union_right (by rw [he]; exact subset_union_right)
    have heq := card_union_add_card_inter S X
    rw [hi, ssize hs, hc.1 X hx] at heq
    exact (card_le_card hsub).trans (by omega)
  · intro U hu
    obtain ⟨hu,hs'⟩ := mem_filter.mp hu
    obtain ⟨X,hx,hx'⟩ := (mem_filter.mp hu).2
    have hsub := union_subset hs' hx'
    have hu' := card_le_card hsub
    have he := card_union_add_card_inter S X
    rw [ssize hs, hc.1 X hx] at he
    rw [usize hu] at hu'
    have hne : (S ∩ X).card < 10 := by
      by_contra! hn
      have heq : S ∩ X = X := eq_of_subset_of_card_le inter_subset_right (by rw [hc.1 X hx]; omega)
      exact (mem_filter.mp hs).2 X hx (by nth_rw 1 [← heq]; exact inter_subset_left)
    exact ⟨X, mem_filter.mpr ⟨hx, by omega⟩,
      eq_of_subset_of_card_le hsub (by rw [usize hu]; omega)⟩

lemma stars (hb : B ∈ holes C) (hu : B ⊆ U) :
    ((midB C B).filter fun S => S ⊆ U).card = U.card - 10 := by
  rw [← bsize hb, ← card_sdiff_of_subset hu]
  symm
  refine card_bij (fun z _ => insert z B) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have hcard : (insert z B).card = 11 := by rw [card_insert_of_notMem hz', bsize hb]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,hcard⟩, ?_⟩, subset_insert _ _⟩, insert_subset_iff.mpr ⟨hz,hu⟩⟩
    intro X hx hsub
    have hle := card_le_card (union_subset (subset_insert z B) hsub)
    rw [hcard] at hle
    have he := card_union_add_card_inter B X
    rw [bsize hb, hc.1 X hx] at he
    have h8 := (mem_filter.mp hb).2 X hx
    omega
  · intro x hx y hy he
    have h : x ∈ insert y B := he ▸ mem_insert_self x B
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hx).2
  · intro S hs
    obtain ⟨hs,hsub⟩ := mem_filter.mp hs
    obtain ⟨hs,hb'⟩ := mem_filter.mp hs
    have he := card_sdiff_of_subset hb'
    rw [ssize hs, bsize hb] at he
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (S \ B).card by omega)
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact ⟨z, mem_sdiff.mpr ⟨hsub hz,hz'⟩,
      eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hz,hb'⟩) (by
        rw [card_insert_of_notMem hz', bsize hb, ssize hs])⟩

lemma starSize (hb : B ∈ holes C) : (midB C B).card = 15 := by
  simpa [Pt] using stars hc hb (subset_univ B)

lemma sumEdges (f : W → ℤ) (B : W) :
    ∑ S ∈ midB C B, t C S * f S =
    ∑ U ∈ (tops C).filter (fun U => B ⊆ U),
      ∑ S ∈ (midB C B).filter (fun S => S ⊆ U), f S := by
  let A := (tops C).filter (fun U => B ⊆ U)
  trans ∑ S ∈ midB C B, ∑ U ∈ A, if S ⊆ U then f S else 0
  · apply sum_congr rfl
    intro S hs
    obtain ⟨hs,hb⟩ := mem_filter.mp hs
    have he : A.filter (fun U => S ⊆ U) = (tops C).filter (fun U => S ⊆ U) := by
      ext U
      simp only [A,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, hb.trans h.2⟩,h.2⟩⟩
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, tEdges hc hs]
  · rw [sum_comm]
    exact sum_congr rfl fun U _ => (sum_filter _ _).symm

lemma sumtLe (hb : B ∈ holes C) : ∑ S ∈ midB C B, t C S ≤ 70 := by
  have eq := sumEdges hc (fun _ => 1) B
  simp only [mul_one] at eq
  rw [eq]
  calc
    _ = ∑ _U ∈ (tops C).filter (fun U => B ⊆ U), (2 : ℤ) := by
      apply sum_congr rfl
      intro U hu
      obtain ⟨hu,hbu⟩ := mem_filter.mp hu
      simp [stars hc hb hbu, usize hu]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have he := edgesLe hc hb
      omega

omit hc in lemma ge5 (C : Fam) (S : W) :
    5 ≤ g C S + 3 * e C S + 5 * h C S + t C S := by
  have ht : 0 ≤ t C S := Int.natCast_nonneg _
  unfold g e h
  split_ifs <;> omega

end HoleGraph
open HoleGraph

variable {C : Fam} (hc : CWBounds.IsCode 25 6 10 C)
include hc

theorem holeZ {B : W} (hb : B ∈ holes C) (hz : k C B = 0) :
    5 ≤ l C B + 3 * E C B := by
  have htot := sum_le_sum (s := midB C B) fun S _ => ge5 C S
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, starSize hc hb] at htot
  have hs := sumtLe hc hb
  unfold k at hz
  unfold l E
  omega

namespace HoleGraph
variable {B S U : W}

def low (C : Fam) (U : W) := (midU C U).filter (fun S => 1 ≤ t C S ∧ t C S ≤ 4)
def ends (C : Fam) (U B : W) := (low C U).filter (fun S => B ⊆ S)
def dbl (C : Fam) (U B : W) : ℤ := if (ends C U B).card = 2 then 1 else 0

omit hc in lemma endCount (B U : W) :
    (∑ S ∈ (midB C B).filter (fun S => S ⊆ U), g C S) = (ends C U B).card := by
  unfold g
  rw [sum_boole]
  have heq : (((midB C B).filter (fun S => S ⊆ U)).filter
      (fun S => 1 ≤ t C S ∧ t C S ≤ 4)) = ends C U B := by
    ext S
    simp only [ends, low, midU, midB, mem_filter]
    exact ⟨fun h => ⟨⟨⟨h.1.1.1,h.1.2⟩,h.2⟩,h.1.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,h.1.2⟩⟩
  rw [heq]

lemma lowSum (hb : B ∈ holes C) (hu : U ∈ tops C) (hbu : B ⊆ U) :
    (∑ S ∈ (midB C B).filter (fun S => S ⊆ U), g C S) ≤ 1 + dbl C U B := by
  have hsub : ends C U B ⊆ (midB C B).filter (fun S => S ⊆ U) := by
    intro S hs
    simp only [ends, low, midU, midB, mem_filter] at hs ⊢
    exact ⟨⟨hs.1.1.1,hs.2⟩,hs.1.1.2⟩
  have hle := card_le_card hsub
  rw [stars hc hb hbu, usize hu] at hle
  rw [endCount B U]
  unfold dbl
  split <;> omega

omit hc in lemma lowCost (C : Fam) (S : W) :
    4 * g C S ≤ t C S * g C S + 3 * e C S := by
  unfold g e
  split_ifs <;> simp only [mul_one,mul_zero] <;> omega

lemma perHole (hb : B ∈ holes C) :
    4 * max 0 (l C B - 10) ≤ (∑ U ∈ tops C, dbl C U B) + 4 * E C B := by
  have hcost := sum_le_sum (s := midB C B) fun S _ => lowCost C S
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sumEdges hc (g C)] at hcost
  have hpay := sum_le_sum (s := (tops C).filter (fun U => B ⊆ U)) fun U hu =>
    lowSum hc hb (mem_filter.mp hu).1 (mem_filter.mp hu).2
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hpay
  have hd : (∑ U ∈ (tops C).filter (fun U => B ⊆ U), dbl C U B) ≤
      ∑ U ∈ tops C, dbl C U B := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro U _ _
    unfold dbl
    split <;> omega
  have h0 : 0 ≤ ∑ U ∈ tops C, dbl C U B := sum_nonneg fun U _ => by
    unfold dbl
    split <;> omega
  have he : 0 ≤ E C B := sum_nonneg fun S _ => by
    unfold e
    split <;> omega
  have hle := edgesLe hc hb
  unfold E l at *
  omega

omit hc in lemma endsInj (hb : B ∈ holes C) {B' : W} (hb' : B' ∈ holes C)
    (h2 : (ends C U B).card = 2) (he : ends C U B = ends C U B') : B = B' := by
  obtain ⟨S,hs,T,ht,hne⟩ := one_lt_card.mp (show 1 < (ends C U B).card by omega)
  have hs' : S ∈ ends C U B' := he ▸ hs
  have ht' : T ∈ ends C U B' := he ▸ ht
  have sc := ssize (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).1
  have tc := ssize (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  have hle : (S ∩ T).card ≤ 10 := by
    by_contra! h
    have he1 : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have he2 : S ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (he1.symm.trans he2)
  have he1 : B = S ∩ T := eq_of_subset_of_card_le
    (subset_inter (mem_filter.mp hs).2 (mem_filter.mp ht).2) (by rw [bsize hb]; omega)
  have he2 : B' = S ∩ T := eq_of_subset_of_card_le
    (subset_inter (mem_filter.mp hs').2 (mem_filter.mp ht').2) (by rw [bsize hb']; omega)
  exact he1.trans he2.symm

omit hc in lemma lowCard (hu : U ∈ tops C) : (low C U).card ≤ 12 := by
  have hsub : low C U ⊆ U.powersetCard 11 := by
    intro S hs
    obtain ⟨hs,hsub⟩ := mem_filter.mp (mem_filter.mp hs).1
    exact mem_powersetCard.mpr ⟨hsub,ssize hs⟩
  have hle := card_le_card hsub
  rw [card_powersetCard, usize hu] at hle
  exact hle.trans (by decide)

lemma lowDef (U : W) : ((low C U).card : ℤ) ≤ D C U + 1 := by
  have hle : ∑ S ∈ midU C U, g C S ≤ ∑ S ∈ midU C U, (5 - t C S) := by
    apply sum_le_sum
    intro S hs
    have ht := tle hc (mem_filter.mp hs).1
    unfold g
    split <;> omega
  unfold g at hle
  rw [sum_boole] at hle
  unfold low D
  omega

lemma perTop (hu : U ∈ tops C) : ∑ B ∈ holes C, dbl C U B ≤ 12 * D C U := by
  unfold dbl
  rw [sum_boole]
  have hinj : ((holes C).filter (fun B => (ends C U B).card = 2)).card ≤
      ((low C U).powersetCard 2).card := by
    apply card_le_card_of_injOn (ends C U)
    · intro B hb
      exact mem_powersetCard.mpr ⟨filter_subset _ _,(mem_filter.mp hb).2⟩
    · intro B hb B' hb' he
      exact endsInj (mem_filter.mp hb).1 (mem_filter.mp hb').1 (mem_filter.mp hb).2 he
  rw [card_powersetCard, Nat.choose_two_right] at hinj
  have hd := lowDef hc U
  have hd' := defNonneg hc hu
  have hle := Nat.mul_le_mul_right ((low C U).card - 1) (lowCard hu)
  omega

end HoleGraph

theorem holeBig : (∑ B ∈ holes C, max 0 (l C B - 10)) ≤
    3 * (∑ U ∈ tops C, D C U) + (∑ B ∈ holes C, E C B) := by
  have h := sum_le_sum (s := holes C) fun B hb => perHole hc hb
  rw [sum_add_distrib, sum_comm (s := holes C), ← mul_sum, ← mul_sum] at h
  have ht := sum_le_sum (s := tops C) fun U hu => perTop hc hu
  rw [← mul_sum] at ht
  omega

end Shell25
#print axioms Shell25.holeBig
#print axioms Shell25.holeZ
