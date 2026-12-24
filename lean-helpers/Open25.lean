import Core25
open Finset CWBounds
namespace Shell25

/-! For a 12-set U containing no word, consider the triple system with triples U\X for
words X hitting U in 9. Its degrees are precisely t on deletions from U. -/
namespace Vacant
variable {C : Fam} {U : W}

def lines (C : Fam) (U : W) : Fam := C.filter fun X => (U ∩ X).card = 9
def star (C : Fam) (U : W) (x : Pt) : Fam := (lines C U).filter fun X => x ∉ X
def adj (C : Fam) (U : W) (x : Pt) : W := (star C U x).biUnion fun X => (U \ X).erase x
def live (C : Fam) (U : W) : W := U.filter fun x => 0 < t C (U.erase x)
def full (C : Fam) (U : W) : W := U.filter fun x => t C (U.erase x) = 5

theorem erasum (hu : U ∈ layer 12) (ho : U ∉ tops C) (f : W → ℤ) :
    (∑ S ∈ midU C U, f S) = ∑ x ∈ U, f (U.erase x) := by
  have sz := (mem_powersetCard.mp hu).2
  have hm : midU C U = U.image U.erase := by
    ext S
    constructor
    · intro hs
      obtain ⟨h1,h2⟩ := mem_filter.mp hs
      have szS := (mem_powersetCard.mp (mem_filter.mp h1).1).2
      have h : (U \ S).card = 1 := by rw [card_sdiff_of_subset h2, sz, szS]
      obtain ⟨x,hx⟩ := card_eq_one.mp h
      have hx' := mem_sdiff.mp (show x ∈ U \ S by simp [hx])
      apply mem_image.mpr
      refine ⟨x,hx'.1,eq_of_subset_of_card_le ?_ ?_⟩
      · intro y hy
        by_contra hys
        have hxy : y ∈ U \ S := mem_sdiff.mpr ⟨mem_of_mem_erase hy,hys⟩
        rw [hx,mem_singleton] at hxy
        exact (mem_erase.mp hy).1 hxy
      · rw [szS,card_erase_of_mem hx'.1,sz]
    · intro hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,erase_subset _ _⟩
      · rw [card_erase_of_mem hx, sz]
      · exact fun X hX hs => ho (mem_filter.mpr ⟨hu,X,hX,hs.trans (erase_subset _ _)⟩)
  rw [hm,sum_image]
  intro x hx y hy eq
  by_contra ne
  have h : x ∈ U.erase y := mem_erase.mpr ⟨ne,hx⟩
  rw [← eq] at h
  exact notMem_erase x U h

theorem count (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C) {x : Pt} (hm : x ∈ U) :
    t C (U.erase x) = ((star C U x).card : ℤ) := by
  unfold t star lines
  congr 2
  ext X
  simp only [mem_filter]
  by_cases hx : X ∈ C
  · have lt : (U ∩ X).card < 10 := by
      by_contra! h
      have e := eq_of_subset_of_card_le (inter_subset_right : U ∩ X ⊆ X) (by rw [hc.1 X hx]; exact h)
      exact ho (mem_filter.mpr ⟨hu,X,hx,e ▸ (inter_subset_left : U ∩ X ⊆ U)⟩)
    simp only [hx,true_and]
    have eq : (U.erase x ∩ X) = (U ∩ X).erase x := by ext; simp
    rw [eq]
    by_cases h : x ∈ X
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hm,h⟩)]
      simp [h]; omega
    · simp [h]
  · simp [hx]

theorem size (hu : U ∈ layer 12) {X : W} (hx : X ∈ lines C U) : (U \ X).card = 3 := by
  have := (mem_powersetCard.mp hu).2
  have := (mem_filter.mp hx).2
  have := card_sdiff_add_card_inter U X
  omega

theorem adj_card (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    {x : Pt} (hm : x ∈ U) : ((adj C U x).card : ℤ) = 2*t C (U.erase x) := by
  rw [count hc hu ho hm]
  unfold adj
  rw [card_biUnion]
  · have hh : (∑ X ∈ star C U x, ((U \ X).erase x).card) = ∑ _X ∈ star C U x, 2 := by
      refine sum_congr rfl ?_
      intro X hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hm,hx'⟩),size hu hx]
    rw [hh,sum_const,smul_eq_mul, mul_comm]
    push_cast
    rfl
  intro X hx Y hy hn
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hx,h9⟩ := mem_filter.mp hx
  obtain ⟨hy,h9'⟩ := mem_filter.mp hy
  apply disjoint_left.mpr
  intro y h1 h2
  change y ∈ (U \ X).erase x at h1
  change y ∈ (U \ Y).erase x at h2
  obtain ⟨ne,h1⟩ := mem_erase.mp h1
  obtain ⟨hmy,h1⟩ := mem_sdiff.mp h1
  have h2 := (mem_sdiff.mp (mem_erase.mp h2).2).2
  have sub : U ∩ X ∪ U ∩ Y ⊆ (U.erase x).erase y := by
    intro i hi
    simp only [mem_union,mem_inter,mem_erase] at *
    grind
  have b := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hmy⟩),card_erase_of_mem hm,(mem_powersetCard.mp hu).2] at b
  have c := card_union_add_card_inter (U ∩ X) (U ∩ Y)
  have d := card_le_card (show (U ∩ X) ∩ (U ∩ Y) ⊆ X ∩ Y from
    inter_subset_inter inter_subset_right inter_subset_right)
  have hdist := (hc.2 X hx Y hy hn).trans (card_union_le _ _)
  have hp := card_sdiff_add_card_inter X Y
  have hq := card_sdiff_add_card_inter Y X
  rw [inter_comm] at hq
  have := hc.1 X hx
  have := hc.1 Y hy
  omega

theorem total (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C) :
    (∑ x ∈ U, t C (U.erase x)) = 3*((lines C U).card : ℤ) := by
  calc
    _ = ∑ x ∈ U, ∑ X ∈ lines C U, (if x ∉ X then (1 : ℤ) else 0) := by
      refine sum_congr rfl ?_
      intro x hx
      rw [count hc hu ho hx,sum_boole]
      rfl
    _ = ∑ _X ∈ lines C U, (3 : ℤ) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro X hx
      have hh : U.filter (· ∉ X) = U \ X := by ext; simp
      rw [sum_boole,hh,size hu hx]
      norm_num
    _ = _ := by rw [sum_const, nsmul_eq_mul,mul_comm]

theorem sub (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    (x : Pt) : adj C U x ⊆ (live C U).erase x := by
  intro y hy
  obtain ⟨X,hX,h⟩ := mem_biUnion.mp hy
  obtain ⟨ne,h⟩ := mem_erase.mp h
  obtain ⟨hm,hh⟩ := mem_sdiff.mp h
  refine mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hm,?_⟩⟩
  rw [count hc hu ho hm]
  exact_mod_cast card_pos.mpr (show (star C U y).Nonempty from
    ⟨X,mem_filter.mpr ⟨(mem_filter.mp hX).1,hh⟩⟩)

theorem part (hu : U ∈ layer 12) (ho : U ∉ tops C) :
    ((live C U).card : ℤ) + K C U = 12 := by
  unfold K live
  rw [erasum hu ho,← sum_boole,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, (1 : ℤ) := by
      refine sum_congr rfl ?_
      intro x hx
      unfold h t
      split_ifs <;> omega
    _ = _ := by simp [(mem_powersetCard.mp hu).2]

theorem bound (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    {x : Pt} (hx : x ∈ U) (ht : 0 < t C (U.erase x)) :
    2*t C (U.erase x) + K C U ≤ 11 := by
  have h := card_le_card (sub hc hu ho x)
  rw [card_erase_of_mem (show x ∈ live C U from mem_filter.mpr ⟨hx,ht⟩)] at h
  have := part hu ho
  have := adj_card hc hu ho hx
  have := card_pos.mpr (show (live C U).Nonempty from ⟨x,mem_filter.mpr ⟨hx,ht⟩⟩)
  omega

theorem part2 (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C) (hp : 1 ≤ K C U) :
    ((full C U).card : ℤ) + K C U + L C U = 12 := by
  unfold K L full
  rw [erasum hu ho,erasum hu ho,← sum_boole,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, (1 : ℤ) := by
      refine sum_congr rfl ?_
      intro x hx
      have h1 := bound hc hu ho hx
      have h2 : 0 ≤ t C (U.erase x) := by unfold t; omega
      unfold h g
      split_ifs <;> omega
    _ = _ := by simp [(mem_powersetCard.mp hu).2]

theorem lower (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    (hp : K C U = 1) {x : Pt} (hx : x ∈ U) (ht : 0 < t C (U.erase x))
    (hne : t C (U.erase x) ≠ 5) : 11 - L C U ≤ 2*t C (U.erase x) := by
  have hh : full C U ⊆ adj C U x := by
    intro y hy
    obtain ⟨hm,hs⟩ := mem_filter.mp hy
    have e : adj C U y = (live C U).erase y := by
      apply eq_of_subset_of_card_le (sub hc hu ho y)
      rw [card_erase_of_mem (show y ∈ live C U from mem_filter.mpr ⟨hm,show 0 < t C (U.erase y) by omega⟩)]
      have := adj_card hc hu ho hm
      have := part hu ho
      omega
    have ne : x ≠ y := fun eq => hne (by rw [eq]; exact hs)
    have hm' : x ∈ adj C U y := by
      rw [e]; exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hx,ht⟩⟩
    obtain ⟨X,hX,h⟩ := mem_biUnion.mp hm'
    obtain ⟨hX,hY⟩ := mem_filter.mp hX
    have miss := (mem_sdiff.mp (mem_erase.mp h).2).2
    exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hX,miss⟩,mem_erase.mpr ⟨ne.symm,mem_sdiff.mpr ⟨hm,hY⟩⟩⟩
  have := card_le_card hh
  have := adj_card hc hu ho hx
  have := part2 hc hu ho (by omega)
  omega

/-- A single isolated point forces at least four points of intermediate degree. -/
theorem one (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    (hp : K C U = 1) : 4 ≤ L C U := by
  by_contra! hlt
  have key (x : Pt) (hx : x ∈ U) : t C (U.erase x) = 0 ∨ t C (U.erase x) = 5 ∨
      (t C (U.erase x) = 4 ∧ 3 ≤ L C U) := by
    have lo := lower hc hu ho hp hx
    have hi := bound hc hu ho hx
    have pos : 0 ≤ t C (U.erase x) := by unfold t; omega
    omega
  have eq : (∑ x ∈ U, t C (U.erase x)) + 5*K C U + L C U = 60 := by
    unfold K L
    rw [erasum hu ho,erasum hu ho,mul_sum,← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, (5 : ℤ) := by
        refine sum_congr rfl ?_
        intro x hx
        rcases key x hx with hz|hz|⟨hz,_⟩ <;> norm_num [h,g,hz]
      _ = _ := by simp [(mem_powersetCard.mp hu).2]
  rw [total hc hu ho] at eq
  have small : L C U ≤ 2 ∨ 3 ≤ L C U := by omega
  rcases small with hsmall|hlarge
  · have z : L C U = 0 := by
      unfold L
      rw [erasum hu ho]
      apply sum_eq_zero
      intro x hx
      rcases key x hx with hz|hz|⟨_,hbad⟩
      · norm_num [g,hz]
      · norm_num [g,hz]
      · omega
    omega
  · omega
end Vacant

open Vacant

theorem openU {C : Fam} (hc : IsCode 25 6 10 C) {U : W} (hu : U ∈ layer 12) (ho : U ∉ tops C)
    (hp : 1 ≤ K C U) : (K C U ≥ 4 ∧ K C U + (∑ S ∈ midU C U, e C S) = 12) ∨
    (K C U ≤ 3 ∧ 8 + 5*(K C U-1) ≤ 2*L C U) := by
  by_cases hk : K C U ≥ 4
  · refine Or.inl ⟨hk,?_⟩
    unfold K
    rw [erasum hu ho,erasum hu ho,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, (1 : ℤ) := by
        refine sum_congr rfl ?_
        intro x hx
        have hi := bound hc hu ho hx
        have pos : 0 ≤ t C (U.erase x) := by unfold t; omega
        unfold h e
        split_ifs <;> omega
      _ = _ := by simp [(mem_powersetCard.mp hu).2]
  refine Or.inr ⟨by omega,?_⟩
  by_cases he : K C U = 1
  · have := one hc hu ho he
    omega
  have z : full C U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    have := bound hc hu ho hx
    omega
  have eq := part2 hc hu ho hp
  rw [z,card_empty] at eq
  omega

end Shell25
#print axioms Shell25.openU
