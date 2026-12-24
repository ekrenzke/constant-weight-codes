import Mate37
import Diamond37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

/-- If a line through a matched point misses at least two lines, it contains
all six gap neighbors of the mate. -/
theorem matBig {i j} (hi : i ∈ P.U) (hj : j ∈ P.U) (hne : i ≠ j)
    (he : extra P.C i ∩ extra P.C j = ({i,j} : Line)) {A} (ha : A ∈ P.C)
    (hai : i ∈ A) (hm : 2 ≤ miss P.C A) : 6 ≤ #(A ∩ P.U) ∧ 5 ≤ miss P.C A := by
  have dj : defect P.C j = 1 := (mem_filter.mp hj).2
  have sub := P.matClosed hj ⟨i,hi,hne.symm,by rw [inter_comm,he,pair_comm]⟩
  have hn := extra_size (Fintype.card_fin 43) P.pack j
  have ll := lost_eq P.pack dj ha
  rw [P.matLost hi hj hne he ha hai] at ll
  have hix : i ∈ extra P.C j := (mem_inter.mp (show i ∈ extra P.C i ∩ extra P.C j by rw [he]; simp)).2
  let S := (A ∩ extra P.C j).erase i
  have ns : 1 < #S := by
    unfold S
    rw [card_erase_of_mem (mem_inter.mpr ⟨hai,hix⟩)]
    omega
  have sg {x} (hx : x ∈ S) : x ∈ P.G j := by
    have h := (mem_inter.mp (mem_erase.mp hx).2).2
    exact mem_inter.mpr ⟨h, sub h⟩
  have allA : (extra P.C j).erase j ⊆ A ∩ extra P.C j := by
    intro z hz
    obtain ⟨hne',hz⟩ := mem_erase.mp hz
    refine mem_inter.mpr ⟨?_,hz⟩
    by_contra hza
    have gap (x) (hx : x ∈ S) : z ∈ extra P.C x := by
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      obtain ⟨hxa,hxj⟩ := mem_inter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, Or.inr ((pair_iff x z).mpr ?_)⟩
      intro B hb hxb hzb
      have no : i ∉ B := by
        intro hib
        have diff : A ≠ B := fun e => hza (e.symm ▸ hzb)
        exact ne (card_le_one_iff.mp (P.pack.p A ha B hb diff)
          (mem_inter.mpr ⟨hxa,hxb⟩) (mem_inter.mpr ⟨hai,hib⟩))
      have l := lost_eq P.pack dj hb
      rw [P.matNone hi hj hne he hb no] at l
      have e := card_le_one_iff.mp (show #(B ∩ extra P.C j) ≤ 1 by omega)
        (mem_inter.mpr ⟨hxb,hxj⟩) (mem_inter.mpr ⟨hzb,hz⟩)
      exact hza (e ▸ hxa)
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ns
    have g := P.diamond_trans (sg hx) (sg hy) hne'.symm (gap x hx) (gap y hy)
    have n := (mem_filter.mp g).2.resolve_left hxy.symm
    exact (pair_iff x y).mp n A ha (mem_inter.mp (mem_erase.mp hx).2).1
      (mem_inter.mp (mem_erase.mp hy).2).1
  have c := card_le_card allA
  rw [card_erase_of_mem (self_extra j)] at c
  have d := card_le_card (inter_subset_inter (Subset.refl A) sub)
  unfold defect at dj
  omega
end Cap37.State
#print axioms Cap37.State.matBig
