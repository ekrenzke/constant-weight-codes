import Pair32
import Count32
namespace Cap32.State
open ExtendPlane Finset
variable (P : State)

private theorem injA {A : Line} (ha : A ∈ P.C) : Set.InjOn P.grp ↑(A ∩ P.H) := by
  intro i hi j hj he
  obtain ⟨ia,ih⟩ := mem_inter.mp hi
  obtain ⟨ja,jh⟩ := mem_inter.mp hj
  have h := P.self ih
  rw [he] at h
  have hx := (mem_inter.mp h).1
  exact (mem_filter.mp hx).2.resolve_right fun hn => (pair_iff j i).mp hn A ha ja ia

theorem opposite32 {A B : Line} (ha : A ∈ P.C) (hb : B ∈ P.C) (hd : #(A ∩ B) = 0) :
    P.n A ≤ 1 ∨ P.n B = 0 := by
  by_cases h : B ∩ P.H = ∅
  · right; simp [n,h]
  left
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨jb,jh⟩ := mem_inter.mp hj
  suffices #(A ∩ P.H) ≤ 1 by unfold n; omega
  apply card_le_one.mpr
  intro i hi k hk
  apply P.injA ha hi hk
  obtain ⟨ia,ih⟩ := mem_inter.mp hi
  obtain ⟨ka,kh⟩ := mem_inter.mp hk
  exact (P.sameGrp ha hb hd ih jh ia jb).trans (P.sameGrp ha hb hd kh jh ka jb).symm

/-- A missing neighbour B of A has to meet the extra line of a representative
of every group. For each high on A it must meet that extra line twice. -/
theorem nmax {A : Line} (ha : A ∈ rogue P.C) : P.n A ≤ 3 ∧ P.n A + P.g ≤ 7 := by
  obtain ⟨B,hb,hab⟩ := opposite P.pack ha
  have hz := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hab)
  replace ha := (mem_filter.mp ha).1
  replace hb := (mem_filter.mp hb).1
  let S := (A ∩ P.H).image P.grp
  have sub : S ⊆ P.groups := image_mono P.grp inter_subset_right
  have cardS : (#S : ℤ) = P.n A := by
    unfold n S
    rw [card_image_iff.mpr (P.injA ha)]
  have le : P.n A ≤ P.g := by rw [← cardS,g]; exact_mod_cast card_le_card sub
  have rep (G : Line) : ∃ i, G ∈ P.groups → i ∈ P.H ∧ P.grp i = G ∧ (G ∈ S → i ∈ A) := by
    by_cases hg : G ∈ P.groups
    · by_cases hs : G ∈ S
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
        exact ⟨i,fun _ => ⟨(mem_inter.mp hi).2,rfl,fun _ => (mem_inter.mp hi).1⟩⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      exact ⟨i,fun _ => ⟨hi,rfl,fun h => (hs h).elim⟩⟩
    exact ⟨P.o,fun h => (hg h).elim⟩
  choose f hf using rep
  let Y (G : Line) := B ∩ extra P.C (f G)
  have dis : Set.PairwiseDisjoint ↑P.groups Y := by
    intro G hg F hF ne
    obtain ⟨hG,eG,_⟩ := hf G hg
    obtain ⟨hF,eF,_⟩ := hf F hF
    have eq := P.sep hG hF (by rw [eG,eF]; exact ne)
    apply disjoint_left.mpr
    intro i hi hj
    have h : i ∈ extra P.C (f G) ∩ extra P.C (f F) :=
      mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩
    rw [eq,mem_singleton] at h
    exact P.ho B hb (h ▸ (mem_inter.mp hi).1)
  have ub : ∑ G ∈ P.groups, #(Y G) ≤ 7 := by
    rw [← card_biUnion dis, ← P.pack.w B hb]
    apply card_le_card
    intro i hi
    obtain ⟨G,_,hg⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp hg).1
  have lb (G) (hg : G ∈ P.groups) :
      (1 + if G ∈ S then 1 else 0 : ℤ) ≤ #(Y G) := by
    obtain ⟨hi,_,hA⟩ := hf G hg
    unfold Y
    rw [lost_eq P.pack ((P.hd _).mp hi) hb]
    apply add_le_add_right
    split
    next hs =>
      have he : A ∈ link P.C (f G) := mem_filter.mpr ⟨ha,hA hs⟩
      unfold lost
      rw [← count]
      have pos := card_pos.mpr (show {D ∈ link P.C (f G) | #(D ∩ B) = 0}.Nonempty from
        ⟨A,mem_filter.mpr ⟨he,hz⟩⟩)
      omega
    next => exact lost_pos _ _ _
  have total := sum_le_sum lb
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← count,filter_mem_eq_inter,
      inter_eq_right.mpr sub,cardS] at total
  have hi : ∑ G ∈ P.groups, (#(Y G) : ℤ) ≤ 7 := by exact_mod_cast ub
  unfold g at *
  omega

private theorem Rgeneral (k : ℤ) (hk : 2 ≤ k) (bound : ∀ A ∈ rogue P.C, P.n A ≤ k) :
    2 * P.R ≤ k * energy P.C := by
  let w (A B : Line) := if #(A ∩ B) = 0 then (1:ℤ) else 0
  have ro {A B : Line} (ha : A ∈ P.C) (hb : B ∈ P.C) (hd : #(A ∩ B) = 0) : A ∈ rogue P.C := by
    refine mem_filter.mpr ⟨ha,?_⟩
    have pos := card_pos.mpr (show {D ∈ P.C | #(A ∩ D) = 0}.Nonempty from
      ⟨B,mem_filter.mpr ⟨hb,hd⟩⟩)
    unfold miss; omega
  have p (A) (ha : A ∈ P.C) (B) (hb : B ∈ P.C) :
      w A B * P.n A + w B A * P.n B ≤ k * w A B := by
    unfold w
    rw [inter_comm B A]
    by_cases hd : #(A ∩ B) = 0
    · simp only [hd,ite_true,one_mul,mul_one]
      have he : #(B ∩ A) = 0 := by rw [inter_comm,hd]
      have := P.opposite32 ha hb hd
      have := P.opposite32 hb ha he
      have := bound A (ro ha hb hd)
      have := bound B (ro hb ha he)
      omega
    simp [hd]
  have r : ∑ A ∈ P.C, ∑ B ∈ P.C, w A B * P.n A = P.R := by
    rw [P.Rcalc]
    apply sum_congr rfl
    intro A _
    rw [← sum_mul,miss,count]
  have e := sum_le_sum fun A ha => sum_le_sum (p A ha)
  simp only [sum_add_distrib,← mul_sum] at e
  rw [r,sum_comm,r] at e
  rw [two_mul,energy]
  simpa only [w,miss,count] using e

theorem Rhi : 2 * P.R ≤ 3 * energy P.C ∧ (5 ≤ P.g → P.R ≤ energy P.C) := by
  refine ⟨P.Rgeneral 3 (by decide) (fun _ h => (P.nmax h).1), fun hg => ?_⟩
  have t := P.Rgeneral 2 le_rfl (fun A h => by have := (P.nmax h).2; omega)
  omega

end Cap32.State
