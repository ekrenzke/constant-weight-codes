import Heavy37
import Low37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

private lemma oneW {A} (ha : A ∈ rogue P.C) (ma : miss P.C A = 2) :
    ∃ w ∈ A, defect P.C w = 2 ∧ A.erase w ⊆ P.U := by
  have h := (mem_filter.mp ha).1
  have s : ∑ i ∈ A, (defect P.C i - 1) = 1 := by
    rw [sum_sub_distrib,line P.pack h,sum_const,P.size,P.pack.w A h,ma]; norm_num
  have n : ∀ i ∈ A, 0 ≤ defect P.C i - 1 := by
    intro i hi
    have := (low (Fintype.card_fin _) P.pack ha hi).1
    omega
  obtain ⟨w,hw,tw⟩ : ∃ w ∈ A, defect P.C w - 1 ≠ 0 := by
    by_contra! hz
    have := sum_eq_zero hz
    omega
  have h1 := single_le_sum n hw
  have h2 := n w hw
  refine ⟨w,hw,by omega,?_⟩
  intro i hi
  have h3 := add_sum_erase A (fun j => defect P.C j - 1) hw
  have h4 := single_le_sum (s:=A.erase w) (f:=fun j => defect P.C j - 1)
    (fun j hj => n j (mem_of_mem_erase hj)) hi
  have := n i (mem_of_mem_erase hi)
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

private lemma gapsUpper {A} (ha : A ∈ P.C) {w} (hw : w ∉ A) :
    (#(A ∩ extra P.C w) : ℤ) ≤ defect P.C w + miss P.C A := by
  have c := cover_sum P.pack w A
  rw [P.pack.w A ha,ite_eq_right hw] at c
  have le (B : Line) (_ : B ∈ link P.C w) :
      (1 : ℤ) ≤ #(A ∩ B) + (if #(A ∩ B) = 0 then (1 : ℤ) else 0) := by
    split <;> omega
  have t := sum_le_sum le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← ExtendPlane.count] at t
  have b := card_le_card (show {B ∈ link P.C w | #(A ∩ B) = 0} ⊆ {B ∈ P.C | #(A ∩ B) = 0} from
    filter_subset_filter _ (filter_subset _ _))
  have f : deg P.C w ≤ (∑ B ∈ link P.C w, (#(A ∩ B) : ℤ)) + miss P.C A :=
    le_trans t (add_le_add le_rfl (Int.ofNat_le.mpr b))
  unfold defect
  omega

theorem no22 (g : P.Good) {A B} (ha : A ∈ rogue P.C) (hb : B ∈ rogue P.C)
    (h : Disjoint A B) (ma : miss P.C A = 2) (mb : miss P.C B = 2) : False := by
  obtain ⟨v,hv,_,hu⟩ := P.oneW ha ma
  obtain ⟨w,hw,tw,hs⟩ := P.oneW hb mb
  have a := (mem_filter.mp ha).1
  have b := (mem_filter.mp hb).1
  have sub : A.erase v ⊆ A ∩ extra P.C w := by
    intro i hi
    have ai := mem_of_mem_erase hi
    have ui := hu hi
    refine mem_inter.mpr ⟨ai,(ExtendPlane.symm i w).mp ?_⟩
    by_contra he
    have lt : #(B ∩ extra P.C i) ≤ 1 := by
      apply card_le_one.mpr
      intro j hj k hk
      have jj := (mem_inter.mp hj).1
      have kk := (mem_inter.mp hk).1
      have q (y) (hy : y ∈ B ∩ extra P.C i) : y ∈ P.G i := by
        obtain ⟨y1,y2⟩ := mem_inter.mp hy
        exact mem_inter.mpr ⟨y2,hs (mem_erase.mpr ⟨ne_of_mem_of_not_mem y2 he,y1⟩)⟩
      rcases (mem_filter.mp (g i ui j (q _ hj) k (q _ hk))).2 with e|e
      · exact e.symm
      · exact False.elim ((pair_iff j k |>.mp e) B b jj kk)
    have e := lost_eq P.pack (mem_filter.mp ui).2 b
    have p : 1 ≤ lost P.C i B := by
      rw [lost,← ExtendPlane.count]
      exact_mod_cast card_pos.mpr (show {X ∈ link P.C i | #(X ∩ B) = 0}.Nonempty from
        ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨a,ai⟩,by rw [disjoint_iff_inter_eq_empty.mp h,card_empty]⟩⟩)
    omega
  have z := card_le_card sub
  rw [card_erase_of_mem hv,P.pack.w _ a] at z
  have y := P.gapsUpper a (disjoint_right.mp h hw)
  omega

theorem vert37 (g : P.Good) (h : (rogue P.C).Nonempty) : 4 ≤ #P.V := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb,d⟩ := opposite P.pack ha
  have hn : Fintype.card Pt = 43 := Fintype.card_fin _
  have t (i : Pt) (_ : i ∈ univ) :
      (1 : ℤ) + ((if i ∈ A ∪ B then defect P.C i else 0) - (if i ∈ A ∪ B then 1 else 0)) ≤
        defect P.C i + (if defect P.C i = 0 then 1 else 0) := by
    have := regular hn P.pack i
    split_ifs <;> omega
  have b := sum_le_sum t
  have a1 := (mem_filter.mp ha).1
  have b1 := (mem_filter.mp hb).1
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, hn, nsmul_eq_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter, ← ExtendPlane.count, filter_mem_eq_inter,
    univ_inter, sum_add_distrib, total hn P.pack, ← ExtendPlane.count, sum_union d,
    card_union_of_disjoint d, line P.pack a1, line P.pack b1,P.size,P.pack.w _ a1,P.pack.w _ b1] at b
  have := (P.weak37 g ha).1
  have := (P.weak37 g hb).1
  unfold V
  by_contra! ht
  exact P.no22 g ha hb d (by omega) (by omega)

#print axioms no22
#print axioms vert37
end Cap37.State
