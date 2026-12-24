import Pair31
namespace Cap31.State
open ExtendPlane Finset
variable (P : State)

lemma grp_inter {i : Pt} (hi : i ∈ P.H) {A : Line} (ha : A ∈ P.C) : #(P.grp i ∩ A) ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,xa⟩ := mem_inter.mp hx
  obtain ⟨hy,ya⟩ := mem_inter.mp hy
  obtain ⟨xi,xh⟩ := mem_inter.mp hx
  obtain ⟨yi,yh⟩ := mem_inter.mp hy
  have h := P.transX hi xh yh xi yi
  rcases (mem_filter.mp h).2 with he | he
  · exact he.symm
  · exact False.elim ((pair_iff x y |>.mp he) A ha xa ya)

theorem off {i} (hi : i ∈ P.H) (hs : #(P.grp i) = 5) :
    ∃ B ∈ P.C, Disjoint B (P.grp i) ∧
      (∀ j ∈ P.H \ P.grp i, j ∈ B ∧ risk P.C j = 0) ∧
      (∀ j ∈ P.grp i, ∃ x ∈ B, extra P.C j = insert x (insert P.o (P.grp i))) := by
  have he : ∀ A ∈ P.C, (if #(P.grp i ∩ A) = 0 then (1:ℤ) else 0) = 1 - #(P.grp i ∩ A) := by
    intro A ha; have := P.grp_inter hi ha; split <;> omega
  have hc := sum_congr rfl he
  rw [←count,sum_sub_distrib,sum_const,nsmul_eq_mul,P.size,←deg_sum,
    sum_congr (s₁:=P.grp i) rfl (fun j hj => P.degH (mem_inter.mp hj).2),sum_const,nsmul_eq_mul,hs] at hc
  norm_num at hc
  obtain ⟨B,hB⟩ := card_eq_one.mp (show #{A ∈ P.C | #(P.grp i ∩ A) = 0} = 1 by simpa only [card_eq_zero] using hc)
  have hb := mem_filter.mp (show B ∈ {A ∈ P.C | #(P.grp i ∩ A) = 0} by rw [hB]; exact mem_singleton_self _)
  have dis : Disjoint B (P.grp i) := Disjoint.symm (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hb.2))
  have hit {A : Line} (ha : A ∈ P.C) (hne : A ≠ B) : (P.grp i ∩ A).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hm : A ∈ {X ∈ P.C | #(P.grp i ∩ X) = 0} := mem_filter.mpr ⟨ha,by omega⟩
    rw [hB,mem_singleton] at hm; contradiction
  have hs7 (j) (hj : j ∈ P.grp i) : (∃ x ∈ B, extra P.C j = insert x (insert P.o (P.grp i))) ∧ lost P.C j B = 0 := by
    have jh := (mem_inter.mp hj).2
    have hL := lost_eq P.pack ((P.hd j).mp jh) hb.1
    have hp := lost_pos P.C j B
    have hpos : 0 < #(B ∩ extra P.C j) := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨xb,xj⟩ := mem_inter.mp hx
    have xo : x ≠ P.o := fun he => P.ho _ hb.1 (he ▸ xb)
    have xn : x ∉ P.grp i := disjoint_left.mp dis xb
    have on' : P.o ∉ P.grp i := fun hm => P.onH (mem_inter.mp hm).2
    have sub : P.grp i ⊆ extra P.C j := by
      rw [P.grp_eq hi jh (mem_inter.mp hj).1]
      exact inter_subset_left
    have eq : extra P.C j = insert x (insert P.o (P.grp i)) := by
      symm
      apply eq_of_subset_of_card_le (insert_subset xj (insert_subset (P.oX j) sub))
      rw [P.X7 jh,card_insert_of_notMem (by simp [xo,xn]),card_insert_of_notMem on',hs]
    refine ⟨⟨x,xb,eq⟩,?_⟩
    have s : B ∩ extra P.C j ⊆ {x} := by
      intro y hy
      obtain ⟨yb,yj⟩ := mem_inter.mp hy
      rw [eq,mem_insert,mem_insert] at yj
      exact mem_singleton.mpr (yj.elim id (fun h => False.elim (h.elim (fun e => P.ho _ hb.1 (e ▸ yb)) (disjoint_left.mp dis yb))))
    have := card_le_card s
    rw [card_singleton] at this; omega
  have coreB (A) (ha : A ∈ P.C) : #(A ∩ B) ≠ 0 := by
    by_cases h : A = B
    · rw [h,inter_self,P.pack.w _ hb.1]; decide
    obtain ⟨j,hj⟩ := hit ha h
    obtain ⟨hg,ja⟩ := mem_inter.mp hj
    have ht := (hs7 j hg).2
    unfold lost at ht
    have f := (sum_eq_zero_iff_of_nonneg (by intros; split <;> norm_num)).mp ht A (mem_filter.mpr ⟨ha,ja⟩)
    intro hz; simp [hz] at f
  refine ⟨B,hb.1,dis,?_,fun j hj => (hs7 j hj).1⟩
  intro j hj
  obtain ⟨jh,jn⟩ := mem_sdiff.mp hj
  constructor
  · have tot := cover_sum P.pack j (P.grp i)
    rw [ite_eq_right jn,hs] at tot
    by_contra no
    have hl : ∀ A ∈ link P.C j, (#(P.grp i ∩ A) : ℤ) = 1 := by
      intro A ha
      obtain ⟨ac,ja⟩ := mem_filter.mp ha
      have t1 := card_pos.mpr (hit ac (fun he => no (he ▸ ja)))
      have t2 := P.grp_inter hi ac
      omega
    rw [sum_congr rfl hl,sum_const,nsmul_eq_mul,show (#(link P.C j) : ℤ) = 6 from P.degH jh] at tot
    omega
  · rw [←lost_sum]
    refine sum_eq_zero fun A ha => sum_eq_zero fun D hd => ite_eq_right ?_
    obtain ⟨dc,jd⟩ := mem_filter.mp hd
    by_cases h : A = B
    · rw [h]; exact coreB _ dc
    obtain ⟨k,hk⟩ := hit ha h
    obtain ⟨kg,ka⟩ := mem_inter.mp hk
    obtain ⟨ki,kh⟩ := mem_inter.mp kg
    intro he
    apply jn
    rw [P.grp_eq hi kh ki,← P.sameGrp dc ha he jh kh jd ka]
    exact P.self jh
end Cap31.State
#print axioms Cap31.State.off
