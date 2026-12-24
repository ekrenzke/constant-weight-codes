import Small37
import Many37
import Split37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

private lemma matPure {i} (hi : i ∈ P.U) (h : P.Mat i) {A} (ha : A ∈ rogue P.C) (hai : i ∈ A) : A ⊆ P.U := by
  have r := P.matFive hi h
  have d := P.matDegree hi h
  unfold deg rogue at d
  rw [count, sum_filter] at d
  have lowb (B : Line) (_ : B ∈ P.C) :
      (if miss P.C B ≠ 0 then if i ∈ B then (1 : ℤ) else 0 else 0) ≤ if i ∈ B then miss P.C B else 0 := by
    have : 0 ≤ miss P.C B := by unfold miss;omega
    split_ifs <;> omega
  have e := (sum_eq_sum_iff_of_le lowb).mp (d.trans r.symm) A (mem_filter.mp ha).1
  rw [ite_eq_left (mem_filter.mp ha).2,ite_eq_left hai,ite_eq_left hai] at e
  have l := line P.pack (mem_filter.mp ha).1
  rw [P.size,←e] at l
  have eq : ∑ _ ∈ A, (1 : ℤ) = ∑ x ∈ A, defect P.C x := by
    rw [sum_const,nsmul_eq_mul,P.pack.w _ (mem_filter.mp ha).1,l]; norm_num
  intro x hx
  have t := (sum_eq_sum_iff_of_le (fun y hy => (low (by rfl) P.pack ha hy).1)).mp eq x hx
  exact mem_filter.mpr ⟨mem_univ _,t.symm⟩

private lemma lostMat {i} (hi : i ∈ P.U) {B} (hb : B ∈ P.C) (hp : 0 < lost P.C i B)
    (bu : B ∩ extra P.C i ⊆ P.U) : P.Mat i := by
  have di : defect P.C i = 1 := (mem_filter.mp hi).2
  have := lost_eq P.pack di hb
  have t : 1 < #(B ∩ extra P.C i) := by omega
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp t
  apply P.split37 hi (mem_inter.mpr ⟨(mem_inter.mp hx).2,bu hx⟩) (mem_inter.mpr ⟨(mem_inter.mp hy).2,bu hy⟩)
  intro g
  exact ((pair_iff x y).mp ((mem_filter.mp g).2.resolve_left n.symm)) B hb (mem_inter.mp hx).1 (mem_inter.mp hy).1

private lemma spread {i} (hi : i ∈ P.U) (h : P.Mat i) : #P.V = 1 := by
  have d := P.matDegree hi h
  unfold deg at d
  obtain ⟨A,ha'⟩ := card_pos.mp (show 0 < #{A ∈ rogue P.C | i ∈ A} by omega)
  obtain ⟨ha,hai⟩ := mem_filter.mp ha'
  have au := P.matPure hi h ha hai
  obtain ⟨j,hj,n,e⟩ := h
  have m : P.Mat j := ⟨i,hi,n.symm,by rw [inter_comm,e,pair_comm]⟩
  have l := P.matLost hi hj n e (mem_filter.mp ha).1 hai
  obtain ⟨B,b,b0⟩ : ∃ B ∈ link P.C j, #(B ∩ A) = 0 := by
    by_contra! z
    have q : lost P.C j A = 0 := sum_eq_zero (fun B hb => ite_eq_right (z B hb))
    exact (mem_filter.mp ha).2 (l.symm.trans q)
  obtain ⟨hb,bj⟩ := mem_filter.mp b
  have b1 : #(A ∩ B) = 0 := by rw [inter_comm,b0]
  have rb : B ∈ rogue P.C := by
    refine mem_filter.mpr ⟨hb, ?_⟩
    have p := card_pos.mpr (show {X ∈ P.C | #(B ∩ X) = 0}.Nonempty from ⟨A,mem_filter.mpr ⟨(mem_filter.mp ha).1,b0⟩⟩)
    unfold miss;omega
  have bu := P.matPure hj m rb bj
  apply P.many37 ha
  intro x hx
  apply P.matDegree (au hx)
  apply P.lostMat (au hx) hb _ (Subset.trans inter_subset_left bu)
  have q := single_le_sum (s:=link P.C x) (a:=A) (f:=fun X => if #(X ∩ B) = 0 then (1 : ℤ) else 0)
    (fun _ _ => by split <;> omega) (mem_filter.mpr ⟨(mem_filter.mp ha).1,hx⟩)
  rw [ite_eq_left b1] at q
  exact lt_of_lt_of_le (by decide) q

private lemma allMat (hv : #P.V = 1) : P.Bad := by
  have pos (x : Pt) (_ : x ∈ univ) : (1 : ℤ) - (if x ∈ P.V then 1 else 0) ≤ defect P.C x := by
    have := regular (by rfl) P.pack x
    simp [V]; split <;> omega
  have eq : ∑ x : Pt, ((1 : ℤ) - (if x ∈ P.V then 1 else 0)) = ∑ x, defect P.C x := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← count,
      filter_mem_eq_inter,univ_inter,hv,total (by rfl) P.pack,P.size]; norm_num
  intro i hi
  have di : defect P.C i = 1 := (mem_filter.mp hi).2
  have all (x) (hx : x ∈ extra P.C i) : defect P.C x = 1 := by
    have t := (sum_eq_sum_iff_of_le pos).mp eq x (mem_univ _)
    by_cases e : x ∈ P.V
    · have dx : defect P.C x = 0 := (mem_filter.mp e).2
      have y := (ExtendPlane.symm _ _).mp hx
      rw [singleton_extra (by rfl) P.pack dx,mem_singleton] at y
      subst x; exact di
    rw [ite_eq_right e] at t; omega
  have t := risk_eq (by rfl) P.pack i
  rw [di,P.size,sum_congr rfl all,sum_const,nsmul_eq_mul] at t
  have s := extra_size (by rfl) P.pack i
  obtain ⟨B,hb,p⟩ : ∃ B ∈ P.C, 0 < lost P.C i B := by
    by_contra! z
    have r := sum_nonpos z
    rw [lost_sum] at r
    unfold defect at di; omega
  exact P.lostMat hi hb p (fun x hx => mem_filter.mpr ⟨mem_univ _,all x (mem_inter.mp hx).2⟩)

/-- Either all U neighborhoods are cliques, or all are in the mate configuration. -/
theorem dich37 : P.Good ∨ (#P.V = 1 ∧ P.Bad) := by
  by_cases g : P.Good
  · exact Or.inl g
  unfold Good at g
  push Not at g
  obtain ⟨i,hi,x,hx,y,hy,n⟩ := g
  have v := P.spread hi (P.split37 hi hx hy n)
  exact Or.inr ⟨v,P.allMat v⟩

end Cap37.State
#print axioms Cap37.State.dich37
