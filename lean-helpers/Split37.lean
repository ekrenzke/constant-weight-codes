import Diamond37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

private lemma coll {x y : Pt} (h : y ∉ extra P.C x) :
    ∃ A ∈ P.C, x ∈ A ∧ y ∈ A := by
  by_contra! hh
  exact h (mem_filter.mpr ⟨mem_univ _, Or.inr ((pair_iff x y).mpr hh)⟩)

private lemma rUpper {i : Pt} (hi : i ∈ P.U) :
    risk P.C i ≤ (#(P.G i) : ℤ) - 2 := by
  have di : defect P.C i = 1 := (mem_filter.mp hi).2
  have r := risk_eq (Fintype.card_fin 43) P.pack i
  rw [di,P.size] at r
  have sz := extra_size (Fintype.card_fin 43) P.pack i
  have h (x) (hx : x ∈ extra P.C i) : (2 : ℤ) - (if x ∈ P.U then 1 else 0) ≤ defect P.C x := by
    have dx := regular (Fintype.card_fin 43) P.pack x
    have n : defect P.C x ≠ 0 := by
      intro e
      have t := (ExtendPlane.symm _ _).mp hx
      rw [singleton_extra (Fintype.card_fin 43) P.pack e,mem_singleton] at t
      subst x; omega
    simp [U]; split <;> omega
  have t := sum_le_sum h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← count,filter_mem_eq_inter] at t
  unfold defect at di
  have h6 : deg P.C i = 6 := by omega
  rw [h6] at r sz
  norm_num at r sz
  rw [sz] at t
  unfold G
  have tt := add_le_add_left t (risk P.C i)
  rw [r] at tt
  omega

def via (x y : Pt) (A : Line) : Prop := x ∈ A ∨ y ∈ A
instance (x y : Pt) (A : Line) : Decidable (via x y A) := by unfold via; infer_instance

def routes (x y z : Pt) : ℤ := ∑ A ∈ P.C, if via x y A then if z ∈ A then 1 else 0 else 0

private lemma reach {i x y z : Pt} (hx : x ∈ P.G i) (hy : y ∈ P.G i)
    (n : y ∉ extra P.C x) (ne : i ≠ z) : 1 ≤ P.routes x y z := by
  obtain ⟨A,hA,v,a⟩ : ∃ A ∈ P.C, via x y A ∧ z ∈ A := by
    by_cases h : z ∈ extra P.C x
    · obtain ⟨A,hA,a,b⟩ := P.coll (show z ∉ extra P.C y from fun e => n (P.diamond_trans hx hy ne h e))
      exact ⟨A,hA,Or.inr a,b⟩
    obtain ⟨A,hA,a,b⟩ := P.coll h
    exact ⟨A,hA,Or.inl a,b⟩
  have t := single_le_sum (f:=fun A => if via x y A then if z ∈ A then (1 : ℤ) else 0 else 0)
    (fun _ _ => by split_ifs <;> omega) hA
  rw [ite_eq_left v,ite_eq_left a] at t
  exact t

private lemma same6 {x y : Pt} (hx : x ∈ P.U) :
    P.routes x y x = 6 ∧ P.routes y x x = 6 := by
  have dx : defect P.C x = 1 := (mem_filter.mp hx).2
  unfold defect deg at dx
  rw [count] at dx
  have a : ∑ A ∈ P.C, (if x ∈ A then 1 else (0 : ℤ)) = 6 := by linarith only [dx]
  constructor <;> unfold routes <;> rw [← a] <;> apply sum_congr rfl <;> intro A _ <;> by_cases h : x ∈ A <;> simp [via,h]

private lemma routes_sum {i x y : Pt} (hi : i ∈ P.U) (hx : x ∈ P.G i) (hy : y ∈ P.G i)
    (n : y ∉ extra P.C x) :
    ∑ z ∈ extra P.C i, P.routes x y z + ∑ A ∈ P.C, (if via x y A then 0 else lost P.C i A)
      ≤ 9 + (#(P.G i) : ℤ) := by
  obtain ⟨B,b,bx,by'⟩ := P.coll n
  have ux : defect P.C x = 1 := (mem_filter.mp (mem_inter.mp hx).2).2
  have uy : defect P.C y = 1 := (mem_filter.mp (mem_inter.mp hy).2).2
  have ui : defect P.C i = 1 := (mem_filter.mp hi).2
  have bd (A) (hA : A ∈ P.C) :
      (∑ z ∈ extra P.C i, if via x y A then if z ∈ A then (1 : ℤ) else 0 else 0) +
      (if via x y A then 0 else lost P.C i A) ≤
      (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) - (if A = B then 1 else 0) + lost P.C i A := by
    by_cases v : via x y A
    · simp only [ite_eq_left v, add_zero]
      rw [← count, filter_mem_eq_inter, inter_comm, lost_eq P.pack ui hA]
      by_cases eq : A = B
      · subst A; simp [bx,by']
      rw [ite_eq_right eq]; unfold via at v; rcases v with v|v <;> simp [v] <;> split_ifs <;> omega
    simp only [ite_eq_right v, sum_const_zero, zero_add]
    have ne : A ≠ B := by rintro rfl; exact v (Or.inl bx)
    rw [ite_eq_right ne]; split_ifs <;> omega
  unfold routes; rw [sum_comm]
  have a := sum_le_sum bd
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,← count,← count,
    sum_ite_eq', ite_eq_left b,lost_sum] at a
  unfold defect deg at ux uy
  have := P.rUpper hi
  linarith only [this,a,ux,uy]

set_option maxHeartbeats 600000 in
private lemma isolateBudget {i x y : Pt} (hi : i ∈ P.U) (hx : x ∈ P.G i) (hy : y ∈ P.G i)
    (n : y ∉ extra P.C x) :
    extra P.C i ⊆ P.U ∧ ∀ A ∈ P.C, ¬ via x y A → #(A ∩ extra P.C i) ≤ 1 := by
  have ni : i ≠ x := by rintro rfl; exact n (mem_inter.mp hy).1
  have nj : i ≠ y := by rintro rfl; exact n ((ExtendPlane.symm _ _).mp (mem_inter.mp hx).1)
  have nx : x ≠ y := by rintro rfl; exact n (self_extra x)
  have low (z : Pt) (_hz : z ∈ extra P.C i) : (1 : ℤ) + (if z = x then 5 else 0) +
      (if z = y then 5 else 0) - (if z = i then 1 else 0) ≤ P.routes x y z := by
    by_cases e : z = x
    · subst z; simp [nx,ni.symm,(P.same6 (y:=y) (mem_inter.mp hx).2).1]
    by_cases f : z = y
    · subst z; simp [nx.symm,nj.symm,(P.same6 (y:=x) (mem_inter.mp hy).2).2]
    rw [ite_eq_right e,ite_eq_right f]
    by_cases g : z = i
    · rw [ite_eq_left g]; norm_num
      apply sum_nonneg; intro A _; split_ifs <;> omega
    rw [ite_eq_right g]; exact P.reach hx hy n (Ne.symm g)
  have e := sum_le_sum low
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_ite_eq',ite_eq_left (mem_inter.mp hx).1,sum_ite_eq',ite_eq_left (mem_inter.mp hy).1,
    sum_ite_eq',ite_eq_left (self_extra _)] at e
  have ui : defect P.C i = 1 := (mem_filter.mp hi).2
  have sz : #(extra P.C i) = 7 := by
    have := extra_size (Fintype.card_fin 43) P.pack i
    unfold defect at ui
    omega
  rw [sz] at e
  have t := P.routes_sum hi hx hy n
  have p (A) (_ : A ∈ P.C) : 0 ≤ if via x y A then 0 else lost P.C i A := by
    split; exact le_rfl; exact lost_pos _ _ _
  have q := sum_nonneg p
  have c : P.G i ⊆ extra P.C i := inter_subset_left
  have l := card_le_card c
  constructor
  · have eq := eq_of_subset_of_card_le c (by omega)
    rw [← eq]
    exact inter_subset_right
  intro A hA na
  have u := single_le_sum p hA
  rw [ite_eq_right na] at u
  have := lost_eq P.pack ui hA
  omega

private lemma ifNotIso {i x : Pt} (_nx : i ≠ x) (hx : x ∈ extra P.C i)
    (n : extra P.C i ∩ extra P.C x ≠ ({i,x} : Line)) :
    ∃ u ∈ extra P.C i, u ∈ extra P.C x ∧ i ≠ u ∧ x ≠ u := by
  by_contra! b
  apply n
  ext u
  rw [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨a,c⟩
    by_cases e : i = u
    · exact Or.inl e.symm
    exact Or.inr (b u a c e).symm
  rintro (e|e) <;> subst u
  · exact ⟨self_extra i, (ExtendPlane.symm _ _).mp hx⟩
  · exact ⟨hx,self_extra x⟩

private lemma noPair {A : Line} (ha : A ∈ P.C) {x y : Pt} (hx : x ∈ A) (hy : y ∈ A)
    (n : x ≠ y) (e : y ∈ extra P.C x) : False :=
  ((pair_iff x y).mp ((mem_filter.mp e).2.resolve_left n.symm)) A ha hx hy

/-- Failure of cliques in a degree-six point's noncollinearity neighborhood
forces a neighbor with no other common noncollinearity. -/
theorem split37 {i : Pt} (hi : i ∈ P.U) {x y} (hx : x ∈ P.G i) (hy : y ∈ P.G i)
    (n : y ∉ extra P.C x) :
    ∃ j ∈ P.U, i ≠ j ∧ extra P.C i ∩ extra P.C j = ({i,j} : Line) := by
  have ni : i ≠ x := by rintro rfl; exact n (mem_inter.mp hy).1
  have nj : i ≠ y := by rintro rfl; exact n ((ExtendPlane.symm _ _).mp (mem_inter.mp hx).1)
  by_contra! bad
  obtain ⟨u,ui,ux,iu,xu⟩ := P.ifNotIso ni (mem_inter.mp hx).1 (bad x (mem_inter.mp hx).2 ni)
  obtain ⟨v,vi,vy,iv,yv⟩ := P.ifNotIso nj (mem_inter.mp hy).1 (bad y (mem_inter.mp hy).2 nj)
  obtain ⟨all,only⟩ := P.isolateBudget hi hx hy n
  have nv : v ∉ extra P.C x := fun vx => n (P.diamond_trans hx hy iv vx vy)
  have vu : v ∉ extra P.C u := fun uv => nv (P.diamond_trans hx (mem_inter.mpr ⟨vi,all vi⟩)
    iu ux ((ExtendPlane.symm _ _).mp uv))
  obtain ⟨A,ha,ua,va⟩ := P.coll vu
  have t := only A ha (by
    rintro (a|a)
    · exact P.noPair ha a ua xu ux
    · exact P.noPair ha a va yv vy)
  have eq := card_le_one_iff.mp t (mem_inter.mpr ⟨ua,ui⟩) (mem_inter.mpr ⟨va,vi⟩)
  subst v; exact vu (self_extra u)
end Cap37.State
#print axioms Cap37.State.split37
