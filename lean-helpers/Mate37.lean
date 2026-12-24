import Base37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)
def Mat (i : Pt) : Prop := ∃ j ∈ P.U, i ≠ j ∧ extra P.C i ∩ extra P.C j = ({i,j} : Line)
private lemma nat43 : Fintype.card Pt = 43 := by simp [Pt]

private lemma badRisk {i} (hi : i ∈ P.U) (h : P.Mat i) : 5 ≤ risk P.C i := by
  obtain ⟨j,hj,hne,hij⟩ := h
  have hi' : defect P.C i = 1 := (mem_filter.mp hi).2
  have hj' : defect P.C j = 1 := (mem_filter.mp hj).2
  have hji : j ∈ extra P.C i := (mem_inter.mp (show j ∈ extra P.C i ∩ extra P.C j by rw [hij];simp)).1
  have t := cover_sum P.pack j (extra P.C i)
  have v (B : Line) (hb : B ∈ link P.C j) :
      (#(extra P.C i ∩ B) : ℤ) = 1 + lost P.C i B := by
    rw [inter_comm, lost_eq P.pack hi' (mem_filter.mp hb).1]
  rw [hij,card_pair hne,sum_congr rfl v,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (#(link P.C j) : ℤ) = deg P.C j from rfl,extra_size nat43 P.pack, ite_eq_left hji] at t
  have b := sum_le_sum_of_subset_of_nonneg (show link P.C j ⊆ P.C from filter_subset _ _)
    (f:=lost P.C i) (fun _ _ _ => lost_pos _ _ _)
  rw [lost_sum] at b
  unfold defect at hi'
  norm_num at t
  linarith only [t,b,hi']

private lemma adjGe {i j} (hd : 1 ≤ defect P.C i) (hj : j ∈ extra P.C i) : 1 ≤ defect P.C j := by
  have t := regular nat43 P.pack j
  by_contra! hn
  have h := (ExtendPlane.symm _ _).mp hj
  rw [singleton_extra nat43 P.pack (show defect P.C j = 0 by omega), mem_singleton] at h
  subst j
  omega

theorem matClosed {i} (hi : i ∈ P.U) (h : P.Mat i) : extra P.C i ⊆ P.U := by
  have hi' : defect P.C i = 1 := (mem_filter.mp hi).2
  have t := P.badRisk hi h
  have k := risk_eq nat43 P.pack i
  rw [hi', P.size] at k
  have c := extra_size nat43 P.pack i
  have e := hi'; unfold defect at e
  intro j hj
  have z (x : Pt) (hx : x ∈ extra P.C i) (hn : x ∉ ({j} : Line)) : 0 ≤ defect P.C x - 1 := by
    have := P.adjGe (le_of_eq hi'.symm) hx
    omega
  have b := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hj) z
  rw [sum_singleton,sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  have := P.adjGe (le_of_eq hi'.symm) hj
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

theorem matFive {i} (hi : i ∈ P.U) (h : P.Mat i) : risk P.C i = 5 := by
  have t := risk_eq nat43 P.pack i
  have d : defect P.C i = 1 := (mem_filter.mp hi).2
  have e (j : Pt) (hj : j ∈ extra P.C i) : defect P.C j = 1 :=
    (mem_filter.mp (P.matClosed hi h hj)).2
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,extra_size nat43 P.pack,d,P.size] at t
  unfold defect at d
  omega

private theorem matSum {i j} (hj : j ∈ P.U) (hne : i ≠ j)
    (he : extra P.C i ∩ extra P.C j = ({i,j} : Line)) :
    ∑ B ∈ link P.C i, lost P.C j B = 5 := by
  have d : defect P.C j = 1 := (mem_filter.mp hj).2
  have h : i ∈ extra P.C j := (mem_inter.mp (show i ∈ extra P.C i ∩ extra P.C j by simp [he])).2
  have e := cover_sum P.pack i (extra P.C j)
  have u (B) (hb : B ∈ link P.C i) : (#(extra P.C j ∩ B) : ℤ) = 1 + lost P.C j B := by
    rw [inter_comm]; exact lost_eq P.pack d (mem_filter.mp hb).1
  rw [inter_comm,he,card_pair hne,extra_size nat43 P.pack,ite_eq_left h,sum_congr rfl u,
    sum_add_distrib,sum_const,nsmul_eq_mul,show (#(link P.C i) : ℤ) = deg P.C i from rfl] at e
  unfold defect at d
  omega

theorem matLost {i j} (hi : i ∈ P.U) (hj : j ∈ P.U) (hne : i ≠ j) (he : extra P.C i ∩ extra P.C j = ({i,j} : Line)) {A} (ha : A ∈ P.C) (hai : i ∈ A) : lost P.C j A = miss P.C A := by
  have f (B : Line) (_hb : B ∈ link P.C i) : lost P.C j B ≤ miss P.C B := by
    rw [miss,ExtendPlane.count,lost]
    simp_rw [inter_comm B]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; split <;> norm_num)
  have e := P.matFive hi ⟨j,hj,hne,he⟩
  rw [risk,←sum_filter] at e
  exact (sum_eq_sum_iff_of_le f).mp ((P.matSum hj hne he).trans e.symm) A (mem_filter.mpr ⟨ha,hai⟩)

theorem matNone {i j} (hi : i ∈ P.U) (hj : j ∈ P.U) (hne : i ≠ j) (he : extra P.C i ∩ extra P.C j = ({i,j} : Line)) {A} (ha : A ∈ P.C) (hai : i ∉ A) : lost P.C j A = 0 := by
  have e := sum_filter_add_sum_filter_not P.C (fun A => i ∈ A) (lost P.C j)
  have hji : P.Mat j := ⟨i,hi,hne.symm,by rw [inter_comm,he,pair_comm]⟩
  rw [lost_sum,P.matFive hj hji,← show link P.C i = {A ∈ P.C | i ∈ A} from rfl,
      P.matSum hj hne he] at e
  exact (sum_eq_zero_iff_of_nonneg (fun B _ => lost_pos P.C j B)).mp
    (show ∑ A ∈ P.C with i ∉ A, lost P.C j A = 0 by omega) _ (mem_filter.mpr ⟨ha,hai⟩)

#print axioms matNone
#print axioms matLost
end Cap37.State
