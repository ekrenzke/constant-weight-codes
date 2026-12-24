import Grid37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

/- With one perfect point and 37 lines the remaining defects are all 1.
For i ∈ U, the seven-point closed gap neighborhood N(i) = extra C i
meets each line in 1 or 2 points. Exactly five lines meet it twice.
Bad supplies j ∈ N(i), j ≠ i, such that N(i) ∩ N(j) = {i,j}. Then
summing over the lines through j accounts for all five excess hits.
Thus N(i) minus j is a clique. -/
namespace LocalGap

private theorem dn (hv : #P.V = 1) (x : Pt) :
    defect P.C x = 0 ∨ defect P.C x = 1 := by
  obtain ⟨v, hv'⟩ := card_eq_one.mp hv
  have dv : defect P.C v = 0 := (mem_filter.mp
    (show v ∈ P.V by simp [hv'])).2
  by_cases e : x = v
  · exact Or.inl (e ▸ dv)
  right
  have lo (i : Pt) (hi : i ∈ univ.erase v) : (1 : ℤ) ≤ defect P.C i := by
    have hne : defect P.C i ≠ 0 := by
      intro he
      have t : i ∈ P.V := mem_filter.mpr ⟨mem_univ _, he⟩
      rw [hv',mem_singleton] at t
      exact (mem_erase.mp hi).1 t
    have := regular (by rfl) P.pack i
    omega
  have t := total (by rfl) P.pack
  rw [P.size] at t
  have l := sum_erase_add univ (defect P.C) (mem_univ v)
  rw [dv] at l
  have eq : ∑ _i ∈ univ.erase v, (1 : ℤ) =
      ∑ i ∈ univ.erase v, defect P.C i := by
    rw [sum_const,card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num at *
    omega
  exact ((sum_eq_sum_iff_of_le lo).mp eq x (mem_erase.mpr ⟨e,mem_univ x⟩)).symm

private theorem d1 {i} (hi : i ∈ P.U) : defect P.C i = 1 := (mem_filter.mp hi).2

private theorem incl (hv : #P.V = 1) {i} (hi : i ∈ P.U) : extra P.C i ⊆ P.U := by
  intro j hj
  rcases dn P hv j with h|h
  · have hji := (ExtendPlane.symm i j).mp hj
    rw [singleton_extra (by rfl) P.pack h, mem_singleton] at hji
    exact hji ▸ hi
  exact mem_filter.mpr ⟨mem_univ _, h⟩

private theorem sz {i} (hi : i ∈ P.U) : #(extra P.C i) = 7 := by
  have t := extra_size (by rfl) P.pack i
  have u := d1 P hi
  unfold defect at u
  omega

private theorem hits (hv : #P.V = 1) {i} (hi : i ∈ P.U) :
    ∑ B ∈ P.C, lost P.C i B = 5 := by
  have t := risk_eq (by rfl) P.pack i
  have u := d1 P hi
  rw [sum_congr rfl (show ∀ j ∈ extra P.C i, defect P.C j = 1 from
        fun _ hj => d1 P (incl P hv hi hj)), sum_const, sz P hi, nsmul_eq_mul, u, P.size] at t
  rw [lost_sum]
  unfold defect at u
  norm_num at t
  omega

private theorem hits_le (hv : #P.V = 1) (i : Pt) {B} (hb : B ∈ P.C) :
    lost P.C i B ≤ 1 := by
  have t := ExtendPlane.line P.pack hb
  rw [P.size] at t
  have e := sum_le_sum (s:=B) (show ∀ j ∈ B, defect P.C j ≤ 1 from
    fun j _ => by have := dn P hv j; omega)
  rw [sum_const,P.pack.w B hb,nsmul_eq_mul] at e
  have l : miss P.C B ≤ 1 := by norm_num at t e; omega
  refine le_trans ?_ l
  rw [miss,ExtendPlane.count,lost]
  simp_rw [inter_comm B]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; split <;> norm_num)

private theorem mate_mem {i j : Pt}
    (h : extra P.C i ∩ extra P.C j = ({i,j} : Line)) : j ∈ extra P.C i :=
  (mem_inter.mp (show j ∈ extra P.C i ∩ extra P.C j by simp [h])).1

private theorem hits_through {i j} (hi : i ∈ P.U) (ne : i ≠ j)
    (h : extra P.C i ∩ extra P.C j = ({i,j} : Line)) :
    ∑ B ∈ link P.C j, lost P.C i B = 5 := by
  have e := cover_sum P.pack j (extra P.C i)
  have u (B) (hb : B ∈ link P.C j) :
      (#(extra P.C i ∩ B) : ℤ) = 1 + lost P.C i B := by
    rw [inter_comm]; exact lost_eq P.pack (d1 P hi) (mem_filter.mp hb).1
  rw [h, card_pair ne, sz P hi, ite_eq_left (mate_mem P h), sum_congr rfl u,
    sum_add_distrib,sum_const,nsmul_eq_mul,show (#(link P.C j) : ℤ) = deg P.C j from rfl] at e
  omega

private theorem vanish (hv : #P.V = 1) {i j} (hi : i ∈ P.U) (ne : i ≠ j)
    (h : extra P.C i ∩ extra P.C j = ({i,j} : Line))
    {B} (hb : B ∈ P.C) (hn : j ∉ B) : lost P.C i B = 0 := by
  have e := sum_filter_add_sum_filter_not P.C (fun A => j ∈ A) (lost P.C i)
  rw [hits P hv hi, ← show link P.C j = {A ∈ P.C | j ∈ A} from rfl,
      hits_through P hi ne h] at e
  exact (sum_eq_zero_iff_of_nonneg (fun B _ => lost_pos P.C i B)).mp
    (show ∑ A ∈ P.C with j ∉ A, lost P.C i A = 0 by omega) _ (mem_filter.mpr ⟨hb,hn⟩)

private theorem clique (hv : #P.V = 1) {i j} (hi : i ∈ P.U) (ne : i ≠ j)
    (h : extra P.C i ∩ extra P.C j = ({i,j} : Line))
    {x y} (hx : x ∈ (extra P.C i).erase j) (hy : y ∈ (extra P.C i).erase j) :
    y ∈ extra P.C x := by
  by_cases hxy : y = x
  · subst y; exact self_extra _
  refine mem_filter.mpr ⟨mem_univ _, Or.inr ((pair_iff x y).mpr ?_)⟩
  intro B hb hx' hy'
  have t := lost_eq P.pack (d1 P hi) hb
  have l : #(B ∩ (extra P.C i).erase j) ≤ 1 := by
    rw [inter_erase]
    by_cases hj : j ∈ B
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hj, mate_mem P h⟩)]
      have := hits_le P hv i hb
      omega
    · rw [erase_eq_of_notMem (fun hh => hj (mem_inter.mp hh).1)]
      rw [vanish P hv hi ne h hb hj] at t
      omega
  exact hxy (card_le_one_iff.mp l (mem_inter.mpr ⟨hy',hy⟩) (mem_inter.mpr ⟨hx',hx⟩))

variable (bad : P.Bad)
private noncomputable def m (i : Pt) : Pt :=
  if h : i ∈ P.U then Classical.choose (bad i h) else i
private noncomputable def K (i : Pt) : Line := (extra P.C i).erase (m P bad i)

private theorem spec {i} (hi : i ∈ P.U) :
    m P bad i ∈ P.U ∧ i ≠ m P bad i ∧
    extra P.C i ∩ extra P.C (m P bad i) = ({i,m P bad i} : Line) := by
  rw [m, dite_eq_left hi]
  exact Classical.choose_spec (bad i hi)

private theorem center {i} (hi : i ∈ P.U) : i ∈ K P bad i :=
  mem_erase.mpr ⟨(spec P bad hi).2.1,self_extra _⟩

private theorem out {i} : m P bad i ∉ K P bad i := notMem_erase _ _

private theorem six {i} (hi : i ∈ P.U) : #(K P bad i) = 6 := by
  rw [K, card_erase_of_mem (mate_mem P (spec P bad hi).2.2), sz P hi]

private theorem const (hv : #P.V = 1) {i j} (hi : i ∈ P.U) (hj : j ∈ K P bad i) :
    K P bad j = K P bad i := by
  have hj' := incl P hv hi (mem_erase.mp hj).2
  have cn (x : Pt) (hx : x ∈ K P bad i) : K P bad i ⊆ extra P.C x :=
    fun _ hy => clique P hv hi (spec P bad hi).2.1 (spec P bad hi).2.2 hx hy
  have rem : m P bad j ∉ K P bad i := by
    intro h
    have a := card_le_card (subset_inter (cn j hj) (cn _ h))
    rw [(spec P bad hj').2.2,card_pair (spec P bad hj').2.1,six P bad hi] at a
    omega
  symm
  apply eq_of_subset_of_card_le _ (by rw [six P bad hj',six P bad hi])
  intro x hx
  exact mem_erase.mpr ⟨by rintro rfl; contradiction,cn _ hj hx⟩

private theorem swap (hv : #P.V = 1) {i} (hi : i ∈ P.U) : m P bad (m P bad i) = i := by
  by_contra ne
  have h : i ∈ K P bad (m P bad i) := mem_erase.mpr ⟨Ne.symm ne,
    (ExtendPlane.symm i _).mp (mate_mem P (spec P bad hi).2.2)⟩
  have a := center P bad (spec P bad hi).1
  rw [← const P bad hv (spec P bad hi).1 h] at a
  exact out P bad a

end LocalGap

open LocalGap in
noncomputable def cluster (hv : #P.V = 1) (bad : P.Bad) : P.Cluster where
  K := K P bad
  m := m P bad
  mem := fun _ hi => center P bad hi
  sub := fun _ hi _ hx => incl P hv hi (mem_erase.mp hx).2
  const := fun _ hi _ hj => LocalGap.const P bad hv hi hj
  size := fun _ hi => six P bad hi
  mate := fun _ hi => (spec P bad hi).1
  invol := fun _ hi => swap P bad hv hi
  out := fun _ _ => LocalGap.out P bad
  gap := fun _ hi => (insert_erase (mate_mem P (spec P bad hi).2.2)).symm

#print axioms cluster
end Cap37.State
