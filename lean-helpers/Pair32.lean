import Base32
namespace Cap32.State
open ExtendPlane Finset
variable (P : State)

/-! Count incidences in the extra neighborhood of i on the link of j.
Each line there gives one point plus one for each disjoint partner. -/
lemma local_pair {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) :
    (#(extra P.C i ∩ extra P.C j) : ℤ) + ∑ B ∈ link P.C j, lost P.C i B =
      1 + if j ∈ extra P.C i then 6 else 0 := by
  have h := cover_sum P.pack j (extra P.C i)
  have e (B) (hb : B ∈ link P.C j) :
      (#(extra P.C i ∩ B) : ℤ) = 1 + lost P.C i B := by
    rw [inter_comm]; exact lost_eq P.pack ((P.hd i).mp hi) (mem_filter.mp hb).1
  rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul,
    show (#(link P.C j) : ℤ) = 6 from P.degH hj, P.X7 hi, P.degH hj] at h
  omega

lemma no_pairs (i j : Pt) : (∑ B ∈ link P.C j, lost P.C i B) = 0 ↔
    ∀ A ∈ link P.C i, ∀ B ∈ link P.C j, #(A ∩ B) ≠ 0 := by
  unfold lost
  rw [sum_comm, sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    show (0:ℤ) ≤ if _ then 1 else 0 by split <;> norm_num)]
  refine forall_congr' fun A => forall_congr' fun _ => ?_
  rw [sum_eq_zero_iff_of_nonneg (by intros; split <;> norm_num)]
  simp

lemma remote {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (hne : j ∉ extra P.C i) :
    extra P.C i ∩ extra P.C j = {P.o} ∧
      ∀ A ∈ link P.C i, ∀ B ∈ link P.C j, #(A ∩ B) ≠ 0 := by
  have t := P.local_pair hi hj
  rw [ite_eq_right hne] at t
  have u : 0 ≤ ∑ B ∈ link P.C j, lost P.C i B := sum_nonneg (fun B _ => lost_pos _ _ _)
  have sub : {P.o} ⊆ extra P.C i ∩ extra P.C j :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨P.oX _, P.oX _⟩)
  have b := card_le_card sub
  rw [card_singleton] at b
  exact ⟨(eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)).symm,
    (P.no_pairs i j).mp (by omega)⟩

lemma transX {i j k : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (hk : k ∈ P.H)
    (hjx : j ∈ extra P.C i) (hkx : k ∈ extra P.C i) : k ∈ extra P.C j := by
  by_contra no
  have a : i ∈ extra P.C j ∩ extra P.C k := mem_inter.mpr
    ⟨(ExtendPlane.symm i j).mp hjx, (ExtendPlane.symm i k).mp hkx⟩
  rw [(P.remote hj hk no).1, mem_singleton] at a
  exact P.onH (a ▸ hi)

theorem grp_eq {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (hjx : j ∈ extra P.C i) : P.grp i = P.grp j := by
  ext k
  simp only [grp, mem_inter]
  exact ⟨fun ⟨hkx,hk⟩ => ⟨P.transX hi hj hk hjx hkx,hk⟩,
    fun ⟨hkx,hk⟩ => ⟨P.transX hj hi hk ((ExtendPlane.symm i j).mp hjx) hkx,hk⟩⟩

theorem sep {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (hne : P.grp i ≠ P.grp j) : extra P.C i ∩ extra P.C j = {P.o} := by
  exact (P.remote hi hj (fun hx => hne (P.grp_eq hi hj hx))).1

theorem sameGrp {A B : Line} (ha : A ∈ P.C) (hb : B ∈ P.C) (hd : #(A ∩ B) = 0) {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (ia : i ∈ A) (jb : j ∈ B) : P.grp i = P.grp j := by
  apply P.grp_eq hi hj
  by_contra no
  exact (P.remote hi hj no).2 A (mem_filter.mpr ⟨ha,ia⟩) B (mem_filter.mpr ⟨hb,jb⟩) hd

theorem sameX {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (he : P.grp i = P.grp j) : extra P.C i = extra P.C j ↔ ∀ A ∈ link P.C i, ∀ B ∈ link P.C j, #(A ∩ B) ≠ 0 := by
  have hx : j ∈ extra P.C i := (mem_inter.mp (show j ∈ P.grp i by rw [he]; exact P.self hj)).1
  have t := P.local_pair hi hj
  rw [ite_eq_left hx] at t
  rw [← P.no_pairs]
  constructor
  · intro h; rw [h, inter_self, P.X7 hj] at t; omega
  intro h
  have x := P.X7 hi
  have y := P.X7 hj
  have l : extra P.C i ∩ extra P.C j = extra P.C i :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  exact eq_of_subset_of_card_le (l ▸ inter_subset_right) (by omega)
end Cap32.State
