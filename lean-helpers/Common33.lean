import Stats33
open Finset
namespace P33
namespace Design
variable (P : Design)
private def wt (X : Row) := ∑ i ∈ P.R X, P.d i

private theorem incidence (S : Finset Pt) (U : Finset Row) (f : Pt → ℕ) :
    ∑ X ∈ U, ∑ i ∈ P.R X ∩ S, f i = ∑ i ∈ S, (P.T i ∩ U).card * f i := by
  have e X : P.R X ∩ S = S.filter (fun i => X ∈ P.T i) := by ext; simp [P.inc, and_comm]
  have g i : P.T i ∩ U = U.filter (fun X => X ∈ P.T i) := by ext; simp [and_comm]
  simp_rw [e, g, sum_filter]
  rw [sum_comm]
  simp [← g,inter_comm]

private theorem zero_iff (X : Row) : P.wt X = 0 ↔ X ∈ P.pure := by
  simp [wt, pure, subset_iff, high, low]

private theorem wt_bound : (∑ X, P.wt X) ≤ 30 ∧
    ((∑ X, P.wt X) = 30 → ∀ X, P.wt X = (P.R X ∩ P.low).card) := by
  have e := P.incidence univ univ P.d
  simp only [inter_univ] at e
  have h i (_ : i ∈ univ) : (P.T i).card * P.d i ≤ 5 * P.d i := by
    by_cases h : P.d i = 0
    · simp [h]
    · apply Nat.mul_le_mul_right; unfold d at h; omega
  have g : (∑ i, 5 * P.d i) = 30 := by rw [← mul_sum, P.total]; decide
  change (∑ X, ∑ i ∈ P.R X, P.d i) ≤ 30 ∧ _
  constructor
  · rw [e, ← g]; exact sum_le_sum h
  intro he X
  have he' : (∑ i, (P.T i).card * P.d i) = ∑ i, 5 * P.d i := e.symm.trans (he.trans g.symm)
  have hf i : P.d i = if 0 < P.d i then 1 else 0 := by
    have hh := (sum_eq_sum_iff_of_le h).mp he' i (mem_univ i)
    split
    · rename_i hp
      have := Nat.eq_of_mul_eq_mul_right hp hh
      unfold d at *; omega
    · omega
  have er : P.R X ∩ P.low = (P.R X).filter fun i => 0 < P.d i := by ext; simp [low]
  rw [wt, er, card_filter]
  exact sum_congr rfl (fun i _ => hf i)

private theorem counts (M : Row) (hm : M ∉ P.pure) (h : ∀ X ∈ P.pure, X ∈ P.away M) :
    P.low.card = 6 ∧ P.pure.card = 1 + (P.R M ∩ P.low).card ∧
    (∀ X, X ≠ M → (P.R X ∩ P.low).card ≤ 1) ∧
    (∀ X, X ≠ M → X ∉ P.pure → (P.R X ∩ P.low).card = 1) := by
  let U := (univ \ P.pure).erase M
  have hM : M ∈ univ \ P.pure := mem_sdiff.mpr ⟨mem_univ _,hm⟩
  have hc : U.card + 1 + P.pure.card = 32 := by
    have g := card_sdiff_add_card_eq_card (subset_univ P.pure)
    rw [show U.card = _ from card_erase_of_mem hM]
    have hp := card_pos.mpr (show (univ \ P.pure).Nonempty from ⟨M,hM⟩)
    simp [Row] at g; omega
  have hw : (∑ X, P.wt X) = (∑ X ∈ U, P.wt X) + P.wt M := by
    rw [show (∑ X ∈ U, P.wt X) + P.wt M = _ from sum_erase_add _ _ hM]
    exact (sum_subset (sdiff_subset : univ \ P.pure ⊆ univ) (by
      intro X hx hn; apply (P.zero_iff X).mpr; by_contra hh; exact hn (mem_sdiff.mpr ⟨hx,hh⟩))).symm
  have hg (X) (hx : X ∈ U) : 1 ≤ P.wt X := Nat.pos_of_ne_zero
    (mt (P.zero_iff X).mp (mem_sdiff.mp (mem_erase.mp hx).2).2)
  have hl := sum_le_sum hg
  simp only [sum_const, smul_eq_mul, mul_one] at hl
  have ha := card_le_card (show P.pure ⊆ P.away M from fun {X} => h X)
  rw [P.away_card] at ha
  change P.pure.card ≤ 1 + P.wt M at ha
  obtain ⟨hb,eq⟩ := P.wt_bound
  have ht : (∑ X, P.wt X) = 30 := by omega
  have he := eq ht
  have hlc : P.low.card = 6 := by
    have g := P.incidence P.low univ (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one, inter_univ] at g
    simp_rw [he] at ht
    have l : (∑ i ∈ P.low, (P.T i).card) ≤ ∑ _ ∈ P.low, 5 := by
      apply sum_le_sum; intro i hi; have := (mem_filter.mp hi).2; unfold d at this; omega
    simp at l; have := P.low_card; omega
  have hu (X) (hne : X ≠ M) (hn : X ∉ P.pure) : (P.R X ∩ P.low).card = 1 := by
    rw [← he]
    exact ((sum_eq_sum_iff_of_le hg).mp (by simp; omega) X
      (mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩)).symm
  refine ⟨hlc, by rw [← he]; omega, ?_,hu⟩
  intro X hne
  by_cases hx : X ∈ P.pure
  · rw [← he, (P.zero_iff X).mpr hx]; decide
  · exact (hu X hne hx).le

private theorem dbl (S : Finset Pt) (U : Finset Row) :
    ∑ X ∈ U, (P.R X ∩ S).card = ∑ i ∈ S, (P.T i ∩ U).card := by
  simpa using P.incidence S U (fun _ => 1)

private theorem high_stats (i : Pt) (hi : i ∉ P.low) :
    (P.T i).card = 6 ∧ (P.gap i).card = 2 := by
  have hd : P.d i = 0 := by simpa [low] using hi
  rw [P.gap_card, hd]; unfold d at hd; have := P.col i; omega

private theorem pure_meets (X : Row) (hx : X ∈ P.pure) (M : Row) (hm : X ∈ P.away M)
    (Y : Row) (hy : Y ≠ M) (hy' : Y ≠ X) : (P.R Y ∩ P.R X).card = 1 := by
  have h := P.away_card X
  rw [show (∑ i ∈ P.R X, P.d i) = 0 from (P.zero_iff X).mpr hx] at h
  have hx' : M ∈ P.away X := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2.symm⟩
  have he : Y ∉ P.away X := fun hh => hy (card_le_one.mp h.le _ hh _ hx')
  have hn : ¬ Disjoint (P.R Y) (P.R X) := fun hh => he (mem_filter.mpr ⟨mem_univ _,hh.symm⟩)
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero] at hn
  have := P.lin Y X hy'; omega

private theorem gap_bound (i : Pt) (S : Finset Pt) (hi : i ∉ S) :
    S.card ≤ (P.gap i).card + ∑ X ∈ P.T i, (P.R X ∩ S).card := by
  rw [P.dbl]
  have h j (hj : j ∈ S) : 1 ≤ (if j ∈ P.gap i then 1 else 0) + (P.T j ∩ P.T i).card := by
    split
    · omega
    · rename_i hn
      have hd : ¬Disjoint (P.T j) (P.T i) := fun h => hn (mem_filter.mpr
        ⟨mem_univ _,fun eq => hi (eq.symm ▸ hj), h.symm⟩)
      rw [disjoint_iff_inter_eq_empty, ← card_eq_zero] at hd; omega
  have l := sum_le_sum h
  rw [sum_add_distrib, ← card_filter] at l
  simp only [sum_const, smul_eq_mul, mul_one] at l
  exact l.trans (Nat.add_le_add_right (card_le_card fun j hj => (mem_filter.mp hj).2) _)

private theorem pure_degree (M : Row) (h : ∀ X ∈ P.pure, X ∈ P.away M)
    (hl : P.low.card = 6) (hu : ∀ X, X ≠ M → (P.R X ∩ P.low).card ≤ 1)
    (i : Pt) (hi : i ∉ P.low) (hn : i ∉ P.R M) :
    (P.T i ∩ P.pure).card ≤ 2 ∧ 2 * (P.T i ∩ P.pure).card ≤ 2 + (P.R M ∩ P.low).card := by
  obtain ⟨ht,hg⟩ := P.high_stats i hi
  let U := P.T i \ P.pure
  have he : U.card + (P.T i ∩ P.pure).card = 6 := (card_sdiff_add_card_inter _ _).trans ht
  have ne X (hx : X ∈ P.T i) : X ≠ M := by rintro rfl; exact hn ((P.inc X i).mpr hx)
  have e (S : Finset Pt) (hs : S ⊆ P.R M ∪ P.low) :
      (∑ X ∈ P.T i, (P.R X ∩ S).card) = ∑ X ∈ U, (P.R X ∩ S).card := by
    symm; apply sum_subset sdiff_subset
    intro X hx hn'
    have hp : X ∈ P.pure := by by_contra ha; exact hn' (mem_sdiff.mpr ⟨hx,ha⟩)
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    apply disjoint_left.mpr
    intro j hj hj'
    rcases mem_union.mp (hs hj') with h1|h1
    · exact disjoint_left.mp (mem_filter.mp (h X hp)).2 h1 hj
    · exact (mem_sdiff.mp ((mem_filter.mp hp).2 hj)).2 h1
  have a := P.gap_bound i P.low hi
  rw [e _ subset_union_right,hl,hg] at a
  have a' : (∑ X ∈ U, (P.R X ∩ P.low).card) ≤ ∑ _ ∈ U, 1 :=
    sum_le_sum fun X hx => hu X (ne X (mem_sdiff.mp hx).1)
  have b := P.gap_bound i (P.R M ∪ P.low) (by simp [hn,hi])
  rw [e _ (Subset.refl _),hg] at b
  have b' : (∑ X ∈ U, (P.R X ∩ (P.R M ∪ P.low)).card) ≤ ∑ _ ∈ U, 2 := by
    apply sum_le_sum
    intro X hx
    rw [inter_union_distrib_left]
    have hne := ne X (mem_sdiff.mp hx).1
    exact (card_union_le _ _).trans (Nat.add_le_add (P.lin X M hne) (hu X hne))
  have hc := card_union_add_card_inter (P.R M) P.low
  rw [hl,P.row] at hc
  simp only [sum_const, smul_eq_mul,mul_one] at a' b'
  omega

private theorem mate_high (M : Row) (h : ∀ X ∈ P.pure, X ∈ P.away M)
    (hl : P.low.card = 6) (hu : ∀ X, X ≠ M → X ∉ P.pure → (P.R X ∩ P.low).card = 1)
    (i : Pt) (hi : i ∉ P.low) (hn : i ∈ P.R M) : (P.R M ∩ P.low).card ≤ 1 := by
  have ht := (P.high_stats i hi).1
  have hm := (P.inc M i).mp hn
  have hd : (∑ X ∈ P.T i, (P.R X ∩ P.low).card) ≤ ∑ _ ∈ P.low, 1 := by
    rw [P.dbl]
    exact sum_le_sum fun j hj => P.dualLin j i (by rintro rfl; contradiction)
  have e X (hx : X ∈ (P.T i).erase M) : (P.R X ∩ P.low).card = 1 := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact hu X hne (fun hp => disjoint_left.mp (mem_filter.mp (h X hp)).2 hn ((P.inc X i).mpr hx))
  rw [← sum_erase_add _ _ hm, sum_congr rfl e, sum_const, card_erase_of_mem hm, ht,
    sum_const, hl] at hd
  simp at hd; omega

end Design
open Design
set_option maxHeartbeats 800000 in
theorem noCommon (P : Design) (M : Row) (hm : M ∉ P.pure) (h : ∀ X ∈ P.pure, X ∈ P.away M) : False := by
  obtain ⟨hl,hp,hu,hv⟩ := P.counts M hm h
  have hk : 1 ≤ (P.R M ∩ P.low).card := by
    by_contra! hh
    apply hm
    apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hn => Nat.not_lt_of_le
      (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hn⟩⟩) hh⟩
  have deg (X) (hx : X ∈ P.pure) (i) (hi : i ∈ P.R X) :=
    P.pure_degree M h hl hu i (mem_sdiff.mp ((mem_filter.mp hx).2 hi)).2
      (fun hh => disjoint_left.mp (mem_filter.mp (h X hx)).2 hh hi)
  have ne (X) (hx : X ∈ P.pure) : X ≠ M := by rintro rfl; contradiction
  have hk2 : 2 ≤ (P.R M ∩ P.low).card := by
    obtain ⟨X,hx,Y,hy,hxy⟩ := one_lt_card.mp (show 1 < P.pure.card by omega)
    have hc := P.pure_meets X hx M (h X hx) Y (ne Y hy) hxy.symm
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (P.R Y ∩ P.R X).card by omega)
    obtain ⟨hyi,hxi⟩ := mem_inter.mp hi
    have ht := (deg X hx i hxi).2
    have hh : 1 < (P.T i ∩ P.pure).card := one_lt_card.mpr
      ⟨X,mem_inter.mpr ⟨(P.inc X i).mp hxi,hx⟩,Y,mem_inter.mpr ⟨(P.inc Y i).mp hyi,hy⟩,hxy⟩
    omega
  have hs : P.R M ⊆ P.low := by
    intro i hi
    by_contra hn
    have := P.mate_high M h hl hv i hn hi; omega
  rw [inter_eq_left.mpr hs,P.row] at hp
  -- Each pure row meets all six others, and no point lies on three pure rows.
  have full (X) (hx : X ∈ P.pure) (i) (hi : i ∈ P.R X) : (P.T i ∩ P.pure).card = 2 := by
    have e (Y) (hy : Y ∈ P.pure.erase X) : (P.R Y ∩ P.R X).card = 1 := by
      obtain ⟨hyx,hy⟩ := mem_erase.mp hy
      exact P.pure_meets X hx M (h X hx) Y (ne Y hy) hyx
    have he : (∑ j ∈ P.R X, (P.T j ∩ P.pure).card) = ∑ _ ∈ P.R X, 2 := by
      rw [← P.dbl, ← sum_erase_add _ _ hx, sum_congr rfl e, inter_self, sum_const,
        sum_const, card_erase_of_mem hx,hp,P.row]; decide
    exact (sum_eq_sum_iff_of_le (fun j hj => (deg X hx j hj).1)).mp he i hi
  obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < ((univ \ P.pure).erase M).card by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _,hm⟩), card_sdiff_of_subset (subset_univ _),hp]
    simp [Row])
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have e (X) (hx : X ∈ P.pure) : (P.R X ∩ P.R Y).card = 1 := by
    rw [inter_comm]; exact P.pure_meets X hx M (h X hx) Y hne
      (by rintro rfl; exact (mem_sdiff.mp hy).2 hx)
  have odd : (∑ i ∈ P.R Y, (P.T i ∩ P.pure).card) = 7 := by
    rw [← P.dbl, sum_congr rfl e, sum_const,hp]; decide
  have even : 2 ∣ ∑ i ∈ P.R Y, (P.T i ∩ P.pure).card := by
    apply dvd_sum
    intro i _
    by_cases hc : (P.T i ∩ P.pure).card = 0
    · rw [hc]; exact dvd_zero _
    obtain ⟨X,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hxi,hx⟩ := mem_inter.mp hx
    rw [full X hx i ((P.inc X i).mpr hxi)]
  omega

theorem splitPure (P : Design)
    (disj : ∀ X Y, X ∈ P.pure → Y ∈ P.pure → Disjoint (P.R X) (P.R Y) → False)
    (meet : ∀ X Y, X ∈ P.pure → Y ∈ P.pure → ¬Disjoint (P.R X) (P.R Y) →
      P.away X ≠ P.away Y → False) : False := by
  have hp : P.pure.Nonempty := by
    by_contra hn
    have h : (∑ _ : Row, 1) ≤ ∑ X, P.wt X := by
      apply sum_le_sum
      intro X _
      exact Nat.pos_of_ne_zero (fun he => hn ⟨X,(P.zero_iff X).mp he⟩)
    have := h.trans P.wt_bound.1
    simp [Row] at this
  obtain ⟨X,hx⟩ := hp
  have ha := P.away_card X
  rw [show (∑ i ∈ P.R X, P.d i) = 0 from (P.zero_iff X).mpr hx] at ha
  obtain ⟨M,hm⟩ := card_pos.mp (show 0 < (P.away X).card by omega)
  apply P33.noCommon P M (fun hM => disj X M hx hM (mem_filter.mp hm).2)
  intro Y hy
  have he := not_not.mp (meet X Y hx hy (disj X Y hx hy))
  rw [he] at hm
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.symm⟩
end P33
#print axioms P33.splitPure
