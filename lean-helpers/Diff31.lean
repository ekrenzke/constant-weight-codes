import Tot31
namespace Cap31.State
open Finset ExtendPlane
variable (P : State)

private theorem linkCount {i : Pt} (hi : i ∈ P.H) (x : Pt) :
    (#(extra P.C i ∩ extra P.C x) : ℤ) + ∑ B ∈ link P.C x, lost P.C i B + deg P.C x =
      7 + if x ∈ extra P.C i then deg P.C x else 0 := by
  have t := cover_sum P.pack x (extra P.C i)
  have eq (B) (hb : B ∈ link P.C x) : (#(extra P.C i ∩ B) : ℤ) = 1 + lost P.C i B := by
    rw [inter_comm]; exact lost_eq P.pack ((P.hd i).mp hi) (mem_filter.mp hb).1
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (#(link P.C x) : ℤ) = deg P.C x from rfl, P.X7 hi] at t
  omega

private theorem riskLe {i} (hi : i ∈ P.H) : 1 + risk P.C i ≤ #(P.grp i) := by
  rw [P.riskGrp hi]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => surplus_pos _ _)

private theorem diff {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H)
    (he : P.grp i = P.grp j) (hne : extra P.C i ≠ extra P.C j) :
    (#(P.grp i) : ℤ) + (∑ B ∈ link P.C j, lost P.C i B) = 6 ∧
    4 ≤ #(P.grp i) ∧ #(P.grp i) ≤ 5 := by
  have hs : ¬ extra P.C i ⊆ extra P.C j := fun h => hne
    (eq_of_subset_of_card_le h (by rw [P.X7 hi,P.X7 hj]))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
  have hx0 : x ≠ P.o := fun h => hx' (h.symm ▸ P.oX j)
  have a := P.linkCount hi x
  have b := P.linkCount hj x
  rw [ite_eq_left hx] at a
  rw [ite_eq_right hx'] at b
  have b0 : 0 ≤ ∑ B ∈ link P.C x, lost P.C j B := sum_nonneg fun _ _ => lost_pos _ _ _
  have lim y : (∑ B ∈ link P.C y, lost P.C i B) ≤ risk P.C i := by
    rw [← lost_sum]; exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => lost_pos _ _ _)
  have y := lim x
  have z := lim j
  have u : extra P.C i ∩ extra P.C x ⊆ extra P.C j ∩ extra P.C x ∪ (extra P.C i \ extra P.C j) := by
    intro t ht
    obtain ⟨hi',hx''⟩ := mem_inter.mp ht
    by_cases h : t ∈ extra P.C j
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hx''⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi',h⟩)
  have card := (card_le_card u).trans (card_union_le _ _)
  have pos := card_pos.mpr (show (extra P.C i \ extra P.C j).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩)
  have cd := card_sdiff_add_card_inter (extra P.C i) (extra P.C j)
  rw [P.X7 hi] at cd
  have ls : surplus P.C P.o x ≤ ∑ t ∈ extra P.C i, surplus P.C P.o t :=
    single_le_sum (f:=surplus P.C P.o) (fun _ _ => surplus_pos _ _) hx
  rw [surplus, ite_eq_right hx0, defect] at ls
  have lx := le_trans (le_max_right _ _) ls
  have rt := P.riskGrp hi
  have rl := P.riskLe hi
  have low : insert P.o (P.grp i) ⊆ extra P.C i ∩ extra P.C j := by
    apply insert_subset (mem_inter.mpr ⟨P.oX _,P.oX _⟩)
    exact subset_inter inter_subset_left (by rw [he]; exact inter_subset_left)
  have sz := card_le_card low
  rw [card_insert_of_notMem (show P.o ∉ P.grp i from fun h => P.onH (mem_inter.mp h).2)] at sz
  have t := P.local_pair hi hj
  have hji : j ∈ extra P.C i := (mem_inter.mp (show j ∈ P.grp i by rw [he]; exact P.self hj)).1
  rw [ite_eq_left hji] at t
  omega

private theorem twoDiff {i j k : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (hk : k ∈ P.H)
    (hej : P.grp i = P.grp j) (hek : P.grp i = P.grp k) (hne : j ≠ k)
    (dj : extra P.C i ≠ extra P.C j) (dk : extra P.C i ≠ extra P.C k) : #(P.grp i) = 5 := by
  have d : Disjoint (link P.C j) (link P.C k) := by
    refine disjoint_left.mpr fun A ha hb => ?_
    obtain ⟨ha,ja⟩ := mem_filter.mp ha
    have hx : k ∈ P.grp j := by rw [← hej,hek]; exact P.self hk
    exact (pair_iff j k).mp ((mem_filter.mp (mem_inter.mp hx).1).2.resolve_left hne.symm) _ ha ja (mem_filter.mp hb).2
  have s : link P.C j ∪ link P.C k ⊆ P.C := union_subset (filter_subset _ _) (filter_subset _ _)
  have e := sum_le_sum_of_subset_of_nonneg (f:=lost P.C i) s (fun _ _ _ => lost_pos _ _ _)
  rw [sum_union d,lost_sum] at e
  have := P.diff hi hj hej dj
  have := P.diff hi hk hek dk
  have := P.riskLe hi
  omega

theorem fiveDiff {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (he : P.grp i = P.grp j)
    (hne : extra P.C i ≠ extra P.C j) : #(P.grp i) = 5 := by
  obtain ⟨k,hk,hk'⟩ := not_subset.mp (show ¬ P.grp i ⊆ {i,j} by
    intro h; have := card_le_card h; have := card_insert_le i ({j} : Line)
    rw [card_singleton] at this; have := P.diff hi hj he hne; omega)
  simp only [mem_insert,mem_singleton,not_or] at hk'
  obtain ⟨kx,kh⟩ := mem_inter.mp hk
  have eq := P.grp_eq hi kh kx
  by_cases h : extra P.C i = extra P.C k
  · rw [he]; exact P.twoDiff hj hi kh he.symm (he.symm.trans eq) (Ne.symm hk'.1) hne.symm
      (by rw [← h]; exact hne.symm)
  exact P.twoDiff hi hj kh he eq (Ne.symm hk'.2) hne h
end Cap31.State
#print axioms Cap31.State.fiveDiff
