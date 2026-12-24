import Five32
import Six32

namespace Cap32.State
open ExtendPlane Finset
variable (P : State)

private lemma allClean (hg : 6 ≤ P.g) (hr : ¬∃ i ∈ P.H, risk P.C i ≠ 0) : False := by
  have sub : P.groups ⊆ (fresh P.C).image (fun A => A ∩ P.H) := by
    intro G hG
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hG
    exact mem_image.mpr ⟨extra P.C i,mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _, (P.hd _).mp hi,Classical.byContradiction fun he => hr ⟨i,hi,he⟩⟩,rfl⟩,rfl⟩
  have hf := (card_le_card sub).trans card_image_le
  unfold g at hg
  have h := P.pack
  have hc := P.size
  let C := P.C
  have dis : Disjoint C (fresh C) := by
    apply disjoint_left.mpr
    intro A ha hb
    have := (fresh_info hn h hb).2 _ ha
    simp [h.w _ ha] at this
  have pack : Pack (C ∪ fresh C) := by
    constructor
    · intro A ha
      rcases mem_union.mp ha with ha|ha
      · exact h.w _ ha
      · exact (fresh_info hn h ha).1
    · intro A ha B hb ne
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact h.p _ ha _ hb ne
      · exact ((fresh_info hn h hb).2 _ ha).le
      · rw [inter_comm]; exact ((fresh_info hn h ha).2 _ hb).le
      exact fresh_pair hn h ha hb ne
  obtain ⟨F,sub,fc⟩ := exists_subset_card_eq (show 38 ≤ #(C ∪ fresh C) by rw [card_union_of_disjoint dis]; dsimp [C]; omega)
  exact start hn ⟨fun A ha => pack.w A (sub ha),fun A ha B hb => pack.p A (sub ha) B (sub hb)⟩ fc

private structure Bad where
  lines : ∀ A ∈ rogue P.C, P.n A = 1 ∧ miss P.C A = 2
  bound : ∀ i ∈ P.H, risk P.C i ≤ 2

private lemma rogue_of_edge {A B : Line} (ha : A ∈ P.C) (hb : B ∈ P.C) (hd : #(A ∩ B) = 0) :
    A ∈ rogue P.C := by
  refine mem_filter.mpr ⟨ha,?_⟩
  have := card_pos.mpr (show {B ∈ P.C | #(A ∩ B) = 0}.Nonempty from ⟨B,mem_filter.mpr ⟨hb,hd⟩⟩)
  unfold miss; omega

private lemma riskNonneg (i : Pt) : 0 ≤ risk P.C i := by
  rw [risk, ← sum_filter]; exact sum_nonneg (fun _ _ => miss_pos _)

private lemma findLine {i : Pt} (hi : risk P.C i ≠ 0) : ∃ A ∈ rogue P.C, i ∈ A := by
  rw [risk, ← sum_filter] at hi
  obtain ⟨A,ha,h⟩ := exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  exact ⟨A,mem_filter.mpr ⟨ha,h⟩,ia⟩

private lemma uniqueLine (d : Bad P) {i : Pt} (hi : i ∈ P.H)
    {A B : Line} (ha : A ∈ rogue P.C) (ia : i ∈ A) (hb : B ∈ rogue P.C) (ib : i ∈ B) : A = B := by
  by_contra hn
  have ss : {A,B} ⊆ link P.C i := by
    simp only [insert_subset_iff,singleton_subset_iff,link,mem_filter]
    exact ⟨⟨(mem_filter.mp ha).1,ia⟩, (mem_filter.mp hb).1,ib⟩
  have t := sum_le_sum_of_subset_of_nonneg (f:=miss P.C) ss (fun _ _ _ => miss_pos _)
  rw [sum_pair hn,(d.lines _ ha).2,(d.lines _ hb).2] at t
  have b := d.bound i hi
  rw [risk, ← sum_filter] at b
  unfold link at t; omega

private lemma sameDirty {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H) (he : P.grp i = P.grp j)
    (hr : risk P.C i ≠ 0) : risk P.C j ≠ 0 := by
  intro z
  have e : extra P.C i = extra P.C j := by
    apply (P.sameX hi hj he).mpr
    intro A ha B hb hd
    obtain ⟨hb,jb⟩ := mem_filter.mp hb
    have r := P.rogue_of_edge hb (mem_filter.mp ha).1 (by rw [inter_comm]; exact hd)
    have := risk_ge j hb jb
    have := (mem_filter.mp r).2
    have := miss_pos (C:=P.C) B
    omega
  have h := P.Xsum hi
  rw [e] at h
  have := P.Xsum hj; omega

private lemma dirtyBig (d : Bad P) {i : Pt} (hi : i ∈ P.H) (hr : risk P.C i ≠ 0) :
    4 ≤ #(P.grp i) ∧ 8 ≤ ∑ j ∈ P.grp i, risk P.C j := by
  have b (j) (hj : j ∈ P.grp i) : 2 ≤ risk P.C j := by
    obtain ⟨hji,hj⟩ := mem_inter.mp hj
    obtain ⟨A,ha,ja⟩ := P.findLine (P.sameDirty hi hj (P.grp_eq hi hj hji) hr)
    rw [← (d.lines _ ha).2]; exact risk_ge j (mem_filter.mp ha).1 ja
  have t := P.riskGrp hi
  have z : 0 ≤ ∑ x ∈ extra P.C i, surplus P.C P.o x := sum_nonneg fun _ _ => surplus_pos _ _
  have m := b _ (P.self hi)
  have u := sum_le_sum b
  rw [sum_const,nsmul_eq_mul] at u; omega

private lemma oneDirty (d : Bad P) (hg : 6 ≤ P.g) {i j : Pt} (hi : i ∈ P.H) (hj : j ∈ P.H)
    (ri : risk P.C i ≠ 0) (rj : risk P.C j ≠ 0) : P.grp i = P.grp j := by
  by_contra ne
  have ss : {P.grp i,P.grp j} ⊆ P.groups := by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨P.gm hi,P.gm hj⟩
  have t := sum_le_sum_of_subset_of_nonneg (f:=fun G => ∑ x ∈ G, risk P.C x) ss
    (fun _ _ _ => sum_nonneg fun _ _ => P.riskNonneg _)
  rw [sum_pair ne,P.sum_grps] at t
  change _ ≤ P.R at t
  have := (P.dirtyBig d hi ri).2
  have := (P.dirtyBig d hj rj).2
  have := P.Rhi.2 (by omega)
  have z : 0 ≤ P.sp := by unfold sp mass; exact sum_nonneg fun _ _ => surplus_pos _ _
  have := P.budget32; omega

private lemma smallOther (d : Bad P) (hg : 6 ≤ P.g) {i : Pt} (hi : i ∈ P.H) (ri : risk P.C i ≠ 0) :
    ∃ G ∈ P.groups.erase (P.grp i), #G = 2 := by
  have hb := P.dirtyBig d hi ri
  have t := single_le_sum (f:=fun G => ∑ x ∈ G, risk P.C x)
    (fun _ _ => sum_nonneg fun _ _ => P.riskNonneg _) (P.gm hi)
  rw [P.sum_grps] at t
  change _ ≤ P.R at t
  have z := P.Rhi.2 (by omega)
  have v := P.budget32
  have w := P.highs
  by_contra! h
  have u (G) (hG : G ∈ P.groups.erase (P.grp i)) : (3:ℤ) ≤ ∑ _ ∈ G, (1:ℤ) := by
    have n := h G hG
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_erase.mp hG).2
    have a := P.riskGrp hj
    have b := P.riskNonneg j
    have c : 0 ≤ ∑ x ∈ extra P.C j, surplus P.C P.o x := sum_nonneg fun _ _ => surplus_pos _ _
    rw [sum_const,nsmul_eq_mul]; omega
  have con := sum_le_sum u
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (P.gm hi), sum_erase_eq_sub (P.gm hi), P.sum_grps,
    sum_const, sum_const,nsmul_eq_mul,nsmul_eq_mul] at con
  unfold g at hg; omega

private lemma sameAs (d : Bad P) (hg : 6 ≤ P.g) {A B : Line} (ha : A ∈ rogue P.C)
    (hb : B ∈ rogue P.C) (meet : #(A ∩ B) ≠ 0) {i j : Pt} (hi : i ∈ P.H) (ia : i ∈ A)
    (hj : j ∈ P.H) (jb : j ∈ B) : extra P.C i = extra P.C j := by
  have ge := P.oneDirty d hg hi hj
    (by have := risk_ge i (mem_filter.mp ha).1 ia; rw [(d.lines _ ha).2] at this; omega)
    (by have := risk_ge j (mem_filter.mp hb).1 jb; rw [(d.lines _ hb).2] at this; omega)
  apply (P.sameX hi hj ge).mpr
  intro X hx Y hy he
  obtain ⟨hx,ix⟩ := mem_filter.mp hx
  obtain ⟨hy,jy⟩ := mem_filter.mp hy
  obtain rfl := P.uniqueLine d hi (P.rogue_of_edge hx hy he) ix ha ia
  obtain rfl := P.uniqueLine d hj (P.rogue_of_edge hy hx (by rw [inter_comm];exact he)) jy hb jb
  exact meet he

private lemma coverTwo (d : Bad P) (hg : 6 ≤ P.g) {A : Line} (ha : A ∈ rogue P.C)
    {i : Pt} (hi : i ∈ P.H) (ia : i ∈ A) (B : Line) (hb : B ∈ P.C) (D : Line) (hd : D ∈ P.C)
    (edge : #(B ∩ D) = 0) : #(A ∩ B) = 0 ∨ #(A ∩ D) = 0 := by
  by_contra! h
  have rb := P.rogue_of_edge hb hd edge
  have rd := P.rogue_of_edge hd hb (by rw [inter_comm]; exact edge)
  have hit (L) (hl : L ∈ rogue P.C) : ∃ j ∈ P.H, j ∈ L := by
    have n := (d.lines L hl).1
    unfold State.n at n
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(L ∩ P.H) by omega)
    exact ⟨j,(mem_inter.mp hj).2,(mem_inter.mp hj).1⟩
  obtain ⟨j,hj,jb⟩ := hit _ rb
  obtain ⟨k,hk,kd⟩ := hit _ rd
  have eq := (P.sameAs d hg ha rb h.1 hi ia hj jb).symm.trans (P.sameAs d hg ha rd h.2 hi ia hk kd)
  exact (P.sameX hj hk (P.sameGrp hb hd edge hj hk jb kd)).mp eq B
    (mem_filter.mpr ⟨hb,jb⟩) D (mem_filter.mpr ⟨hd,kd⟩) edge

private theorem many (hg : 6 ≤ P.g) : False := by
  by_cases hex : ∃ i ∈ P.H, risk P.C i ≠ 0
  · obtain ⟨l,b⟩ := P.six hg hex
    have d : Bad P := ⟨l,b⟩
    obtain ⟨i,hi,ri⟩ := hex
    obtain ⟨A,ha,ia⟩ := P.findLine ri
    refine P.add32 {B ∈ P.C | #(A ∩ B) = 0} (P.groups.erase (P.grp i)) (filter_subset _ _)
      ?_ (erase_subset _ _) ?_ ?_ ?_ (P.smallOther d hg hi ri)
    · exact Int.ofNat_le.mp (l _ ha).2.le
    · rw [card_erase_of_mem (P.gm hi)]; unfold g at hg; omega
    · intro B hb D hd edge
      rcases P.coverTwo d hg ha hi ia B hb D hd edge with h|h
      · exact .inl (mem_filter.mpr ⟨hb,h⟩)
      · exact .inr (mem_filter.mpr ⟨hd,h⟩)
    · intro j hj h B hb jb D hd edge
      have ge := risk_ge j hb jb
      rw [(l _ (P.rogue_of_edge hb hd edge)).2] at ge
      exact ((mem_erase.mp h).1 (P.oneDirty d hg hj hi (by omega) ri)).elim
  exact P.allClean hg hex

include P in
theorem impossible : False := by
  by_cases h : 6 ≤ P.g
  · exact P.many h
  by_cases he : P.g = 5
  · exact P.five he
  have z : 0 ≤ P.sp := by unfold sp mass; exact sum_nonneg fun _ _ => surplus_pos _ _
  have := P.Rhi.1
  have := P.Rlow.2
  have := P.budget32
  omega
end Cap32.State
