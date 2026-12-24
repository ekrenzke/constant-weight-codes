import CWBounds

namespace Plane
open Matrix Module
private abbrev F := ZMod 3
private abbrev k := Fin 21
variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private lemma obstruction (hn : Fintype.card α = 43) (B C : Matrix α k F) (e : Matrix α Unit F)
    (bb : Bᵀ * B = 0) (bc : Bᵀ * C = 1) (be : Bᵀ * e = 0) (ee : eᵀ * e = 1) : False := by
  let D := C - e * (eᵀ * C)
  have ed : eᵀ * D = 0 := by simp [D, Matrix.mul_sub, ← Matrix.mul_assoc, ee]
  have bd : Bᵀ * D = 1 := by simp [D, Matrix.mul_sub, ← Matrix.mul_assoc, be, bc]
  have eb : eᵀ * B = 0 := by simpa using congrArg Matrix.transpose be
  have db : Dᵀ * B = 1 := by simpa using congrArg Matrix.transpose bd
  let M := Dᵀ * D - 1
  have mt : Mᵀ = M := by simp [M]
  let G := D + B * M
  have eg : eᵀ * G = 0 := by simp [G, Matrix.mul_add, ← Matrix.mul_assoc, eb, ed]
  have ge : Gᵀ * e = 0 := by simpa using congrArg Matrix.transpose eg
  have bg : Bᵀ * G = 1 := by simp [G, Matrix.mul_add, ← Matrix.mul_assoc, bb, bd]
  have gb : Gᵀ * B = 1 := by simpa using congrArg Matrix.transpose bg
  have gg : Gᵀ * G = 1 := by
    have dg : Dᵀ * G = Dᵀ * D + M := by simp [G, Matrix.mul_add, ← Matrix.mul_assoc, db]
    conv_lhs => lhs; unfold G
    rw [transpose_add, transpose_mul, mt, Matrix.add_mul, dg, Matrix.mul_assoc, bg, Matrix.mul_one]
    have ht : ∀ x : F, x+x+x=0 := by decide
    ext i j
    simp only [M, Matrix.add_apply, Matrix.sub_apply]
    linear_combination ht ((Dᵀ * D) i j) - ht ((1 : Matrix k k F) i j)
  let U := fromCols B G
  have eu : eᵀ * U = 0 := by rw [show U = _ from rfl, mul_fromCols, eb, eg]; ext i (j|j) <;> rfl
  have ue : Uᵀ * e = 0 := by simpa using congrArg Matrix.transpose eu
  have uu : (Uᵀ * U).det = -1 := by
    unfold U
    rw [transpose_fromCols, fromRows_mul_fromCols, bb, bg, gb, gg, det_fromBlocks_one₂₂,
      Matrix.one_mul, zero_sub, det_neg, det_one, mul_one]
    decide
  let X := fromCols U e
  let f : ((k ⊕ k) ⊕ Unit) ≃ α := Fintype.equivOfCardEq (by simp [hn, k])
  let Y := X.submatrix f id
  have y : Yᵀ * Y = Xᵀ * X := by
    unfold Y
    rw [transpose_submatrix, submatrix_mul_equiv]
    rfl
  have h := congrArg Matrix.det y
  unfold X at h
  rw [det_mul, det_transpose, transpose_fromCols, fromRows_mul_fromCols, ue, eu, ee,
    det_fromBlocks_zero₂₁, uu, det_one, mul_one] at h
  exact (show ∀ a : F, a*a ≠ -1 by decide) _ h

variable {K₀ : Type} [Field K₀]
private lemma kernel (hn : Fintype.card α = 43) (A : Matrix α α K₀)
    (ha : A * Aᵀ = of (fun _ _ => 1)) :
    ∃ B C : Matrix α k K₀, Aᵀ * B = 0 ∧ Bᵀ * C = 1 := by
  have low := rank_mul_ge A Aᵀ
  have r : (A * Aᵀ).rank ≤ 1 := by rw [ha]; simpa [vecMulVec] using rank_vecMulVec_le (fun _ : α => (1:K₀)) (fun _ : α => (1:K₀))
  rw [rank_transpose, hn] at low
  let K := LinearMap.ker Aᵀ.mulVecLin
  have hi : 21 ≤ finrank K₀ K := by
    have t := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
    change Aᵀ.rank + finrank K₀ K = _ at t
    rw [rank_transpose, finrank_pi, hn] at t
    omega
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank hi
  let B : Matrix α k K₀ := of fun i j => (b j).val i
  have inj : LinearIndependent K₀ B.col := hb.map' K.subtype K.ker_subtype
  have bi : LinearMap.ker B.toLin' = ⊥ := LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr inj)
  obtain ⟨L,hl⟩ := B.toLin'.exists_leftInverse_of_injective bi
  refine ⟨B, (LinearMap.toMatrix' L)ᵀ, ?_, ?_⟩
  · ext i j
    exact congrFun (show Aᵀ *ᵥ (b j).val = 0 from (b j).property) i
  · have h := congrArg LinearMap.toMatrix' hl
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
    simpa using congrArg Matrix.transpose h

private abbrev red := Int.castRingHom F
private lemma div3 {ι β : Type} (M : Matrix ι β ℤ) (h : M.map red = 0) :
    ∃ L : Matrix ι β ℤ, M = (3 : ℤ) • L := by
  have d (i j) : (3:ℤ) ∣ M i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (congrFun (congrFun h i) j)
  choose l hl using d
  exact ⟨of l, by ext i j; exact hl i j⟩

private lemma br (hn : Fintype.card α = 43) (A : Matrix α α ℤ)
    (ha : A * Aᵀ = (6:ℤ) • (1 : Matrix α α ℤ) + of (fun _ _ => 1)) : False := by
  let e : Matrix α Unit ℤ := of (fun _ _ => 1)
  have ee : e * eᵀ = of (fun _ _ => 1) := by ext; simp [Matrix.mul_apply,e]
  have am : A.map red * (A.map red)ᵀ = of (fun _ _ => 1) := by
    rw [← transpose_map, ← Matrix.map_mul, ha]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply, map_add, map_mul, map_one]
    rw [show red 6 = 0 by decide, zero_mul, zero_add]
  obtain ⟨B,C,ab,bc⟩ := kernel hn _ am
  have eb : (e.map red)ᵀ * B = 0 := by
    have h := congrArg (fun X => A.map red * X) ab
    rw [← Matrix.mul_assoc, am, Matrix.mul_zero] at h
    ext i j
    obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    simpa [Matrix.mul_apply, e, red] using congrFun (congrFun h a) j
  apply obstruction hn B C (e.map red) _ bc _ _
  · let T := B.map (fun a => (a.val : ℤ))
    have tb : T.map red = B := by ext; simp [red,T]
    obtain ⟨G,hg⟩ := div3 (Aᵀ * T) (by rw [Matrix.map_mul, transpose_map, tb, ab])
    obtain ⟨H,hh⟩ := div3 (eᵀ * T) (by rw [Matrix.map_mul, transpose_map, tb, eb])
    have hm : (9:ℤ) • (Gᵀ * G) = (6:ℤ) • (Tᵀ * T) + (9:ℤ) • (Hᵀ * H) := by
      have hx : (Aᵀ * T)ᵀ * (Aᵀ * T) = (6:ℤ) • (Tᵀ * T) + (eᵀ * T)ᵀ * (eᵀ * T) := by
        rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A, ha,
          ← ee, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
          transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hg, hh, transpose_smul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul] at hx
      exact hx
    rw [← tb, ← transpose_map, ← Matrix.map_mul]
    ext i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
    have hz := congrFun (congrFun hm i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply] at hz
    norm_num
    omega
  · simpa using congrArg Matrix.transpose eb
  · ext i j
    simp [Matrix.mul_apply, e, red, hn]
    decide

end Plane



namespace ExtendPlane
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
def deg (C : Finset (Finset α)) (i : α) : ℤ := #{A ∈ C | i ∈ A}
def defect (C : Finset (Finset α)) (i : α) : ℤ := 7 - deg C i
def miss (C : Finset (Finset α)) (A : Finset α) : ℤ := #{B ∈ C | #(A ∩ B) = 0}
def risk (C : Finset (Finset α)) (i : α) : ℤ := ∑ A ∈ C, if i ∈ A then miss C A else 0
structure Pack (C : Finset (Finset α)) : Prop where
  w : ∀ A ∈ C, #A = 7
  p : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → #(A ∩ B) ≤ 1

omit [DecidableEq α] [Fintype α] in
lemma count (s : Finset α) (f : α → Prop) [DecidablePred f] :
    (#{i ∈ s | f i} : ℤ) = ∑ i ∈ s, if f i then 1 else 0 := by rw [sum_boole]

variable {C : Finset (Finset α)}
lemma incidence (f : α → ℤ) (g : Finset α → ℤ) :
    ∑ i, f i * (∑ A ∈ C, if i ∈ A then g A else 0) =
    ∑ A ∈ C, (∑ i ∈ A, f i) * g A := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simp [mul_ite, sum_mul]

lemma degrees (f : α → ℤ) :
    ∑ i, f i * deg C i = ∑ A ∈ C, ∑ i ∈ A, f i := by
  simpa only [deg, count, mul_one] using incidence (C:=C) f (fun _ => 1)

omit [Fintype α] in
lemma line (h : Pack C) {A : Finset α} (ha : A ∈ C) :
    ∑ i ∈ A, defect C i = 43 - (#C : ℤ) + miss C A := by
  have eq : ∑ i ∈ A, deg C i = ∑ B ∈ C, (#(A ∩ B) : ℤ) := by
    simp_rw [deg, count]
    rw [sum_comm]
    apply sum_congr rfl
    intro B _
    rw [← count, filter_mem_eq_inter]
  have hm : ∑ B ∈ C, (#(A ∩ B) : ℤ) + miss C A =
      ∑ B ∈ C, (1 + if B = A then 6 else 0 : ℤ) := by
    rw [miss, count, ← sum_add_distrib]
    apply sum_congr rfl
    intro B hb
    by_cases he : B = A
    · subst B; simp [h.w A ha]
    have := h.p A ha B hb (Ne.symm he)
    simp only [he, ite_false]
    split <;> omega
  rw [sum_add_distrib] at hm
  simp [ha] at hm
  simp only [defect, sum_sub_distrib, sum_const, h.w A ha, nsmul_eq_mul, eq]
  omega

lemma moments (hn : Fintype.card α = 43) (h : Pack C) :
    ∑ i, (defect C i * (defect C i - 2)) + ∑ A ∈ C, miss C A =
      (43 - (#C : ℤ)) * (43 - (#C : ℤ) - 8) := by
  have tot : ∑ i, deg C i = (#C : ℤ) * 7 := by
    simpa [sum_const, sum_congr rfl (show ∀ A ∈ C, (#A : ℤ) = 7 by intros; simp [h.w, *])] using degrees (C:=C) (fun _ => 1)
  have d : ∑ i, defect C i = 7 * (43 - (#C : ℤ)) := by
    simp [defect, sum_sub_distrib, hn, tot]; ring
  have t := degrees (C:=C) (defect C)
  rw [sum_congr rfl (fun A ha => line h ha), sum_add_distrib, sum_const, nsmul_eq_mul] at t
  have eq (i : α) : defect C i * (defect C i - 2) = 5 * defect C i - defect C i * deg C i := by
    unfold defect; ring
  simp_rw [eq, sum_sub_distrib, ← mul_sum, d, t]
  ring

def link (C : Finset (Finset α)) (i : α) := {A ∈ C | i ∈ A}
def extra (C : Finset (Finset α)) (i : α) : Finset α := {j | j = i ∨ deg (link C i) j = 0}
omit [Fintype α] in
lemma common (h : Pack C) (i j : α) (hij : j ≠ i) : deg (link C i) j ≤ 1 := by
  have hj : #{A ∈ link C i | j ∈ A} ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨hai,haj⟩ := mem_filter.mp ha
    obtain ⟨ha,hi⟩ := mem_filter.mp hai
    obtain ⟨hbi,hbj⟩ := mem_filter.mp hb
    obtain ⟨hb,hi'⟩ := mem_filter.mp hbi
    by_contra hn
    exact hij (card_le_one_iff.mp (h.p _ ha _ hb hn) (mem_inter.mpr ⟨haj,hbj⟩) (mem_inter.mpr ⟨hi,hi'⟩))
  unfold deg
  omega

omit [Fintype α] in
lemma balance (h : Pack C) (i j : α) :
    (if j = i ∨ deg (link C i) j = 0 then 1 else 0 : ℤ) + deg (link C i) j =
    1 + if j = i then deg C i else 0 := by
  by_cases he : j = i
  · subst j; simp [deg,link, filter_filter]
  · have := common h i j he
    have h0 : 0 ≤ deg (link C i) j := by unfold deg; positivity
    simp only [he, false_or, ite_false]
    split <;> omega

lemma extra_size (hn : Fintype.card α = 43) (h : Pack C) (i : α) :
    (#(extra C i) : ℤ) = 43 - 6 * deg C i := by
  have eq := sum_congr (s₁:=univ) rfl (fun j _ => balance h i j)
  have t : ∑ j, deg (link C i) j = deg C i * 7 := by
    have g := degrees (C:=link C i) (fun _ => 1)
    simp at g
    rw [g, sum_congr rfl (show ∀ A ∈ link C i, (#A : ℤ) = 7 from
      fun A ha => by rw [h.w A (mem_filter.mp ha).1]; norm_num)]
    simp [deg,link]
  rw [sum_add_distrib, ← count, t, sum_add_distrib] at eq
  simp only [sum_const, card_univ, hn, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true] at eq
  unfold extra
  omega

lemma regular (hn : Fintype.card α = 43) (h : Pack C) (i : α) : 0 ≤ defect C i := by
  have := extra_size hn h i
  unfold defect
  omega

lemma total (hn : Fintype.card α = 43) (h : Pack C) :
    ∑ i, defect C i = 7 * (43 - (#C : ℤ)) := by
  have tot : ∑ i, deg C i = (#C : ℤ) * 7 := by
    simpa [sum_const, sum_congr rfl (show ∀ A ∈ C, (#A : ℤ) = 7 by intros; simp [h.w, *])] using degrees (C:=C) (fun _ => 1)
  simp [defect, sum_sub_distrib, hn, tot]; ring

omit [Fintype α] in
lemma deg_sum (A : Finset α) : ∑ i ∈ A, deg C i = ∑ B ∈ C, (#(A ∩ B) : ℤ) := by
  simp_rw [deg, count]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← count, filter_mem_eq_inter]

lemma cover_sum (h : Pack C) (i : α) (s : Finset α) :
    (#(s ∩ extra C i) : ℤ) + ∑ B ∈ link C i, (#(s ∩ B) : ℤ) =
      #s + if i ∈ s then deg C i else 0 := by
  have t := sum_congr (s₁:=s) rfl (fun j _ => balance h i j)
  rw [sum_add_distrib, ← count, deg_sum, sum_add_distrib] at t
  have ea : s ∩ extra C i = {j ∈ s | j = i ∨ deg (link C i) j = 0} := by ext; simp [extra]
  rw [ea]; simpa using t

lemma cover_func (h : Pack C) (i : α) (f : α → ℤ) :
    ∑ j ∈ extra C i, f j + ∑ B ∈ link C i, ∑ j ∈ B, f j =
      ∑ j, f j + f i * deg C i := by
  have t := sum_congr (s₁:=univ) rfl (fun j _ => congrArg (f j * ·) (balance h i j))
  simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, degrees,
    sum_ite_eq', mem_univ, ite_true] at t
  rw [extra, sum_filter]; exact t

omit [Fintype α] in
lemma pair_iff (i j : α) : deg (link C i) j = 0 ↔ ∀ B ∈ C, i ∈ B → j ∉ B := by
  simp [deg,link,filter_eq_empty_iff]

lemma symm (i j : α) : j ∈ extra C i ↔ i ∈ extra C j := by
  simp only [extra, mem_filter,mem_univ,true_and,pair_iff]
  grind

lemma self_extra (i : α) : i ∈ extra C i := by simp [extra]

def core (C : Finset (Finset α)) := {B ∈ C | miss C B = 0}
def rogue (C : Finset (Finset α)) := {B ∈ C | miss C B ≠ 0}

omit [Fintype α] in
lemma core_hit (h : Pack C) {A B} (ha : A ∈ C) (hb : B ∈ core C) (hne : A ≠ B) :
    #(A ∩ B) = 1 := by
  obtain ⟨hb,hz⟩ := mem_filter.mp hb
  have := h.p A ha B hb hne
  have h0 : #(B ∩ A) ≠ 0 := by
    simpa [miss,filter_eq_empty_iff] using (show ∀ A ∈ C, #(B ∩ A) ≠ 0 by simpa [miss,filter_eq_empty_iff] using hz) A ha
  rw [inter_comm] at h0; omega

omit [Fintype α] in
lemma pack_core (h : Pack C) : Pack (core C) :=
  ⟨fun A ha => h.w A (mem_filter.mp ha).1,
   fun A ha B hb => h.p A (mem_filter.mp ha).1 B (mem_filter.mp hb).1⟩

lemma across (h : Pack C) {A} (ha : A ∈ C) {i} (hi : i ∉ A) :
    (#(A ∩ extra (core C) i) : ℤ) = defect (core C) i := by
  have t := cover_sum (pack_core h) i A
  have e (B) (hb : B ∈ link (core C) i) : (#(A ∩ B) : ℤ) = 1 := by
    obtain ⟨hb,hi'⟩ := mem_filter.mp hb
    rw [core_hit h ha hb (by rintro rfl; contradiction)]; norm_num
  rw [sum_congr rfl e, sum_const, h.w A ha, ite_eq_right hi] at t
  unfold defect deg; simp [link] at t; omega

lemma contains (h : Pack C) {A} (ha : A ∈ rogue C) {i} (hi : i ∈ A) :
    A ⊆ extra (core C) i := by
  intro j hj
  by_cases hij : j = i
  · subst j; exact self_extra i
  refine mem_filter.mpr ⟨mem_univ _, Or.inr ((pair_iff i j).mpr ?_)⟩
  intro B hb hi' hj'
  obtain ⟨ha,hne⟩ := mem_filter.mp ha
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact hij (card_le_one_iff.mp (h.p _ ha _ hb (by rintro rfl; contradiction))
    (mem_inter.mpr ⟨hj,hj'⟩) (mem_inter.mpr ⟨hi,hi'⟩))

lemma overlap (hn : Fintype.card α = 43) (h : Pack C) {i j : α}
    (hne : i ≠ j) (hi : i ∈ extra (core C) j) (hd : defect (core C) i = 2) :
    (#(extra (core C) j ∩ extra (core C) i) : ℤ) = 6 + defect (core C) j := by
  have t := cover_sum (pack_core h) i (extra (core C) j)
  have nz := (pair_iff _ _).mp ((mem_filter.mp ((symm i j).mpr hi)).2.resolve_left hne.symm)
  have e (B) (hb : B ∈ link (core C) i) :
      (#(extra (core C) j ∩ B) : ℤ) = defect (core C) j := by
    obtain ⟨hb,hi'⟩ := mem_filter.mp hb
    rw [inter_comm, across h (mem_filter.mp hb).1 (nz B hb hi')]
  have d : deg (core C) i = 5 := by unfold defect at hd; omega
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ite_eq_left hi,
    show (#(link (core C) i) : ℤ) = 5 from d, extra_size hn (pack_core h) j] at t
  unfold defect at *; omega

lemma risk_eq (hn : Fintype.card α = 43) (h : Pack C) (i : α) :
    ∑ j ∈ extra C i, defect C j + risk C i =
      defect C i * (43 - (#C : ℤ) + deg C i) := by
  have e := cover_func h i (defect C)
  rw [total hn h, sum_congr rfl (fun B (hb : B ∈ link C i) => line h (mem_filter.mp hb).1), sum_add_distrib,
      sum_const, nsmul_eq_mul, show (#(link C i) : ℤ) = deg C i from rfl] at e
  rw [risk, ← sum_filter]; change ∑ j ∈ extra C i, defect C j + ∑ B ∈ link C i, miss C B = _
  unfold defect at *
  linarith only [e]

omit [Fintype α] in
lemma risk_ge (i : α) {A} (ha : A ∈ C) (hi : i ∈ A) : miss C A ≤ risk C i := by
  rw [risk, ← sum_filter]
  exact single_le_sum (f:=miss C) (fun _ _ => by unfold miss; positivity) (mem_filter.mpr ⟨ha,hi⟩)

omit [Fintype α] in
lemma split_defect (i : α) :
    defect (core C) i = defect C i + deg (rogue C) i := by
  have e := sum_filter_add_sum_filter_not C (fun B => miss C B = 0) (fun B => if i ∈ B then 1 else 0 : Finset α → ℤ)
  simp only [defect, deg, count, core,rogue,ne_eq]
  omega

lemma high (hn : Fintype.card α = 43) (h : Pack C) {i : α} (hi : defect C i = 0) :
    defect (core C) i = 0 := by
  have e := risk_eq hn h i
  have a := sum_nonneg (s:=extra C i) (fun j _ => regular hn h j)
  have b : {B ∈ rogue C | i ∈ B} = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro B hb hi'
    obtain ⟨hb,hne⟩ := mem_filter.mp hb
    have l := risk_ge i hb hi'
    have : 0 ≤ miss C B := by unfold miss; positivity
    rw [hi,zero_mul] at e
    omega
  rw [split_defect, hi, deg,b]; simp

lemma singleton_extra (hn : Fintype.card α = 43) (h : Pack C) {i : α} (hi : defect C i = 0) :
    extra C i = {i} := by
  have t := extra_size hn h i
  unfold defect at hi
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (self_extra i))
    (by rw [card_singleton]; omega) |>.symm

lemma low (hn : Fintype.card α = 43) (h : Pack C) {A} (ha : A ∈ rogue C) {i} (hi : i ∈ A) :
    1 ≤ defect C i ∧ 2 ≤ defect (core C) i := by
  have := regular hn h i
  have b : 0 < deg (rogue C) i := by
    unfold deg; exact_mod_cast card_pos.mpr (show {B ∈ rogue C | i ∈ B}.Nonempty from ⟨A,mem_filter.mpr ⟨ha,hi⟩⟩)
  have := split_defect (C:=C) i
  have ne : defect C i ≠ 0 := by intro hz; have := high hn h hz; omega
  omega

lemma p_upper (hn : Fintype.card α = 43) (h : Pack C) (hk : 43 - (#C : ℤ) ≤ 5) {i : α}
    (hi : 1 ≤ defect C i) : defect (core C) i ≤ 5 := by
  have a : ∑ j ∈ extra (core C) i, (1 : ℤ) ≤ ∑ j ∈ extra (core C) i, defect C j := by
    apply sum_le_sum
    intro j hj
    have := regular hn h j
    by_contra! hn'
    have t := (symm i j).mp hj
    rw [singleton_extra hn (pack_core h) (high hn h (by omega)), mem_singleton] at t
    subst j; omega
  have b : ∑ j ∈ extra (core C) i, defect C j ≤ ∑ j, defect C j := by
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => regular hn h j)
  rw [total hn h] at b
  have e := extra_size hn (pack_core h) i
  simp at a
  unfold defect; omega

omit [Fintype α] in
lemma opposite (_h : Pack C) {A} (ha : A ∈ rogue C) :
    ∃ B ∈ rogue C, Disjoint A B := by
  obtain ⟨ha,hne⟩ := mem_filter.mp ha
  have : {B ∈ C | #(A ∩ B) = 0}.Nonempty := by
    apply card_pos.mp; unfold miss at hne; omega
  obtain ⟨B,hb⟩ := this
  obtain ⟨hb,hz⟩ := mem_filter.mp hb
  refine ⟨B,mem_filter.mpr ⟨hb,?_⟩,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)⟩
  have := card_pos.mpr (show {X ∈ C | #(B ∩ X) = 0}.Nonempty from
    ⟨A,mem_filter.mpr ⟨ha,by rw [inter_comm,hz]⟩⟩)
  unfold miss; omega

-- If y lies on a disjoint rogue, it has a non-neighbor of core defect ≥3 in A.
lemma local_obstruction (hn : Fintype.card α = 43) (h : Pack C) (hk : 43 - (#C : ℤ) ≤ 5)
    {A B} (ha : A ∈ rogue C) (hb : B ∈ rogue C) (hab : Disjoint A B)
    {y} (hy : y ∈ B) (hall : ∀ i ∈ A ∩ extra (core C) y, defect (core C) i = 2) : False := by
  let N := extra (core C)
  let p := defect (core C)
  let S := A ∩ N y
  have yn : y ∉ A := fun h => disjoint_left.mp hab h hy
  have wa := h.w _ (mem_filter.mp ha).1
  have wb := h.w _ (mem_filter.mp hb).1
  have cs : (#S : ℤ) = p y := across h (mem_filter.mp ha).1 yn
  have Bsub : B ⊆ N y := contains h hb hy
  let R := (N y \ A) \ B
  have cr : (#R : ℤ) = 5 * p y - 6 := by
    have bsub : B ⊆ N y \ A := fun i hi => mem_sdiff.mpr ⟨Bsub hi,fun z => disjoint_left.mp hab z hi⟩
    have eq := card_sdiff_add_card_inter (N y) A
    rw [inter_comm] at eq
    have e : (#(N y) : ℤ) = 1 + 6 * p y := by
      unfold N p; rw [extra_size hn (pack_core h)]; unfold defect; ring
    rw [show R = _ from rfl,card_sdiff_of_subset bsub]
    have := card_le_card bsub
    unfold S at cs; omega
  let T := fun i => R ∩ N i
  have ct (i) (hi : i ∈ S) : 4 ≤ #(T i) := by
    obtain ⟨hia,hiy⟩ := mem_inter.mp hi
    have hin : i ∉ B := disjoint_left.mp hab hia
    have di := hall i hi
    have g : (#(N y ∩ N i) : ℤ) = 6 + p y := overlap hn h (fun e => hin (e.symm ▸ hy)) hiy di
    have e : (#(B ∩ N i) : ℤ) = 2 := (across h (mem_filter.mp hb).1 hin).trans di
    have sub : N y ∩ N i ⊆ (S ∪ (B ∩ N i)) ∪ T i := by
      intro j hj; simp only [T,S,R,mem_inter,mem_sdiff,mem_union] at *; tauto
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le S (B ∩ N i)
    omega
  have dis : (S : Set α).PairwiseDisjoint T := by
    intro i hi j hj ne
    have ai := (mem_inter.mp hi).1
    have aj := (mem_inter.mp hj).1
    have syi : y ∈ N i := (symm i y).mpr (mem_inter.mp hi).2
    have syj : y ∈ N j := (symm j y).mpr (mem_inter.mp hj).2
    have sub : insert y A ⊆ N j ∩ N i := insert_subset (mem_inter.mpr ⟨syj,syi⟩)
      (subset_inter (contains h ha aj) (contains h ha ai))
    have c : (#(N j ∩ N i) : ℤ) = 8 := by
      rw [show N = _ from rfl,overlap hn h ne (contains h ha aj ai) (hall i hi),hall j hj]; norm_num
    have e := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem yn]; omega)
    apply disjoint_left.mpr
    intro z zi zj
    have m : z ∈ insert y A := by rw [e]; exact mem_inter.mpr ⟨(mem_inter.mp zj).2,(mem_inter.mp zi).2⟩
    have zR := (mem_inter.mp zi).1
    rcases mem_insert.mp m with rfl|m
    · exact (mem_sdiff.mp zR).2 hy
    exact (mem_sdiff.mp (mem_sdiff.mp zR).1).2 m
  have sub : S.biUnion T ⊆ R := biUnion_subset.mpr (fun i _ => inter_subset_left)
  have a := card_le_card sub
  rw [card_biUnion dis] at a
  have b := (sum_le_sum ct).trans a
  rw [sum_const, smul_eq_mul] at b
  have d : p y ≤ 5 := p_upper hn h hk (low hn h hb hy).1
  omega

def heavy (C : Finset (Finset α)) (A : Finset α) := {i ∈ A | 3 ≤ defect (core C) i}

lemma heavy_bound (hn : Fintype.card α = 43) (h : Pack C) (hk : 43 - (#C : ℤ) ≤ 5)
    {A} (ha : A ∈ rogue C) : 7 ≤ ∑ i ∈ heavy C A, defect (core C) i := by
  obtain ⟨B,hb,hab⟩ := opposite h ha
  let T := fun i => B ∩ extra (core C) i
  have sub : B ⊆ (heavy C A).biUnion T := by
    intro y hy
    by_contra ne
    apply local_obstruction hn h hk ha hb hab hy
    intro i hi
    obtain ⟨hia,hiy⟩ := mem_inter.mp hi
    have := (low hn h ha hia).2
    by_contra hne
    exact ne (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hia,by omega⟩,mem_inter.mpr ⟨hy,(symm i y).mpr hiy⟩⟩)
  have t := (card_le_card sub).trans card_biUnion_le
  rw [h.w _ (mem_filter.mp hb).1] at t
  have u : (7 : ℤ) ≤ ∑ i ∈ heavy C A, (#(T i) : ℤ) := by exact_mod_cast t
  exact u.trans_eq (sum_congr rfl fun i hi => across h (mem_filter.mp hb).1
    (disjoint_left.mp hab (mem_filter.mp hi).1))

omit [Fintype α] in
lemma rogue_sum (h : Pack C) {A} (ha : A ∈ rogue C) :
    ∑ i ∈ A, defect (core C) i = 49 - (#(core C) : ℤ) := by
  obtain ⟨ha,hne⟩ := mem_filter.mp ha
  have e (B) (hb : B ∈ core C) : (#(A ∩ B) : ℤ) = 1 := by
    rw [core_hit h ha hb (by rintro rfl; exact hne (mem_filter.mp hb).2)]; norm_num
  simp only [defect, sum_sub_distrib, sum_const, nsmul_eq_mul,h.w _ ha,deg_sum,sum_congr rfl e]
  norm_num

lemma few_core (hn : Fintype.card α = 43) (h : Pack C) (hk : 43 - (#C : ℤ) ≤ 5)
    {A} (ha : A ∈ rogue C) : (#(core C) : ℤ) ≤ 32 := by
  have t := heavy_bound hn h hk ha
  have b : ∑ i ∈ heavy C A, defect (core C) i ≤ ∑ i ∈ A, 3 * (defect (core C) i - 2) := by
    rw [heavy, sum_filter]
    apply sum_le_sum
    intro i hi
    have := (low hn h ha hi).2
    split <;> omega
  rw [← mul_sum,sum_sub_distrib,rogue_sum h ha,sum_const,nsmul_eq_mul,h.w _ (mem_filter.mp ha).1] at b
  omega

def cost (C : Finset (Finset α)) (i : α) := defect (core C) i * (defect C i - 1)
lemma cost_pos (hn : Fintype.card α = 43) (h : Pack C) (i : α) : 0 ≤ cost C i := by
  unfold cost
  by_cases hz : defect C i = 0
  · rw [high hn h hz]; simp
  have := regular hn h i
  exact mul_nonneg (regular hn (pack_core h) i) (by omega)

lemma cost_total (hn : Fintype.card α = 43) (h : Pack C) :
    ∑ i, cost C i = (43 - (#C : ℤ)) * (49 - (#(core C) : ℤ)) - 7 * (43 - (#(core C) : ℤ)) := by
  have each (A) (ha : A ∈ core C) : ∑ i ∈ A, defect C i = 43 - (#C : ℤ) := by
    obtain ⟨ha,hz⟩ := mem_filter.mp ha
    rw [line h ha,hz,add_zero]
  have e := degrees (C:=core C) (defect C)
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul] at e
  have a (i : α) : cost C i = 7 * defect C i - defect C i * deg (core C) i - defect (core C) i := by
    unfold cost defect; ring
  simp_rw [a,sum_sub_distrib,← mul_sum,total hn h,e,total hn (pack_core h)]
  ring

lemma budget (hn : Fintype.card α = 43) (h : Pack C)
    (hk : 1 ≤ 43 - (#C : ℤ)) (hk' : 43 - (#C : ℤ) ≤ 5)
    (bad : ∀ i, defect C i = 1 → risk C i ≠ 0) :
    43 - (#C : ℤ) = 5 ∧ ∑ i, cost C i ≤ 8 := by
  have non : (rogue C).Nonempty := by
    by_contra nh
    have hz (A) (ha : A ∈ C) : miss C A = 0 := by
      by_contra ne
      exact nh ⟨A,mem_filter.mpr ⟨ha,ne⟩⟩
    have q (i : α) : defect C i ≠ 1 := by
      intro hi
      apply bad i hi
      exact sum_eq_zero fun A ha => by rw [hz A ha]; simp
    have r (i : α) : 0 ≤ defect C i * (defect C i - 2) := by
      have a := regular hn h i
      have b := q i
      by_cases e : defect C i = 0
      · rw [e]; norm_num
      exact mul_nonneg a (by omega)
    have t := moments hn h
    rw [sum_eq_zero hz,add_zero] at t
    have l := sum_nonneg (s:=univ) (fun i _ => r i)
    rw [t] at l
    exact not_lt.mpr l (mul_neg_of_pos_of_neg (by omega) (by omega))
  obtain ⟨A,ha⟩ := non
  have sz := few_core hn h hk' ha
  have s := cost_total hn h
  have n := sum_nonneg (s:=univ) (fun i _ => cost_pos hn h i)
  have a := mul_le_mul_of_nonneg_left (show 17 ≤ 49 - (#(core C) : ℤ) by omega)
    (show 0 ≤ 7 - (43 - (#C : ℤ)) by omega)
  constructor <;> linarith only [hk',s,n,a]

lemma single_risk (hn : Fintype.card α = 43) (h : Pack C)
    (hk : 43 - (#C : ℤ) = 5) {i} (hi : defect C i = 1) : risk C i ≤ 4 := by
  have a : ∑ j ∈ extra C i, (1 : ℤ) ≤ ∑ j ∈ extra C i, defect C j := by
    apply sum_le_sum
    intro j hj
    have := regular hn h j
    by_contra! hn'
    have t := (symm i j).mp hj
    rw [singleton_extra hn h (by omega), mem_singleton] at t
    subst j; omega
  simp only [sum_const,nsmul_eq_mul,mul_one,extra_size hn h] at a
  have e := risk_eq hn h i
  rw [hi,hk] at e
  unfold defect at hi; omega

lemma miss_min (hn : Fintype.card α = 43) (h : Pack C)
    (hk : 43 - (#C : ℤ) = 5) {A} (ha : A ∈ rogue C) :
    2 ≤ miss C A ∧ (∀ i ∈ A, 2 ≤ defect C i → 3 ≤ miss C A) := by
  have e : ∑ i ∈ A, (defect C i - 1) = miss C A - 2 := by
    rw [sum_sub_distrib,line h (mem_filter.mp ha).1,sum_const,h.w _ (mem_filter.mp ha).1,hk]; norm_num; ring
  have n (i) (hi : i ∈ A) : 0 ≤ defect C i - 1 := by have := (low hn h ha hi).1; omega
  refine ⟨by have := sum_nonneg n; omega,?_⟩
  intro i hi hd
  have := single_le_sum n hi
  omega

lemma mixed_heavy (hn : Fintype.card α = 43) (h : Pack C)
    (hk : 43 - (#C : ℤ) = 5) {A} (ha : A ∈ rogue C) (hm : 3 ≤ miss C A)
    {i} (hi : i ∈ heavy C A) : 2 ≤ defect C i := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  have := (low hn h ha hi).1
  by_contra! hd
  have t := single_risk hn h hk (i:=i) (by omega)
  have l : 2 * deg (rogue C) i + 1 ≤ risk C i := by
    have eq : ∑ B ∈ rogue C, ((if i ∈ B then 2 else 0) + if B = A then 1 else 0 : ℤ) =
        2 * deg (rogue C) i + 1 := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
      simp [ha,deg,mul_comm]
    rw [← eq]
    apply le_trans (b:=∑ B ∈ rogue C, if i ∈ B then miss C B else 0)
    · apply sum_le_sum
      intro B hb
      by_cases he : B = A
      · subst B; simp [hi]; omega
      have := (miss_min hn h hk hb).1
      rw [ite_eq_right he]; split <;> omega
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun B _ _ => by split <;> simp [miss])
  have := split_defect (C:=C) i
  omega

lemma plain (hn : Fintype.card α = 43) (h : Pack C)
    (hk : 43 - (#C : ℤ) = 5) (hc : ∑ i, cost C i ≤ 8)
    {A} (ha : A ∈ rogue C) {i} (hi : i ∈ A) : defect C i = 1 := by
  have cp (s : Finset α) (hs : ∀ i ∈ s, 2 ≤ defect C i) : ∑ i ∈ s, defect (core C) i ≤ 8 := by
    apply le_trans _ ((sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => cost_pos hn h i)).trans hc)
    apply sum_le_sum
    intro i hi
    exact le_mul_of_one_le_right (regular hn (pack_core h) i) (by have := hs i hi; omega)
  have := (low hn h ha hi).1
  by_contra he
  have hm := (miss_min hn h hk ha).2 i hi (by omega)
  have hd (j) (hj : j ∈ heavy C A) := mixed_heavy hn h hk ha hm hj
  have lb := heavy_bound hn h hk.le ha
  have ub := cp _ hd
  have e (j) (hj : j ∈ heavy C A) : defect (core C) j = 3 := by
    obtain ⟨hj',hp⟩ := mem_filter.mp hj
    have dj := hd j hj
    have g : defect C j = 2 := by
      by_contra hg
      have n (l) (hl : l ∈ heavy C A) : 0 ≤ cost C l - defect (core C) l := by
        apply sub_nonneg.mpr
        exact le_mul_of_one_le_right (regular hn (pack_core h) l) (by have := hd l hl; omega)
      have t := single_le_sum n hj
      rw [sum_sub_distrib] at t
      have u := (sum_le_sum_of_subset_of_nonneg (subset_univ (heavy C A)) (fun i _ _ => cost_pos hn h i)).trans hc
      have a : 2 * defect (core C) j ≤ cost C j := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    by_contra hp3
    have b := split_defect (C:=C) j
    have ex : ∃ B ∈ rogue C, j ∈ B ∧ B ≠ A := by
      by_contra! he
      have t : #{B ∈ rogue C | j ∈ B} ≤ 1 := by
        apply card_le_one.mpr
        intro X hx Y hy
        obtain ⟨hx,hjX⟩ := mem_filter.mp hx
        obtain ⟨hy,hjY⟩ := mem_filter.mp hy
        rw [he X hx hjX,he Y hy hjY]
      unfold deg at b; omega
    obtain ⟨B,hb,hjB,ne⟩ := ex
    have mb := (miss_min hn h hk hb).2 j hjB (by omega)
    have lb' := heavy_bound hn h hk.le hb
    have bnd := cp (heavy C A ∪ heavy C B) (by
      intro l hl
      rcases mem_union.mp hl with hl|hl
      · exact hd l hl
      exact mixed_heavy hn h hk hb mb hl)
    have s : heavy C A ∩ heavy C B = {j} := by
      ext l
      constructor
      · intro hl
        obtain ⟨la,lB⟩ := mem_inter.mp hl
        exact mem_singleton.mpr (card_le_one_iff.mp
          (h.p A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 ne.symm)
          (mem_inter.mpr ⟨(mem_filter.mp la).1,(mem_filter.mp lB).1⟩) (mem_inter.mpr ⟨hj',hjB⟩))
      intro hl; obtain rfl := mem_singleton.mp hl
      exact mem_inter.mpr ⟨hj,mem_filter.mpr ⟨hjB,hp⟩⟩
    have q : ∑ i ∈ heavy C A ∪ heavy C B, defect (core C) i + ∑ i ∈ heavy C A ∩ heavy C B, defect (core C) i = ∑ i ∈ heavy C A, defect (core C) i + ∑ i ∈ heavy C B, defect (core C) i := sum_union_inter
    rw [s,sum_singleton] at q
    have := p_upper hn h hk.le (i:=j) (by omega)
    omega
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul] at lb ub
  omega

lemma binary (hn : Fintype.card α = 43) (h : Pack C)
    (hk : 43 - (#C : ℤ) = 5) (hc : ∑ i, cost C i ≤ 8) (i : α) : defect C i = 0 ∨ defect C i = 1 := by
  have hi := regular hn h i
  by_contra! ne
  have h2 : 2 ≤ defect C i := by omega
  have rz : risk C i = 0 := by
    apply sum_eq_zero
    intro A ha
    split
    · next hi => by_contra he; exact ne.2 (plain hn h hk hc (mem_filter.mpr ⟨ha,he⟩) hi)
    exact rfl
  have pi (j : α) : defect C j ≤ defect (core C) j := by
    rw [split_defect]; have : 0 ≤ deg (rogue C) j := by unfold deg; positivity
    omega
  have ci := (single_le_sum (f:=cost C) (fun j _ => cost_pos hn h j) (mem_univ i)).trans hc
  have h3 : defect C i ≤ 3 := by
    have a := pi i
    by_contra! he
    have t : (4:ℤ) * 3 ≤ cost C i := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have b : ∑ j ∈ extra C i, 2 * (defect C j - 1) ≤ 8 := by
    apply le_trans _ ((sum_le_sum_of_subset_of_nonneg (subset_univ (extra C i)) (fun j _ _ => cost_pos hn h j)).trans hc)
    apply sum_le_sum
    intro j _
    by_cases hj : 2 ≤ defect C j
    · exact mul_le_mul_of_nonneg_right (hj.trans (pi j)) (by omega)
    have := cost_pos hn h j; omega
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,extra_size hn h] at b
  have e := risk_eq hn h i
  rw [rz,hk] at e
  have t : deg C i = 7 - defect C i := by unfold defect; omega
  rcases show defect C i = 2 ∨ defect C i = 3 by omega with h'|h' <;>
    rw [h'] at e <;> omega

def tri (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c
lemma options {a b c x : Fin 3} (h : tri a b c) : x = a ∨ x = b ∨ x = c := by
  unfold tri at h; revert a b c x; decide
set_option maxHeartbeats 800000 in
lemma uncolorable (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Fin 3)
   (h0 : tri x0 x1 x2)
   (h1 : tri x3 x4 x5)
   (h2 : tri x6 x7 x8)
   (h3 : tri x9 x10 x11)
   (h4 : tri x6 x9 x12)
   (h5 : tri x3 x10 x13)
   (h6 : tri x4 x7 x14)
   (h7 : tri x0 x11 x14)
   (h8 : tri x1 x8 x13)
   (h9 : tri x2 x5 x12)
    : False := by
  have tr := h0
  unfold tri at *
  clear h0
  obtain ⟨h3_4, h3_5, h4_5⟩ := h1
  obtain ⟨h6_7, h6_8, h7_8⟩ := h2
  obtain ⟨h9_10, h9_11, h10_11⟩ := h3
  obtain ⟨h6_9, h6_12, h9_12⟩ := h4
  obtain ⟨h3_10, h3_13, h10_13⟩ := h5
  obtain ⟨h4_7, h4_14, h7_14⟩ := h6
  obtain ⟨h0_11, h0_14, h11_14⟩ := h7
  obtain ⟨h1_8, h1_13, h8_13⟩ := h8
  obtain ⟨h2_5, h2_12, h5_12⟩ := h9
  rcases options (x:=x5) tr with h|h|h
  · subst x5
    rcases options (x:=x12) tr with h|h|h
    · exact h5_12 h.symm
    · subst x12
      rcases options (x:=x3) tr with h|h|h
      · exact h3_5 h
      · subst x3
        rcases options (x:=x4) tr with h|h|h
        · exact h4_5 h
        · exact h3_4 h.symm
        · subst x4
          rcases options (x:=x14) tr with h|h|h
          · exact h0_14 h.symm
          · subst x14
            rcases options (x:=x7) tr with h|h|h
            · subst x7
              rcases options (x:=x6) tr with h|h|h
              · exact h6_7 h
              · exact h6_12 h
              · subst x6
                rcases options (x:=x8) tr with h|h|h
                · exact h7_8 h.symm
                · exact h1_8 h.symm
                · exact h6_8 h.symm
            · exact h7_14 h
            · exact h4_7 h.symm
          · exact h4_14 h.symm
      · subst x3
        rcases options (x:=x4) tr with h|h|h
        · exact h4_5 h
        · subst x4
          rcases options (x:=x13) tr with h|h|h
          · subst x13
            rcases options (x:=x8) tr with h|h|h
            · exact h8_13 h
            · exact h1_8 h.symm
            · subst x8
              rcases options (x:=x6) tr with h|h|h
              · subst x6
                rcases options (x:=x7) tr with h|h|h
                · exact h6_7 h.symm
                · exact h4_7 h.symm
                · exact h7_8 h
              · exact h6_12 h
              · exact h6_8 h
          · exact h1_13 h.symm
          · exact h3_13 h.symm
        · exact h3_4 h.symm
    · exact h2_12 h.symm
  · subst x5
    rcases options (x:=x12) tr with h|h|h
    · subst x12
      rcases options (x:=x3) tr with h|h|h
      · subst x3
        rcases options (x:=x4) tr with h|h|h
        · exact h3_4 h.symm
        · exact h4_5 h
        · subst x4
          rcases options (x:=x13) tr with h|h|h
          · exact h3_13 h.symm
          · exact h1_13 h.symm
          · subst x13
            rcases options (x:=x8) tr with h|h|h
            · subst x8
              rcases options (x:=x7) tr with h|h|h
              · exact h7_8 h
              · subst x7
                rcases options (x:=x14) tr with h|h|h
                · exact h0_14 h.symm
                · exact h7_14 h.symm
                · exact h4_14 h.symm
              · exact h4_7 h.symm
            · exact h1_8 h.symm
            · exact h8_13 h
      · exact h3_5 h
      · subst x3
        rcases options (x:=x4) tr with h|h|h
        · subst x4
          rcases options (x:=x13) tr with h|h|h
          · subst x13
            rcases options (x:=x8) tr with h|h|h
            · exact h8_13 h
            · exact h1_8 h.symm
            · subst x8
              rcases options (x:=x6) tr with h|h|h
              · exact h6_12 h
              · subst x6
                rcases options (x:=x7) tr with h|h|h
                · exact h4_7 h.symm
                · exact h6_7 h.symm
                · exact h7_8 h
              · exact h6_8 h
          · exact h1_13 h.symm
          · exact h3_13 h.symm
        · exact h4_5 h
        · exact h3_4 h.symm
    · exact h5_12 h.symm
    · exact h2_12 h.symm
  · exact h2_5 h.symm

abbrev Five := Finset (Fin 5)
lemma petersen (c : Five → Five → Fin 3) (s : ∀ i j, c i j = c j i)
    (p : ∀ i j k, (#i = 2 ∧ #j = 2 ∧ #k = 2 ∧ Disjoint i j ∧ Disjoint i k ∧ j ≠ k) → c i j ≠ c i k) : False := by
  let e0 : Five := {0,1}
  let e1 : Five := {0,2}
  let e2 : Five := {0,3}
  let e3 : Five := {0,4}
  let e4 : Five := {1,2}
  let e5 : Five := {1,3}
  let e6 : Five := {1,4}
  let e7 : Five := {2,3}
  let e8 : Five := {2,4}
  let e9 : Five := {3,4}
  apply uncolorable
    (c e0 e7) (c e0 e8) (c e0 e9) (c e1 e5) (c e1 e6)
    (c e1 e9) (c e2 e4) (c e2 e6) (c e2 e8) (c e3 e4)
    (c e3 e5) (c e3 e7) (c e4 e9) (c e5 e8) (c e6 e7)
  · exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · rw [s e2 e4, s e3 e4]
    exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · rw [s e1 e5, s e3 e5]
    exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · rw [s e1 e6, s e2 e6]
    exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · rw [s e0 e7, s e3 e7, s e6 e7]
    exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · rw [s e0 e8, s e2 e8, s e5 e8]
    exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩
  · rw [s e0 e9, s e1 e9, s e4 e9]
    exact ⟨p _ _ _ (by decide), p _ _ _ (by decide), p _ _ _ (by decide)⟩


structure Fixture (H : Finset (Finset α)) (V : Finset α) : Prop where
  pack : Pack H
  meet : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → #(A ∩ B) = 1
  size : #V = 8
  two : ∀ A ∈ H, #(V ∩ A) = 2
  full : ∀ i ∈ V, extra H i = {i}

variable {H : Finset (Finset α)} {V : Finset α}

lemma realize (f : Fixture H V) {s : Finset α} (hs : s ⊆ V) (hc : #s = 2) :
    ∃ A ∈ H, V ∩ A = s := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hc
  have a := f.full i (hs (by simp))
  have ex : ∃ A ∈ H, i ∈ A ∧ j ∈ A := by
    by_contra! nh
    have h : j ∈ extra H i := mem_filter.mpr ⟨mem_univ _,Or.inr ((pair_iff _ _).mpr nh)⟩
    rw [a,mem_singleton] at h; exact ne h.symm
  obtain ⟨A,ha,hi,hj⟩ := ex
  exact ⟨A,ha,(eq_of_subset_of_card_le (subset_inter hs (insert_subset hi (singleton_subset_iff.mpr hj))) (by rw [f.two _ ha,hc])).symm⟩

lemma fixture_sum (f : Fixture H V) {i} (hi : i ∉ V) {s} (hs : s ⊆ V) :
    ∑ B ∈ link H i, (#(s ∩ B) : ℤ) = #s := by
  have emp : s ∩ extra H i = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    apply disjoint_left.mpr
    intro j hj hji
    have h := (symm i j).mp hji
    rw [f.full _ (hs hj),mem_singleton] at h
    exact hi (h.symm ▸ hs hj)
  have t := cover_sum f.pack i s
  simpa [emp,show i ∉ s from fun h => hi (hs h)] using t

lemma third (f : Fixture H V) {A B} (ha : A ∈ H) (hb : B ∈ H)
    (ne : A ≠ B) {i} (hi : i ∉ V) (ia : i ∈ A) (ib : i ∈ B)
    {t : Finset α} (ht : t ⊆ V) (hc : #t = 3) (ta : Disjoint t A) (tb : Disjoint t B) :
    ∃ D ∈ H, i ∈ D ∧ V ∩ D ⊆ t := by
  have ds := fixture_sum f hi (Subset.refl V)
  have e (D) (hd : D ∈ link H i) : (#(V ∩ D) : ℤ) = 2 := by rw [f.two _ (mem_filter.mp hd).1]; norm_num
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,f.size] at ds
  have sz := fixture_sum f hi ht
  rw [hc] at sz
  by_contra! nh
  have b : ∑ D ∈ link H i, (#(t ∩ D) : ℤ) + ∑ D ∈ link H i, (if D = A then 1 else 0 : ℤ) +
      ∑ D ∈ link H i, (if D = B then 1 else 0 : ℤ) ≤ ∑ _D ∈ link H i, (1:ℤ) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    by_cases da : D = A
    · subst D; simp [ne,disjoint_iff_inter_eq_empty.mp ta]
    by_cases db : D = B
    · subst D; simp [da,disjoint_iff_inter_eq_empty.mp tb]
    obtain ⟨hd,ih⟩ := mem_filter.mp hd
    have sub : t ∩ D ⊆ V ∩ D := inter_subset_inter ht (Subset.refl _)
    have nsub := nh D hd ih
    have b : #(t ∩ D) < 2 := by
      by_contra! ge
      have eq := eq_of_subset_of_card_le sub (by rw [f.two D hd]; exact ge)
      apply nsub; rw [← eq]; exact inter_subset_left
    simp [da,db]; omega
  rw [sz,sum_const,nsmul_eq_mul] at b
  simp only [sum_ite_eq',show A ∈ link H i from mem_filter.mpr ⟨ha,ia⟩,
    show B ∈ link H i from mem_filter.mpr ⟨hb,ib⟩,ite_true] at b
  omega

def colored (H : Finset (Finset α)) (V A B P : Finset α) :=
  ∃ i ∉ V, i ∈ A ∧ i ∈ B ∧ ∃ D ∈ H, i ∈ D ∧ V ∩ D = P

lemma available (f : Fixture H V) {A B} (ha : A ∈ H) (hb : B ∈ H)
    (hab : Disjoint (V ∩ A) (V ∩ B)) {t : Finset α} (ht : t ⊆ V) (hc : #t = 3)
    (ta : Disjoint t (V ∩ A)) (tb : Disjoint t (V ∩ B)) :
    ∃ P ∈ t.powersetCard 2, colored H V A B P := by
  have ne : A ≠ B := by
    rintro rfl
    have := f.two _ ha
    simp at hab; simp [hab] at this
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(A ∩ B) by rw [f.meet A ha B hb ne]; decide)
  obtain ⟨ia,ib⟩ := mem_inter.mp hi
  have iv : i ∉ V := fun h => disjoint_left.mp hab (mem_inter.mpr ⟨h,ia⟩) (mem_inter.mpr ⟨h,ib⟩)
  have dt {X} (hx : Disjoint t (V ∩ X)) : Disjoint t X :=
    disjoint_left.mpr fun _ hj hk => disjoint_left.mp hx hj (mem_inter.mpr ⟨ht hj,hk⟩)
  obtain ⟨D,hd,id',sub⟩ := third f ha hb ne iv ia ib ht hc (dt ta) (dt tb)
  exact ⟨V ∩ D,mem_powersetCard.mpr ⟨sub,f.two _ hd⟩,i,iv,ia,ib,D,hd,id',rfl⟩

lemma proper (f : Fixture H V) {s t : Finset α} (hs : #s = 5) (dis : Disjoint t s)
    {A B D P} (ha : A ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (sa : V ∩ A ⊆ s) (sb : V ∩ B ⊆ s) (sd : V ∩ D ⊆ s) (pt : P ⊆ t)
    (hab : Disjoint (V ∩ A) (V ∩ B)) (had : Disjoint (V ∩ A) (V ∩ D)) (ne : B ≠ D)
    (h1 : colored H V A B P) (h2 : colored H V A D P) : False := by
  obtain ⟨i,iv,ia,ib,X,hx,ix,vx⟩ := h1
  obtain ⟨j,jv,ja,jd,Y,hy,jy,vy⟩ := h2
  have xy : X = Y := by
    by_contra ne
    have sub : V ∩ X ⊆ X ∩ Y := subset_inter inter_subset_right (by rw [vx,← vy]; exact inter_subset_right)
    have := (card_le_card sub).trans (f.pack.p _ hx _ hy ne)
    rw [f.two _ hx] at this; omega
  subst Y
  have ax : A ≠ X := by
    rintro rfl
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < #(V ∩ A) by rw [f.two _ ha]; decide)
    exact disjoint_left.mp dis (pt (vx ▸ hk)) (sa hk)
  have ij : i = j := card_le_one_iff.mp (f.pack.p _ ha _ hx ax)
    (mem_inter.mpr ⟨ia,ix⟩) (mem_inter.mpr ⟨ja,jy⟩)
  subst j
  have nd : ¬ Disjoint (V ∩ B) (V ∩ D) := by
    intro dis'
    have sub : V ∩ A ∪ (V ∩ B ∪ V ∩ D) ⊆ s := union_subset sa (union_subset sb sd)
    have h := card_le_card sub
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hab,had⟩),card_union_of_disjoint dis',
      f.two _ ha,f.two _ hb,f.two _ hd,hs] at h
    omega
  obtain ⟨k,kb,kd⟩ := not_disjoint_iff.mp nd
  have eq : i = k := card_le_one_iff.mp (f.pack.p _ hb _ hd ne)
    (mem_inter.mpr ⟨ib,jd⟩) (mem_inter.mpr ⟨(mem_inter.mp kb).2,(mem_inter.mp kd).2⟩)
  exact iv (eq.symm ▸ (mem_inter.mp kb).1)

lemma impossible (f : Fixture H V) : False := by
  classical
  obtain ⟨s,hsv,hs⟩ := exists_subset_card_eq (show 5 ≤ #V by rw [f.size]; decide)
  let t := V \ s
  have ht : #t = 3 := by unfold t; rw [card_sdiff_of_subset hsv,f.size,hs]
  have tv : t ⊆ V := sdiff_subset
  have ts : Disjoint t s := disjoint_sdiff.symm
  let e : Fin 5 ≃ ↥s := Fintype.equivOfCardEq (by simp [hs])
  let m : Fin 5 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have ms (x : Five) : x.map m ⊆ s := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact (e i).property
  have pick (x : Five) : ∃ A : Finset α, #x = 2 → A ∈ H ∧ V ∩ A = x.map m := by
    by_cases hx : #x = 2
    · obtain ⟨A,ha⟩ := realize f ((ms x).trans hsv) (by rw [card_map,hx])
      exact ⟨A,fun _ => ha⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  choose L hL using pick
  let g : Fin 3 ≃ ↥(t.powersetCard 2) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,card_powersetCard,ht]; decide)
  let R := fun x y c => colored H V (L x) (L y) (g c).val
  let c := fun x y => Classical.epsilon (R x y)
  have sym (x y) : c x y = c y x := by
    have eq : R x y = R y x := by
      funext z; apply propext
      simp only [R,colored]; grind
    unfold c; rw [eq]
  have ok (x y) (hx : #x = 2) (hy : #y = 2) (hd : Disjoint x y) : R x y (c x y) := by
    apply Classical.epsilon_spec
    obtain ⟨ax,bx⟩ := hL x hx
    obtain ⟨ay,by'⟩ := hL y hy
    obtain ⟨P,hp,col⟩ := available f ax ay (by rw [bx,by',disjoint_map]; exact hd) tv ht
      (by rw [bx]; exact Disjoint.mono_right (ms x) ts) (by rw [by']; exact Disjoint.mono_right (ms y) ts)
    obtain ⟨j,hj⟩ := g.surjective ⟨P,hp⟩
    exact ⟨j,by unfold R; rw [hj]; exact col⟩
  apply petersen c sym
  intro x y z hh he
  obtain ⟨hx,hy,hz,hxy,hxz,ne⟩ := hh
  obtain ⟨ax,bx⟩ := hL x hx
  obtain ⟨ay,by'⟩ := hL y hy
  obtain ⟨az,bz⟩ := hL z hz
  have nd : L y ≠ L z := by
    intro e
    exact ne (map_injective m (by rw [← by',← bz,e]))
  have u := ok x y hx hy hxy
  rw [he] at u
  exact proper f hs ts ax ay az (by rw [bx]; exact ms x) (by rw [by']; exact ms y)
    (by rw [bz]; exact ms z) (mem_powersetCard.mp (g (c x z)).property).1
    (by rw [bx,by',disjoint_map]; exact hxy) (by rw [bx,bz,disjoint_map]; exact hxz) nd u (ok x z hx hz hxz)

lemma good (hn : Fintype.card α = 43) (h : Pack C)
    (hk : 1 ≤ 43 - (#C : ℤ)) (hk' : 43 - (#C : ℤ) ≤ 5) : ∃ i, defect C i = 1 ∧ risk C i = 0 := by
  by_contra! bad
  obtain ⟨k,b⟩ := budget hn h hk hk' bad
  let V : Finset α := {i | defect C i = 0}
  have formula (s : Finset α) : (#(V ∩ s) : ℤ) = #s - ∑ i ∈ s, defect C i := by
    have e : V ∩ s = {i ∈ s | defect C i = 0} := by ext; simp [V,and_comm]
    rw [e,count]
    have a (i) : (if defect C i = 0 then 1 else 0 : ℤ) = 1 - defect C i := by
      rcases binary hn h k b i with he|he <;> simp [he]
    simp_rw [a,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  apply impossible (H:=core C) (V:=V)
  refine ⟨pack_core h,fun A ha B hb => core_hit h (mem_filter.mp ha).1 hb,?_,?_,?_⟩
  · have t := formula univ
    rw [inter_univ,card_univ,hn,total hn h,k] at t; omega
  · intro A ha
    obtain ⟨ha,hz⟩ := mem_filter.mp ha
    have t := formula A
    rw [line h ha,hz,k,h.w _ ha] at t; omega
  · intro i hi
    exact singleton_extra hn (pack_core h) (high hn h (mem_filter.mp hi).2)

lemma meets (h : Pack C) (i : α) (hd : defect C i = 1) (hr : risk C i = 0)
    {A : Finset α} (ha : A ∈ C) : #(A ∩ extra C i) = 1 := by
  have meet (B) (hb : B ∈ link C i) : #(A ∩ B) = 1 + if B = A then 6 else 0 := by
    obtain ⟨hb,hi⟩ := mem_filter.mp hb
    by_cases he : B = A
    · subst B; simp [h.w _ ha]
    have h0 : 0 ≤ miss C B := by unfold miss; positivity
    have h1 : (if i ∈ B then miss C B else 0) ≤ risk C i := by
      apply single_le_sum (f:=fun X => if i ∈ X then miss C X else 0) _ hb
      intros; split; · unfold miss; positivity
      exact le_rfl
    simp only [hi, ite_true] at h1
    have hm : #(B ∩ A) ≠ 0 := by
      intro heq
      have hm := card_pos.mpr (show {X ∈ C | #(B ∩ X) = 0}.Nonempty from ⟨A,mem_filter.mpr ⟨ha,heq⟩⟩)
      unfold miss at *; omega
    rw [inter_comm] at hm
    have := h.p _ ha _ hb (Ne.symm he)
    simp only [he, ite_false]; omega
  have de : deg C i = 6 := by unfold defect at hd; omega
  have dl : #(link C i) = 6 := by unfold deg at de; unfold link; omega
  have sum : ∑ j ∈ A, deg (link C i) j = 6 + if i ∈ A then 6 else 0 := by
    simp_rw [deg, count]
    rw [sum_comm]
    have each (B) (hb : B ∈ link C i) :
        (∑ j ∈ A, if j ∈ B then 1 else 0 : ℤ) = 1 + if B = A then 6 else 0 := by
      rw [← count, filter_mem_eq_inter, meet B hb]
      split <;> norm_num
    rw [sum_congr rfl each, sum_add_distrib]
    simp [dl, show A ∈ link C i ↔ i ∈ A by simp [link,ha]]
  have t := sum_congr (s₁:=A) rfl (fun j _ => balance h i j)
  rw [sum_add_distrib, ← count, sum, sum_add_distrib, de] at t
  have ea : A ∩ extra C i = {j ∈ A | j = i ∨ deg (link C i) j = 0} := by ext; simp [extra]
  rw [ea]
  simp [h.w _ ha] at t
  omega


lemma complete (hn : Fintype.card α = 43) (k : ℕ) (h : Pack C)
    (hk : (k:ℤ) = 43 - (#C : ℤ)) (he : k ≤ 5) : ∃ D : Finset (Finset α), Pack D ∧ #D = 43 ∧
      ∀ A ∈ D, ∀ B ∈ D, A ≠ B → #(A ∩ B) = 1 := by
  induction k generalizing C with
  | zero =>
    refine ⟨C,h,by omega,?_⟩
    have tot : ∑ i, deg C i = (#C : ℤ) * 7 := by
      simpa [sum_const, sum_congr rfl (show ∀ A ∈ C, (#A : ℤ) = 7 by intros; simp [h.w, *])] using degrees (C:=C) (fun _ => 1)
    have d : ∑ i, defect C i = 0 := by
      simp [defect, sum_sub_distrib, hn, tot]; omega
    have dr (i) : defect C i = 0 := le_antisymm
      ((single_le_sum (f:=defect C) (fun j _ => regular hn h j) (mem_univ i)).trans d.le) (regular hn h i)
    intro A ha B hb ne
    have hm := line h ha
    simp [dr] at hm
    have q := h.p _ ha _ hb ne
    by_contra hz
    have m := card_pos.mpr (show {X ∈ C | #(A ∩ X) = 0}.Nonempty from ⟨B,mem_filter.mpr ⟨hb,by omega⟩⟩)
    unfold miss at hm; omega
  | succ k ih =>
    obtain ⟨i,hd,hr⟩ := good hn h (by omega) (by omega)
    let G := extra C i
    have gs : #G = 7 := by
      have := extra_size hn h i
      unfold defect at hd; unfold G; omega
    have meet {A} (ha : A ∈ C) : #(A ∩ G) = 1 := meets h i hd hr ha
    have rev {A} (ha : A ∈ C) : #(G ∩ A) = 1 := by rw [inter_comm, meet ha]
    have gn : G ∉ C := by intro hg; have := meet hg; simp [gs] at this
    apply ih (C:=insert G C)
    · constructor
      · intro A ha
        rcases mem_insert.mp ha with rfl|ha
        · exact gs
        · exact h.w A ha
      · intro A ha B hb ne
        rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
        · exact (ne rfl).elim
        · exact (rev hb).le
        · exact (meet ha).le
        · exact h.p _ ha _ hb ne
    · rw [card_insert_of_notMem gn]; omega

    · omega

lemma start (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 38) : False := by
  obtain ⟨D,hd,dc,hdp⟩ := complete hn 5 h (by omega) (by omega)
  let f : α ≃ ↥D := Fintype.equivOfCardEq (by simp [hn,dc])
  let A : Matrix α α ℤ := Matrix.of (fun i j => if j ∈ (f i).val then 1 else 0)
  apply Plane.br hn A
  ext i j
  have gp : (A * A.transpose) i j = (#((f i).val ∩ (f j).val) : ℤ) := by
    rw [Matrix.mul_apply, ← univ_inter ((f i).val ∩ (f j).val), ← filter_mem_eq_inter, count]
    apply sum_congr rfl
    intro x _
    by_cases hi : x ∈ (f i).val <;> by_cases hj : x ∈ (f j).val <;> simp [A,hi,hj]
  rw [gp]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply]
  by_cases eq : i = j
  · subst j; simp [hd.w _ (f i).property]
  · have ne : (f i).val ≠ (f j).val := fun he => eq (f.injective (Subtype.ext he))
    simp [eq, hdp _ (f i).property _ (f j).property ne]

end ExtendPlane
