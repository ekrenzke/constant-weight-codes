import CWBounds
import Mathlib

section
-- Base44

open Finset Module
namespace Cap44
abbrev Pt := Fin 44
structure State where
  L : Finset Pt
  size : #L = 21
  G : Pt → Finset Pt
  loop : ∀ i, i ∉ G i
  sym : ∀ i j, i ∈ G j → j ∈ G i
  low : ∀ i ∈ L, #(G i) = 7
  high : ∀ i ∉ L, #(G i) = 1
  K : Submodule ℝ (Pt → ℝ)
  dimK : 3 ≤ finrank ℝ K
  tle : ∀ i ∈ L, #(G i \ L) ≤ 1
  zeroL : ∀ x ∈ K, ∑ i ∈ L, x i = 7 * ∑ j, x j
  loK : ∀ x ∈ K, ∀ i ∈ L, 5 * x i = (∑ j ∈ G i, x j) - ∑ j, x j
  hiK : ∀ x ∈ K, ∀ i ∉ L, 6 * x i = (∑ j ∈ G i, x j) - ∑ j, x j
namespace State
variable (P : State)
def t (i : Pt) : ℕ := #(P.G i \ P.L)
noncomputable def T : ℝ := ∑ i ∈ P.L, (P.t i : ℝ)
noncomputable def beta : ℝ := if P.T ≤ 8 then 13/100 else 9/100
noncomputable def B (i j : Pt) : ℝ := (if j ∈ P.G i then 1 else 0) +
  (if j = i then 1 + (P.t i : ℝ)/6 else 0) - (1+(P.t i : ℝ)/6)/7 - P.beta * ((P.t j : ℝ) + (42 + P.T)/35)
end State
end Cap44
namespace Cap44
abbrev Fam := Finset (Finset Pt)
def deg (C : Fam) (i : Pt) : ℕ := #(C.filter (i ∈ ·))
def lows (C : Fam) := univ.filter (fun i : Pt => deg C i = 6)
def gaps (C : Fam) (i : Pt) := univ.filter (fun j : Pt => j ≠ i ∧ ∀ A ∈ C, i ∈ A → j ∉ A)
def Van (C : Fam) (x : Pt → ℝ) : Prop := ∀ A ∈ C, ∑ i ∈ A, x i = 0
end Cap44

end

section
-- Plane43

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

end

section
-- Risk42

namespace ExtendPlane
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}

def energy (C : Finset (Finset α)) := ∑ A ∈ C, miss C A

def lost (C : Finset (Finset α)) (i : α) (B : Finset α) : ℤ :=
    ∑ A ∈ link C i, if #(A ∩ B) = 0 then 1 else 0

omit [Fintype α] in
lemma lost_pos (C : Finset (Finset α)) (i : α) (B : Finset α) : 0 ≤ lost C i B := by
  apply sum_nonneg; intros; split <;> norm_num

omit [Fintype α] in
lemma lost_sum (C : Finset (Finset α)) (i : α) : ∑ B ∈ C, lost C i B = risk C i := by
  unfold lost
  rw [sum_comm, risk, ← sum_filter]
  simp only [link,miss,count]

lemma lost_eq (h : Pack C) {i} (hi : defect C i = 1) {B} (hb : B ∈ C) :
    (#(B ∩ extra C i) : ℤ) = 1 + lost C i B := by
  have e := cover_sum h i B
  have t : ∑ A ∈ link C i, (#(B ∩ A) : ℤ) + lost C i B =
      ∑ A ∈ link C i, (1 + if A = B then 6 else 0 : ℤ) := by
    rw [lost, ← sum_add_distrib]
    apply sum_congr rfl
    intro A ha
    by_cases eq : A = B
    · subst A; simp [h.w _ hb]
    have := h.p _ (mem_filter.mp ha).1 _ hb eq
    rw [inter_comm B A, ite_eq_right eq]
    split <;> omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show (#(link C i) : ℤ) = deg C i from rfl] at t
  simp only [sum_ite_eq',show B ∈ link C i ↔ i ∈ B by simp [link,hb]] at t
  rw [h.w _ hb] at e
  unfold defect at hi
  by_cases hx : i ∈ B <;> simp [hx] at e t <;> omega

omit [Fintype α] in
lemma lost_recount (s B : Finset α) :
    ∑ i ∈ s, lost C i B = ∑ A ∈ C, if #(A ∩ B) = 0 then (#(s ∩ A) : ℤ) else 0 := by
  simp only [lost,link,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  by_cases h : #(A ∩ B) = 0 <;> simp [h]

omit [Fintype α] in
lemma miss_bound (h : Pack C) {B} (hb : B ∈ C) : 2 * miss C B ≤ energy C := by
  have le (A) (ha : A ∈ C) : (if #(B ∩ A) = 0 then 1 else 0 : ℤ) +
      (if A = B then miss C B else 0) ≤ miss C A := by
    by_cases he : A = B
    · subst A; simp [h.w _ hb]
    rw [ite_eq_right he,add_zero]
    rw [miss,count,inter_comm]
    exact single_le_sum (f:=fun X => if #(A ∩ X) = 0 then 1 else 0)
      (fun _ _ => by split <;> norm_num) hb
  have t := sum_le_sum le
  rw [sum_add_distrib,← count,sum_ite_eq',ite_eq_left hb] at t
  unfold energy miss at *; omega

omit [Fintype α] in
lemma empty_deg (o : α) (ho : ∀ A ∈ C, o ∉ A) : defect C o = 7 := by
  simp [defect,deg,filter_eq_empty_iff.mpr ho]

lemma spare (o : α) (ho : ∀ A ∈ C, o ∉ A) (i : α) : o ∈ extra C i :=
  mem_filter.mpr ⟨mem_univ _,Or.inr ((pair_iff _ _).mpr (fun A ha _ => ho A ha))⟩

lemma ge_one (hn : Fintype.card α = 43) (h : Pack C) (o : α) (ho : ∀ A ∈ C, o ∉ A)
    (i : α) : 1 ≤ defect C i := by
  have := regular hn h i
  by_contra! z
  have e := spare o ho i
  rw [singleton_extra hn h (by omega),mem_singleton] at e
  subst i; have := empty_deg o ho; omega

set_option maxHeartbeats 1000000 in
lemma no_unit (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) (he : energy C ≤ 6) {i}
    (hi : defect C i = 1) (hr : risk C i = 1) : False := by
  let N := extra C i
  have ns : #N = 7 := by
    have := extra_size hn h i
    unfold defect at hi; unfold N; omega
  have nd : ∑ j ∈ N, defect C j = 15 := by
    have := risk_eq hn h i
    rw [hi,hr,hc] at this
    unfold defect at hi; unfold N; omega
  have ls := (lost_sum C i).trans hr
  obtain ⟨B,hb,pos⟩ : ∃ B ∈ C, 0 < lost C i B := by
    by_contra! bad
    have := sum_nonpos bad
    omega
  have lb := single_le_sum (f:=lost C i) (fun A _ => lost_pos C i A) hb
  have an (A) (ha : A ∈ C) (hne : A ≠ B) : #(A ∩ N) = 1 := by
    have t := sum_le_sum_of_subset_of_nonneg (s:={A,B}) (t:=C) (f:=lost C i)
      (insert_subset ha (singleton_subset_iff.mpr hb)) (fun X _ _ => lost_pos C i X)
    rw [sum_pair hne] at t
    have := lost_eq h hi ha
    have := lost_pos C i A
    unfold N; omega
  have bn : #(N ∩ B) = 2 := by
    rw [inter_comm]; have := lost_eq h hi hb; unfold N; omega
  let S := N \ B
  have sc : #S = 5 := by have := card_sdiff_add_card_inter N B; unfold S; omega
  have sub (j) (hj : j ∈ N) : S ⊆ extra C j := by
    intro x hx
    by_cases eq : x = j
    · subst x; exact self_extra j
    refine mem_filter.mpr ⟨mem_univ _,Or.inr ((pair_iff _ _).mpr ?_)⟩
    intro A ha ja xa
    have t := an A ha (by rintro rfl; exact (mem_sdiff.mp hx).2 xa)
    exact eq (card_le_one_iff.mp t.le (mem_inter.mpr ⟨xa,(mem_sdiff.mp hx).1⟩) (mem_inter.mpr ⟨ja,hj⟩))
  have lsj (j) (hj : j ∈ S) (dj : defect C j = 1) : lost C j B = 1 := by
    obtain ⟨jn,jb⟩ := mem_sdiff.mp hj
    have all : N ⊆ extra C j := by
      intro x hx
      by_cases eq : x = j
      · subst x; exact self_extra j
      refine mem_filter.mpr ⟨mem_univ _,Or.inr ((pair_iff _ _).mpr ?_)⟩
      intro A ha ja xa
      have t := an A ha (by rintro rfl; exact jb ja)
      exact eq (card_le_one_iff.mp t.le (mem_inter.mpr ⟨xa,hx⟩) (mem_inter.mpr ⟨ja,jn⟩))
    have eq : N = extra C j := eq_of_subset_of_card_le all (by
      have := extra_size hn h j; unfold defect at dj; omega)
    have t := lost_eq h dj hb
    rw [← eq,inter_comm] at t; omega
  have sl : ∑ j ∈ S, lost C j B ≤ miss C B := by
    rw [lost_recount,miss,count]
    apply sum_le_sum
    intro A ha
    rw [inter_comm B A]
    split
    · next eq =>
        have suba : S ∩ A ⊆ N ∩ A := fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩
        have e := card_le_card suba
        rw [inter_comm N A, an A ha (by rintro rfl; simp [h.w _ hb] at eq)] at e; omega
    · exact le_rfl
  have so : o ∈ S := mem_sdiff.mpr ⟨spare o ho i,ho B hb⟩
  have lower (j) (hj : j ∈ S) : (2 + if j = o then 5 else 0 : ℤ) ≤ defect C j + lost C j B := by
    have := lost_pos C j B
    by_cases eq : j = o
    · subst j; rw [empty_deg o ho]; simp; omega
    rw [ite_eq_right eq]
    have := ge_one hn h o ho j
    by_cases dj : defect C j = 1
    · rw [lsj j hj dj]; omega
    omega
  have t := sum_le_sum lower
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sc,sum_ite_eq',ite_eq_left so,sum_add_distrib] at t
  have d : ∑ j ∈ S, defect C j + ∑ j ∈ N ∩ B, defect C j = 15 := by
    rw [← sum_union (show Disjoint S (N ∩ B) by unfold S; simp [disjoint_left]; tauto),show S ∪ (N ∩ B) = N by ext; simp [S],nd]
  have := miss_bound h hb
  obtain ⟨j,hj,dj⟩ : ∃ j ∈ N ∩ B, defect C j = 1 := by
    by_contra! bad
    have le := sum_le_sum (s:=N ∩ B) (f:=fun _ => (2 : ℤ)) (g:=defect C)
      (fun x hx => by have := bad x hx; have := ge_one hn h o ho x; omega)
    rw [sum_const,nsmul_eq_mul,bn] at le; omega
  obtain ⟨jn,jb⟩ := mem_inter.mp hj
  have left := sub j jn
  have more (x) : 0 ≤ defect C x - 1 := by have := ge_one hn h o ho x; omega
  have q := sum_le_sum_of_subset_of_nonneg (f:=fun x => defect C x - 1) left (fun x _ _ => more x)
  rw [sum_sub_distrib,sum_const,sc,sum_sub_distrib,sum_const] at q
  have eq := risk_eq hn h j
  rw [dj,hc] at eq
  have := risk_ge j hb jb
  have := extra_size hn h j
  unfold defect at dj
  simp only [nsmul_eq_mul] at q
  omega

end ExtendPlane
end

section
-- Fresh42

namespace ExtendPlane
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}

def fresh (C : Finset (Finset α)) := {i ∈ (univ : Finset α) | defect C i = 1 ∧ risk C i = 0}.image (extra C)

def paid (C : Finset (Finset α)) (o i : α) : ℤ := 2 - defect C i + if i = o then 5 else 0

def unpaid (C : Finset (Finset α)) (i : α) : ℤ := if defect C i = 1 ∧ deg (fresh C) i = 0 then 1 else 0

lemma fresh_info (hn : Fintype.card α = 43) (h : Pack C) {A} (ha : A ∈ fresh C) :
    #A = 7 ∧ ∀ B ∈ C, #(B ∩ A) = 1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hd,hr⟩ := (mem_filter.mp hi).2
  refine ⟨?_,fun B hb => meets h i hd hr hb⟩
  have := extra_size hn h i
  unfold defect at hd; omega

lemma fresh_o (o : α) (ho : ∀ A ∈ C, o ∉ A) {A} (ha : A ∈ fresh C) : o ∈ A := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact spare o ho i

lemma fresh_pair (hn : Fintype.card α = 43) (h : Pack C)
    {A B} (ha : A ∈ fresh C) (hb : B ∈ fresh C) (hne : A ≠ B) : #(A ∩ B) ≤ 1 := by
  obtain ⟨w,m⟩ := fresh_info hn h ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨hd,hr⟩ := (mem_filter.mp hi).2
  have d : deg C i = 6 := by unfold defect at hd; omega
  have t := cover_sum h i A
  have e (X) (hx : X ∈ link C i) : (#(A ∩ X) : ℤ) = 1 := by
    rw [inter_comm,m _ (mem_filter.mp hx).1]; simp
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,show (#(link C i) : ℤ) = deg C i from rfl,w,d] at t
  split at t
  · have : A = A ∩ extra C i := eq_of_subset_of_card_le inter_subset_left (by omega) |>.symm
    have s := extra_size hn h i
    exact (hne (eq_of_subset_of_card_le (this ▸ inter_subset_right) (by omega))).elim
  omega

lemma fresh_unique (hn : Fintype.card α = 43) (h : Pack C) (o : α) (ho : ∀ A ∈ C, o ∉ A)
    {i} (hi : i ≠ o) : deg (fresh C) i ≤ 1 := by
  have : #{B ∈ fresh C | i ∈ B} ≤ 1 := by
    apply card_le_one_iff.mpr
    intro A B ha hb
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    obtain ⟨hb,ib⟩ := mem_filter.mp hb
    by_contra hne
    exact hi (card_le_one_iff.mp (fresh_pair hn h ha hb hne) (mem_inter.mpr ⟨ia,ib⟩)
      (mem_inter.mpr ⟨fresh_o o ho ha,fresh_o o ho hb⟩))
  unfold deg; omega

lemma fresh_count (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33) : #(fresh C) ≤ 4 := by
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
  by_contra! bad
  obtain ⟨F,sub,fc⟩ := exists_subset_card_eq (show 38 ≤ #(C ∪ fresh C) by rw [card_union_of_disjoint dis]; omega)
  exact start hn ⟨fun A ha => pack.w A (sub ha),fun A ha B hb => pack.p A (sub ha) B (sub hb)⟩ fc

lemma paid_sum (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33) (o : α) (ho : ∀ A ∈ C, o ∉ A) :
    ∑ i, paid C o i * deg (fresh C) i = 3 * #(fresh C) := by
  rw [degrees]
  have t (A) (ha : A ∈ fresh C) : ∑ i ∈ A, paid C o i = 3 := by
    have os := fresh_o o ho ha
    have w := (fresh_info hn h ha).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hd,hr⟩ := (mem_filter.mp hi).2
    have e := risk_eq hn h i
    rw [hd,hc,hr] at e
    unfold defect at hd
    unfold paid
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,w,sum_ite_eq',ite_eq_left os]
    omega
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul,mul_comm]

lemma unpaid_sum (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33) (o : α) (ho : ∀ A ∈ C, o ∉ A) :
    21 ≤ 3 * (#(fresh C) : ℤ) + ∑ i, unpaid C i := by
  have t (i : α) (_ : i ∈ (univ : Finset α)) : paid C o i ≤ paid C o i * deg (fresh C) i + unpaid C i := by
    have : 0 ≤ deg (fresh C) i := by unfold deg; positivity
    by_cases eq : i = o
    · subst i; simp [paid,unpaid,empty_deg o ho]
    have := fresh_unique hn h o ho eq
    have := ge_one hn h o ho i
    unfold unpaid paid
    rw [ite_eq_right eq]
    rcases show deg (fresh C) i = 0 ∨ deg (fresh C) i = 1 by omega with e|e <;> rw [e] <;> split <;> omega
  have s := sum_le_sum t
  rw [sum_add_distrib,paid_sum hn h hc o ho] at s
  unfold paid at s
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hn,total hn h,hc,sum_ite_eq',ite_eq_left (mem_univ _)] at s
  omega

lemma unpaid_risk (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) (he : energy C ≤ 6) (i : α) :
    2 * unpaid C i ≤ unpaid C i * risk C i := by
  unfold unpaid
  split
  · next hyp =>
      have pos : 0 ≤ risk C i := by unfold risk miss; apply sum_nonneg; intros; split <;> positivity
      have nz : risk C i ≠ 0 := by
        intro z
        have m : extra C i ∈ fresh C := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hyp.1,z⟩,rfl⟩
        have := card_pos.mpr (show {X ∈ fresh C | i ∈ X}.Nonempty from ⟨extra C i,mem_filter.mpr ⟨m,self_extra i⟩⟩)
        unfold deg at hyp; omega
      have ne : risk C i ≠ 1 := no_unit hn h hc o ho he hyp.1
      simp only [mul_one, one_mul]; omega
  simp

end ExtendPlane
end

section
-- Energy42

namespace ExtendPlane
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}

def surplus (C : Finset (Finset α)) (o i : α) : ℤ := if i = o then 0 else max 0 (defect C i - 2)
def mass (C : Finset (Finset α)) (o : α) := ∑ i, surplus C o i

omit [Fintype α] in
lemma surplus_pos (o i : α) : 0 ≤ surplus C o i := by unfold surplus; split <;> omega

lemma mass_bound (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) : 2 * mass C o + energy C ≤ 6 := by
  have t (i : α) (_ : i ∈ (univ : Finset α)) :
      2 * surplus C o i + (if i = o then 30 else 0) ≤ defect C i * (defect C i - 2) - defect C i + 2 := by
    by_cases he : i = o
    · subst i; simp [surplus, empty_deg o ho]
    have hd := ge_one hn h o ho i
    simp only [surplus,ite_eq_right he]
    rcases show defect C i = 1 ∨ defect C i = 2 ∨ 3 ≤ defect C i by omega with e|e|e
    · norm_num [e]
    · norm_num [e]
    rw [max_eq_right (by omega)]
    nlinarith
  have s := sum_le_sum t
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ o),sum_add_distrib,sum_sub_distrib,
    total hn h,hc,sum_const,nsmul_eq_mul,card_univ,hn] at s
  have m := moments hn h
  rw [hc] at m
  unfold mass energy; omega

lemma weighted_unpaid (h : Pack C) (hc : #C = 33) (o : α) (ho : ∀ A ∈ C, o ∉ A)
    {A} (ha : A ∈ C) : (∑ i ∈ A, unpaid C i) + miss C A ≤ 4 + mass C o := by
  have t (i) (hi : i ∈ A) : unpaid C i ≤ 2 - defect C i + surplus C o i := by
    have e : i ≠ o := fun eq => ho A ha (eq ▸ hi)
    simp only [surplus,ite_eq_right e,unpaid]; split <;> omega
  have s := sum_le_sum t
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,h.w A ha,line h ha,hc] at s
  have r : ∑ i ∈ A, surplus C o i ≤ mass C o := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => surplus_pos o i)
  omega

omit [Fintype α] in
lemma miss_pos (A : Finset α) : 0 ≤ miss C A := by unfold miss; positivity

def e2 (C : Finset (Finset α)) := ∑ A ∈ C, miss C A * miss C A

lemma energy_bound (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) :
    energy C = 6 ∧ e2 C = 6 ∧ #(fresh C) = 4 ∧ ∑ i, unpaid C i = 9 := by
  have a : 0 ≤ mass C o := sum_nonneg fun i _ => surplus_pos o i
  have b := mass_bound hn h hc o ho
  have c := unpaid_sum hn h hc o ho
  have d := fresh_count hn h hc
  have e : energy C ≤ e2 C := by
    apply sum_le_sum
    intro A _
    rcases show miss C A ≤ 0 ∨ 1 ≤ miss C A by omega with e|e <;> nlinarith
  have f := sum_le_sum (s:=univ) (fun i _ => unpaid_risk hn h hc o ho (by omega) i)
  unfold risk at f
  rw [← mul_sum,incidence] at f
  have g := sum_le_sum (s:=C) (fun A ha =>
    mul_le_mul_of_nonneg_right (weighted_unpaid h hc o ho ha) (miss_pos (C:=C) A))
  simp_rw [add_mul (∑ i ∈ _, unpaid C i)] at g
  rw [sum_add_distrib,← mul_sum] at g
  change _ + e2 C ≤ (4 + mass C o) * energy C at g
  have h1 : 18 ≤ (3 + mass C o) * energy C := by linarith
  have h2 := mul_le_mul_of_nonneg_left b (show 0 ≤ 3 + mass C o by omega)
  have h3 : mass C o = 0 := by nlinarith
  rw [h3] at h1 g
  omega

end ExtendPlane
end

section
-- Base31

namespace Cap31
open ExtendPlane Finset
abbrev Pt := Fin 43
abbrev Line := Finset Pt
structure State where
  C : Finset Line
  o : Pt
  ho : ∀ A ∈ C, o ∉ A
  pack : Pack C
  size : #C = 31

namespace State
variable (P : State)

def H : Line := {i ∈ (univ : Finset Pt) | defect P.C i = 1}
def grp (i : Pt) : Line := extra P.C i ∩ P.H
def groups := P.H.image P.grp
def g : ℤ := #P.groups
def n (A : Line) : ℤ := #(A ∩ P.H)
def clean : Finset Line := {G ∈ P.groups | ∀ i ∈ G, risk P.C i = 0}
def sp : ℤ := mass P.C P.o
def R : ℤ := ∑ i ∈ P.H, risk P.C i

theorem hn : Fintype.card Pt = 43 := by simp [Pt]
theorem hd (i : Pt) : i ∈ P.H ↔ defect P.C i = 1 := by simp [H]
theorem degH {i : Pt} (hi : i ∈ P.H) : deg P.C i = 6 := by
  rw [P.hd] at hi; unfold defect at hi; omega
theorem ge (i : Pt) : 1 ≤ defect P.C i := ge_one hn P.pack P.o P.ho i
theorem od : defect P.C P.o = 7 := empty_deg P.o P.ho
theorem onH : P.o ∉ P.H := by rw [P.hd,P.od]; decide
theorem oX (i : Pt) : P.o ∈ extra P.C i := spare P.o P.ho i
theorem X7 {i : Pt} (hi : i ∈ P.H) : #(extra P.C i) = 7 := by
  have := extra_size hn P.pack i; rw [P.degH hi] at this; omega
theorem Xsum {i : Pt} (hi : i ∈ P.H) :
    ∑ j ∈ extra P.C i, defect P.C j + risk P.C i = 18 := by
  have := risk_eq hn P.pack i
  rw [P.size,P.degH hi,(P.hd i).mp hi] at this; omega
theorem self {i : Pt} (hi : i ∈ P.H) : i ∈ P.grp i := mem_inter.mpr ⟨self_extra i,hi⟩
theorem gm {i : Pt} (hi : i ∈ P.H) : P.grp i ∈ P.groups := mem_image_of_mem _ hi
theorem nlow {A : Line} (ha : A ∈ P.C) : 2 ≤ P.n A + miss P.C A := by
  have s (i) (_ : i ∈ A) : 2 ≤ defect P.C i + if i ∈ P.H then (1:ℤ) else 0 := by
    simp only [P.hd]; have := P.ge i; split <;> omega
  have t := sum_le_sum s
  rw [sum_const,nsmul_eq_mul,P.pack.w _ ha,sum_add_distrib,line P.pack ha,P.size,← count,filter_mem_eq_inter] at t
  unfold n; omega
end State
end Cap31

end

section
-- Pair31

namespace Cap31.State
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
end Cap31.State

end

section
-- Tot31

namespace Cap31.State
open ExtendPlane Finset
variable (P : State)
lemma dsum {S : Line} (h : P.o ∈ S) : (#(S ∩ P.H) : ℤ) = 2*#S + 5 + (∑ i ∈ S, surplus P.C P.o i) - ∑ i ∈ S, defect P.C i := by
  have t (i : Pt) (_ : i ∈ S) : (if i ∈ P.H then (1:ℤ) else 0) =
      2 + (if i = P.o then 5 else 0) + surplus P.C P.o i - defect P.C i := by
    by_cases hi : i = P.o
    · subst i; simp [P.onH, surplus, P.od]
    have := P.ge i
    simp only [surplus, ite_eq_right hi, P.hd]; split <;> omega
  have u := sum_congr rfl t
  rw [← count,filter_mem_eq_inter,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,
      nsmul_eq_mul,sum_ite_eq',ite_eq_left h] at u
  omega

theorem highs : (#P.H : ℤ) = 7 + P.sp := by
  have h := P.dsum (mem_univ P.o)
  rw [univ_inter,card_univ,hn,total hn P.pack,P.size] at h
  unfold sp mass; omega

theorem riskGrp {i : Pt} (hi : i ∈ P.H) : (#(P.grp i) : ℤ) = 1 + risk P.C i + ∑ x ∈ extra P.C i, surplus P.C P.o x := by
  have h := P.dsum (P.oX i)
  rw [P.X7 hi] at h
  have u := P.Xsum hi
  unfold grp; omega

end Cap31.State

end

section
-- Diff31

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

end

section
-- Base41

namespace P41
open Finset

/-- Four groups of six 6-subsets, orthogonal between groups. -/
structure TD where
  S : Fin 4 → Fin 6 → Finset (Fin 41)
  size : ∀ a i, (S a i).card = 6
  same : ∀ a i j, i ≠ j → (S a i ∩ S a j).card = 0
  diff : ∀ a b i j, a ≠ b → (S a i ∩ S b j).card = 1

end P41

end

section
-- TDPerm41

open Finset
namespace P41.TD
variable (D : TD)

lemma idx {a i j z} (hi : z ∈ D.S a i) (hj : z ∈ D.S a j) : i = j := by
  by_contra h
  exact (card_pos.mpr ⟨z, mem_inter.mpr ⟨hi,hj⟩⟩).ne' (D.same a i j h)

lemma unique {a b i j z w} (hab : a ≠ b) (hi : z ∈ D.S a i) (hj : z ∈ D.S b j)
    (hi' : w ∈ D.S a i) (hj' : w ∈ D.S b j) : z = w :=
  card_le_one.mp (D.diff a b i j hab).le _ (mem_inter.mpr ⟨hi,hj⟩) _ (mem_inter.mpr ⟨hi',hj'⟩)

lemma in_all {z a i} (hi : z ∈ D.S a i) (b) (hab : a ≠ b) : ∃ j, z ∈ D.S b j := by
  let F := fun j => D.S a i ∩ D.S b j
  have hd : (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint F := by
    intro j _ k _ h
    apply disjoint_left.mpr
    intro w hj hk
    exact h (D.idx (mem_inter.mp hj).2 (mem_inter.mp hk).2)
  have he : univ.biUnion F = D.S a i := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hw
      exact (mem_inter.mp hj).1
    rw [card_biUnion hd,D.size]
    simp [F,fun j => D.diff a b i j hab]
  rw [← he] at hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact ⟨j,(mem_inter.mp hj).2⟩

lemma family (a : Fin 4) (ha : a ≠ 0) (hb : a ≠ 1) :
    ∃ f : Fin 6 → Equiv.Perm (Fin 6), ∃ Z : Fin 6 → Fin 6 → Fin 41,
    (∀ i x, Z i x ∈ D.S a i ∧ Z i x ∈ D.S 0 x ∧ Z i x ∈ D.S 1 (f i x)) ∧
    ∀ i j, i ≠ j → ∀ x, f i x ≠ f j x := by
  have ex (i x) : ∃ z j, z ∈ D.S a i ∧ z ∈ D.S 0 x ∧ z ∈ D.S 1 j := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D.S a i ∩ D.S 0 x).card by rw [D.diff _ _ _ _ ha]; decide)
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    obtain ⟨j,hj⟩ := D.in_all h1 1 hb
    exact ⟨z,j,h1,h2,hj⟩
  choose Z f hf using ex
  have inj (i) : Function.Injective (f i) := by
    intro x y h
    have hm := (hf i x).2.2
    rw [h] at hm
    have eq := D.unique hb (hf i x).1 hm (hf i y).1 (hf i y).2.2
    exact D.idx (eq ▸ (hf i x).2.1 : Z i y ∈ D.S 0 x) (hf i y).2.1
  refine ⟨fun i => Equiv.ofBijective (f i) ((Fintype.bijective_iff_injective_and_card ..).mpr ⟨inj i, rfl⟩), Z, hf, ?_⟩
  intro i j hij x h
  change f i x = f j x at h
  have hm := (hf i x).2.2
  rw [h] at hm
  have eq := D.unique (show (0 : Fin 4) ≠ 1 by decide) (hf i x).2.1 hm (hf j x).2.1 (hf j x).2.2
  exact hij (D.idx (eq ▸ (hf i x).1 : Z j x ∈ D.S a i) (hf j x).1)

include D in
theorem noTD (h : ∀ (f g : Fin 6 → Equiv.Perm (Fin 6)),
    (∀ i j, i ≠ j → ∀ x, f i x ≠ f j x) → (∀ i j, i ≠ j → ∀ x, g i x ≠ g j x) →
    (∀ i j x y, f i x = g j x → f i y = g j y → x = y) → False) : False := by
  obtain ⟨f,X,hX,hf⟩ := D.family 2 (by decide) (by decide)
  obtain ⟨g,Y,hY,hg⟩ := D.family 3 (by decide) (by decide)
  apply h f g hf hg
  intro i j x y hx hy
  have eq (u) (hu : f i u = g j u) : X i u = Y j u := by
    have hm := (hX i u).2.2
    rw [hu] at hm
    exact D.unique (show (0 : Fin 4) ≠ 1 by decide) (hX i u).2.1 hm (hY j u).2.1 (hY j u).2.2
  have e := D.unique (show (2 : Fin 4) ≠ 3 by decide) (hX i x).1
    (show X i x ∈ D.S 3 j by rw [eq x hx]; exact (hY j x).1) (hX i y).1
    (show X i y ∈ D.S 3 j by rw [eq y hy]; exact (hY j y).1)
  exact D.idx (e ▸ (hX i x).2.1 : X i y ∈ D.S 0 x) (hX i y).2.1
end P41.TD

end

section
-- Search33

namespace P33.C
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev V := Fin 6
abbrev E := V × V
def pos (e : E) := 6*e.1.val + e.2.val
def mask : List E → ℕ
  | [] => 0
  | e :: es => 2^pos e ||| mask es

def reps := (List.finRange 6).permutations'.map ((List.finRange 6).zip ·)
def swaps := (List.finRange 6).flatMap fun i => ((List.finRange 6).filter (· < i)).map fun j => (i,j)
def ren (p : E) (v : V) := if p.1 = v then p.2 else if p.2 = v then p.1 else v
def minimal (L : List E) := swaps.all fun p => mask L ≤ mask (L.map (Prod.map (ren p) (ren p)))
def ders := reps.filter fun L => L.all fun e => e.1 != e.2
def red (q : E × E) (v : V) := ren q.1 (ren q.2 v)
def minimal2 (L : List E) := (swaps.product swaps).all fun q => mask L ≤ mask (L.map (Prod.map (red q) (red q)))
def first := ((ders.filter minimal).filter minimal2).map mask
def fits (x y : ℕ) : Bool := let z := x &&& y; z &&& (z-1) == 0
def pool (x : ℕ) := (ders.map mask).filter fun y => (x &&& y != 0) && fits x y
def edges (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => (if fits x y then 1 else 0) ||| (edges x ys <<< 1)
def G (P : List ℕ) := (P.map fun x => edges x P)

def remove (m i : ℕ) := m ^^^ (m &&& (2^i))
def cut (m a : ℕ) := m ^^^ (m &&& a)
-- k colors left, t options for current color, s uncolored
-- m full set, n clique goal
def pick (m : ℕ) :=
  let a := if m >>> 64 == 0 then 0 else 64
  let b := if m >>> (a+32) == 0 then a else a+32
  let c := if m >>> (b+16) == 0 then b else b+16
  let d := if m >>> (c+8) == 0 then c else c+8
  let e := if m >>> (d+4) == 0 then d else d+4
  let f := if m >>> (e+2) == 0 then e else e+2
  if m >>> (f+1) == 0 then f else f+1

def fail (A : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, n, m, k, s, t =>
    if s == 0 then true else if t != 0 then
      let i := pick t
      fail A f n m k (cut s (t &&& 2^i)) (cut (remove t i) (A.getD i 0))
    else if k != 0 then fail A f n m (k-1) s s
    else if n ≤ 1 then false else
      let i := pick s
      let r := remove m i &&& A.getD i 0
      fail A f n (remove m i) 0 (remove s i) 0 && fail A f (n-1) r (n-2) r 0

def check (P : List ℕ) := let m := 2^P.length-1; fail (G P) 400 12 m 11 m 0
open Finset

theorem cut_bit (m a j : ℕ) : (cut m a).testBit j = true ↔ m.testBit j = true ∧ a.testBit j = false := by
  rw [cut,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp

theorem remove_bit (m i j : ℕ) : (remove m i).testBit j = true ↔ m.testBit j = true ∧ i ≠ j := by
  simp [remove,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp [Nat.testBit_two_pow]

def part (X : Finset ℕ) (s : ℕ) := X.filter fun j => s.testBit j = true

theorem part_all {X : Finset ℕ} {s : ℕ} (h : ∀ j ∈ X, s.testBit j = true) : part X s = X :=
  filter_true_of_mem h

theorem part_remove {X : Finset ℕ} {s i : ℕ} (h : i ∉ X) : part X (remove s i) = part X s := by
  ext j; simp only [part,mem_filter,remove_bit]; grind

theorem sound (A : List ℕ) (f n m k s t : ℕ) (X : Finset ℕ)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (A.getD i 0).testBit j = true)
    (xm : ∀ j ∈ X, m.testBit j = true) (sz : n ≤ X.card)
    (ct : k < (part X s).card)
    (co : k+1 < (part X s).card ∨ ∀ j ∈ X, t.testBit j = false)
    (h : fail A f n m k s t = true) : False := by
  induction f generalizing n m k s t X with
  | zero => simp [fail] at h
  | succ f ih =>
    have ns : s ≠ 0 := by rintro rfl; simp [part] at ct
    rw [fail,ite_eq_right (by simpa)] at h
    by_cases nt : t ≠ 0
    · rw [ite_eq_left (by simpa)] at h
      let i := pick t
      let s' := cut s (t &&& 2^i)
      let t' := cut (remove t i) (A.getD i 0)
      have sub : (part X s).erase i ⊆ part X s' := by
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        obtain ⟨hj,hb⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,(cut_bit ..).mpr ⟨hb,by simp [Nat.testBit_and,hne.symm]⟩⟩
      by_cases hi : i ∈ X ∧ t.testBit i = true
      · have cc := co.resolve_right (by intro h; simpa [hi.2] using h i hi.1)
        have hh := card_le_card sub
        rw [card_erase_eq_ite] at hh
        refine ih n m k s' t' X cl xm sz (by split at hh <;> omega) (.inr ?_) h
        intro j hj
        by_cases he : i = j
        · simp [t',cut_bit,←Bool.not_eq_true,remove_bit,he]
        simp [t',←Bool.not_eq_true,cut_bit]; exact fun _ => cl i hi.1 j hj he
      · have hh : part X s' = part X s := by
          ext j
          simp only [part,s',mem_filter,cut_bit,Nat.testBit_and,Nat.testBit_two_pow]
          by_cases he : i = j
          · subst j; by_cases hx : i ∈ X <;> simp_all only [false_and,not_false_eq_true,decide_true, Bool.and_true, and_true, true_and, Bool.not_eq_true]
          simp [he]
        refine ih n m k s' t' X cl xm sz (hh.symm ▸ ct) ?_ h
        rw [hh]; refine co.imp_right fun hh j hj => ?_
        simp [t',←Bool.not_eq_true,cut_bit,remove_bit,hh j hj]
    · have ht := not_ne_iff.mp nt; subst t
      rw [ite_eq_right (by simp)] at h
      by_cases nk : k ≠ 0
      · rw [ite_eq_left (by simpa)] at h
        exact ih n m (k-1) s s X cl xm sz (by omega) (.inl (by omega)) h
      have hk := not_ne_iff.mp nk; subst k
      rw [ite_eq_right (by simp)] at h
      split at h
      · simp at h
      rename_i hn
      let i := pick s
      let r := remove m i &&& A.getD i 0
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      by_cases hi : i ∈ X
      · have inr : ∀ j ∈ X.erase i, r.testBit j = true := by
          intro j hj
          obtain ⟨he,hj⟩ := mem_erase.mp hj
          simp [r,Nat.testBit_and,remove_bit,he.symm,xm j hj]; exact cl i hi j hj he.symm
        have zz := card_erase_of_mem hi
        refine ih (n-1) r (n-2) r 0 (X.erase i) ?_ inr (by omega) ?_ (.inr (by simp)) h₂
        · exact fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
        rw [part_all inr]; omega
      · refine ih n (remove m i) 0 (remove s i) 0 X cl ?_ sz ?_ (.inr (by simp)) h₁
        · intro j hj; rw [remove_bit]; exact ⟨xm j hj,by grind⟩
        rw [part_remove hi]; exact ct

theorem edge (x : ℕ) (P : List ℕ) (j : ℕ) (hj : j < P.length) :
    (edges x P).testBit j = fits x P[j] := by
  induction P generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    cases j with
    | zero => cases he : fits x y <;> simp [edges,he]
    | succ j =>
      have hj' : j < ys.length := by simpa using hj
      rw [edges,Nat.testBit_or,Nat.testBit_shiftLeft]
      cases he : fits x y <;> simp [ih j hj',Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem adj (P : List ℕ) (i j : ℕ) (hi : i < P.length) (hj : j < P.length) :
    ((G P).getD i 0).testBit j = fits P[i] P[j] := by
  simp [G,List.getElem?_eq_getElem hi,edge _ _ j hj]

abbrev Perm := Equiv.Perm V

def graph (x : Perm) : List E := (List.finRange 6).zip ((List.finRange 6).map x)

theorem graph_mem (x : Perm) (e : E) : e ∈ graph x ↔ x e.1 = e.2 := by
  have h := List.zip_map' (f := id) (g := x) (l := List.finRange 6)
  rw [List.map_id] at h
  rcases e with ⟨a,b⟩
  simp [graph,h]

theorem in_ders {x : Perm} (h : ∀ i, x i ≠ i) : graph x ∈ ders := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨_,List.mem_permutations'.mpr ?_,rfl⟩,List.all_eq_true.mpr ?_⟩
  · rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map x.injective) (List.nodup_finRange _)]
    intro i; simp [x.surjective i]
  · intro e he
    have := graph_mem x e |>.mp he
    simp [←this,(h e.1).symm]

def relabel (p : Perm) (x : Perm) : Perm := p.symm.trans (x.trans p)

theorem trans_mem (p x : Perm) :
    ((graph x).map (Prod.map p p)).toFinset = (graph (relabel p x)).toFinset := by
  ext ⟨a,b⟩
  simp [graph_mem,relabel]
  constructor
  · rintro ⟨i,he,hh⟩; rw [←he,p.symm_apply_apply,hh]
  exact fun he => ⟨_,p.apply_symm_apply a,he⟩

theorem pos_inj : Function.Injective pos := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [pos] at h
  exact Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))

theorem mask_spec (L : List E) (i : ℕ) :
    (mask L).testBit i = true ↔ ∃ e ∈ L.toFinset, pos e = i := by
  induction L with
  | nil => simp [mask]
  | cons e L ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [Nat.testBit_two_pow,or_and_right,exists_or]

theorem mask_ext {L M : List E} (h : L.toFinset = M.toFinset) : mask L = mask M := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff,mask_spec,mask_spec,h]

def code (x : Perm) := mask (graph x)

theorem code_spec (x : Perm) (i : ℕ) :
    (code x).testBit i = true ↔ ∃ a : V, pos (a,x a) = i := by
  rw [code,mask_spec]
  simp [Prod.exists,graph_mem]

theorem code_inj : Function.Injective code := by
  intro x y h
  ext a
  obtain ⟨b,e⟩ := (code_spec y (pos (a,x a))).mp (h ▸ (code_spec x _).mpr ⟨a,rfl⟩)
  obtain ⟨rfl,he⟩ := Prod.mk.inj (pos_inj e)
  exact congrArg Fin.val he.symm

theorem code_fits {x y : Perm} (h : ∀ a b, x a = y a → x b = y b → a = b) :
    fits (code x) (code y) = true ∧ (code x &&& code y = 0 → ∀ a, x a ≠ y a) := by
  have inter (i : ℕ) : (code x &&& code y).testBit i = true ↔ ∃ a, x a = y a ∧ pos (a,x a) = i := by
    rw [Nat.testBit_and,Bool.and_eq_true,code_spec,code_spec]
    constructor
    · rintro ⟨⟨a,rfl⟩,b,he⟩
      obtain ⟨rfl,hb⟩ := Prod.mk.inj (pos_inj he)
      exact ⟨_,hb.symm,rfl⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨⟨a,rfl⟩,a,by rw [ha]⟩
  refine ⟨?_,fun he a ha => ?_⟩
  · by_cases hx : ∃ a, x a = y a
    · obtain ⟨a,ha⟩ := hx
      have hh : code x &&& code y = 2^(pos (a,x a)) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Bool.eq_iff_iff,inter,Nat.testBit_two_pow,decide_eq_true_eq]
        constructor
        · rintro ⟨b,hb,rfl⟩; rw [h a b ha hb]
        exact fun eq => ⟨a,ha,eq⟩
      simp [fits,hh]
    have hh : code x &&& code y = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Bool.eq_iff_iff,inter]; push Not at hx; simp [hx]
    simp [fits,hh]
  have := (inter _).mpr ⟨a,ha,rfl⟩
  simp [he] at this

theorem relabel_apply (p x : Perm) (a : V) : relabel p x a = p (x (p.symm a)) := rfl

theorem relabel_der (p x : Perm) (h : ∀ a, x a ≠ a) : ∀ a, relabel p x a ≠ a := by
  intro a he
  exact h _ (p.apply_eq_iff_eq.mp (he.trans (p.apply_symm_apply a).symm))

theorem ren_swap (q : E) : ren q = Equiv.swap q.1 q.2 := by
  funext a; simp [ren,Equiv.swap_apply_def,eq_comm]

theorem norm (x : Perm) (h : ∀ a, x a ≠ a) : ∃ p : Perm, code (relabel p x) ∈ first := by
  classical
  let Q (n : ℕ) := ∃ p : Perm, code (relabel p x) = n
  have ex : ∃ n, Q n := ⟨_,1,rfl⟩
  obtain ⟨p,hp⟩ := Nat.find_spec ex
  have small (g : Perm) : mask (graph (relabel p x)) ≤
      mask ((graph (relabel p x)).map (Prod.map g g)) := by
    rw [mask_ext (trans_mem g (relabel p x))]
    change code (relabel p x) ≤ code (relabel g (relabel p x))
    rw [hp]
    exact Nat.find_min' ex ⟨p.trans g,rfl⟩
  refine ⟨p,List.mem_map.mpr ⟨graph (relabel p x),List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨in_ders (relabel_der p x h),?_⟩,?_⟩,rfl⟩⟩
  · apply List.all_eq_true.mpr
    intro q _; simp only [decide_eq_true_eq,ren_swap]; exact small _
  · apply List.all_eq_true.mpr
    intro q _; simp only [decide_eq_true_eq]
    have he : red q = ((Equiv.swap q.2.1 q.2.2).trans (Equiv.swap q.1.1 q.1.2)) := by
      funext a; simp [red,ren_swap]
    rw [he]; exact small _

theorem ban (P : List ℕ) (hc : check P = true) (f : Fin 15 → Perm)
    (ha : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y)
    (S : Finset (Fin 15)) (hs : 12 ≤ S.card) (hin : ∀ i ∈ S, code (f i) ∈ P) : False := by
  have idx : ∀ i, ∃ j : ℕ, i ∈ S → ∃ hj : j < P.length, P[j] = code (f i) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hin i hi)
      exact ⟨j, fun _ => ⟨hj,he⟩⟩
    exact ⟨0,fun hh => (hi hh).elim⟩
  choose g hg using idx
  have gi : Set.InjOn g S := by
    intro i hi j hj e
    by_contra hn
    obtain ⟨a,ha'⟩ := hg i hi
    obtain ⟨b,hb'⟩ := hg j hj
    have he : f i = f j := code_inj (by rw [←ha',←hb']; simp only [e])
    have := ha i j hn 0 1 (by rw [he]) (by rw [he])
    exact absurd this (by decide)
  let X := S.image g
  let m := 2^P.length-1
  have hz : 12 ≤ X.card := by rw [show X = S.image g from rfl,card_image_of_injOn gi]; exact hs
  have hm : ∀ i ∈ X, m.testBit i = true := by
    intro i hi; obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    simpa [m,Nat.testBit_two_pow_sub_one] using (hg i hiS).choose
  refine sound (G P) 400 12 m 11 m 0 X ?_ hm hz ?_ (.inr (by simp)) hc
  · intro i hi j hj hn
    obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hjS,rfl⟩ := mem_image.mp hj
    obtain ⟨a,ha'⟩ := hg i hiS
    obtain ⟨b,hb'⟩ := hg j hjS
    rw [adj _ _ _ a b,ha',hb']
    exact (code_fits (ha i j (fun e => hn (congrArg _ e)))).1
  rw [part_all hm]; omega

theorem finish (hh : ∀ x ∈ first, check (pool x) = true)
    (f : Fin 15 → Equiv.Perm (Fin 6)) (hn : ∀ i x, f i x ≠ x)
    (ha : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y)
    (hg : ∀ i, (Finset.univ.filter (fun j => ∀ x, f i x ≠ f j x)).card ≤ 2) : False := by
  obtain ⟨p,hp⟩ := norm (f 0) (hn 0)
  let g := fun i => relabel p (f i)
  have hga : ∀ i j, i ≠ j → ∀ x y, g i x = g j x → g i y = g j y → x = y := by
    intro i j he x y hx hy
    apply p.symm.injective
    exact ha i j he _ _ (p.injective hx) (p.injective hy)
  let T := univ.filter (fun j => ∀ x, f 0 x ≠ f j x)
  have ht : T.card ≤ 2 := hg 0
  refine ban _ (hh _ hp) g hga ((univ \ T).erase 0) ?_ ?_
  · rw [card_erase_eq_ite,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    split <;> omega
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨hfit,hdis⟩ := code_fits (hga 0 j hne.symm)
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨graph (g j),in_ders (relabel_der p _ (hn j)),rfl⟩,Bool.and_eq_true_iff.mpr ⟨?_,hfit⟩⟩
  rw [bne_iff_ne]
  intro he
  apply (mem_sdiff.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,fun x heq => hdis he (p x) (by simp [g,relabel_apply,heq])⟩
end P33.C

end

section
-- TD41

/-
After fixing f₀ and f₁, we need four more permutations (false) and six
transversals (true). Each candidate is a 36-bit graph with a Boolean tag.
Within each family, disjointness forces every value at argument 0 to
occur exactly once. These ten outstanding requirements are the search
columns. Each column is a bitset of candidates, and m records candidates
compatible with previous choices. Branch on taking or not taking one
candidate in the first column. Soundness requires neither a correctness
proof for the branching heuristic nor a fuel estimate: exhaustion returns
false, which cannot certify nonexistence.
-/
namespace P41.TD
open P33.C
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev Tag := Bool × ℕ
def link (x y : Tag) : Bool := if x.1 == y.1 then (x.2 &&& y.2) == 0 else fits x.2 y.2
def has (t y : Tag) : Bool := (t.1 == y.1) && y.2.testBit t.2
def bits (p : Tag → Bool) : List Tag → ℕ
  | [] => 0
  | y::ys => (if p y then 1 else 0) ||| (bits p ys <<< 1)
def mat (P : List Tag) := P.map fun y => bits (link y) P
def sel (t : ℕ) := if t >>> 128 == 0 then pick t else 128 + pick (t >>> 128)
def dfs (A : List ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _+1, [], _ => false
  | n+1, t::ts, m =>
    let r := t &&& m
    if r == 0 then true else
      let i := sel r
      dfs A n ts (m &&& A.getD i 0) && dfs A n (remove t i :: ts) m
def test (P T : List Tag) := dfs (mat P) 300 (T.map (fun t => bits (has t) P)) (2^P.length-1)
def idc := code (Equiv.refl V)
def once (x y : ℕ) := (x &&& y != 0) && fits x y
def candidates (x : ℕ) :=
  (((ders.map mask).filter fun y => x &&& y == 0).map (Prod.mk false)) ++
  (((reps.map mask).filter fun y => once idc y && once x y).map (Prod.mk true))
def tags (x : ℕ) :=
  (((List.range 6).filter fun j => !(idc.testBit j || x.testBit j)).map (Prod.mk false)) ++
  ((List.range 6).map (Prod.mk true))
def checkTD (x : ℕ) := test (candidates x) (tags x)

theorem bits_spec (p : Tag → Bool) (P : List Tag) (j : ℕ) (hj : j < P.length) :
    (bits p P).testBit j = p P[j] := by
  induction P generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    cases j with
    | zero => cases he : p y <;> simp [bits,he]
    | succ j =>
      have hj' : j < ys.length := by simpa using hj
      rw [bits,Nat.testBit_or,Nat.testBit_shiftLeft]
      cases he : p y <;> simp [ih j hj',Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem dfs_sound (A : List ℕ) (n : ℕ) (ts : List ℕ) (m : ℕ) (I : List ℕ)
    (ht : List.Forall₂ (fun t i => t.testBit i = true) ts I)
    (hm : ∀ i ∈ I, m.testBit i = true)
    (ha : I.Pairwise (fun i j => (A.getD i 0).testBit j = true))
    (h : dfs A n ts m = true) : False := by
  induction n generalizing ts m I with
  | zero => simp [dfs] at h
  | succ n ih =>
    cases ht with
    | nil => simp [dfs] at h
    | @cons t i ts I ht hs =>
      have hi : (t &&& m).testBit i = true := by simp [Nat.testBit_and,ht,hm i (by simp)]
      have hn : t &&& m ≠ 0 := by intro e; simp [e] at hi
      simp only [dfs,beq_eq_false_iff_ne.mpr hn,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at h
      by_cases he : sel (t &&& m) = i
      · rw [he] at h
        obtain ⟨hl,hr⟩ := List.pairwise_cons.mp ha
        apply ih _ _ I hs _ hr h.1
        intro j hj; rw [Nat.testBit_and,hm j (by simp [hj]),hl j hj]; rfl
      exact ih _ _ _ (.cons ((remove_bit ..).mpr ⟨ht,he⟩) hs) hm ha h.2

theorem test_sound (P T : List Tag) (hn : T.Nodup) (w : Tag → Tag)
    (hw : ∀ t ∈ T, w t ∈ P ∧ has t (w t) = true)
    (hl : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → link (w t) (w u) = true)
    (h : test P T = true) : False := by
  have idx : ∀ t, ∃ i : ℕ, t ∈ T → ∃ hi : i < P.length, P[i] = w t := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (hw t ht).1
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  choose f hf using idx
  refine dfs_sound (mat P) 300 _ _ (T.map f) ?_ ?_ ?_ h
  · suffices ∀ S : List Tag, S ⊆ T → List.Forall₂ (fun t i : ℕ => t.testBit i = true)
        (S.map (fun t => bits (has t) P)) (S.map f) from this T (by simp)
    intro S
    induction S with
    | nil => exact fun _ => .nil
    | cons t ts ih =>
      intro sub
      have ht : t ∈ T := sub (by simp)
      obtain ⟨hi,e⟩ := hf t ht
      exact .cons (by rw [bits_spec _ _ _ hi,e]; exact (hw t ht).2) (ih (by grind))
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    simpa [Nat.testBit_two_pow_sub_one] using (hf t ht).choose
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ hn
  intro t u ht hu ne
  obtain ⟨hi,e⟩ := hf t ht
  obtain ⟨hj,d⟩ := hf u hu
  simpa [mat,List.getElem?_eq_getElem hi,bits_spec _ _ _ hj,e,d] using hl t ht u hu ne
end P41.TD

end

section
-- TDChecks41

namespace P41.TD
open P33.C
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chk1 : checkTD 1108379664 = true := by decide +kernel
theorem chk2 : checkTD 1111622148 = true := by decide +kernel
theorem chk3 : checkTD 1108412424 = true := by decide +kernel
theorem chk4 : checkTD 1108378656 = true := by decide +kernel

theorem checked : ∀ x ∈ first, checkTD x = true := by
  have h : first = [1108379664,1111622148,1108412424,1108378656] := by decide +kernel
  intro x hx
  simp [h] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact chk1
  · exact chk2
  · exact chk3
  · exact chk4
end P41.TD

end

section
-- MOLS41

/- Two Latin squares are encoded by the permutations tracing each symbol
through the rows. Orthogonality makes each pair from opposite families
meet at most once, hence exactly once (hits). Renaming columns reduces
f₀ to the identity. Simultaneous conjugation then reduces f₁ to one of
the four derangement representatives from Search33. -/
namespace P41
open P33.C TD
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem zero_and (x y : Perm) (d : ∀ v, x v ≠ y v) : code x &&& code y = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,code_spec,code_spec]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨⟨u,rfl⟩,v,e⟩
  obtain ⟨rfl,h⟩ := Prod.mk.inj (pos_inj e)
  exact d _ h.symm

def Dis (f : V → Perm) := ∀ i j, i ≠ j → ∀ x, f i x ≠ f j x

theorem covers {f : V → Perm} (hf : Dis f) (x : V) : Function.Surjective fun i => f i x := by
  apply Finite.surjective_of_injective
  intro i j he; by_contra hn; exact hf i j hn x he

theorem hits {f : V → Perm} (hf : Dis f) (y : Perm)
    (h : ∀ i x z, f i x = y x → f i z = y z → x = z) (i : V) :
    once (code (f i)) (code y) = true := by
  choose k hk using fun x => covers hf x (y x)
  have hin : Function.Injective k := by
    intro x z e; exact h (k x) x z (hk x) (e.symm ▸ hk z)
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective hin i
  obtain ⟨a,b⟩ := code_fits (h (k x))
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr fun e => b e x (hk x),a⟩

theorem graph_reps (x : Perm) : graph x ∈ reps := by
  refine List.mem_map.mpr ⟨_,List.mem_permutations'.mpr ?_,rfl⟩
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map x.injective) (List.nodup_finRange _)]
  intro i; simp [x.surjective i]

theorem TDreduce (f g : V → Perm) (hf : Dis f) (hg : Dis g)
    (cross : ∀ i j x y, f i x = g j x → f i y = g j y → x = y)
    (h0 : f 0 = Equiv.refl V) (hc : checkTD (code (f 1)) = true) : False := by
  let q := code (f 1)
  choose a ha using covers hf 0
  choose b hb using covers hg 0
  let v (j : ℕ) := (⟨j%6, Nat.mod_lt _ (by decide)⟩ : V)
  let F (j : ℕ) := f (a (v j))
  let G (j : ℕ) := g (b (v j))
  let w (t : Tag) := (t.1,code (if t.1 then G t.2 else F t.2))
  have bit (x : Perm) (j : ℕ) (hj : j < 6) (hx : x 0 = v j) : (code x).testBit j = true := by
    exact (code_spec _ _).mpr ⟨0,by simp [hx,v,pos,Nat.mod_eq_of_lt hj]⟩
  have lt (t : Tag) (ht : t ∈ tags q) : t.2 < 6 := by
    simp [tags] at ht; grind
  refine test_sound (candidates q) (tags q) ?_ w ?_ ?_ hc
  · simp [tags,List.nodup_append]
    constructor <;> apply List.Nodup.map (by intro i j e; exact (Prod.mk.inj e).2)
    · exact List.nodup_range.filter _
    exact List.nodup_range
  · rintro ⟨s,j⟩ ht
    have hj : j < 6 := lt _ ht
    cases s
    · have hbit := bit (F j) j hj (ha _)
      have hn : a (v j) ≠ 0 := by
        intro e; simp [F,e,h0] at hbit
        simp [tags,idc,hbit] at ht
      have hn' : a (v j) ≠ 1 := by
        intro e; simp [F,e] at hbit
        simp [tags,q,hbit] at ht
      have der : ∀ z, F j z ≠ z := by simpa [h0] using hf _ _ hn
      refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨code (F j),List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨_,in_ders der,rfl⟩,beq_iff_eq.mpr (zero_and _ _ (hf _ _ hn'.symm))⟩,rfl⟩),?_⟩
      simp [has,w,hbit]
    · have hbit := bit (G j) j hj (hb _)
      have he := hits hf (G j) (fun i => cross i (b (v j)))
      refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨code (G j),List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨_,graph_reps _,rfl⟩,Bool.and_eq_true_iff.mpr ⟨?_,he 1⟩⟩,rfl⟩),?_⟩
      · unfold idc; rw [←h0]
        exact he 0
      simp [has,w,hbit]
  · rintro ⟨s,i⟩ hi ⟨t,j⟩ hj hn
    have vi : (v i).val = i := Nat.mod_eq_of_lt (lt _ hi)
    have vj : (v j).val = j := Nat.mod_eq_of_lt (lt _ hj)
    cases s <;> cases t <;> simp [link,w]
    · apply zero_and; apply hf; intro e
      have he := (ha (v i)).symm.trans ((congrArg (fun k => f k 0) e).trans (ha (v j)))
      grind
    · exact (code_fits (cross _ _)).1
    · exact (code_fits (fun x y h k => cross _ _ x y h.symm k.symm)).1
    · apply zero_and; apply hg; intro e
      have he := (hb (v i)).symm.trans ((congrArg (fun k => g k 0) e).trans (hb (v j)))
      grind

theorem noMOLS (f g : Fin 6 → Equiv.Perm (Fin 6))
    (hf : ∀ i j, i ≠ j → ∀ x, f i x ≠ f j x)
    (hg : ∀ i j, i ≠ j → ∀ x, g i x ≠ g j x)
    (cross : ∀ i j x y, f i x = g j x → f i y = g j y → x = y) : False := by
  let R (x : Perm) := x.trans (f 0).symm
  obtain ⟨p,hp⟩ := norm (R (f 1)) (by
    intro z he; exact hf 1 0 (by decide) z ((f 0).symm_apply_eq.mp he))
  let H (x : Perm) := relabel p (R x)
  have eq {x y : Perm} {z : V} (h : H x z = H y z) : x (p.symm z) = y (p.symm z) :=
    (f 0).symm.injective (p.injective h)
  refine TDreduce (fun i => H (f i)) (fun i => H (g i)) ?_ ?_ ?_ ?_ (checked _ hp)
  · exact fun i j hn z e => hf i j hn _ (eq e)
  · exact fun i j hn z e => hg i j hn _ (eq e)
  · exact fun i j x y e d => p.symm.injective (cross i j _ _ (eq e) (eq d))
  ext z; simp [H,R,relabel_apply]
end P41
#print axioms P41.noMOLS

end

section
-- TD31



namespace Cap31
open ExtendPlane Finset

/-- The six other lines through each of four full points would give four
    mutually orthogonal parallel classes on the 36 points outside A. -/
theorem notFour {C : Finset Line} (hc0 : Pack C) {A} (ha : A ∈ C) (he : 4 ≤ #(A ∩ {i ∈ (univ : Finset Pt) | deg C i = 7})) : False := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq he
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  let I := fun a => (e a).val
  have hi a : I a ∈ A := (mem_inter.mp (ht (e a).property)).1
  have hv a : defect C (I a) = 0 :=
    sub_eq_zero.mpr (mem_filter.mp (mem_inter.mp (ht (e a).property)).2).2.symm
  let L := fun a => (link C (I a)).erase A
  have hl (a) : #(L a) = 6 := by
    have hh : (7:ℤ) - #(link C (I a)) = 0 := hv a
    have hA : A ∈ link C (I a) := mem_filter.mpr ⟨ha,hi a⟩
    unfold L
    rw [card_erase_of_mem hA]
    omega
  let f : ∀ a, Fin 6 ≃ L a := fun a => (Fintype.equivFinOfCardEq (by simpa using hl a)).symm
  let X := fun a b => (f a b).val
  have hx a b : X a b ∈ C := (mem_filter.mp (mem_erase.mp (f a b).property).2).1
  have hm a b : I a ∈ X a b := (mem_filter.mp (mem_erase.mp (f a b).property).2).2
  have hat (a b) {z} (hz : z ∈ X a b) (hz' : z ∈ A) : z = I a :=
    card_le_one.mp (hc0.p _ (hx a b) _ ha (mem_erase.mp (f a b).property).1) _
      (mem_inter.mpr ⟨hz,hz'⟩) _ (mem_inter.mpr ⟨hm a b,hi a⟩)
  let S := fun a b => (X a b).erase (I a)
  have hs a b : S a b ⊆ Aᶜ := by
    intro z hz
    rw [mem_compl]
    exact fun h => (mem_erase.mp hz).1 (hat a b (mem_erase.mp hz).2 h)
  have hf : Fintype.card (↥Aᶜ) = 36 := by
    rw [Fintype.card_coe, card_compl, hc0.w _ ha]; rfl
  let u : (↥Aᶜ) ↪ Fin 41 := (Fintype.equivFinOfCardEq hf).toEmbedding.trans (Fin.castLEEmb (by decide))
  let g (x : Pt) : Fin 41 := if h : x ∈ Aᶜ then u ⟨x,h⟩ else 0
  have inj : Set.InjOn g (↑Aᶜ : Set Pt) := by
    intro x hx y hy h
    simp only [g,dite_eq_left (show x ∈ Aᶜ from hx),dite_eq_left (show y ∈ Aᶜ from hy)] at h
    exact congrArg Subtype.val (u.injective h)
  have cap (a i b j) : #((S a i).image g ∩ (S b j).image g) = #(S a i ∩ S b j) := by
    rw [← image_inter_of_injOn (S a i) (S b j) (inj.mono (by
      intro z hz
      exact hz.elim (@hs a i z) (@hs b j z))), card_image_of_injOn]
    exact inj.mono (fun z hz => hs a i (mem_inter.mp hz).1)
  suffices Nonempty P41.TD by
    exact this.some.noTD P41.noMOLS
  refine ⟨⟨fun a i => (S a i).image g,?_,?_,?_⟩⟩
  · intro a b
    rw [card_image_of_injOn (inj.mono (by exact hs a b))]
    unfold S
    rw [card_erase_of_mem (hm a b),hc0.w _ (hx a b)]
  · intro a b c hbc
    rw [cap]
    have hne : X a b ≠ X a c := fun h => hbc ((f a).injective (Subtype.ext h))
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    exact (mem_erase.mp h1).1 (card_le_one.mp (hc0.p _ (hx a b) _ (hx a c) hne) _
      (mem_inter.mpr ⟨(mem_erase.mp h1).2,(mem_erase.mp h2).2⟩) _ (mem_inter.mpr ⟨hm a b,hm a c⟩))
  · intro a b j k hab
    rw [cap]
    have hne : I a ≠ I b := fun h => hab (e.injective (Subtype.ext h))
    have h1 : I b ∉ X a j := fun h => hne (hat a j h (hi b)).symm
    have h2 : I a ∉ X b k := fun h => hne (hat b k h (hi a))
    have hxy : X a j ≠ X b k := fun h => h1 (h.symm ▸ hm b k)
    rw [show S a j ∩ S b k = X a j ∩ X b k by
      ext z
      simp only [S,mem_inter,mem_erase]
      constructor
      · exact fun h => ⟨h.1.2,h.2.2⟩
      · rintro ⟨hz,hz'⟩
        exact ⟨⟨fun h => h2 (h ▸ hz'),hz⟩,⟨fun h => h1 (h ▸ hz),hz'⟩⟩]
    apply core_hit hc0 (hx a j) _ hxy
    refine mem_filter.mpr ⟨hx b k,?_⟩
    by_contra hn
    have hh := (low (by rfl) hc0 (mem_filter.mpr ⟨hx b k,hn⟩) (hm b k)).1
    rw [hv] at hh
    omega
end Cap31
#print axioms Cap31.notFour

end

section
-- Aug31


namespace Cap31.State
open ExtendPlane Finset
variable (P : State)

def sats (C : Finset Line) : Line := {i ∈ (univ : Finset Pt) | deg C i = 7}

/-- Remove all lines not meeting S, then complete every pencil in S. -/
theorem augment (S : Line) (sub : S ⊆ P.H)
    (agree : ∀ i ∈ S, ∀ j ∈ S, P.grp i = P.grp j → extra P.C i = extra P.C j) :
    ∃ D, Pack D ∧ S ⊆ sats D ∧ ∀ A ∈ P.C, ∀ i ∈ S, i ∈ A → A ∈ D := by
  let K := {A ∈ P.C | ∃ i ∈ S, i ∈ A}
  let F := S.image (extra P.C)
  have cross (A) (ha : A ∈ K) (B) (hb : B ∈ F) : #(A ∩ B) ≤ 1 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨ha,i,hi,ia⟩ := mem_filter.mp ha
    have l : lost P.C j A = 0 := by
      apply sum_eq_zero
      intro U hu
      apply ite_eq_right
      intro e
      obtain ⟨ub,ju⟩ := mem_filter.mp hu
      have g := P.sameGrp ub ha e (sub hj) (sub hi) ju ia
      exact (P.sameX (sub hj) (sub hi) g).mp (agree _ hj _ hi g) U (mem_filter.mpr ⟨ub,ju⟩)
        A (mem_filter.mpr ⟨ha,ia⟩) e
    have m := lost_eq P.pack ((P.hd j).mp (sub hj)) ha
    omega
  have pk : Pack (K ∪ F) := by
    constructor
    · intro A ha
      rcases mem_union.mp ha with h|h
      · exact P.pack.w _ (mem_filter.mp h).1
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact P.X7 (sub hi)
    intro A ha B hb ne
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with g|g
    · exact P.pack.p _ (mem_filter.mp h).1 _ (mem_filter.mp g).1 ne
    · exact cross A h B g
    · rw [inter_comm]; exact cross B g A h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp g
    rw [P.sep (sub hi) (sub hj) (fun e => ne (agree _ hi _ hj e)),card_singleton]
  have keep A (ha : A ∈ P.C) i (hi : i ∈ S) (ia : i ∈ A) : A ∈ K ∪ F :=
    mem_union_left _ (mem_filter.mpr ⟨ha,i,hi,ia⟩)
  refine ⟨_,pk,?_,keep⟩
  intro i hi
  apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  have a : insert (extra P.C i) (link P.C i) ⊆ link (K ∪ F) i := by
    refine insert_subset (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hi),self_extra i⟩) ?_
    intro A ha
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨keep _ ha _ hi ia,ia⟩
  have l := card_le_card a
  rw [card_insert_of_notMem (show extra P.C i ∉ link P.C i from fun hx =>
    P.ho _ (mem_filter.mp hx).1 (P.oX i))] at l
  have d := P.degH (sub hi)
  have u := regular hn pk i
  unfold defect at u
  change (#(link P.C i) : ℤ) = _ at d
  change 0 ≤ 7 - (#(link (K ∪ F) i) : ℤ) at u
  change (#(link (K ∪ F) i) : ℤ) = _
  omega

theorem cap {A : Line} (ha : A ∈ P.C) : #(A ∩ P.H) ≤ 3 := by
  by_contra! ht
  have agree (i) (hi : i ∈ A ∩ P.H) (j) (hj : j ∈ A ∩ P.H) (e : P.grp i = P.grp j) :
      extra P.C i = extra P.C j := by
    obtain ⟨ia,ih⟩ := mem_inter.mp hi
    obtain ⟨ja,jh⟩ := mem_inter.mp hj
    have h := P.self ih
    rw [e] at h
    have t : i = j := (mem_filter.mp (mem_inter.mp h).1).2.resolve_right fun hn =>
      (pair_iff j i).mp hn A ha ja ia
    rw [t]
  obtain ⟨D,h,s,k⟩ := P.augment _ inter_subset_right agree
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(A ∩ P.H) by omega)
  exact notFour h (k _ ha i hi (mem_inter.mp hi).1)
    (le_trans ht (card_le_card (subset_inter inter_subset_left s)))

theorem someFive (noSeven : ∀ {C : Finset Line}, Pack C → 7 ≤ #(sats C) → False) :
    ∃ i ∈ P.H, #(P.grp i) = 5 := by
  by_contra! no
  obtain ⟨D,h,s,_⟩ := P.augment P.H Subset.rfl fun i hi j hj he =>
    Classical.byContradiction fun hne => no i hi (P.fiveDiff hi hj he hne)
  have pos : 0 ≤ P.sp := by unfold sp mass; exact sum_nonneg fun _ _ => surplus_pos _ _
  have t := P.highs
  exact noSeven h (le_trans (by omega) (card_le_card s))
end Cap31.State
#print axioms Cap31.State.someFive
#print axioms Cap31.State.cap

end

section
-- Seven31

open Finset ExtendPlane
namespace Cap31
abbrev P43 := Fin 43
abbrev F6 := Fin 6
structure Grid (C : Finset (Finset P43)) (A : Finset P43) where
  r : F6 → Finset P43
  c : F6 → Finset P43
  s : F6 → Finset P43
  rr : ∀ i, r i ∈ C ∧ ∃ a ∈ r i ∩ A, deg C a = 7
  cc : ∀ i, c i ∈ C ∧ ∃ a ∈ c i ∩ A, deg C a = 7
  ss : ∀ i, s i ∈ C ∧ ∃ a ∈ s i ∩ A, deg C a = 7
  x : F6 → F6 → P43
  off : ∀ i j, x i j ∉ A
  inj : ∀ i j k l, x i j = x k l → i = k ∧ j = l
  onto : ∀ a ∉ A, ∃ i j, x i j = a
  f : F6 → F6 → F6
  row : ∀ i, Function.Injective (f i)
  col : ∀ j, Function.Injective (fun i => f i j)
  hit : ∀ i j, x i j ∈ r i ∧ x i j ∈ c j ∧ x i j ∈ s (f i j)
end Cap31

end

section
-- Cap781

open Finset ExtendPlane
namespace Cap31
variable {C : Finset (Finset P43)} {A V : Finset P43}

-- The singleton lines have degree one at the cap, odd degree elsewhere.
lemma toEight (hc : Pack C) (hv : #V = 7) (hf : ∀ i ∈ V, deg C i = 7)
    (hp : ∀ B ∈ C, #(B ∩ V) ≤ 2) : ∃ W : Finset P43, #W = 8 ∧ (∀ i ∈ W, deg C i = 7) ∧ ∀ B ∈ C, #(B ∩ W) ≤ 2 := by
  have hn : Fintype.card P43 = 43 := by simp [P43]
  let S := {B ∈ C | #(B ∩ V) = 1}
  have inc (i : P43) :
      (∑ B ∈ link C i, (#(V ∩ B) : ℤ)) = 7 + if i ∈ V then (6 : ℤ) else 0 := by
    have h := cover_sum hc i V
    by_cases hi : i ∈ V
    · have d := hf i hi
      rw [singleton_extra hn hc (by unfold defect;omega), inter_singleton_of_mem hi, card_singleton, hv, ite_eq_left hi] at h
      rw [ite_eq_left hi]; omega
    · have he : V ∩ extra C i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hj,hij⟩ := mem_inter.mp hj
        have t := (ExtendPlane.symm _ _).mp hij
        rw [singleton_extra hn hc (by simp [defect, hf j hj]), mem_singleton] at t
        exact hi (t ▸ hj)
      rw [he,card_empty,hv,ite_eq_right hi] at h
      rw [ite_eq_right hi]; omega
  have scale (i : P43) : deg S i +
      2 * (∑ B ∈ link C i, if #(B ∩ V) = 2 then (1 : ℤ) else 0) = 7 + if i ∈ V then (6 : ℤ) else 0 := by
    have eq : deg S i = ∑ B ∈ link C i, if #(B ∩ V) = 1 then (1 : ℤ) else 0 := by
      rw [← ExtendPlane.count]
      simp [deg,S,link,filter_filter,and_comm]
    rw [eq, mul_sum, ← sum_add_distrib, ← inc]
    apply sum_congr rfl
    intro B hb
    have := hp B (mem_filter.mp hb).1
    rw [inter_comm V B]
    split_ifs <;> omega
  have pos (i : P43) : 1 ≤ deg S i := by
    have a : 0 ≤ deg S i := by unfold deg; positivity
    have := scale i
    split at this <;> omega
  have one (i : P43) (hi : i ∈ V) : deg S i = 1 := by
    have e (B) (hb : B ∈ link C i) : (#(V ∩ B) : ℤ) = 1 + if #(B ∩ V) = 2 then 1 else 0 := by
      have := hp B (mem_filter.mp hb).1
      have h := card_pos.mpr (show (B ∩ V).Nonempty from ⟨i,mem_inter.mpr ⟨(mem_filter.mp hb).2,hi⟩⟩)
      rw [inter_comm V B]
      split <;> omega
    have a := inc i
    rw [sum_congr rfl e, sum_add_distrib,sum_const,nsmul_eq_mul,
      show (#(link C i) : ℤ) = deg C i from rfl, hf i hi,ite_eq_left hi] at a
    have b := scale i
    rw [ite_eq_left hi] at b
    omega
  have ns : #S = 7 := by
    have t := deg_sum (C:=S) V
    rw [sum_congr rfl one, sum_const,hv,sum_congr (s₁:=S) rfl
      (fun B hb => show (#(V ∩ B) : ℤ) = 1 by rw [inter_comm,(mem_filter.mp hb).2];rfl),sum_const] at t
    simp at t
    omega
  have sub : S ⊆ C := filter_subset _ _
  have co : S ⊆ core C := by
    intro B hb
    have u := (mem_filter.mp hb).2
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(B ∩ V) by omega)
    obtain ⟨hi,hv'⟩ := mem_inter.mp hi
    by_contra hn'
    have r : B ∈ rogue C := mem_filter.mpr ⟨sub hb,fun h => hn' (mem_filter.mpr ⟨sub hb,h⟩)⟩
    have := low hn hc r hi
    simp [defect,hf i hv'] at this
  have ws (B) (hb : B ∈ S) : (#B : ℤ) = 7 := by rw [hc.w B (sub hb)];rfl
  have lineSum (B) (hb : B ∈ S) : ∑ i ∈ B, deg S i = 13 := by
    have p (D) (hd : D ∈ S) : (#(B ∩ D) : ℤ) = 1 + if D = B then 6 else 0 := by
      by_cases h : D = B
      · subst D; simp [ws B hb]
      · rw [core_hit hc (sub hb) (co hd) (Ne.symm h),ite_eq_right h]; rfl
    rw [deg_sum,sum_congr rfl p,sum_add_distrib]
    simp [hb,ns]
  -- The first and second moments force a common intersection.
  have big : ∃ x, 7 ≤ deg S x := by
    by_contra! h
    have e (i : P43) (_ : i ∈ univ) : deg S i * deg S i ≤ 7 * deg S i - 6 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (pos i)) (sub_nonneg.mpr (show deg S i ≤ 6 by have := h i;omega))]
    have a := sum_le_sum e
    have t : ∑ i, deg S i = 49 := by
      have b := degrees (C:=S) (fun _ => 1)
      simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at b
      rw [b,sum_congr rfl ws,sum_const,ns];rfl
    rw [degrees,sum_congr rfl lineSum,sum_const,ns,sum_sub_distrib,← mul_sum,t,sum_const,card_univ,hn] at a
    norm_num at a
  obtain ⟨x,hx⟩ := big
  have xo : x ∉ V := fun h => by have := one x h;omega
  have xl : link S x ⊆ link C x := filter_subset_filter _ sub
  have xc := card_le_card xl
  change (#(link S x) : ℤ) ≥ 7 at hx
  have up := regular hn hc x
  change 0 ≤ 7 - (#(link C x) : ℤ) at up
  have eq : link S x = link C x := eq_of_subset_of_card_le xl (by omega)
  refine ⟨insert x V,by rw [card_insert_of_notMem xo,hv],?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · change (#(link C i) : ℤ) = 7; omega
    exact hf i hi
  · intro B hb
    by_cases h : x ∈ B
    · have p : B ∈ link S x := by rw [eq];exact mem_filter.mpr ⟨hb,h⟩
      have u : #(B ∩ V) = 1 := (mem_filter.mp (mem_filter.mp p).1).2
      rw [inter_insert_of_mem h]
      exact (card_insert_le _ _).trans (by omega)
    rw [inter_insert_of_notMem h]
    exact hp B hb
end Cap31
#print axioms Cap31.toEight

end

section
-- Cap881

namespace Cap31
open Finset ExtendPlane

theorem noEight {C : Finset (Finset (Fin 43))}
    {V : Finset (Fin 43)} (hc : Pack C) (hv : #V = 8) (full : ∀ i ∈ V, deg C i = 7)
    (cap : ∀ A ∈ C, #(A ∩ V) ≤ 2) : False := by
  have hn : Fintype.card (Fin 43) = 43 := by simp
  have d (i) (hi : i ∈ V) : defect C i = 0 := by simp [defect,full _ hi]
  let H := {A ∈ C | #(V ∩ A) = 2}
  have sub : H ⊆ C := filter_subset _ _
  have hh : Pack H := ⟨fun _ ha => hc.w _ (sub ha),
    fun _ ha _ hb ne => hc.p _ (sub ha) _ (sub hb) ne⟩
  refine impossible (H:=H) (V:=V) ⟨hh, ?_, hv, fun _ ha => (mem_filter.mp ha).2, ?_⟩
  · intro A ha B hb ne
    apply core_hit hc (sub ha) _ ne
    refine mem_filter.mpr ⟨sub hb, ?_⟩
    have e : #(V ∩ B) = 2 := (mem_filter.mp hb).2
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #(V ∩ B) by omega)
    obtain ⟨vi,bi⟩ := mem_inter.mp hi
    by_contra h
    have := (low hn hc (A:=B) (mem_filter.mpr ⟨sub hb,h⟩) bi).1
    rw [d i vi] at this
    omega
  · intro i hi
    have cov := cover_sum hc i V
    rw [singleton_extra hn hc (d _ hi), if_pos hi, full _ hi, hv, inter_singleton_of_mem hi] at cov
    have lc : (#(link C i) : ℤ) = 7 := full _ hi
    have e : ∑ B ∈ link C i, ((2 : ℤ) - #(V ∩ B)) = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,lc]
      simp at cov
      omega
    have eq : link H i = link C i := by
      apply Subset.antisymm
      · intro B hb
        exact mem_filter.mpr ⟨sub (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
      intro B hb
      have ge (A) (ha : A ∈ link C i) : 0 ≤ (2 : ℤ) - #(V ∩ A) := by
        rw [inter_comm];have := cap _ (mem_filter.mp ha).1;omega
      have t := single_le_sum ge hb
      rw [e] at t
      have := ge B hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hb).1,by omega⟩,(mem_filter.mp hb).2⟩
    apply singleton_extra hn hh
    change 7 - (#(link H i) : ℤ) = 0
    rw [eq,lc];norm_num
#print axioms noEight
end Cap31

end

section
-- Grid31

open Finset ExtendPlane
namespace Cap31
variable {C : Finset (Finset P43)} {A : Finset P43}

private structure Rays (C : Finset (Finset P43)) (A : Finset P43) (a : P43) where
  B : F6 → Finset P43
  atA : a ∈ A
  full : deg C a = 7
  line : ∀ i, B i ∈ C
  mem : ∀ i, a ∈ B i
  ne : ∀ i, B i ≠ A
  inj : Function.Injective B
  onto : ∀ x ∉ A, ∃ i, x ∈ B i

private lemma makeRays (hc : Pack C) (ha : A ∈ C) {a : P43}
    (h : a ∈ A ∩ ({i : P43 | deg C i = 7} : Finset P43)) : Nonempty (Rays C A a) := by
  obtain ⟨hat,hf⟩ := mem_inter.mp h
  have hd := (mem_filter.mp hf).2
  let D := (link C a).erase A
  have hD : #D = 6 := by
    have he : #(link C a) = 7 := by unfold link; unfold deg at hd; omega
    have hm : A ∈ link C a := mem_filter.mpr ⟨ha, hat⟩
    rw [show D = _ from rfl, card_erase_of_mem hm, he]
  let e : F6 ≃ ↥D := Fintype.equivOfCardEq (by simp [F6, hD])
  have hB (i) := mem_erase.mp (e i).property
  refine ⟨fun i => (e i).val, hat, hd, fun i => (mem_filter.mp (hB i).2).1,
    fun i => (mem_filter.mp (hB i).2).2, fun i => (hB i).1,
    fun _ _ h => e.injective (Subtype.ext h), ?_⟩
  intro x hx
  have hz : deg (link C a) x ≠ 0 := by
    intro h0
    have he : x ∈ extra C a := mem_filter.mpr ⟨mem_univ _, Or.inr h0⟩
    rw [singleton_extra (by simp [P43]) hc (show defect C a = 0 by simp [defect, hd]),
      mem_singleton] at he
    exact hx (he.symm ▸ hat)
  rw [ne_eq, pair_iff] at hz
  push_neg at hz
  obtain ⟨B,hbc,hab,hxb⟩ := hz
  have hb : B ∈ D := mem_erase.mpr ⟨by rintro rfl; contradiction,mem_filter.mpr ⟨hbc,hab⟩⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨B,hb⟩
  exact ⟨i, by rw [hi]; exact hxb⟩

private lemma Rays.inc {a} (r : Rays C A a) (i) :
    r.B i ∈ C ∧ ∃ p ∈ r.B i ∩ A, deg C p = 7 :=
  ⟨r.line i, a, mem_inter.mpr ⟨r.mem i,r.atA⟩,r.full⟩

private lemma Rays.uniq {a} (r : Rays C A a) (hc : Pack C) {x} (hx : x ∉ A)
    {i j} (hi : x ∈ r.B i) (hj : x ∈ r.B j) : i = j := by
  apply r.inj
  by_contra hne
  have eq := card_le_one_iff.mp (hc.p _ (r.line i) _ (r.line j) hne)
    (mem_inter.mpr ⟨hi,hj⟩) (mem_inter.mpr ⟨r.mem i,r.mem j⟩)
  exact hx (eq.symm ▸ r.atA)

private lemma Rays.onA {a} (r : Rays C A a) (hc : Pack C) (ha : A ∈ C)
    {i x} (hi : x ∈ r.B i) (hx : x ∈ A) : x = a :=
  card_le_one_iff.mp (hc.p _ (r.line i) _ ha (r.ne i))
    (mem_inter.mpr ⟨hi,hx⟩) (mem_inter.mpr ⟨r.mem i,r.atA⟩)

private lemma Rays.diff {a b} (r : Rays C A a) (c : Rays C A b) (hc : Pack C)
    (ha : A ∈ C) (hab : a ≠ b) (i j) : r.B i ≠ c.B j := by
  intro he
  exact hab (c.onA hc ha (he ▸ r.mem i) r.atA)

private lemma Rays.meet {a b} (r : Rays C A a) (c : Rays C A b) (hc : Pack C)
    (ha : A ∈ C) (hab : a ≠ b) (i j) : ∃ x ∉ A, x ∈ r.B i ∧ x ∈ c.B j := by
  have hcore : c.B j ∈ core C := by
    refine mem_filter.mpr ⟨c.line j, ?_⟩
    by_contra he
    have := (low (by simp [P43]) hc (mem_filter.mpr ⟨c.line j,he⟩) (c.mem j)).1
    simp [defect,c.full] at this
  have h := core_hit hc (r.line i) hcore (r.diff c hc ha hab i j)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(r.B i ∩ c.B j) by omega)
  obtain ⟨hr,hc'⟩ := mem_inter.mp hx
  exact ⟨x, fun hx => hab ((r.onA hc ha hr hx).symm.trans (c.onA hc ha hc' hx)),hr,hc'⟩

private lemma Rays.cross {a b} (r : Rays C A a) (c : Rays C A b) (hc : Pack C)
    (ha : A ∈ C) (hab : a ≠ b) {i j x y} (hr : x ∈ r.B i) (hs : x ∈ c.B j)
    (hr' : y ∈ r.B i) (hs' : y ∈ c.B j) : x = y :=
  card_le_one_iff.mp (hc.p _ (r.line i) _ (c.line j) (r.diff c hc ha hab i j))
    (mem_inter.mpr ⟨hr,hs⟩) (mem_inter.mpr ⟨hr',hs'⟩)

lemma getGrid (hc : Pack C) (ha : A ∈ C)
    (h : 3 ≤ #(A ∩ ({i : P43 | deg C i = 7} : Finset P43))) : Nonempty (Grid C A) := by
  obtain ⟨T,ht,ht3⟩ := exists_subset_card_eq h
  obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := card_eq_three.mp ht3
  obtain ⟨r⟩ := makeRays hc ha (ht (show a ∈ ({a,b,d} : Finset P43) by simp))
  obtain ⟨c⟩ := makeRays hc ha (ht (show b ∈ ({a,b,d} : Finset P43) by simp))
  obtain ⟨s⟩ := makeRays hc ha (ht (show d ∈ ({a,b,d} : Finset P43) by simp))
  choose x off mem using r.meet c hc ha hab
  choose f hf using fun i j => s.onto (x i j) (off i j)
  have inj (i j k l) (he : x i j = x k l) : i = k ∧ j = l := by
    exact ⟨r.uniq hc (off i j) (mem i j).1 (by rw [he]; exact (mem k l).1),
      c.uniq hc (off i j) (mem i j).2 (by rw [he]; exact (mem k l).2)⟩
  refine ⟨r.B,c.B,s.B,r.inc,c.inc,s.inc,x,off,inj,?_,f,?_,?_,
    fun i j => ⟨(mem i j).1,(mem i j).2,hf i j⟩⟩
  · intro y hy
    obtain ⟨i,hi⟩ := r.onto y hy
    obtain ⟨j,hj⟩ := c.onto y hy
    exact ⟨i,j,r.cross c hc ha hab (mem i j).1 (mem i j).2 hi hj⟩
  · intro i j l he
    exact (inj i j i l (r.cross s hc ha had (mem i j).1 (hf i j) (mem i l).1
      (by rw [he]; exact hf i l))).2
  · intro j i k he
    change f i j = f k j at he
    exact (inj i j k j (c.cross s hc ha hbd (mem i j).2 (hf i j) (mem k j).2
      (by rw [he]; exact hf k j))).1

end Cap31
#print axioms Cap31.getGrid

end

section
-- Latin31

namespace Cap31
def Good (L : Fin 6 → Fin 6 → Fin 6) (i j : Fin 6) : Prop :=
  ∃ t : Fin 4 → Fin 6 → Fin 6, (∀ a, Function.Injective (t a)) ∧
    (∀ a, Function.Injective fun r => L r (t a r)) ∧ (∀ a, t a i = j) ∧
    ∀ r, r ≠ i → Function.Injective fun a => t a r

def Shared (L : Fin 6 → Fin 6 → Fin 6) : Prop :=
  (∃ i, ∀ x y, Good L x y → x = i) ∨ (∃ j, ∀ x y, Good L x y → y = j) ∨
  (∃ k, ∀ x y, Good L x y → L x y = k)
end Cap31

end

section
-- Trans31


open Finset ExtendPlane
namespace Cap31
variable {C : Finset (Finset P43)} {A B D : Finset P43}

private lemma sixOff (hc : Pack C) (ha : A ∈ C) (hb : B ∈ C) (hne : B ≠ A)
    {x : P43} (hx : x ∈ B) (hd : deg C x = 7) : #(B \ A) = 6 := by
  have co : B ∈ core C := by
    refine mem_filter.mpr ⟨hb, ?_⟩
    by_contra ne
    have := low (by simp [P43]) hc (mem_filter.mpr ⟨hb, ne⟩) hx
    simp [defect, hd] at this
  have hi := core_hit hc ha co hne.symm
  rw [card_sdiff, hi, hc.w _ hb]

private lemma gridCover (hc : Pack C) (ha : A ∈ C) (G : Grid C A) {i j : F6}
    (hb : B ∈ C) (hx : G.x i j ∈ B) (hd : deg C (G.x i j) = 7)
    (f g : F6 → F6) (hin : ∀ a b, f a = f b → g a = g b → a = b)
    (hh : ∀ a, G.x (f a) (g a) ∈ B) : ∃ a, f a = i ∧ g a = j := by
  let z := fun a => G.x (f a) (g a)
  have zi : Function.Injective z := by
    intro a b e
    obtain ⟨l,r⟩ := G.inj (f a) (g a) (f b) (g b) e
    exact hin _ _ l r
  have eq : univ.image z = B \ A := by
    apply eq_of_subset_of_card_le
    · rintro x hx'
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx'
      exact mem_sdiff.mpr ⟨hh a, G.off _ _⟩
    · rw [sixOff hc ha hb (by rintro rfl; exact G.off i j hx) hx hd, card_image_of_injective _ zi]
      simp [F6]
  obtain ⟨a,_,e⟩ := mem_image.mp (eq.symm ▸ (show G.x i j ∈ B \ A from mem_sdiff.mpr ⟨hx,G.off i j⟩) : G.x i j ∈ univ.image z)
  exact ⟨a, G.inj _ _ _ _ e⟩

private lemma uniqueMeet (hc : Pack C) (hb : B ∈ C) (hd : D ∈ C) (hne : B ≠ D)
    {x y : P43} (hx : x ∈ B) (hx' : x ∈ D) (hy : y ∈ B) (hy' : y ∈ D) : x = y :=
  card_le_one_iff.mp (hc.p _ hb _ hd hne) (mem_inter.mpr ⟨hx,hx'⟩) (mem_inter.mpr ⟨hy,hy'⟩)

private lemma otherLine (hc : Pack C) (ha : A ∈ C) (G : Grid C A) {i j : F6}
    (hb : B ∈ C) (hx : G.x i j ∈ B) (hd : deg C (G.x i j) = 7)
    (hr : B ≠ G.r i) (hl : B ≠ G.c j) (hs : B ≠ G.s (G.f i j)) :
    (∀ a, B ≠ G.r a) ∧ (∀ a, B ≠ G.c a) ∧ (∀ a, B ≠ G.s a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a e
    obtain ⟨_,rfl,_⟩ := gridCover hc ha G hb hx hd (fun _ => a) id (fun _ _ _ l => l)
      (fun b => e.symm ▸ (G.hit a b).1)
    exact hr e
  · intro a e
    obtain ⟨_,_,rfl⟩ := gridCover hc ha G hb hx hd id (fun _ => a) (fun _ _ l _ => l)
      (fun b => e.symm ▸ (G.hit b a).2.1)
    exact hl e
  · intro a e
    have sur (b) : ∃ c, G.f b c = a := Finite.surjective_of_injective (G.row b) a
    choose g hg using sur
    have mem (b) : G.x b (g b) ∈ B := by
      rw [e, ← hg b]; exact (G.hit _ _).2.2
    obtain ⟨b,hi,hj⟩ := gridCover hc ha G hb hx hd id g (fun _ _ l _ => l) mem
    exact hs (by rw [← hi, ← hj]; exact e.trans (congrArg G.s (hg b).symm))

private lemma makeT (hc : Pack C) (ha : A ∈ C) (G : Grid C A) {i j : F6}
    (hb : B ∈ C) (hx : G.x i j ∈ B) (hd : deg C (G.x i j) = 7)
    (hr : B ≠ G.r i) (hl : B ≠ G.c j) (hs : B ≠ G.s (G.f i j)) :
    ∃ t : F6 → F6, Function.Injective t ∧ Function.Injective (fun r => G.f r (t r)) ∧
      t i = j ∧ ∀ r, G.x r (t r) ∈ B := by
  obtain ⟨nr,nc,ns⟩ := otherLine hc ha G hb hx hd hr hl hs
  have z (r a b) (h1 : G.x r a ∈ B) (h2 : G.x r b ∈ B) : G.x r a = G.x r b :=
    uniqueMeet hc hb (G.rr r).1 (nr r) h1 (G.hit r a).1 h2 (G.hit r b).1
  have ex (p : ↥(B \ A)) : ∃ r c, G.x r c = p.val := G.onto p.val (mem_sdiff.mp p.property).2
  choose R J H using ex
  have inj : Function.Injective R := by
    intro p q ep
    apply Subtype.ext
    have h1 := (mem_sdiff.mp p.property).1
    have h2 := (mem_sdiff.mp q.property).1
    rw [← H p] at h1 ⊢
    rw [← H q, ← ep] at h2 ⊢
    exact z _ _ _ h1 h2
  have six := sixOff hc ha hb (by rintro rfl; exact G.off i j hx) hx hd
  have bij : Function.Bijective R := (Fintype.bijective_iff_injective_and_card R).mpr
    ⟨inj, by rw [Fintype.card_coe, six]; rfl⟩
  choose p hp using bij.surjective
  let t (r) := J (p r)
  have ht (r) : G.x r (t r) ∈ B := by
    have u := H (p r)
    rw [hp r] at u
    exact u.symm ▸ (mem_sdiff.mp (p r).property).1
  refine ⟨t, ?_, ?_, (G.inj _ _ _ _ (z i _ _ (ht i) hx)).2, ht⟩
  · intro a b e
    have u := uniqueMeet hc hb (G.cc (t a)).1 (nc _) (ht a) (G.hit _ _).2.1 (ht b)
      (by rw [e]; exact (G.hit _ _).2.1)
    exact (G.inj _ _ _ _ u).1
  · intro a b e
    change G.f a (t a) = G.f b (t b) at e
    have u := uniqueMeet hc hb (G.ss (G.f a (t a))).1 (ns _) (ht a) (G.hit _ _).2.2 (ht b)
      (by rw [e]; exact (G.hit _ _).2.2)
    exact (G.inj _ _ _ _ u).1

/-- At a full cell, at least four lines other than its row, column and symbol pass
through the cell. Each induces a transversal, and they meet only at this cell. -/
lemma fullTrans (hc : Pack C) (ha : A ∈ C) (G : Grid C A) (i j : F6)
    (h : deg C (G.x i j) = 7) : Good G.f i j := by
  let U := ({G.r i, G.c j, G.s (G.f i j)} : Finset (Finset P43))
  let E := link C (G.x i j) \ U
  have u : #U ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (by
      have := card_insert_le (G.c j) {G.s (G.f i j)}
      simpa using this))
  have le : Fintype.card (Fin 4) ≤ Fintype.card ↥E := by
    rw [Fintype.card_fin, Fintype.card_coe]
    apply le_trans _ (le_card_sdiff U _)
    have he : #(link C (G.x i j)) = 7 := by unfold deg at h; unfold link; omega
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let L (a : Fin 4) := (e a).val
  have eL (a) : L a ∈ C ∧ G.x i j ∈ L a := mem_filter.mp (mem_sdiff.mp (e a).property).1
  have tt (a) : ∃ t : F6 → F6, Function.Injective t ∧ Function.Injective (fun r => G.f r (t r)) ∧
      t i = j ∧ ∀ r, G.x r (t r) ∈ L a := by
    have u' : L a ∉ U := (mem_sdiff.mp (e a).property).2
    simp only [U, mem_insert, mem_singleton, not_or] at u'
    exact makeT hc ha G (eL a).1 (eL a).2 h u'.1 u'.2.1 u'.2.2
  choose t ht using tt
  refine ⟨t, fun a => (ht a).1, fun a => (ht a).2.1, fun a => (ht a).2.2.1, ?_⟩
  intro r hr a b eq
  change t a r = t b r at eq
  by_contra n
  have ne : L a ≠ L b := fun m => n (e.injective (Subtype.ext m))
  have m := uniqueMeet hc (eL a).1 (eL b).1 ne ((ht a).2.2.2 r)
    (by rw [eq]; exact (ht b).2.2.2 r) (eL a).2 (eL b).2
  exact hr (G.inj _ _ _ _ m).1
end Cap31

end

section
-- LatinNorm31

namespace Cap31

/-- Transport good cells through independent relabelings. -/
theorem transport (L : Fin 6 → Fin 6 → Fin 6) (a b p : Equiv.Perm (Fin 6))
    (hn : ¬ Shared L) :
    let M := fun x y => p (L (a.symm x) (b.symm y))
    (∀ x y, Good L x y → Good M (a x) (b y)) ∧ ¬ Shared M := by
  let M := fun x y => p (L (a.symm x) (b.symm y))
  have cell (x y : Fin 6) : M (a x) (b y) = p (L x y) := by simp [M]
  have good (x y : Fin 6) (g : Good L x y) : Good M (a x) (b y) := by
    obtain ⟨t, ht, hu, hv, hw⟩ := g
    refine ⟨fun k r => b (t k (a.symm r)), ?_, ?_, ?_, ?_⟩
    · exact fun k => b.injective.comp ((ht k).comp a.symm.injective)
    · intro k r s he
      apply a.symm.injective
      apply hu k
      apply p.injective
      simpa only [M, Equiv.symm_apply_apply] using he
    · intro k
      simp only [Equiv.symm_apply_apply, hv k]
    · intro r h
      exact b.injective.comp (hw (a.symm r) (fun e => h (a.symm_apply_eq.mp e)))
  refine ⟨good, ?_⟩
  · intro hs
    apply hn
    rcases hs with ⟨u, hu⟩ | ⟨v, hv⟩ | ⟨w, hw⟩
    · exact .inl ⟨a.symm u, fun x y g => a.eq_symm_apply.mpr
        (hu _ _ (good x y g))⟩
    · exact .inr (.inl ⟨b.symm v, fun x y g => b.eq_symm_apply.mpr
        (hv _ _ (good x y g))⟩)
    · refine .inr (.inr ⟨p.symm w, fun x y g => ?_⟩)
      apply p.eq_symm_apply.mpr
      rw [← cell]
      exact hw _ _ (good x y g)

/-- Choose a good cell as the new origin. Rename its symbol to zero, and use the
    symbols along the two axes to label the remaining rows and columns. -/
theorem normalize (L : Fin 6 → Fin 6 → Fin 6)
    (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective fun i => L i j) (hn : ¬ Shared L) :
    ∃ M : Fin 6 → Fin 6 → Fin 6, (∀ i, Function.Injective (M i)) ∧
      (∀ j, Function.Injective fun i => M i j) ∧ (∀ i, M 0 i = i) ∧
      (∀ i, M i 0 = i) ∧ Good M 0 0 ∧ ¬ Shared M := by
  have someGood : ∃ i j, Good L i j := by
    by_contra h
    exact hn (.inl ⟨0, fun x y g => False.elim (h ⟨x, y, g⟩)⟩)
  obtain ⟨i, j, hij⟩ := someGood
  let p := Equiv.swap (L i j) 0
  let a : Equiv.Perm (Fin 6) := Equiv.ofBijective (fun x => p (L x j))
    (Finite.injective_iff_bijective.mp (p.injective.comp (hc j)))
  let b : Equiv.Perm (Fin 6) := Equiv.ofBijective (fun y => p (L i y))
    (Finite.injective_iff_bijective.mp (p.injective.comp (hr i)))
  have ai : a i = 0 := Equiv.swap_apply_left _ _
  have bj : b j = 0 := Equiv.swap_apply_left _ _
  let M := fun x y => p (L (a.symm x) (b.symm y))
  have cell (x y : Fin 6) : M (a x) (b y) = p (L x y) := by simp [M]
  obtain ⟨good, n⟩ := transport L a b p hn
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => p.injective.comp ((hr (a.symm x)).comp b.symm.injective)
  · exact fun y => p.injective.comp ((hc (b.symm y)).comp a.symm.injective)
  · intro y
    obtain ⟨z, rfl⟩ := b.surjective y
    rw [← ai, cell]
    rfl
  · intro x
    obtain ⟨z, rfl⟩ := a.surjective x
    rw [← bj, cell]
    rfl
  · have h := good i j hij
    rw [ai, bj] at h
    exact h
  · exact n

end Cap31
#print axioms Cap31.normalize

end

section
-- LatinConj31

/-! The second row is a derangement sending 0 to 1. Up to simultaneous
conjugation by the 24 permutations fixing 0 and 1, there are five options. -/
namespace Cap31

def canonRows : List (List (Fin 6)) := [[1,2,3,4,5,0],[1,0,3,4,5,2],[1,2,3,0,5,4],
    [1,2,0,4,5,3],[1,0,3,2,5,4]]

def Canon (f : Fin 6 → Fin 6) := List.ofFn f ∈ canonRows

private def raw (a b c d e : Fin 6) : Fin 6 → Fin 6
  | 0 => 1
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e

private def names : Fin 24 → Fin 6 → Fin 6
  | 0 => ![0,1,2,3,4,5]
  | 1 => ![0,1,2,3,5,4]
  | 2 => ![0,1,2,4,3,5]
  | 3 => ![0,1,2,4,5,3]
  | 4 => ![0,1,2,5,3,4]
  | 5 => ![0,1,2,5,4,3]
  | 6 => ![0,1,3,2,4,5]
  | 7 => ![0,1,3,2,5,4]
  | 8 => ![0,1,3,4,2,5]
  | 9 => ![0,1,3,4,5,2]
  | 10 => ![0,1,3,5,2,4]
  | 11 => ![0,1,3,5,4,2]
  | 12 => ![0,1,4,2,3,5]
  | 13 => ![0,1,4,2,5,3]
  | 14 => ![0,1,4,3,2,5]
  | 15 => ![0,1,4,3,5,2]
  | 16 => ![0,1,4,5,2,3]
  | 17 => ![0,1,4,5,3,2]
  | 18 => ![0,1,5,2,3,4]
  | 19 => ![0,1,5,2,4,3]
  | 20 => ![0,1,5,3,2,4]
  | 21 => ![0,1,5,3,4,2]
  | 22 => ![0,1,5,4,2,3]
  | _ => ![0,1,5,4,3,2]

private def invIdx : Fin 24 → Fin 24
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 12
  | 9 => 18
  | 10 => 13
  | 11 => 19
  | 12 => 8
  | 13 => 10
  | 14 => 14
  | 15 => 20
  | 16 => 16
  | 17 => 22
  | 18 => 9
  | 19 => 11
  | 20 => 15
  | 21 => 21
  | 22 => 17
  | _ => 23

private theorem namesInv : ∀ k i, names (invIdx k) (names k i) = i := by decide +kernel
private theorem invNames : ∀ k i, names k (names (invIdx k) i) = i := by decide +kernel
private def rename (k : Fin 24) : Equiv.Perm (Fin 6) :=
  ⟨names k, names (invIdx k), namesInv k, invNames k⟩
private theorem fixed : ∀ k, rename k 0 = 0 ∧ rename k 1 = 1 := by decide +kernel

private abbrev ok (a b c d e : Fin 6) := ∃ k, List.ofFn
  (fun i => names k (raw a b c d e (names (invIdx k) i))) ∈ canonRows

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem covers : ∀ a : Fin 6, a ≠ 1 → ∀ b : Fin 6, b ≠ 1 → b ≠ 2 → b ≠ a →
    ∀ c : Fin 6, c ≠ 1 → c ≠ 3 → c ≠ a → c ≠ b →
    ∀ d : Fin 6, d ≠ 1 → d ≠ 4 → d ≠ a → d ≠ b → d ≠ c →
    ∀ e : Fin 6, e ≠ 1 → e ≠ 5 → e ≠ a → e ≠ b → e ≠ c → e ≠ d → ok a b c d e := by
  unfold ok
  decide +kernel

private theorem derangement (f : Fin 6 → Fin 6) (hf : Function.Injective f)
    (h0 : f 0 = 1) (hn : ∀ i, f i ≠ i) : ∃ p : Equiv.Perm (Fin 6),
    p 0 = 0 ∧ p 1 = 1 ∧ Canon (fun i => p (f (p.symm i))) := by
  have n1 (i : Fin 6) (hi : i ≠ 0) : f i ≠ 1 := h0 ▸ hf.ne hi
  obtain ⟨k, hk⟩ := covers (f 1) (hn _) (f 2) (n1 _ (by decide)) (hn _) (hf.ne (by decide))
    (f 3) (n1 _ (by decide)) (hn _) (hf.ne (by decide)) (hf.ne (by decide))
    (f 4) (n1 _ (by decide)) (hn _) (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
    (f 5) (n1 _ (by decide)) (hn _) (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
    (hf.ne (by decide))
  have he : raw (f 1) (f 2) (f 3) (f 4) (f 5) = f := by
    funext i; fin_cases i; exact h0.symm; all_goals rfl
  rw [he] at hk
  exact ⟨rename k, (fixed k).1, (fixed k).2, hk⟩

theorem conjNorm (L : Fin 6 → Fin 6 → Fin 6) (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective fun i => L i j) (r : ∀ i, L 0 i = i) (c : ∀ i, L i 0 = i)
    (g : Good L 0 0) (n : ¬ Shared L) : ∃ M : Fin 6 → Fin 6 → Fin 6,
    (∀ i, Function.Injective (M i)) ∧ (∀ j, Function.Injective fun i => M i j) ∧
    (∀ i, M 0 i = i) ∧ (∀ i, M i 0 = i) ∧ Good M 0 0 ∧ ¬ Shared M ∧ Canon (M 1) := by
  have hn (j) : L 1 j ≠ j := by
    intro h
    exact (show (1 : Fin 6) ≠ 0 by decide) (hc j (h.trans (r j).symm))
  obtain ⟨p,p0,p1,hp⟩ := derangement (L 1) (hr 1) (c 1) hn
  have q0 : p.symm 0 = 0 := p.symm_apply_eq.mpr p0.symm
  have q1 : p.symm 1 = 1 := p.symm_apply_eq.mpr p1.symm
  let M := fun i j => p (L (p.symm i) (p.symm j))
  obtain ⟨good,bad⟩ := transport L p p p n
  refine ⟨M, fun i => p.injective.comp ((hr _).comp p.symm.injective),
    fun j => p.injective.comp ((hc _).comp p.symm.injective), ?_, ?_, ?_, bad, ?_⟩
  · intro i; simp [M,q0,r]
  · intro i; simp [M,q0,c]
  · have h := good 0 0 g
    rw [p0] at h; exact h
  · simp only [M,q1]; exact hp

#print axioms conjNorm
end Cap31

end

section
-- LatinRow31

namespace Cap31

def rowMask (f : Fin 6 → Fin 6) : ℕ :=
  2^(f 0).val ||| 2^(6+(f 1).val) ||| 2^(12+(f 2).val) |||
  2^(18+(f 3).val) ||| 2^(24+(f 4).val) ||| 2^(30+(f 5).val)

private theorem row_hit {f : Fin 6 → Fin 6} {k : ℕ} (h : (rowMask f).testBit k = true) :
    ∃ x : Fin 6, 6 * x.val + (f x).val = k := by
  simp only [rowMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩

theorem row_mask {f g : Fin 6 → Fin 6} (h : ∀ x, f x ≠ g x) : rowMask f &&& rowMask g = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_contra hn
  obtain ⟨hf,hg⟩ := Bool.and_eq_true _ _ |>.mp (Bool.eq_true_of_not_eq_false hn)
  obtain ⟨x,hx⟩ := row_hit hf
  obtain ⟨y,hy⟩ := row_hit hg
  have : x = y := by omega
  subst y
  exact h x (by omega)
end Cap31
#print axioms Cap31.row_mask

end

section
-- LatinPerm31

namespace Cap31

def perms : List (List (Fin 6)) := (List.finRange 6).permutations'

theorem inPerms {f : Fin 6 → Fin 6} (hf : Function.Injective f) : List.ofFn f ∈ perms := by
  have hs := (Finite.injective_iff_surjective.mp hf)
  have he : List.ofFn f = (List.finRange 6).map f := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]; rfl
  rw [he, perms]
  apply List.mem_permutations'.mpr
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hf) (List.nodup_finRange _)]
  intro i; simp [hs i]

theorem inPermF {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    f ∈ perms.map (fun p (i : Fin 6) => p[i.val]?.getD 0) := by
  refine List.mem_map.mpr ⟨_, inPerms hf, ?_⟩
  funext i
  fin_cases i <;> rfl

#print axioms inPerms
#print axioms inPermF
end Cap31

end

section
-- LatinGood31

namespace Cap31

def ps (i j : Fin 6) : List (Fin 6 → Fin 6) :=
  (perms.map (fun p (r : Fin 6) => p[r.val]?.getD 0)).filter (fun f => f i == j)

def sixBits (g : Fin 6 → ℕ) : ℕ :=
  (1 <<< g 0) ||| (1 <<< g 1) ||| (1 <<< g 2) ||| (1 <<< g 3) ||| (1 <<< g 4) ||| (1 <<< g 5)

def pMask (t : Fin 6 → Fin 6) := sixBits fun r => 6*r.val + (t r).val

def four (b : ℕ) (l : List ℕ) : Bool :=
  l.any fun w => l.any fun x => ((w &&& x) == b) &&
    l.any fun y => ((w &&& y) == b) && ((x &&& y) == b) &&
      l.any fun z => ((w &&& z) == b) && ((x &&& z) == b) && ((y &&& z) == b)

def test (L : Fin 6 → Fin 6 → Fin 6) (i j : Fin 6) : Bool :=
  four (1 <<< (6*i.val+j.val)) (((ps i j).filter fun t =>
    sixBits (fun r => (L r (t r)).val) == 63).map pMask)

lemma sixBits_bit (g : Fin 6 → ℕ) (k : ℕ) :
    (sixBits g).testBit k = true ↔ ∃ r, g r = k := by
  simp only [sixBits,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (((((h|h)|h)|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  · rintro ⟨r,h⟩; fin_cases r <;> simp_all

lemma tBits (g : Fin 6 → Fin 6) (hi : Function.Injective g) :
    sixBits (fun r => (g r).val) = 63 := by
  have he : sixBits (fun r => r.val) = 63 := by decide
  rw [← he]
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [sixBits_bit,sixBits_bit]
  constructor
  · rintro ⟨r,h⟩; exact ⟨g r,h⟩
  · rintro ⟨r,h⟩
    obtain ⟨s,hs⟩ := (Finite.surjective_of_injective hi) r
    exact ⟨s,by rw [hs,h]⟩

lemma overlapBits {i j : Fin 6} {t u : Fin 6 → Fin 6} (ht : t i = j) (hu : u i = j)
    (hn : ∀ r, r ≠ i → t r ≠ u r) :
    pMask t &&& pMask u = 1 <<< (6*i.val+j.val) := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [pMask,Nat.testBit_and,Bool.and_eq_true,sixBits_bit,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    have : r = s := by omega
    subst s
    have he : r = i := by by_contra h; exact hn r h (by omega)
    rw [he,ht] at hr; exact hr
  · intro he; exact ⟨⟨i,by rw [ht,he]⟩,⟨i,by rw [hu,he]⟩⟩

theorem test_good {L : Fin 6 → Fin 6 → Fin 6} {i j} (h : Good L i j) : test L i j = true := by
  obtain ⟨t, ht, hx, hc, hi⟩ := h
  have hm (a : Fin 4) : pMask (t a) ∈ ((ps i j).filter fun t =>
      sixBits (fun r => (L r (t r)).val) == 63).map pMask := by
    apply List.mem_map.mpr
    refine ⟨t a,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inPermF (ht a), by simp [hc]⟩,?_⟩,rfl⟩
    exact beq_iff_eq.mpr (tBits _ (hx a))
  have hn (a b : Fin 4) (hne : a ≠ b) : (pMask (t a) &&& pMask (t b) == 1 <<< (6*i.val+j.val)) = true :=
    beq_iff_eq.mpr (overlapBits (hc a) (hc b) (fun r hr he => hne (hi r hr he)))
  simp only [test,four,List.any_eq_true,Bool.and_eq_true]
  exact ⟨_,hm 0,_,hm 1,hn 0 1 (by decide),_,hm 2,⟨hn 0 2 (by decide),hn 1 2 (by decide)⟩,
    _,hm 3,⟨hn 0 3 (by decide),hn 1 3 (by decide)⟩,hn 2 3 (by decide)⟩
end Cap31
#print axioms Cap31.test_good

end

section
-- LatinSearch31


/-! Generate reduced Latin squares one row at a time. Each bit of a row mask
encodes a (column, symbol) pair, so we may discard any candidate intersecting
an earlier row. Only squares passing the four-transversal test at the origin
need to be checked for other good cells. The five second rows represent the
conjugacy cases proved exhaustive in LatinConj31. -/
namespace Cap31.Search
abbrev I := Fin 6
abbrev R := I → I
def readRow (p : List I) (i : I) : I := p[i.val]?.getD 0

def candidates (i : I) : List R :=
  (perms.map readRow).filter fun f => f 0 == i && rowMask id &&& rowMask f == 0

def avoid (fs : List R) (r : R) : List R :=
  fs.filter fun f => rowMask r &&& rowMask f == 0

def board (a b c d e : R) (i : I) : R := [id,a,b,c,d,e][i.val]?.getD id

def cells := (List.finRange 6).flatMap fun i => (List.finRange 6).map fun j => (i,j)

def pass (L : I → R) : Bool :=
  !test L 0 0 ||
    let s := cells.filter fun p => test L p.1 p.2
    s.all (fun p => p.1 == 0) || s.all (fun p => p.2 == 0) || s.all (fun p => L p.1 p.2 == 0)

def search (a : R) : Bool :=
  let cs := avoid (candidates 3) a
  let ds := avoid (candidates 4) a
  let es := avoid (candidates 5) a
  (avoid (candidates 2) a).all fun b =>
    let ds' := avoid ds b
    let es' := avoid es b
    (avoid cs b).all fun c =>
      let es'' := avoid es' c
      (avoid ds' c).all fun d =>
        (avoid es'' d).all fun e => pass (board a b c d e)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pass_shared {L : I → R} (hg : Good L 0 0) (h : pass L = true) : Shared L := by
  have g : ∀ x y, Good L x y → (x,y) ∈ cells.filter (fun p => test L p.1 p.2) := by
    intro x y hxy
    refine List.mem_filter.mpr ⟨?_, test_good hxy⟩
    exact List.mem_flatMap.mpr ⟨x, by simp, List.mem_map.mpr ⟨y, by simp, rfl⟩⟩
  simp only [pass, test_good hg, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    List.all_eq_true] at h
  rcases h with (h | h) | h
  · exact .inl ⟨0, fun x y hxy => eq_of_beq (h _ (g x y hxy))⟩
  · exact .inr (.inl ⟨0, fun x y hxy => eq_of_beq (h _ (g x y hxy))⟩)
  · exact .inr (.inr ⟨0, fun x y hxy => eq_of_beq (h _ (g x y hxy))⟩)

theorem search_shared {L : I → R} (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective fun i => L i j) (r : ∀ i, L 0 i = i)
    (c : ∀ i, L i 0 = i) (g : Good L 0 0) (s : search (L 1) = true) : Shared L := by
  have z : L 0 = id := funext r
  have cand : ∀ i, 0 ≠ i → L i ∈ candidates i := by
    intro i hi
    apply List.mem_filter.mpr
    refine ⟨inPermF (hr i), ?_⟩
    simp only [c, beq_self_eq_true, Bool.true_and]
    rw [← z]
    exact beq_iff_eq.mpr (row_mask fun j => (hc j).ne hi)
  have av : ∀ {fs i j}, j ≠ i → L i ∈ fs → L i ∈ avoid fs (L j) := by
    intro fs i j h m
    exact List.mem_filter.mpr ⟨m, beq_iff_eq.mpr (row_mask fun x => (hc x).ne h)⟩
  have b : board (L 1) (L 2) (L 3) (L 4) (L 5) = L := by
    funext i; fin_cases i
    · exact z.symm
    all_goals rfl
  apply pass_shared g
  rw [← b]
  unfold search at s
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp s
    (L 2) (av (by decide) (cand _ (by decide))))
    (L 3) (av (by decide) (av (by decide) (cand _ (by decide)))))
    (L 4) (av (by decide) (av (by decide) (av (by decide) (cand _ (by decide))))))
    (L 5) (av (by decide) (av (by decide) (av (by decide) (av (by decide) (cand _ (by decide))))))

theorem run1 : search (readRow [1,2,3,4,5,0]) = true := by decide +kernel
theorem run2 : search (readRow [1,0,3,4,5,2]) = true := by decide +kernel
theorem run3 : search (readRow [1,2,3,0,5,4]) = true := by decide +kernel
theorem run4 : search (readRow [1,2,0,4,5,3]) = true := by decide +kernel
theorem run5 : search (readRow [1,0,3,2,5,4]) = true := by decide +kernel
end Cap31.Search

end

section
-- LatinEnd31


namespace Cap31
open Search

private theorem checked {f : Fin 6 → Fin 6} (hf : Canon f) : search f = true := by
  have h : readRow (List.ofFn f) = f := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  simp only [Canon, canonRows, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h1|h1|h1|h1|h1 <;> rw [h1]
  · exact run1
  · exact run2
  · exact run3
  · exact run4
  · exact run5

/-- In any Latin square of order six, all cells admitting four transversals
    disjoint outside the cell share a row, a column, or a symbol. -/
theorem shared (L : Fin 6 → Fin 6 → Fin 6) (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective fun i => L i j) :
    (∃ i, ∀ x y, Good L x y → x = i) ∨ (∃ j, ∀ x y, Good L x y → y = j) ∨
    (∃ k, ∀ x y, Good L x y → L x y = k) := by
  change Shared L
  by_contra n
  obtain ⟨M, a, b, c, d, e, u⟩ := normalize L hr hc n
  obtain ⟨K, ha, hb, hc', hd, he, hu, canon⟩ := conjNorm M a b c d e u
  exact hu (search_shared ha hb hc' hd he (checked canon))

#print axioms shared
end Cap31

end

section
-- NoSeven31






open Finset ExtendPlane
namespace Cap31

/-- With three full pencils on the line at infinity the remaining full
    points all lie on one other line by the Latin-square computation. -/
theorem noSeven {C : Finset (Finset (Fin 43))} (hc : Pack C)
    (h : 7 ≤ #{i : Fin 43 | deg C i = 7}) : False := by
  let D : Finset P43 := {i : P43 | deg C i = 7}
  change 7 ≤ #D at h
  by_cases ht : ∃ A ∈ C, 3 ≤ #(A ∩ D)
  · obtain ⟨A, ha, hA⟩ := ht
    obtain ⟨G⟩ := getGrid hc ha hA
    have cancel (B : Finset P43) (hb : B ∈ C)
        (cover : ∀ i j, Good G.f i j → G.x i j ∈ B) : False := by
      have sub : D ⊆ (A ∩ D) ∪ (B ∩ D) := by
        intro a had
        by_cases haa : a ∈ A
        · exact mem_union_left _ (mem_inter.mpr ⟨haa, had⟩)
        obtain ⟨i,j,rfl⟩ := G.onto a haa
        exact mem_union_right _ (mem_inter.mpr ⟨cover i j (fullTrans hc ha G i j
          (mem_filter.mp had).2), had⟩)
      have h1 : #(A ∩ D) < 4 := lt_of_not_ge (notFour hc ha)
      have h2 : #(B ∩ D) < 4 := lt_of_not_ge (notFour hc hb)
      exact (by have := (card_le_card sub).trans (card_union_le _ _); omega)
    rcases shared G.f G.row G.col with ⟨i,hr⟩ | ⟨j,hc'⟩ | ⟨k,hs⟩
    · apply cancel _ (G.rr i).1
      intro x y hg
      rw [← hr x y hg]
      exact (G.hit x y).1
    · apply cancel _ (G.cc j).1
      intro x y hg
      rw [← hc' x y hg]
      exact (G.hit x y).2.1
    · apply cancel _ (G.ss k).1
      intro x y hg
      rw [← hs x y hg]
      exact (G.hit x y).2.2
  · obtain ⟨V, hv, hv7⟩ := exists_subset_card_eq h
    have hp : ∀ B ∈ C, #(B ∩ V) ≤ 2 := by
      intro B hb
      have hh : #(B ∩ D) < 3 := lt_of_not_ge fun he => ht ⟨B, hb, he⟩
      have : B ∩ V ⊆ B ∩ D := fun _ hx => mem_inter.mpr
        ⟨(mem_inter.mp hx).1, hv (mem_inter.mp hx).2⟩
      exact (card_le_card this).trans (by omega)
    obtain ⟨_, hw, hf, hp'⟩ := toEight hc hv7 (fun _ hi => (mem_filter.mp (hv hi)).2) hp
    exact noEight hc hw hf hp'
end Cap31

end

section
-- Tuples31

namespace Cap31.State
open ExtendPlane Finset
variable (P : State)

private lemma meetUnique {A B : Line} (ha : A ∈ P.C) (hb : B ∈ P.C)
    {p q : Pt} (hp : p ∈ A) (hp' : p ∈ B) (hq : q ∈ A) (hq' : q ∈ B) (hn : p ≠ q) : A = B := by
  by_contra ne
  exact hn (card_le_one.mp (P.pack.p _ ha _ hb ne) _ (mem_inter.mpr ⟨hp,hp'⟩) _ (mem_inter.mpr ⟨hq,hq'⟩))

private lemma outX {A : Line} (ha : A ∈ P.C) {p q : Pt} (hp : p ∈ A) (hq : q ∈ A)
    (hx : q ∈ extra P.C p) : q = p := by
  rcases (mem_filter.mp hx).2 with r|r
  · exact r
  · exact False.elim ((pair_iff p q |>.mp r) _ ha hp hq)

private lemma avoid {G B : Line} (_hb : B ∈ P.C) (hd : Disjoint B G)
    {u v a b : Pt} (hu : u ∈ G) (hv : v ∈ G) (hu' : u ∈ P.H) (hv' : v ∈ P.H)
    (ha : a ∈ B) (hb' : b ∈ B)
    (ea : extra P.C u = insert a (insert P.o G)) (eb : extra P.C v = insert b (insert P.o G))
    {A D : Line} (hA : A ∈ P.C) (hD : D ∈ P.C) (ua : u ∈ A) (ba : b ∈ A)
    (vd : v ∈ D) (ad : a ∈ D) {z : Pt} (za : z ∈ A) (zd : z ∈ D) : False := by
  have ub : u ≠ b := by rintro rfl; exact disjoint_left.mp hd hb' hu
  have av : a ≠ v := by rintro rfl; exact disjoint_left.mp hd ha hv
  have l : 1 < #(A ∩ extra P.C v) := one_lt_card.mpr ⟨u,mem_inter.mpr ⟨ua,by simp [eb,hu]⟩,
    b,mem_inter.mpr ⟨ba,by simp [eb]⟩,ub⟩
  have h := lost_eq P.pack ((P.hd _).mp hv') hA
  obtain ⟨E,he,hdj⟩ : ∃ E ∈ link P.C v, #(E ∩ A) = 0 := by
    by_contra! no
    have : lost P.C v A = 0 := sum_eq_zero fun E he => ite_eq_right (no _ he)
    omega
  obtain ⟨he',ve⟩ := mem_filter.mp he
  have lt : 0 < lost P.C u E := by
    apply sum_pos' (fun _ _ => by split <;> norm_num)
    exact ⟨A,mem_filter.mpr ⟨hA,ua⟩,by rw [inter_comm,hdj]; norm_num⟩
  have ae : a ∈ E := by
    by_contra no
    have sub : E ∩ extra P.C u ⊆ {v} := by
      intro x hx
      obtain ⟨xe,xx⟩ := mem_inter.mp hx
      rw [ea,mem_insert,mem_insert] at xx
      rcases xx with rfl|rfl|xg
      · contradiction
      · exact False.elim (P.ho _ he' xe)
      · exact mem_singleton.mpr (P.outX he' ve xe (by simp [eb,xg]))
    have t := card_le_card sub
    rw [card_singleton] at t
    have := lost_eq P.pack ((P.hd _).mp hu') he'
    omega
  have eq := P.meetUnique he' hD ae ad ve vd av
  subst E
  exact (card_pos.mpr ⟨z,mem_inter.mpr ⟨zd,za⟩⟩).ne' hdj

private lemma four {G B : Line} (hb : B ∈ P.C) (hd : Disjoint B G) (hs : #G = 5)
    (h3 : #(B ∩ P.H) ≤ 3) {U : Line} (hx : ∀ j ∈ G, ∃ x ∈ U, extra P.C j = insert x (insert P.o G)) : 4 ≤ #U := by
  have sub : B ⊆ (B ∩ P.H) ∪ U := by
    intro y hy
    by_cases hu : y ∈ U
    · exact mem_union_right _ hu
    have nh : y ∉ G := disjoint_left.mp hd hy
    have he : G ∩ extra P.C y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨jg,jx⟩ := mem_inter.mp hj
      obtain ⟨x,xu,e⟩ := hx j jg
      rw [← ExtendPlane.symm, e,mem_insert,mem_insert] at jx
      rcases jx with rfl|rfl|h
      · contradiction
      · exact P.ho _ hb hy
      · contradiction
    have l := cover_sum P.pack y G
    rw [he,card_empty,hs,ite_eq_right nh] at l
    have sum : ∑ A ∈ link P.C y, (#(G ∩ A) : ℤ) ≤ ∑ A ∈ link P.C y, (if A = B then (0:ℤ) else 1) := by
      apply sum_le_sum
      intro A ha
      split
      · subst A; rw [inter_comm,disjoint_iff_inter_eq_empty.mp hd,card_empty]; norm_num
      · suffices #(G ∩ A) ≤ 1 by exact_mod_cast this
        apply card_le_one.mpr
        intro u hu v hv
        obtain ⟨x,_,e⟩ := hx v (mem_inter.mp hv).1
        exact P.outX (mem_filter.mp ha).1 (mem_inter.mp hv).2 (mem_inter.mp hu).2
          (by simp [e,(mem_inter.mp hu).1])
    have bl : B ∈ link P.C y := mem_filter.mpr ⟨hb,hy⟩
    rw [← sum_erase_add _ (fun A => if A = B then (0:ℤ) else 1) bl, ite_eq_left rfl,add_zero] at sum
    have h : ∑ A ∈ (link P.C y).erase B, (if A = B then (0:ℤ) else 1) =
        (#(link P.C y) : ℤ) - 1 := by
      rw [sum_congr rfl (g:=fun _ => (1:ℤ)) (fun A ha => ite_eq_right (mem_erase.mp ha).1),sum_const,nsmul_eq_mul,card_erase_of_mem bl]
      have := card_pos.mpr ⟨_,bl⟩; omega
    rw [h] at sum
    have g := P.ge y
    change 1 ≤ 7 - (#(link P.C y) : ℤ) at g
    exact mem_union_left _ (mem_inter.mpr ⟨hy,(P.hd _).mpr (show 7 - (#(link P.C y) : ℤ) = 1 by omega)⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [P.pack.w _ hb] at this; omega

private lemma passing {u z : Pt} (hz : z ∉ extra P.C u) : ∃ A ∈ P.C, u ∈ A ∧ z ∈ A := by
  simp only [extra,mem_filter,mem_univ,true_and,pair_iff] at hz
  push Not at hz
  exact hz.2

theorem tuples {i} (_hi : i ∈ P.H) (hs : #(P.grp i) = 5) {B : Line} (hb : B ∈ P.C)
    (hdis : Disjoint B (P.grp i)) (h3 : #(B ∩ P.H) ≤ 3)
    (hx : ∀ j ∈ P.grp i, ∃ x ∈ B, extra P.C j = insert x (insert P.o (P.grp i))) :
    ∃ (x : Fin 5 → Fin 7), 4 ≤ #(univ.image x) ∧ ∃ f : Fin 30 → Fin 5 → Fin 7,
    (∀ z, Function.Injective (f z)) ∧ (∀ z i, f z i ≠ x i) ∧
    (∀ z i j, f z i = x j → f z j ≠ x i) ∧
    (∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) := by
  let G := P.grp i
  let e := (equivFinOfCardEq hs).symm
  let b := (equivFinOfCardEq (P.pack.w _ hb)).symm
  let Z := (insert P.o (B ∪ G))ᶜ
  have hz : #Z = 30 := by
    have no : P.o ∉ B ∪ G := fun h => (mem_union.mp h).elim (P.ho _ hb) (fun h => P.onH (mem_inter.mp h).2)
    rw [show Z = _ from rfl,card_compl,hn,card_insert_of_notMem no,card_union_of_disjoint hdis,P.pack.w _ hb,hs]
  let z := (equivFinOfCardEq hz).symm
  have ext (t) : (z t).val ∉ B := fun h => mem_compl.mp (z t).property (mem_insert_of_mem (mem_union_left _ h))
  have eg (j) := (e j).property
  have eh (j) : (e j).val ∈ P.H := (mem_inter.mp (eg j)).2
  have eb (j k) : (e j).val ≠ (b k).val := fun h => disjoint_left.mp hdis (b k).property (h ▸ eg j)
  have ex (j) : ∃ k, extra P.C (e j).val = insert (b k).val (insert P.o G) := by
    obtain ⟨x,m,q⟩ := hx _ (eg j)
    exact ⟨b.symm ⟨x,m⟩,by rw [b.apply_symm_apply]; exact q⟩
  choose x xe using ex
  refine ⟨x,?_,?_⟩
  · apply le_trans _ (card_image_le (s:=univ.image x) (f:=fun k => (b k).val))
    apply P.four hb hdis hs h3
    intro v hv
    obtain ⟨j,hj⟩ := e.surjective ⟨v,hv⟩
    exact ⟨_,mem_image_of_mem _ (mem_image_of_mem x (mem_univ j)),by simpa [hj] using xe j⟩
  have existsA (t j) : ∃ A ∈ P.C, (e j).val ∈ A ∧ (z t).val ∈ A := by
    apply P.passing
    rw [xe, mem_insert,mem_insert]
    rintro (q|q|q)
    · exact ext t (by rw [q]; exact (b _).property)
    · exact mem_compl.mp (z t).property (mem_insert.mpr (.inl q))
    · exact mem_compl.mp (z t).property (mem_insert_of_mem (mem_union_right _ q))
  choose A Ac Ae Az using existsA
  have only (t j k) (m : (e k).val ∈ A t j) : j = k := by
    symm
    exact e.injective (Subtype.ext (P.outX (Ac t j) (Ae t j) m (by rw [xe]; simp [G,eg])))
  have existsF (t j) : ∃ k, (b k).val ∈ A t j := by
    by_contra! no
    have h := lost_eq P.pack ((P.hd _).mp (eh j)) hb
    have sub : B ∩ extra P.C (e j).val ⊆ {(b (x j)).val} := by
      intro v hv
      obtain ⟨vb,vx⟩ := mem_inter.mp hv
      rw [xe,mem_insert,mem_insert] at vx
      rcases vx with rfl|rfl|vg
      · simp
      · exact False.elim (P.ho _ hb vb)
      · exact False.elim (disjoint_left.mp hdis vb vg)
    have d : A t j ∩ B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨k,hk⟩ := b.surjective ⟨v,(mem_inter.mp hv).2⟩
      exact no k (by rw [hk]; exact (mem_inter.mp hv).1)
    have lt : 0 < lost P.C (e j).val B := by
      apply sum_pos' (fun _ _ => by split <;> norm_num)
      exact ⟨_, mem_filter.mpr ⟨Ac t j,Ae t j⟩,by simp [d]⟩
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  choose f fm using existsF
  have same (t w j) (h : f t j = f w j) : (z w).val ∈ A t j := by
    have m := fm t j
    rw [h] at m
    rw [P.meetUnique (Ac t j) (Ac w j) (Ae t j) (Ae w j) m (fm w j) (eb _ _)]
    exact Az w j
  refine ⟨f,?_,?_,?_,?_⟩
  · intro t j k h
    have m := fm t j
    rw [h] at m
    apply only t j k
    rw [P.meetUnique (Ac t j) (Ac t k) (Az t j) (Az t k) m (fm t k)
      (fun q => ext t (by rw [q]; exact (b _).property))]
    exact Ae t k
  · intro t j h
    have m := fm t j
    rw [h] at m
    exact eb j _ (P.outX (Ac t j) (Ae t j) m (by rw [xe]; simp)).symm
  · intro t j k h h'
    have m := fm t j
    have n := fm t k
    rw [h] at m
    rw [h'] at n
    exact P.avoid hb hdis (eg j) (eg k) (eh j) (eh k) (b _).property (b _).property (xe j) (xe k)
      (Ac t j) (Ac t k) (Ae t j) m (Ae t k) n (Az t j) (Az t k)
  · intro t w j k ne h h'
    apply only t j k
    rw [P.meetUnique (Ac t j) (Ac t k) (Az t j) (Az t k) (same t w j h) (same t w k h')
      (fun q => ne (z.injective (Subtype.ext q)))]
    exact Ae t k
#print axioms tuples
end Cap31.State

end

section
-- Count31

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

end

section
-- Checked31

namespace Cap31.Cover
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def pack (L : List ℕ) := L.foldr (fun x y => (y <<< 1024) ||| x) (0:ℕ)
def atM (n i : ℕ) := (n >>> (i*1024)) &&& (2^1024-1)

def run (cols compat : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
 | 0, _, _, _, _ => false
 | f+1, z, a, b, r =>
   if r == 0 then true else
   if r == 2^1024 then
     let c := z &&& 511
     let h := atM (pack cols) c
     c < 300 && b &&& h == 0 && run cols compat f (z >>> 9) a b (a &&& h)
   else
     let i := z &&& 1023
     let n := (z >>> 10) &&& 4194303
     let t := z >>> 32
     run cols compat f (t &&& ((1 <<< n) - 1)) (a &&& atM (pack compat) i) (b ||| (1 <<< i)) (2^1024) &&
     run cols compat f (t >>> n) a b (r ^^^ (1 <<< i))

def check (cols compat : List ℕ) (z : ℕ) := run cols compat 300 z (2^1024 - 1) 0 (2^1024)
theorem hasBit (L : List ℕ) (i j : ℕ) (h : (L.getD i 0).testBit j = true) :
    (pack L).testBit (i*1024+j) = true := by
  induction L generalizing i with
  | nil => cases i <;> simp [List.getD] at h
  | cons x xs ih =>
    change ((pack xs <<< 1024) ||| x).testBit _ = true
    rw [Nat.testBit_or]
    cases i with
    | zero => change x.testBit j = true at h; simp [h]
    | succ i =>
      have hz := ih i h
      rw [Nat.testBit_shiftLeft]
      have le : 1024 ≤ (i+1)*1024+j := by omega
      rw [show (i+1)*1024+j-1024 = i*1024+j by omega,hz]
      simp [le]

theorem hasAtM (L : List ℕ) (i j : ℕ) (hj : j < 1024) (h : (L.getD i 0).testBit j = true) :
    (atM (pack L) i).testBit j = true := by
  simp only [atM,Nat.testBit_and,Nat.testBit_shiftRight]
  simp [hasBit L i j h,hj]
open Finset

theorem unsat (C A : List ℕ) (Y : Finset ℕ)
    (small : ∀ i ∈ Y, i < 1024)
    (hit : ∀ c < 300, ∃ i ∈ Y, (C.getD c 0).testBit i = true)
    (ok : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (A.getD i 0).testBit j = true)
    (f z a b r : ℕ) (ab : ∀ i ∈ Y, a.testBit i = true ∨ b.testBit i = true)
    (hr : r = 2^1024 ∨ ∃ i ∈ Y, r.testBit i = true)
    (h : run C A f z a b r = true) : False := by
  induction f generalizing z a b r with
  | zero => simp [run] at h
  | succ f ih =>
    have ne : r ≠ 0 := by rintro rfl; simp at hr; exact (by decide : (0:ℕ) ≠ 2^1024) hr
    rw [run, ite_eq_right (by simpa)] at h
    split at h
    · let c := z &&& 511
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨i,hi,hc⟩ := hit c h.1.1
      have hb := congrArg (fun m : ℕ => m.testBit i) h.1.2
      dsimp [c] at hc
      replace hc := hasAtM C _ _ (small i hi) hc
      simp only [Nat.testBit_and,hc,Bool.and_true,Nat.zero_testBit] at hb
      have ha := (ab i hi).resolve_right (by simp [hb])
      apply ih _ _ _ _ ab _ h.2
      exact Or.inr ⟨i,hi,by rw [Nat.testBit_and,ha,hc]; rfl⟩
    · rename_i hn
      let i := z &&& 1023
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      by_cases hi : i ∈ Y
      · refine ih _ _ _ _ ?_ (Or.inl rfl) h1
        intro j hj
        by_cases he : i = j
        · right; rw [Nat.testBit_or,Nat.testBit_shiftLeft]; simp [he,i] at *
        rcases ab j hj with ha|hb
        · left; rw [Nat.testBit_and, ha, hasAtM A _ _ (small j hj) (ok i hi j hj he)]; rfl
        · right; simp [Nat.testBit_or,hb]
      · obtain ⟨j,hj,hrj⟩ := hr.resolve_left (by simpa using hn)
        have ne : i ≠ j := by rintro rfl; contradiction
        apply ih _ _ _ _ ab _ h2
        refine Or.inr ⟨j,hj,?_⟩
        rw [Nat.testBit_xor,hrj, Nat.shiftLeft_eq,one_mul]
        simp [ne,i] at *

theorem sound (C A : List ℕ) (Y : Finset ℕ)
    (small : ∀ i ∈ Y, i < 1024)
    (hit : ∀ c < 300, ∃ i ∈ Y, (C.getD c 0).testBit i = true)
    (ok : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (A.getD i 0).testBit j = true)
    (z : ℕ) (h : check C A z = true) : False := by
  apply unsat C A Y small hit ok 300 z _ _ _ _ (Or.inl rfl) h
  exact fun i hi => Or.inl (by simpa using small i hi)
end Cap31.Cover
#print axioms Cap31.Cover.sound

end

section
-- OracleZero

namespace Cap31
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def oZero : ℕ := ([
0x1f52fd7c00004e68bc0000ca2c5e000013b0af8000328d43c00004932040000ca67698000122f8f40003222c120000496a7a0000c8990200015b379b0001cc4084e000faab87c0010ce1e608000126c018000323b00e0002da1a8e000025ab068000648c2800000936086000191cc50000024931e0000647b81c000ad4ac6400004d5e32000026b11a8000b69b1080021e30c4e00123b3a97000025cc148000654199c0000921c60000049380400016f0838800109420540000903466000049cc4c000026d60b8000647b81c000841643e0006b5142f0000240c0b8000122987c0005ba30280013817c27000a65a216000a530fbac010b1b490c07c0f10a03,
0x26e8370000654985000084be82800004dc66e0000cb0128000398fe8c4001f5609de0010f1fa08000025ba0680006524a38000096ac1000004b740d00016e5104000012d5a3000032960980002dcce5d000025513380006537934001a380c62000e62fa830000259424000012e60a40005ba0db800004c2a4f0000c9ab02800012868200003236c8a0002db744a00035a844e000012071b800009b582e000190ae1f0002128a060000136c05c00032a3028001383f831000a65821600095c7f03c00009a28280001928e300000255a04000012dd03400032960980002db84e6000024da218000657f05400009961ba00019608180002b5da33000398d10b0,
0x3282c7800004f2aaa0000ca0f0000001230110000099e05e0001909a0200016c0d00000108168f0000ad274420007fc300000002437008000120300400009040000002d8be210002b61c080005327e89c002c27f46200257306da000026df19800064a3c1c000099f860000192b5250000263327000064e5494000098a49c000193a2660005461e188002f4611c0000099e09c00019458540000264c27800108a38bc000099f42400004bd60f0000ca7f18000108ad48c000098cc9c00019395230000262927000064e8998001f5874620010f18627000f859f16003873689fc00009a4c28000195fc5300016ea155000012468f000032aac2e00004d14b00,
0xcb1515000013580d400032258ae00004b70e30002131c8b0004e10f8c4002994014400004ebd0f0000cadf380000137385c0008462c6600004dce170000c994878000136f8080000927442000195ce170002119c24000012ba99c000327082600004bee4e0000263b180000b6ed19800270878620014ca0227002bb562388000124cc940003282c7800004f2aaa0000ca0f1e00001383940000329d45e0002dc301100002437630000122f8840005b87020000d1c0231000730fd758003eabf4580000925cba000194189d000027187e80006507c080000921e2c0000492e5d00016e1528000012498f00003286020000bd1fc2700068dfc19000013851c40,
0x9dd58c000190be3d00035a6f360005850e8c4002eb40c4e0030fab8500000270529800064b4474000097223a00004b9e4800016d73450000125c8bc000099e9cc000191b8260002117813000012300c0000093704c0001913a210002117a33000012e44740000973c900002daf60b000a6621188005847eb88000096e054000192f0470000257a24000108e1b8c0000969ccc00004b640d00016de17180001387c6c000ad74c100000496cb5000026933d0000b78aa7800009039fa000196391600091e20188004e07f34c000096e054000192f0470000257a24000108e1b2c00009e69c60001952632000026b01a8000658f1e8000ad74d6a00004d267a00,
0x26a60a8000657a13000009a742a00019606700002b693088000132632c00032c4c7e000049945c0000267b09800065191380005b13550000422604400035b215b0004e08009c00299609020039f400ed005d0acf08800012f820c000090cc02000194581100016e751780015b27c5000009b602e000195f43c00002707280001092b01400009a0c28000193e10f0000267517800109c717000009c286a000192e665000025d715000109caaa8002c288862001759fac6000027345e00006516210000090a9040001965606000024a111800064999880005bcd1780006b46a28000024040f0000642f8f40005b99d4600004b94280000c9b7238000b62539800,
0x32e5e260010f3042c00091d012600001343050000326514c00004b380c000212da0c000013430500003262c3000004d0c140000c852010000b6ce030000d6b88b400004b72640000cafc2d000012d919000032c2ca400123afc2c0009c10213800a52ff8240000973cce0001905809000025cf338000644887c0005b1402600004e06180000c8860f0002514e9c000009a3a2c00004dd2170000ca83198000b7858d4000ada7c120000498e060000c9111780001248be8000324486400004cc44c0000ca17080000b72ca3800128a989800004c78300000ca4e358000b64317000084c8d6c00056d62150010cd03138008b8be85400009b682e0001950a4c000,
0xb78a958000121eaf800032e6590001239fe270009c22318800af6af0c4000092f99000004cb2120000c9a533000012e799c000326ad9000004a0808000024fc30800065c4aa8000846d5bc00004dfc6e0000cb90640000b6dd034001cc88c62000fa97e0b0000272a698000124bc6c00032d29a80004234a7d0000257205000012bd02c0005b6ac1000004a54c80000253c210000b6da980000094ccc000004a682500016dba0680043d108c40024730c4e0025734109000025a1160000127f9c000009ac46a0001960415000026da29800013711480005bc242200004e24190000cb455d0000b7251040000946d960001949e1200035b908a800013588d4000,
0xd6d5c400004f20c80000c9ba0680043cd00b0002472fc1800004dc4170000cabe060000136d05c00032b1c0c00004a4af80000cb4d45000012292280000914d4a0002debcc00005e95e160003467f8b0000094044e0022e5662c000024bf13800065773ac00aed90a1e00004c50a6000026865a800065a6300000846500c00004a46410000cb960e8000b723848000844351c00004a30ab000359b22980001353a10000096d4540001955e6e000211cd9180001390c9400032744520014ca0427000b0a205d000012ef038000326245400004b140c000211b24d80001202a6c000090393e0002db721a0000274a5f0000131ac64000098e8220002de981b0002,
0x6ee75801fc920a380000985420000194ccc6000025e907800065060b40005b9fc9a0006b49f07000025f207800065370b80005b8309a00004cc86c0002b65641000013060b400032942340002ddec17000026853880006586464000d6e382e00004d26350000caf68c8000b7caaa80033d57858001b356836000e3cfd04000012dd034000329251c00004b5608000025ba068000b7289200000966818000193a3160000278346000064ef038000ad99cba00004aa2670000ca6f268003eb4b8d80021e5f458001239fc820000260c15000012bc82c00032854200004234a66000025cf33800064d599c000095e416000194187f000027424e0000650a840000a,
0x6ac1a0006b2e41f0000240500000064190fc0005b84c9c00042394a800002609350000133c92c0003284c9c000423a249000a659d1600058461000000090d0000000487a0100016cca000000121e80400032348cc00004e06340000c8a9310000b6f31380000993c5c00056a4e4e0000264f25800064469740000913cb800019138040002b539220004e07f89c00299588f8002d256619000025e77b80001388864000327e81e0004250c15000026be5a800013639c00005ba1c2a00004decb5000026be380000657e14800084a393000004d4a530000ca8115800012dd0a800032a44a400056de916000027183c80006581944002eb5f4580018a18427000cf,
0xee758015db201c400009b90e200004dd81700016ef60b800013429c400032c315400004ca6cb0000cb8455000012d28480000943410000193640d0002139a8c800398b10b0001f5ad06c0010f1fa000000257505800065049b40005b4341a00004cb28e0000c9188a00001347144000324aca200004d225f000026cd1a8000b69b108001a330c4e000e633a0f000027185b800064a383c00009a28280001935cb7000025cf14800108ad0c800009ba8a2000193846a000025f85b800012b3800000095a0160002dc38300002b5da3300043c5f09c00247688580022e564000000245079800064b5040000097ac1e000192b40a00016dcf07000108d304000009,
0x882e000568ae1f000b0982160005d74a9f0003143f82800004bdc0f0000c947230000130d1a8000099f4600002dab432000026ea28800064e11a8000097e860000193b4660005e9a2160003465f83c0000993c2400019018f000002579058000641e8040005b050000006b41800000024530f8000650a8580000928446000191aa6200016e6d08000012062f000009124ba0001901a1f00021274360004e08109c00299570f800242d6653000027164c0000646d4840005ba041400004b742a0000ca91288000135e3c000009a20280001955c3500016ebe0b00015b7e11c0000917c7a00019117020000248d020001098594800247608580013817e27000a66,
0x733000250f307c000098483e00004c268d000026493680006538938000ad650cc0006b3e466000025f9350004e180c3c005a4d303000004cdc1000002677098000b6fc9a8000847086000004ab4660000ca62788001ff732a0000093c03e0000482ebc0000cb7863000108c5998000ad7c91800004ca0120000266e170000b708a44000099b85c000194b04c00035984330001fefc9a8001f5c061e0019eeaac0004bbe3f160000135a0d8000323f42000004c98120000c9e504000012dd03400032918da0005680e9c00002664360000640721c00009d314000004c9e120000ca6a270000b7aaa8c000ad1583c00004ee61c0000c997060000b76d1b800009b,
0x5ae0002dbd26a000211d133000251bdc3c00671af87000004bc00f0000ca58178000b70d9a4000098706000056cd26a00035952020000133704c00032728cc0002dbe4b50005eb74098000130c8840000926008000194dc1300016e1a2600015af69a8000d67089c00004bd26a0000c9ca330002a3bdc3c00314b1cd400004aa4300000267535000064ad0c0000097c0d4000193b46600035add18000012f31a80003276a1400004bd8380000265017000064f703c0008451ccc00056cf8cf0004a2e627000012f81a80003265c9c00004bd26a0000c99c6200015b7d09c00009588580001948a1200016e13270001093f0040000926008000194fe300003fd9,
0x9000065351380005b8545e00056b1666000359f21b000013081b0000325785600004b744a0000c9821600015ac2198000d67e4d4000fae030f000cf75560001ddd1e85000009bf8660001948c1200016de07b80001322848000327881e0006b43612000025e2078000650e0c0001519e0d4000bd2a4e60000261b730000130e0c00005b7b4d4000423b46600091f6b85000012f783c000329f0d40002da8a30000025ef07800065381a80005b5483e00004c26100000ca65020000133304c000847c8d400056ba28c000026580900006532a300000999826000423c66a0002b5da33000533ba05c00009a5a14000194ea6a00016d4517000012820b80000941,
0x9e0002dc344c0002b5ed350001ace1138000097a4d400019394660005477b878005336380400009b29da00004b18a90000c8c7030000b61e80400084b31f200004bce38000026536d8000b663818000840e40200056d9a1600068edd18000012f31a8000327687000004ca02e0000c9ee078000b6a3998000849f19e0007fdcc4e000025f035000064cb938000097a4d400019338c40002b6fa34000012af0b00003265ccc0002dc264e000211e60f80001309b58000098545e0002db2866000211f233000012fc9a80017ac061e002a9698180000266e0c0000133784c0005b7e4d400042384300000255a33000065313c4000ffb983e00004c268c00002651,
0x8800d3559c58000093c62c000049f40700016d8c1f8000130993800032728cc0002db2a04000026fc0c0000649a81400009a39c40001927a090002b5c8208000125510c00032d863a0002db9e6700091e00188004e0bec2400299bb9d600b3a9c6e60000261c180000653c1a80005b549cc00004c38300000c9ed350000b6ed198000ffdac7800004d54410000249b1e000065558f00000945482000195f71100002708280001ffba1b0000099d4d40001928a4e0000266736000064f49a80005b744cc0006b6f70f000cf6be730000130e0c0000329a4d40002daa41f0000261327000064e51980005b7c96a0007fee84f000026191c0000133784c00032930,
0x200004af82b0000c8bb130000b699094000ad6d56800004e3e7a0000c9ba068004e14a8d80029968058003c843e7d0000257505800064ef0380005b5164400004c264e0000c9d1248001acd29980000973cce0001935608000024b63f80001398158000323e4840002da66250002b5b505800013049a00000959c160001942610000211ba06800584d00b0002eb7f41a00004d2433000026cd1a8000b76d46000009b0c2c000196186f00016e8721800013829bc00032a38a20006b5b635000026be50800013668580005bb885c00004c264e0000c9ca330000b77236c000092f40a0001928a0a00016f163c80010947144000adbb02e0019eb3a2c000d9a001,
0x8000b67c814000094544a0001927a6100035a93210000132c13000032bd61c00004e3a7a0000cb0a3880043cae0b000247bc86c00294c3cab0000253d04800065618580005bab82a000425b66e000026e40b8001ad8006c000098e822000195861600016eec1a0001094da2400009b6c2e000195865300016ea3288002518384c000098f0220001948a1200016db847800108840a8000096b81a0001948acb00016d1964000251c72ac0000969cdc00004e881a0000ca45090000b688820000846b81a0006b72b0e001216971b00095cce99c000095149800004ba24900016da5640000132c048000328d0220002dbea2d0000267e3480015ad5a10000092dc4,
0x6b458500000275e600000651a8bc00009c506000004bdc2f0000cb228a000109323f000009c8a28000194ec6c00091e1d188004e0af0b000552bc42400004c586c0000c9e2270000133a9c0000098d4220001948a4c00016e781780015afb9bc00009726460001963b000000252d300000645b1e80005bc912e000faab82c00087a1d8500048f79a2c01b1a3884800004e02180000c9e3078000b72c048000849f8d200056c58b40000268c38000065af3000005b8d41e00004c78110000ca5104000012da834000329642400056cc8fc000027228a0000653b1b000270578580014cddeaa000024bb3d8000658e9e80005ba148a00004b560d0000cb8b7b,
0x43d4a9f0004336845c00004ce86c0000c8ec7e800013c7238000323c4d800004e22b70000c8f518000012ad1ec000323e80e000a8bfc310005e97e14800012e419c000323b18600004892020000c80d208000129f824000322343e000569e267000027115b8000647aa6400009c6d2c000193f261000025fa3d8001087d01c0021e5745800123c428100102aee280000138594800032a0c0e000048a63c0000cb5e600000b790ad800084a1084000049ee070000c925240000129f90c00084a298000004ea6a20000ca9c600000136405800032a742a00056d18140009c21f18800532ae80400009b15d000004dec520000c831008000b75fb0000084d8944,
0x4d36d20000ca7d098001ace548c000097b89c000193a26600091e971b0004e10e93800009729e20001948c92000027040c0000655f9c00005b989a40006b5b850000024ee010000127b81c0005bb953800004d5e010000248d1e000065648d400084bd48400004c8cd20000cb0a388004e14b0d800299878620054db3e4d00002659090000650493800009c696a0001958ea400016e0c2b8000132393400009928240002dc26b70000274a798000650a840001a3ac86c000e63f8110000264c09000064f1044000099302200004ca61200016df737800012e4c8c00032c741e00004a8ab50000ca3c508000121ba14000329f06000056e48970007d61d188,
0x15a969600000950ca600004a884800016d3f3000043d008c4002475f5d8001385e68b008608de8e8000129f98000032e381000004f2aaa000210e6010000136d05c000323ad5400004f208e0000c8ee878000131e15400009d890a0002d9ee05000025584d000013911ec0005b3f00e00123d66360009c1fe008000136630c00009c2c6a0002dd0c6e000027033800015b6e3c800009da438000190ba0200016cee010000127b81c000adb94a600004d98350000caf5210000130310800009919a40002de14710009c2b21b000532ffc8c000095158800004ebcc00000c947078000131d1a8000099f4600002dab478000025ee270000651e0440005b9bc840,
0x193b46600035a8c0a000628ff0c40033d60a12001b35e234000026ab0a8000657c0600005b9cc1e00004c9e4b0000ca78178001ac8932c00009e419000019234ab00002519040000645c8980005b3a18a0000497a260000c8e9220001ac96aac000096b81a000193a40e00016d6729800012b4120000ad4fcc00018a44031000cf562420000121e9680003225cba0002dc186c0000264718000013250480005b83d8c0000490e000000243d2d0000644b97400084854a0000049263c0000ca18080003eafe0c40021e60c58002d25e40d0000278a06800013ccb200005b4481a00004f14c80000c91a1a0000134185000032bd0a600004d0e340000cafa0c00,
0x48f5aa04004d76893000004e34990000c8e9028000128681400009460100002d9d698000027124c800064799ec00009c6d6c000191f8070005ea2318800346ae8c4000095898000004b380c0000cb680e0000b78d264000843a09c00004e34990000c8e95c0000125d014000324359600004a3008000210eb2700001389264000323cc0a00004a1a8e000024a8028000648c020000843f00e0014cbfe31000b0983160009af77a7400009d8836000190540100016eca6f0000135014000032c2ca40006b5066a000025c205000012ed1980005ba100a00004e42990000c8e9898000128c18c00084a29b800004d56500000c9ba328000b6e1028000092ecf600,
0x196010e00016dba068005d7110c400314a55f000004aa20a0000c9d1248000b6d28000000985420000192e47d0000257a05800108d5930000094a89800004a784200016db5038000129c894000324319000004a1a08000211ba0680048f008c400270ad46c002e6b405c00002708388000647581400009424100001972eab00016cf1278000133c8c000032568a200004b84660000c9f93d80015a7d17000009becb800004e107100016cfc0380043d4b0d8002478819600004e42b60000c8eb55800013c7238000323c42400004cf6300000c95a3d8000b67d198000095e81600019356090000250c02800012868200005b6e95c0006b1f807000879fe18800,
0x128681400009460100002d9d63f0000240d05800013a22e4000320383e000421e6cb0000271b5b0000647e01c001cc88c62000fad2d0f000026db370000137205c0005bc008000004830000000c975058000b74da2400009b6c2e000195865300016ea3288001ff838ac000092e80a000191e60700016d0815000012d703400032915960002da32c80003ff8e55800012d3c64000096b81a0002df2b0e000cf622188006cd4b8d8005a4674fa00004aea0b0000c9a5450000137300800009b9c2e0002d9d60200002419010000121c8840005b3f08a0007fb56250000255905000064e88380005b59cd80000492e5d0000c96c058001acda82c00009a742a000,
0x95f633000212be0d80001312844000320f49800004c1e100000ca3c4280015b62968000096e4c80001924cda00016d8906000012e5198000adb1c2c0018a2fc2c000cf6f21b000ce30181c000094451c0001949ec60000263508800064f91300005b9949800004cfc4d0002b65606000013b483000009de8380002df128d0000274f1e0000135094000032c31c60002debe570002b796550004e0af0b000299bbc2800004d5014000026b00a8000b75e05400009a0dc200004d5c350000cafb198001095f12c00009c04a200004e105000016ec50a0000138d2d400032b1c2c000faab82c00087af21b000a0111bbc017bd374cc00004e34990000c8e9028000,
0x48419c0000949412000191f20700016cb4128001088897c000ffc246a001b344231000e3e974b000012e125800009768cc0002da88850000249c2d000065669500005b51c5c00004e24380000cb5f2b8000b7cb2a8000846b8a60000495453000024bb218000b6e78a40021e8006200123d6a36001921a20680001288a380003293c2000004c681000002635170000b72b09400009444100001936a250000250d04000064dc834000ad91d5600004c92ac0003ff89010000124697400032010c20000483abb0002139655000532d08b0002c2ad05800004dde1b00002630088000641e9300000983c2000019478850002b6bc1a00001341ad400009a386a0001,
0x50832000026920a00010950a7400009ca53a00004e629c00016eab0980001319aa80000994c5c0002ddf4690000269e1900006541a6000009a742a00019524140002b701280004e1000c400299bc42c00004d080900002677178000657a0600005bb0c2c000425241400035aa14e8000139427400009d0d380002dd56850000249c2d000065669b80005bbe8a200004d062f000026920a0000b780940002707f4620014cde68b0015ed82188000134a998000095f016000195f07e000026c60b0000656b1440005bc14de0006b5566f000026bc37800013628580005babc1a00004ad07e0000257a058000b75821400009270b40001959afa0000252e0480006,
0x2f9780005b8a4da001387041d000a665005000012d1924000328545e0002dbcb18000026ae8b800064fba900000985420000194f61300016cd9320000126d818000ad8ce2e00004e17180000ca3a368003eb220480021ee2d1a002802164f0000268c3c8000645d3dc000092f40a000423ca6d0000267c26000064f43c0000095a1e000004d3af400016e33008000120980000032860da0002dc6a2e0007d7880e80043d2444c00009df838000196b6430000275d0d800109888ec00009ce87200004e7a3a00016f53320000127d97c00032d50c8000049b65f0000cb711c00039926848001f5e15180022e21a08004221ba0681f08e4221400009b282c00019,
0xc70c00002563160000648089c0017ae443a000d1c92ac000731041d000013a129c000093d40e000196fa73000210d05a000012fb9b4000329a0e800004e00ce000210d9168000121507800032b6ca80002dbce4f0002100e4f8000122cb80000d636e1800004ddb0b0000c8e303000533c2874002c295e4a00004edc6400002780398000b6682c400009d6036000196225800016f2c3a0001086cbe80000936e1800004ddb0b0000c8e30300034724048001cce451c0026ba0a310000262c27800064bf2d8000094d484000193b64700016d9f230001acfa45c00009510d0000192ec280000257e05800109049180000959c1600019434570000242d00800064,
0xf0f4000329bc1e00004c44100000ca740980015b1e13c00366e203a001c7c8a27000026f028800065089300005b2c12e00004e407a0002b5fa088000133f0f4000099fc260002dc183d0000244e2000006566b940005b52134000424383d00002437008000651613c00247e0c3a0013849a43000026c476800013683000005b7e45800004aec0b0000c9c6140000b73c0a0000099f82600056c185d000024362e8000121b8040005b8b0e0000049185b0000c9a3330000b6a418400009e04ec000195269a00035a3c27800585c1074002eb9382400681224080077f1b886000012d18b0000322fc0c00004ec1190000c8c28c800012af3b400032bb6160002d9,
0xe6c000359012e800012c60300003256c580002da6c09000211d072000013aa368000d640c4e0019eca412000d9b830e800a528525c000099fc26000194844e00016e0f4b8000131e844000329fcd60002dc262f0003fde8348000134b25c000327e87e000048903d0000ca3d088000b6f70bc000849bc08000048062e0000240c000000b73a04c00128870b600004ef4750000c95a6b00001349a68000848d49e001b37121d000e3e4425000012c8070000093e0be000195c23300016cc811800108e80a4000d67a230000048bc3d0000ca6f0880001311040000329d02600056bf206000024a111800064c80180000928446000193a0290002b635730000122,
0x2a4000090f8020004245e000000261e18800065198b8000ff7c5f200004d78f40000ca13728000135eb58000328545e0010f71c1d00091e440d800013b88e0000328c07000004a8a780000ca6f7c00015b8c26c00009df0aa0001966838000027571d0000659a97c0000929c480001960c9300016c0e0f800109bc8e40021e9502400123f048c00135d097c0000138c3e000009cd07000004eae3a0000cb3549000013830d0000327ac5e0002d81c1f000213791c8002a3298480017ae086200004b06070000255905000064e78a40005b68c580005697e520000270f4b800065491e80005b30c0200004cf6130000ca250480001249010000321787a0002dcc,
0x640000cb802b80048f2584800270e243a0026ba1a080057e9b73b000012f283c00032bcc6c0002dc7c310002118318800012d18b0000d62fc6400004de6360000ca3e188000b6e30a0000845f90200004b3e2c000358c27e0000121f30000032bb6160002d9c60e0000258316000064560140005b4fc12000421a646000024db228001ac8089c0036696424001c7f04460000261908000064f70bc0005b8f8620004230631000025a3160001ac5f90c00009a28f2000191841b00002630088000641f3000005bbb616000421c6fa000024d3230000126d9140005b4044e0013849412000a67910e800ce282014000093ea2e000193dcc0000024612000006412,
0x9400009be8a00002dde6ed00087a530900048fc1118000094040e0001916c4500016d9b250001080731c000096310e0001904ac7000024392f0001082a908000092d88a000192f64a00016c593b800012e78380003256ccc0002def675000212bb7880015a4907c0029994824001617061d0015490b1e800013afbc000009d88360002d8524a000024c9030000649f90c0005b2ddc000004d5ee50002b43e260000132187000009d7c3600019658f000016ebb600003eb260480021ee21f400004ef41c0000cb3a89800013bf07000032cf47400056e8e3a00002766160000138e06400032de838000426be82000025680f000012b50a00005bda09400004ba0,
0xd00135d051b000013843840003205cbc000048aaaf00002418000000644907c000840d60600004e42be000027571d0000b7579000000963094000192ec3a000027355c80010966b940021e9582400123f04050000252e6f000064f7970000099fc9a000193e22f0002b40c2f000012bd2f400032b35ca0002d81caf00002410000000644e8f40005b0ac38000049f0070000c98c548000b61f16c000ff158780000493a210000c8f76e8000127c01c000841643e0018a48c12000cf78f09000013c8874005f64244e00004b462c0000ca0023000012fa03c0003258cf40000497c270000c9a31600015b20c2c0000938c5800004a022700016e97528000135fa,
0x8000097b970000191b44300016f110480001268018000322ec860002dea6fa0000270b7f8000659b8000000926440000196723a0002b754320000129e17c00032dc4700010f49a1200091f8546000af689020010886d42400004f0412000027910e8000b68204800009e089600004e00dc0000cb394d0000126a89400032a3a060002de7a010000240c008000122b07c0005bd5ce800004ef63b0000c8d908800012120fc00009094020002d9b80600035b5b1d00048f2d04800270e0cd00000482832000025683400006419c0c000847d04e00004b462c0000c9fd23000012b382c000328684e00004ac627000025a3160000b710930001cc93024000faf221,
0xc8d7318000b74eaf400084158b600004d7cd60000c8590f8004e12a84800299e1118002802123c0000241d1e000012311000005b0c0c600004dbf120000c83931800013604480003217d5e00004d54e10000c8971e8002f529048001a3e140000004932200000cb396b8000136230000032d5c5c00004dbf120000cb5e38000012a119800032248b60002def6550005ea4b09000347c58740038f42842000049ee630000ca3c278000b6f290c00009a28f2000194ea5000002416100000651e8440005b84c5e0004211a930002b67c26000250f4018000093dcc6000193f24f00016e333480001367a0400009b490c0002dc6a2e000b0b880e8005d72417,
0x5b0c05c00004dbf120000c83934000012c296c00009da50e0001933e0c0002105f72800013553840003225c7a000e6490120007d5180400090bc7238020b56ce1600004de6ed0000c8bf36000013100c400032684580002d98443000024b71280006471930000097fe1600004d2eed00016d01138003472d048001cce103a000faa086d000026bc7a00006406004000098f09e000193dc2f00016c0e03800013b82200003266d520002d8561e0000243e2d80015a2b13c00009af9ac000190b21f0007d78f0e80043d238cc00009788da000191ee6300016ebc7a0001080613c000095e43400004c32100000ca9d4e8000b6c182c000ad0383800004a0207,
0x254f15000064ed99000084ce9ca00004d4eb90000cb3c3a0000139144c00009df8ac0002de7a1a00002711898000139115800032db470000426b63a000baf850e80062889a740000972050000193062c00016cbf34800012fd26800032308120000495c450000c8f82a800013b1960000322840a0002d9ea070002113c210001fe71a04000095888c00004b90280000c983160001088089c00299e103a001612280800187e584d00001297024000329c4d200004bf40f0000ca782700015a61180000098ec22000191bc010000262e348000131b8440005b38e1800004bf6ed00002694760000b67f09c0021e9242400123a2e3c0000241d1e00001231100,
0x32d24ea0002defe7600035b357a800013878dc00009d40ae0002def2fa000baf950e8006292404800671434780000483a3c00002462200000b6182e000009b7e2400019072b8000026c0890000642fabc00009aa9c20001912e3d0005eb850e8003468c330001cc951ca00004db8d60000c80e6a800012028000003226c080002d862e300002494020000641c978000d61543400004ef81c0000cb1a2c8000b6738300000936cbe000190622000016ce9038001fe2c9d4000097c85800004cde130000ca08270000b6fd9a8000ad2483e0019ef081d000d99170400071f2b024000093680c000196a879000027331c800065b88e0000adc70dc00004b32350,
0x2637380000131f1a80005b2483e0010f7341d00091e4508000012fd13c000320383800004ea8590000c855278000134fb5800032164ae00004ea857000027712c8000b64907c0017ae603a000d1c8e1d00002648090008b885ac400009db83200004f005700016c3023800012ec91c000097781c0002d92e5d0003fdf14b00001310930000327e86e00004e8a1a0000cb797d0000b70a800000098cc22000194e82f00016dfb13800012c18b0000327f4980006b4384f000baf960e80062923bec000097e1f600004c764f00016ea727800013091f8000320144a00004826000000c85f1e8000b616358000d6badea00004ee01c0000cb2353800013878640,
0x92ec0a0001923408000210e8440003469517c001cc5c1720018a58cf5001923808c002d8ed70300000956014000193062c00016cbf35800012fc03c000329e09c0002d9864600002599060000648095c00009dec38000196a8da00016d031380039924848001f5e61fc00004e04930000c9ed0880001311040000329b02000004ce22e000211f1218000127481c00032dd8720002d9241f0002104f7900001231100000d68540400004936040000c80e438000122c87c000849e05e0014cc8c12000b0b9b47800a008513c00009af5ac0001901c070000277d0e000065899d400009df038000196a8590002b455278000134f13c00009af5ac0002d8b27500,
0x5444824800012e30a0000328264c0002d924040002101d0000015a17134000097c860000191eee600016c1d000001084607c000ad0cc02000d18930c000025fe268000644b8f40005bb652e00004de6a7000f875f43000013ab06c000329b45c0002ddcadb0002131055000013c88e400032d58360002de22380004a0c9510000121496c00032c44700002dce292000212dd908000135dc7c00032c44700002dce092000212de440002a26599000009b357c0001924ca80000258c600000126d10c00032564140002db460c000211c8338001ac9797c000ff5b44e00004a34080000c8e40d000013a5964000329c45c0002de20d9000210e513800012898ac00,
0xd61787a0022e6160e00002589638000127b0c8000097181c0001918e0600016cf70380015ad1830000ff4bcbe000945c60e00002589030000127b018000093dc0e0002db460c0002b5262f8001ad759b8002475d89000004b12420000254905000064d183000084498be00056dd033000027106f000013888e00005b39cbe000426046e0005e97b240000135e1c800032498be0002db3664000212a216000012a83900000960c58000192a24a000211262f80015acb1000000962c9000004b180c00016ce72f800108ec9900017aa9d72003246b0cd00002492020000641a8040005b064be000049f48a0000ca71098000b64d084000ff8009a00094618b1000,
0x255805000064c18b00005b2fe1600004da50a0000c8c306000012ec91800032a6da40002da022900002525060000129e0240005b40c4e000e6214080007d6515600043dcc2ac0140e6b0940000481c1f0000cae70b8000b6d18b000084ad502000569bc86000359fe74000012ffc6400009801da000a8d9411000026d043000064ff1340005be054e0004204871000024be388000126189c0005b9049a00042648270000260026800065b015c000ff1210800004c80a10000c837008000b6490fc00084058fe00004b062c0000c951338000b6cb19000084074080000487c400005e849138000130013400032d182200004da0860000c9fe268000b7a395c000,
0x94fc4c0002dbf49a000024351e800012018000003216480000424386a000025f7268000651a93c00247e2c3a001384a84b0000267c26000064f88440000938cc0000193f01f0000240300000064311000005b85440000048b2400000ca93950000b70d8b40000987c96000194764f0007d6500900043dc7238004d7460d200004c38100000c983160000b65f99400009368c60001918465000024bb318000647196000009cbcaa000196451400016d0113800347cd074001cc4105800004a06270000ca94160000126189c00032bc18800004eea3a000027790e0000b79106400009cbcaa000196fd140005eb8b0e800346898740000945010001f0cb00c0000,
0xb797d0003ebcd0740021e93802000048be3d0000cb472d800013bd0e400032c445200004ee4380000cb180c80015af939800009144080000486a010000c8552d8001093e39c0017ad7d4c00004afc2c0000ca96290000b61887800009824da000190723d00035b681e8000121a90000032a9df40002df0057000d9b950e80071f28048005f6434f400004baa650000ca1b228000127b898000328ecd2000569844b0000263b0880006415384000090cc02000421bc69000026370880006471c30000097edda00004d28ec00016cfe1380048f2884800270e383a0014ca2e4000002436008000644b8f40005b898d400004c744d0002b5e8028000126c8140000,
0x95424000a8a308f0011738b39800012b845c000095c80000004af40b000213293e800012b902c00032d091200004e6a0500002503038000646a8180005bc9cea000426a87300035b667d0000127a808000096381800019206070002137d2b0005332b848002c24142400004a162f0000272e0d000065be8700005bd308600004eba1b0002b7110d0000138c86400032d903200004ed237000213537d0000127d97c00032d50be00004d4efa0000cb711c00043d268480024743410002bdf36ac004d05ab6d8000121a93c00009188800002dd4edb000024fe2f8000128181c0005bbade000004e0cde0000c9ef08000012f88bc00084cd4b600004ebc550000c,
0xda3c80001297090000323e8c600042184b500002685198000651e0440005bbb616000421c70c00002563160000648089c001f5e443a0010f22815000026c9818000640608000009b35ca0001901ce500002410000000641f16c0005b1588a000049ce3c000024f7038000b62c87c001a3e3c3a000e622e080010ce513080001280c44000094b8c40002dbd01b000024d903000065198b80005b99c3c0000481c000000c899020000b704a6c000098882000056cda13000545fa3080001377440000328708a000048c3290000ca35278005332b848002c24563000004ae1180000254c8c000012eb0a80005b5d85200004bcab80000c97a85800012bf02c00128,
0x4824000bd2148600002627030000125a1e80003290822000420612a000026b3880000642f04c000097401c00019276af00016c9713000012fa09800009868600002d93a3d0007d64d0900043c89020003e1e61560098c34eda0000257058800012a646000009758540002daecd400002664098000651e13c0005b7b970000422f424000024c20280006591a580005b7c4d8000422fc0b0007d5180400043dc793000009031f4000048ac1f00016df171000012bb2e400032058dc00004d632a000211f97d0000122b07c00032854bc000048961f00002430008000644516c000848f09e0010f22a0800091f910e80095d284300000968c580001917e09000024,
0x97d8000134e27400084cd40400004b3888000024f703800064cf83000084de4720016121208000baf9504000013cb0740057b95c120000498e060000c833100000b6e90800000975c5400056e72690000256232800065a02180000980236000196ae1f000024111e000064949040005bbb61e000426ba550008791a0400048f271d000009a79ac0001907c000000248b0f00006430884000add05f2000049b4fa000024db030000b7a729800009179b000004de6a700016f6d438000121f08400032df0aa0010f2260800091e53090009afc89b0000092fcee00004a4a070000253c048000b6619b0000094045200004a4a0c0000253c048000b68189c001519,
0x4ec000190bc3a0000254e02800012a18a4000325cc540002de407a0002b4975b000013b531400032b814e0002d93a3d0007d6590900043dc41740000954534000191850f0000242970800012198040005b378d200004c70110000c8e3120000122b0bc00009ba98e0002d9fc2700068e5209000399c704800009e3c3a0022e22e270000259f06000064ad2680005b794d600004986050000c8c8318000b62b17800084a3a2e00056c3023000024de030000651994000009b490c000194706d0007d51a0400043dc49d4000095140a00004bca7800016f18128000128081c000324bc480002dd163400021053120000122b07c000d6cd00000004aa24a0000c97,
0x6b0000642c87c001cc46010000faf1ef80000272b86800013320b400032cb5f000004e950d000026053e800064060fc0005bda86e0009422a08000547910e80071f29af800009bf1620001963f28000027203d0001085e83c00009905da00019186be0000252f2f800065700b800009b894e000421f82e000026e2440000646588c000096543800004b2e0c00016cdb2f8001ac8198400299460100016171208000027961280001271bb4000094044e0002d97a2e000026417680006461b5800009009ac000049165c00016cfc1f800013048fc000098a49c0002da066100073105040003ebcc074005299695c0091134ce5000026ab81800064181ac00009cb,
0x38000048668100002410000000642b0fc00084cb53a00004d36f40000c84e250000120710000032b6dac00056e94100000264208800064158780005b991e800004df2910002b76a1b800629278480033de443a00294a36e20000255125000065538cc00009a446600004d983500016eeb250000122c87c000329c83e00004ce82f0002133533000013910e000009ca4ac0002def2fa0007d50d0400043dcb408000090383800004ea8590000c855810000122c8380000999122000191241f0003fd0b04000251cc0740038f948d000004d78f40000c80c6d000012b80800000975c540002d81c320000272d6a80006415878000090f8b6000420ac5b000026be,
0xe0000124e884000323dcac000049f007000210590f80048f2a84800270424100022e735200000274e21800013888a40000968418000196e2380002135e90000013b696c0000958ccc000196f65500054652090002f48512000009368860001962248000024bb21800065a99b8000094d0be000196441900016f752a8001099515400009cac6e0006b6a8b9000026cd5f000065b88e0001f5934240010f22408000f879b56001d38d2a3c00009425da00004b462c0000c8bf45800013b5070000323e1da00004ac62c0000c90158800012e7838000324f084000a8cb0120005eb8809000013c79200000968c5800019290480000256316000064cabe0000adcae,
0xa00004b060b00068d1a04000399c7b28001f59417a000048ac1f0000cb2f790000120e8840003212dd200004a84660000c88a2d80015baf31c000090303e000196ea2c00002503138000654a4500005bdecaa000facb412000879138c000012b83f800009c65f6000192f24f0000245970000064bda1800009994d2000196bb0e00016d83058002a32a8480017a4691e001f0f1679000026933d0000645f9b00000968458000191846c0000255e36000012d08b00005b38c9800004e45140000c901138002f52d048001a341048000049607a0000ca8b08000012ba82c00032d09720002ddd6e00003580c7280001355af40003203a0200004d56bd0000c8561,
0x8003471f2c00000975054000194003100016d0024000012a88a800032e69580002dbfe310002110145800251681300000982d9e00004cd42d00016cbe1380010920a18000adbb616001f0b069d0000276374800064be02c0005b75de0000049b2040000267d580000649710c000845ec1600056bb00e000545445e00001254bcc0000931c860002dae60b000211de0700015aa323c000094255800004ca6ae00016d7a05800108a8324000094b4860001965643000027344e800108ac028000ad5d054000bd3a029000f85a116001e2ed20e800009c452400004ea63800016d7037800013a31a400009d2ce80002daf2650000254c8c000012eb0a80005b5edd,
0x56af4cd000026a2778000126497c00032cc172000422e40b0002b59b060001ace7920001cc5741800004bae2a0000c9798b0000129e17c00032cd6440002dbb00e000211932500015abd21c000090087e0001925f2200016d9206000108b9a44000091307e0001925f2200016d7205800108c992800151778900014cabcf300002641188000126f09c00032bcdda0004232a0c0002b5d4188000126f09c00032bcdda0002db260c000211d6150002f4bd46000009905da000193340c00016d7315000108e7920002475882000004ca6120000c9eb07000012c79a0000327d12c00056a022700035a972d80001226830000091410e0002d97e27000212f376,
0x3986128c00009cfd3c000193149e0000277c52800064c9078000092400800019394f10000243e2d800064448240000929cf200019120040002b5d1248003986f09c001f5804f8002052fe4e0000264b5a8000132d0480005b7893200004e36960000c9f760800012ca99c0003299d8200004b18670000ca6f268002f46089c001a38f49c000049142b0000249a020000b78214c00084a053200004ce02e0000ca85150000120b858000090d0400002dd221500002411198000126599400009ae02c000191b60600021033100001ad49850002703004e0014cc7e3100121582848021b57822c0f89920e4e00004d82ac0000274f7a8000b6ca8300008475c54,
0xe62c42c0007d61f8680043c6fab400009e3d5400019580e3000026f60c000065520540005ba142a00004d16140002b6c91480001276024000093b4820001920e23000212fb088000135e85800032a908600004a56090000caba0b0000b753854000d6a04dc00004d16140004a30828000628b08b00033d8753e00004d484300002704298000b740a20000098c4d600004ce02e00016e85088000135e85800032a45740000482850000026b80b0000641708000084a4c28000faabe2c00087a1f18800b487128c00009cfd3c000193140d0000255a26800012ee0ac0005b6483c00004920040000c9ca17000012fc9a800032e3e1e0002dba24900068e3f188,
0x13b5070000ade224c000048b8a50000cb8f550004e06e89c0029960458002d24042c000024c03e8000130a83c00009870200002dc8c1000002728700000124949000032da9e400042494420000252821000012978900005b9601000004a62aa0000253a300000b72c8480021e60c58001239824d0000267127000065232a8000096d41a0001949501000026fb28000065caaa80005b9611e00004a0a4a000025a4068000648aaa80008496424000e63022c0007d4c21380095d1f3ac0000990e1600bca5dec8000024982d000065539f800009a2828000195f67100016eaf670000136414000032a282c00004d2614000212fc0a0000136014000032c2cdc0,
0x94562150010cce1138008b90e85400009af82c0001950665000026b10a8000657b19400009a7c2a00019618520002b68a06000012d52b400032c44ba000049d83e000025dd07000064c719c0005b0b1820004226c6200035b184c0004e07009c0029987d020039f2c718000025875f80001347a5c00032da14e000424628f00002512120000125d90c00032e483a0002db480d0002111a648001ad27a24000099645e0001954271000026ab280001093645800009c6240000194de2e000a64de13800584c0270000099f4260001944a2f0000262c0880010927b24000096913600004c329c0000cb82558001092b2940000964a2800004b380c00016f680d00,
0xb6bbb18000093ac0e000193342b000359d047800012bb82c000326acca0002dbae490009c222188005326f05400009af8e200004d8e7000016f0029000013530d000032c1e3c00004d4c340000cb8e060000138786400032d0d380002db4a5f0000251056800064d9034000d6e561c0010f43e3100091ce313800aa4b014800009a2e4600004d96160000ca85198000b7808d0000ada741200004ce24e0000c894100000b615024000099c49c0001909a0e0000270c0c0000644407800128a7cca00004b342b0000c9af240000b6440f800084c993000056d4c09000024e8038000648a8a800009251c20001923032000025c432800064bc02c0005b6d51e00,
0x612c42c0012ba212980001248480000325a0b400004f20c80000c973518000121f03000009180420002daf45a0000270237000064ea8a80005b5ec16000d1ab82c000730df848003eb113e000009b1866000193c4e9000025da15800064fbc8000009654ce000194cf200000258c3380006537934001515fc58000bd17e52000025d633800064c51c8000096a8d0000423c42a000025de06800012a80280003277c56000423ef16000025953380006533c5800009630ce000194de4d0007d57d1600043c6089c003e19086200e085da31000024dd3c0000127e01c00032dc14e0002db14e600002451010000647e01c0005b6496200004b0e0c0000c9ba15000,
0x9cbb20002c25f858001759bea30000273f4f000064c5224000091410e0001965a07000024a411800064979100005bcfd3c0006b3242d000024010f0000641f16c0005b728b6000048a0020000c8f22d800012190fc000323cc8800056ba249000a657d160005847089c005f680646000049243f0000c96a6f8000124548c000092487e0002dae4bb0000272172000064b99b800009238b4000192f60b0005e8e213800346af8c800009c14a6000192d05a0000279064000064b98080000902c04000048240000016c3e0000001230084000ad5e8000000486e62000025d615000064160040005b04400000420a85a0002b49f108001febd82c0029937c4e001,
0x4cb4120000ca31080000131d134000849a1f800004c964d0000264f090000b6a2bf000009c4a4800056ceea800002414720000658c820000092a92e00004d147900016f209180048ec00b0002703898a00004f01180000cac62900001366858000848986600004d9a160000ca318c000013630040000927c420001959a160002123a2580001309938000329941c00004ab44700002598158000b73f134002705fc580014c9c627002bb5fd06000012a6a200000916404000193140c00016dd51500015ad946400009af42c000195f85a0000270237000108dc8f800009c14680001941e4c0000267417800109c801400009a14280001929b18000025d5150001,
0x4a48280005b5f08e00004bba2b0002b5f719000013671bc000329948e00004aa60a000025c305000012e98380005b5e85600056cfc4d00091cc0138004e11f8c40045cad1d8007c93466e0000270a3880006505954000090b47c000049283c00016e0f428000125e0a80000976e08000191f426000212170b000013121ac000099949a0002dc302600002437158000127d0980003227c420004243810000a6583160005846f934000090ccf200004cb42f0000c8561f800109342b400009e45f80001951432000026a31a0000658b9e4000ad9dc2c00004e9ca00000c833028000129cb9000084c652e00004d14790000cb20918004e0c10b000299381f60000,
0x17e0000002453000000122e0080005b3b000000048b8020000c8f526800013860d4000322cc880002da8267000025b21480015a9299c000096c8c8000191303f000024281f0000644d010000ad4b8c40013856c36000a64dd298000136114c00009b302c0002dde816000026832980006581aa8000096c55a00019704c80000264a068000128d0200003293c240004272314000732b21b0003ea6f8d8000093804e002803fa36000024c0138000134c1f00005b8854e00004edaf80000c9e20a000012a8028000327dd8200004aea670000ca6760800012b6304000095d4ce0002dcde4d0005e8c1138003471e82800009c8532000193c419000026080800006,
0x32b4c000ffb2982000049a2200000240c4f000065ae28c000848989a00056aa88c000025b006800012e70a40005b5d12200004b9c290000c9ba328001ad12134000ff5548e000fae1718000cf770538025ded104800009e3d540001920e46000025b906800065230480005be21540004221e1200002788550000648832400009464100001919523000024d2220001089690400009329b4000049c8410000c8d2220001089f90c00299b4c6c0016143a14000026be0a000013638580005b7882800004aa00a0000c9f7100000120180000032148ba0002daea670002126760800012b611c00009764c8000192ea670002126f2680043d5b0d8002478f462002a9,
0x1a040000c9ce070000b6be194000ad5308e0006b4ca670000254b238000653393400151d7e300018a5c447000025f515800012ea91c000327dc5600004a9a470000ca7e268001ad60bb0000095247000004b60290000c95105000108f1134000ad7705600004a82470000ca7e588002516519c000095348e00019472670000254b238000651d284000adbf04e00004bfa310000c9a8068000b6ba99c00084768040000491a040000c9df158001ff1c934001285044000004aea8d000025cf07000064d6038000096cc9400056c624d0003595426800012aa91c00270c2e30002d26d02b000025f726800064e2060000097381600004ba60e00016d5523800109,
0x1364000096a01a0001928e0a0003597706800012a3828000325e856000a8bac470005e9f582000012bbc10000095e8560002da98470002127e2680048fa7a30000096e81a000193848c000025c7070001093f134000ad5004000004aea0b0000c9c202000012e3838000849bc9a00056aa82b0000254a05000064fa9340005b731d800004a940a0000c9e1268000b6ee11c00299d602c00004d28ec0000c9d5238000b6f08a4000094185200004a10f500016d4b238001093793400128d7e3000338db404000025ce07000065339340005b5507000004a840a0000c9ba150000b6bb918000095e85600056b8a47000359f54b8002f5ac038000095e442000049,
0x436000a64df040000132c048000326b11e00004c8c0800002658090000b6d99ac000098f022000194df1400002786460000653e84c000ad7287e00004bdc4e0000c9d1330003eb4c8d80021e87462001239c44d00002671270000652321c000095a81400004b600d0000c97205800109253ec00009e5554000194b00a000025b006800064b5080000090153e000192e40b0002b6590900043d1f0c4002473082200004d8e160000cada088000135f05800032b880e00004a4eda0000cb6e4280001219214000090d17c0002df00a70005ea02188003466e8c40000938c4e0022e56c31000024c21380006569c24009f767c2800004df6330000c9ab068000b6a,
0x3480000986420000190b80200016c0e05000012d90340003205c000006b2d4000000243410000064b905c0000929046000191e64400016dd04f000012148fc00032044160000482e20000211d7248004e06f09c00299804f8002a956d12000024f6038000646a8180005b41c7200004f2eab0000c910528000127e01c00032430840002d99e61000024d70300015a9290800009c722c0001925c430007d61f1880043c6109c00247b4e12005b433c17000026c70b0000641527800009da90e0001957ca0000026c70b00010819980000099663c00004cfc6900016f4b3f800012dcb3800009750540002dad525000025d02480015bae28c00247808620013856,
0x2a000212262680015aaa0d8000095c492000194044f000025b314800064e419c0005b87c620006b4484d0003fd55238003eb85c600033ddc14e0084433a31000026b21b0000646fae80000972492000190280b000025aa06800064a4124000095e816000193564a0002b4150f000013a986c000328e4220002dd7c50000026c70b00015a1720800009da18600004b640d0000c9c8338000b7b8318000ad0d4400016143e31000bae983e000628713480000986420000190b80200016c0e05000012d90340003205c000006b2d4000000243410000064b92a0000090a64a00004e992400016dd0128000120882c0000905c400002dbae4900091e3f188004e061,
0x240005b5308e000424ca670000254b2380006533934000ffd7e3000123dc402000026e67c800012a419c000097a1b60002d9d007000210610100015b73bbc000098a584000191d00700016c5c010001097605c001a3b047000004b60290000c951050000b6f1134000847705600004a82470000ca7e588001ff6519c000095348e00019472670000254b238000651d284000adbf0040000491a040000c9df158000b71c93400084505e800004ae42000002575150000b718934000845509a00004aaa470005eb0b8c000aa5b40ac000097dc9a0001938818000025ce0c000012e88380005b5548e000424cad30003feca1f8000138d164000325c84000004aea,
0x80002b5353b000012f21c40000979cd60002da7a420008795c1600048f0ec2800270b550c010aca05040000257a15800064eb11c0005b7d60800004af42b0000c94c238000b73f134000ffd3cbc00004af42b0000ca7e268000b6a00340000971c4000004aea0b0000c9ca0700010937934000ad5505600004a9e0a0000c9f5268000b6e60dc000096cc1a000192ce37000025b006800064b602c000ad53c140006b3c24d0003fddc238005d7ac124000097548e000193c24a000025ca24800064a591c0005b9bc9a0006b6bf180014a6da10000012ba99c0003299c9a0002daa9040000257a15800064e291c0005b7d52e0007feb0650000256a1c000012e89,
0xc0005b820e200004c166b0002b53d2100067ac00b0003667f512000048b83c0000c8921f8000b6b528c0000922800000048b83c0000c8921f800108b9124000096905600004b4a0d00016d733700001247168000325ec16000faabe2c00087a2118800b9b6811c000099941e00004cfc4d00016e81060000136d2f80000914004000195cc7000016f0b2900015b4295c000097741c0001931c4700016e65078000125e9ec000329f89a0006b52205000027185b80006466438000094488a0004252614000bad5b160006290fbac0033db502400004f10aa0000c90d09000013c404800009e3d540002da3035000026850a0000657b1c400009a486a000195f81,
0x87ab74080095d1f814000094480a00004a340800016cc85b0000138fadc000323316c00004e1eb70000c8d53d8000138b260000323680c000bd3022c00068dfb16000012fea9c000098e822000196981b00016f1f5b80010863ab4000094493400004970050000c91a040001086419c00009c7d6e00019198670000270f5b8000646aa3c000092bc0a00019224050000251a040001086d0180029958058001614423100135ecf56800013caaa8000324346a00004d4e150000caf50c0000b6ea028000096c8c80001918e4300016dd6150001fe8c2bc0000942c10000191782600016cc7510000125d89800032330c40006b26ab300002652090000653904,
0x92487e000194121000035a59090005d6bf0b000314a600000004c2a100000c9e4270000b6490fc000845a9c600004f2e3a0000cb4b518000b6b94080000901800000190666c0000249410000108b980000009170420001911c5a00016d7b0580048eae0b000270adc6c002e6c7c3e0000270429800064640140000941c100001971cc900016cd41f0000137f0f800009c10a60002d9b46f0000266526800064aa9240000976456000193ee7b0002b4dc0300043d4a0d8002476015a00004e30980000c8c864800013cba3c000323509000004e22160000243400800064440f80005bc6130000569b40d000025dd15800064fb9ec0005b3700c000faab62c,
0x251a040000b66413400009c7d6e000191985d0000241108000013a0a6c0003205040000421aaad000027164c0000646d018001cc60458000fad285e0000241a00000065098400005ba790800004d72160000cade388000b7581bc000ffc0a3000004d7250000026c20b0000b784b240000992e2800004ca41200016f90180000125c014000323540c0002da0a2f0000265209000064d42b40005b42d540007ff2f13000cf57e160006cd4c8d8005a48f50a00004d9401000026cd0b0000b6640040000907002000048c22100016cda318001ff231f40000984c2000019494100000269f0a80006584c4c0005b9604800004be80f0000ca6f098000b704124,
0x92a8fc00004e6e740000c8d9300000b697890000ad964240013847c31000a656206000013c015c000327845200004b8c0e0000c999238000b737934000d6ae42400004d0e33000026e71a0000b75f038000096648e000194ce4d00016ec21a0000136d2a800009b9c2e0002dd8ef9000024bb02800064f083c0005bc6cf4000425166f0002b6cc0b00067b1e8c40036658c580032456d23000024d4918000126e0180005b8a4ba00004aea670000ca67268000b71981000009be8300001925a050000268b7d8000649f824000ad9a81200004912040000cb01280000b7be440000849c49c001382c62c000a661d7580058569c240164c4040a00004a24050,
0x253f048000656f05c0005baa02a0004257250000026c20b0001ad84b240000992ca000004e821a0000c9a8068000b68a82000084948240006b7200e0000259a06000064d40340005b9691c0004220a2f0000265209000064d42b40005b42d540009472f13001216991b00095d1eaa8000096e81a0001931e0c00016d5214000012ed118000ad9185000004baa28000025dc328000b72525800009c68f2000194b089000024ac108000130d0c0000322f44c0002da58240002b659090004e14c0d8002998f862003c83044d000026712700006523000000095d416000194266c000026712700010925040000095b09e00004c10100000c975058001092c0200,
0x849493000004a5c090000c8d15400001269110000849c45c00123ac62c0009c2b71b000c911fc340176b3fc4a00004e16180000c940050000b6dd034000847688c00056b14960000269129000065c029c0005b6481400004b340c0000c9b3040000132c848000326d41a00056b92e3000027248c800064ec12400270808620014cd9ec8000024bd3d8000658a1e40005ba0cc600004c8c120000cb8d6c8000b66c81400009444480001927e4300035a8a218000121e0f800032be22600004e28790000cb052980043d008c400247b406c00294afe1c0000259c060000656f05c0005bb306a0004253c84000026b90b0000656f1c40005bac0de00094604c900,
0xa66d408800013ab04400009d75400002d99401000024151000006469060000099f89a000194524e00016d270c0000133f134000328a5c2000049ac01000024dc030000b719938000d64e48800123ac42c0009c2d543000aa50f8b000009a60a200004db851000026e50b8000b7508480000982cfe00004c381000016ea3268000130d04000032bd4fe00004dbe500000cb0a2880015b53a280000926878000195cee10000253904800064829380000949c12000191b20600016cae120001088a904000ffc00680019eb062c000d9a99450000124d0f000032b9ce40002dbc4b4000026655a0000133f1340005b79c5200004e1e380000cb7b3a8000b7c932000,
0x14888620019eda0360019c561030000128aa3c000326c94600004b24490000c9c232800012ed198000846e42200004e8e110000275a0d8000b7c623400009daca400004d06530000cb037e0000b7bd9d4000ade499000123c04310009c2cf0a80001342be800009aa068000195fc33000212da0a0000135185000009ab82a0002ddb8140000271f4b800065711bc00009c10c800004e166e00016ee50b8003eb008c40021eb406c0026bb02bb0000272c5d8000139f2e80005ba9d1400004dcc170000ca81190000134385000084abc1c00004b2ac8000025b1148000b77e11800009a6c640001950a9c0000269f0a80006543850000adc2cdc001382c62c000,
0xc9a8328000b6eb0a8000ad568a200004cc9160000cb146e8000129a908000322a8f20002de44b50007d6011880043cbebb000247b550c00d8d1fc120000251547800064d902c0000963c1600004b242900016db9120000128d020000329584800004a2a080000ca590900015ad2324000096b1940007ff1801000024981f8000640090c0000906d3a00042724c8000a664318800585590c400009b3c6a00004d0a970000268b1a0000657f0cc00084b683800004b220c0000c85c20000012b982c000326691400056db83c000026562580006491be00005b8942200004cce4d0002b6e20e000012c483000032170ca00004ae60b0000c99a4500015b7285c003,
0x760c5200004bae490000c8ca2480001389a6400032349c800004f2e8f0000c8d415800012fb9ec000323700c000a8ab62c0005ea224080081569818000090d0b400019700a700016f184c000109409b800009c04e00001950aa700002773628000654d29c00009ba02e0001953e150002b691300000126d8180003249cd600004a7a61000212930a0004e0c10b0002997ec0400004dcb06000026f4380000642c0080005bb814e000426fec50003598a37000013c029c000326485400004e3a2b00002551150000659246400084725c600004e49190000c9d82480048ebe8b00027080862002a95a80d0000258a24800064a399c00009754a400004b240c0000,
0x6a1010000124c16800032bac68000425f060000025ab780000658294c00247a506c001382fe2c002a6e42338000138fa5c00032b898e0002dad466000025b506800064b626400009da9aa000192e475000025a433000012d28340005b5d416000d1d68360007315f06000012d50340003251c1800004b540c000025b1068000b6ad144000099922c000196280a000025e14b800064cd3100000918114000193b82b0002b7225a8003eabe8b00021ea60f800219c862e0000266a270000646513800009c4d32000191a4a000002429008000640897c000094f41200019130200002b4d445000013b729c000325548600004ab07b000210dc0300043cfd8c40024,
0x7e93000004e487b00016cda8c000012cd14400009dfd140002d9b60600091eb61b0004e0ad80800009bb14000004e023400016e8f2800001386148000adaf1a800004e8e1b0000c836008000b6698040000936c0c00056d8a71000026ec1a0000657c180000095acc000004b56f000016f05298004e15a0d8002995822c00004bc2a10000278053800064f1028000096708e00004bbc2b00016df730000012a8828000326a0900002db340c000211d1300000134f3c0000327781c0007fccf1600002551338000653793400270a646c0014cafa17000024cb4180006588bf0000092407c0001971ad90002b6bc37000012698040000936c0c0002dd8aba00002,
0x6d3b00001261c3000032b798a000048265c0000c85a528000b77db5c001f542c100010f48acb00091f8d000000122c87c000320cc4a000049322000021339058000130a9a40000988c200002de8037000027711c000065ab8b0000093850c000195db0f00016f5d2a8003eb230480021e4102000004d40130000261f08000065803ec000847b92400004e26380000c98e238000b7a346400084c348e00004eb4e3000359f75d000013803ec0003284c6e00004ded190000ca3a3680048f2284800270414100026bf28ad006c69ba0681f9864100400009af82c000191900800002790880000129e90800032e5d9000042196c800002795478000646981400009,
0xc45e000049241f0000cb7511800013a98e000032c78e800004e4a7600021379828000139706800032d6c360002de22a60000267617800065a886c0005bce43400042632190004a3810e0005d7c1074003149382400576a20bd0000269f4f800064049b400009b2624000190361100002609368000641e04c000094e95e000191203e0005464e090002f4868fc0000913c3c000192d4390000273f0d000064bb02c000ad024c600004d93120000c81b030000125a18c000320f0d400004ba2cf0000ca792d8000133d2bc000842407c0010f2080800091e5855800815c393c000097dcda0001945c31000026123a0000131d044000327c05e0002dc44100002b6,
0x86e800013be87000084c694600004e7a590000cb463a0000b6f60c40000930968000193e27900035b2724000012448f800032cb07c00004ed037000213630f800012f89e400032de8ea0014cf121d000b0a44860000130f840000098fc620002d9851e000026f68c8000646b430000093761800004c3e310000c8e325800013379a4000099e0260002da7460000733880e8003eb228e800009dc03800019634fa000026ac5c800013570540005bcb8e600004e6c740002b72723800012bb82c00032734900002d80048000024891f00015bb187c000097a83e00004be27900016f7a3a8004e1c187400299935f200004aaa470000cb70118000126daf800032d,
0x43a00294a1f14000026d060000064fc99c000095e016000193881e000025c914000109061e4000097ec6200019426b4000025c41400006511040000ad8b0420000485406000027540d80006416804000848f09e0013849c12000a6787460005848902001e4e6d46200004d650e0000cb60740000b6fa4500000968c58000193fb12000026915c0000650d33c0000958058000192d446000025780580010910930001cce0c3a000facaa4d000025f92780006517134000097e49a00004c784f00016e6d3b00001261c3000032b79b000004b8ab10000ca77258000126ec38000329f82600056df6d70007d6450900043dc7aa80045c41c3c00004ad4280000cb6,
0x5e80001215398000090f8020002d81e1e000024131000015a480f80040a94c2400219f0e1c00002503458000656b2bc0000924126000195e855000027791c8000659495400009cd472000196ccd20005464c090002f5c6874005f64288400004d6a9c0000cb764e0000139195800032de47200056e5674000027212c800064b49f40000960c16000426883e000024371f0000121f0040005bd287c0000485280000026b28500006521b0000084d84b00014cc9812000b0b88228000129e02400032264400002d81cfa0000277d2d800013bf0700005b1665400004ab3280000caa7320000129e16000009da0380001968513000212eb700003eb258480021ee2,
0x240059fa086600002455330000124916c0005b7e49400004af00b0000c9c40f000012e48a0000848307c0000486ebd0000243c008000b62c004000091848000056c5874000026924d0000651e13c00247e1c3a001384a90e000024fe75800065603ac00009405ec00004b468b00016edf0f0000122b07c0003205e040002de9c390000275b0d800065b6b5c001a3e183a000e64aa120012150908000012f73f8000320248a0000487c010000c894030000129b894000320d4020002d934040003584c19000013862500003222c4a00004858af000024360080006428078000842647e000fa814f50000273d5c800065823780005b06cc600004dbf120000c83c,
0xf8001adaba94000091549600004820200000c862010000b64916c000add7804000049245b0000cb7b2a8004e1c98740029992ca400004b88e3000025dc238000b787a5c00009c8c320001966e07000027760e000065908640005bd00aa0006b6a045000026af7f800065aa12c000092fc84000196421900016f5d1d8001099843000009c8c320001966a390003ff701c8000127819000009670180001920207000213711c00071fc3874003b896412000049b4630000c8ab3c8000128081c000322ecbe000049b46300021130408000131fbac00032a81aa000049e6070000c93c678000129f024000842660000004a6e9400035b007d80048fc307400270968,
0x600004c36100000ca3016800013378b80008480d7400004bf02e0000262c278000b66eae800009b3e1400056c46ee0000259f458000655990000009041ae00004e729b00016eee8600048e8b8200027095802000049b8600000c962248000b60a38800009d6c740001902e630000257a5e800064198e800009d507800004ebc1b00016c35100003468a020001cc9602400242f0c8c004221b3448000128081c0003234c4e000049aa25000210ac21000012f51e4000322ec020000480001000024891f0000b66d07c000097a8f2000191e663000733940e8003eb254a800009264400001967325000027120c800065a10680005b058400004226ee3000026af7,
0x8000138a9e4000329e09c00056984a9000025f1200000130a93c0005b3705800004c3e310000c8e3300003ea880200021ee543a002bdc8a37000027602b800064b12740000956014000193062c0002b587138000129b108000322f4840000496e450000c8d71300015acb25c00009a0d08000049b6450000c8b4318000b762c84000ad66a2a00004986270000c99f06000585cb074002eb43c0a000049c2270000c9624e800012ac0280003260c5800056b0e51000026ed45800064cb3f8000090523a00004942630000c83381800108cd2040000930862000049c62700016d9f0600048e8a02000270e4d5a002d248c0800002654040000132b0480005be0d7,
0x4c7e310000ca136d8000135eb58000328545e00123f1c1d0009c2443e800012c18b00003261c6400004b880b000025d5238000b6cf830000d6568d400004bd09a0000c96320000012f4268000326713200004974430000c926118000b66f454000097f46200019566eb000359a3330005332a048002c2e0918002bda3608008899b104000013c721000009a79ac0001968e3f000024010f0000641a818000090f002000426985600002596320000139d1580003266018000426d073000027411a8000120b88000032d08340002de3c4d000027250c80015ba7154000ffda46e0016122a08000baf93200000130a93c000322f02000004be20f0000ca330f,
0x65b3078000096245000004b460c00016f2b320000139f06800032d28b00006b6fa5600091e4a090004e1c7874005cd45c84000049e6630000c9f4170000130e13c000327f61c00004c84310000c8ac530000125f908000323ccc600056c3433000025e717000012fd13c0005b88498000faf061d00087a552d800012c5928000327c45e0002d8ac4a0000244b01000064170f00005b2403e0007f83ae00000256c250000643118400009e06340001950a76000024c38600006572ca80021e9142400123f1eaa0012b91a520000130d84000032046060002dd7317000026da7a00015af719800009908220001907c5c0000240c0f80006430900000ad7c440,
0x6b06a200009c25909000533c10bc0000923478000190c45c00016c1425000012bb39000009d1034000192b40a00016d830580015a0b8840000956814000193066500016f1d508000138f8e8000ad0ccb8000049111d0000272b2c0000644f8f8000840d4400016149412000baf910e800b9a8a0e000009cb47000004ed43700016f1f188000133b340000099f8260002dbc838000027255b00006538b68000d6cf40200004c708200002642088000b7ad000000090dc020001964e5800016f29410000136c34800032cac340006b6b63a000bae4b09000629c7078000096243c00004b942800016f29750000124f8f800032d28b00002de841e000025ca140,
0x2501a880002c29102400175f2caa000c511209000013c14a0000097102600004c2e300000ca26268000b6ee11c000adc7c540000486a200000cb3d3d0000123100800032b694e0002ded6380000277b2a80015bad3d4000093300200004d7e830000c8e103000109ad8e800299968240016170642000024f331800064fa0140000940c4e000193fa5e000024ac2f0000127998c0005b8684e00004958630000cad8690000b710930001a393024000e67221d001401136a8000134e1f40003213cfa0000484e010000c8622e00015a0a17000009b71ac0001902e82000026da7a000064199dc000099b55e0001911e5c000026f76800006536abc0005b27c7c0,
0x2da7009000358f877000012b11f00000960c580002da024a0000257037000012b99900005b4f08400123a16080009c24a46000533cc0740164c6c148000049d6070000c93c048000b6693b0000093e8c6000569826300002527048000646c4740000923c7c000191d60700016d3c048001085a08c00009b197c0001926e250003fce1520000127581c000323480c0002d97e0c000025012100015a9f10c0031492c240019ef308f000d990a1e0000124787c000328383e00004ce82f00021014278000136e3580003205c4a00004972630000cada7a0000b619b7000009065ac00004804000000c85c10800108479d40000968ccc000191824300016c9f1f00,
0x137a3480003267c580013849812000a650d04000585ca92800009188b8000192c44900016c1452000012cd9280003205c9400004d8ca40000c8b7128000b61997000009005a8000048363e00016c351000039925048001f54343c00004ad80b0000c99a340000b6b10dc0000909da8000049203e00016dc9248001fe0a0400000960c58000191824300016c3c1f0001080b93400009d4070000191cc6300016d5531800012cd1a0000ad0cd7800004983200000c80a14000012a68280003260c580002d982430002101b1f0001fe1a880003b891824001f0a240800187f9677000012c18b0000322fc5600004becb60000c927160000127081800032290c200,
0x4ee2380000cb1f3a8000139e8e800084d761c00123a2a080009c25909000af7c1800000090f07c000196b63a00016f2b73800013a21d400009ce89200004ad67d0000cac65f0000b79e8e8000add29ce00004ec25800068e46090003988db4800009ae104000190783e00016f2b2b000012c41a000032564940002dbae6400021344030000129f10c00032a60a60002d814010000241b1f00015ba511800009ca4c800004e7e1a00016f612c0004e08c020002999315c0025771c560000267c26000064ae01400009c6130000192c400000027440d000065091300000986020000422fc600000267e09800064fd8c40005b838d200004c30100002b58326000,
0xadaf00800009248b6000196f655000b0918040005d7270c800009b3206000191585e00002572340000645d8f8000090d402000192520900016cc2300001086d0100000916804000190043e0000245a01000064458fc000ad3ccc60010f22e0800091e4f09000af7c9ab400cd96b01000004ca8100000256216000064b61180000958858000194429b000026ae4e000108bd91c000095888000004c38100000c98316000108c62240000912c7c0000489a0200016c0e9500001346380000ad66c940013823408000a6656300000121e17800032825dc00004ab8680000259f160000b70d040000d6ac85800004982ee0000cacf2b8000138c16000032d0034000,
0x96d0f60000277b0e000108c8024000099a8260001932c110000266a09800064cc030000ad7322600004a56390000248f1e0000124f8100005b4cdd400004a7609000359d014800771cc074003e1950240020520ea9000024cb030000648089c0005b4ece600004b20640000c93c048001ac5a3f8000095c8d0000191721f0000243b008000644a0800005babdfe000421a4020000240c7f0000647d18c0024793c2400138730ab000a650f0e80001327048000324408000004b3e2c0000c94b150000b64c88000084ce48000004876010000c8071e0000b776bac000844e88200056eaf0c000025fb350000642a9040000904040000190c40200016c922d8001,
0x2142f4000090f07c0002d82ebd000024bb318000641986400009d743200004ec01b00016c35100003ea8a0200021e96024002d271a37000027230c800064a6368000095c0f4000048263a000026c81a8000640b08000084759b400004bae2a00054518040002f5270b4000099f098000193e26c00016f2915800012b911800009604160002de84460000267c26000064f8830000091583e0001942a6c0002b7662d8000124d97000032cb54e00004e26380000cb471b80015bbe9580029945c100016149e12001217945680286ed582c000097601c0001932cb80000259806000108a035c00009b18ae00004ef61c0000cb547a800108c716400009d34700001,
0x72c1d000a665709000c3e838c40000968c580001917e0b000025a330800012610a80000905040000191480500016d33048001087189c000d6bb916000941f02b000025f44b000064b00c40000958c580004220268000025cc07000065a89cc0005b5c0e600004b20640002b53c21000629268480033de6156001b3220e00000245528000013ab154000320a0020002d8b602000210920f8001ac0b8f000009d74aa00004ec01b00016c35878000136f35c000322507400004866200000c9d64a00015b5794800009b79ae000191283a0000241410000064eb250000adb35ca0018a22e08000cf65694800012460100003209c020002d8c45c000210142e00001,
0x4c7800009a913a0002de8013000026250f00001219804000328b022000426ba75000027511b800013aa0e00005bdd4aa000fac9a1200087912040008b9cc2ac0140e6a8ae00004e301f0000252b12000065a486c0005bc3c32000426f23900035b40150000139215c00032740520002ded2370002134e8f0000136aa1800032d746600004bce0f0000ca42088000b7920ec00084d250600004ba0290000cb4c1b8001ffb695400314e603a0019ecaafe0000248d1e000064311700005b051c0000048a65c000024560f8000b60bb8000009148040001903b06000024882d80006431170000ad0ccb80000491006000026d4510000644f8f8000840d44000138,
0xf2390002b4901e0000129499c000097481200004bae0e00016e6d5780015a4f8f800247424100013872a08000027960e800a532ba7c00009badc0000190129a000027112c0000641dabc00009240b00000498c430000c9294e800013802bc0008427c7c000bd2340800068e4e7000001373b70000320248a00004a58430000cb112c0000b61d9140000931812000049b04300016c901e0000133a2bc0003227c7c000d1a26080007325309000771c8a080000990822000196d23700016f242b800109a71cc00009cb0e8000196bc09000025d014800065b687800009158040001903a2100016f7b2a80039929048001f54290c00004d6e9d0000cb2f4e000012,
0x309c000094e8120002d920b00000252909800012e6038000324bd260002de0eaf0002b49f1f00067b2c84800366e209a00004bb8470000cb1f32000012be0a4000095f8160002de7a29000025d715000065490d40005b0452800004828200002b75a000000121b80400032c9cb00002de521a0002135b1d00048f2904800270e382400004f1e1d001921174980001375b80000320259e00004ed2750000c83b740000133cabc0003224002000049ae260000cb7d0e0000b7a604c000097588e0001928e6600016f693a8001fe4f8f80021e4681000123f1224000027791c80006404a9000009b6e5200019076bd0000241800000064198800005bcd44800004e,
0xa8d000027962e000012282a400032b1dac00004898c50000cae49480015a5e8b0000093c00e000191a6ff00002414100000646a894000ad30dac00004804d60000248b2e0000b67e3b8000092e80a000192b84c00002609080000651f0c40005b5f8580006b20661000c52590900067a828c4000095886200004b062c00016e0518800012f68bc000329907c000048acfe0000ca9b458000125f8d000009241640001927842000212d86900039889020001f593d1a002bdf301d005745a96e0000121704c000098fc960001909c0200016c9b0200010819880000d60259e00004db7290000c83b22800012933f4000099916000019274090002108f228000129,
0x9a400032894d200004c263e00002618080000b7339b0000d65f8d000004e4a3b0000c996770000125d01400032544940002dbb2460003598331000013889dc000328956000004bd24b000025f2260000b7339b0000d667c5800205230080010ce53090008b9c7080000095c97a00019012630000249910000064161240000963cd0000191c00600016cb4318001081a804000ff06d7a00004968630000c83c7000001373370000322407c0010f4b01200091d090f0000121987800009264400002d8126d0000242c4d0000134f358000320d4020004203600000024500f000065049b40005b0f1c000004dccdc0000c8901f0003eb298480021e434100025772,
0x39000024f21c800012978900005b025e800004d93120000c81b890000136d3d0000320f072000049e4240000c8901f0002f48d020001a3960b600004932200000c973250000b6282a400084b1dac00004898c50000cae4948001fe5e8d8000098f862000192fc0a000025e107800065049380005badc6c0004247c310002b59f16000250619280000901508000049ba060000cb610d8000b7960dc000840b1ac0006b1f8ee000024ba02800064ae26c00009a606c000194121000016e3e18800108bf0b0000ff40cc200242a30080012ba5909000d35c4bb8000092e81600004ba0290000c99a158000b65e014000ad5700a000049c2ee0000c9627700001300,
0xb0006ec384c800004d8c160000cb0c670000b68189c000848f51e00004a1a44000025d7150000648c020000843f44e00056c84310005e97e618000138c87000009e3c3a00019646190002117b0580015aa685400009c08dc000192e60b00016d55050002a2e89980017a67c580019ed328f0000250d4c0000128c0200005b88862000421fa7a0000270c670000650e8c40005b40c4e000942b88f0000250d22000012eb8a8000324601000042402310002b4fd758001acbf02c000097401400004c622e0000c9d114800109889f40000906c7c00019630980003fe1e18800250611d000009c319c0001943a3100016cc313800398cf8b000433b55dc009a0b50,
0xb0002114a6c800013b0c10000325cc160002daa60a0004a1cc1480043cd18b00045c3057600004aea0b0000cb325d800012ba82c00032d10b000056c443100035aee458001feada78000090a8020001959abe00016e83298001084f8f8000adcc8c800004d9abe0000ca83298000b6478f800084d10b0000bd2c6be0000257505800064e80a40005b554f800004a9e0a0000c9cc3e000012a3028000327581c00056af62b0005459e20800013cb23c000324348200004f12cb0000c918208000128d8200003293c240002df22ab0004a2b21b0002a2fe1bc00009ae57e00004e18350000cabe41000013671bc00032b68640006b43a310003fe953e000532d18,
0xc000095303400004efa730000c9703b800012eb0e00000949524000193ae2a0003fd1a04000251270a80000967018000196e21c00016f1c2b000109a0844000090cc40000196741a00016f6a0e000109921a40000999c5a00019658740003ff4e6c0000136ca9c00032db56a00004b468b0000c8be2e0000126198400084df0aa0016122608000bae53090008b9ca2b400fbb695fe00004aea0b0000c9d0148000b6aa864000097cd2e00004e469600016d4f05000108e608000009028dc00004d4c9d00016d4605000108eb038001515ec56000fab3d050000263d300000133f46400032880620002dd9e860002b541718000131e8d400009b3d0c0002daf60,
0xc814100000b7aba2c0000948c82000195a10f00016f7c2a8003ea8d8200021e952520000486c010000c84f3b00001231170000840507800004d42bd0000c83c1f0000b60b980000092a8c0000049766300016c332e000012f21e000032a46060002d86a20000879140400048f2c848004aee34aa00004e4a570000c98e398000139695400009d30b20002db2042000024ae22800064cd98c000093844e0001917863000025ee07800065911d40005b370c00006b3460c00087a520900048e8a000000090cc40000196724c0000271c2b000065a0a4c00009c25c4000190282000016f572e000013a61d400032df0aa000bd49a1200068d1b47800867c99d,
0x993a16000049ba2900002524118000647189c00084584ee00004bac2a0000c9621f0000125d88c000094f9640001950498000211813c8000133c138000327f02000004bfa31000211831600048e8d8200027093dc400004e841a0000c8134d0000135eb580003205d3400004d3cd60000c8351b8000136ca4400009d9de40002d932200005e915040003472984800485e4d5a00576b48330000275111800013aa0e00005b6387000004a462c000025df070000657ea48000846408a0000481ce00000c99b77000012d1830001a394824000e672c8f0007d50f000000121988000032ce49000004ab3280000ca0c860000131084000084d045400004e4874,
0x16f270f800012559e400032cd10400004896820000248a2d8000b7b196000299e103a0016135e0d002f8d18040039bb2d0480f513204d000004af69f0000c84f4f80001231170000840509400004db8d60000c817340000136d3d0000320cc4200004c6f060000c88f3a800013aa2f80003227c7c0005686a2000087b960e80048f2cab80027041c2400004f2c8f0000c90f32800012b98b0000095d4940002d97850000026f11b0000651f0c40005b60458000421844d000026da7a000064198c80000909c0200019598840002b4dc22800012728b00000988462000191f60700016caf128001089188c000d638cc000175f2a1d000c52535700067a88020,
0x1285e87a00004eb4570000c9f77a000013452e000084648d0001b37181d000e3da61f0000126c05800009a586c000195fe5300016cdf120000129f10c000d6c617000004956790000cb270f800012559e400032cd0bc00004838210000c84b500000136ebd800032228b600056ec6580009c38a0e800532d409c00009b48de000192e86500016cab5a8000138a9e4000ad5601800004bb45b000025df070000b6b516c00009094bc000195cefe00016de55c000108bd0fc0000918004000193146800091f860e8004e0d682c0000901400000190ac1f00016f3d5c800013be9cc00032cfd7200004e861a0000cb5b1d0002518c09c0000948c1200019156790,
0x91f8446000a0083b6800009c847000004ef2390000cb396d0000139fa4800009c346a000192a02a00016c1410000109ab8e8001516c41a000bd70870000027125a800065439e40005b3045800004c4206000025f407800065388b80005b90462000569843f0000262908800064ff0c40005b4c012000424dafd0000276d7c0001ac70808000097741c00019312b0000025e427000064e5124000ad38c4e0018a35c0d000cf7860e800a008b2d40000967c18000193be4800016d735a800012ce8300003277c900002daea2a0003fd46230000134a2d400032560000000487a400000c99d060000b6a88a800084744080000480a2900002417000000b6eb8380,
0x3666d41a001c7f0861000026933d0000645f9a4000095e416000192a22a00016da016000109108b000009904620006b184e1000024ee348000127b98c0005b38c3800004b220c0000c85f538000b768bb4000844044e0013834a0d000a679a0e800ce28306400009e04380001966c5900016c4b610000122f808000ad64c0000004afe2c0000c99514800250a78140000937250000192a2fe000026d87a000064b936c00009b71ac000192ea2a00091f970e8004e0d307000009d38700001932238000025e13c000064e8b68000adc847000004ef2390000cb395c800013b09cc00032cfc820000496a250000cb0d4a0000b60a08000084d5c740010f3680d00,
0x4a146108000126d91400032668d00002da9046000026ef408000137822c0005b6480e000049b6450000c955340000b6ca8a4002c2e283a00175b5240000025514d0000647e1840005bc4c9600004a74410000cb4e7080001380b7000032cc000000049201f0000cb351c80015bb6824000093b40e0001917a6100016f731c00043cd683400247e1d18002bda300800417e59190000136a8d80003298c5a0002db402c0002122240800013210c4000d62fcb000004a900a0000cad51b0000b6d00b0000848845800004c8231000358c209800013108c4000322dc0a0002da7a09000210ee348000127b98c000d638dc6000048bea70000cad1768000b68089c00,
0x840d440000e67321d0007d5a4340000130c82c00009d013600019442100002101419800012a39280003236c8a0002ddb8d6000210171e8000136d3d0000320cc36000049c6060000c8fb228000b74fa7c000840d44000123b6c0d0009c3824600095c8391400009b8e4e0001907c5a0000241b2d0000121e1780005b1548a00004d8d270000c86166800013523e800032248b6000bd35c0d00068f87000000124807c00032cd4a400004bc04d0000c8971e8000b7afbd400009b854e000196f229000026c693800065c01cc0017a69c1a000d1f1a1d000e3d1630800013499e800032754b0000048141f0000c99d060000b6ba8a8000842612800056bb865000,
0xc8b86c8000125d814000845200400004812000000c97b250000b6c93480000982da400004d3ed600016d95148003ebc50740021e6a61c00004ec01b0000cb7530800013be87000084c4c96000049ee410000cb4e258000126b90400032db47600004e5c3a0000272f1c8000b7b98e0001cc6b41a000faf0e8c0011711a040021112c1240000960058000194863100016cbf768000136ac2c00032309dc00004c00490000256085800065793b40008438c8a00004958240000c90113800398dc034001f5e083a0010f20c020000259a34000064a88a80005b0509400004db8d60000c8171e8000136d3d0000320cc0c00004da4a10000c84a0f0000122f8f4000,
0x9e1c3a0016136f200000274d25800013af1540005b3b5c2000049ef090000269428800064e91180005bca4ac000421f2ee000026d1768000648081c001a36a41a000e67348f00135d0816000012c5124000328893000004a5a600000ca7a350000b7211a4000d65665000004bce4f0000ca161680001311040000845b0d200004c10100000c97c3a8000122a008000320f8800002db184a0009c3840e800532d82e00000977490000192e42a00016d4887800013544a00003256896000049eec70000257205800064ee8380005b3e40e00056b2b140000270187800064ce128001f56981a0010f71a8d0014011925000012ee19400032518d000004d227a0000,
0xb29690000b76ca9c001f56a81a0010f714870000260b0f000013060b40005bd30da00004cda4b0000cb5e70800013ad06c00032cba1c00004ec01b0000cb2f1c80015bb48e400009d2c6200004e32190000cb5a0d800109bd9d40024769c1a001387181d00135d1a04002bf52b81c00009dfa280001917eee0000264118800064613b80000980062000191c714000026028580006568bb40005b4044e000bd7341d00068dac65000398830e400009d0136000049a4060000cb5d2a8001087688400009d7c360001967274000026a0280000653592c0005bd5dc20006b1ee960000255a25000064e195800009c2560000421f2ee000026d1768000648081c0029,
0x8004e00004c823100016d8332800398d5034001f5e683a0026ba10fe000027791c80006407000000092b048000196003400016f32000000139a8e4000ad1653e00004c6adb0000ca8b870000130c0e000009de472000196729b000212a87000043cd883400247e10d2000049c6060000c8aa318000b71c1b4000840514800004c52820000c84e5200001230900000840c0c000004954630000ca18368000b619964000099c426000193fc4d00016f5f2b8001096cb4c000ad25c400014cb5c0d000b0b860e800aa48c96c00009deda400004efe1c00016c49368000127281c000324f4c20002d958e0000026a17f00015a2f994000096843600004ef61c0000c,
0xb90680048fc2100000098713e000195cefe00016c14028000129cc04000325287c00004bbe660000c94f1500015a0bb8400009358b40000493e210000c8db0300010819b340000902c000001913e5b00016c4a0d8000126b018000328a5840002d8be3d0003fc3510000628d58340033de641a00004f341d0017d90706800013c22e0000093cc4800019516e000016f2f3200001384bfc00032cd4ac00004ebe3b0000c8f9060000122597400009138040002d9f40700035b75010000120b808000090d4400002def23900091db8068004e1c313c000090386400004c164f0000c85970000108ac89c0000990462000192c44f0000260808000064be09c00009,
0x8c820004246c4e0000262635800013148440005b31082000424f24b000546ab4d800c3fba2bc0000925c08000190ac0200016c1c208000126e2140003273c1c0002d938210003fd633300025181b3c00151098d800004cc62d0000c96c958000b64b8100008406c00000568ae4a00002554158000646dc100005b06c000004212a200002b4590100034614bb80000956ccc000191245b00016ebb5a8000136ab00003e1dee1e00bb5ca40d0000278406800013cd0740005b4186c00004e08fa0000c80c200000121833400009068000001912e2000021056700000138c29400009de4720002dd425e00002629368000650b0e400009ce536000425cefe000879,
0x4078000b720844000849a89c0006b266410003fe0d1380001286820000323184e00004a1830000024bd02800064868200008431e0a000049f8450000c9cf148000b7873dc0008432506000d1a62410007320e4d8006296fb5c00648d782600004c4aa4000024d8190000133184c000323a00e0002d9b6060002b641088001fe9990400128b002600004c4a07000024d8038000126d8180005b9042200056a464100035ac92800048f0b13000009894c000004bd80f0000ca410880010891904000adb206600004e1d01000027131c0000b66210400084c1ca0000bd4306b000026dc2a000064919040005b8e096000425522f0000260038800013331340005b4,
0x46200056bd6d10000276d2a8000653184c0005b90462000423dc2f00068e16870000132043800009908620002dbd4ef000024ff248000128109c0005b98c2600042482310002b5ec178002a30c188000097f4c400004c003100016ce6208001099ca6c000ad8d81000004f20050000253f048000648c0200005be483a00056e6e55000358e5208001ff1c12c00529c051600004eec1c0000c9d06d0000b78732000009e6874000196ec1c00016f131c0001fe72b14000091247a000196263800016dcf4900010960c0400009c1ca00001941d1100016f131c000108e6248000adb0d06000bd1cc4b000026e75280006491b04000098a54e000049f8610000c9f,
0x25800064690180005b4e8120004214809000024bd228001ac8089c00299e083a0016121c0800187dba5c000012bbae0000096608c0002d97eee0000255d858000134b4280005b3880400004b204600002599060000b68090800009660180001920427000731ac068003ea8793c0000989c7a00004e8e820000ca42088001081f1680000906cb4000048785e00016c55148000136349c00032185fc00004d48fa0000c8922d800398d4834001f54481000219f2e8f007fa251368000120a08000032b342c0002dc8231000212b74080015a8122c000d656e0c00004ac11400002563858002a3730c4000097a8c40000499e410000cb6d2a8000b73504c0008490,
0x80002d8b0fc000024910200006430900000d60c07200004a04440000c8c4088000127b904000321603e0002d99806000358332b800012aa07000009c44b0000196be5700016ed929000108ae91c000d625c400019ef041d000d990f0400071edc9e800009cec740001969c09000024fc03800065b68e0000adc64a000004c6e34000025f1178000653d12c00084cb8ac00004e490e000027603a0000b797bf800009aad360001966c1a0000271387000013921d000032d5070000426ea39000baf870e8006288611800009561700001917e490000266a16800064d00b00005b884620004218481000025fd34800013350b40003288462000421c61a0000260e,
0xf8001fea7ad00000960cca000192b037000027430d000065abb840005b5c8860000484e43000024891f0000b6bd1a000270e483a0014cb48e20000255371000012cc1a00005baacd000004adc7f0000c8031200001204800000320f8b60002d89af400035ac96b800013aa86c00032c994000004e24190000cb672b8000b7b1160000d6ce4ea00004df4500000c8ee120000125f908000323dc8200056eaee1000cf7900e8006ccd4834006484693400004dc7270000c83e2d0000120d968000090f0bc0002d8aa9a000026c69380006430b3400009a91f4000191245b0005eb870e800346892b8001cc6d1fc00004d78f40000c8146a0000120180000032278,
0x8000192980c0000257e05800064e682c0000973c520004229e61000024cc03000065ab0e80005b25c4000042050d40000243c2f0001acb9004000092780800019028820000243310000108eb0a8002996ac1a001617288e0014011605800012ac1a0000320503600004eda770000c830340000134ebd0000320ccea00004e9c750000276d3b8000b64b8800017ae4c3a000d1b4868000026d87a0000640a2080000913948000048c24000016c30340000134d9a000009b61e80002d866570000259929000012d011c0005b25c40000e67221d0007d5a80e800012d48340040a4659e00004e9a190000275e3a8000b62a9a8000099e4d400004cfa1300016c921,
0x1082a8300000970c1c0001927ccd00016c9213000012ac898000095f0560002d93e5b0007d5ad0680043c8c020003e1e4c1600004b923b000025da070000b6a889800009565c400004d92e10000c97513000012be1280012843410000a8b5e00000024890f0000641c95800009a6de8000190be210002b7445f8000121dbd800009b55800002dea8820000245f10800065b0b84000093ddb6000049f80700016f713980043c86020002476c41a001f0f34c900488a4b24000012a982800032758ce0002d98211000025fa07800065108c40005b308ea00004ebe1b0000cb6d7c0000b6709a4000098dc22000191c627000731ac068003ebc9b9400009c1d2,
0x4c84110000c9f75c0000b6a4120000093040a000191d64500016c352000010945ca0000ad5ec4600004a04070000c995370000137822c0003266c94000faa1a0800087b8c02800012a415c00009784f00002de424100002672258000650cb8800009a69760004267224000024e303000064998940005ba386a000420682500002435100001ad9f804000098e906000049b6060000ca4208800109ab8e8002c241c1000175f2008000027920e800af6db9640000949c0c00004a740900016cc124800012610b80000949c2200004a740900016ce1248000127189c001516b81a000bd22d21000026b68e8000641da2c000096140e0000495c790000c99f06,
0x65a009c000092ec4c000196ba3b0002b67f268004e0d703400299458d6000049f8610000cb134d80001373a9400032d38a000004a50410000cb240c8000b7ad9cc00084ca0ac00004e5a3700035b6d358000125e98400032dcc70000fab5a0d0008791804000a01ca32800f4092a2800004d7ec00000cb27290000136b8c8000327110200004af60b0000c9c91400015b95b6400009afd80000196946600002455330000124916c0005bd8cb0000fab6a0d00087b8a1f800012f72e0000322fc4a0000486a2a000026ce520000b6711180000966c180001920318000024497d0000122c8080005b4084e000d1b5c0d0007339706800013cc8740045c43c4e,
0x56f00730007d5b80680043c8643c00009838d000004867030000ca18728000138e388000328651600004b84460000cb7d898000b710840001516d81a000bd21a8e000f878d24800013218c4000322fcf400004d14790000c8c232800013924640003238c9200004c044900002643188000b68089c0017a6e01a000d1a0cfe000026a74f8000640a07c000093d03e00004dd6e000016c173a0000126b1680000927c42000191b606000210336f00001353a7c000320d440000e636c0d0007d507040007c3c88ec00009c8032000193ec98000024e010000012ba8a80003238c4e0004240105000024d70300006460260000093084e00042482fb000025d84a0,
0x126089c00032b487200004eaea10000275b0d8000b79206400009cf4e6000196c1190005eb8d0e800346860740000943810001f0b74ed000026f07600006460844000097e81e000194423100016cc21700001293844000094e8120002d9c21100002679348000654f3c00005b38c4e000e622c080007d5b36500043dc9b24012ef9247200004e2692000027731c0000b707130000097b61e00004cf02f00016e1828800013b211800009d98ac0002dc330b000026210800034686820001cce6558000fab609f00002435100000659ea900000905c40000196b631000024e1138000654b4640005bd7da800004836210000c82483800012f01340003221c7a0,
0x191383d000731b0068003ebcba3c00485448d000004878f9000024562f0000b75590400009385f2000049c40600016ec96900001386c04000325281600004a9e2a000213391e800013c01cc00032d5dc2000faf221d000879af4e0000139f84000009d002000004e8a1a0002116c000000121e084000325ec40000048ba020000c829008000122e808000322283c00056b18b90000241b2c0000135b474000320f042000423364a0009c3900e800532d80340050046898000049f8450000c8bf23000012bd02c00032884620002d984760000273d39800065924640005b38c980000497a450000c90113800347c8874001cc41862000049c2270000ca961880,
0x659698400009cfd76000423f40f0002b611178002f5368b8003e190c620074e48e790000267526000064e41200005b5dc82000049b6260000c998230001ac5fbb8000095761600004d2d0a00016ce223000012cc830000324048400004b300c0000c8507d0000122c808000844084e001383660d000a67970e80058487928000096853000004b022c0000c9dc23800108a3014000093e40a00004a7a2600016d582500001202800000320cd70000048ac5e0002117a23800012ad19800032648d00010f71a1d00091db41280001349b8400009ac5ca0002d8605f000026e3938000641c17c00009608c8000190ba2a000025c9070000644b83800009be16400,
0x4a74410000cb39888000b717844000849d89800056c3861000026dd2800006499c440005b83c20000424fa130002b635278004e10104400009794d600004bdc6d00016c3930800013389ac00032c95d00006b340650000256858800012e40a00005b3004e000423468b0002b6d167000013398bc0003258c580002d9c06b000025ee17800065c8b280005b58058000421c6860004a2f27680062910aec00009e060e000194341000016e74690000127ca7800009c65320001927261000212180800015b3b04c0015179d3c00004966d5000024e8308000b707840000849f42600056bd08e0000250765000012d8b300005b87020000423d6ab0000253530800,
0xb7b418400009df43800056e2641000026ab70800065a73840000935c82000196da1a0000271c0c800065a306400009d1c6e000426e638000879ad0680048e8d0200057be5194009a0c8d12000026dd65000013b5b5c0005b8cc22000424e82f0002b61c5780001354c3400009394820001966e9b000212150800015b1c044000d69c4d6000e63f626000024df13800065aeb980005b3943c00004e92370000cb6d6b8001ad19844000ff9cc5800004a04270000cad5858000b717844000849e05e000e64390b000026dd280000649d3980005b8f0220004241e2f0002b67135800584feb3800009b98a0000192671100016e2f088001093e84c000ad85646000,
0x9b6643000024e3910000129c9100005b51838000049f2070000c995148000b6e50780000905000000191200400016d6c5c800012bf02c000ad7401c000a8ab043000026d38e800064bd18c000090e6380001932468000a65b70680058488c3c0000983a1e00004bdb0f00002678178000b70b0b8000095213400019438ed0000262208000250db034001514491c0022e71a550000260e940000130a8000000987020000426587d0000261508000065a021000009ce40a000049c2060000c8f3038000b79295c00084db4aa0006b696e1000024d20080001319044000323840c000426ba74000a65b70680058484034000094645400004e741a0000cb5d0d8000,
0x6a8a68000848704a0000497e050000cb265a0000b6a79240008488820000faa240800087b99250000120bb84000090d4400002da9efb000026164d8000640514000009a9a42000422aae10000243510000064b91000000909040000048aa020000c8871e800108cd1a00021e4441000123f341d0012b9b03d0000129c8940003237012000049f845000210bf77000013208c400032309dc00004c00310000c8e34b800013418cc00032668180002dda2ed00021101138003ebcd0740021e4383e00004dcefe0000c8140a80001375b800003205cc6000049885a000024db030000b619b800000902c00000190be3d00016c3510000347cc874001cc43c100021,
0xb92280000cb2b6d00001396bbc000095a4fa0001902e5d00016f4a6d000013b50dc0012844410000a8f341d000e3db18b8000138aa9400009be99e0001963479000210bb05000012d1c2c000323054a00004a66410000cabf1480001363b00000843685200004d8e830000c8e6118000131986c000098e4220002d9ee41000358e12180053289020002c2e301000004f250b000024e3120000128089c0005b2ec5200004b470b0000c8c17a000012003d0000092247c0002d9b45d0000256c2e800012c619c0005b38486000e6210080007d7930e800a52dc3300124b911f000004c1ccf000025ed878000133c0bc0005b859e400004b920e0000c99a340000b,
0xcf830000321283c0002db92d6000026f74880015ba525c0000990462000193caf4000026336d000109b50dc002eb6c81a0018a7341d0014011019800013460d000032bbca20002dd56330000268c19800013760d00005bb24da00004866200000c9d210000012eb8a800084ce4da000049dc75000026fa6b8000647b90400084d5dc200123a34080009c3926f8000120a06c00009db4ee00019060df0000243309800012e4a440003225c400007fa32080004a3930e8007c2d73e0000098383e00004ce82f00016c14278000136e3580003205c7a00004db4f40000c833278000134fb58000321283c000048be3d000210351000039889020001f5e65de00004,
0xe9170000caab258000129d1d800009d3036000196810e000212c9818003ead38340021ee303a00294a2f19000026f253800064aa9380000985c20000194c41e0000266416800108b51e80000957458000192ea960000266216800064bf02c000ad62842000048a0070000276d0e0000642a00800084668d00013835e0d000a6785460005848c02001dd39642407e9f1008e0000250785800013208c4000323090c00004e941b0000c8d685800013000c40003238d9e00004ce2130000c93a300002a2dd0340017ae281a00004f32810000240b000000641aca400009164ba000426566b0000264118800064f29ac000098006200019466da0002b72d05800012,
0x649c000093b08a0007f82c4500002551728000640e91400009b1a4e000190c49f0000242c4f80001228008000320e402000420101e000024090f8001ac4c970003146c41a0019ef0a1b000024e1430000655c3340000926528000195ec73000027571d000065961cc00009ce47400019696f0000545aa068002f5c587400500458c000004d6eba0000cb565d000013931d000032d5c7400056e5a130000262f25800065029f40000988420000426825c0000245f2e000012300080005bda8b80000489280000026b476000064d0a9c00084df0ec0014cb540d000b0b8a218000129d024000322403e0002d828e10000275d1e800013b006c0005b0ce4200004b,
0xa41000024fc228001089b2040000968a1200019558e1000024d5030000649d2c4000094ec1200042120dd00002529498001ad84b8800247e0c3a001383700d002e450626800012181340000925c7a0002daaa4e000026170800006531078000099905a000422d43f000024604f800012310080005b0c404000048725e0002b58a2b00001343ae000032668d000123f0a1d0009c1b426000012fbae0000322c04e000049e4240000c93634000013348b4000328e2240002dc43120000267c2600015b473f800009628d00001955ce2000733830e8003eadb034004ae41c1600004aa2e50000c81333000012cd92800032af9480002d94a4a000026db2a0000646,
0x9700005b3f08a000e67361d0007d5a5030000129d028000097c860000191e20700016ce3030001089d824000d62ddb8000049e2070000c933128000b671890000094044e0005697b27000024382e8000121e0040005b354b8000048a85c00002456010000b67e114002c2e603a00175b4e7000002662690000133e1a80005bc4874000049a24b0000263a088000647181800084d38120000497c420000cb180c8000b7be8ec00084cdddc00004e4c190000cb391d0001ffaa98c00009a85b8000196dab5000027260c8000659801800009d5836000196301900016f42398001adb90e00038fe143a001dc36a09000024fc22800064581e80000938c0c0001917,
0x100000ca6c358000b6011ac0000922cb800056f02570009c11b04000532d68b000009ad226000196fd0600016d598c800013208c40003258a4e00004d189a0000c97c58800012ff8c400032830d200004c2e10000211833280039884820001f56d9580026bf0c1e0000260c16800065a640000009d74360004263e4a0000253c21000065b21580005b524580000497e960000c94f3d0001ad928800000953cf4000196b49b000027562a8000659497000009d306e0004270257000a65a6068005848db2c002ebe315a00db64b084000024e3030000647709c000093cc480004216e600000254e3d0000645e88000009538f4000191aa02000024020100001245,
0xb80000960858000192024a000025d123000012eb0380005b4f084000e67141d0007d51b040012f8d427c00009a757a000190264a000026eb938000640e830000095b094000190c40e0000253c668000644c97000151e143a000bd23423000024f752800065a736c000097e4d4000196aa23000027731c0000658b95800009c9cb0000426ae2a0000249710000065adb9c00009ce834000196ea1c00016f135f800012ec0a800032db0380002de6a1a0002131c0c800251b186c002ebe103a0018a2360800135daf1c800013aa86c00032c7dc200004d409b000026a80a8000b79d15400009cf0ac00056e4a200000254e10000012a79e80005bd689c00004c36,
0x2404200000651da900005bbb1c00006b2a292000027111c000065191a80005bd92280004260c6a0000277a7e0001acad27000009c25c4000192ea37000026f48a000064ce12800299e6c3a00161210660000255534000064c819800009554cc00004b346800016dd02c00001260bb800032b0dec00004cd2cf0000c9d3320000127fc4c000327681c00056dfcf50007d7990e80043c84a94000093280c000192500f000027220c80006498090000ad3047c00004870be0000c8e1898000121c2f800032ad9f400004b20fa000025d07a8000b769bb8001f5e2c3a0010f232ee0000258205800012d10b00005b2fe2a00004de9140000c8f8770000127fb,
0x325c04000004bae2a0002100e7f8000120e3d000009000000001907a21000210962b800013209340003230cc20002d93a5c0004a056120000125e11400032af9ac0002d8b21f000b09a6068005d7c93200031446010010ea4a60000002433100000642c890000092403e0004266a100000257223000012c082c0005bd086e00004e9c380000cb791b800012482c800032bd2280002defa730007d79b0e80043cd590800009a34f000004b24f90000ca913d00010857024000093b52c00004a020700016cbd2000001205c9c000092443e0002d9ea5c0000244d2e0000122a0080005b3f08a0010f70a1d00091dba5700095c830c000009d74e8000195501,
0xc80d700000b76db58000ad545f200004db0f40000c9720f800012d10b0000325d45400123f2e1d0009c1a63e800013108c4000328a06400004cc4130000ca0e080000133a12c00084908220007fbee47000025465c00006500178000095197000019474a5000024b8210000649188c0005b40a3c00004ac42c0000cab6848001ad20934002c26d01a00175f088c00169110280000130792c000323200c0002da06270002113a030000127481c000324ec120007f95c6500002575250000645e3c0000098a03600004866010000ca41088001086e08c00009b7d8e000191ea450009c1a706800533c9a38002c24587c00004d78f40000c80c2d0000124b08,
0x5bc518800004e34390002b4590f800584d2834002ebe683a002e6a1c380000272b1c000013a50dc0005bc685800004bb0b2000025da070000b6a18e000009c9d300001939ef800035b2f000000123000800032c94ae0002de5887000026bd7800006596868000d6dd40400004b36870000259f060000b7bd0e4002eb69c1a0018a72e200000257110000012ec0a80005b2dc4000004a9ce10000268d3d0000b66a90000009090800000484e5a00002433008001086dc4c0000902d16000048905c0000c8912d0001087d914002476941a001387321d0017350f1f0000120b880000320e49a00004b3e0c0000c85f2f00015aa7ca000009af98e00004aee0b,
0x24c17700006562c840021ee643a00123b5060000024d522800064ac8a4000095e8d0000192c5130000259f160000645b9500000915c80000191aa450002b57c19800012a20a400009560d00002db06650007d5b60680043dc32b4004ae4347c00004d78f40000c80c798000134d1f4000320a0fa00004898020000c83c1f00015a07164000097419a0001912c3e000026f959000064e83340005b274b80006b0ac87000026be6b0000642c87c002706d41a0014cf086d0000261673800013a0868000327dc1e0002dc42100002b40c250000125e114000320f07c0002d81c3e0000248688000013969d800032274b8000420ac21000025f70780006510930,
0x1cc6e81a00242f0608000025b404000012dc8340005be19180086d4a20d000027848b80001331038000095e056000193166600016e7c3500015b8d0bc000091583e0001965ed7000024e901000013702200003240c0e000426ea790000243c008000655f3000005bd3c7000004ebe730002b77a1c800532dc034002c2e184000004ae020000025d7150000b65b9280000960cca00019178200000257010000012eb8a80005b3544e00004ac4f000002583328000b66e114001cc6a81a000faf341d0014a50c1e800013131b40003253c540002d86a6d00002424008000642b9680005b264400007f8370300002609368000641e10c00009d8e3e00019506580,
0x277e2b0000653904c0005b8709e000423fabb000025fa07800065108c4000ff8a04e00004a60600000c8bb300000125618c000323ec4c00056c6cb500002685038000122b07c00032054800002d95c45000212e5950001ad1e478000093044e0001948411000cf517040006cdc92b40061f6ad3a00004aee0b0000c99114000012e88a4000845853800004aa6290000258a340000b67fa7000009bbdd800056b030c00002642430000655b1780000902dea00004e6ab900016ed37700048e87820002706e5f600004eea390000c80c010000127d108000327f4d80002d81c390000276d2d000013c00700005b1588a00004c389f0000c8590f800346870200,
0x95c8d0000191720b0000254f05000064ca88000009c80f4000193ac670002b4bf61000012a7978000095c8d00002d9f431000025821600006480908001f546c100010f720080000279790800013938ec00032cb9f600004ce84b0000cb402a80015ba39d0000098d80800004860010000cb802b8000b71d844000add30ba000048081e0000c856038000123100800084da11200004d36f40000cb691b80053288820002c2e603a002a9350050000250313800064feaec000097e81e00019442310002b6283780001368a18000328d9ca0000481d10000024a4228000642cb80000848f1020000497e2c00002501138000b72104400247e603a0013821c3700,
0x25574c000064928c40000940c0e000191424300016d2b048001ac6b430000097f4f800004c423100016ce32a800013071400000983c960002da746000091d19040004e0d2a3000299e4de000004dac870000c8622e0000b7969d0000098ac9e000193e86d00016e7425800109a0bc000009c91e000004ec05700016f6a2b8000139612c00009cd0340002def876000879aa0680048e8935c00009d4836000196ea3900016f2d528000131c12c00032d48360002de5e1a0002136a3b000251920f4000090e944000195f2d400016f472c80001314178000098a4220002dec105000027413b000065b415c002994401000161356ae00154b970e802d8f2817800,
0x95ec1600056c4200000027410d000064b7194000095ec160004244465000026f678000065210c4002706a81a0014ca3408000b0b9005800013108c40003230cc20002d8c45c0002100c698000122e808000320a0fa00004898020000c83c1f00015a072780000930e4a0001902c1a0000257005800065108c40005b30cc20004203a5c0003fc5633000013b90e00003232c8a0002dbf2450000263c2780015a2c87c003666ac1a001c7a30c70000263836800064064a80000913004000190783e00016c0e1f000012023c800009074b80002d8ac6d000026df63800064560900005b1643e000e634a0d0007d51a04000b9bc943000009884620001918430000,
0x6c992d000012ebb3400032274b8000d1a1808000731b106800771cd324013939301000004b68420000246220000064b6430000098049e00004c843100016d7c058001ad5a0c40000930e18000195de57000027213b000065a106800009d387000019634570000272f1c800109bec4c00247444100013836a39000027541c800013aa86c0005bc7cac00004e82560000277c2a8000b7ad22400009dc8380001965e1a00016f1b8a8001095a0c40000930e18000195df130003ff5f1880001281a2c00032ad2260002df0057000a650d04000584dc834005a4e180a00004e42b60000c9fd3a000012ee194000328048400004bb40e0000c95d160000b6b8118000,
0x741c100013872008000027920e800a52db824000099b45c000196a81e00002435008000640d8840005bd7d0e00004b3e0c0000cb471b8000b7911d400084dc4aa00004e52560000cb8039800398d7034001f54591600004d6abb0000cb3d4f80001209c5400009aa9760002de84570000276c1b800013b68e00005bd6c1c00004b121e0000245901000064c503000084df4e6000fab5a0d00087918040008b9c98ec00009c4cac00004e301900016df213800012c18b0000327f41600004ac42c0000ca2107000012c4998000329f098000bd21a0800068daf8180001366bfc0003204cc600004a64610000cb133b0000b62f10c0000930886000049c6440001,
0x6b68e80015bb1960002eb6d41a0018a714660000267c350000658d12c000098685c00004c441000016f2f77000012d112400032cb0340002deea2e0000267417800065438d00005b035260000481c1f0002b77a1c80043cd703400247e5c1a00004f321d0017350f348000138c9d400009c84320002dbe4f0000024e013800064c13b40000968858000423fa5f000024e0138000654bbb40005b6885800042442d2000025c8070000653e1300021e4341000123f1825000027571d00006409b1c00009ae638000190bc9f0000241a000000642c87c0005bce44a00004eae3a0002b4992d0000129b938000099c81200004ce81300016dd06680015a4e9700024,
0xa1654000a8b384a000f85ad06800814882380069ae60b200004bda1a0000275d2a800065070e00000949d24000194e85900002678178001fe86820001286bc5e00004c74110000cb4e0d8000b78c9d000084d11ec00004d76c00000cb544b80001320a18000323007c000049824300021361060000122c87c00032cb8340002de941b0002132223000012e50a000032ca4ac0007fee273000b090c040005d6d88340045ce6d960093a4944c000027780e000065a586c0005bce03600004e7e760002b7271f00001369bb800032cada400004e92010000249e02000064e20a00005b00ce800004ad27d0002b74a1b800012c48a0000322247c0002daff2100002,
0x5d0100006414160000090f07c0004201c3e000025433c000065463800005b158840000496c42000024bd228000b62c87c0021e4381000123b6a0d0014038b280000139710400009d00aa0002dc5c73000027273a80006519180000092d0c6000194704500002503138000645c9140000954414000196485700016cfa210001ad208440021e6b81a00123a1c7c000024a291800012618140005b600f800004944050000c983160001aca89e400009c44f000004e321900016d5a76800012f52dc00032a44f40002dabe570000264118800064b10b0000d65d4b800004dee710000cadf31000013b6a2000084290400000481c400000c8d3118000126a91400084,
0xbc6400004dd8e00000c8b7200000130a93c000322f40800004870010000c800200000121c00400032224ba000569aa5c00002456010000649b8240005b2fc84000421f8450008790f0400048ed903400485e6196005c8c923800002526188000133f84c00032bfd240004245c330000276c11800013b68e00005b8c8c600004829030000ca388600001320844001a36b81a000e67248e0007d517738000127b294000328b88400004c406b0000ca320880015afb8b80000951970000194005e000025465c0000651d1cc0000927230000192042c0000256a058000655b424000ad9049a00123a20080009c1b42d00001357a7c00032188b80002d8191c000024,
0xc6c000013af86c000848b9ea00004dbe750000275f0d800065b6b5c000848c8740000492c5a0000249d020000b697c38000094e21000004a7c0900035a6d14800012e4044000097701c0002dce02e000d9b930e80071eda034003b8424aa00004c5c4b0000c93a610000127301c0003238c4e0002da7c09000358ae728000130a93c000322f0020000482ee50000c8dc100000122f008000322443e0002dd42dc000210f52280048fc9874002706c95c0014ca2e1d000025af068000648d978000095c8d00001917631000025831600006460a8000009b7df2000191b423000026c0610000645a00400009274080001926e250002b4e12180039889020001f56,
0x5800004bac2a00016d6916000012a60a800032724b80000486ae50000ca9e43000012610d400009265a00001927460000212bd780003988c020001f56c91a002bdf26050000250386000064fec30000092e02000004cda2e0000ca3c180000b65c814000ad8049e00004e4e3b0000ca36860000125c014000327b8da0002dcf26900035a2186000012ae118000326248c00004aea5c0000257b058000b6e5124000d68888800004e26590000c989220000138988c000094040e000191684400016f732c80015ae512400128908620022e22408001215b10680095dcb874016f09202000004cec130000ca364d0000131d8440008478cee00004edc380000cb4,
0xf80006426950000098d09e000192000700016cae228001082b008000ff0753e0000495c450000c86281800013653fc00032264b80010f3740d00091d070f0000122c878000092403e0002d8264a0000244d4e8000134dbd000032158040004203a000000242a0f000064b61280005b18a0600004d94ff0000c8992e0003ead88340021e46810002577208d000027927a00001213a8800032b087c00004854c20000cae28e00015a5d8c4000093440c000191dcdc0000240e0f80006479890000ad305dc00004800f4000024891f0000b66d430000092e00a00019402650000256c05800064d00b00005b888620006b1c243000c51b50680067a840b00000953,
0xe80000484ea20000cac21e8000124807c0003283cda0002d854c2000212e28e0001fe5d8d8000096805800019444250000253c210000655a8d80005b6805800042484310003fcc13680001201a24000093fc0e000196f81c00016f291b80010826bd0000d636a1800004970050000ca014e0000134a8d8000325b0160002db402c00021222188001fe7090c0045c4481000242b6a110000267417800065111b40000990862000423e42c0000250386000064fe82c00009720ce000193410c000025a21600010910b4800009720ea00004b12280000c958050000b6e6038000ad9f0980013821a08000a65ba06800ecfc607c000098553e000190264500002490,
0x6800013109300005b2e4dc00004da8360000c9a0160000b7118c4000842fc9e00004d7cd60000c859190000122600800032bb112000569f463000024c918800012c18b00003235c0c0002d9502400021126118001ac80908002eb6c41a0018a720ab000cf51b04000012d7ba400009d003400019012b8000026d87a000064062e000009a6de8000190ac37000026bb48800013a4b500005b2403e000bd2220800068db12c8000133c0bc000327f5da000049fe2e00002522118000648089c0008480cf400004bac670000c95f05800012b10b0000848849e0000497a230000253b68000065402d80008488c6200123a20080009c1b20680090bcc32c00aed91d,
0x200004efc1c00016c564f8000125e914000321643e00123a1c080009c1ba06800a01c58dc00009c9832000193daf80000260e7c0000133a1e4000090247200004dd0340000c80a0f8001093c0bc0015144810000bd35e79000026ec700000645b900000098549e0001917a200000254e10000012a79e80005b3562a0000497e63000024e2138000b67e114001a343c10000e63640d000e3f9b6580253b230f800009af1e8000190184f000026185e800064142f4000090f07c0004201c2100002599740000644b15c00009db54a0001913a5c0002b456278000135f358000321643e0010f36a0d00091f92568004e08483400009e491c0001922e6d000026203,
0x8004e1c9074002996dc1a0030fa122c00002641188000646104000009904860000497e2f0000240e0f800064508140005b4bc12000422022700035ad3430002506b0c00000956568000193fe2c00002600188001087193c000099c026000196d85500016e0e2a8000131712c000ad4e8c00018a35a0d000cf793648006cc8d8a4000095a416000192c2580000243a2c0000121e04000009d0076000196925800016c9e1f0001acc0af4000095a4160001956d21000027271f000013959600005bb4ddc0010f21e0800091db9698000124a8800003209da60000485e200000c8891f00015a064700000925408000190980200016c3c1f0001080706400009df43,
0x4a34080002115c1600015a6fc24000d68882000004d469e000026ae4e0000b6bf8b0000842fcac00004e06b00000c97d160000b66089c0012890862001c7de70c004bbe453a80001390880000094e04a000196ce1c00016f120c800109ab8e8000d6d086600004a880a0000c99f060000b7910ec00084d9d1000004cda2e0000cb681b8001ffaa0bc00009c88ea000194da2e00016f471b800109b8c5400009bcd16000196fa73000c53930e80067adb40c000090d07c0000486a2000016c0c728000124c168000320f07c0002d81c3e000024862b800013b6a9400032274b8000420ace500002432008000640dba0000092187a000190783e0002b4590f,
0x2a32017c00009e315a000192245f00002792470000648d17c0000944010000193640d00016f9a648002515a0d80015157d0e00004dd4510000cabe53000013818d000032b68a200004db6320003597d160001ff4c1f00029990462003762064b000026df0b80006581ac00005b3844e0004233a620000267417800064892380000946810000421be270002b59f160002f51128000009c703600004f321d0000cb260c8001090c040000ad7c02a00004e0e500000ca0f080000b6fc83c001519bc9a000bd48431000cf6975b0000128923800009468100002dafc2c000210df3c80001381ac0000325f4580002d9c2270004a201310000133a0bc000324491c,
0x2dbe20f0002127007000012d7834000325360a00004e2c790000ca914b80015af403c000d69e026000d1c303000091e4073800012ce9080000976a28000193002c00016eef4580015af33f0000096746800004dde8b00016e1808000108f7b5c00009df1cc0001941e1000016df807800251380b80021e90462002571869d00002613080000659c2740000984c2000019682760002b57e160001ad69a18000ff7f978000048a0020000cae7528000b7429c400084274b800056e704b000026e752800065429c40005b258b800042682760005ea005280001309840000329b45c0002dbf27c000025f107800065381f0000097a01e000194f0130002b618180,
0xb691354000095c8540001961216000026516c00006585860000ad49cc2000e61f6450007d5484d00086715af0000095c0160001933e0c00016dae560000128e020000326c4fa00004ae02a0000c9861900001244078000326281800056b9850000026d3280000136a94c0005b73c520010f2b44a00091cea3c8000129590800032a382c000048825100002586170000136f05c0003262818000420d03d00035a91310000124693800009244080002ddf27000021295060000136b05c00032b246400004e1235000212970a000532a3928002c23ec8a002a9458d600436aa84f81f4b83fb700000984c20000194da2e00016df90c800012ab2d400009c99680,
0xfa9b6ea0008798b0680001290820000329595800004a380d00002521040000b72c0340000947154000194a22e00016e742e80001260988000329d85e000d1bf24f000730cb4e00001280094000094ac840002dd1c8300002442370000136f05c000321987a00042522d300002641188000648e028000096b81a000193042c00016d21138001ad4a81c00009b7c2e0001952e140009c1e6278005326d914004ae6317200004eb4c10000ca1f5d8000139eae400032884780000493e040000ca746e0000122b07c00032269b400004e34790000c89f0200015b3b1b0001cc66c94000fa94a0f000026910a0000645f1380000930c1a00004a42080000ca511700,
0x15a490fc000ff8a4a000004dfe700000ca3e008000120180000009090000000484e0100016c561f80015b218440029962c94001613d04f0012b8dc738000136c144000322fa4800004cee4e0000c8c3830000130d0c0000324ee0c00004c30300000c93d308002a31593c0017a564e200004cfe300000ca1f1b0000132e0c4000842f89a00004ce012000025e2078000653c1380008430e0a00004c34300000c93b828000130c0c0000324f4c2000fac544f0008795a250007c27611401c8ba9d4400004d32140000cb091a8000b75ca300000921c3c00019578170000269149000013701b800032a6428000425ea14000026ef370000657b8c8001cc7a09e00,
0x195b071000026da0b8001087e94400009b682e00019200f2000026d801000012490fc00032b682e0004220625000024e131000064911380000958c920001967c3a00016cce1200001267894000ad49cc2001614564f000bad952500167e5e07800009e19180001944c1e000026f819000065371340005b8a4e00000493f060000ca3e0800001201b18000091587e0002dc861100068df827800398c5b58001f53310800004e3f1b0000ca261900001244078000328a5f0000049205d0000ca3f7c00001246be000009240ba0002dc82110005e98c25000346f307800009e19180001944c01000024691b8000132a0bc00032170040002d88201000210000f000,
0x12a3134000099a9aa0001930649000210d019000013838c800009c306a0002d9a4ff000025337f8000129b0940005b37cc200004a66ff00002536128000b671018002708d49e0014cb16d900002510040000648009c0005b34048000049a4250002b5236f0000128598400009478100002dbd4de000027157e80015a929e8000097acf400004bdc7900016f0f428000122146c00032c45f0001384684f000a658c630000128009c0003234048000049a4250002112365000013c9b7800032a64a000004da8530000cb174c00015a92ad800009a65300001961e750000278e1c800064478e400009441bc00042622f80009c22c27800532ca1fc00009cb5e4000,
0x4cd2130000ca19180000b62e22800084770560006b64eb50009c194250005326da900069a7c5c000b4f53c10000025ff4e0000120d8000003287c200002dcdc4d0002b6467b8000136f85c00032bd43c00004df032000212490f0000135e0000000909c3c000194122d00016ef51900015bc216c00009bfca6000191be600000253e21800109c3230002eb8ec9e0018a316c60000275a608000650f82c00009cb56c00004bee300000cb415d80010910aa8000099445c0001921e2400016c560f8001093a200000094ec4c0001921e2400016c536a800013b4318000321583e0006b4ec6c000a662a27800584ce1280061f2946400004e18350000c8cf540000,
0x4802200000940c0e000425ce18000026800a0000647e86000009a0028000190920200016d03038001ad7516800009480be000196045a0000251e2f800065820d0002473308a001383364a0014a5f07d8000128810c000322c81c00004a6c7a000025381280015b6490c0000951014000191640e00002581058000659d3fc0005b5392e00004e407a0003fecc3880001341be000009b842e0001951c5100016f042980015b680c4000099b85c000194886a00016c8c2d800109892d4000adb542c001c7b384a000ee0cb0b0000137385c00032a505c00004d98160000cafb170000136485800032bf4e200056d32100000265c6500006591084000095dcb60000,
0x4784f0015ecae27800012a3b2000009980240001920ac8000025a406800012d199800032e09180004220e6100002536310000648e38c00009c24dc00019714c800016d21040003991e13c001f5521b200004920fd0000cb3903000013ab384000844141a00004b96c8000025d0148000b6838140000934940000049b40600016d1c32800012e419400009734900002da420800087a352780048ead128004ae3d24e000049ea4500002593388000136a94c00032bf02c00004dce35000026ea1a0000b77f0a000009705940001948c10000027230c800065ae2fc0005b96c240006b714f6000026d529800065c63d40021e36c8a00123b2a2e000026800a00006,
0xa401c00009ba82e0001956607000026e70b8000655a82c0000974e2c00019650a800002449540000122521c0005bcb576000bd15c4500068d9322800012ca9280045caf88a00004a904a0000cadb6b0015db0dbc80000985d1000004d00b60000cb415d8001088002c0000970c500001970e1d00016e5409000108d7230000096c51a0006b23c35000026d115000013488d400032b4cdc000422690500002727830000649e9080029966c9400161468bf00002538048000647b10c000093dc0e0004223c820000244041000012212180005b4803600004e72fb000026135c800013108400005bd043400056f210d000024225c800065c93200024764c9400138,
0x7e110000c9e0170000b73c0bc000d691a4800004bc80f0000ca75260000b71f8bc000099b4d800056c929b0000263f258000652bbf00005bc002e00004d28700000cb057d8001adc205c00009a64a600019600fb00016f864600067a5711400366b18a8001c7b160d00002521040000652b2b0000094701a00004a420800016e587c000013c42a8000324e04a000049e6070000c93d0480015b3a17400009304c4000194ec2f0007d68c2a00043c65914002476313600004c7e43000024d1030000652084400084414c4000049a2060000ca3f51000013aa20c000329042200056a0e6100002536310000648e36400009e29900001924208000878f42280048e,
0x30b40003221cba000048c65b0000c8910200015aef8ac002c264c94001759780100002465888000646b844000097881e000191860500016d36048001088504400009470100006b1b43d00002440008000640d0840005b8e860000422768a0000263835800013340b4000328e8600004227a26000a64ea22800584aca68005f6af83200004bf7140000271c0c8000650103c00084a002c00004d66b6000026b5388000b74085800009c016c00004d66710000cb021a000109419e800009b2c6a0001950e240000252121800065450d0000adbedf000004e3e970000cafd198005d66591400314564940019edb6d6003f92155600001320844000329cd8c00004c,
0x17000026943800006582a3000009979940001971c8c0000250509000012d7034000324781000042726fb000730bc228003eb631500021e62c02000049c2060000ca38368000b6d7020000099815800019362f70000268319800064e643000009a01ee00004d023300016dcf14800346ad128001cc3a81e00004e3eb70000c8be0780001348850000324356e00004a6c42000210c317000013710cc000324885c00004dbe2e000026e2198000b693984001cc51c94000fa9f64500102abd008000121000400009088000002daee010000242200000064bd0100000910802000190342100016e38020000122000400032068420002dc74300003fdda180000132,
0xc38000093440c000190440000016c3c008001ad1f804000091287a00019482150000254a23000064c099c0005b9902200004872c1000024522e800064208f40008499cd8001383364a000a64a50a000012fb83c000322f88600004d14530000cab4320000124896800032ad86c000569862e000026e219800064911ac000098089c0001924e61000730fb228003eaa4268004d7af86a00004e3a7a0000c972818000b74381400009484860001951433000026ab870000134785000032b14a60002dd66150002b7029000001243890000091583e0001913404000213041a00048e6d91400270520940014cdb6d6002cfe1438000013789c000009bcc2e0002de0,
0x6100002603358004e17bbc8005a4d049c00004cd86b0000c8c30c0000133a844000099f8260002da446100021203860001ff6ca28000096387a0000488ac10000cb70630001087e984000ad7915400004cae120000ca79090000133d0c0000848c55e00004cea4c0000ca51170001fe721840012880cd60010f5eef2000d9b435d8025df0611400009b18a800019316110000265c09000064fa03400009484100001949e6d0002b42541800013369b0000321094a00004e827d00002646090000653d0c00005bd0d00000568be3c0000277e0e0000647401c0005bb9cdc00004dd4170002b4661e8005846d914002eba11340018a3180f00002646090000641c,
0x3c000329445c000424f66b0002b4a2020000133a84c000324ecc20002dbc8b60005476709800013190780000927808000194ea1300016e331700015afb1ac000d64886000004bc06b0000c93b308002a3b53c8002ebad4d6000049444e0000266e3580006461938000097fcd60001924e6100035ad727000012fe1ac0003249e5000004bea560000265726000064fb83c000842f8c200056ce2d00004a2d918000012ff9ac000323a06000004bc06b0000c9036280015b7a8f4000098e47a00004c74ab00002656368000653e0c0000ad400c20006b3c90e000024ad228000651c88400009098000000493c210000c8290f0001091d0c0000ff3a0c2000943f8,
0x400002521138000646d914000ad390c20006b4066b00087af7790006cda1aec00f698282800004e12510000ca4f090000b6f4c500000993424000193d60f00035a4209000012f583c0003290c9c000a8cfe6b0005e8a26a800013213540000990c9c0002dbec6b000211273080048fb2938000097f81e000194fa6b00016ca294000012ff03c000329c4d60002d970aa0000265109000065392a8000099cc26000423e66b0002b5271e8000131d044000329c80800004ce613000211e43580015a9e98400299d9c2e00004d17280000ca6e358000b65c130000096909800004b4ad200016de0358001089e98400128da9e400338d6631000026312b000012f48,
0xc000325b8160002d84400000212a646000012e507000009c747400019698d50002116e0580015a06000000d6ad82a000e65ae4e000025fc35800064939580000995c98000193ee0f00016cbe3080010938b40000ffb646000004bfe6b0000c8e818000012f01ac0003240d8a00056dea3d0000263a558000132b048000329f06000042200610002b5e43180001257114000323a0c20002dc7430000211fc30800013019ac001a3bdde4002d26824e0000266c3580006461860000099d43000004cec1300016d223080010901c30000ffb655400004cb0120000ca7a180000b720aa8000099d026000194bc31000358fd308001fef2150000098c0d80001915c4,
0x26836c800064e8838000ad4cc5000004a9a2a0000cb3d7f8000b69b188002477c49e0013819727000a66db6b002de0be3540000990c9c000194fe6b00016ca26a80001321938000327d8d60002da4e610003ff650f0000135d8a0000092283c000195781e000025aa140000657a3cc00009be4640007fece6c0000266e358000645c0c0000099d0d8000193c06b00016d3d308001adb53c80033dacdaa00004c864e0000ca7b358000b6510f4000098e860000192766100016de45b0001ffb38c4000098c8ac00004cec130000ca5c188000b7198b8000ad7d8d60006b24430000025e0358000649d98400151da9e40014cd6a00000026a4700000127f22,
0x324e0120002d971040000263a180000649e898000d64141a00004ac0a20000274f1c000064c88a40005b7209000056a0e6100002536310000648e018000098e0c60000499c060000ca3a0880010890820002c23d08a00175bd06f00002680040000134c05000032bf466000425ce33000026b33f0000135b0540005bba9f400004d58150000cb05378000b7408a800009c30de000195063300035aee108000131d0c0000324ecc20002dde2ec00002563050000645c0140005bc752e00042506330002b6f30b8006cc751140038f7c49e00361d7cf80000258f7c000012c90300005b3f84200004c74300000c93b308000b68081000009c08300001939c0a,
0x25d107000065560540005bb142c000425dc6e000026f10b8001ad7b0680000984c20000195e61700016eac1a8001096029c00009bb82e000195583500016ec2198002517c04c0000988c200001949a1200016d1056800108dd90c00009434100001949aca00016dbf64000251c22340000942cdc00004eb61b0000ca4d090000b6de83400084434100006b70cf00012168c2a00095c75188000092e05c00004a7a2600016d054e800012b08780000953c14000193760d00016d8e14800108e3920000d641d9000004ca2120000ca20080000b6f612c000099dcd200056a38b4000027184c0000649082000299a10a8001611e845001ee62c5000001270818,
0x987cd8000193d6300000266e3880001310840000329345c0002dcfe4d0002b5ee378000129d41400032c5a0a00004baa650000c9604c0000b78c9e4001f52948a0010f4552800091eec548036d8bd88c00009bdc30000193e60f00016e51090001093b9a4000ad87d6800004d2e710000cb2d5d8000b71083c0000988c20000194b00d000025070400006530048000ad9b63400004e26f70000ca6f360004e05711400299b8d1800004a9e990000cb164c0000b74a0900000947010000197227500016c9a83000108c8828000096a890000193a2660003fe9914800013288b800032be9e000004e2c980000caff3800048e5291400270baca8002a94568d0,
0x5e8cc1a0000134705000032bec4600004dfc330002118f33000013011ec00009c40f000019406990002119221000012999880003267cc400004e38b70000c9a1060003ea569140021e8d548001f0db632000027041a000065470a40000962818000193a625000025d81500010948830000091283c0001965abb00016f275a8001094aaec00009cf0fe00019590bb0000269c0a80006564858000ada5c28001384584f000a64ad000000135737c00009c0068000190140000016e9a5d8001099f1fc000d687c6400004e5abb0000ca212680001387138000097dc9a00019626f70002126d8d00001389bdc000329bcd800123c544f0009c0ae22800aa5720480,
0x5b9b1ae0006b5da320000258801000012c50300005bbc0000000490e1e0000ca9d418000136994c00084be85200004c9ed70000caff380004e145950002998ac9e0058b1d82f00002660090000651c0e4000099505e00004cb61200016e3a1800001392ad800032ad5020002dc7e5d000025cf7c00006520844001a3af4a8000e63cc100000265c09000064f5840000099702000004cbc1200016dee378000129d41400032c581e00004970b60000ca233f00001201a78000329c49c00056e32790007d62a2780043d42268004333d63600004f08ac0000c98f2700001261a64000326489800004cce6c0000c99f360000138e2dc0003268418000a8bde4f00,
0x278414800012de03400032e19180004231402000026e70b800064cf028000092d0f800004e269900016da3060004e15f150002997bd8600004e08180000caae000000135305400032c246a00056d006e000026fd388001ff76c3c00009df038000190a80200016d8801000012c5030000adbc06a00004d4c530000cafa14800013178a40000993dae0002ddfe70000b0abd2a0005d6f8414000092e18a00004e5abb0000c8be07800013099ac000099c09c0002d98629000026c06b800065381e0000097dc60000194461000016e76098001ac9dc14000097dc600001927a6100091e8c2a0004e1150c0000094ee200001949eb00000270b0c0000654d1c400,
0x96fc580001932ecd000025af14800064cc0ac000ad7551a00004a1a080000c924048000b6670d40000933c4a00056bb065000bae34278006285e1b0000099509c00004cb61200016e261900001244078000328a53a000048445a0000c8902e8000b71fb180000923402000048445a0000c8902e80010920844001f57989e0010f1b8450015eeeb04000013c802000009e49900002db7c080000279064000064e00d400009a04a4000195ea250000268e0a0000657d860000ad754740000496035000024b1128000b6ec1940021e7e09e00123996db0009c2ec5480449eb63fc00009760ca000197080d0000278646000108c307800009e19180001931065000,
0x24bc5d8000128181c00032dd4380002de4a7b0002119718000013929ec000326606000004e467b0000c99a5c000012a7028000326b99400004b620d0002119e05000012d72b00000952c14000193620d000211a306000532f813c002c23708a002d25c6840000273e0d0000640c8000005ba91c600004d70320000cb041a0001ad4702800009c9cf600019330f5000025b134000109489ac000094880a00004a4e6100016e95698000135e0c800032484c00002da44050000254f4c80006493984000d6a5c280018a3de4f000cf4db938006cd720c400009ad42a0001960e1800016e6607800013230b4000329fc9a0006b37cca0000278a64000064e042c000,
0x7e09e0014cd8e540017d8f405000012de03400032e311a0002db1e61000024a0118000657d8cc0005be28f000004f188d0002b5922d8000137c9c000032678b600004de85b000026f9380000b6d18300021ea2ca800123c68ac0000278c46800064c7848000099a49c000191869900016d926500001393ad400032678c2000049a4060000c91c07000012d6828000096b81a0002da4290000359a30600043cf793c00247b1d480026b9f631000025e425800013388b80005b91c1a00004cc0120002b5054c000012a292000009744520002da0e8300002525048000647b094000093dc0e0004223c12000025ae0680006490020002478f09e0013815a4f0000,
0xec2198001ff7c1100000953814000193340c00016dbb178000128682000032935940002db7ec80003ff844680001285bec00009434100002df0cf0000cf63b278006cd46150005a43a940000049c2060000c9052400001261014000324f4120002d99c6c000024902e8000646f018000d641d5000004db202000026da0b8000b6cf0080000903004000048543f00016da3160001fe8e01800009b242c000195ecf000016d21040005d71d93c00314a122c00004982050000c93d130000b6828a4000099bc5c00019276050000253d1300010883a80000093480200004c82110000c8da030001088e0300000977c900001935ac8000025ae06800108908200027,
0x9dc5e00056c92070000277c03800013c08700005be095600004e601e000026b91900006582b780005bcd47200056f0e8c0009c0ae228005337185000009b482800004da81600016eab168000137b8cc00009be4640002dd5c160000268e0f80001308040000329245a0002dde8510002b6b30a00001392ad800032ad42a0010f14a4500091eeb2a000a531e3a8017bd5acc200004e4a7b0000c99830800013918ec000320693a0000493c210002119a05000012d7028000096c41a0002db3cca000027105a800064d1830001cc8f09e000fad16f2000026ee370000137885c0005bbd84400004852010000c8e1030000b76020400009bb82e000195583500016,
0x362100043cf893c00247b1ca80030f9f608000025bd5600006523044000099c85c00004cee2f00016e4924000012de8340003241c9000004b5c0d0000c9200400015b2a234000099591c0007ff0402000024872e8000641f9980000911d800004270e8c000a64f5228005856311400009b8c3400004c20100000c82217000013130440003288d3c00056d561a0000260e08000064110b80000989822000194469e0002b6ae29000013472d800009a0ca6000195e851000212b32d0000129017c00032765ce0002d9ec070000253b3080015b5a854003143308a0019edd6540019c5f904000012deab0000329198c00004c42100000c9e4170000b7390b800009,
0xb02a000425301400035ab942000013a6a1000009d55060002dd789e000024912d0000655b1b80005bbd46600004d1c4d000026980a0000b77b8c8002707a09e0014cdd8a90015ecdb278000134217400009684ce000192562a0000253621000108a983c000099806000004ccc4d00016d553c0000130183c000329f8600002de863b00021036350000130c8c000032268420007fab08c0000265c35000064ed084000090a07c00004832210000cabc6a000108ef8ac0033d8d49e001b351878000025223c000012939840005b2c4fc000049225a0000cab61b0000b65f0ac00009c8cac0001966a3900016f8746000108868d4000095346a00004a9e2a00016d,
0x305000108fa1b4000099c45c000193fb0e000024cf8700001364c480005b8680000004876010000ca29368000b710930001f5e0c3a0010f4aa2a0000272c7a800013b987000032d1034000426380e0000257805800064a7160000095e016000193b02a0002b73c2f800012d119000032d08be00004b04640000cb7d2b00043d2284800247e3d540025735c0d0047e5210401f55c3f27800009a902a0001952a50000026980a0001095ca1000009d390800004ea08300016ebc098000130d23000009978980002ddea25000025d715000065471e800009b242c00019530140002b6f7190004e0f893c00299b902a00004d2a0e0000267e268000657d8600005ba,
0x99c000422e2580000275444800012d083000032dc4e6000422f129000026dc95000064be07c0000906478000195dc3600016dfb1880010821218000091a1da0006b3040b000a665009000585c7a38005006945a00004c3e310000c8cc5a800012e70a4000324bc480002d9d823000359e51c8000120000000032158bc0002dc3023000024ce0300006519be4000092c4c6000191922e000024cc030001091c1b400270e243a0014ccaefa000026c57c800064f7014000093f04c000193e8f9000027047d00006509a040000990422000194d21300016d712f800012c102c000ad868da000e649c120007d791558009aed38c400009a5cf80001929d140000256,
0x2b00015b969440000977456000192de4600016df21680001245a44000329f0980006b6cc2a00002598638000640643c0000911c7e000426d437000bada60680062927aa80033de511c0109823f0e000027200c800065bb07c00009c6832000196ac5500016f7d2b0001ad9582c000098713e00019658f400002439008000640f9740000988578000426950e000027391f8000130142c00032decaa0004269637000a678b0e8005852b238002eb6912600004e641a0000cb1c1d0000b7ae9d0000845c60c00004eec5f00002779398000b6bc13c000093d5c000019632fb00016d7c8c000012c102c001cce2c3a000facaab4000025ee368000653c9d000009bd,
0xe800019018b80000269b7a0000642b24400009aeda8000191201f0005e9b1068003472383400009925dc0000488f21000024370080006435088000840265400004d54150000ca8b1a0000b76c3d000084028d000004db0f40000c80c340000134dbd00003215916000048901e0000c8470f00001235088000842403e0014cb500d000b0a51090009afc78c400009ac9d6000190840c000027710e000065911d800009da438000196843b0002b45e18800013590c400009b3dd60002d8d0760000260838800013059ac0005b2747a0010f34e0d00091e4d650004e1c9918000097c85a00004cf84c00016f29150000138e29c00009c3c32000196ac7400016f7d,
0x18000b75e350000ad2405800004bba0e0000ca64488000b64907c001f56981a0010f71a8d0012ba567700001376bac00032109cc00004880010000c88a020000b6053780000922408000190185e0003585e0d800013b487000032c94760002db2c070000258232000064050f80005b660180007f8d076000025e4228000133b04c000328dc600002dbce6b0002b49d1e80067ad8034003669250800004a66410000c8dc228000b6a408c000093d4040000493a210000c8f703800108c8290000092f04600004a66410000c8dc22800108ca9cc00009360be000193a029000879a90680048f28848005f6e383c0000488e1e0000246a110000b604ae000009b61,
0x800004ef8a50000c8ec038001082b3b800009aeda8000191201f000731b1068003ebc242c000098063200004c443100016ed1240000121d804000321583e0002d83e310000263950800064203ac000d6bca2600004ef01c0000cb12448000138a86400032ce0ec0002dee47500035b5f898000138a95400009cc4720002df0118000badae06800629c3074005529548600004ec2580000c8090f0000121088800032b42160002d8aa430000274421800013b09600005b240ea00004be44c0000c9c325000012ed8380003299122000569241f00087b840e80048ed83b800009af1a8000190130b000026f2458000642a92000009a740e00004a4c090000c8ba2,
0x800064ee838000844d81c00004a784200068da6068003992c238001f5e351a009a0a3a93000027760c800013bc8e40005b0244800004a4c2400002538048000b648174000ff800f000004c6a2e0000ca021c000013ae06c00032e02300002dc820000002424008000650d0c00005b79c94000049b8450000c9e8170001ad218c4002eb6b81a0018a70e0f0000267c098000650593c0005b3708a00042290c7000024c5118000647a9b4000093dc0e00042320a6000026f20b800065463800005b6544600004a66090000c8d82f8000b6e80a40024769c1a0013871a1d001736540f00001223878000091a8440002d8124c000026d87a0000640618c00009394b,
0x4804000000c8900f8000b7079ac0000984c5e00056bfa0a0000257105000012ec1240005b808d600004bdc2f0000ca213e0000121087c000090dc02000190d022000212431880048f2384800270e451c0026bb626900002643088000646e1140005b520c000004ae4680000c95930000012a79a0000325f07400004e8e370000cb137b8000b6ca928001a3e4c3a000e6348450000259c25000065428300000960816000195363200016ee562800013b40dc00009e00380002de2619000027471b800065b9bdc001a3e443a000e63501d000025a906800815288380000956814000192e42a00016cb00e0000139a9cc000323e00e00004ba0630000257205,
0x659789400009760540001963813000025d8150000658f864000ad791aa000048900400002421000000642f170000849c5b4000bd66a600000252f12000065458d00005b0287800004c706d0000c80c0f8001adba87c0000908444000195a31800016f791c8006cdc30740038f95c24002e6b5c190000273f1d0000645831c00009dcc38000196bc3b00016cf823000012ed838000324d88c00004bac25000025d8070000b69e108001a396024000e67081d0007d5b016800013388b8000328002000004af8650000ca0125800013160b4000328887a0000486e010000c86a110000b7208f8000091a044000195330b00016e42188003ebc20740021e95c44,
0x49b4060002134e500000126d01800032d501400004b380c0000c981058000b7909d800084d094e00004ebe7300035b6d010000127801c000326723000004b420c000213711c00053328048002c26942400004b4f0c0000245e538000124e8f40005b8003200004a920a0000ca3907000012a4828000329f89a00056c0437000026f6698000652087c0000983c20000194fc1300016de836800013368b8000ad90c620013848a12000a65ae06800b9bca2380152d471a800004842310000246a110000b768bb000009630c800004b380c00016ef22e000013968e000009da86e0002debe5c0000272d1b800065c0460001cce4c3a000fac8800000024560f8,
0x43dc5874002476a5dc00004e64390000cb201c8000139f0e800084d38be000049b4060000cb544c0000139906800032d70360002de44190000275c0d800065a1158000d6db446000049ea890000c8926f8000b7b88e000270e143a0014cb600d0014a65833000012cabcc00009758ce0002dbfa3c00002442008000644f8100005b8e10400004c76110002b6640d000012b882c00032868980002dce813000546021600001235c3000032884cc00004db6f10000ca431880053328048002c26a9f400004952fa0000252e218000b664ca8000093306200004be8b80000c8d27d0000126c0180012892024000a8b62ad0011739100800012691cc00009361f20,
0x19ec9c120030d5be068035e2880e400009d8836000196d6920000276d1c0001086491c0000956414000196247800016e003600010866384000099b426000194463100016df75c0001086939c000093600c0010f3620d00091f856080001317804000093600c000194662e000212006c80001264af800032110dc00004dab0b000212032f0000122d8880000902400000191365c000212236980001305040000329ec260002dbca2e0002124118800532d5034002c2e2c3a002a94ae2a00002535128000659006400009d707400042652690000261c4f8000659621c00009bc8a400019592f4000026cc42000109a58f0000099b496000196bc5500016f661b80,
0xb71f87c00009190440001956cee00016cbf3e000109218c4001f5e203a0010f48a27000024f80e000012c819000032ba4a20002dade460002113c210001acfe840000098ec22000194cefa000024550f8000653b04c000ad80d1600004986270000c8f805800012a5118000324f08400056c420f0000263b0880006533b54000091543e000194ec130002b623188006cdc18740038f934f200004cf0130000ca1b180000b7131e40000982820000194f06a00016e3a268001fefe9a400009a2cf2000194045c000027813b00006461bac00009a64f8000424420400002437260000121c8040005b99dd6000048a21f0000ca76098001ad218c400314e083a00,
0x4d57120000ca3a77000013593ac000329049a000faf081d00087a4e1b8000125801400032c9d6a0002dc681f00002673178000651a8b8000d680c44000048045d00002403000000b70fbec00009a60f80001944627000024c9030000649881c000093240c00019274410002b63f1880053323848002c2e255400294b78e00000269f1500001356aec0005b80cba000048045d00002403000000b70f9c400009218b8000191f86100016cbf33000013bd1d400032a64f80006b446410000267724800012f28b8000329fc260004247e31000a67890e800585223f000009a2c1400004e2a7900016e020f800012018000003287c2000004cee1f0000267809800,
0xb6ca928002c29802400175f131e0000274a1b8000650593c0005b3709e000049f8450002b5481500001348a5c00032564c000004e32fb0000c97c17000012648b800009498460002db2a4a0007d65b0900043dc5874005526907400004ae42a0000c8b039800013b5070000323e07400004a9eb80000271e1d000064b90a8000844d86600004e1ab10000c9cf070000b69e108001cc97c24000faf11160000271f8b000013ad15800009cacb0000196beb00000270d29000064f11340005b1087a00042700570005465e090002f5c4874003b86981400004b24f90000c9f74580001211a10000090e47a0001956c3600016cdd1380010835888000d68022e000,
0x49a4c20000cab6770000b6212440000909c02000191241f00016c1e0e000012c8030000323f9160002d8465c0003fc5f0f000012490fc00032629b000004b200c000210681e800629278480033de14bc000048bc9100002429008000644e8f400084084a800004df2d40000c845110000127f09c00032324b000004ebebe000212b617000013420b800009b90660002dda6ee00087a490900048fc484800009e2c3a002fb3780d0055fd0f3a800012fa03c00032bb0a80002dc164f000210dc278000127e114000d65205800004ae4970000259206000064bf9200005b7585400056ab31a000024235d8000656e4a80005b5f05c000049922e00002526118000,
0x4f888c000097944600004c662e00016e1595000012be11400009654940002dd18870000269a438000137a8c80005bbb1c0000e64bc120007d7890e80090ad3c6000009e0438000196a2f5000027730e000065b0960000adcbcb000004eda45000027110c800065c087000084cd42000004be02f0000cb440d0000b606380000092483e00056eea270000253c2f800065bc8e40029997424001617041f00002735870000139f0680005b060c8000049fe270000c9617680001369bb80008408c5c00004c381c000027350d000065aec380005baa976000e64b8120007d7830e800a00d702800009759c6000193fc5b000026781780006500134000ad0e4bc0000,
0xf161d00016da41300001271110000323ac4600004dcaf7000211e5250000127e114000327a00c000049ee630000ca33250000125e928000093f08a0002dc6a2e00073261090003ebc404800009e24a00000499e630000c81b318000121e484000847940a000049f8450000ca13178000b6f408c000093380c00019466450000261908000064f7014000097cc1e000194ca2d00016e13178001ad1a8b800270970240014cf161d001401a5000000121e004000321a8440002d9bc83000025e56d00006471174000091100c0000488e2200016cfe028000126608c00032794120000499c060000ca336d00015a8109c0021e97c2400123f1023000026331700006,
0x430100008411c44000568360000068c5294800012f78bc000322403e0002ddcc79000026ec448007c39aa3000009ca834000194c84c00016ef0760001098dba400009d7876000196541a00016f1c2b000250bb40c00009aaa02000196385600016e7d580001096b1fc00009060b8000196385600016e7c580001096ba98001515f4be00004d6cb90000c9d9450000127f2ec000095c854000191840500016cfc0380010899988000d676cc80007f98c2b000025c006800064c206c00009d007600019636e200016d8516000012d41100000953c14000193800d00021197530002f4e5990001a33617c00175d691300187f797d002d3c8684800009e242400004,
0xde09000024f61600001260140000094c4120001918205000210fc038001acec990000ffbc8dc0012399225000024f61480001250014000323f00e000423b2640002b6e0288000138db8c00009c70ac0002db2c64000212fc370002f47109400009aace4000193b26400016d022f8001096089800009301d800004b062c0000c8c113800108ec990000ad39c44000049fa25000024fe038000b6cb19000084498be000bd5a2be00192332668000124e81000032084000002d8546400002592540000653e04c0005b22c7e0007fbe22f0004a305498002a228898000094c482000194710800016c9d0200010823804000ad0045e00004bc84e0000c98a6a8000b6,
0x2924000098cc9c0002d9241f0007d6450900043cdf03400366e351a0094ea1656000026951b0000656d05c0005b3f08a0004258ea40002b56c4f8001acf7b7c000097c1f600004be2e0000546a4080000134fa7c000327bc5e0002def4890002100638000012a39c000009568940002dc2a2f0002131925000012f88bc00032cd8720007f8a204000024234e8000130a1f80003200c000002d93a2100021044510000126e11400032304c40002d9ce5f00021047110002f429128000097c45e0001965c100000269f4f800064f78bc0005bcbc720006b0aa1f00117304048000127b0b000009300a000004a62090000c8c1028001087e01c000d676cc80007fd,
0xc0d000027870e800af72827c000097c5fa000196563d000024280f000064e28a00005bb71e4000426580e0000256e058000640d8f80005b4907c00004a7c430002b74a348000125e18000032d2c6e0010f3800d00091e4481000012b946000009608160002de5274000026cf758000641187c0000921c3c000190d63f0002b74c440000122ab7400009bb1120002decca5000024231f800065b48dc0021e6a01a00123cbc1200135f8b8680001204c2c00009bc916000190ab0d00002490488000124907c000d697c240007fb4c9f000026160f000012b51f40003286c20000420130b000026be788000642a84c000094f012000193949100016c9024800012f,
0x48001cce0d6400004ec2580000c809678000136842c000321541200004bb00e0000cb4404800012ec03800032d84b000056920090000267909800064e1a440005b2483e000facbe1200087b8409000013c28740045c6c04a000049d8070000c8c33e0000b6fa0c800009aa13e00019412460000256c058000650d1a80000956814000192de6800016c5f2f00010941be4000ad8a4da000fab800d00087b8213800012688300000956414000192e42a00016ec84200015b8fb18000095b05000019094470000245f1e800109ad004000093044e000191a319000026c842000109afa240000962818000191d8020000250303800109c015c002c26f01a00175f0,
0x290003fda706800251c68740038f97c1e00004c2ae00000c95a5c8000138124c00032c621400004e4c98000211631380001232a2c000325f438000049d04600002501038000b6c1190000d66717200004bb6640000cae826000013752240008468ccc0014cb620d000b0b8206800013c393000009855c0000192b4e00000259506000064bc02c0005b7541800004bac2a0002b563108000130c084000098e0600002db38eb00002436758000124d16c0005b68ccc0010f34a0d00091f8d0e800af730a40013e5429dc00004d79210000c80935000013af1d4000321549400004b922f00002669488000b6482d400009ded88000195d08900016c920f80034730,
0xb80005b7c4c600004db0f40000ca13078000133d92c00032d381600004eb81b0000cb422b0000b7b6be0000d68545e0010f3620d00091f852f0000127d18c000327b894000049f8450000c9f170000012479e000009a3068000196ec3900016c900f80015b0992c000097941e0001917a7d0000266a168000655e9500005b51c94000421f8450003fe1517800532d5034002c2e2c3a002a94bcd9000024c11380006568b640000930444000049c22700016ef213800012340f4000329947a00004cce4d0002135f30800013898e400009d38700002df01180007d5ae0680043dc39b000009521160000488eef0000c99036000012ca8a8000094d812000193a0,
0xc9ef268000130b040000327c45e0005681801000024000f0000644e8f40005bae5e8000420ac5b000025ca488000644807c00247914240013871eaa00135dbe068022fc83ab4000096f1c0000049f8450000c94854800013bd87000032641c00000497a450000c995498000129b0240003274052000a8ca2120005eb8309000013c29ac00009a7de4000190c8270000244211000065773ac000adce40e00004a72250000c8bf128000125e914000324062c00056eaefe0000241b52000012138040003217c42000426bc210000245639800013742240005bdecaa0016148c12000baf8b0e8009aee0978000093e8c6000193dcf80000266c11800013388,
0xc0008480c44000048124d00002419000000b7320e0000098ac5a000193202900016e6f098001ff11a5c00009a606c0001903c3c00016c5f1e800109208c40038fe143a001dc4a851000025eb36800064c51a00005baae240004207231000024d10d8000131904400032b25080002d9b8060002b4420e000012ca830000325a8d00002dd92c20002105f2e00001359bac000321a07a0013849012000a678e47000d34de06800009c652600004ef23900016c097a00001364c48000320307a00004ce2130000ca26890000135cbd000084158b000004aae5800002578240000b64807c001f5e0c3a0010f4aaee000026b36e8000135a2040005b024fe00004c3e1,
0x7d6450900043cdf034003e1e511c0077720b2a000026ec70000064a41b0000098d09e000191ea4500016d5915000012b0920000325f05c00004be12a0000268c700000b6ca928001a398424000e671c1d0007d5a40f00001223878000091a8440002d81268000026d87a000064061a000009a6de8000190ac91000026bb6a0000644807c0017a97c24000d1f1ed2000026ad5d8000659593000009b61e80001965a010000249f1f000065a51c4000092bcc20001913a5c00016f6a1b8002f52e848001a3e443a001c7b4c6d000026ab890000641c87c000094ac48000192048b00016c1e1e0001082f8f4000ff8002000004cc8f700002590148000653784,
0x98a9a800004c582d00016f2d610000122f8f400032d1da8000048423e0000c8391e8000b7b417000009d78ea000196d43700068e6109000398d209400009c847400019652910000258c158000121c804000322243c0002dad6f0000212d8438001ada61d400009d3c7a00004ebe5700016f666b0000134db4800032da46e0010f4901200091dbc068008b9c9c0800009ca400000049121e0000ca2b0f000013160b400084cb60400004ecc5c000024bd30800065b50dc0015197c24000bd34c79000024560f8000650aa7c0005bcb07a00004bee4d0000cb47800000136621000032d2c18000049f8610000cb560d8000b7898e000084d08ac00056ed037,
0x16cd203000108603240000975454000196ae2a0000275a420001085a014000ad38086000bd27842000f84f522801f24821bc00009cb8d200004e807400016cd14a800013a008400009dec760002d9b0e0000024dc3000001254be8000094b8860002d9c40600068dc006800399c2b2c001f595e1e0000488e3f0000c85b72000012579840003226cb800056e5ac20000245f1e800065a3b1c000090e47a000196d0450000259c2500006542bdc0005bda86e000facc212000879a87b8000139c0e800032d286e0002dd3cf0000210d17d0000126c27c000099c8d200019658f000016cdc18800012343b4000323880c000d1c9012000731c056800867c8a7c,
0xad4044e000bd1a4fa00002615700000647981c0005b37c860004226c2500091cbc088000132f0480003278812000049e2630000c9e53c00015aca928000d6a318a00004a02070000cb6e49000013b8a20000845209400056dd8e00007320b490000129610c000327c49e0002db2825000024c121800065c9a380005b7c09e0004232aa90004a29f7c00001318b40000099e896000194662e000211472500015b0aa7c000d6b7254002199b8840000273f72000064718180005b4f9f600004ae2040000267049000064eb0a8000843880c00056a7e09000544b160800012a6444000095b8540002d9be06000211380480015a5ca38000096f11c00004cbc900,
0x257423800012ef1940005ba591600004dcc170000ca9e260000137a0c800084a5c28000fa94e630008798a34000a530c448010dab158407bd18fafa00002582188000121188800032b461200042202070002b53e218001ac6933400009b05d400004aec640000cb4f5f0001086d018000ad4080e0006b26c250007d4ad048000127f89c00032345f000004ba0640000cb5f820000b69f824000843fc4e000569a4a50000243610800064edc100005b3e80e000421be890000245a10800064edc100005b3680c000421fe270005453812800532570bc0000901c3e000195d8e000016d2e048001087fbec000098549e00004ad84a0000caec70000108960240,
0x3274c540006b5267b000025de328000654b0c0000098748400004d58150000ca1f080001080e85c0000913cb80006b52e14000badeb36800628b51a0005003dd54000049363c0000caed620000134605000032bd8a40002dddcb00000269a190000654605400009a5c280004260e140000269e1900006584140001cc2e4c6000fab152600087a0f47000013c3a3000032a782e00004d2901000027090c0000657305c0005ba582800056d3e4d0000254026800012af11c0005bbd85400004ce0130000caa2058000135a05400084a48a000004d281400035af7190005325618c002c26191600004dcc2f000027011a0000b74902c00009ad02a00019526bf00,
0x730f3318003eafa1b4004855a1e800004af5210057eac040000013c0a280003236d0800004e8e820000c8dc2d00001249010000324fa3a000048423e0000c8918b0000138c260000322480800056a7e2600073209368003eaa9a0000009e0514000191b608000024c1648000129010c0005b370b400004924040000c93e32800012b092000032e1da80002da7e2600068d6a34000398fa2e00040a3b85600004b7e98000025c1068000b6a81ec00009c38f0000192a29e000024e322000064eba780000938888000193b02a0005e9ee36800346b298800009224560000493c0400016f011a00010949024000093040a000191a22500016dd2210000126098800,
0x324e8a400004b40470000ca6f098000b69d898001f5824da0010f1e288000025cc07000064b8198000096081600042356ab0000250643800012c722000032e311a0004235882000024dc6c800012708180005bd6c3800004ebe1b0002b786750000121620800032e1d180013840c6d000a64f331800a00ac18c000097ac1400004b42c3000025a3060000b6d91a8000099b84600004cde2e00016db3260000138195400009cc5ba0002db76120000266346000013321300005b6f01a000fa9f463000879ee15000012ee0ac000326ca3400004dec320000cb83460000b6d9a30000094241000019376aa0000264a13800012830200003293118000423780d000,
0x48aa1a8000134a090000092343e000195f270000212eb1a8000129a90800032428480002d91c1f000213153c80015b7632000009238b4000192f6850000257c09800012ee0ac000adbc8cc00004bf60f0000c940098000131e04400032d19a60002dbc2b60000270f4b8001ff7985c0036684cda001c7b0c17000026b60a8000654590800009bcc2e0001961242000026f20b800065850d4000ada300c00004a228e0000cb191f8000132107c000094a412000191a24400016c224f00010938938000d6c68f2001384226d000a658a63800ce25dadc0000990422000196b88400016cdb5a000013ad86c00032098020002dc8211000210dc108000131e0c0000,
0x783cda0013817263001171921a0000124937c000323d1000000484206000024402e8000b67a8f000009e2154000191fa3c000026fa280000649a9840005b3f80e000d1946630007320f890003eacc1a001b95af0d000004c0cb40000264108800065ae2100005b36de60000484c010000ca41088000b66e32c000093a00e000191aa0600016d1e260000132a92c0003247c840006b274cb000024ec038000648f1080005b4ec4c0013833068000a66090b8000135b14800009adca60002dde835000026ec380000657ab7400009bb0e00001970406000027200c800065b82200005b4209600004cb48e0000c91c040001adc1b480021e628d000123c346d0015,
0x6b237800064a83f400009494c4000192a2df000024e322000064ebb7c0000938888000193b02a000544ee318002f4f28d4000094e488000191b6540000251122800108a8184000094ac100000497c050000c92e31000108a8b680000938c88000193aeda000024e222000064ec0a8001f5398c60010f3dc6d000f8577738000124f884000323edce0000493ce70000249f108000b67e29c00009c960e000191fa500000248c1e0000647f01c0017a860da000d194e1f000027031a0000647a07c00009c083e00004e063400016cf51e000013c42a8000323f4040000480a240000250621800064110000005b13c040004206c3c0002b4902e8001fe7f01c0024,
0x83e000049161e00016d8b0a800012b691c00009748540002db1850000026fd29000064d014000009bf0a000004dfa5200016da1060004e1079b4002993e8c60058b28cbf00002447008000646d908000094f84c000422383c000026fa710000135a05400032c1ca00004223a1f0000270338000064c58a400009728cc00042710610000270728000065420a400009bf06600042712aa000a64e93180058507a0000009e0514000191b611000027573d000012ba8a800032d6d08000421b8c8000025b0240000648f9080005b0847c0004227c3e00002446008000651b8f8000090604200019478300002b53f130004e07318c0029984cda002d22a72300002,
0xb229000013848d400032acc2a000422ea280000259c15800064e902400009304c4000196a05700016d9915800012d011c000ad74c54001614346d000bacee8a000012e0834000325d01800004aea2a000211d915000012d5b64000096fc1a0002d974e8000027267480015aed2140000918a0e000196447a000024c04b80001260a600005bc8dce00123c306d0009c0f1150000120ead400009704cc0001907c21000211d947000013c6c7c00032a30dc00004dc8700000cb175a80015aed16000009704cc0001930ae2000025c369000109911e800009a316a00019646e70009c211368005327baf0000097f49400004808d60000ca3536000108c38dc00009,
0xf4a0000049183c0000c8fe038003ea5398c0021e648d0002d253a25000025d205000012e98a80005ba487400004a52090000c8d1128000b6e9028000098016e000193a62a00035a930300001366a6c0000911802000195765300016f081a80015b4b03c00009c693200019444d20000265e188001094b850002eb284c60018a314f4000cf6a306800013c3230000329481a00004f0c0d00002787460000b72989400009af8640001960e47000026960a00006584860000ad9b8ae00004aa8520000255d238000b7378b80021e28cc600123b0d170009c2a65e8043fb1c28400009d5dc20001956435000026b30a800108b99bc00009acc2a000192e8e1000026,
0x642000012ba82c00032d10340002de429900021212470000132f0980000942010000194be12000212143e000012f003c000329781e00004cbe12000212152200001390a64000328888800004e40990000ca23080005325518c002c2648d0002d25368e0000278346000065290d000009b382c000195f81800016d32028000128e104000328485e0002da72610003fe53700000132593c000328492200004c884c0000ca222700015b37254000097001a000193840e00016d9929000012d011c000ad9bc5c0018a1e263000cf54660000012160780003227c420002d9f6800000249e01000012160780003227c42000421f8260000250631000012840200005b3,
0x780002d9fc0700091ca3318004e1751c8005f65a03e00004e02340000ca140f8000138007c00009c04680002dc2a0f0000265909000065c12ac0005b8812c00004f046b0000266516800065c1aac0008488420000fad0672000878f1470000138d1e4000328504800004e32150000241e000000644707c0005bc68f200056c2acb000027825580006510020000094a4c4000192a2b700016e21080003ea5098c0021eba98e00242ad4a6000025da07000064b811c000096081600042356080000265f09000064d60980000938012000049c22700016d040900001284820000ad6ed6a00004bd46a00002676260000b6de034002473ccc600138288630000254,
0x70800013578c800009ac02a0002ddf6ab000025bf6c800012e00340005be20ce00004bc20f0000ca23080000b72509c000097001a000192188e00016e4b460001ffc4b5c0033d3a4c6001b351472001691655e0000135500000009acc2a0002dc28660000265e18800064f035c000099b85c0004242a4f0004a1b2060000137905c00032bedae0002db66c30000259c06000064dd9a80000952014000193b00e00016d99130000124f8840003266c180006b3780d000c50e93180067b438080000968c18000192a82b00016c9f108001087d87c000090b03c0001913e2100016f42400001087e1080000975c9c00004bb04900016cfd29800012218f80003223,
0xac000194204c00016e7a3500015ade034002705a0d00014c97206000027571d000064a7180000094a8120001919c2500016dd8150001ad57824000093384a000193ae2a00016eb094000012f883c00032538140002de1cb6000212942880015b588cc00009a341a00004d08140000cb0a288001095b23000009af8a200004d9a1600016eb70a8006ccb29a00038f2ecc600338dcf12005d0a33078000132f03c0000997c240002dc288e000027143c8000650a8a800009c853200019444cb0000265214800012a899c000329bc5c0004244610000730f3318003eb419000000914804000193380c00016eef420000135785400032ae0a40002dde2510003fefa,
0x900095cb2a300000947c10000191a80600016ca0120000129288c000ad6c8f000004e4eb50000c9b3260000129a97c000094d8840002db768c000025f91e0000130003c00032928240002dc324c00021273350001acde03400299a1ce4001612d068001ee4f7738000131039c00009884200002daf63f0000250322000064eb8a80005b5f00800004df0180000ca7518000013a1b9c000329d82600056bb61300002491020000657c8c80005bd1da6000423b82b0009c0bb31800532c33d0002c2a845400004bb82b0000c9b206000012810b000009664180001920607000211b3010000128181c000326709200004bb82b000211bb09000012f831000009d94,
0x14cd36620000260007800064599e80005bc416a0004251648000025b206800065c98e40005b245be000424200b000025b206800065c98e40005b02c3e000424ec2f0005468c178000120707c00032c09ae00004e20b50000cb031a000584a99a0002eba74e4002e69dc1b000024e103000065588540005bae0a4000425debb000026af0a8000655c1480005bbc4a2000945f4ab00002676098000655c0580005bbc02e0004255e32000026b00a8001ad7daac000096fc6400004ed01c0000c90c040000b726048000847001a0006b71009000024d503000064e08340005b4311c0004249466000025c006800064862380005b92d1800094712d70012168a3,
0xb7768d400009a118200004d76160000ca920a0001097716000009e0c6e0001957653000026be1900010983a2000009bc82e000195084700002667268000654b050000adc20a00014c97663000b0aa3058000139402c00009ca4fa0002dc3600000024642e0000650e0600000974c54000192f62b00016e7e0c000012e98a8000325ede400004c0a0000002621080000b6be0ac000d69fc6000123972630009c2a65e800af6c54980169e8bc4200004e10180000c8b2028000b68f8200008449446000569b678000026931a800065aba100005b3702400004b780d0000c909028000126a818000324841000056a79010000271c710000649e89800270560d,
0x4bb02a00016ecd0a000013909e800032b382800004dc814000026e50b8000b76894400009c048200004e105000016ed20b000398a99a0001f5a74e4002571e663000026872500001252268000328556000004cce6c000211490c800012510180000930c0a0002daa0330000258d23000012d00300005b544a000004d6a510000c9d2280000135a14000009ad4a20002dba62a0009c0fa3180053345288000092243c0001957c5400016d504b000012e92580000974c540002daba4e000027203a000065a51600005be3d540004238030000025ff26800064a48300000954454000423b86500091cbb318004e1751c80057b5a94e00004efaa70000277f53,
0x12eb8a8000adb3836000049b2060000c82c110000127e81c000323558200056da21b000024d80300006416108000093f40e000191aac10002b6d20b000628cc1a00033da741a00004c98cb0000c91c038000129210800009494860002da3a6a0000265f09000064d61a80000993024000193780d0002b50655800012902b4000ffe380000004936210000c857178000122ca2400084e3d540014caf468000b0ad839000ce25603400009931960001923880000024dc130000649210800009494860004223a0b0000273d058000139f8680005be399200004e90350000268b1a0000657fc7c0005bd28b000056f1eaa00091d58340004e14d8e8000095c416,
0x195e4170002b693280000137c94c00032a588e00004cde4c0000261f080000653f13400084a5c28001381ee63000a6544008000136936800009bf8a6000190880100016ec842000109a8284000d636ca000004eae840000c8dc308000138d820000093504a00019638e20002113c808000138e388000324f44c001239cc630009c15834000aa5518200000936c4c0001918008000024db420000121f804000323704c0004218233000025d06d00006588368000099b85c000193e0b500016f114c000398a99a0001f5399f20010f54cbd006d0e29340000134d8e800009cc172000192e20b000025d81500010966878000096b050000194d12300016d70058,
0xb68181c001a3b7ce4000e614e06000025110400006460018000094440c00004a240800016cc119800012e836800032c400a00004a9c7a0000c8d55100001220304000324d8c400056e22980007d4e63180043d43ae0004335e8ca00004bb62b0000ca1b15800013921ec000328708c00004de853000026960a00006584944000848805e0000495cc100002756420000645badc0008488420000faa8868000878fa300000129d8980003286c4c00004e487b0000ca1c83800013c4b2c00032880c400004aa2b70000ca21080002a25098c0017a6618e001f0d42100000241e1e000065aba100005bc68f2000425248400002760508000657021000009afc2c0,
0x4daa700000cb02260000138db4800009c71c40002de06340009c2df390005325536800009538fe00004eae840000c9500280001270894000094acc40002daa2610000271b71000064959300000930c0a000192182400016cd5030001089f824000ff75db400004986440000c9d8150004e1451c8002993996a00004cae8e0000cb198f8000124907c00032e4df600056d4e500000261e000000130f8400005baa07200004e7ab90000c809178000120707c00084c089800004a3d130000cb031a00048f419c8002703b8c60058b2ee44000027213d000065672900005b3ec4200004cf8e70000c8fc218000128482000032408b000004a0c43000025080400,
0x12812780000940c880002dbb02a0005e9ee36800346b281400009c94f6000192a0190000259906000064510140005b4044a00004a52620002b551210000135a944000327488400004d6842000026b5288000b6e98a8001f57acda0010f2d46800102adf7c801f246d00000009ad82a00019428180000271c5b800064e2a440005ba702a00004e547d0002b61509000013c434c000099bc5c00019712aa0002121d1e000013c42a8000328789800004cb2120000cb8817000013c4aa80008487c20001615ce72000baca191800012ebbfc00009760540002dd1a320000270a1a80015b53be800009cf434000190000000016e1e000000130f840000adaa0a400,
0x19356aa000025bb06800109c6b64001ccb60e4000fac1e720000261136800aa4a31c8000097acda00004d0eb800016d920a0000135b05000009adc2a0002daa014000024be02800064a89700000918004000190523f00016d0322000108eba78000094084a00004a46410000c90322000108ec0a80021eb9ce400123aca230000251d04000064d90340005be1918000424ae0d00002787460000652c83400009e1918000194b4ab0000265d090000650db9c0000987060000424ea2d0000261b6b000013120b40003287060000424ec2f000a66a139000584c31a0005527950800004e97230000c9500a0000125f014000325453c00004a06440000c9d74f000,
0x1293860000094b4120002dba42a000210b7310000129a09400032545ca0007fd549e000026192e00001230a2800032d0d00000422e62a0002b4b06400001287820000324981000004a5e440002110066800012969800003247c840007fada2a0004a0b71280043d8438400366d7108009779ae020000242b01000012160040005b9080400004858010000ca430200001231008000320a47e0002da04040000246001000064148fc0005b40c880007fcee210000240d0f80006444910000094708200019136040002b67827000585739c8002eb8186800004d6034000026b10a8000b77f05400009a2c68000195fe8c0000251247000065c60200000997c24000,
0x226e250002b5493d0002a39c024000093c07800004914040000c92d048000b680908000ad2cc4a0006b3a444000024af12800064eb8a800151ce5c200175d9c2500002549310000129a89400032544c40000496c250000c9d3150001ad54be400009288e800004a1e600000c8c302800108a80a8000ad4d8c40000496a250000c9d34a00025155110000092d84a000192dc44000024af12800064ba9fc000adc1cb800004a06c9000025300480006490024000094844e00056ae82a000358b00080001245010000324b8c40002d9d03f0000245100800012450fc000321487800042206440004a16e150002a25a8a8000092dc4a0014ce10e10017375b038000,
0x7031a000009868da00242dcf12002924ca01000012d18b000032478100002d950fb0000250c0400006460014000d63b04e00004a0c230004a139128002a2a4c44000093b222000049ea6200016cb312800108e98a80021ecdcb800004a06070000c9240200001296024000847605400056960c80000251f0400006492320000094b012000423a62a0002b4b27c8000125201400032538540002da6c62000024a402800064a48a80005b4e04a0014ce7015000026837c8000649a8940005b538c000004ca8600000265b870000b657894000847605400094672e1001922cd02000012968240003275c540002d96023000025003a000012540140003247c840004,
0x93421000210fb740000129d098000d6d0d00001382b068000a66d83900058507848000096cc1a000192408c000025b209000012d98340005b485b200004f20c80000c9cc23800012c082c000327601c00056a7c210000255a158000649f90c001f5a28e40010f30c6800091e1834000012fa1b400032a845400004bb82b0000c9b28a000013c1a30000326cd7c000049f6050000250f040000647e01c000846ec0a00004a1e080000c8fb08800013a386c00032d01000002d9f807000359bc0680048eb41a0002707d01600004d6e150000cacd058000135b05400032b382200004cfd050000cb565e0000120c20000009079360002deae840005e9583400034,
0xfa1b400247a85ea00004b1c0c0000c82c008000b6350140000947010000190d602000358fb010000120f170000323f0760000489e020000c840008000b60d084000848f06000056a748a0000241a108000642781c000091acb80004227626000b0a09368005d6a9bd40000963818000190580100016c6a028000128e020000321ac040006b1f6020000241e2e0000647e21400009069d000004e88e900016d3a358000122781c000091acb80002da762600091d6a340004e0fa2e0005a4b9e240054d99016000026b70a8000640e22800009d7d7c0001956c7d000026b70a8001080e930000096f1ba00004ba64600016f424480001235808000320d83e00004,
0x7e0900016dd2150001085b988000094d04a000192a2e50003feaa10800013938ec000323f19000004a7c090000c9122280015ab98a8000d62c076000049f2260000c958840000127c898000324bc880002db14680003596d150001fe5b8940021ec21c2001b36b8840044b0c5340000136c1c80003283d1800004f108c00002789468000b72ca3000009e251a000194b459000024b31f800012619100005b9dc5c00004e26da0000ca7817800346c51a0001cca1d70000fac300d0000251e04000065118400005b964ea00004f128d0000ca5a4100001320844000329345c0002dc164d0000260c0800015b3b8b800009c4db4000194f02f0007d58a3400043c,
0xa988000324dc4a0002da927a0003ff38210000127d9d0000094fc4c0002d96625000211d222000012578940003275c540007fe72e100091ece008000135d868000095f502000194b81a0000257d408000652ebac000ad8e4220006b08a010003febe74800012bda7c000328e4220002d85801000212d50b0003eb54970000093ec4c000191860500016d50150001089b188000092d44a000193a6940003feaa220000125b094000325b8880000495e250000c9753f80015b839700000940d9200004a40080000c93022000108ba0a8000ad2c01000004a5c620000c903220000b6b70a8000842d4540000496e2500068f0870800b9bad860000094b43000004a,
0x57000731d2150003ea5b898000092b088000191d67600002695388000647e2c4000099e61c00019224450003fd3412800250a8b9400366aadc20034d6b83a0283f87c888000127a988000324e44a0002da9311000024f531000064598940005b74c540007fe6e080000252c2e0000128181c000324f812000423b02a0002b4b0200000127a9880003274c540002d964730000252104000064791cc0000943c1000019204070002b4bd028001aca70a8000ff4d8c40000497a050000c949150000b69c094002ebce04c00004a6a250000c94e138000129f098000322bc4a0002dbb02a00035b3970800a53669700000940c88000193ae2a00016cb0888000127,
0x6800032c8c320002df1a38000baf68180000132c048000323700c0002d88a010002122d708000137d8cc000328d1060007fd72520004a1fe8000001355afc000094c44a000192a22a00016eae1a80015b13134000d6a592e00123bb7180009c3702b80201bad8180000941c0c00004a210e0000264f870000132b330000adabc6a0006b2940d000027871b80006598a700005b98c0800004bb4b00000c80c4f0000b7352c00000958d32000194e2570000276c3b0000653eb40001a35cc54000e651c7a000bad338b000012c099c00032da0ce00004e561a0000cb230c8000b7c795400084db83400004e46190000cb8f2a8000b7b81dc00009ca0ec0001970,
0x4d000359dc23800399793b400552c3d5400004b56aa000025bb068000b7ba87000084e359800004eda1c0000cb942c0001ff942a8000096ad5400004b760d00016f8d0e8001099792c0000988cd6000192766100016e8583800013599c4000ade203a0006b6681a00068f65358000134f9c4000322f85c00004cceb10000c9d124800012e2ac4000329c1b400056986b800002506118000647981c0005b2dc4a0004227a610007336c3b0009af922d8000099a9e4000196861a00016f8e0e800109883480000996024000194d4f200016f430d0001098b44c0000948010000194b01200016dab7900001325324000adc8c320006b6663900068f885500001397,
0x24000ade083a0006b6661a0005471380000012d59080000942c10000193760d000213190c80015bc690400009bece2000192072500016f120c800109c986400009e503a000d1e501d000027100c800013c68e00005bcb4ec001dc70057003da757268000135c214000098b50a00004c688300016e7e268001095c9fc000095a85c00004ba24900016e3a268001097b1480017a6804200004d8e160000c8d7428000b613884000093680c0001957e29000026c40b000108163040012876c8e000a8db4520005ea402680001369088000093800c000192662a000025364a0001091d134000ad7112800004a545f0000c9af0b0000121f290000326c8c800056c4c,
0x80000265666000065471e80005b320f400004a68250000c8ca418001ad68948000ff62002000048c28a0000c93b4a0000125a094000324f5a000056d7252000359a02380043d37934006c3c915c00004f281d0000cb2c57000012dd83400032e1c3a0002de6c5900035b230c800013c986400009e503a0002de502d000026f6290000651d3a00005bc9832000427222e0000264b0900006482c54000094781000042644190002b7930c800013ca074001a3cb55000004cd4a8000026dc790000b78d06400084e195c00004e32190000c9bb068000b7c38dc00128d0cec00242edc8c000027910e80006595048000094700c00004b620d0000c911470000b72db,
0x4000844022200004a45110000253b208000b680908001cc5d454000fa96918000027680e8000138d16400032dba3000004ee008000024f1038000649d9840005b38810000049b4260000c930220001ad899dc00009ca0ec00094700570007d5721500043c5b8940045cc246a007b4eac47000026e07a8000121e80400032b104400004874010000cac70b00015ae611c000d6bc90600004df8520005462672000012ba1940003238d0c0002d842a30000244402000012008780003211c440007fb8a470004a2f2290002a318948000096357e00004da2520000c98f86800012a1a4000009908220001949a2e00016d483380015b61148000d66808e000bd4ce0,
0x7d4b72100001275908000093f0ae00004eecfa0000c81c2d000013a206800032019360002db069e0002120b6d8000137db40000328713e000a8a244500073151150003ea9b89400433ab93c00004e861a0000c9662e8000120380000032d0c340002dace1a000027682b800064e58380005b5e41c00004dec6f0000c98000000012294440003260416000faa9e2a000879362900001387a5c000329964a00004ad2490000c9a0238000b75ca8400084c3d2e00056cfc06000026c4030000136285000009b542c000425ecb1000730b4128003eae9a500045cabc8200004cdb110000c8f086000013969d8000323e48200004cf66b0000cb2d3b0000b7429c,
0x32acca00002ddc45d0000256c05800064860200005b700ca000425ec520008794a1500048e99b8400270b341600004d3a55000026dd2a8000137305800009bb4a00004253e0b000026a67900001226978000320359800004b780d0000c9684e8000b60e27c000d6acc2a000fa99e25000879511500048f848d4008d8cf94200004c00b70000c8c70280001289020000323200a00004a24080000c8da9500001256814000323e4840002d9c2060005e975150003469b894001cca392800004d581a0000258133800065b405000009b4cdc000196dc67000024276080006568c600005bdc03200004f1a380000c94115800012ae91c00084e00ae000e63ae2a,
0x24e113800065793c800009ad42a000195ec71000027653b0000649d8240005bbf0a4000e6592350007d4b59180001332c8c000099f8360000487a010000cabb160000136a85800084bf1620007f99e250004a2923d0006cce98a8009cecf45400004d1c49000025b306800064b3924000096cc1a000192d0290000256305000064f14700005b5e8fa00004c2e9b0000c981058002f4e90a8001a32dd9000004a0ec800002510040000b66e020000093644c000191584400016ceb3b0000127e194000099e61c00019224450005e93412800346a8b940038fb259c00004b96ce000025db588000b74b05000009c0ca2000195665000016eda33800013a395c,
0x93a0ec00004a0644000544cf128002f5491e80036675cf400004bb02a0024073c1a8000129889400009c1d280002da9225000026c84f800012f883c0003230c0a0002de481900021282678000133ba4c00032a244400004d32140004a133128002a36714400009d940e00004a48230000c90b208000b7b61800000930cc20001920ab600002527048000647f81c0005b42c820006b6f8510000277f3b0003986a894001f5c1c6a001dc29447000026e023800013793c800009ad42a000195ec80000025f700000012b399c000328012e000425f85200054536128002f5648d4001a3541c400004aa26400002580058000654f9500005b5548e000425c0220,
0x254e3b000013b71d800009e00ae0002dd2c180000268837800065599400005bb683200004d106f0000cab3280000b7711480017ab346a000d1a6276000024e83b00001281904000093c40e000196f87600016d27220001ac69894000ffc1d2800175a9e46000025a324800064e291c0005bb822600004de40b00002403000000655206400009a08660001954ec8000026b60a8001ad7b148001a34dc4a000e6592350007d55032800013829bc00032a7ca80002ddc022000024e11380006579204000095e4ca0001948406000027625f8001097b1480017ab246a000d196b0c0000277c3b000064510f000009c04a0000196d8f70000277c3b000108619d80,
0x3b853c4a00004d92350000c95012800013643b000009ba42e0001953e1500016e96238000137011c00009bc89200004b10490000259a238000b77e148001514e04a000bd5925e0000240600000064c182c0005ba7552000048a81e0000241b4e80006448c880008460e5000004c24650000257a058000651127800128a7cbc0000483e000000caa60a80043c6909400247c1c6a00219aa2c10000258105800064a0a5c0005bd8142000424ce57000026968b0000137a86000032a08660002dde4520002b66f21000012749080000941c460002da76dd000026734d8000133a04c0005b4f4120007fdf8b1000a64b712800585648d4002eb76054005f1e749400,
0x265b918000133948c000099e61c000569a8250003594f00000012c102c000326aa420002dd4a3c000026e638800013760d0000d6a042800004d4c150000cab83b000012fb934000327148e0002dedcbe000027802b80015b691c400009b692e00004b8a470000cae22900053269094002c2540540020561235004e4f3912800013648d4000325384a00004d900b0000269d660000127d31c00032a84160000480a000000caa6598000130927800032da844000049c4440000cb733b00015b59854001a34cc4a000e659cf2000026234f000064be02c0005ba765000004c240b000026224f0000b74f9780000907c000001954c15000544d5128002f5838d400,
0x5be00ae00056d2cf2000026b519800013819440005bb69ae00004e02500000cae229000346a50a8001cc4e12e00004ec0a10000ca670a000012b0adc000329bd620005696225000359d84a0005d7669d8000093a0ec00004a064400016dd71500010858818000094208a000191e076000024f93b000012803c80000988e1800019202420003fdd2150002505a06400009e0038000196985900016cae228001087414800009db838000196467600016d0322000250a78a8001514d02a00004dea180000ca823a000012ee038000322242a00004dea180000c89a0200015b4488800009a6428000a8a942a0005e93712800a01670940000953a4600004ca923000,
0x3091a8018199ba7c000090313c00019408220000249f4a8000647b8980005b864ec00004944050000c92b580000b710270001513504a000bd3aea1000027244b80006533a8400009c912e000194dec10000262626800064d091000009dccec000193104700016e41768001ad92304000098009a0001968c670000258823800065001340005bd80ae000e65f8b1000a64d312800584ec0a800485a39be000049143f0000c85c2f0000b60681000009c1868000190a65e00016c1c200000122e17800032a8d380002dc16d00000253a52000013a31d0000324fc4c000424389f000879d21500048e6940c00270a48ec00004edc95000025f93d800065899d8000,
0xb2f40a0007fd2c07000027733b0000655a8540005bb695400004e02500000cae207000012e019400032bd8a400123a9e2a0009c1369180001332c8c000099f80c00004bc24d0000ca42918000b77b2c4000d62d04a0007fba694000ee2cd00000012bdad80000987020000192fc0b0002129d11000012309000003202c16000048449e0002129f2f0000120e3e800009088000002dd4c15000730d5128003eaa780000009608160001953a0b0000245c2f00006405bd00000984020000192f49d00016c22228000122b96800032840200002d8365e00002409000000650d200000d66093c000e653e00000025820580006553054002993484a001612a22a0014,
0x9d315000bed55b6c00009a30a8000195c073000025af320000657902000009700ca000195ec520003fd75150002509a19400009be030000195185400016ee00d0000134d14400032e42260002dde46e000026b50a8000657b3b400009d1cce00004aaa470000cb682b8001097e148001f55cc540010f26c25000e3ec970801e819020000009030bc00004834800000ca134f0001094fb20000095f816000190060000016ea41b800012270ec0000910c440001911a3c00016c612000015b539680000987020000190180000016d64058001095b054002993544a001613ae2a000bae8e0e800012f903c00032c616e0002d9481d000027110c800064f483c0005,
0x33c0c00004a207900002656660000b740a5c00009d40ae000195b497000027472b8000657115800009ba42e000195661500016ef629000346b78a8001ccb3508000faa6640000026e39380006405924000098c94600019051270000244e0f0000641e178000ad0889e00004cbcab0000cb314e0000b7041d800009b71e400019652c80000241a1b800012b302c0003207000000426629c0003fe234f0005846a894002eb7483000004da86f0000ca653880001379148000325052e0002dcfc1b000026c4138000129d82400032a14280002d85401000212d50b0001ad7b3b400009d1cde00004c804d0000c955238000b7b415c000adbf1620014c9a625000b0,
0xd31280043cec0a800433aac84000049eae00000c83d4d000012662900008492c7000004dc0330000ca520e800013990e4000329695c000a8ae82a0005e9373380001333a44000326a0ca0002dd341500021296668000122348800032b8044000049c2270000caf208000012fb93400032d04340002de8c4d000027602b80015b7e1480021e5cc5400123a702500102ac9818027278e0d4000097485400004e129400016cce1500001356438000099961c00004cfd0e0000263b5f8000657b2c4000ad74c540006b55e64000025022f800064891800005b49654000049f6260000c9273280001296980000094b8ca00004a7e0900054575150002f5848d4002c2,
0xd4c40001919021000024532f0000646d18c0000943190000049ce5f0000c90d0400010870818001a3b346a000e6262ed000027462b800064edac40005b494ec00004bf4b60000c9272000001245010000324b936000049fc270000c8ab2d000013512700003287a180002d984440003593d0480043c6989400247c1d280022e2e4f30000241c00000064c082c0005bcd93c0004240905000024bb130000650c824000093f85800004d2c360000c9201380010910270001a33504a000e63aec10000258120000012ca99c0005b99cc400004a76400000258c33800064bea700005b4f41200056cde01000026d50b000065a313400009d80ae000425f8b10007d4,
0xe6a800013ae2100015101000000bd0ac1f000b084000801b4c4f8100a1791ec2c0000488ac10000ca67338000120fc44000323d4c40002dcdeb1000359d8150001ff57c98000092ac0000004886220000ca1f188000b71913800084308880006b65aae000027880e80006599010000090217800004840b900016f4166000012b282c00032d10340010f3ae2a00091eb01a80071e67b2000009491a000004b2e0c0000c9b1068000b6b1124000849c0ec0000497ab60000ca7149000250e2814000094495c000194586c00016e4f8e00001341be4000ad730ce00004cce670000266f588004e0b98a800299c1d28001611a4520000268a9080006463898000093,
0x918000193789d000025c017800013c72a800032425960002dcbc900004a064010002a20601c0000965018000192bc2c00016eef1b00010921a18000ad4851600004b782a00002584140000654eb500005b701e200004cbc9000068c56010003980f4440000974c1c0001936208000027831b800064e0034000ad6259800004d3ad40000c9c91a000013080bc00032c69be0002dcd0e6000027600d800065c486c00009e4c3a000426d2d500091c53010004e011800006ec0b0c400004963020000254a6a800013ae0e8000325d6040002dd1d030003584f010001fe0635400009345c800004e981b0000cac30b0000b71d214000843511600004dac320000cac,
0x5f00001292024000329e026000a8decb1000badd35f000012921b800009bfc3000019254180000252c0480015b338f8000095fe12000195f21800016d2a91000013632f800009b8cdc0002dde8180002112c0480025137ac40021e761280074e1369d0000252125000012b882c00032e19180002ddb6f1000211bc4e800012e03300000942596000194bc9000054464010002f4072880000932d44000049b60600016e414300010890bc4000096f09200004a04270000ca943e0000b720a1800084701e200004cbc9000068c1e000003982c9000038f0a908000049aceb000026360d000013bb1cc00032d75cc000568d602000358074e80001290a3800009e1,
0x2600123ccb22000024db0f80001210888000323897c0004239a0e0002b678498001ad7b2c4004d74d882000049d647000026d9790000648498400084cec7400056aa2020000240c0000006413818000093fc4e0001908a5d0002b71b1d0001acbab94001ccb259600004a0050000024e628000012771040005b47cc200056d62350003594a6580001280330000093b882000196de7600016e08358001088f984000d6a4c6a0007fade2a00087b57420008669c11c00009b0812000049f0260000ca3c180000b6aa9280000994cd60001952e5200016d9a238001ffa828400151994c600004a3e080000c8e5118000b7558d400084b197c00056a580900035a70,
0x7000064c38a00005b9185a00042698d5000546f819000628020000033d1583e002bd88a0000002427910000126daf8000328c97c00004c68be000026c7910000126daf800032d55800007f81c000004a028538000131d30800032dd54a0002da0a87000025a54380001323104000094495c0001949ecc0004a00a000002a216004002eb1ac44005dd1343f0000254f1f800012b90a80005bc1030000424e03f0000254f1f800012b90a80005bbf830000424f013000545c40a800013648d400032cfc740002daa06f000026c91a800064ba0a8000d67441c0007fe086f000026c91a8000659f8e80005b540de00004d92350000c974150001ace8038000ffc19,
0xbd09e1e000a6445008026d449008000090a8020001904327000026de0b800064cd44000009b7c2e000197028a0002b4ff43800013c0a28000326744c000049a2a30000cb690e0000b67201c0008466a1600004b12870000cb81450001ff77c24002470a002001380b21f000a64230b8000127d2280003268a440002d996100000257d32000065b8ae400009dd8e6000421b617000024fa45000064bd85c00009a38e40001958d270007304f010003ea0635400009ae10a0000499a5900002632088000646da140005bd594000056d7290000024fd458000656b284000097fdda000195ec0b000025d007000065b40dc0005b69518000424500d000025d00,
0x136421000009c1ca00002def6e60005e850010003460f470000096382e00004a04a80000cb7b528000b6c786000009b202c00019468c000016f7b528001097147000009dc14e000bd09e0200068c1f00000bec1e34400009764c800019204a800016d8e0e800013a315c00032ded4a0002db1e16000027462b800065bda940005bb887600004e60730000cb70538003980d800001f513d0800004c4e840000274b6a8000b600800000841880400161080840000262742000013b0284000328a50800004e96d50002b45c010001ac022a000009bb54a0001931c170000250254000064c7b1000009a50e0000195c4a8000026ed52800065b829c001510640,
0x4996a8000027545f000013b89cc0005ba9d8200004d8d270003581f000001fe31100003b80a19a00004b380c0000cada0b8000b7b8870000843c15000004b1d1c000027705e000013bc3180012819004000a88363e0005e82c8e000012c705c00009409500001931ec4000026946d000012d10b000032a546c000425c51c00002770538002a2278080017a08444000d186e860000262239800012bb20000032cf93c00042314860000262743000013a5b54000ff1940400094008c40000277053800064c52180000989d8000004f10550000cb4b6a8001ac32008000ff0152200004e14940000cb57708000b69d25000009bd5d000004dee9100016e7941,
0x648f9080005ba184600004a3e420000ca871a0001ac7a17c000ffd50be00004ee2160000243700800065a4a880005b4e488000421749000002501038000649c8240005b428480004217643000544cb2f8002f5bc9cc002ebad8120000499c620000c8ba0300001285090000322ec8600056da66e000358ea210000134310800009a1c680002d9be5f000212e3618003479aae4006c37659a00a1b920020000241e00000012320880005b09cfe00004d682a0000273c3f8000655b204000845a502000049c500000024d542000065692180008481c3800004e362a0000271c1d0000b7963b4000099b026000195ec3200016f6a6a80048e328080027007582,
0x4afe640000ca66098000b6e883800128c1dda00004afe640000ca65098000b6e8948000096c64400004f1c1d0000c9bc15800012e0834000ad7101c0006b4e0920005eb084a000af69e2c400009988780000483a3c00002462108000b77b060000844d41200056cf4840000253123000012ba8a800032a397c00004e881a0000caae1a80015bae210000d6bd8300007fa64090005467c4200001298b9000009b386a00004eb88400016e7e0980010899250000d6bd19e001b33a0800000241e8300001231084000320fc44000422045f0002b7512f800013aa0a400009a0a3e00004b66290000ca83298001086f97c000addc4e6000e654ea2000024a1118,
0x10801800000ad1884200161080010031788f15000012b4274000323548a0002d9742200002500038000646a8180005b4284400004a00070000c8ce030000b689090000ff2ec86000d1da6070000245c2f000064d81200005ba74a60004218021000024f603800064538900005bbacdc000422fa53000025b306800064b42740005ba9cdc0004233a64000545212180043db0af80040a4988a00004bd02e0000cb54398000b7759b800084be83000056ccc35000026831a8000136294c0005b9ac26000425ee910005e97f1580001250a740000941c860002dda66e000213353980015ac999000270760c800004b62ed000025c0068000b73704c00084729da0,
0x4f1c1d00016da1060001adb4aa0000ff7401600004c0c100000caa75c8000b6ecb34002471700400138047240000252661800012ce228000324f24800004ba08a000025d9668001ac0c800000ff1ac7e001dc05882000024d10b00001353b8000032351c000004d9c820000275c420001ac28008000ff08d04000049a216000026eb700000646a2180000931cc0000049c20600016cf4700001096720800009d7108000a880a000005e86b110005841ba14000093200c000193a0cd00016d3a6e00001355b84000329e4b000004e1e570000cb832b800013aa06c00032e183a00056ef6e600068c4d010003980e988000092c60400004a95060000268e8180,
0x43c0e800002470a17800004aece10000261670800013a042400009d090000056808000003583c008006cc3506000009a00e200019498f200016d356a8000129c354000097616200004d70320000cb0a4a0002501f004001510057600004a6ad5000025386a800012ec2ec00009c292800056856010003581b000004e03588800fbb2355000004a4c76000027640e0000647401c0005b4f15000004ba08a000025d9668001fe3280800128075820000499613000026f6190000650240c00009868200004254ec1000026c6938001fe0f80000128188800014c854060000275c5180006493190000093ac0e000192782a0000255423800064cfa2000009e253600,
0x4d569b0000c9824f0000b7ae28c0017a13404000d183b21000024a034000012a1834000097441c000192f04800016ef82980010888484000adc46400009400600000544621080067a22210000093581200004e14180000cab90b0000b7a886c000843550800056c6d27000026c3510000646aa100005bd75aa00004f0c73000027930e8000b7bdb98001f506c000010f09e8c000026d619000064e48a000009b5864000194d0940000266a6a8001ac00800000ff18804001b308e45000026ce520000646491400009b182c000196bc8500016e4143000108688ec000098dc22000195a41600016cd5030001099b954000add510c00004c6e850000cb5c51800,
0x136fa80000094715400019482c100016f6d5280025002800001511ac4400138078c1000027636000006465af400009811be00004ae20b0000cb283e80010953c7400009d8d800001958d270005442a008002f410a9c00009395ca00004c2835000026961b0000651004000084ce54e00004edb110003fc030000025022888002eb188420044311889000024ff82000012cec700000963818000191e68900016eef848001ac1e004000ff13912000049fea50000264f6600006479a240005b6759800004ed8a50000c8f3448000b777c24001280a002000a88c202000a642304800012ec2cc000323247400004e14940000c8d12a8000139215c00032d50fc000,
0x6b560d0003ff020c000250e7038001a34cc200000481c400000c8db2f8000b7bc9cc00084ad1d2000048885b0000c8db2f8000b7779b800128c0430000a8b9a18000025ce070003469b2f8000094914200004ed0570000cb545f0000b77d060000844b0120006b3a6940012167e58801aa845a1000009359d600004c6c11000024d242000065aeb98000ad1ac040006b058010003fc1b5480001379a9c000323953c00004accde00002611080000654e1f400084ce62000004de6a70000cb6d888002a2228040017a13404000d183a89000024ff82000012ce830000093cd12000195df090002b450010001ac11b44000094f0be000191caa7000024e6538000,
0xd3e04c001ccc1d280010f39814000026ed380000656720c000097949c000196b8840002b6fe0c0001ad3a84c000ff4cd3000004f0c1d0000cb7a920000b6a785400009a4c6a000196ac3a00016d72150001ff82060001289acc0000049e4440000ca2242000013211380008453c2a00004d26350000cb561d0000b6b90a800128bf830000a8ce613000b09364a000814ee210000094c60800004bbe0e0000c92a82000012ed038000324b126000569a447000025615b800064b90a80005bc6c8e00004a9e2a0000cb3b1d0001ac6aa10001ccc1d280010f4de6e000027030c000064e6c0c000096940200004c7c110000c8cb030000b7a21cc00084d71080005,
0xa744d000025cc280000137eac40005b9e62200004a0a8d0000ca3403800012712f800032b1d8000056ef6e60007301e000003ea2c900004330f1f4000049e0070000c8cb8e800013b1b0000032b1a4e000568140000035862010001fe201dc00009dac38000191e00700016ccb948000131bc6c000093954a000196bcc0000212c693800250310080015101d5000004992df0000275c5180006465818000092d5ca00019318a900016ec693800013aa2f80012807400000a88a61f000bac450080115e45210000094c454000049a40100002461200000646aa10000844f81200056ceaa800002458200000646aa100005bd517c00004ee2730002b52c048001a,
0x23330002c214c0400175846000022bc3e6080001265b0400009b1a4e0002d8c4020002100c2800001385250000324e81c00004dfab10000ca797300015a2b008000d607400000d187e43000027625100006465a1000009c1d0800004e105000016ec6938001ac31008000ff01dcc00004bb88a000025d932000064d0a9c0005b9b9cc00004cfc8a000025d932000064d0a9c0005bbf562000a883a000005e8530f8005842380400f40224b80000486e320000275c4200006555a6c0005b4e8aa00004d7e500000ca160d0000130204000032aad360002dcf2c6000027470d8000655f9400005bd01cc000e60c8020007d40e498000138525000032d5dc20002d,
0xca1c000024f4938000656e9dc00009e0c3600004f261d00016f6b8780001320b0400032db54a000bd0d60200068c07460000132f240000326c51400004bb20e0000c9c00680015ac4b2c00009a7dac0001944e8a000024e754000064c40740000969050000195b4d30002b74b4d800013c720400009d08e6000197261d000213696a80053232008002c20312600004e14940000c93a070000137eac4000329e5cc000568ac020003581e06800013c187400032c5e3e0002dda626000024ff13800065130440005bd50360004219c060002b6d4510002a283af40000969412000049f2070000c8df218000b68910c000094701000056b620d0000257a5e800065,
0x63580005b351e000004c3a100000ca4c6b0000b7670c8000095a93c0001944a8200016f5c4200039835808001f50382000004c54110000c9e28180001340c70000846290800004c4e840000274b6a8001fe2c8080012808c00001b306e840000262742000013a5b540005b1880400042018d50000275c4200006555a6c0005b4e9a0000049c8410000cb8f6e0000b755a6c000849e64000004e1e570000cb836e000013c987400084dedcc000e60ac020007d41d000005842000400671220800000486d22000024cb54000012e8b840000935508000193b00e0002117b420000127028800032b1a4e000940b00200054423000002f41b94000009d58aa000191,
0x2db000024ca610000656d4700024794024001383591c000024fa31800064f2b6400009af1840001945cc7000024b98e0000127d18c0005b8ccaa000049ec410000ca6d170002f524048001a36cc1a0022e72022000025633e000065209340005b7d04400004b462c0000c9fd31800012c51a0000328690c00004ac622000025a3160000b710930001a393024000e635a33000026bc61000064620cc000099ac7000004cda2e00016cca2a800013b996400032c745400004e3e3a000210d06e000012f793c0003207652000048c52a000210d50300043d24048002476c81a0022e7228e0039cd210401e1803d3440000974166000191a2f00000261d080000652,
0x13c0021e9402400123b560d00154b914700186a900880000968c58000194002e0000260318800065061b0000ad311b000004bee6d0000c8ca210000125e81400032c70e600004e783a000210d03d00001345a580000987c62000193f44f00016ea87000015a6a818002996c81a0016170a8c000bae5706000012b1828000325f22800004d2e7c0000c9df1580015afa0880000968c58000193fa630000258a340000650d2180000958c4400004b462c00016e21260003ebc18740021e6b41a00123cb4a70000259f06000064e69180000973c90000422aaa60000255c32800012c10b00005b8194c00004d37170002b59a11000012263c000009da90e0002dd7,
0x3d0000263a26800108af1a0000097dd2e000192c410000025fc188000642103000009b710e000190d0220002b5833e00001211ba80000913c04000191383d00016c471100015ad08b00033de2c3a001b33480d000e3e590e800012d30340003296a3800004a88480000c83b168000122607800032108020002d93e3e00035b2b1100001204800000321383c0002dd78f4000212641680015b968040000927c7c000196946a00002447110000644e9700005bda86e0014cca612000b09a6200000127e114000327c4dc00004d632a0000c9f90f80001211800000329a4260002dbe84c000212150200001213804000321743e0000484e010000c89c1080015b1e,
0x18000096680e00004b460c00016f662d8000124887c00032074d60000493a5c0002136a1b8003ead90340021e91d9c00004e48740000c8d1128000b79d38800084c344a00004e7f0100035951060000136b0380000962818000195e9140002115a3980001384b88000325d54c00004de9140000c99c2500048ed683400270928240026bf288e006db11f948000127e114000327a10c00004c3a100000ca33170000b7339540000935882000194da13000359fa11000012048000003222cb80002dddd100002121c0080001230ca4000328d49e00123b560d0009c38b468005332bb8c0000975c54000192f468000025cf24000108ae9a8000099b4d80001944c,
0x50000cb632c00048fc2074002706bc1a0059fcb410000025fa27800064070e000009e0438000191ca5a0000249d108000647d81c000ad1549e00004d3ed60000c859240000129fac80003270c7c00004b9091000210920f80043d23848002476cc1600004b364a0000c80e548000137922c000321549400004d3ed60000c8590700001332244000322483e000a8b4c0d0005ea5246800815c90b00000954494000192d268000025972b000012ba82c00032580cc0002db300c0002b5c92b800012fbc7000032ae142000048bc3d0000c827410000b77b3c0001f592c240010f35aac00091f933180001309af400032af1a80002de52730000275d3a000065969,
0xc00084d783600175f181d000c51a6878000136f29400009b942e0002dec8550000277e2b00015b8c1d800009d70360001964e25000024ec03800064940900005b15048000049221f0002b7342d800012a296c0000958d6a0002dec6580009c38a0e800532d416c0000962818000192c04800016dd315000108be16c00009c496a000193be2b0003fdf46e80001384b88000328163800004c0d1c0000258a340000650d0a0000097608c00004bbe0e00016e64260004e1c3074002996b474000048167e0000ca9d5f8000126d10c00032add3a00056e30f60000274e128000127d97c00032d6c360004264e7300002454120000124887c0005bcd0b600004ac6b,
0x16f711c00053328048002c26ac1a002807288e004d051e32800012d08b000032518d000004db0d20000cb3c810000b6a408c000093b4040000493a210000c8fb03800108c935800009a4d340001932a290007338a0e8003ead48a80000958458000192d22a0000256115000012c08b00005b724ae00004bef1c0000cab814000013033480003274e0000004a6e940000c9da0700015b7b3c0001f56b41a0010f70e8c00117259330000124f96c00032d322c00004ec81c0000cb410d0000b78ca0c00009744cc0001965c1a00016f6a0e0001099106400128d6a500000496e250000cb5c208000130fa6c00032d74d200004e6c590000cb1e2b0000138f95,
0x9188b800019272d00002b6b318800012c1a04000328382600004be24f0000ca164d80015b77430002eb940240018a3591c000024da31800064f28c4000097e21c00004c364f00016e2e8e0000125d98c000328cdd600004dccdc0000ca6d170002f524048001a36cc1a0028072646000025f25a800064b0934000097a81e00019330680000259b06000108b18a40000975c5400019302220000264126800064f92d40005b68c58000e64a6120007d5a692800013b28dc00032cf47c0000490e3d0000cb803980015ba708c0000973c52000192c6060000243e2d800064d1924000add5046000049e662000024fc038000b7b688c0000973c52000192c649,
0x16f4e03000013a286800032dd0720002de3806000027260c8000659e0e8000d6d51ba00004e02dc0000cb6d1c8000138e0e400009cf0740002dee23800091f850e8004e0d8034004d7964e600004ae64a0000c85d718000136d29c000845782e00004898020000c9d6070000b6bb8ac0008464c4600004c662e0000c9f5078000b6ea038000845dc1600056b2a290005e963268000121c220000095cc16000192a60a00016dd1070001084e0f4000d66851000004a90290000c9a31600071ed4034003b8e2d1a001f0cb41e000027291b8000139e0680005b08c4a00004958240000c8ec548000b606878000090383e000568d65b000026bc6a000064459d8,
0x322ecdc00004a680700002535128000b66507c000091a844000191a006000358c13d800012f50bc000329e4d20002dc122b0000249c1e8000656d3d0000d63684400004ac47c0000c8e121800533c6074002c2691ce0000497619000027351c800065b83600005b3283e000048d4220000c8d0030001ac60b9c0000936a1c00004d3a530000cb264c0000b6478040000927c7c000569c243000879af0680048fc12ac005529842400ff4224dd000026a65e80006594ad8000094e44a000196383a00016f2c5b0000129c89400032c703200004e783a0002134b26000012a9930000095dc8c0002decc370007d78b0e80043cd487000009b99ba00004e02dc0,
0xcb351c8000b7b696800009360b400004a7c5f00016f711c00048edd83400270e1c3a002d24a0230000266c1700006506040000099b05c000194582d0002b5ee7c00001307028000097d41e000192dc0b00016e2c1680010909be0000099d05e000e635e0d0007d7854600043d2f19400009684580001928c2e0000263c27800064a41bc00009574ca00004abc2c00016d923c000013198b8000327e50600004bca2e0000ca3c2780015aca8a4001f5e283a0010f3530b0000250213800064210f80000937e16000049c42700016c6826800013ad38c00032a584a00004eb61b0000c8fe758000b7693b4001a36b41a000e670e8c0010ce5f24000012b11f00,
0x1283689400004870010000c805848000121c00400032140ba000569c243001171bc0680090bc61d800009de47200019652280000257500000012bd02c0005bcb022000049b4060000c8421e8000b7c01cc00084d2cec00004e6a390000cb661b800398dd834001f5e343a00361c912600002668098000644796c0005b644b600004ba2660002b5f90f000012058780000908c000002dc184000002438200000121d8780000911c02000424584000002427008000642e9000000909c0200019138210002b63c27800584df834002ebe088200004efe1c0000cb352d0000126c08c000093680c0002def23900035b4e2d0000129f17c00032d51b8000049201f00,
0xa65bf06800585c5b2c002eb9101e00004c746d0000c946170000131e13c00032520c600004bee630000263a368000b6c9100000097e48000004c784f00016d9514800346e0834001cce281a00004f180f0000263a36800064a30b8000098f09e0001929066000025f927800065633d40005b6488000004bf2400000263c278000b6ca8a4001a36f41a000e671a1d00102a453c800013089b400032804f400004eb4570000ca963e00015a5db40000093d80e000192680700002535128001086530c000091ad8a000192440900016cfa31800108680180015130456000048c45c0000c9c6240000b610bb800084a24d200004c3e690000263f188000b74c26000,
0x9155ba00004dcc8900016f665e8000137522400032da46e000fab500d00087a5e09000867c59f000009c6472000190128b000026d0858000642a8e4000098345e000194d289000026f44880010848244000092483e000bd4be1200068da618800013398bc00032c64720002d81207000025361280006461bbc0005b1543c00004b94910000c890188000130684c000098385e0002d9241f00073245090003eadf034003e1e351a009c9a228100002640088000653684c0005b871f200004c6a4f0002b5ee278000133f04c000328387200004dd0340000c88f3c8000124807c0008484d0200004c80110000ca1c080000b6f2818000098cc5c00056ce82f000,
0xcb181c8000b7b887000084d044c000049d24100002501038000b7be1d8001f57001a0010f704b2000026d37700006404bc4000090101c00004ad4280000c843008000b64381000084074b80006b0ab24000025d049000065320c4000099e4260004211e92000026694a000012e824800032bd522000421206d00002664188000133c84c0005b2483e0018a3780d000cf78606800013c3874005cd940aa00004efa560000cb2b150000129c89400032c70740002de581f0000243e00800064341740005bd282600004a74600000cb4b1b800346e0034001cc9101c00004ae05a0000241d00000064c102c00084ca4b000004e5c73000027403a0000b7a6220000,
0x68b9fc00004972b8000024fa318000b71989c000093d8a0000049fa4100016e6d1700048f25848002706ed900014cf161d0057e90f4080001369bb800032024d400004ebc750000c855220000129104c000094ec120002db921e000026694880015a481a800009d795200004892020000c81d2e0000b7bd9d4000ad2483e00123cc0120009c38359000013b0960000320259e00004da10b0000c85512800013908e800032d38360002de880e00002539128000646010c0005bd84b00007f92102000025c3488000644907c0021e97c2400123f0812000027850e800a52d80a8000094d84a00019642b6000024b0150000129b0940005bcfc040000480a000000,
0xd3c130001fe310bc0000928c46000191bc2700016c0e0f80010835970003666c81a001c7cbc120017378509000012d248400009ad86c000192ba65000025d6718000654b3b4000ad37802000048422c00002468110000b67118c00009290460001932487000026e5440001087f030000092e4c6000192042700091e5f090004e0d6130000097b9fc0001953640000024d3200000126d9140005b6548a0000481c400000c99b060001ad6c160000095e97a000193d6bd000025f426000109948e800009c6872000196ccd200091e4c090004e0de03400552e29fc000049f4630000c9e5048000126d898000323f4820002dcfa3d0000254c4b8000653f04c000d,
0x9852000242f045800002754220000129108c00032dc470000422864c000025d307000064c48300005b5f056000421f4630002b5447f0000127d18c00032519fc00004972630000c9920e0000127208c00032d504600004ee238000211cf14800584de834002eb948240018a70627000026b240800065019ac0005b0747a000048aefa000024590f8000b61189c000091087a000191722600016c62408000126f09c000321acb8000e63760d0007d6524b000012fb8c0000328a89e0002d96e4f000024d52280015a0eaa0000097b9be000190b0ee000024de138000642c87c000ad08c7a00004a04070000c8d5228000b65c9cc0000902df4000049241f00016,
0x68340000b67498c000d68e9a6000048bb090000249c1e8000b720934002c29282400175b7868000024b9340000127d18c0005b640d000004aae660000c9d061000012f28bc0000924926000194da2e000212c60f8000121f4a400032b8dea000e63560d0007d65e48000a53c5874014b24384600004ee241000027810e0000b797840000099d05e0001950e3400016c58000000122c87c000adcd470000049a6450000c8bf138000b69d90400084dd42e00004890020000c99c548000b60707c00084de4720014cca612000b09bd7c0000139793000009a1c68000190b000000024590f8001099abe000009dd4040000481c1f0000cb791c8002a2d90340017a,
0xdcea00004cf46a00016c55938000134fb5800032164ea00004c6e6a0000c8920f8002f52f848001a36cc0a00004a9c0a0000c99b158000b6b41a000084328e400004ad0680000c8e9318001fefba840000928c46000191fa2700016c46430001095bc24000090e142000195a8ee0003fe007f000012f503c0003228daa0000493e210000c99b060000b6b41a0000843a4c60007fc7478000024ca610000654c0880000930cf80001956eee0002b64126800867298480045c6f01a00324708c90000278518800013083f8000099d8980002dbee3d00002446430000655bc24000090e142000195a8ee0002b6007f000012f503c0003228c5200004b360c0000c9,
0x826800012138a000009008000001908a010002109c790000124e88400128161de00004804000000c8441f0000b6ad4a4000841643c00004cce6a00002679098000b64907c0036694c24001c7b7c0d000ee38254800012fd13c00032038b8000049f8a90000c855278000124e8f4000320884c000049a8450000ca11080000b6fd13c0008408c000007f8b30b000026bb788000644907c0021e9802400123b6602000024462d0000644e8f40005b66c940004201c1e000024210f000012228880005b15494000048447c000026ef8480006411800000841661600004d76f10000c8920f80043d29048002476f81a0026bf0727000026dc6b000064071d4000098,
0x80e0005696c17000026fa280000647e81c0005b2dc0a000a8a7e430005e8ca208000135905400032c29600002dc746d0002116565800013290c0000094ecc2000194a612000212263680015abb9a00017a3a4c60019ed1443000024d44d8000129f824000323f44e0002d9aa250002b4a3540000122c2a0000091643e0002de32a8000024590f8000658d1e4000d6620d00007fbe8560000270a58000064c31a00005b7dcda000d1994cb00002652180000129d98400032884980002dca6120002b553340001ad133d0000ff3a4c6001dc54cfe003da50c34800013a086800032c64720002d81c8b000024fa3180006461bbc0005b1540800004cce4d0000c83,
0x3c0000b65e814000844e0b8000048b050000026ec448000b65e014000844e412000a89fc620007d4c88b000012b29300000974dc40001931e6800016e9b5e80015a5aa4c00009160a000004dd88900016cfe03800108523ec00009cbe22000191fa0700016ca5028002509c1800021e368c60022e3dc56000027414d8000658c0e40005bc01b8000420b0d50000248602000064238880005b06a080000493a040000c829008000b610000000ff165e800004dac700000cab34d8000b7ba8e400084a2c680005691e2700002447110000640e0000005bacd3600042516340002b7741c8001ac4807c0038f84c3600004f0e1d0000cb0f5000001391064000843f,
0x940000483800000211814b000012a88a8000326616a00004a88680000c99c0600015ac1110000093b40e000192685a0000253c2f800108d10b0002706981a0014cf24c8000b0a5e218000121d90c0000927c7c0002dac256000026953e000064c087c00009015520000481c0000016c440000001222888000ad6084e000049da070000c9342d0000129e17c000846885800123f241d0009c1a432800012a8b9400032a78ca000049a00e0000257372800065ad21000084af4b40000487c5b0000c86b928000b7961d400009d043400019696f0000733900e8003ead4834004ae9802400e6ea13100000253a04800064819100005b2dc3200004a807a0000270f,
0x58000130a93c000849f18e00004ad4f40000cad6820000131e044000329b56400004ce8130002109d8a8000133db40000d6bd22800123f201d0009c1c10680139d23c3c00009d387c00004ea61b00016c47188000133684c00032274b80002d8d4410000266d1c800013ad86c00032db5ae000425a0ed000024bf7600006576c2c001f56fc1a0010f7081f0000241a4e0000136c45c000325e93a0004265e1f000024050f800012108000005bcd4ac00004e4a3b0000c8f8618000127d01c00084dd45c00004dc4880000cb4d44000013878e000032d78ea00056ef239000a65bd06800585c30740052995db200004d3a9d0000c96108000013a006800032008,
0xa002e6c882e000025455a800064f8b00000098cc220001943c6d0000262335800108fc8000000915000000049221f00016e152d800012a2ad4000328f09e000e67281d0007d5bb17800012fcaa4000098f09e0002d81c5a0000249d2e0000642a93c000091609e00004d7cd60000c8592d0000122f30c0000907042000191c50900016c672e00015a4907c0021ee483a00123b78820000243b140000122607800032108020002d93e3e0002b72b740000139306400032db4380002d8ce5c0002127b8080001377440000d6cb4020000493e3e0000cb4a768000124e97000032da86e001387221d000a65bf098000130a93c000327c8f000004c66110000c9f12,
0x135fa0c000327887a00004bee4d00021347800000136521000032d2c52000049c2060000cb5d0d8000b7898e000084da06e00175c8a12000c51be06800a53ca2380105f4209e00004d7ad60000c80e06000012ad4a4000321546e00004b14280000c823000000b6448a000009084000001911604000358382b0000138534000032271220000480091000024270f0000b64e884001cc1621c00004ef8a50000cb017e0000b62cbcc000091203c00019043290000241c0000006422888000ad2483e001f0b7c0d00102b920d8000131d30800032b0d2200004924cf0000cafe1b800013bd9d400032d50ea00004e8e370000cb717a8002a2de8340017ae4c3,
0x4e38560000c8622e0000b796b08000099a05a0001953ad400016f476c000012c9090000092fdd8000193440c00021368010000120e97000032da86e000facc212000879a45e800012c51fc000095449400019392280002132952000012b58a0000322243c00004b90910002134c1e800013ac0f400009d7cae0002deccf00000269b69000065b48dc0021e9202400123b780d0012bb935e800013348b400032af1a80002de52610000275d3a00006596894000093ccaa000049ec0700016f662e0000129d98400032da86e000d1cbe12000731a6150000129c89400032db0380002debe1b0002131c3f8000130a84000032d38aa0002defa560004a32c35,
0x12561a0000093ccc60002dc3509000024c3000000122321800032a64f8000424424c00087a4c0900048edf03400500e451c0058b20c6f0000272e34800013a01d00005b3463200004d94560000275b420000b66b3f80000936862000048d50b0000c8de030002f4e0034001a3e1596000e64aecf000026fb7b800064311700005bcb47a00004e88580000cb4714800013898e000032da0040000483a5c0000cb6a1b8002f530848001a36a06e00004e3e3a0000c8d11b800013a215400009e00760002d9ac270000253521000064fe93c0000956814000196225800016e21260001ac6d0b80000980862000191bc0600087a480900048ee02b400433e44c2,
0x49fc8b0000c84145800012210f4000841884e00004da3090000c86b2e00043dc2874002476f120001384b209000024de138000647998c0005b7d084000049fa4200002503138000b6fe9a40000980c4400004a06270000c9e0078000b7340b4000848fc620006b43509000024c32d8000122321800032a64f8000424424c000a67830e800584df240002eb9682400004b4c27000024d5448000127e1140005b2b0b200004a72610000c8b90f800012f89a4000099d1260001951079000210f3760000130298400009a352c000194c84c000210fa3180043d30848002476ac4c000049bc270000c8f3318000b6fa108000093f48400004a062700016dfd340,
0x65bfa280008436d7a00004aecbd00002742820001fe33008001280a9ca000049a2160000263842800065a52080005b3503000004d34150000c9804e8000b7a520800084b39ca00004eb8840005e84d0100034620b4000009bf20400004e16cd00016dc335000012c8aa000032cb5e40002dcc8b90000269a5d8000137a8c80005bd29e6000bd0940200068c4600800bec07214000093455e000049c2060000cacd0b0000b7ae86c000848c95000004eaae50000275c5180025012804001511643e000bd044000051809f020141aa3c874000096f920000194ae45000026cd938000640e8780000959e400001911e58000027404d8000644807c000ad08c8a0,
0x568cc020003582c428000135e208000323442c00004c70850000c8d4510000134194c00032b390a00004d78820000cb5c420002a2208040017a140800014c8189e0000261d4f0000135921400009d013600004eba5500016eed758001ac26808000ff1098a00004dbeae0000258b4380006573b1c000843e15c00004db60e0000254d34000065bd0700005b398cc00004ee41c0000c8ee038001ad6e21c00128659c600004b880e0000cb09370000b7af9d800009d34ec00004e9c5500016f7d820005d615004003141a0440022e01aa20000275c420000646daf4000095d93a00004f0c370000cb42820001ac34808000ff0957a00004b3075000025915400,
0x656e21c0005b70cdc00004e86bb0000cadc438000b73228c00009cf434000195383200016f667980039812804001f51a8440019e81c00001ee49e5980001291904000328e10a0002d9a21d0000273a1d000065a52080005b3502a00004e743a0000cb4a410000b7670dc00009dacaa000196b88400073059010003ea20aec000095d97600004e850400016c570100010821004002c200dca000049a21600002638428000646a1c800009b74fe00004d4487000026f5288000655205400084bb4a00006b59ce50000275c4200034620804001cc158bc000fa80a020000244200800012340880005b02d7600004aecbb0000273c3f800064bdaec00009d0a0800,
0x945f218000545280c00001296824001a39c5a00022e3a6bb00002663888000133984c000324962200004cd6130000c92e5900015b7ab40000ff76128005b41390f00002632088000650eb7000009cd13a00019564eb0002b458010001ac21004000ff00c7a0000480a59000027480d800065190440005b875dc00004acee4000026274100006595a7400084ac9d60009409c0200054442428000130b41800009d0d000001943a10000025fc86000064712180005bac9d600004e809b0004a02b008002a234088002eb0310a00004e80820000275d2a8000b67f274000098753a00004d64eb0003584a010001fe238dc00009a70640001930a1c0000258d06000,
0x137794400032ca0ec0002d9f8610003ff010c000250e32ec000095dc8200004c6e300000c998158001085e9540000931482000191f8610003ff000c000250e3838002999c5a0001dc26cbb00002663308000128435c000099451a0002dce813000211ce1f0000126d21400032d013600004eba55000212730980015ae78380017abd5a0000e62709b000026723f800013ad8e800032d01360002ddf01800021273098001ac9394000009bfc30000192512a0000250814000012d883400032e103a0002dcb48e0002111e040001ad7d060000ff4b412000bd4d4fd0000240a1f0000650f92c0005bb0018000048d4220000ca1f258000b7af15400084b7ca0000,
0x93a80e00016d3f048002517ab9800009e083a0001920e62000025101a80001289020000ad7781c0006b26903000024ee208000649f8240005b74928000bd5eed00014026d210000127a2240003288c620002dbd45e0000263108800065118400005b910bc00004c62110000ca08080000b72f1a8000ff7c45e000d1d42110000242c20000064878900005bbac68000423d63400002521040000647a2240005bbb4a00004218a5d0000262508800064f31a80005bb40a0000421cc41000546581780043d97a6c0040a9e55e009f292461000025086b8000130fa6c000329451a00042600180002b5ce070001ad351e400009e403a000196c6e900016cbd388000,
0xb50940000d68f49c00004a06070000cae80c0000134d05400032bac6800056c1e4b00035acf500003ebbda94006ec48cba0000484a5d0000244a0f0000b784860000849b82600056b9094000025cd5d800013318b80000996024000193f2e90000263c18000109a1aec000adc24300006b4cc130004a1cf838000135a9c400009d0d760002dccc13000211d35d8000133184c00032759280007fdfcb2000d993a178000127a988000322d1120000496e25000212a12800015bbd954000d63746800004d64fd000025ef350000132c8bc0005bb40a0000426809b000358ee208003ea9ec0c000094348200004a240800016dd5070001089f40c000093b8820001,
0x574590000278a0d000013c88740005bd21a800004ae49e0000cb4b410002f427008001a30e41200004e18940000c9c34a0000137eb4000032991e600056894020003583e008010ba1080000eee2442600004c104e0000ca51170000b7411a4000099445c000195087000035a3e258001ffa012c00009d742a0000480a000000cb323f0000b73f8c0000847a99800004c66110000ca7f098000b7221a8000847c45e000a8c3a4b0005eb5e2a8005d7738d0000097a85c00004be22f00016e38258001099712c00009d00c000004d10de0000252130000065458d00008483c9600056eba5500068eed0980001304138000327a8d400004ca22e0000c9f11780015,
0x213cc000094d9e600004ba6b20000252320800064692100005b7556400004a46410000c8d2420000b786250001510ac02000bd0d022000b081b560000137905c00032dcd500002d9dc24000026143f00006573a24000d6615a800004ed4870000c9c35d800013b521c0003299150000049dc1a000026143f00006573a2400084d99e6001238c2020009c02554800012840bc000099182600004c60110000ca0f178000b72f048000ad44810000049eaa90000c9b204000013c507400032c5dbc0002dd4237000024ed12000064b982c0005bd003400042410100002b6a33f0002a32cab8002c217c040017585632000027281b8000651386c000098f9d600019,
0xbe020007302b7a000012b22ec000098143800004e9a550000cb297980015a27008000d60e63a00004d8ac20000c8de430000b713854000095e93a00019574f30000273c0d000064bd2740005bd212800004d94840000cb4b4100034625008001cc0f80200324044000035f490110000120002400009c31280001938632000026fd68000065323cc000ad1a0040006b07c9e0000261d4f000013593ac0005b18404000420840100068c017900001311aec000324f50a00004a7e09000210fe730000130e9fc00009844fc00019564eb0004a044008002a22f8080017a0145e00004e627e0000ca1d3e8000137aa7800009bdc640002dd64eb0003584e010001fe,
0xc840000328fc960002de5c9d000027402a80015b7d2bc001cc0f802000fa8cc22000cf4038e8000128399c000093f84e00019506b800016d725e80010886c74000096c4fc00004c3a7e0000261f080000b6b92f40008496198000d18940200073047138000127c81c00032e41900002dda71d000211074480001286ab80000998158000193628900002658660002a2128040017a1a844001c7838ce0000253d04800065b0a140005b3461e00004c650f0000275506000013b695400032d7146000940c2020005442569800012e4b4c000099a17800004b0a870000cb435d8000b7353cc000098642600004dfa710000c8be308000b70e2ec000adda9aa000d18,
0xaeb0003fc4d01000250213040000948d0a00004a7457000027510d8000651c8440005b9b50a00004cf2af0003fc2a0080025034088002990718200004a46e90000253a5000001270b04000329b5d200004cf2af00035850010001fe1c81c0000964c18000195daa500016d231380001258094000323290e00004f04a1000027840e8000b669018000d6d850a0007fa744100002640088000653684000009d0d00000194f2af00091c2c008004e02f884003b808800006fc11f25000024a427000012f3c1000009d0cec000192072500016e85950001ac30808000ff1054000004da8860000ca1f4d8000b69d1b00000937a22000194d69b000026791d8000130,
0xa6c000098502000019274af00016e641c800013900e800032e287400004e801a0000cb900e80015ba53cc001a31a004000e607a45000024ab70000012f607400009ce8740001942ae000016f196f8001ac21004000ff180800018a00607000025930600006576a940005b48c7200004e467b0000ca0f258000b71e214000844e822000049ac410000ca6d428000133cabc001a317c04000e608cc1000025236f800013458d00003283d1200004b0cc70000caa14d80015a9d2800000938582000194da2f000026200800006550a6c0005b9e55e000e6072010007d4691f80081402a78000098753c00004d640e0000270937000064c6ca80000965418000425d,
0x8500016f4041000013ae954000adbb5d6000bd01a0000068c45008005d62f9780112c229d600004d6e9d0000cb4a410000b6d5b280000961050000195eed300016f4a410001092540c00009a1c68000195f4d30000270c0c0001096e358001cc1a004000fa87c9d0000261d4e800013593ac0005b184040004208401000b08038700001313844000329e9cc0002daf2cc0000251e48000064c0154000093790c0001941e9b00016eb78700001313844000329e9cc0002de8a9d0007306a010003ea1c8440000985820000193d520000027157e8001087f274000098753a00004d64eb0003fc5f010002502380400366014000033891cf1000026dc79000064e1,
0x4400009b4180000194a4ae0003fc21000002502b848000095ac5000019378280000264646000064df0c0000098a82600004c5c1100016e5e08800013368b4000099f4260002dcc09000068c20000003982c8080033d0e46200004d6a810000ca16188000135926c00032864ee00004ace0b0000caae0a8000b71184000084d946e00056e80f20000259c45000065a1a00001cc1a004000fa81a9d00002616430000130ea1800009ac93a00004e809b0002b466010001ac07000003140f2220000498ac00000262f7280001268818000328f1800002dd81120003580e000001fe21854000099185a0001943a9e000025684e8000655909c000092e0f600019478,
0x50000ca16188000135926c000328646e00004e383a0000cb403e8000136e21c000323dd140002de86800005e868010003461e914000092adc000004bd8080000253f04800064768900005bc0868000424b4e00002b7196f8002502100400151180800019e814dc0000261d3f000013c815400009e443a0002de94f30002121f6e0000135921400009b382c00019694d400016d214c000013a535000032701200006b5daeb0007d4590100043c20b7000009cc4fc0001943a7d000026106e000013989f80005bac9a000004f028a0000c98545000013b331800084bb5d6000bd0ae0200068c42008008140da08000096ad9800004a3cc80000c9b341000013250,
0xc0005b42190000422f0080000253a048000646817c0005b6c8c80004268904000547023f800012a6c0c00032c24dc0018a07c01000cf46611000af6060080000902dcc00004c3e9b0000c9794d800012c026c00009addcc00004c3e9b0000cb454e8001fe35008001280357c00004a102d0000265e48000064d5af8000096c90800004aea9f0000cb4c410000b7252b80012816004000a884400000bac39008000120e000000321594400004eb4c10000c8c54e8000135927400009d01360002dc5e310000261940000065b086c0005b89022000421aa540000262a41000065ad304000ffb0224000fa88e010008780d2000048e2f97800b682242600004a7a9,
0x274b1d000013471c80003263e1800004b3c0c0002136a6a8001fe06000001281804200175884f4000025645d8000130282c000098717600019652f30002b439008001ac11000000ff1650c00004d98840000ca27698000136621000032d2d14000049defc00002594060000657430c00084da9aa000a8818000005e83d0080034634174008862202c00004c6ac10000c8fe0b0000131ab040003235dcc0002dc3aa50000274d060000127310400032d74aa0004243e16000026852a000065593ac001cc18404000fa88304000026ac5e0000130207000009b7c2e000193128700016f283e80015b57a34000098998400019586060000253a04800065ad9c,
0x91840400019016100000262f36800064060fc000adc38ec0006b2070c0007329f56000013188c8000098a86400004c562d00016e512680015b799c4000d62915800004c62ae0000262b16800065ac95c0005b6648e000424a24d00035a97388001fe759840021ecb57600219cfad00037e0878880001262b00000098bc0c00004c78c00000cac08900015a2f808000d61196600004cda4b0000ca27420000131521000009af4fa00004c8c8c0000c9724f0000b7a5a08001280e402000a88d23f0009c00e4f0000139a27400032875b800004e689d0000cab254800012c6c18000093e40e000196dcc3000212ed758002a22b0080017a0710800004c4e84,
0x3ff094a0005329394000009c1430000194d69b000026720c0000133984c000ad75c3e000049dd120000cb040c0000b735b9800009ac93600004d9e5000016efe0c0001093984c00128761280010f27aeb000024e303000065a708c0000938582000196da550002b7010c0001acef26400009d7108000195223e000026b629800065660d4000adc00300006b3be0e0007d5341d000013581b000009604ce000195983500016cb726800012df11c00032a446a0002d9aa250003ff3e3f8002a2e916c00009158bc00019430e60000261f4d80010894024000ad77d9e0006b6129400121671168000132040c00009555d0000194c04d0002136f3b00015a61804,
0x32a6dbc00004e00180000caca0b0000b74a05800009a582800056d3a420000259f07000012c38a0000326d48c000425e82a000025cc070000655484000009ac82a0004250e6e000026960a0001ad7c8c8002c22dc8a00175c5486000026ca15000013858d40005ba1c2000004d64150000ca8a53000013089a8000099f4980002dd2886000026ca0b0000654d99400009bd86400042532140007d4b52280043d1613c005525ee4e00881dcaa903db587812800013583e400009604ce000195983500016cb713800012df11c00032a446a0002d9aa250003ff3e3f8002a2e914800009a2868000195649b00016e7309800108ef26c000099c826000193be0e0,
0x7316c250003eafc2680040a34c6000004cbab600002661090000b6f59ec00009c40f0000193dcbc00002501310000653a2f0000093f8c4000194ec2f0005e95125000347051100000922c60000049360400016f0b1a800109438240000930c0a000191e02400016e723000001261910000329dc5e0006b5147b0000267d260000654a0ac000095f4c000004d40150000c982058001080d858000090a07c0006b53214000bad50250006290613c0050036d900000493c5a0000cad1508000134885000032bd0e00002dda6ce0000269c190000654885400009a642800042604140000269b19000065821b8001cc2f08a000fac592b0008797347800013c2a300,
0x97384600004ba22900016e5132800013861cc00009cfa000002dcb60d000025c646000012e49940005b98024000fa9b84500087951178000133e0c00003293e3e00004de8320000cb86460000b728a300000941c10000194b6ad000025a51380001282020000326a918000424c012000730d5228003eaac9280048582dac00004c392a00588ee340000013b1a14000323dc10000049862f00002530220000b67d0f00000925c08000192764c0000260335800065c2bc80005b4f44c000d1c184f0007315940000013b1a14000323dd0a00004ed2870000c8fa1e0000124b810000324ee20000048465c0000c89407000012a0a5c0003225c0800056a7a2600,
0x26d00b000065828d0000ada440e00004a2a8f0000cb1c2e800012cf880000094dc12000191e06200016c1f5e000108e799c000d6c7cf4001382e84a000a662c52000d345ea640000968c18000196f08900016cf74b000013ba87000032120040002db460c000210fa10800012cd0ac000324f0e000004c7c6a0000c9d1070000b69f098001f55b0940010f1a8830000267009800065071340000987c200004248cc900002504410000131920c00032e251a0004249287000024fa7b8000128181c0005bdd43600004ef61c0002b7838400001226a1c00032e1518001382d64a000a64d522800a00fd114000095414000004c820f00002643088000b72791c00,
0xd64f15a00004994060000c91c300000b69f098002708ec9e0014cad816000026b3380000135a9c40005bbd86800004d98520000caf8800000136614800032e100e00004e2a190000cb55418000b682990000096e11e0001923c0800035b867800043d1613c002475f094002a916c3400002696128000124c08000032bdca40004259260000024f3220000648b0940005b24c40000426407a0002b6cc55000012498f0000328611400004c340e0000267c1800015b68140000094a0c0000191a00600016d0707000012cb830000326a88600004912d40000c9b1568002516a8580038f5d494001dc45416000026b30a8000654718000009b542c0001960060000,
0x6cda6000001393ba40003237cdc0000492a5a0000c8e2030002f4bd928001a32d44000004e18350000c8cf100000138388000009c306a0002d9a45a0000278a640000646f8040000900cce00004a5c430000c81f000000b61400400084174b4000569323f0003fce20300048eb9928002702f08a0022e46a35000024978100006467a000000908c0e000048d23f00016cd22d000013c53200003237cb400004df86e0000c92d218000b671018001a32948a000e62e7270007d63b2780377d6e13c000095ad2c00004b460c0000cb78448000b67bb540000912004000193460c00016cfa4980001290820000323b4480002d994c60000259e0600006479910000,
0x25cd0000004ec6850000c8f7158000120d20000032d785000004912040000c818108000b6ed8ac00084d8d0a0007f9f4250000242e1e000064119700005b4ecb8000048ca020000c9992e0000120d084000326685600056a7a26000b08cb228005d6ba928005f67e22c00004d68510000c9eb7200001293910000327ba0400004a02620000ca74810000127f188000329d85e000a89a6450005e9481a00001297188000323dce400004a2a63000211eb218000129c020000093000a0001927244000211ee7c00001280988000329d1f0000049fc620000ca76178003ea659140021e54494001f0c37050000249d108000646bba00000926e0a0000493a210001,
0x27947800013c5c6800032a44a000004d84520000cb1e4b80015b3f05400009ca4fa000190360a000025df74800109921e400009a452e0001964d050009c174250005326d8dc0000900040000049121e00016e264f000012b11b400009005e80001932449000212280a800013069a8000099c85e0002dc526e000026ff380000651f1240000900c8800004b24490000c8991f80010921844002995cc94001611b845002bb5e85300001234008000323dcc000004a76260002111e2d0000137e3ec00009ac82a000196046e000211201000001386148000328985c00004cce4d0002138a0c0000129690c00032a045c00004df4330002138c6400053266114002c,
0xe15180002db6253000026940a0000658009000009b686400019604180002b5ce3a800012f91c0000097ecd40002dba229000878a52280048f154a000270ac53e010d5b36c4000027797d0000655a0d000009ad82a0004241e51000026b60a80006508be800009ad0e000004e00340000cab60a800109098b4000098e860000194e409000024c312000012749100005b9dc5e001382f84a000a64d38c80001330848000328442200004c262f0002127917800013233dc00009974240002d97106000027238380015b3f228000090f1d2000196480d0000254d3c80001348a5c0005bc9a0a00123af64a0009c0d4178000120da5c000099849a000190be2100021,
0x6e3f800012a7924000325f8ce0006b39c950000265f090000653284c0005b8dce000004c7c6a0002b5d11480067a6a114003667a14e0000489a1e0000c89d108000b66ba000000926c020000489a1e0000c89d108001086d098000094108800004a0a0800016cdf370000124a968000323880c000fa96a4500087a3527800b9b4f890000099c81e00004cee2f00016e871c8000129b824000323c0480002dce40f000025634c8000653b8bc000d6a280e00004dceb900002465010000656c9c40005bc106800056d280a0000271f5b800064bf3c0000096f8580004253214000baca422800629163580033dac02400004f068c0000c9ae09000013c184800009,
0x315a00019300080000253722000064f72640005b60c16000fa9484500087ace5200095d06028000096f81400004b800d00016d6f478000138e9e8000325c96a00004e30b70000c97e5a8000138aadc0003260416000bd1aa4500068de722800012f42240000984c20000196821a00016f185b800108b723c000096f84c00004a0a080000c9c006800108b79f000009508140001937c0a000025c006800108b918800009c616e000192fc62000027155b800064c082c002992d88a0016146a4f00135e9e47800013c3230000326b8a600004da2160000cafa0c0000b69601400009478be000192dc2a00016d2e218001fed8a440000969c1a000192c44900016d,
0xa088000652d91c000097941e000194ec1300016e37130000124e884000328e0220006b4c012000c50cc2280067b490040000990422000193e43000016c9d108001086b880000091343c0001913a2100016f40400001086d4800000909002000190366c000024891f0001086f804000091347e0001912a5a00016ce2030004e05291400299b38a80030fc16200000270b1a800064b788000009c244000004e163500016d7205000012da83400032e11920002db006f0000267217800064560980000949888000193dc990002b5830580043d42950002473511e00004e3e7a0000c96f128000138e0540000908000000191262000016f1f3d00015ab932400009e,
0x48a0032459b27005b1d9505000012df028000097001a0002dade8f0000271d3d000064b90bc00009c616e000192fcad000025ae17000012f71380003274452000423020b000730d5228003eb42978000090c802000194741100016ecf448000135085400032b58e00002dda86f0003fefc7d000013508c800009a8c2a0002ddfcc90000265d7b8000132f8480005be289c00004a8a0a0000c981058000b6d289c0000997c24000192268f00016da7460001ffc63d40033d3308a001b3526540016920a4f0000135200000009ad82a0002dade4d000025be16000064a13d40000973852000422e4680004a24f088000136805800032bf9ea0002dca2a00000263,
0xc000064ea8ac00009d160a000193b00e0002b67a070000124a01000032bdc640002ded2f10002127c180004e05e914002998a9ac0016155e2f0000267c1800006527844000093786200004c6e110000c8e10300010928804000093840c000194746c0000267c180001092d834000095354200004e90740000c971328000b6ed91c000ad98024001384164f000a64bc03800013bc8e4000327a88400004a62090000c8f2120000b73b0bc000d6a8412000049e4240000ca74178000b751c5c0000953c14000193d40f00016f104c0001094b1bc000ada982400004d0251000026da290000b759a3000009b68a400004dce1700016eb50a80067b0513c003662f,
0x2a000195ac7000016ed4378002517e324000097601c000195ac1700016ed20b000109508c800009a8c2a0006b5fcc90000265d19000013a606c0003244c100002db540d0002125f090001adc5024000093cc0e000194c21200016d1347800108d29340000997c24000192268f00016da746000251c63d400485a4ca8002574148c00002521040000647881c0005b2884a00004a4e230002b64f3c00001392a5c000329448200004a5a4100002530300000b72da30000095547e00004c664e0000c963248000b6ea11c000ad980240013852454000a660b27800f206dc14000096020a00004b060b00016e182e80001270988000329d05e0002dc3404000026f5,
0x78000650c350000095a40000004b060b00016e1a180001acef8ac002472f08a001385629f0015ee2c95802d8ec988400009c10300001914c0500016d21040001089388c000ad3dcf000004d14340000cb79448000b67d03400009980240001920e05000024f3038000648f820000ad4e9bc00004e32fb0000c93f130004e0fd13c00299a788800004ac60a0000c8a93c8000b78725c00084a38d000004c9e120000cb98710000b6b88400000993c24000197303a00016c1010000108ec0a800128a445400004828200000cb077a8000138725c00032c306a0014cbf04f000b0a9f2a000b48698700000940c0e000195ac1700016ea62980010967a7400009a84,
0x2000049463f000025722480006481910000849dc5e0014c9b845000b0a93540000124587800032b68e40002dbd6b4000026725a0000133b8bc0005b7ec8400004e2a560000cb6a3b0000b7ccb200008497cf400004bac0e0000c97945000012bd0ac000849f0980012397a450009c2ce2a000b490630000009d758000004ec4bf00016ed11a00001340aa000009b642e0001950e14000212d33b000013c30dc00032b64e200004db43200021302418000136805800032a044600004d80500000ca940a00015b821b8002992f48a00161560100000272a08000013961f40005b5dc00000048863e0000c97a0c0000133b8bc00032860600002dbb418000026771,
0x124f084000320b854000048668400021399640005330e13c002c2af4a80033896e0b000025aa568000648f200000093e84c000192446000002527308001089004000009cbc2000004e681a00016f9755800013b28d000009a386a000195fb1a00016f6a3b00015bccb20002477e89e0013853c3900002610080000133b0bc0005bb9c2800004e30790000caea0a0000136105000009b142c0002ddda5f0000270437800013859b80005bbc02e000e63f04f0007d69f2a00095c6a91400009a48320000494007000024c1028000b6f59b40000928570000192e4ce000025ca24800108f60cc000098b4d200004c7c1100016dee370000135b9bc000329c89,
0x2a956008000024f7130000645f020000093dd12000048cc020000c8fa13000108618cc000099b5f00001961cd8000025ce14800064a6a5c0005bc4d6c000e63f04f0007d4cb6d80043d58a7c01b436309e00004d3c39000027374d80006508040000099d85e000425ce1e0000264916800064e1c580005b8382000004ce82f0002b6ea0e0000127c81c0003213444000049be060000c8f35400015b76870000093d80e0001909a60000024df0300006479aa0000adbc02e0018a4764f000cf69f09000012d52b4000324780c000049e206000024fa210000b69011c000097001a0001949247000025aa0680006530048000ad4119200004a3acb0003ff9700,
0x13bb224000322b0540000496899000211830580043cf393c002473708400004a7c260000c97713000013911ec000325e9d200004f18ad0000c98022000012f72640003260c16000a8948450005ea3b520008155782c00009080b4000196f28900016f1f3d00010943a2400009df9880001957e89000026e00b80006568058000ada28dc00004dee710000ca9435000012e89940000960816000193b466000212990a0004e06d9140029979c0400004de0f8000026fb38800064338080005bba112000426e4c4000358f737000013bca24000323e88600004e2c08000024f1120000658cbec000844e9bc00004e32fb0000c93f1300048e65914002707e89e,
0x19730e20002b6ab37000012bf80000009608160002dd5c3a0000272f4d800064098a800009050400004260e650000251c87000065860d400247a14a8001381a645002bb61b310000138c1e400032ba98e0002d9ae7b0000277b730000646d1840000941c10000191bc760000250430800012828200005b3840c000d1d8c54000730b5038000128a820000322f80e00004a2a0700002518040000b6618cc000099b5f00001961c05000025ea3c80006479b14000091a55000019260440002b7135b0003ea659140021ea493400219c384c0000267a18000064bb8c000009c88f6000192f47d000024180000006414190000097441c0001913c3e0002b580540,
0x13941f4000ad5c81a00004f14f1000025d114800065c6320000845f59000004f0cad0000c97f7d000012798cc00009dc9500002db040b000a66cd2a00058452458000099d1b800004cec2f00016e8819000013828d0000adaadc200004e5e1a0000c802000000b6bf800000096081600056d5c70000026f3290000658399400009c59e000004e32fb00016f0c1a8004e163150002992d9f000004bd47e0000277944800064f58140000940c4800004a704400016dee218000138b3ec000324e0ca00004982050000c913128000b67981c000844f4120007fce8f8000024c1310000653b0bc00270a4ca80014c99697000025b7478000658e4680000925c400,
0x2ddf6150000268e1a8000657ea30000094611e0001971208000025c006800065233200000996c2400042716f7000732bd2a0003eab9950000095d09400294bd0540000255025000013492680005b8d51200004ecd160000c9eb0a00001260014000327b978000049c2620000ca745e0000126f2f000009384c40002dcec2f0005e951250003470501400009c9cf6000193d6190000263708800064500140005b38c4800004a6e440002b5ee280000135b9bc000329c84800004946050000252302800012928240005b3488800056cee2f00091d50250004e10613c0045cb19b6007dd9f800000026b30a800064b786000009c6532000194d29100016e9a0a80,
0x64f70f8000090dc02000190925d00016ce1310001093a2f0000093784800004a4c5f0000c8e1310001093b0bc0021eb34a800123c14120000278546000064da88c00009480100001949e1200016f8346000108db84800009e0d1800019370c9000025bf06800064bbc14000095e856000423aa280000257773800012c20a0000325e856000423b02a000a66af2a0005851513c005525200200004894010000244d010000b6cf8040000913404000193422f0000252604800064708180005b44c4a0004214e620000251e210001ace9884000090444000019116620000251e2f8000644f010000ad758ce0014cd9a54000b096b1a800013518d400009a982a00,
0x194ee930004a2a4310000125509000032848c400004950240000ca133f00015b81128000097a09e000192260800016ce131000108938080000921c0800019272440003fe1217800250538f8000093855600004a6c090000c91d048000128f89c000ad8445e0006b1562f000024ac120004e1823e8005a4dd48800004bdc2f0000c9280300001292860000094d4120002d95824000212726e0001ff522f0000095e47c00004872850000cb4540000109078bc000ad2ad5400004a2e0800002535210000b6702bc000094d484000192426000035a0d178001fe56090001f5c11f40019eef089004b18fb0a0000135985000009ad42a0002dbd614000024c002800,
0x93b0bc000ad2ac8800004942050000c9ec178000b695b6c000092840a000193d42f00016d30120005339905400009a15b60001925a2400016dea21000012da108000096ee260002d9502400021276178002519abe800648b9c0800004a6a090000ca74178000b655958000092bc0a000192424300016cca1180001269110000ad4a4480006b3d8790005eb3204800012688fc0000921c080001926a0900016ce33000015a54890000d69c8c400004950240000ca74178002a39abe800314ba84800004bd8440000252d12000064f7110000092a848000194ee2f00035aa26d800012501580000945c840001918205000211eb1780015a981100000929c48000,
0x4f0c8c0000ca51528000126b8140000945c10000191b4060002125b028000128b8200003235c1800004ed21c0000cb42400000b66d018000d69802400123c164f0009c159080000135a85400032b9c2000004d66150000caea06000012ed39c00032dd93c0000483480000024205c8000b7bca240017a7e89e000d1ad64f0000257c2500090b66c9c00a493b00200004c82310000c91c040000b657b880000944c100001917c05000358ca138000128208c001284b848000a8bd922000024ca91000012691100005b2a448000424ee2f00087b305500001290820000324895400004a6409000212771780015a530f8000093840c000192440400002532048001,
0x214004000321a4040002d830210002119a1580015a9e21400009060420001905006000024451f0001089f098002c25b09400175bf09a001692cd938015367585c00009ad42a00019032850000277b52800065599f400009ad42a000420366500002660800000133b9a40005bd01080000488a010000c85d100000124e0840008435e0c00004a782600035b45400004e0fd13c00299af4a8001612e60d00002651090000648ea300000993c1a00004ca21200016d1f7b800013caaa8000329c0d400004c46100000ca760980015a9d884000097dc600001927a610007d6932a00043d1513c002475ec9e00004ab24a0000caaf178000133e0c00003293e320000,
0xb6a8c0000278c46800064dc1dc000092a484000049826200016dd31480001388be00003275854000d1c584f000732924d0003eabd8480000947010000193020b00016db52b800013c6234000326e10e00004b460c0000c9ad148000b6b4198000095a81600056ba629000027117c000064eb0a8001f58b09e0010f2b24a00091eaf6b8000131904400032134040002d884050000251e0400006422804000d635c02000048403e0000c8da450000120c41800009d060e0002da78480000242803000012228f80005b4f84c00123c184f0009c1596b8000131904400032134040002d884050000251e0400006422804000d635c02000048403e0000c8da1d80001,
0x510f80000935c4c000191820500016deb17800108981100000929c48000194ee930003fea4310000125509000032848c400004950240000ca133f00015b810080000921c08000192724400016e121780010853c10000093687c000049c24300016e1117800108558bc000092b048000bd608fa00154b7522000012f70bc000324a03000004a6a180000253d048000b656090000849c9b80007fd4821000027251d8000646d0f800009384860004241e2f0002b4ab1d8000126c898000327e9d4000049b2260000c933310000b71613c000d68345e0007f958240007d7047d00067bbc224010883a89e00004d7a540000c97346000013c523000009e311a0002d,
0xee2f00016ca604000012990f8000093840c0001927609000212761780015a55910000092ec0a000193d82f00016d2b2a8000128f82000032338aa00004a2e080000c8de0300015a5d814000d67a85e0007fa6024000baf321300001296890000327a84e00004a76260000c8a8120000b73b0bc000d6cd5f400294dce3e000024e1310000653a0bc0005b2ae44000049a4440000c929120000b6f61e4000ffcc8c0000049ae560000253d130000b654890000849c8c400004950240000ca74178001ff9abe800247ba80400004db317000024bf31000012febb00005b65c18000420d6020002b6da750000130c2f40003265c180002d89a02000212f30b800347,
0x21d40000956a52000195acc40000243b2d8000642621c0005bbd1a4000fab4e0d00087a4d6500048fcc15400009df4ac0001965645000025754f8000656e3c80005bcb07a00004928200000c81b240000124f8f800084d28d200004c780600002641088000b7a58dc001f593c240010f348b0000027222b000064780900005bcb9f60004260c24000027346f0001acf704400009ae02600004c58110000caf68c800108fb95400009c01f600019426bf000026f68c8000651d1b400247934240013834a0d00135f9b478036d8908200efa11de44000049a4440000c92e120000b6f64880000934888000191522400016e77178001ff981780000934888000194,
0x23b0000cb2e3a0000b6fa93c0000956568000194009700035b216c000013b88900000935c82000196ea1c000213252a8000121689400009250400002de7e3d000026004b800065c09d800270e083a0014cc9c12002cfdb8080000131c1b4000320518400004da0860000c830368000134ebd0000320cc2600004b92910000c897100002a3220480017a6b81600004ab0680000c8141c000013b186c00032324780000493e210000c8d70300015a181a000009a75e8000190666b0000253d6800006534170000099a9220004212e20000879a40680048f28a340040ae586200004bdc6d0000ca05278000131c9d00000984c20000193fe4d00016e3b0880015b3,
0x48c00009d1836000196881a00016f1c440000133793400032ce8340002de941b000213240c800251bd1180000960972000196fa460000273c2b0000658b9d000009c68ea000427001c000baf890e8006292246000009b0d7c00004d8a1600016f4639800013b01d0000adc84b000004ef01c0000cb251200001265018000324d04a0002d85a25000024941000015b9f8f4000097847a00004c009700016f813b0004e1c407400299914fa00004c584f0000ca77178000b70d0f400009c3d2e000194fe300003595980000013803ec000325a65200004ad7290000262c27800064be0b4000099d8d200004cfe1300016dc93280048fc1874002709350000004ec,
0xd000bae4d198000136e2a40003239c6600004b9638000025d0148000b6760dc00009d04aa000196282f0000271a1c80010876bfc00009528d0000190371c0000243c908001087981c0021e6a41a00123c9e120015ef9a47801f248f93c00009af5e00001966cdf00016de526000013218c4000327a1e800004d14b80000ca3311800012680040000927c42000191ae060002123517000399c4074001f59205e00004c06310000ca0517800013018bc0000988c620002dcc8750000255a948000656b0b4000095ade0000194eedd00002529498000653f04c000adbd1a4000fac9a1200087b85460008b8da934000092747a000196d117000024ac12000065bc,
0xc40005b60cca000faf0c1d00087a4d0900048edc3000000990822000194202e0000267626000108fcafc000098049800004c3e3100016d6b5f8000134f4a0000ad8f1ca000049d8a90000cabe1100001213b4800009d29040002ddb72900091db0068004e124ca4000093708a00019290f7000026dc54800064c8290000092f252000049b84500016d95398000126c17c0003274052000bd3520d00068e51090008b9caa7400009b3dd60001965e0b0000241410800012170f000032084000004268238000024e72f800013a88e0000323a40e000426ea3e0000243910800065aa06c0005bc5c5e00004e34190002b72939800013a60dc000ffdf0aa00161354,
0xc0000cb6a1b800532d8834002c2910bc000049b4630000c94f2800001353484000325544000004842000000c9c5070000b6ac994000845c80800004898020000c8361000001226008000322684200056b3468000879b00680048f2304800552e691e0061aa3a4a000025cf14800064b18a40000958458000192d4490002b4e77b000012ad128000323b08a00004976050000cb192a8000139b0e4000843b4f200004d1c9d0000258216000064ac1a00005baba06000569e607000a664f09000585c3a30002eb6dc2200004c000f0000ca1a8c8000134c9f0000329fc6000056ab2220000264118800064b1114000098b09e000192f88b0000260011000013208,
0x8000096848e000193a04900021202088000135e2080003211c1600004abe2c0000c86a1100015b109f0000090861000004850010000c89a2d8000b634088000ad90c620019ef1a1d000d9a470900071edac7000009368c60001928c8b0000257d05800064ca8a40005b728e6000049f05f0000c9d0070001acac0880000904c00000191123e00016ed38e800108bd008000090e638000193246800091e46090004e1c6a34002996dc3a00004c88120000c9b81100001209800000320943c0002ddb8d6000211c91400015b95ca40000979cd6000190bc28000024270f000064350080005b274b80006b65a4700002468110000644f8f80005bd28040000493a5,
0x2577340000b6c84a4000092f48a0001932b09000026ca7f800064e80a40017a6a41a000d1ca21200140398278000131c198000095381400019476110002120033000012aa25c0003280c5c00004ce82f0000ca233300001211888000321287a0002daa89700021241188003ead88340021e9104600004ce22e0000ca00360000b7a708c0000935488000049b40600016f5411800013388b8000328000e000048be3d0000ca413600015bb6c8000009d206e0001965e5c0000248a2d800065af154000addc4700014cb600d000b0a4609000a53cda3c0136a471ba00004ce82f0000ca1c098000131a93c000847ec9e00004ab4b50000c9fd23800012c808,
0x9c2dfe0002dee23800091f870e8004e128048005526d49e000049f8450000c948030000127e198000095645c00004c82310000c95b050000b6e4038000845f0940006b5b6a90004a19011800012f29e0000322d89e0000497a4500021195318000129582400032ce8e60002d9b073000024f82f80015ae80a400314914240019ef1a8d000d99b80f000013960dc00009cd8340002d84224000024b712800064653080005b0443c00004828200002b4451a0000136b34800032224b0000048783e0000c92e5900015b5b3c800009b59a400019112580000241b1f000064972c8000adb4ddc00175b600d000c5249948000127e114000325205800004aa713,
0xb0a4e35800012fe9f0000322f4a000004a50060000252d120000b6760800000910844000191da07000358c33d800012a70a8000327648c0002dad8f6000025e8278000655f358000d63f04400004bfa7c0000c9033080053323848002c2e2554002e6b820d0079dd184c0000129709000032c64720002de5300000026b14f800065960e400009c7c04000049e6240000cb380d0000b78a86400084e00ae0006b696980000252e120000658c86400009cd872000426cc370009c38d0e800533240e800009c647400004e6c3900016f4e8000001385bfc00032d500e00004e861a0000cb581d0000b78c81c00009c8c320001966c3900035b6d0d80001365400,
0x32628500002daeada000025d71500034727048001cce1d18000fab7c290000259a34000064f29300000990c62000193d0780000259514800064aaa20000095205200019334680002b63328800012fd93000009808620002dc6a2e0007d7880e80043d24170000093f5da000049fc2700016c47768000126f09c000321a8cc00004ef4fc0000ca9412000013ba8700003238a120002dde10b00068e4d09000399c2a30004337008800004c84110000c8282f0000b750c4800084649fc00004d8af9000359f7308000130d8400003208c0e0000497a050000c8dd138000b635888000d68007c00004c184f0000ca3a76000013593ac000329049a0014cf081d0,
0xc86a2d8000b7af15400084d986e000e64b6120007d78b0e8009aed4ac8000094a05e00004a602400016f180000001304a6c0000986c200002de68010000240300000065908e80005bd393600004dbed70000cb570d8001ada213c000099bd9e00004cee1300016df2178000138d2d4000329f1ce0006b6c258000bae5d09000629c20f0000093d87800004a764100016f4e778000124c88000032ce4740002dea83c0000253b20800065b697c00009d8836000196723c000024f6118000127e01c0005bd5c740006b6e23800091e5b090004e1c2874005cd6c04600004b9a290000c96a05800012e68a4000326285000056aa2da000025704d000012a90280,
0x327941400004b384a0000c9e82f000012aa97800009668d00002dc66450000255a22800012ce1280005b8d45c000d1cc2120007338809000013c48a400009668d0000193ca0a0000259c25000064f417800009554bc00004b346800016e3325000012aa9a000032b7dae0002dc6a2e00068e5c09000399c58740040a6a13600004dcf120000c81b3b8000133224400032258b600004e02cf0000ca64488000b64c880000d6085dc000049c4860000c8634300001208000000321a8b6000568785b000026ed75800064228f800270980240014cf122d00002613000000130e0400005bca4b000004eae3a0000cb2c2c0000139c8e800032d2c18000049f80700,
0x24142f0000651c044000d6af43800004eb03a0000cb183b000013b096000084cb07200004e3e3a0000cb4b7800048ed50340027098024002a9710e5000024dc22800064a4110000097b56a000193b409000024f7130000646f97c0005b7781c0006b320e5000024bc4d0000126e1140005b6544e000049b06e000024df2f8000b6e80a40024769c1a001384b6aa000a678d0e802ba28ba040000967818000193a00e00016d7a6d800012c91a0000ad544d000004bb40e0000c9701d000013640d400032258f400004932200002117540800012cf030000325e8160002da9007000025951480015aeb8a800299974240016171aad000bada614800012cd1a000,
0x94084e0001908a3e0007325b090003ead726000009568560001930c6800016cac340000127998c000ad06d8200004aa3020000c831860000128109c000320cc40000568423c000024de030000647998c0005b2f0aa00004820e100002497100000b69d098000ff0f0540000494a230000c902138000b60a080000841147c001b349e12000e3dbe06800b9bc38340000991c2200004978450000c8de228000125088c000328d50400004d8a83000210e201000012118c40000911c440002d9fc810000245b100000122e0080005b10a1600004d2eed0002b5021380048ee0034002709248a00004aa2e50000ca9e728000125298c000093b08a0002dc6663000,
0x275b1d0002a3278480017a7041600004bae2a0000ca921a8000b618800000090cc4000056e72230000274e2f800013b186c0005bcf5ae00004d409b0000c814100000b7ab8e0000093b8c6000191842700016d3e2f800109ad8e8002706c41a0014ccb89000117384310000129208c00032d38ec00004eda38000211e4328000133b84c00032894220002dc3430000210dc2280015af3b94000093708a000193d0e5000024bc228000651a88c00009d38360000498c230000cb6d1c000109388b8002c29702400175b5c0d000c5386138000135a20400032584900002d8365b0000242e70800012198800005b0844e000048d45b0000c8bc130000b61e204000,
0xa7001a000d1c882c000025d4150000658e0e80005b04dda00004db4d30000c83016000012b6838000095c0540002d92e1e00002667488000644c880001a36a01a000e64bc12000ee38b178000129709000032c64720002de52730000275d3a00006596838000094f084000196cc200000245f01000064238fc0005bda86e000d1cbe12000731a609800013070f00000906c000001943e100002132c4f8000136721000032d1d060000486100000026ca420000b7a59d800009ce8aa00004e845600016f681b8003eb228480021e6f81a00219f1a8d004da91532800013490d4000320c4000000486620000213396d0000139e8040000905040000196aeda0000,
0x344130000126617c0000938c0c0002dec2580007d65f0900043dc204800009e143a002e6b60d00000277c3b00006409ac400009bc9da00019060df00002668488000644b89000009c6072000196e21c00016f410980001297090000322f8c20002def8760003fc991000043ce003400247e090200004ddd0c0000c81323800013c015c000320c18400004852010000c81b1f0000b7af91c00009e00ae0005692e1e000025c53100001292038000094f8120002dcc8910002b4991000048ede03400270e181a00004f0e1d0014a6503e0000138e0e80003204d0c00004de4ed0000c830488000124b8e8000095b4540001938a84000026f6488001084c8800017,
0x68818000191d8450002b55a2d80001232a2c00032ad5d6000048b4c40000caf18600015ab1b9400009538140001914a2e00002638088000650593c0005b3308a0006b338eb00002436758000124d16c0005b68ccc0018a34a0d000cf66048000af7c687401504451a000004ddd0c0000c813698000120084c000098305a000190c80200016c8a020001080d8f8000d60c23600004cda920000c9c916000012ec838000842589400004b922c000025d9070000b64ba48000097152600004cda920000caf8488001084c88000314980240019ef062f00002530120000658c260000092ac5e00004a602400016f34008000120180000032c84740002de9c1b00021,
0x97100006ccd88340038f97824001dc70801000024651e0000651c1b40005b0503c000048461e0000246b110000b6181b40000907cf800004d9eeb0000c8210000010819bb400009b65a60001912e200007d65e0900043cd730800009560d0000190283e000024da61000064181a00000927c7c0001903e26000024f131800064ba02c0005b560d000042042000003fc33768000136cb4c0003225c400010f4a21200091dbc0680095dc32ac00009e1c9e000049784f000024dc228000b71713c000097d89a000194da200000245f8e000065602a400009520540000492e940000c9d0148001096fb5c001cc91824000fab7c540000260b278000646602c00009,
0x2c9e0001919805000025ea078000651c0c00005b82c9e000421d8450003fd5a548000125288c0003237c4e0002d8ca8b000212b5758000122d31000032bc6180007fac6e50000254e0500006452b9c0000927442000194701100016e0b2780010866114000ff671f80000493e3e0000ca951b0000b66f89c0008407c4e00004880eb000359a3330008b8d8834004859802400338f0446000027440d0000658e0e80005b0510c000049b8450000c8c1868000b61801000009728cc000190b4660000244c1680001200000000321ac0400042134d40000249f1080025018c340000900000000190ce5c00016df78e00010819878000097288e00004bb20e00016c,
0x106800108c5928000ad86c9e000bd1981c000027850e8000658930c00009c9032000421c4060002b4aa0b0000137e1b80003237c0c0002d958050005453d308002f4761140033da4cc2000049e2b90000253d048000646f89c0005b3cc480005694aad000025ae158000129f10c000326c41a000423f04f0002b58b6b0001ac66280000090c540000048662000016f1c500000121988000032c7cf40006b4564f0003fd593a00001382b38000328a89e0002dab44a00068cec2280071f58b9400f4044e2400004d78f40000c8142b800012cc95c0000976c8e0002d861120000269d7a0000641995c000096648e0001912e200005e9c00680034728950000098,
0x4dc00004d988400016cb902800108970240015138888000fa9d7230000260a328000133bbec000328d09e0002dd3c9f0002b4a74a000012189b800009b31080002d9c406000210a16f8000139ec880003237c0c0002d946050004a12b2100043c7e1140045c544e800004e88b90000cb091a8000b790b90000840c5e600004910040000c868110000b60c3980000927c08000190920200016c1e000001fe19b5800009ae0a40001956cb900016f5b1d000109470d4000ad2584e000048d0220000c819000000b75b2e400084a386a00056eb03a000358991000071eba97c00009ad02a0001960ace00016d9c25000109052b4000096b85600004a7c430000c9b,
0x1100015b0f9d000009a60f80001944627000024d003000064940f0000094e8820004247e3100091f960e8004e123bc000009631ac000195364c000024ed06000012e836800032de912000425b03c0000245f1e80006422c800005bca4ae00004e881a0000cb6669000399ca874001f59202400257378f70000269f5d80006501a5c0000979c9e00019474b4000025ee178000651d844000ad87c1600004e841a0000c8001f8000120c8000008488cc4000049a0060000c9281e0000129d104000848fc620013848812000a679655000584df03401cdd41e3a000049c2060000c93c210000b6560640000978cf200004e247800016cbb02800108958f8000090c,
0x52000195bc9100002497588000657d95c00009da46e0001969c370000275f2b800065b6b5c0015197024000bd7301d001735a616000012e80380003227c7c0002d88518000027712e000013b98700005b1a216000049850a0000cad12f800012e80e800009dd438000196a8f5000212f2768003eb2e8480021ee0840000048062000002423000000b79c880000090614600004d7b280000ca1c5d8001099e8a400009b1d06000196dc83000027121c000065c015c000add5ce800004e4e3b0000c8d6500000126e01800084d6c740014ccb812000b0b830e800a52db98400009178c20000493a5c00016e031000001201b0800009050000002d8ce000000246b,
0x120c884000323f9d60002d8883e0002b4971000043dcb074002479801c00004ae4680000c9543c000012ca8300003253cc800004ae468000211dc520000130635800032ae1cc00004b340c0000c9d068000012eb8380008427e3c00004bbab200035af68c80048fca8740027098424004e734868000026d87a0000640a044000097de38000190602c0000242300000064449200000968858000190420000016c8b020001ac2d14000009c156400019134910000240248800012260780005b27c42000e606313000027615f00006585b8c0005b0cdaa0000484c1e0000c8238e0000120c800000321ac440005692e20000f865e09000815cb07000009671,
0x42698dd000026e644800065b311c00009b81100001928e5b0000255a33000109b48dc002c26a01a00175cbc1200135f9b4780201a828a4000097852e0001929ea70000259506000064bf9280000960490000422aa000000242d000000124a0800005b5c87a00004bc2970000c99a34000399cd874001f596e0c00004e46190000cb540d8000b6220f800084775bc00004da71d00035b2b438000122f0b40000909c3c000190d40200016c9d2e00015b96c2c0000927c7c00019694020000249d2e000065b50dc00270e683a0014ccba2a0000255561000012cd1a00005b050780000493e3e0000c83034000012189a000009b69e8000190663c0000243b5,
0x80048f30048004aee606e00004e34390000c8f01b800013a09cc00009d78760002d9f0680000257525000064b11a0000097dc1e000196267600016d83328001ac7e0a40000957858000192040700087a5f0900048ed4ac400009bf9b2000190783e00016f2b008000120d8f800032d285c00004e22380000cb4c2d800013a09d800032da46e000bd48a1200068dc156800867cd10c00009df4ac000196567e000025ee6f800065960f8000094f8860001969424000024d5398000126c0180005bd2c6e000bd3800d00068e44178000129709000032d44360002def61c00021319348000133a12c00032d74e80007fe522c0000250303800065be8700005bc447,
0x190767c000026b2758000642295400009b995e00004ee90f00016c9f1f0002f4d5034001a39782400242f348f002a6d04288000139d11800009d08ac0002d9e114000026e62b000013baa240005b3e1ca000049f82c00002442768000648101c0017a97c24000d1f0ead000731b7218000138c9d0000320f07c0002de56010000241b1f000065a53d8000098d44a000049850a0000ca3f08800109a62a40000970c500001953ef200016f691b8003eae08340021e91d3e00004c587e000025ee36800065320b400084cb1a400004d3cf00000cb472d800013ba16c00009decea0002de96c7000026061680006445878000099a922000426d037000879a906,
0x12712180003218d0c000048d45b0002103c1380001376bac000321147c0010f70e1d00091e60480004e0da87400009979200001936e0900002502138000646a9140005b564c0000049be45000024e1138000b6b11180000958444000049c2270000c942050000b6e18a000084688580006b2f8eb000024c11e80001232a2c00032a5cf80004230665000a67860e8005852f240002eb6e01a00004c892a0000256b21000012e9118000325f0940004216e770000252e218000645e0800000953c8c00004bae940000ca8d3d0001086a9ec000099fc60000193cc11000025e8278001086e114002477041a0013848c7c000026cf7580006410b6400009d5036,
0x49141e0000cadc0b0000134624800009afca00001952e14000212f80a0000136794000032be464000e628c680007d4f78400043d130480000947c1000019372aa0000251e090000128f8200005b6e82400004a3cc80000c9b3148000b6eb8fc0000930c88000193b02a00068d5534000398732e8000093804800004a706000016e8b548000136c85c00032b3c5c00004df6500002128c78800012d18b0000324781a00004ca4120000ca1f188000b68f89c000d6a600c00004d8c160000ca990a0004e0a09a0002993dcc600257452f400436aae5e81f1843b18c00009b9e24000190361e00002608928000644b1d800009d097200019132200002b421318,
0x646019c000093042400004a3e080000c9b3148000b6923cc000098545e0001960017000025b37b00006580860000ad49486000e61ae630007d5e55c000866c42780000983820000194841100016e52650000128f0200003294cfa00004c1c2f0000ca2a1900001243078000328b02200056ce01100002644690000132f1300005b9c45c0010f3ee6d00091cc53d0000129c18000032a2c9c00004c5429000026c30b000065160440008411c2e000048c65b00035a8c338000124a11000009260080002ddee5200021298088000135c05800032bac6400004e0034000212990a000532f11b4002c235cc6002a9314c5000026970a000065800d00005bb6d180,
0x193400b00002405518000121a9740005b68418000d1aa668000732267a0003ea74a2400009c6a480001931632000024860f000064c6368000092647e00019344da000024986d0000124c8fc0005b68c18000bd4526d00068d410f000013c1a300003262c040000488037000025b4150000641e8040005b18c04000420041e0002b4972e8001fec60f400009bf4a4000193403d000026fc1e8000137e9480005b6841800123c4c6d0009c146340008b87d18c01c10aad3600004ef4a80000c9824e80001397a6c0003260cb40000493a040000c9d77f8000121a88000032271f000004e3e7a0000c89d0200015aec124001cc8e0da000fa9460a0000268c0a00,
0x532c7b04000097a04e0000487eeb0000ca2136000108768c800009c0c68000191e8320000270219000013818d00005b3d5b800004a5edc00002530120000b67e90c000094bdb800004a602400016cfe038004e1131b400299648d00059f97305000026bd378000646046c0000974cce00019182e80000257c158000649f3a0000095ec560001927e4300054588340002f4fa14c0000977c560001930436000025bd1600010860198000097301a00004a8e0a0000c9d63380010860b9c000095f0560001927ce70000257b158000649f90c001f5618d00010f3ee6d000f84ca0f000013c1a300003262c3c00004dea320000c9ce330000b6c614800009275d000,
0x4d7c16000210df378000135f05800032381a800004d7a34000026fe298000655f058000843844800004a06440000c92407000012a899c00032cc4720002d9e425000024f41200015a9290c002c28ccda00175b10a3000024e01380006476894000093d4480004224cac00002798808000654b9b800009bc4e20001963cb60002b5274c0000134bad800032c487400004a36610000c8e56c80001291b5c00084c4db4001384626d000a658a7b8000128d820000323804e0002d9da25000024f51200015a93388000094648600004a380800016d4e6f80001390390000ad49cf200004aa079000025513d0000b789228000091aa4800019626da0009c22936800,
0x130d8f4000097141c000192f22b00016c3d428001093e0c0000d6c952e001384626d000a64f763800ce2a7c0c015a8a6d740000483a000000c98214800012eb924000846ac3c00004dead9000026c60b0000657c0c8000846b03c00004db8000000244c0f000064b60a00005bbe06400056f043d000026fd388000647e908000094ecc2000427068c000b0998340005d71328c00009de95000019304100000272b4c000012ad0ac00032d113a00042306c8000025b3148000648b8940005b0d440000423ae800000253e130000648b8940005b0d1a800004e98a30000c835100001acec12400299618d0001614746d0017d8a33f00001395b5000032af4a6000,
0x3c6629000026820a0000647020c000093840c0004259a18000026820a0000646f86000009a0828000190520100016ce1030001ad670f000009474820001960e3c0000251c20800065840d4002473a4c6001384706d0014a54d710000128d98400032298f200004a5613000025301200015b759840000979c1e0001914c130000262308000065973700005b7a96a00004e2a790003feec298000134291c0000921c7a0001961071000212f216000012e70a4000326988e0002d92a3d0002130f4b80015b7985c003668e8da001c79cc17000026cd0b0000654b0a400009bb02e000195fc29000026eb0b8000657f94c000ada5c1600004b7aac0000cb24108000,
0x20fa6c00032e595400123c5e6d0009c19a340009ae5a1a0000097895400004b780d0000c9085500001323848000099049a000197088c00021109218000129811000032479f800004e00500000cb88550000b68f820001cc668d0000fabca2e000026fd1b800013a83600005b4202400004cd6aa0000266d170000b684814000093d586000049f80700016d1e358000133a918000099d8980002da3e080007d5923400043cfb9b40048533e24000049a4630000262f29800013799c400032be82e00004d9a34000026ce1a8000b77d8b40000998558000193560b000027260c800065bc2980005b6ec1a0006b710d8000026f338800065c4b5c0021e3dcc60012,
0xd2a140000caff19800109669fc00009acc6600004d6c1500016ece708000135005400032c28a20002dd082f0000270328800065428cc000d6b4c4200004b382b0000c93e218000b76a428000098001e000191740500016f145a800109428cc000adb542c001b318a63000e3d4f34000d876d3d00176b8696e00004c2a100000cb454e8000b6c12d000009d10340001901e0000016e1508000108c18fc0000988c9c0001939234000024f4120000653b04c0005b72892000fac706d0008798f530000129582400032360c2000049b6060002111c4380001234a1c000091a9160002da3a1c0000273571000012baa6c0000960c160002de881a0002b7957780001,
0x190b800084998d60006b212aa000025b306800064c002c0005b5248e00004ba6460002b51e4b00001390ad80003247c100014cd0272000b08cf31800f72c5368000098d1b400004c6a1100016ce210800012ce0ac000324f8860002d9c604000027070c0000653713800009d55b4000194de130002b52f16800012f80bc00032cbdb80002da604400091d4f340004e07344800299ae54c00004a06070000c92b048000b65d39800009670560001927e260003590809000012ffb1400009dac70000194602e00016e6a3580015a8490c000094c0880001923c070000259b228000127901c00032670180004223e08000b08cf318005d6a314400009a081000004,
0x38e800021230030000128f02000032e68ae0002d8703d0002126f268002a34b8b8000096cc52000195f8d20000271b5b0000657e948002c228cc600175d927200173588468000133784c00032a802a0002ddca17000212d3280000136a058000d6bd03400004aea0b0000cad50b0000b7500d000084b8d8000004da6160000caa01a0000b7720cc00128bd41c00004b020b0000c91b040000b6d6ab00008496cc200004a34080000c9ad560000b72eaa800128e091a00004a3250000027750e000064d68340005b97024000422340800035b836900090b489c8004ae3148800004974290000253f130000b6842a80000980c3c00004be20f0000ca5b090000b7,
0x10c800009cad3a00019306660000271006800012c012000032c45b2000423a11f000027116c800064e892400247618d0001381686300154ac206800012c1124000325401a00004b049d0000240400000064c192400084544a200004a78e70000cb1b738000133a930000327fd6c0002de387a000730a3318003eac345c0021eb318400dcac3023000026f90c000064ab0280005b6cc1a000423a6460002b5824b0000134c94c00032cad3a0002db060a0000258105800064dd0480000942410000193780d0002b5d08f80001388b6400032744920013816863000a66c033800012f883c0003255d300002de36b600021296128000128f02000032e68ae0002d9,
0xc6800087a815c0008666949000009e09940001946867000024c15b8000651a99400009728920001948449000027194c8000652184400151528d0000bd1d223000026fb1a8000134585000032bf866000424684d0000255e3d800013871e0000325856e0004246a600000252f220000652111000009c653200019486110007d4b13180043cc931c003e1ae46400004e10350000ca8b120000133b0b8000098b022000194ee2f0002128c088000121587800032cad3a0002de4a97000212984e8000139b1f800032ba13a00004d34150000caeb0b80015b4c85000270628d00014c96200000026a873800013848d400032058000002dd389d000213313f0001acc,
0xac00032604160002dbb00e0003593e73800012ad0ac000324fc8600123d22720009c186158000129f474000326c99c00004e02180000ca9c298000b6e6bd4000d6b446400004c56010000262c088000b76915c00009d857c000190604d000024421e8001097e0b8000096c9ea000195fa520009c28e39000532c41a000b683285400004b780d0000c99b1d000012da0a8000096ec1a0002db382b000027274c0000655ba040005b6887e00004ce2da0000c9a3060003476c1c8001cc5041600004b7a0d0000c95005800012de82c000096f81a0002daa2510000253c738000658d828000092e930000193027f000024055e000064e799c000adc70f4000fab0,
0x6800091ce67c8004e16630802278825b800004cec4c0000cb8209000013c1a30000848a83c00004f068c0000ca2b26000013c10b80000998024000197068c0002122c0080001366858000329003000004e22b70000c929578000b76405800009d594000056c8211000b0ada390005d6a528000009c20300001955000000026b10a800065800d0000ada08a000004dfe530003fed18c000013b086c000320b4020002dc56010000262c0880015b690d000009ac4e2000195f82e000027106b80001388b640005bbf4a4001615b072000bad4d738000125d28800009cad3a000191800a0000257524000012e619c0005b304cc00004e20d90000c9cc3c000012ad,
0x4800366b085800004d6e150000cb020c0000b6e3828000096ac50000193be6600035a5e56000013c42a80003297dda00004cba310000ca3957800013270b8000328ec6000056cea8d0000251a04000064910240005b3c868000049e8240002b676260005d6c79a0003142e49200004b6867000025bb068000b6c58c8000092183c00019318bb0000241f1e0000644c8fc0005b6894600004930020000241f1e0000644c8fc0008468c18000faa8268000878fa31800af76482000009e541000004f2caa00016e5e04000013caaa80003297c9000004d66500000caf8120000134585000032bf83000056cea39000024ab1a000012568900005b9d8980010f2a6,
0xe00016d0944000012938240003236048000049b6060002111c0680001329048000324741000123b34680009c0b1340000125ca74000093840c000196b61b00016f273d8001091c8ac00009c9cf6000194762b000027263d8000651e124000096ec1a000194a4ac00002653090001092003c000099493400004bd20f0000ca53090001092084400299534d0001611f463001692c0448000139886800032070000002dd54fc000026d619000065840d4000d6a2c1e00004e4a7b0000ca3b6b8000132993c00084a309000004a480500002525218000b74c34800009b70640001923e4200016d2402800012f8adc00032494860006b53214000c514a3400067a7bc,
0x80008442586000049ea02000025a3060000647e01c00084478d600004cec4c0000ca4d55000013290480008447c10001382a668000a66e239000c3e6783c0000998024000197128d00016e34218000125108c00032bf8660002df1078000027894680015b1a8f400009bdca4000194803d000026f61e8000137b9480005b904220010f51c7200091d8f65000013c4a34000328d01a00004b8a670000c8c15b8000b71aab000009c952e0001948043000024f5038000648f04c000099341e00004ca41200016d1f480001ad208440021e528d000123dc4c700135cd716000012a19900000973c520002db4812000025bc0680015a842d800009784d600004cde2,
0x26d3280000136a0580005bbd04400004892020000c903038000b771a0400009b4c2c000195403400016ee4198001ff7a988000097a81e000194781100016e5b150000128d020000326b5580002dcbaaa0003ff82468000128cb8800009468100002df06d2000cf598340006cd489c8005a43158600004a06070000c908358000125f814000324fc120002d9e449000024991f8000648101c000d64258200004d7601000026be0b0000b7201840000994c9e000193d2d20000267526000109208c4001284780e00004dd6170000caf4690000b68f82000314660d00019ed0323000024c3028000649f8980005b4205c00004ba2290000c93e028000129f89,
0x91a14e0004270a8c000a64d2318005856f9c8006715541000004cb8ca0000c9ab51800012c182c0003250c520002dba429000025d31500015ad601800009d840c00004ec61b00016f84648000139b87800009b6c64000196150100016f391d00015bc2a30002702d0c60014cd8014000026f00a0000137885c0005ba9c6600004dee28000026f9190000b754160000093640c00004a7e4300016eb60a00001393a6000032adc2a000e6146630007d6c9390009aecd420017948188600004e4e7b0000ca3b21800013930ec000320617600004936210002123c078000132903c0000994c240002dc80ac0000270e4b80006520844001cc668d0000fad1cd4,
0x26980a0001ad6da2400009db91200004ee08800016edc5e0000124a0f000032acca00002ddf0330000268b330000134a8500005bbe4640013828c68000a66cc61000b487b98c00009b003400004ae20b0000c81f14800012c5830000326057800056d4e1a00002570058000640f8a40000962c1800019302bc0002b6a81b800013a7af8000323640c00004a7e43000212b61e0000128e904000329e60a0002d9b0060000253e2180015b5b854003143a4c60019ed92080000265c65000064d5830000097485200004ba62a00016dac358000132e04800032424d600004ca4120000c91d0400015ada234000096e51e0007ff08010000248a1f80006433134,
0x841748e00004af22b0000c89c108001fefd230000096f48e000194fc210000244f2e0000120e08400032b71e4000424fe30000cf592340006cd489e000009490f000004a4a4300016cad3f8000124a0f000032acc6c0002d98030000027263a0000659c8e80005be15180004223434000025f01a000012f88bc0005b4c0c00010f29e6800091ee239000c3e6b94c00009a557800004d54150000ca980a0001096da2400009dc51200004ee48800016edc1d000013c415400032aa86a00004d6650000212f8120000133a0bc00032a2cf200004dd6170000ca950a00015b7c8c80029953cd0001615840c00002581240000657f0600005ba802a0004252a150,
0x24d5030000649f824000ad75c7e00004986440000c9d8150003eb489c80021e398c600123c5263000025e5368000655cae40000968888000049e0070000c9a30600010884110000093c00e00019344c50000276d44000064d1830000ad4248600004a60440000c91e7b800013c42a80003247c100010f19e6300091de5030000136705800032ad80c00004d9a160000cab7080000133bc8c00032ca98200004852a30000242b410000b795a740017a2d0c6000d1c5e6300002633368008b96d3d000aed5dcd000004d029900002643300000133c1380005b7e13200004c840a000024c3220000653b938000847e4f000004ac20a0000c9da158000b7a28ec0,
0x911a44000191f60c0000254705000064608140005b4c0120004222c0c0000251e040001ac7e16c000091a404000190302100016d9c158001089f2140000966c9000004b86280000c99c158001089f89800299314c6001613e8b80017dada7a001fc8b93280000968c18000193a8a3000025a206000064a10a40005b758540006b3571b0000254305000064ea9940005b6885400004ba0490002b5ac0b0000134b948000326ddc60002de1216000026962900006585388000d6e082c00004d2e710000cb09710000b7c1a300033d2d0c6001b35be72000e3e26090000128f820000326e55400004a3c120000251f040000b6dd36800009e2990000192562400,
0x271a5a8000657f8cc002eb398c60018a3e86d000cf6b9010000128181c0003266c940002dca48c000027955500006529b6400009a1466000194e0ee000026826c800013420cc0005b9c45c000d1bee6d000730c5050000138d264000323001400004d18140000c91a4c80001298180000843045200004d8e330000c92414800013630a400009b1c660002da4a43000731e2368003ea6b98c0040ab60040000483c020000241f000000b70d8080000907c0000019438040000246a010000640c0840005b66c08000048d2020000c818108000b6ce0ac000ff9f85600004b56280000c88a1f800012208f4000322500800056cfe30000b0a2f368005d65c80800,
0x90c87e000190c65b000211ca248005851c1b4002eb28c2800004ab40a0000c8c030800013499c400032ac896000049283c0000cab31b00015a608a400009b1c6600019248480000255e338000649290c001cc35cc6000fabcab80014a6da7a0014e4b794800009b50a400004daa1600016f090b0000134b14800032c291800004b7cac0000cb9746000012840340000994824000192380800021398710003985c98c001f5b7ce40010f44c190000255d8c8000138c86400032578140004250417000026b64c0000135b94c0005ba113000004d6c530000cb070b800013848d400084a14f200004dd2340000ca92128000128f98400032a4c6a00056dfcda000,
0xa1612400043d7cb5000366d153a009632d463000026df39000065132a800009e095400004f06ab00016e6055000013c12ac000329847600004aae210000255a158000b73f0ac00009c89ce000194fe4d00068cf73180039940ae0001f58a46800004e28790000ca15700000b7490140000947cc20001952633000026a7898000134305000032b94e20002dd6c150002b7079280001245094000090d4400001913804000213081a80048e7b98c00270794da0014cd720a000025ab0680006430c4c000093c00e0001903e0000016c62010001acd1008000090acb600019346590000246301000064028000005b0c87e000424464e0002b5c90600001230aa0000,
0x6ae8ce00004abe480000c9258b800012a91d0000096dcca000192b40a000210c02180015ae7ac800128aec5600004ac0480000c8c715800012a1120000323854400056df05b000025972d800012ce324000096e494000193b82b0002b4e0218001aca1c4c000092c4c60001932e2100002448000000124d884000321243c000423382b0003fcc721800250af90c0000958490001385f2d40016934433800012e6920000323043000004baa0c000025da070000b69210c00084585dc0007fd7685000026322d80001235aa000032d5546000421be430002b54364000012db834000327641a00004bb62b0002119466800012ea994000326cc520007f98c430004,
0x55b05000064ef1200005b2822e00004ab60a0000c9cf240000b65d320000096cc1a000193a4c8000025d407000108ab120000ad494b600004b380c0000c9d202000012ea0380008450c9000056a7e43000a67490b0000134745c00032738900002d974650000264732800013253c00005b508900004227e430004a34a6a000c915b0b000009650e800004a960a0000c9b314800108ee920000ad2800800004baa0e0000c93e218000b6a1a6000151d241c00004b1c1e0000249b02000064ea8380005b6545200056aae480003592415800012a1120000324f886000a8e94d4000baeb7240000125019c0000973890000191826700002560240000649290c000d,
0xbe0b600004b38c9000025b906800064ee0ac000843808600056a8645000024b4318000646390c0005b67056000422be4300002561240003477cb50005cdd10ce00004b9a480000c8c10c000012ea860000097601c0002da484300021161770001ff5db20000096e81a000193b62b00016da364000012eb838000326f8580006b1be430003fd432c800012c8924000322d0c400004a3e270000c8f73180015a6310c000d6584900010f5f2d4000d9b454e801f24b2808000093f08a000193640d00016d4b8c800012d683400032540140006b33e29000025b423000250ef92000151281e600004b3ef3000025a1338000b6ab92000084494860010f6906700002,
0xf7190001ffa49240000973890000191742b000025d724800064a11200005b4fc860006b694d4000cf6b679800012d099c00032774900002d9405b0000259c158000649f10c0005b50d300007fe922c0000258e3a000012ec038000326f4580002db2a290002b557240001ac920ac00009508900001927c430005474a6a0005335b80000009aa9c8000049c4860000ca12080000b60f80000084ac43600004996a40000ca4b1e0000124524400032931ac00056c241000035817000001ff59854001f5ae8ce00004abe480000c9252d800012d112400032568140002d98043000211cf590001ff5d8ac00009580900001918e2b000025422400006470a88000ad,
0x683200004f361d00068f2b60800012e426000009af1a80002de3e1900021383558000138e0640003296c240002df0a370004a3452c00090ba6a3000009e683a000196500d0000251e0380001329848000324551e0002db76ab0002b7840e8001ad9d86800151c45ba00004c8c6000002519040000652d84800084c703200056f165f000026fe2980006470c800005bc3c3200042730190000279b0e8003479507400009c383200004f163800016f2b2c000771af1d400f69de47204d740eaf3000025a133800064ef9200005b281e600004b42670000c957240000b69290c000ffd203c00004db22d000024870f0000656e078000099305a000195ecd5000026,
0x1458000b611b180000919c08000048081e0000c868110001ff349a800128b40e0000a8b28700000262d53000013769c0000328d1de00004bc8900000259f06000064d68a40005b7949c00056dc87000035a3e350002f4e5020000096e55c000195167900016ceb3c80001294090000323b1100006b5da700003fe2b010000121ca14000324f9260000495c240000c93f5900015b6d9c0000d68f8d40010f3a266001b0f22558000139e0680003296c240002df0acc000027290d000065cd95c000d6c983200004f30190000279b0e8000b7950a40000969c1a000192111e0000251c0400010992064000ade605000004de8700000c99c830000b79186400084e,
0xc5e000fa95c24001217001a001d39bb01c000094240e00004a3713000025b289800012dcab8000ada84680006b3de12000027851b8000659f2e80005b7180800004cfcce0000c8175e0000b6e4028000098016e000191769800016dcf29800013a89600003277964000e641e2f0007d68b3c8006289785800009a60a6000191905800002698298000646d2c8000097662600019230630003fdee1780025094444000090b2220000486a070000244f0380001231100000ad2b0480006b4e4dc00091ea77d000b49bc1a800009afdae000048b8020000cae1110000122d80800032b882e00056ce06a00035ad0440000137d1c00015162da400004c224c0000c90,
0x120003eb3ba4c0045ca855400004a2eaa000024cd128000647601c0005b47c3000004938040000c9354d0000134a144000323b00e0002da7a420005ea74178003465614c00009320c0000049b445000024e811800064d9074000099315400004ca6ae0002b51831800250f70bc001514a4480019ed505f000026b6370000641a1b800009490be0001907a32000026e20b8000642787800009b682e000191ca1e000026da6b000012c483000032b882e000421fc070003fc622000043d0a8bc002472b08600004ba1220000c8d1770000139596000032364be00004bba480000cb2b2c0000b74194c000843824400004a49220000253e218000b671980001cc84,
0x100007fdb6700004a15b6e80001353a98000094a848000193dc2f00016ea81a00015ac5998000d6a516a00123cf50f0009c3553a80201bbab100000958d32000191d0050000251804000064758140000946010000191f921000024b1028000646c9800005b40c0e000bd4262f00068d291200039945a4c00009a817800004e8a1a0000ca041f8000120a80000032d14340002dc107500002629270000653584c0005b8642600004de8510000ca2000000012194880003288c20000fabe22f0008793038000013892d40003270a4000004c0a6c0000ca3e350000b76db1000084c496a00056bb407000026e1038000137285000009bcc2e000425e8cf000730ae,
0xc8001ff95320000099195c00004cb61200016f8b0e8001099e99000009604900001927c4300016e83748000135b14c000ade283a0006b67e1a00068f48240000134e94c000323019e00004df0b20000c9cc14800012e533c000329bdf0000569829a00002504118000646a8180005b2b0480004227e43000733512c0009af9126000009721a80001968a1a00016f970e800109873c0000096e81a00019390d400016f450d0001098db50000096961c00004a3a080000c9ba068000b7232ac000adc98320006b6763a00068f8a640000139d06800032c98320002df1638000baf4c15800012dd034000323e80e0002d8d6020002118d7d0000137f0cc0003263d,
0x8000d194e4c00002517260000128f930000094d49800004a7a420002b4f4120001ad439e4002c29d0f200004cec2f00217736108000137105c000323ed140002d89821000024fc03800065700b800009b842e0004209aa80004a27a350002a35f1c00017a678cc00004dac8a0000258d45000012c7a200005b768cc000425b67e0000260c14800013379b00005b670cc000425e8700005ea3e110000128001c000324bc5e00004a60930002119c3300015b3124c000094c4820001949c170000245f638000652792c000ad62ccc0006b4f86a000732d0330000137842c00552c495c00004f361d0000cb5464000013232b80000996c240002df161d0002135b2,
0x12ddc580000974a2c00004bb3130002b4f1120001acf88bc003b8c00680091166a93000025ea49000012c9124000329a4d40002dd7f0e000026d0080000120280000032aa83200004d00330000caab5500001359854000d6bd0e0000d1a5224000732eb1a0003eaf596000009d34b000004ebc7500016e940c0000134694400032ad8dc0002dd7c190000268d288000655b1b80005bb1ce0000bd5ce3400068d2a2c0000126396000009384be000049a8060000cb612c0000b692988000d63b8480007fe0493000badf1260000138514400032a74e40002dd7e2200002503138000656820400009864980001933e070000277f530001097a1c00017abac6,
0x175dce58000024c72c000012709880005b9d05e0004215a00000026aa00000013598240000922c08000196166e00016ebf35000013911d400032b40a0000944e42f000544ae0d800013931600003231ce000004e9a1b0000cb262c0000b670988000d67c45e0007fa5015000026f80c00006540158000099f0260001911615000026f80c0000644e010000ada404400004d2e14000545ef178002f494890004d7ba84800004bd415000024044e0000130f84000032058fe00004c3e100000c81d1d000013482ac00009bc86c000195081400016ead1a80015a1a0000000985d0000019174300000253d130001081e900002473d448001383d716000025b48b,
0x65582e80005b5a16400004a78c7000027642b0000649e898000845e97a0010f4e42f00091cf5700004e143af40000905d78000192cc220000249d4a8000646d8980005b5e4b000004940050000c938670000b6c02e8001513c448000bd4e804000026e00b80006435aa00005b7298800004e44b50000c9d14e0000134e97800009af06e00004db2520000cad32980015b7d33c001a33b848000e64ec2f000e3e8b2c000013a6a5400009554f6000196225800016f5e3a80015b4a35000009adcde00004dfc5300016ebe7a800013859b800032b1ce0000d1bde2f0007312b5a800013bf310000327282800004c06990000c9d16780015a56890000d69d926,
0x1956c5300016f622c0003eaf78bc0021e4bdf400123dce26000025032200006464160000093695400004a12aa0000251b040000b67d13000009766260001923063000545ee178002f4941b00000994424000194106c0000265109000065058b8000098001e0001928f2900016e1c3e800012bc2e40003288c20000bd1582400068e726e0006cd759cc00009b04e600004d9417000026d1370001094e84000009a7c2000004d62d40000242c2000006408ab8000095c41600019416bb00016c195e8001ad5b054001f53d0480010f3dc2f00091f001a00110d98c080000921cba0001907a4000016c1102000013868d4000320d0800002d8325e0000243d200,
0x12a29980003267e2c0002dde8cf000358ae120001ff3ba4c003b8b9c200000487a400000c8106b0000130e040000325c53c0002d83e630000242e1e000064b882c0005b0748000004826000000c97c400001ad0faf0001cca740000004c3e100000ca9f000000130f84000032ac42a0014c9ea24000b09ee110000121c97800032040200000483ebc0002129d000000130c260000095e81600019444100002129f200000120cb840000907c000002dd6215000730f3120003eaf88bc00500c0068005f1e602f0000268b3a8000136385800032ad8a60002de9016000026f829800065579b80005bd442c00004df0530000caaf370000b7b0adc00009721a80,
0x1927c0900016efa380002f5758d0001a329e2c00004b8516000025da0e0000122e00800032b646200004de617000212fa678001fe7a09000128a1cf20018a4ee2f0026972f400000120b9000000906100000192eabc0002129d550000131104000032014000002dd545e00002405000000642daa80000919078000425563c0000257a058000640b8000005b81c2000042566150009c0f3120005333a0bc002c2a2c3a00004aa80a0000cb214c8000b65087400009c4c32000192960a00016cbb028001ff4a01800009d4cb00001956e1500016ebe64000013859b800032b1c2600004cbe4c0000caf43800048ef88bc002704c22c00004b8516000025da0380,
0x48f758d0002709d85e005b465c6a000026bf350000136835000009adc2a000195e8b0000025c858000012eeac80005bbe8e00009426024000546eb1a0002f4f58d0000094a84800004e049300016dec7d800012f709000009ba17a00004a9e0a0000c8c1028000b79106400084a016200004ba6940000ca90110000134b850001284bc48000a8dd46f000027483d800013bf07000032e103a0002dd0214000213212c80015ba89080000930486000192109800002525048000646e8180005b464be0006b6c26f000027622c00043c7989000247c0868002053de100000265d258000655f8880000940c4e000195a0d4000026b70a8000657a14c00009d20b000,
0x196229800016dde590001ff4e9000000904800000194421000016e9f200000121100000032ac42a000fa9ea2400087b021a000814f709000009ba02000004d3eae000024dc52000065578400000900c000001956214000026f719000064ef2c80005bd2844000049fc620000cb532c0001ad5b054001cc4bc48000fadd5170000256e08000012bf2f00005ba75a800004b02bc0000ca1a080000b74f90000009088000001956215000544f3120002f5810d0003e17c49c000048d6a80000cb7e620000b6e53d400009d6d8800004ed45900016dd12c0000126610800009424460002da7d00000025d45c800012eb8380005b4fc120007fdf4cf000878ac12000,
0x97d33c001f53b8480010f4ec2f0010cea7218000126940c0003217170000049d2c7000211a71c0000135f8cc000326b83a00004e703a0000c9b8660002a3088bc0017a4a49c00004b94910000ca45260000b74e05400084a515e000048cb110000cabf110000128189c00032b401600004ab4660000cb440d0000b7b219800009df8ea00056df47000087a0f1780048e958900040abadc0009b563224000026eb1a000064f509000009bac68000193d624000026e8850000136585800032a742a0002dd286a000026bf35000013681a8000098fc9800004cba4b00016efa380002a2958900017abae4600004a7e5f000027612c000064e78140000956c14000,
0x91d026000024d22200006475884000090d080000191f8450000251355000012621040003246810000422060700068ee71a0003989516000009561300001924a2e00002629270000653d33c0005b49cbc0000490e040000c9395c8000127109c000322c0f400004d06980000c97f770000b65f988000d64fc120010f1dc2400091f02498008b90ab540000906400000194461000016f3c5e000108b339c000092f44c000192f209000024e2188000134a0d8000324744e00042300ba00068cf1120003993a2a00000988c8800004c664e00016dca220000129f110000098a49c0001943aba00016d3f0480015ae880800009bcc2e000196c8660000277e3a8001,
0x57a138000097e4d4000196990b000027693a8001097d1c0001f583c5e0010f26024000e3eeb70001c958a85c000091ad5000019394430000255890800064691100005b7459e0006b4ec2f0003fea195800012582b80000986c200001948a4c00016cbf3100015b95b3000009e283a00019670ae0000260a08000065a08100000903d3c0000483c9b00016f440d0003eb3a0bc0021ea8c68001b31e84e000025ca27000012e8aa8000094896400004c72110000ca53090000b6fe9b000084730b000004976980000c9cf49000251348140000946198000193144900016db29480001342b6c000ad9c19e0013841e2f000a6702498005847a94400009a4e540001,
0xd81120000c81036000012c73180003213e240000484a1e0000c8622000015a0f9a0000096f9920001967cba00016d67590000125d1bc00009d20b00001927cb200016e834c00015ac0af0002703cc480014cce418000026f128800064e114c00009b40e0000193ccb500016dda0e0000137089c000094f812000195061400016c50010001097985c000d6bd22800004daf14000026f1288000b77d33c002473b848001384ee2f00154aa7178000135415400009974960001957e550000264e25800065680200000997c98000195e8700003fe13178002509413000009bd430000195227200016ebf0d0000134e1bc00032e561c0002dda050000026b70a80006,
0x429c400032ba91400004db8870000cb78448002a2150040017a18c780014c82e8a000024f0668000128181c00032b9c2e0002defa1c0002118e60800013b83f800009de18c0009409c0200054433100002f40f8000140e27408051378e82f000026a089800012e144c0000976a2600004b30a60000caf46780015b3b8bc000d6a8642000049ae260000c925258000126f10400032460840002da4e4c00002535210000129c930000094f412000a8c262f0005eb001a0005847a01c0000946cf400004b72ae00016e845a800013b91d400032af96a00004ed2750000cac72c0000136585800032ad82a0002dde87000068d2f12000399738d0001f5850bc00004,
0xd42200117011578000137fac800032cada80002db92b2000026fa6f80001380abc0005b9a13600004d389d000026f8190000b7b53540017a19404000d1856fe000024f00b800012cda2800032da90e0002d9e2180000269c0a800065102ec0005bda90e000425d4fe00002778448002f431808001a30b13e00004c7643000025814e800065b1214000843dd3e00004c2c9f00002740730001fe28008001280fd8a00004ef0890000c8f74f8000130b2ec00009e0c6e00019680e60003584e010001fe20004005f60513a00004c2c9d000027363f0000650c27400009d01cc0005689a020003583f450000136e21c000323c02e00004b368a0000c8f162800013,
0x18080017a0d480000d1806d1000025262f800064cda280005b3c03a00004e5c390000cb6a438000b67885400009cb872000196d48700016eea1b800013a79cc00032de112000e6066010007d4634e8000130b27400009d01cc0002d85c010002106a01000584028080000911c02000048d42200016c10510000136333000009899040001959aa4000210d6660000135c84c000097c09e000196b41b00016ccb26800013a806c0003234c0c0006b578820004a2360e0000138810c00009c44b00002debae00000266209800065801400005bdedcc001758a002000c50475e000012beaf000009ad11400004e84b90000277d398000b768c24000d60b0020007f8,
0xa110000cabc410000b73431800009cbc34000195343200016f4b6a80039827008001f51096200004dfeb20000cb2b6a0000b6e48bc000094ac6400004e069300016e680e8000128e240000328801800004af6b90000cab55d80015bb5354001cc0ac02000fa8d0220010cc1445000012bb3a000009d1500000192fa0b0000255f770000647f22c0005bad21200004e84b90004a04a010002a2239dc00009d94380001931c0c00016d7d86000013043f4000096150e0001965abb000212b48480025012804001511a8440017582e000022bc9b7f0000127805c0000966d14000191e2e7000024fb228000654231400009a14a8000425d4fe00002778448002a23,
0x3f000009d48b0000195283600016c670000001235888000ad6053a000fadf0b200091e765c800012e91f800009dd47200019684b900016ef50c000108ea038000d6494dc00004dfa180000c93490800012828b40000994c24000197041d00016db8478001088e020000d6bf0300007fa6a090005e9c8088000122108800032608c80002df0073000212c6720000120b17000032608c80002ddc66e0004a2f70c0002a29a060000094d412000d1b9eb200117277498019b24d16c0000900e3000004b1c0c0000c97d7f8000139faec00032ad21200056862010003586a010001fe0294000009d153a000195788200016dc91b8000134d0c80003289c3600004c5,
0x1d0002137c730004e025008002990f8020038a83e0000373c994e800012e310c00009415ea00004b668d00016dd70700010937170000093f11400019684b90000277d39800108ea038000ad9c426000bd5f0b20007312b2180001282b680000960972000193668d000213090c00015b3704c000d6720f400004f2a1d0000cb81838000b65d85800009a64a6000196545800016cda218001ff858600012898d3a00004c365f00002599158000651d8c0000842ed0000004bf0300000cb2a2c0000b66d10c00128c2430000a8ccc13000b09cf590007c29827400009718120000495809000024f3120000b79745c00009a3068000191dc2400016f363f0001febd,
0x7c00084468fe00004afa7f00002582058000b70aa7c000846ea2000004ca6ae00068c2b00800398340880038f0653a00004ad2d6000026070d800013b71cc00032cb1aa000568c202000358252480001319a8c00032409160002db0a150000261c5d8000656bb5400009cd83400019438bb00016f65498000137322400032d990e000d18be020007302b56000013caaa8000324250800004a3484000025ba26800013c2230000326f1940002dca6ae0004a04e010002a21cbcc0000949412000192300d000027882a8000647109c0005b468100006b1eccc000026c9708000649d0e8000093e04c0001964ae800016e796a8000139b06800032e083400004f34,
0x70003fd4f150003475783000009134bc0001922e2500016ec91a800108a80fc0000962418000192824700016ef237000108658d40000947c100001919e8400016ed1370001087517c001516e8540010f67ab9001029d9668029124bb98000095e5d200004e821a0000caac0a8000b709a78000846015200004dbc500000cab773000013a2a740015117c04000bd07f20000024a133800012a239800009d14b0000191c32000016e83908001ac1c804000ff18c440016100a27000024d903000065caaa80005bbba2000042212840000251a42000012dd330000096f194000194a6ae0005444e010002f421440000094249c000049c4270000ca854d0000b70aa,
0x8000849dd3a00004b8c0e0000ca78498001ff7db40003664f06800004e32390000cb42398000b7791b800084bd43000056ce62a0000268e15000013570d40005b98c2600042602af0005e8d342000012560a800009348880001915c24000212af3700015baf9cc000d63fcbe0014ca7e5f00002518700000128d0200005b9d42600042276e0000024d32f8000653984c0005b4f412000945f104000027840e800064848d0000094608800004a36080002b67d098001ac943800000934cbe0001927a0900016e72498002f57cac8005a4740860000499e840000c981160000b6a71000000965018000193020b00016da620000012ca0300003259c160002db7c4,
0x2114e57000012ca8300003277c1c0002db4c470002114f150002a2be9900017ae00e600175d9a350000254e14800012a78a80005b66cc80004267464000027422100001346c040000947c840001951c35000211733200015bbe9cc001a3b441c00004ace670000c94e23800012d98a40003253c5400056d5e6e0003599d338000127081800032b203000004d38150000cac91a80015ab9990000d6bbd86000faebebe001bb1261f800012158fc000091383c0002de0018000211ce0700015b3524c000099b13a00004b8c29000025ba06800064aac1c00009668560004268a9d0002b7000c0001ace3838001289c5d200004d6e53000027454e8000b6e383,
0x3265c180002dba08a000025d9668001fe280080012811d7800004afabc000026b40980001380140000328b64200004c6611000212d1848001fe16004001281a8440014c832060000262f0880006568af80005b4984e00004956240000c8ec53000013c120800009e103a0002d9ea0700035b7c450001fe9e17c0000967818000193a00b0000274540000064ecb3400247134040013807ca800002526838000129e30c0000940d50000193a107000025d9668001ac15004000ff18442001dc03e00003364963f800012a5118000326cc520002dd0046000025b31480006540948000d6680c80007fe84640000277d0a8000120180000032ce0fe0002dbbe2b,
0x2b6b03f8002a2da82000009349840001949ecc000b084a010005d61f0040083408c00007629289b000025793f00001295988000322edd20002db00ed000026b74d800013a2a74000ff194040009407c9b000025790a800013793b400032600fc00004adc6500002575058000b6d03b400084add3600004e8a9d00054440008002f430900002eb00d3c00004ade0b0000c93c668000b6e4b4c00009af1a8000194d03a000027151c800065c40e400009d08340001972a1d0002b76a6a8003462e008001cc11cc60000496103000025490e800013970e4000325ca060002de390200035837008001fe350fc003140155000004a4c8a0000253c3a800013b6070,
0x9be4640002dd690900035825008001fe35088002c20746400004e54370000c9850e000012d042400032b5cee00004f101a0000279a0e8000b7b2bc80000985578000196cc870005e8610100034612a4c00009bfd640001939209000027034980006534354000ad17c040006b0569d0000274a41000064e4cac0000994d5c000191a6250000256f3f80006566a10000ad89da600004e94820000ca686080001269868000095bcfe0001959a840002134b6a80043c27008002470e58400004a0a2a000025ab07000012c8830000325cc540002db7c0d0002b51804000013c407400032c7a020002dd5e37000024d012800065078400005bd0834000422ce0b0,
0x27454e8000655e2080005b7259e00004b08280000cb85698000b75e208000849a20400004e2a390000cb8869800013cd07400084da9aa000e60be020007d44700800584028000067124c44000048048a0000253d6a000012c0a74000324fc12000421c5040000257d3f000012ba1fc00032ad212000940ce020005443e008002f401af0000095f57800004d690900016c6a010001081c8c800009bfd640001939209000027034980006534354000ad17c040006b08e0100068c046a800012982a000009498be000191ea8900016e756a8000133baa000009498be000191ea8900016f03498002a2250080017a11c5400004e7c7f0000c97d3e8000137c2740,
0xffb8e4e00123822000009c0681e8005321f004000090420800004b04b90000ca195c800013102e400009ad60800004b04b90000cb435d8001fe21004001280454a00004a0a89000026135e800065b421c0005b6945000004b7c900000ca465280001327b30001280c402000a883e00000bac6120001774458440000987420000193d721000026877f0001087ba74000098593a00004e80e60003fc68010002501f344000094f12a000192f30e0000262a088000652e3ac0005b6021c00004c54110000ca5c758000b75b9400000935d0a0001941c9b00016f454e80039830808001f510802001b30069d000026164e800013a03980005b1a80400042072e600,
0x26a04f000012b306c00009b182c0001944a8200016f2a3e80015b50a340000962d52000195bc7e000025f07000006580018000094f012000196ea5500016d05550001090b820000094f012000191da4100016e4f25800109a0b9800151c1ca00018a0be02000cf43f0b800012c92a0000323882e00004b24a80000c8fb820000b6beaf800009db822000049965f0000cb7d39800108c105c00009a0ce4000195690900073039008003ea318880057b05c0400004832000000c83552800013bd2a0000323aa1200004dac170000c8f3788000136c05c00032de95000056b262c0000257940000065be0700005b61018000421e6720000258643800065bd2a000,
0x32a30b800004d66710000caec1a00015b84860000d69fc26000d1a5039000026a3248000131193800032bb0680002d958660000265e35000065460d00005b3cc480007fe627e000546721e8000121a900000325ee0800004b04b9000211340480015b3fac4000d6c012600219b9e280000259e70000012fcc18000326f0cc000426a4580002b4c1010000121c804000320401600004b264a0000c8172e80015b88160000d6385dc000e653aca0000259419000012c30c800009620500002db66660002b6d5298001ac50b28000096519800004b10280000cb773a8000b71b9a8000846cccc0006b532530003fcc82180043d95a740043377964006d3114e6000,
0x13481b80015ba1350000098e90a0001968a80000878470080048e08b0400009325a800004c4ed40000274b93800013aa28c000ad0fc020006b02800000d9862200022064389000009a8db600004c464e0000caec1a0000b65609c00009978d4000195183400016cf3120001ff989f8001519c88000004d26350000cab45c8000b6ea038000849f57200004ba40e0000ca7f098001ff8024c00299494dc00004e14180000c9cb5c800012e9060000097501c00056ce820000024d393800065840600005b72e0800004d68b9000026ef370000b77d860000847501c000944ec930008793f108000125d88400009368860002de16180002127d5b800013bc224000,
0x93a94e00004b26fe000024f003800064cd29c0005bb8e4e0006b028000003fc640a800012d58a0000325f57800004c16bb0000cab4138000125d1ec00032669140002de84870000277d3980015b68c240017a04400000d18d602000bac3e730000129f86000009a18e0000194b90f00016dce73000012ef24c00009a80a0000195feb20004a023000002a217030000097405000004bbc0e00016dbc15800012c303800009640180002db7c2d000025ab460000652f034000098185a000194c09000068c1e0000039819804003661845800004d6e810000c976160000135a05400032cb53c0002dc2a9f000211792c8000130404000032aa02a0002db020b0002,
0x64008800109a522400009d99e60007f82e000004a037108005d6350fc008862181c00004a7e950000c9762c0000137fac8000325e46e00004e32390000cb423e8000135e2080003236d0a0002de8a800005e85c010003462398c000092c20600004a92080000253d04800064680940005bc1c6a00042371030002b71c810002501b804001511a87e0019e82c9d00002569070000137f86000032a842a0002de741a000211814e80015b03c2400009ab0fe000193029d00016f2c73000013ca9cc00009e683a0002ded4d50007d4330080043c31aa800009b78a00001927441000026de280000653cac8000099e9cc0006b05c010003fc6a010006cc0ec880000,
0xe6d1e01083a420803ed4873910000127529c0000964c0e00004b34a70000cae39380015a32808000d60f9a200004ba0640000c98544800012c322400009b60fa00004b568c0000ca155e0000b7b321c0012810002000a88c2400009c0144e800012b4b580000981c2000004af49d0000cb2c6a80015a30808000d607c000007f8668b000026ec44800064c2a1400009335c600004c62110000cac850000109a53c400009bb112000196ccf300054417000002f42e008001a311d7800004e7ebb0000c97d7f8000139faec00032ad18400004c5ae8000024d903000065a6a8000084b4612000a886a010005e81944800012c28e400009a2ca800019468ee00002,
0x134d0000135eb580003205d3400004d3cd60000c835488000136cbc80003226440000bd4a61200068da409000012d64a80000918004000190850c000024681100010809c8400009a902a0001951c3500016ebd6b0001080b13c00009af5ac0001902e4f0000269e6b0000641a878000091090c0000484c1e0000c868110001084c8800029991424001613660d00135f9960000013ae86c00032c48320002deeca20000274d2a800065be958000d6cacd200004aa828000025dc328000b7960bc000098ed480001902f18000024682e800109a528000009db4aa000193466600016d541400001244a4400032770ca0006b69637000c52440900067ad932000366,
0xec3800004e8e1b0000cb271d8000b71b0180000987c960001947611000358478600001368c24000321a8b000004a8663000025d807000064cc8ac0005b510900005693e5b000c52500900067ad6224000094bcbe000191f46300016de511800012690040000927c42000191b6060002122e638000125c88c000094bcbe000191f463000212332a8000127b104000329b45c0010f4901200091db306800b9bcb84400009d38360001964858000027470d800065a00ec000ad0ec5800004d682c000026ef848000b6238b000009ad212000190d4580000256729800012b41200005b27cb60010f4961200091dad560004e1cc078000091083c000048d02200016c,
0xe160000b776c3800009c80e600004e7c3a00016f5e87000013ae06c00032c3d0800004e40190000cb322c0000b7a815c000d6dee1e00175ca412000c53830e800aa4db18400009df0ec000190261e0000242311000065793b40005b0c09c00004cf4130000c9c92b800012aa194000329a1220005692e610000274130800013be1d80005b264400010f7041d00091e50860000136e3c80003204dda00004da0860000c830188000133d84c00032725220002d92e65000025cf14800064b18840000910404000048842200016da3778001ac4c8800021e9102400123f168d00135db976800012348080003221c080002d82d010000248b020000640b900000d60,
0xc4a00004a560900016c991f8001feb18000000912c04000192f82b00016d44368000127d18c00032518520006b34238000027780e000065af43c0005b68c5800175ca412000c53855e800012c50a0000325f0940002dabd1400002715398000138c0640005b58c9a000048704d0000249c1e8000b6d0b1c00009d9a2800004ef01c00016da3160003eb258480021ee2c3a002bdb681e000024420f000012340880005b04cca00004d7ad60000c81722800012648f800009d8544000191940600021035860000136cbc80003226440000e64a6120007d782358000122f008000320d4400002d8442c000025976200006434c24000d6b41da00004ab9140000257,
0x32000012c50a0000325f8b80000488e220000ca97768000b6cf8f80000918004000190842200016da3160003ebc10740021e6dc2000004bd84c000025ed078000b7130b40000987496000194744d0003595e110000120000000032264400002dae648000025751500015ab11200000954454000193067c0000242310000012300080003211c44000423422c000b09a4068005d7cd23c0055294c2600004bee0f0000ca15178000b65586c00009ce4aa000191ac060000266d228000130a840000329ec2600042260130000253a3000034722048001cc6e91e000faf168d0050dd203c000012c90a4000325792800004eac19000027571d0000b6098940000948,
0x760002d9ac690000267a0980006498090000099d8d200004cf01300016d3a30000346dd034001cce083a000faca0d200002629258000131d0440005bb41e4000048462c00002442110000b7768f800009cac6e000196bc3e0000272b1c000013a50dc0005bdee1e000e67301d0007d5a6120000133b0bc00032c641c00004b3c2c0000cb1a0c80015aa1bcc000090980800004846000000c83b1f000108e7be00017ace4000000486a200000cb3d100000121188800032bb61e0002deae420000253312800065470d40005b058b400004b364a0000c817100001adad8e800366e0c3a001c7b6e0d00173652058000130d130000325705000004b9e290000c963,
0xe000064f5464000098001e000422b2290000256232800064b644c000093d22600004dd72700016d7c000000122f0080003260c160002dbb446000025df0700015ac6128002476d81a0013870cad00154a52090024e88f94000009bcca400019506110000261f080000654f0c80005bb154400004e98370000275e0d8000b78886400009da46e000196a6d900068f9a0e800399228e4000094c048000193e2860000261f25800065199b40005b7e8fe00004846810000cb401f000012e412000032d143400056c2ad60000240079000012090000005b8709e0010f7301d00091e470e80001324048004856cc3200004e68390000c8ab52000013a986c00032e00,
0xe00280494e0000026e56d800064a8814000093684c000192b2db0000270870800064baa040000968c180001938a0e00016e10208000130f840000ad5f094000e67341d0007d5af4b800013370b8000324cc4a0002d9942800002582160000647488c000d65207400004804000000c835200000b6bd88c000093c80e0001932adb000024ad22800064728a4000093a40e000423364a0009c1b706800533c62b4004d792e2600004b040b0000caae710000b6a8abc000093344a000191322000016d75200000127a81c0003268c180002db99030000241310000064e9838000d65ed1600004b98290000c963330000b6cd92800270e643a0014cb502c000026993,
0x802a088f040000095e97a0001965313000027150c800065ab08000009c7cae000196ba740002b72d898000139a97400009579da000196be73000213666b00001230808000320887e00004b069e0002136a1b8004e1c6874002996e51e0016148e94000027380d0000658c8e40005bdf4ac00042420e80000275620800013ab9540005b85cd0000049a5030000cb1c710000b70d43c0000987c20000e671a1d0007d5b64b000012a892800032764ac00004de8b000021210420000132184400032d38ec00004eda55000212178e0000135e48400032869160000488e01000024891f000065698d80005b57458000420d50b00035a1f08000532d8034002c2e651,
0x192f84a00016dd7070002a2af134000098cdaa00004cf04e00016d621880001222bb80003260c9a00004d72d30000c9a11600053326048002c26c15a0022e73401000024d1030000651d43c0000990c220004269c0f0000263a08800065118400005bc60b000042680c00000277b2a8001adaa30c000093f00e000196da02000024f52a8000127b36c000093f00e000426e238000a65b006800585250340000992c3200004bd80f0000c99709800012f603c00032768cc00056abcee0000243b600000124f96c0005b58c4000004ae60b0000c9da070000b6a3128000097405200056b4237000026f478800064d18b0002706a01a0014cca4120017379b47,
0x53326048002c2e343a002a936e460000257a5e800065948bc000094b4480001962a19000027781c8001099616800009740c8000197007300016f4b41000013681c000032badac00004dd889000213661b80043dc68740024792046000049a4840000c897810000b7a70e400009c7d6c00004e701a0000cb780e0000b79215c000add5082000049f8070000cb6d710000139c0e800032c547400004e6239000213711c00048fc387400270940240028037437000027411c000013af1540005b39642000049d22c000025594d0000647ab84000093d80e000944a612000545a943800012cc168000091a8040001913a0400016d9b0600015ae4af40000961818,
0x56b442c000a678c0e800584d203c000098d5b6000192b48600002421230000134714400032acc6c0002d9fe2700021045110001acb1ca000009a9e4e000193390c000026b484800064d1998001f56bc1a0010f704ab0014a660090036348d8e800009dfc380001969e92000027541c00010872934000097d01e0001961e7800016d632480010874be8000097401c000193022c00016d5a4d0001087ac14000093d80e0010f4a61200091f877b80001272a940003219ca000004de6ed0002116154000012c9808000093d80e0001932a2900021163200000121d0880000904c000001913c3e0002118178800012b282c000327741c0002da9029000211a3160,
0xb6bd09c00009358c0000193be480003596205000012cc03000032729c200004860200000c9d80700015ac0a18000093044e000191ac100000262e258000649d180000ad60c58001b370c1d000e3dad23000013471e800032578cc00004b340b0000268e3d000064eb11c000845887c00004ec6580000c8c1848000134b9f00008460c08000048c04a00002461010000b6e5424000090bc40000193b00e000359a116000533c2074002c26bc1a005c8cbc37000024ab0280006592a5c0005b63c4000004ba82a0000c992148001acb0b8800009a54f80001930222000024001f800012028000005b60902000048040b0000242100000064308080005b22c7e0,
0x194784f000359e517800013462d4000327d08400004e38e20000ca1a14800012728a40000948c460002dc666d000879bb0680048fc68740061f91e0600004d3a2f000026a54e8000b6b094c000092207c000191b44300016cc226800013ad15c00032a5cf80006b3023f000024001f800012028000005b608be00004ba66c0000254814800064ef83800084688580014cf181d000b09a6718000134703c00009c80f40002dabc200000240500000064c116000009de9be000191847c00016da105800012e9880000097581c0002db442c0007338a0e8003ead402c000096601800019394e10000243010000064ec038000ad584b600004b160c0000c9d31500,
0x645595400009d2836000191ac39000025f14d0000138b8e4000328545e000422603300002706678000653884c0005b4e8c0000e63800d0007d78a918000138d2a400009c18e00001928e6600016c6a2d800109af48c00009de8e800004e5a760000cb7b3a8002a2df0340017ae303a001dc48820000025d715000065b28700005bd78360004266ce10000275d0d800065bd0e4000ffc7c1400004bca550000253a208000651f8c40005b86a3800004c666d00035b2515000012090a800009260400002deb515000027295b000012119700003227cb60002de98370002b7812b8006ccde0340038fe308400004cfa130000ca3e188000b70aad4000099d82600,
0x19458d600016c880200010834088000ad07400000d18651c0000254a150000644c8800005bb28f400004d9884000f8739460000139406800032724ca0002dda50a0002131683800013c00ec00032ca0340002de32740004a216700000135237800032c64e80002dbbcce000212b83f0000120d0f8000327719c0002dd74bf0004a21d2080001359a6c000329e50a000049c49d00002615178000645f8140005b3680c0004225e4400035a7a258001fe720c00000997c24000194481c000027421d8000658b3ec0005b89c6200004c8a62000025f1078000652f848000848e57e000bd4d64b00068cf6528005d759438005f6d5dc200b3aa34390000261517800,
0xad3d12c000ffb3c12000049b031000024be37000012950240003230c0a000421b40600035a79258001ff681400024739448000049b02e000024a2028000646d018000849e49600056d7e6f000027167e0000138c9d00005b8d896000425f4500005e8fe1200001353950000329e4960002d9bc41000212dd130000125f42800009884620001918627000212792580015a620880000937c48000049c40600016e3625800108919040017abb54a00324670af0000249f02000064118000005b1418200004cd6af0000c9dc070000b644974000ff53c5400094614940005442f130000129517c0003266dd40002d93e04000210680100015a020a80000950cce000,
0x96601b000027191c800065a1158000adda06e0010f48a1200091dbe068009afc6a340129d464e800004d30360000cabe0b0000b66d18c00084b898e00056c12bd0003594a71000012a6b880000953e06000a8d540b0000269d5e800064a50a80005bd69080004202452000025e229000012fb9b40005b5c854000426386d0000254f150000659e0e8000ff0bcda00004a9e2a0000cb3a058000134eaf400032528540002de7a3a000358300200001210aec000095bcfe0001900a0000016c9f1080010833a94000093e8c6000191864400016cc420800108340880017a0c8400022e61009000024d8188000125f1b8000094a8120001918605000210da030001,
0x6de034001cce181a00004f0e1d001172507780001209bb400009b410c000190609100002497778000124c880000d67001a0007fc88bd000025760f000013061f4000325dc1600042026ed000026da698000641819800009520cc00004b2a6700016c97070000129d0240003299d220002d932200007d5a80680043d2f04800366e2cb60000489e1e0000ca69168000b75e35000084ca57a00004a9ee40000cb2d230000125c90800032d982600004c24100000c81d2e0000b691170000094ecc200056ed43700087a5f0900048ed337c000098561e00004c3e1000016f2c5f0000121097400032d1d060000486100000026cc420000b7a5c0000009d74760001,
0xc122d0000c82b350000121f16c00084de80400004986270000c8f08a0000137422400084decea001614c012000baf83120000126501800032304f80002dab232000026ae5e800064b61a40000982420000192f847000025f7078000650a13c0005b0f8800004250adb0002b58c250003eb2f8480021ee102400004f0a1d0015edb068000013be1d80003204d6200004de4ed0000c83004800012ec838000329a1220002d92e090000267609800065a0824000099d826000196f8760002b499100003eae00340021ee0a1800004db92a0000c81323800013c015c000320c12e00004ebea10000cac8420000b64b8a800009714da00004cc89100016c991000034,
0xde834001f5e183a002804a4910000244c010000644b8800005b0803600004c5c110000c8e2430000b6108f8000ff0f83c0000492e5d0000ca2c7b000013170440008411dca0000495a5c0000260b27800064571140008418480000049eaa90000cab3860000b63516c002eb6c81a0018a70e400000243b48800012248080003227cb60004204672000026f77900006435888000093884e000191ca760000277b52800109598a400009a045200004d843300016eee8600043cd603400247e301a00004f1a1d0017366009002aac8b89c000093c02200004be80f0000ca15178000b774224000adc690800004c58110000c8ca008000127081800084d794600004,
0x90f80000c8fe000000123100800032108440002da0427000879c00680048fc508c00009654520001929e230000254811800012ca8a40005b5ca4200004c346300002633368000b748a0800009a710400004df03200016ecc81800398df034001f5e303a00242c967600002754318000138986400032d8c36000426730f000027630d800065b635c00009d4c36000196f8760002b73d138000129d10400032d5c1600004a9a2a0000cb410d0000b60bc0c0000925c4000056eb63a000a65bf06800585c244c00009cc44000004e721a00016c1a458000134a16c00009c69f8000195e0ec0002102114800012bd06c00009ce434000196fb1300016ea44e800398,
0x6008000320f8420004270073000a65ab06800585c6874004ae98520009a0a2c0d0000278c06800013c68740005b91cda000049b4630000c946130000127f188000323204600004d8ad900021148368000125d9b400009368c60002db2407000024db22800064ca8a4001cc7041a000faf140d0000278c31800012ef120000325d4540002da8c54000024f4228000640e9140000918a5400042290630000257905800064a88140000955814000193842800016d75150001acc908c000093c80e0001932a290009c1bd06800533c6874005009280a000049d2230000c948048000127901c00032655f0000569bc3f0000246703800012340880005b3891000004a,
0x49b0000267a258000656419400009b3908000424824d000a665309000585c204800009e144200004af62b0000cb7e738000b6fbc0c000098cc220001942e1000016e75088000133c0bc000ad8004200004af6210000259b158000b71d34c0000917612000049383d00016e412680048f2504800270e2c3a002d2382cb00002660818000126d18c000327958400004ebe1b0000ca2e818000125d98c000328cd2800004a60090000ca6d170002a2d98340017ae181a00004f0e9f00002499300000126d18c0003253dc80004266a21000024352a800013642100005bd7c0c00004a5c240000c8c2120000125d98c0003238e4600056ef2e50000241d638000122,
0x9b400009368c60001929e40000024dc22800064a89f400009720c600004bba4800016d72818000124b1e000009a446a000196ac3a00016c991000015aba8a8001f5930240010f71a1d0012b9be7b800012618880000940c4e0002dda0f7000024c3138000657690c00009c447400004ee23800016f5e5a8000138a89000009c803200019662560002137b878003eb290480021ee149200004bca86000024688680006517124000098cc5e00004a60090000ca6d170001ff2584800128e2c3a001c7b800a0000257281800064fba6c00009c1d2800019642ec000027235b0001090009c000091190c0001943a1b000024c734800012718180005b87c960006b47,
0x4a000026a7938000643096c000ff58c44000048263e0000241c000000b6e496c0000956414000193102800016dd1070001fec0ad400009a546c000190405a00016c3e2d800108d18b00038fe1c3a001dc3681b00002633088000650613c0005bbad520004207c3e000026b684800064239bc0000954094000194584f00016ea793800108308b0000093c03800004b1c0c0000caeb448000b67d01c000ad1a8b6001383520d000a679747800d3530048011f9425b400004b9a23000025cf148000b6a7900000093708a000192a210000027780e000065a01d00005bd501400004bba640000cb716d0001acb911400009af5ac000192ea2a00087a530900048fc3,
0xac00032868ae00004a80290000cb6b7b0000b77f06c00009e04ae00019622d900035a33368003eae08340021ee5c3a00123c8f00000026b2860000135b2040005b04cfc00004b040b0000c94a25000012bb02c0003253c540005682e0c000025cc070000644f8f80005b5ec94000425b6d60002b4351e80001333a440003226440001387321d000a65a80d0000138e25000009d5c740002d826d6000026eb938000640b96c0000973c1c0001931727000026db6b0001081a9d8000097d8ec00004c2e6b00016c99100003eadb0340021ee195a002804bc0b000025c96c800013170b8000327441c000422c22000002538128000646f2180005b080b40004207c,
0xf0000272c1f0000125d90c00032d29be00004e9637000545c0068002f5221e8000090d440000192e4bd00016f29088000126d10c00032dd8380002de2238000213403a00015ba637400009bb112000196cc5b0000255a33000065b48dc001f56a01a0010f4bc12000f879b47801ddc84078000091083c000048d02200016c13278000135eb580003205c9e00004d3cd60000c835488000136cbc80003226440000bd3800d00068f99328000135eb5800032cade000004d4a9d0000cb2d298000125410c0003227c7c0002de94020000249d2e000065b50dc0017a6fc1a000d1f341d000e3e44908000136640c000327946200004c2a4f0000c9f417800013019,
0xc00032da46e000d1b820d00073247120000138c0e400032cb1a400004d3cf00000cb472b800013b596c00009decea0002de96910000262918000012308080003222c3c0002dc0cd2000212bd410001adb40dc0021e6a41a00123cc012001173986c800013990e400032da86e0002dd36d2000210f0708000127b2f4000097488c00019652d200016cfa1600001223c2c000323f80e000d1cbe12000731a98c00001234174000320e9fa00004950430000c89e1f00015b9598c000098e8da00019506d900016f4a520000123096c00032d31520000487c5b0000cb691b8003eb228480021e7055a00219f34000000248b0f000064c4078000096285000042656d,
0x25be06800064a3824000093508a00019290780002b633368001ad48a880000938c0c0001969a920000274e41800108f29b4000adb3206000e62d0920000253230800064a79a00005b8c44800004986610000cb98478000b6a69a0000848cd840009453ada0000259459000012ed9900003265452000423c46d0002b5725e8001ad5e484004333e8c6007b4a0c510000273a23000013a11580005b3c12a00004e84210000275f1d8000b67b40c000093e8c20000496206000024b9210000b67f01c001a397c24000e670ead0007d5b75e800012c33c800009628500002de563e000027802b800065a53c80000908cb8000190c25b00016f4c548000121f16,
0xad3d50800004870210000ca7a730000b67e01c000843757c000048ba210000ca7a730000b66e018000843f44e000a8a5624000a64b4710000139cb84000324e4120002d9bb0e0000261f160000121088800032bb5d600042264090002b4e3138002a27ab84000095ca06000191fa0700016cd522800108980900021e2e51200004e68fd0000c901038000b69db88000098400800004b98920000ca78178001087f01c000ad4f412000a895aa8000025ed91000013090bc0005b3f40e00042256090002b4bc558000133a8bc00032de45e00004ef489000211000380015a5723c000096f91e00004cc09000016cbe028001087a9140017a4e8c0001f09a40c,
0xc9310c00001299024000ad728b800004c3ceb0000caf70c0000b698a9400009b022200004dbe5000016ef60c00010899024001287459e0010f4ecc40000277c52800064998240005bbf49600004ef8a50000c923048000b786ac4000ff7088a00004a42080000c8c9118000b7538d000084b7d4a00056a6409000359cc5280001291024000327581c000a8de8cf000a667749801ce64f0100a3e01c9c200004c3e2c000024211100006576bac000844ec12000569c644000358f5578000136ec200000985896000196d6a5000210fc0380015a6f018000d64c048000fa96209000024dd1380006478368000099b496000196f6e600016d3d048001086e89c,
0x1ccbad5a000049c075000025424b800013c58e00003250c90000422424300035aa61a0001fef7ab4000093815c000049a65f0000cb522c0000b6b392000084484860006b514340003fe141780048fbca240045c4ac2a00004dd6340000cb341c8000b6f594400009bac68000194222f00035a6f098001ff8414400009bac68000196683900016deb28800013758d0000328445e0006b4da130003ff0d4a00048ee1174000097c4ba00004c2a2f00016f080c000108e6174000097c4ba00004c2a2f00016efb0c000108eb0380015198a22000049ee2000002423110000647f294000849b02600056bac9400035af4678009ae9829400009488a000004dfa180,
0x2111f69800012df134000093784e0001952c7c00016da3458001092fb4c0000998120000d186601000730205d8000128fab80000941d5a0001937cbb0000265f258000130804000032e0d180002dd72d300021260480002a20a0000017a10c7c001c78a044000024ad6f800012f7bcc00009de07200019426df00016e8b700001ac14004000ff05de6000049e0fd000027680e0000656f05c0005b67114000421e286000026b819000065753cc00009de112000a8802000005e835100005843480800dcf274020000482e000000c84c038000126e89c000321ac7e00056c262f00035b162f800012641a800009aeda80001920e43000211ee1780015b99b780,
0x57b1ac44005f193889000024f884800012cb06800009d58aa000196fb040002b445008001ac0aaec0000947c5400004f2e1d0000ca4c570000b683ab4000846f97600004cbe8f0000278346000065302400015110c02000bd02e060000263108800065010c40005bb3c6c000423428b0002b51f69800012df0bc000098905a0001953ef200016e5f4300001330240001a30d402000e60403500002571150000658fc080005b70e4400004cee130000ca5304000013c30dc0003297c2400056c4aae0000269f790000653241000009df838000197181c000027980e800109a3bcc002470d0020013804200001c544d5380001273314000093dc0e0002db468b00,
0x25ab660000126817c000323d5520002db64820000264a570002a20b0000017a13622000049eea50000c98e52800012c7a9400009b8a22000049eea50000cb70538001fe0a0000012813c040018a08a16000024dc428000651fc440005b3981600004c3a4b0000cb4e4d800013ab154000843dc2c000049b8850000ca180b0000134595000032b7e24000e6050010007d417480000126fa1800032ae1e600004dac8a000024ef3b800012c7030000323dd140002deecc30002b6db62000012b042c00032bd02000004cda130000cb4c1b8000b7252300008461c1c00004cda130000ca28168000b6d58a000084da1e6000a8dea32000c50010000067a1a88000,
0x938c0c0001925c0900016d16128001085e9840015139882000bd6aec5000024a411800064909800005ba3c4600004a42600000ca921a8001ac67904000ffdb4aa00175d6609000024f2220000645c01c000094584a0001917a610002b6ee280001ac6298000009a3ca400004d243500016cfd2080010960280001a3ce53600361cf2af004f94998900001361858000328f23a00004d8c160000cb634280015a6ea0800009d8d0a0001947aa7000024f752800065a386c0005b3180c00042478ed0000262541000065b1a14000ffb3dd60012389e020009c0331000053210804000091400400019046000000244c60000013adaf800032671520002da1082000,
0x265388800013cb874000329806000004cc2120002b662098001ace642c0000987896000193840e00016e6f490002f58224c005a44e99e00004b885a0000241b2d0000121e0840005bbd0300004225a090002b5db44800012951a40000984c5e00019516a5000027410d000065540d0000adde1120006b5e8180003fd2c048002a2ee224000094a9fa00004dd43400002778448000b6ed038000844b1260006b5ecb1000d9a6d1700001340468000099445c0001950a71000210fd2080015ba720000009081d000004878210000c866110001086f104000addb08200004eda55000732ab20800013a705c0000918004000196cec500016d2e310001085c240000,
0xe1a044008e81302f0000260b5d8000647998c0005b2e044000049c0060000c8f3038000b68b088000093800c000191e40700016d18128001fe5e984001a3bb82200004cc46f00002704668000653e04c00084b24a000056c3a32000026623600001305aec000329f02600042556500002b63d25800347be2940038f48cc600004a8c290000cb6d2a8000b76494000084bf03000056b8e34000026851a000013729c40005b72c1c000425f2910005ea1e030000128f10800032a38fc00004d3651000212ee2800015b9c954000d68bc960014ccec4b00002653758000132f8480005b7381c000424cf0b0000261e25800064e38380005b9bc2600094604700000,
0x6b228000065663080005b3998400004dbe73000027223a800065b6a94001510b002000bd0361700002778630000647329400009d398200004eda5500016eab5f0000131a300000326257c00004c68c00000cb695400015b6fc48001a301400000e607821000e3c670300001367290000324201200004988060000c91a5700015ac599c000095fc160001940a87000027293e800108d5858000098ba2000004cda4b00016ef76980010925294000096481200004e0a180000cb6c0e0000b679a24000846591200004b300c0003fedb6b00067a0e800003660a05a00004d70320000c9c349800012e423000009ae064000194c8f300035804000001fe1e004004a,
0x8f4a800004b64ae0000c8d5420000b767bac0012813c04000a887201000a6421318000137505c00032e014e0002db46a8000210e50e0000137405c0003268d500002d9cc63000024f003800065c029c0005b68d50000425be3b00002599060000657805c0005b3cc0e00042660730002b76d528005320d800002c213df400004aec9e0000261675800013a03e800009d0900000568020000035862010007c2213cc000094ac3000004d04530000c9aa6a0000b696bcc000099d99e00004dac320000cb05498002502f80800151011e600004a569d0000252d798000133b27400009c152600056894020003581d000004e022824000099d9a2000191ca5500002,
0x4e0d80010868b04000098ca5200004eaa9e0000275c5180025026808001510751600004b0aa100002755600000651629c00009e28e6000196ccf300035803000001fe310840029910d02000049fcdd000024f3448000657822c00084590fc00004d642f000027363f00006559a04000848143600004e2c2f000027191c8000b794c2c000097341c000195e83200016f4a7980048e0d8000027013d1600004b0aa7000026c269800013b02840005b8b11600004eccf300035801000001fe31008003b8118020096312e84000024dd730000131eca4000098c822000191aa8400016ecf758001ac31008000ff09508000049babe000025b2570000646aa100005b,
0x7146000940c402000544229480001319058000093798200019468a1000026967c0000131f8c400032a606c0004258f2900002755600002a2300080017a08c000034d050910000270549800065bcbe80005b4f12600004df106000026f9488000b6eca1c00009ba11200004e046e00016f5f820002f431008001a308044000e6054020000242300000012358880005b0e91200004b0a8900002766798000b6348080008401150000049cca50000274e60800013b69540005baad5000004dbf1200035822000001fe27900001cc0f11200004b0a890000277e62000064c622400009d99e6000568d602000358011f0001fe1eabc000098e8220001957c1600016f,
0x3000002f422888002eb18114000049d6070000ca6d578000b69e3fc00009a9df4000193b2750000276d0e000065c19d800009c48ea0001970c1d0002b75f8200034616004001cc06c880000495adf000025ef7400001345b8000084014000005687821000b08690100190e4b30400009b457c0001946416000024de608000651a28400009a58a40001958ec1000026d15f000065aab00001511ac04000bd0390e0000263f08800065638580005bd7d0a000421a2b300002679258000646f3040005b8c87600004e6e550000cb5542800013ae28c001a31a404000e603ae60000263f08800065638580005bd7d0a000421a3290000263294800013aaa1400009d,
0xd66000192464b000024c8030000649d0bc000097dc9a00019484830000278c5c800013cb8740005b90c220006b68ec10003fe6d08000012b582c00032aad360002dcf2af00091c21000004e01e900003b813550000049cc0e000026f419000064b3380000095f01600042556a8000026df890001fe1e004001280898200004a4658000027460d800064638180005b4e98200004cda8500002679578001fe0d800001281187e0014c8a087000024f05400001338138000327c5fa0002d9e303000026ea43800013bc224000ff0a8020009404287000024f00b80001364c0c000323c516000049d04200002503038000b667c0c00084ba90e00004ef0890005440,
0x84800012cb030000093d512000196fb040002b445008001ac26808000ff0755000004f02a70000c8e64f800012b33780000984020000196547d000212ab88000013c0a9c00032b7e24000a88a0020005e8235380001273390000098487400004e483b0000ca190800010955a9c00009b7e240007f80a000004a06b110005d61e21000009375cc00004c7a11000024d54200006567bac000ad0a8020006b042a7000024e5660000128f17c000323994000004a74af0000ca3a610000b76fa9c00009db54a000940060000054445110004e031084008862563600004a46a00000263a428000649d46c000099b50a00004cf2af00035845008001fe0e018000099d,
0x50000195bf120004a031008002a2108000017a18150000049cca8000026df890000b61e0040008405cdc00004e0a930000c93c098000137fb3c00032766080005686a010003581b000003463331400009de550000191cc890000270244800013821b80005bb7e240006b078010003fc15090000131330800032b7cdc00004a78260000cb7c5280015a849f4000098553e000193569f0000264a25800013090bc000322b95200004ad92b00021253570003ea0d8000021e0d040001b30d002003e488b610000136ab00000323257800004c08e000002574058000654d1f400084cd63a00004daac00000cb54910002a2358080017a0b002000d183689000024f8,
0x400010929ab8001a311402000e602aad0000269d7a000064c2a30000096f920000194a68500002679098000652f848000ad8957200004f2e81000027402a800065cc07400084d1d0a00004988c10000ca2b0e800013238b400032af9e200056eccf3000a6443008005840ba5000009c15260001927813000026ff67800064ecc10000ad0d4020006b0404e000024e34300006517c480005bbb82400004c4ac10000cb6d528001ac84848000098713e000193569f0000264a048000126c818000323f4c20002da30610000251e0400015b29ab8002470d00200138042000021745f8880001273304000099bdf4000049e6890000ca76098001090c3140000968d,
0x2000191e62f000024f5448001089d824000ad7554a00004e9c60000024bf2100006479a240005bdb4aa00056a6409000359dc070003998124c0021e9c02800004da2520000caea44000012a419c00032de11200056df618000359d5070001fe97ad800009e0c3a000196b51b00016df10a800013450d000032dd8720002dc2a2f0003ff080c000250e5af000009d5caa0001943a5200002651170000651e92c000ad7c42a00004d14340000cb761c8000b70a8bc00151bec30000bd3a80e000bad30498008673e33c00d7d224bc000048ba31000024c213800065771cc00009db54a000422120b000025ab4100001325444000093f4c200019230610000251e0,
0x13b6a940015106c00000bd06820000c506b010011b043a24000094a8d400004c06990000ca15178000b78b1a8000097c45e0001966639000358f3730000133f84c000324c5cc00004cfc130000c9324a00015a7aa24001ccc09260010f3a2500000270c0c000065360080000968018000191cc0700016f412a800109bc224000ad919c000004c94120003ff070c0002513704c001a34bce2000048ce3d0000c8f7208000b7ab95400084aca0e000048ce3d0000c8f7208000b76794000128c2c30000a8cd8180000266e0980034698294000094898800004e98750000cb6d528000b77e060000844c8120006b4ee93001215da44800012950fc000096089,
0x4e0a930000cb797d0000b69e198000099c0dc00004dfecf00016dd991000012842340003263c0c000049fca50000cae25380015bafc10001cc0cc02000fa84032000027784480006553ae40005b4f0e600004dc06e0000c9760d000012b302c00032a9d720002dbb2a3000027690e000065701b80005bd0a08000e6028000007d4431f00086631384000093440c000191cd1000002781538000656fc48000ad058000006b078010003fc692c800013a786c000323440c0002d9cd1c000025999200001264af800032e014e000425bf120004a03c008002a20ab0400009395fc00004ef0c60000ca29610000b67301c0000929dfc00019452c200016edf89,
0x6562b64001cce203a000faa1c080012b9b5068039bb300480ff011c56600004cdad10000c8f069000012be82c000326a9e80002d9e2d20000257d05800064d53d00005bba8e200004d28700000c8fd038000b77129c000846250e00056ef089000878450080048e0a224000096141600004b0c0c0000c94770000013424a4000848b11200004eccf30003fc330080025010800003b81811200004b0a8900002766798000b61e0040008405de600004ef0890000caa75c8000b69e2c800009318be00019732ff00016ea75c800108ecc9400009c48ea0001970cff000027980e800109afc10001cc0d402000fa83600000b086901000d86430f80000918128,
0x48280000016d812d8000122e96c0000917c040002db462c000b0b8d0e8005d6858380000968c5800019286980000257c05800064b18a00000968c580004239ea4000024fb9380006561b5000009604160001939293000025ca070001084bb6000009715620006b5fcd900091f880e8004e08802000a9b6d05e000048122f000024900f8000b6560c0000098a022000194d83c0000266d258001086b8e000009a0570000191e6210000246943000012350080005b02804000048185e0002b4f73180048fc7874002704185c00004bdcb80000c94325000012cc91c0003273cc600004cf64b0000ca097a0000b71abd0000099c45c00056d071c000024f7318,
0x6466260000092b48a000191c2060002b4f7318004e08b02000299e3d54001613629d0000257c05800064c4128000096688e000422c265000024ba4c000064b18f8000092e930000193020200002436010000124d16c0005b68c58000e67281d0007d5052d800012b0268000097441c000192f80b00016d8825000012cd11c000ad5841800004b90480000c97c23800012ca9280008458d3000004ab2800000260616800064e4994000846040400004aaa680000c9a316000533c7874002c241c1600004b9205000025e427000064c78300005b5f016000423940e0003596169800012c783000032720900002daf847000025952500015ab1c240000902cba0,
0x19680730000272b2c000065aec380015145410000bd7221d001401af09800013030b4000328b94000004c6a110002134c32800013672fc00032ca97e00004e40740000cb2b2c00015baf16c000091490400004d8cdb0000c8f544800109b496c00009158b6000048d20200016f7b3a8005328a820002c2e41a800004e581f000027360d0000b60d8a8000097241c0001912e3d00016c3c16800012e49d400009d043400019696f00002129d81800012f2be400032af242000faa160800087b970e800a52d83ec00009bad1200019158300000262808800065360f0000099b496000421ae0c000027660e0000642e89c0000919404000421e678000024c31380,
0x64e19180005b66cc400004928200000cacd938001ad0a8bc002c2e383a00175a0c5500002635278000650b86400009decea000196b90000016e1b080001acf73e0000097c5a400004dd6340000cb153c8000b647800000092403e00056c26f8000026151780043c8502000247e311a002bdb700d008a865e0300001260bb8000320ecc200004a04270000cab3408000b6ae09c00009bb86c000192fd090000259f160001fe220b000009305dc0001908e2c000026b48480006435218000091940400019018860000241f00000108178f0000090c07a0006b13e5b000c51180400067bc7868000095d53e00019540cd0000249f59000065801cc00009d28b000,
0xf7261d001bb1b675000012ec8380003223c7c0002d9b23e0000253f2180015ab08880000902c000001905a220000240b000000644a174000ad604440000481222000024102d0000120d80000084608b4000048b45a0000245f010000b6d10b0002c242c1000175f183e000024d91f0000129f90c0005b5847c00004974d4000026824c0000b6c08880000901844000048205a0000241b00000108c13d4000090e152000048a25b0000c89c2d000108d10b00024741410001387241d001691b7500000131a93c0003285ca000004cd8130000ca2508800013338b40008486c200007fbdc24000024b95c000064f8978000092e57000019426870000254514800,
0x65a70f0000098e09600019566eb00016f6d7c0001ad0a8bc002994281000161732c8000badb1500000121ca8400032994260002dc6a4f00021217588000133604c000328942200004cce2d0002121b080002a2f70b0000095f048000049b6a40000cab04f800108f8c4800009040000001908c270000241000000064348fc000ad84cb40000491e1f0000c8f20f8000129789000084a1c40000048843d0000c92a120000b62b3f800084a24f2000a8c2a2f001171070400090bc70f8000090e47c000048be3d00016d6107000012ca8a400032a09300002dac429000026824c000064c0888000093054e000048ca8b0000ca973e000108c18b0001f541410001,
0x951c3a00002551728000655740c0021ee483a00123a2642000024d2318000645e19400009604580001918451000024b1210000125a18c0005b3724400004828200000c866110000b6b08d80000919844000193022c000358e33000043c8702000247e551e0026bb5c320000262616800064ce0300005b5bc54000423920b0000259806000064e5038000ff578c0000049c2270000c9620d0000120d800000328561c00004c2e1000021183230000136c31c00032684580013821608000a679a56000584d78b400009ae5e8000191f46300016dee33000013bd0e4000327c62400004820000000c8467580001208000000321a47e00056c260f0000267b258000,
0x234008000323dc0e000426e2730007d50c0400043cd88340045ce6992009f2cb8080000278e1f0000126c0f8000094f8860002dac227000024dc30000064b10000000911800000048d22200016d81250000125e43800009370c00002db062c00073115040003ebc9be4000099b012000049a0440000c8fd308000b7389ac000adc949a000048be3d0000cb4769000012cc00800009ba14c000193380c000213684b8000120a00000032acd760002de6056000027353980015bc095c00299440100016172a1d0014a5ad908000131c1b4000320503e00004c1e6d0000c8bb218000b6109b40000901800000190cc5a00016c9f1f0001fe198a800009cfe020001,
0xf2008000027920e800b48db8e000009c7cb200004e441900016de4218000126e114000327a00c00004978450000ca35048000127b184000329c45c000bd35c0d00068d1615000012be0ac000327de100002d87668000025c733000065911d40005b154b400004a7ccd0000c89215000012ac8a8000095f0560002d93e5b000731ad068003ea8c020003e1e4c3e00004842000000c8331f8000b79a838000099909800019684370000274e1c000065bca48000093b00e0001965e5500016f133b000109be9cc001cc43410000fab5e39000027642a800013b31580005bd110c00004876f6000026bb600000b7aa2a400009b1d80000196c209000024f61e00001,
0xf23d00000989c22000194fe6b00016e110d000013ba8e40003284c5e0006b3d0640000257425000065463800005b3ec8a0004246ad70000253304800065388b8002706b81a0014cf2e0d000027990e800af687984000099c4d60001964a2d00002633178000131d8440005bd1dca000049f6260000cb5d0d8000b7b40b80000999c9a000195025200016c4158800012210f4000ade04ae0010f21a0800091f8c17000013b807000032d00340002de921a000027633a80015b90b5c00009ce00000004930200000c8373a0000126b28000084ce57a00004d1c350000c894100000b669c0c00009b35fe00056e7e20000026af72800065ab8e8002c241c1000175,
0xb8450000c8c130000012ab2600003230c7c00004aac980000c8e1440000137dbdc0003240c4e000a8b5c0d0005e9163c8000130aa7c000325404000004aa22a0002133d8a800013552ec00032d085a00004c26100000cb290d0000b7921d000084d6c0e000048d03d0000cb460d8000b79c86800084c4d1000004b460c0000cb2c1b8000b7a70e000128df4e600175b5a0d000c5118040009afca328013e596c9000004e56580000c83b6380001350bf8000321546000004cca0e00002667098000b69e168000097759a00056924480000272b4300001219004000321a07a0002de94580002b49f2d80048eda83400270e28d200004e4876000027270c8000b6,
0x49b4000099b85c0001928c2c000024c1028000658c8e40005b648520006b42a73000027213b0000650c8400021e6d81a00123a1a8e001a6b8d6d000012c4a1c000328145200004c686a0000ca190800015af7130000092e570000193e25e000024b95c0000650989000009150040000485a200000c8917d0001090a8bc0021e6e01a00123a0c0b00002598230000650294400009618d000019432100002b5ee22800012be1b8000090203e000195ce3400016d30300001095827c000d67c57000004b0c680000c97c300000135827c0008484c0c00004d9ce50000c8ab1000001229b7000032a20f200056c2a2f000cf5b6068006cc83820005f6e45f6000049,
0xc0d000731210400090bc4034000094181a00004a400800016f95550020bf2c158000097649e00004cf0130000cb0a58000109029a0000090f24200019413290000261528800013b211800009d98ac0002dc321000068d0d04000399ccab0001f56c13400004aa5050000255a050000b66a2680000954814000191b845000358c13c0000138e1e800009c90320002d986e0000025e15b800065452600005b2d47200004c2a4f0000c8bc228001ac7096c00009c04e0000195b0670000276653000108ad8f80000910844000192fe4600002581160001094a42c0015140c4e001f0b700d0010290c19000013a30a000009d2c6e0002dc0a6500002558340000650,
0x17800009368c60001929e650000255534000064d1124000ad81c4600004ee6380000ca65098000b7218c4000847a18000004c040f0000ca35278001ff0bc00000095449400019436b600002694060000122f8f40003210c440002dabc2c000212f0858001ad118400033d6c01a001b37328f00187d1c4200001265018000324a04600004a6024000210b74180001251908000093dcc60002db2683000026e36d80015a6a978000090e22600004ebebe00016eaf850000130da7c00032b35ca00123b6e0d0009c1208c800013b415c000320e40400004b24290000c9e8360000b62115c00009d98b400004ef21c00016c5f1600001321a18000321a07a000d1b6,
0xd0009c10555000533cd0740183895cbc000049b4630000c946030000125d814000324047c00004e4c980000c92e3100015aa42f4000092ecbc000049b46300016d92278000126d9140003265452000fab820d00087b8a06800013c617800009368c60001928c5e000024bb5c000064b90a80005b52012000049b4630000c8c302000012290080003211c7e0002da5e4400035992278000126d91400032654520010f37a0d00091f8d0e8009ae899bc00009a9d3e0001940e230000259214800064f4300000098081e0001946a4f0002b61752000012a411400009654940002dc36ee0000244278800012ad8b0000321a1da000424461000091f8d0e8004e0db,
0x6c000840e5b8000048a8020000c811500000122d008000320504000056884850000255a830000642206c000093600c0001946a4f00016d5a330001082396c000ff17cc200004efe560000cad51b0000b6be8b00008480c5800004c4631000358681e80071e8e020003b86c58e00004c126d0000c839858000122d00800032050400002d884200000243f878000122396c0005b17cda00004db0c70000c955238000b6340f4001cc41410000fab800d0017db99948000131a93c000325649e00004b380c0000c94a150000b6e6080000092ccf4000193a60e0003596994800012f4268000098d49e0002daf8370000262519000013130b40005b724ca00123b7e,
0x600016c6a2d800109af0b400009d687200004eba1b00016f69870000138cc3800009cd8720002def67500091d15040004e0df2400057be301a00004a0c290000246a110000646f088000098784400004c3e3100016ce3030001ad630a40000956a52000195c639000027273a800065aa0e4000093d5520001928ea90000254814800109b8bd4002476f41a0013820e57000027422b800013a18680005bc607000004e9838000027691b8000b79a29c00009dfc380001968e1b00016f107b0001096313c0000956a52000195c6f50003ff3527800012ce2a400032b19ea0002def239000a65ae0680058490020005a4e540c00004c6a4f0000c95a330000b6351,
0x800bba958f800004bac2a0000cb1b150000138e0e80008404a1a000048c6220000c8e21e00001368218000840c0b6000048be550000249a020000640507c0005b1a07a00056865290000254894800012ca8a40005b7292200004ba22a000025d9070001ac4b8240000970c5400004b8a0e00016c981000071e8a820003b87001a001f0f14d20000273b0d000065b415c0005bd790e00004c122d0000cb3b0d0000b7a386c00084decea000946321f000024123f800065843840005bcbc7600004c2e5e00002618080000b79b48c00009d30ea000196ea39000a65b8068005848e1d00000987862000193ca6d00016e6716800109a6058000090bc02000191c28,
0xcb410d00010902c4c00009b60ec00004e6a1a0000cb66690001090cc980000975c420000491e5a00002492020000b6edbc0000097781c0006b4c8100000253021000012998240005b9f498001b37341d000e3d0604000770de0740000945810000193825e000024da31800064a793c000093708a000192a27d000026d88b800064b90e800009d2e0000004eba1b00016c313c0000138f0e8000320cc400006b2ea2a0007d5be0680043c8b14000009bcdda000192c2220000264118800064b18100000902c000001905a220000240b000000644a174000ad604b6000048be020000c9dd070000b6a40a40008468c580010f36e0d00091d1e0400095dc6b2,
0x32724ca000425645b000024217700006567c38001cc6c41a000faa3d12000024103f80006551880000090657a000195d4fe0002b54f23800012c8ca400009744520002daa2e50000242d890000124a0800005b5ca5200004a8a0a0000c9f8300000126f018000323d08a0002dc764f000359751500058483820002eb6ed5600294f341d0056a2551b800013028b4000327257a00004b0c0c0000c97c250000b6eb838000d6579dc00004c82310000c9620000001222bb80003260c44000048aa020000c89c1e8000b75cb4c000846845800123f341d0009c11e48000532d8044000099bc260001940e7c0000262208000108f9b7400009cd4ee00004eec56,
0xca26368000b60caf400084ba9fc0007fa9e48000025d014800065639500005b3d08a0004243654000024f4228000651d93c000ff5453800004c369f0000ca874e0000130da7c00032ba9fc00056ae5290000254505000064fc20c00009a10a8000191bc0600016cf4228001091d93c000ff5d45400219b7c0d00117107368000131084c00009904620002dbc8450000259c94800064f4018000094ccc4000191e929000024fb228001091a87c00009cd872000191680500016d2b6b80001299824000ad9c45c00123b5c0d0009c12104000e2bcbaac00009e648a00004952450000252e218000b66b114000092a486000192749f00002559298000124fb3c,
0x5b3784e000420d521000026a48e8000644f96c0021e7001a00123a303d00002641430000641d8b00000925c40000190b8360000262018800064ca0300005b57858000420be020003fc4743000012af0b0000321aa4200004d491d0000c89f2d80043cda83400247484100026bf1460000024f4228000650d950000093d08a000194764f0002b5515e800012ac1a0000325c072000048ac890000cb02370000b6c28ac0000927d9e00019386cf000025c8338001feb9980000093d08a000193f060000024f4228000651d93c000ad5d440000049202b0000249f020000b6eb8a80038f6f81a001dc23008000f878c89000012081fc00032a8c3e0000492e200,
0x211d9230001acca8a4002c24601000175f148d000c51c1068000128b1f40000972090000192e8550000270870800064ba8a8000ad518dc000049e8450000ca3c278000b6a41b4000090e47a000196d0d80000262636800065c0a9c000ad6488a00004bf2450000263c278000b6ca8a4002996f41a001612303b0000267f26800064f41b40000988d8000004c823100016df97c800012c813400009a00f0000193a0290002123518800012b1918000097299e0001950cb50002123c2780043cdc0340024747810002bdf1aca002eea541e000012340f00000925c7a0002d876270000245c42000013604480003217c040004208e01000024191e0000644b8800,
0x32d0434000426309c0000261517800065751d80000916988000195d6890002b71a1f0000125da6000032cd0b600004e82820000272a1b800065a715400084de8720013821408000a65c165000585cba3c01ac89443a00004a3c900000c9b01000001355c48000320e46200004c52c20000c811610000120a080000841087e000049e4df0000c88f1c800013b321c00032248b6000568be31000026b375800064340f40021e41c1000123f328f0009c1bc368000131a1b4000098d45c0002da8c0f00002671170000651e13c0005b5206200004d66eb0000c868280000122d00800032bcd4e00056b246800002576180000126e114000325a8160002da964700,
0x8791c1480001341258000093ea2e00019514980002115e07000012c39e000009654180002dac62200002438848000124e0f40005b684b6000048b85b0000245d010000b6d18b00021ee3c3a00123a42900012b9b42b800013a186800032c61a800004d7082000026d20b0000b7a88dc00009d4c7000056e343e000024ba1f0000125da600005bcd06000004c84110000ca62350000b61b1a800009268b600056ef4390009c1c106800532863ec000098549e0001917845000026c67a800065b9c940005b308d200004c5093000025f0278000651f844000843721200004d2e7c0000c8e330000398de034001f54391c0026bf2b1e0000272c1e0000131f92c00,
0x94b84e00004a7a0900016dd014800399c8074001f57041a00480a2686000026c9610000641d89c00009bca120001908e07000024de1380006435024000097419a0001913e5b0005478f0e8002f4e00b4000096290e00019652460000277e1d8000658f0e000009c847400042656ba0000253f21800065b20700005bd7c3600042622da000027510d800065b40700005bc88320009467eec0000260335800065a190c000092407c000196881a000baf8e0e800628e0834004d745846000049aa11000024da030000b7aa0300000958c58000190d047000024971e800109af8e80000925d28000195f6f700016f712a8000139495800032e00e6000faf281d000,
0x24db030000657f364000843056000004e38560000ca19358000b7b63dc00084c34d600004f031a000358c3418000137f36400032384aa00004df6f70000c9031380048fca074002706ecc200004958630000c8f83080001256184000093ccc60002da783a000025517280006556454000099eda00001924a5f000025937a80006493824000adc2626000faf241d000879bc3c000012c891c00009744520002daa2200000240b5c800064baaf8000090cc400001963d03000027218080010957bd40000902d720001959ae5000733910e8003eadfb940000936c0c000049f64500016d487b0000137dbdc00032641ca00004b26e5000024db22800064ca88c000,
0x92387c00019020dc000024081f0000644a080000ad0e5fc0000491c040000c85a010000b60a080000841083200004ee219000027730e0000b62fa180000958c58000190d03d00091db6068004e09082000529e44bc000049b4630000c94f278000126e11400032544bc000049765e000024da318000b6b906800009c84740001960e1b000027201d000065840d4000ad0c43400004eba1b0000cb1e1d0000b619880001515d4540014cb7c0d000b09164b80001379bb4000325844400004c82310000c9631f0000125d0f8000092ed300002db02f60000254834000012bd9280005b68c58000d1b6e0d0007311e040009afca328012c693c0c00004d86090000,
0x39770000124f16800032050400002d884200000248c1c800013b321c00032248b6000420bedf0000248c0f8000640a3b8000090680000019066200002b4681e800533cc874002c243c10002bdb7855000024fd1380006416c0400009b350800042168fe000024097f000012480f80005b2ec5400004820bf000024fd03800064528140005b4fc120004212820000358d25f8000126118000032368c60013821808000a679a64800584e0908000093580c0001916e3a000024121d0000120a04400009d2cb20001951c3500016f381d0001084c080000ff3560600004e4220000027571d0000b757b08000093580c0001959ae500091db7068004e0903700000,
0x6f95800004b800d000211732500015a761140017a8ec9e0019ed18b5000025be56000012e00340005b3308a000422e697000026fd49000064659140005b5d494000943f011000026c24280001362a0c0005b34c8a0004229038000026fd49000064659140005b5449400094436280000266726800064c90a40005b6f95800004b800d0002b4a5228001acb9c9c000ff8ec9e001dc5d929004bbe4d080000120607c00032dd14c00004cc84c0000cb752a80015ba10a40000929452000049d82300016f547b000013762a400032dc49a00004e26760000ca64260000b79795400084df4e600123f341d0009c10e1f00001208484000090807c000191282000021,
0xda438000b74a1c000084248b600056e922d000026da438000654a1c00005b23cb600042698750005e9f1438000133204c000328e8600002dc069a00002600078000653ea68000097f41e000194fe130002b629270002a30a19000009e5d1e0001937c640000279956000064e0190000096e01a0001923c0800016f936480025163150001512d4a000004dc2a5000026b3280000657122000009bf466000569964500035a924d0004e10a93c006c3670fa00004e221a000027920e80006590064000848a42200056bfe16000026f819000065130440005b80c1e000a8cec2f0005ea1b168000136c05c00032bf5240002daea4a000210ea338000133393400032,
0xec1400004b070a0000c8c18e0000136fc4800032369d800004ddaeb0000c8e1218004e08502000299e311a00294b6a0d006f9e610901edac3834c0000999026000194743000016e030c800012592d800009c81680002dc000f0002127d048000128b020000322aa4600004e3a970000ca8a3c80015afe83c000d69fc26000d1c524e00091e146d000012750a40000949dee000191a84500016ee35480015afe468000093a8a400004dc6a900016e2908800108ff34800009da5aa0001944c1100016e01078002513e9300021e8549e002572b4840000263a08800065a4a10000098e82200019698750002b4cc228001ad57a7c000ff7bd82000048ca020000ca,
0x1308000122d9840000926cb80002de7e97000027274b8000122f8f400032d10b0000426b43a000cf507040006cdc719800009a65300001929098000025d107000064c08a4000098d45c000193462c0002b5596a000012c41a400009628d00002daf81c000024f9038000642b2240005ba9dc00004232a4a00091d05040004e1c98740061f6d03800004e52560000c8f92b000012f5258000324f5ce00056e4e280000255f24000065832c80005b0f07c0004265656000027802b800065a52f800009cf4e6000196c65800087b8e0e80048e832f4000091583200004ef41c0000cb601d8000b62d808000ad3fc02000049a6060000c927118000b680908001512,
0x43a0013821820000025700a80001345950000320cc400002de14350002117310000012eb8a8000ffc7d7000004aa8970000cb212f000012230fc0003216cfa00004daef20000c89b2e00015b9f8f4000095512e000196b43a000a67900e80058489b94000095c5b000004dd6540000ca35278000b6ba0f4000096648e000193b02a0003ff1f15000012e1838000325512e0002de429b0000245b4d8000124d9700005bcfc5400004aa8970000cb5a1d0004e1c70740029945810005b4362050000255972800012be0dc000099905a000192d46800016d95250001ad8fbc800009ca434000196c63e000024971e800065a786c0005bcac34000426fc750003ff2,
0x180000129d898000845646e00004b14280000c9dc070000b7323c800009d9a2c00056aea0200002537048000647b248000097c86000019276260002b57c2500058486820002ebe543a0025735e23000026855b0000645a10c000093540e00004d0ab60000c939128001085c8040000908844000191d40700016cc1138001089e810000091004e0000488a0100016d3e048002506907c00009cd072000193dd12000026915c0001087d18c002ebe5c3a0018a2144a000026a837800064701800005b5516c00004e1e970002b4b42e0000120397800032b69e80002dbe8b8000210d20380001293970000094e4120002d9ae2100002469010000647b98c00247e5,
0x8e0001932a4a00073110040003ebc48740021e6d03e00004dcf120000c81b0d000012be02c00032688580002dda08600021021318000131901800009d2d040001946a110002103c288000125f09c00032608580002dddaeb000210451f00048fc4874002704383e00004dcf120000c81b05800013541f80003214c78000048ac1f00021021010000127998c00032304860002d87827000026ed75800064228f8001cc41010000faf248e0012b9b50680201b3039c00009c9d0c00004e0c530000c8c0218000b61e0f800084cacac00004f00570000cb4a73800013b19600015146010000bd71c71000027235b00006540a5c0005b5444600004982050000c8f6,
0x10000135a42400032de62600004dd2890000cb80398002f485820001a3e603a001c7b5e22000024c13e000064d19980005bc885a00004b92280000cb2916800012b48b400009724500002decc0e0000258706000064b19980005bdf8ac000e672c1d0007d50c330000134ca60000324b4a800004af82b0000c8ea038000b67089c000842796400056a60600004a0b9548000126588c000323ccc60002d97f120000245254800013732240005b3e95200004996230000c8ac318000b680908002c24501000175f208e0014a5b123800012d18b000032521c000004d632a0000c95972800012f886800009d687400019632fb00016eeb7000015abe0b000009554,
0xe0002db86280002120718000013079a800009860200002dac82800021268168002a35e2080061fd9d2200004920040000c85f010000b62327800009719220001926c0900016c911f8001fe5e98400128bf5a0000a881e6c0000266b258000646f4340005b2400800042066010002b46613800012559100003260a120002d866010002108e1f00015a34008001a3061ca00004948610000c89d2e0000b7552d800009ac576001f0ed4f2005dae5f1600001377c240003208cb4000048285a000024332f0000b62f0b000009ad212000190d6cd000026ca8c0000644e9700017a43410000d1f2c34000025e9178000644807c0005bcd4020000492e3d0000cb5f2,
0x64f283c0005b85420000424f430000359c8140001ff120ac000096b81a000192da2b000025ad27000012b1828000326b81a000422dc300000275d1d800064d18b00005bc5228000422ec9c00068dc61400039912a0800314b61a40030fe5a130000260e40800012b8140000099ac260001932e0c00016d820580015b0a840000ff7205000094536130000260e06000012b803000009608160002dc2a100002b5c3140001ad4e8c80024789c5c00004c1c65000025f5078000650a8400008470c5000056d3851000027148f800013911580005b59050000425f0320005ea2935000013768d80003270c500002dc122d000212ba26800012f89c0000099cc5,
0x56c0e0d0000278a3b80001285020000326c41a0002df321d0002b7481b8001acc28a0000ff825a200004ecc370000ca6b098000b70a93c000847dc2600004c30670000256814000065b30dc0005b7881e0004242a100002b67a1800034713bc000009851e000004c364f00016de133800013b30dc000325989400004b0a280002126b0980015b0a93c000d67d49a000bd4522d00154af754800013b7070000324f1ce0002de28c8000027932c000065b70700005bc88ac0007fb0ac4000024520f8000649b2c00005ba8a3e00004df0320000ca25798000b791158000844ad6000056d589c00054586168000136d21c0003270d7800004c3089000025a333,
0x139295c00032dac3200004e50370000cb6d1c00015badb5000009629d800004b460c00016f7d3980043cd68340024746010001f0f260b000025c91d800012ed0380005b5444c00004ab210000025c91d800012ed0380005b5d44c00004af84a0005450d040002f4d7c0c00009b35fe00019026a9000024e58a8000136c21c000323b00e000420bc43000024c221800012719100005b2640e00004a46090000c9d7668000b64e970001f5430100010f3620d000f879a648024452e9a800009be8660001956c1500016e152780010967290000ad66d520006b148f7000024b67b8000125eca800151b64ce00004bd067000025f1278000b6c30a000084d2904,
0x4b360c0000c9013700001372aa4000324084e000fab5c0d00087b9706800013cc8740057b43c4200004beeb80000c948240000121090c00009add020002daf6230000250203800064cabe80000914a30000048d00200016d9b2500034686820001cce31ee00004d34bb0000cb21710000134d2ec00032ce4c2000048bc610000249d2e0000b79f94000009a24680001925083000024e2030000649d104000add5c74000faa0e0800087b9004000013c90740045c6dcb200004a4e060000253a048000b66092400009309b200004d3ad40000c8e1248000127189c001286b81a000a8a2c9b000024561f8000659eae80000904e2a00004d62bb00016f422e0,
0x15b3c0bc002c24341000175b5e23000025e74d000065471e80005b5512c00004bee970002b4c1318000126c9e0000093b00e0001919e6300016d3f2180015a618f4000090687a0000493c3e00016ce1010000120c0080000926cb80002da0627000a650c04000584d8834005f6e6d960081b4b60a000024bf1c800012f52580005bc9c0000004c267f00002582058000650d84000084cac5000004cca2d0000ca326c8000135fb0000084d286000004af80b0000c9c8240000b74194c0008408090000048423e00035b632c000584da834002ebe285c00004c36100000c9ee5c0000b65f89400009544140001933c2c00016c21110001094b428000ad3888c0,
0x190431c000026d1430000641e0f4000096807a00004de4ed00016c451f00039887020001f56d41a001f0f16f200002625318000120dc84000328a5dc00004e22d90000ca32548000129108c00032dc5ea0002dc6a11000545ae068002f48713c000095d49400019516fb00016f3540800012228f800032d110c000048423e0000cb6170800012198fc0003201a4800004bd22f0000c88d0f80015bbc9cc001f56b41a0010f2208e000f87982c80001393064000327b4f400004ae83e000024e121800064be128000847c50200004e84730000c85472000012a81e800009564940002d9221f00035a1525000012a792400032cb23200004a7eb20000cb4b2c80,
0x127c01c0005b65452000049d2070000c99b250003988e820001f56dc6200004c2c1f0000272f3f0000650d8400008408cb4000048285a000024332f0000b62f10800009ad212000190d71c000026ca8c0000644e970001cc45010000fab7c0d0010cf8c56803f7f2c15c00009c890e00004efc5600016e2526800012f3840000097a05c0002dc52330000276c11800013b68e00005b8ca5400004c6a1100068dae06800399c9238001f545cd000004b462c0000c9484c00001348a5c00032564c000004e32fb0000c97c17000012648b800009498460002db2a4a0005e91004000346da1d0000095a4b4000049323f0000c982058001080db8c00009b450c00,
0xfaa261d0000251404000866dfad000009370c000019168d0000027280c800013969d80005b178d600004cd06b00002670098000b64e884000ff2ec54000048202a00002494100000b6690e400009d543600019656d400016cda318004e1cc87400299410c60000498ea20000c83723800012180040003208cb80002d8b91200035a9d6c80001251b64000093a4c60002dd7876000026f519000064c411c000095205200019314280002b72b69000013a186800032c80fa00004e46190000cb741c8000b79f0e8000d6d29a80019ef141d000d991404000c90e02e00000932970000049d22300016d487280001256ca800009a2e500002daf623000024f201000,
0x85d8040000917442000191203e00016c11708000120a178000ad3684000004936040000c80b1c8000122a07c000844b886001387361d000a651c1280001251814000324b8c40002daa21000002602078000651a93c0005b564ec00004e6a1a0000cb668b0000b6ba9a40000982020000192f84a0007339a0e8003ea8ea40004d76bc7600004b2e3b000025da230000b65fafc00009368c600019184690000257c328000645d98c0005b38cf800004846220000c90113800347cd074001cc41136000048c8810000246b110000b60498c00009b00c600004dbf1200016c1b318000136fc48000320f072000049e434000024f4120000b6480f8001cce2c3a000,
0xddcc34000210ad120001ac480f800314e243a0019eb6e0d000d99204c000013a916000032ca41c00004b460c0000cb662b00015b920c8000098217600004d3a320000ca6a16800109a30e000009c65e000004e6c7400016f478e0000135e20800032d803600004e44f0000027193a000065a115800084da0ae00175f2c1d000c51ad118000125a2e0000325200c00004946230000c8f4228000b71a93c000845654800004bd0690000267a258000651a93c000845f03600004c4a2d0000c97a058000b6e48380008456c1c00004ac62c0003599525000533c4874002c26d81a0030fa42ee000026f8590000645481c000093300c000192680600002536210001,
0xa7f0e800009b35fe00019028be000024331f8001088109c00270e283a0014ca2e08001401c07000001372b6c000325440a000049b4260000c95908000012e4930000097681c0002daea10000026683480006567c380005b5f094000d1b5e0d0007311f658003ebcd324013bc958f800004ddf090000c8232d0000120a168000090ccbc0002d8bc7c000026b48480006435b3400009b2a300001913a5c0005eb960e800346df240001cc419c20000486e010000c898020000b633c680000927008000190d622000358092b800012cd8ac000325902000004b14280000c97e0580015a0dc7000009aae240001907839000024ab0e0000138e0e800032cd4720002,
0x9ea39000024090f80006498090000842e44e00004880010000c81b5c0000122f978000843484800004986610000c8fa31800533cc074002c24189000004d32d4000026d5770000b60499000009bbe120001901664000024db2f8000642a10c000094e8120001912009000027074a0000644887c001cc45c10000faf188d001401be14000012babd4000095ec160002dd3a63000024148b8000122f9780005baf03e00004ef2730000cb2b31000012cabe0000322840c00004976430002134a6a0003ebc58740021e4582200004e96110000275c41800013b186c0008437802000048283f0000c8e2110000122a0080003206000000048a8020000c89b1e00015,
0xa892800032aa0ae00004e567e000027440d0000b78c86400009d84e60001966cfb0005eb980e800346d6af40000962850000192f84a00016d5e3a8000133e1a80003258e12000048a9180000245b010000b6d0a940000917d8e000196cc1f0000252f12000065bc070000ad68c580010f7161d00091db40e800012db0340045c4852e00004cdc2e0000c933128000b6650a00000960858000191d223000359487280001256ca800009a2e500002daf623000024f203800064ca8a4000093a40e000190cb090000246801000108cd9280027047c100014cf181d000b09b706000012a90a40000955c140002dae6640000258614000064ba8a8000d62d04e00004,
0xf5240000ca33088000b733b5c000096450a00004e487b0000c9df3300010914844000ad9bc26000a8bf6850000255773000012cb9980005b89822000424e0130002b5fd46800012e719800032d78cc00004ec6c0000212310880015b0132c000094615800004b6acc00016de207800109218c40017a99098001f0c3810000025f435000012fb9b40005b030cc00004cf86a0000cb1a6f8001ac7a29400009d79cc000190ac24000024cf208000644807c000ad540940006b1f8a90003fea76700001333134000322f48a0002dae86a000025f726800065c5b2c0005b2d88a000422f89f0004a2eb700006cd1a93c00eee9506400004d98350000ca8b27800012,
0xa02000270e411c002a93800d0045fa517a0000136bb2c00009d95a40002dcce130002121a1800015b21a4400009aea5600004b0a280000cb484100010920844000ad824200006b4f86a000731e724800012b992800032af0640002de58d5000211851e0000139c15400032d99a40007fc34100004a2667b800013b53c800032818200002dcfe4d00073243950000136b8c800032725aa0002dc4c11000212231880015b3e1a8002c27a0cc00004dae320000c9c8798000b713044000849c02600056c42ce000026d919000064e43cc0005b81820000424e0130002b64182800012e48a000032d29e60002dc0c100002126f1700015b218c4002707e98000004e,
0x47a000025d532800065351ac0005b86c8a000049ee260000ca3b348001ac61428000097ec620001944e4b0000263b088001086f1a4000098dc22000191c6760000245d01000064118880005b3f84e0013822e08000a678e47000a00dfb5c000093dc0e000195caf700016cc3610000129c094000322ec860002d9bd2a0000245e2e00006493be0000092900a000191b40600016d38048001ac7f24400009810d60001913a5c00016d03138004e1cb07400299430c600004d14980000c94571000012a7828000842fc0400004860010000c8fa038000b69288c000094b812000569c4d70000263e6b800013683ac0005b404c000004972420000c9021380048e8,
0xbdc00032a9dc00002db2a4a0005eb930e8003468eb2c001cc6d10400004af40b0000cb2c2b800013a58dc0008461ce800004d70320000ca63168000b7958e000009cd43400019694d40003598a3c0000126189c0003248c7000004dfc92000211917280001353b8000032654180014cf2c1d000b090f81000013940b400009cb46e0002db0ed40000258a93800013428cc00032490460002de9c38000211917280001353b800003265418000d1a280800073393568009aeddae0000094dc4a000191b44300016cbf79000013694280003230c5a00004b14c7000024da030000649b8240005b6441800056a02f7000026f7790000648189c001f5e603a0010f21,
0x690000257c05800064a69a00005b824da000420783b0000267c09800064f78bc0005bcd472000425ccdc0002b4901f00053286820002c2e543a002a937e5c0000276a6b800013b90700005b1498400004d06280000272b6a00006562be400084158c0000049ea1a0000276a0e000065a735c0005bb9912000e622a080007d79036800013320b400032cb54a00004c7c3c0000263f258000b7a093c00009c90320001966857000027400d000109b535000009cd0340001968cf0000027360d000065a395c000addf0ec00123a16080009c3970e80095ce0034015a89401800004ee6f70000c948728000130a93c00032565ca00004be24f0000c97c9500001389,
0xc4000091086c00004c7c310000c8687680010861108000097c48400004c2a4f00016cdc188000131b8440003238cc0000e622a080007d7935c000012cd11c00032a59da0002de8e5f000026fe8e800065af8cc00009d447000019322070000245b2e800012320080005b648180006b6d0020000242101000012228f80005be00ae00123a20080009c3950e8009aeddc7000009e00ae000190840100002555238000657b1480005bd600200004ebe570002b4684300001310bb000032a59e000004c5256000027802b800065a520800084b49da0010f2300800091f8e05800013112040003219102000048d6220002100932800012a69a0000328a4da0002d836,
0x90000cb2e0c8000139795400084df8ac0010f2180800091dc006800af7cdb2c0134193c1000004f1c08000027930e8000b6da15000009c2e300001907222000024096680001219004000322407c000420beed0000271f43800013c015c0005bae4bc00004c306d0000ca272b800013a520800084b6a380010f2400800091f8e6a000012b4968000092647e000193040b0002101b668000121c00400032264b80002d8a61a00002569058000650c2f40005b1583e0007f8422200002643430000656d4700005b0f21800004bf63d000025a016000065010c4000841147c00175a3808000c539204000013c9874005cd6d41000004f1c4200002615278000645e0,
0x4001286f81a000a8a1ca9000024cb030000648089c0005b4ed7c000049983c0000243c008000644b8100005b3780c00056a7809000544b415000012be4100000977c560002d9722a000026af7f800064691a000009031fc000191f463000a65bd0680058487a380045ce600000004c32100000c9756a000012bd02c00084cb13a00004e940a0000257505800064cd0300005bc6872000426cc3700035b40500000132084400032d2c6e00004c4b0a00002641008000132184400084d74e80014ca1e08000b09bb04000012df99800009dc48600004ea21b0000cb2c0d0000b7ba870000adc885000004d78d40000cb296a000012b50a000032d983600004e221,
0x262741000064188c800009b320600042158d40000242113800012228f80005b2eda8000048423e0000c8da110000120308800009178040001911a1f000210f33180043cde83400247e4c3a0025722e720000258614000064c18380000968c5800042290e50000261527800064acb94000097c49e000192f8620000248d0f8000647981c0005ba9dc00004232a4a0007d7930e80043cdb1a000009590b400004b040b00016c1b768000121c004000321583e0002d8423d000026da8e0000641e05800009bc9da0001908a3e00068f920e800398db8340043347de400004c4a740000272b39800013b40dc0005b89dc000004c764c000024bf3e0000652184,
0x151e4c3a001c7a30ac000025b5950000130a93c000325653e00004e721a0000c96995000012f893c000325f1a000004cf8130000c9c9328002a2908200017ae401000004f2406000024ec03800064298f00005b4e9d600004e02af0002b739520000121c0040003208618000048d05d000213573c8000127e098000327d0d400004be24f0000ca1a7380015baf1e4000093704c000193e9120000261a73800109bd954002eb478100018a7261d001401b86600258d2745800009895a000004becf20000267f268000b7138a8000095201400019640b400016cbb130001091dc3c000094e812000191e66300016cc13e00010921844001f56f81a0010f72519,
0xc95143800012e40a000032a688400004d6abb00021172210000135aa70000326183400004c24460000261a080000b6c50a0000d65d4540014cb7c0d000b0b9706800013ccca8000095f08e00004b2a4a00016d4f2a8000127f18800032d4df00002daa2ff0000242d890000124a0800005b5c8ba000049bc5d000024fe310000b6ba8a8001f56ec1a0010f7341d001549100f80001373c480003206c6200004da0eb0000c8531e0000122b07c000840862c00004c4a3d00002667268000b61e0c400009bb5d60001908a3e000731be068003ebc93a800009359400001908a5d00016f39750000129d10400032d5dce00004ebce70000277b2a800250de834,
0x953c3200004ebe570000cb786e8000b6bb8800000918880000192f00b000359516d000012b93c000009b246a000196407a00016c96000000124c880000ad5d4540010f22c0800091f8946800af72d048021076f81a07b2d8de3800002763510000656314400009a5ca4000195c6330002b69d288000134b94800032b8c660002dd786d000025883b0000137ab480003262850000426569800002712330000139186400032dc87000042694d4000a65c006800585cc86800009d98ee00019012e80000241b740000121e04c000094e95e000191203e0003fdbf06800251cd07400433435f200004e1e87000026f56800006592a5c0008453c0a000049f92a0,
0x240b11000012098f000009074000004243e2200002410000000642a0880000904000000191223f0002b6231e0000121c0f0000090f8020002dc7e31000b0919040005d7c4970000093e4b800004a7a6100016e03110000120588800009048780000483a000002121f2e0000125c3c800009a016c0002dc46d70000245a61000012178f400032268780004247e3100091d08040004e1cb074005a495c4a000049789a0000c94f37000012e6838000326241800004b9428000211771000001231100000325e0160007faa282000025e117000065341a40005b8e088000049221f0000cae7890001acb9100000092f134000192ea2a000b0b970e8005d6823680,
0x98c4da000193f098000027341c80006545a68000ad53d9e00004b9a0e0000c98906000012e50a0000845dd86000048c2c40000c9c2070000b6c91a0000845e016000a8aa21f0000246a2d800064988940005b0d5ca000425203c000024961000006467080000094cc4a000425247a000545721380001205800000321024e00004816000000c8652e80015aba8a800485424100025772e130000263317000065402d80005b7f4b80000487c5c000024612d8000b7018880000930d800000488c860000ca993e000109108b800009a016c00019446310007d5080400043dcc074007159561000004cf2130000c8962e0000b67c970000094f4c200056c062200,
0x879190400048fc8b280027093a5400004b364a0000c80e10000012b9ca8000095ec940002d8b22f000027346f0000654592000009d103400019318d600016ea870000347cb074001cc430c0000049ea450000c8b926000013118c4000322fcde0000495a60000024ae228000b67d444000090383e0001907e2200016e031b0000121f8880003288c620006b20242000879140400048fc82380045c9489a00004eb43a0000c94f140000136db58000323708a0002daa20a000027262c0000655b4240005bd517c0000488e3f0000cb716d0001acb94240000902c0000019081270000240b0000006432974000ad5d4540014ca2c08000b0b8f550005d729a5c00,
0x5b1787800004a76af0000c89717800012fa0bc00009868600002d93a3d0007324d090003ea89020003e1e6156009b537a0f00002613368000645c8880000988c620001917e68000025ee34000013099b40005b3e84400004c062200002623188000b680908001a346c10000e67200800002797138000127d108000327f484000049ec5c0000253b308000b7019b4000092e626000049f44200016e21000000122000000009194440002dc463100073111040003ebcc074004339348400004a06270000c9fd19000012c58a0000329902000004c76110000ca670980015b010680000907400000192e5130000257805800109109a400009af5480001948631000,
0x13350f80001350bf800032de4720016121208000baf9504000013cb0740055295c4000004846000000c8592e8000b79c84c00009724ca0001968037000027711c000065ab90c0000977c90000196225800016f5d2a8003468d020001cc9387400004e8c730000274b3a0000b7a082400009360b40000488e010000c8db03000109a722c00009179b000004db2a700016f6d610000137129c00032df0aa000faa260800087a5309000867c88e000009c68aa00004e481900016d43308000127d18c000325180e00004972630000c992048000126c10c0003273c52000bd4a41200068d0a278000133313400032c90ae0002d8602f0000261a18000064ad3a8000,
0xbda8ec0005693a3d00091e59090004e1c411800009c88b000004e4a1900016d436b000012c28300003277c900002dae81a0000275b1d000064ba8a8000d65184e00004940230000cafb6b8000b66b98c00084649ea00004a5e090000c9cf148004e12904800299e382400004f1e1d0015ed1721800012e792000032c9dfc000049ae260000cb7d0e0000b7a62d40000950c8600004b9e4800016f6314000012ca8a800009660180002ded2750007311a040003ebc48a400009d5436000196841a00016f670d000013c095c000adc61ea00004e649f0000268b1a0000644887c0005b3b9c000004dcedc0002b73412800013572f4000325e4c000004d6e9d0002,
0x66709800108493d8000099a59e0006b5f6f700091f8a0e8004e08d82000b1695054000048262a00002499100000b65b8e000009a1134000191aa210000244045800012210040005b058020000482e400002b4db15800012c383000032734b400004ba064000210fb2280048fcc874002704105200004aa29a0000c9e4368000131b9a8000329c48a00004bba640000c96c6b0000b6c93580000973c5200056d0b29000024db2280006572bdc001cce283a000faa28080012ba5909003a5ede29000009abdca000190606b0000272d3b0000642f0ac000097082600004b940e00016d3a1e0000133dabc000ad25cd600004e5a8b00002452010000642396c0005,
0x7fc1800004ce0130000c9c4238000b62f42800009ae0a40001931e4700016c9d1e8001ff002e0000099bc26000194341000016e2b368000131e1a8000ad80d6c00004be8800000256b14000065321300008488c0200004bf24f0000ca4118800629cc8740033d425e200004c68110000ca6a358000b70d1a8000098ccda00056c00100000266402800012a199c000328d0220002dc341000021267098001ad018fc00009039d6000048200000016e231e8000121b0f4000090f8020002dc8231000b0b8b0e8005d68c84c0000990462000193c8960000261a08000065000b40000990462000424e2c7000024d7890000656f3c80000988c20000194c89400002,
0x32418000136fbe400032349080004268e3d000024351e800012200040005bd7c1c00004ad6280000c99061800012c903000084da09800004dd4a60000cb28530000138a95800032cb4ec00056f0057000a651104000585ca87400529941c400004d92840000c8b708800013a586c000320d84e0000488c01000210d53c0000126089c000323a56c00004962630000c9030380015a6d8ac0000961c180001939a5a000025d0320001087d91400270428100014cf32c8000b0a53260000125c2d8000328017600004c34100000ca2b368000131e1a80008480cb800004970b60000ca23008000122e804000092707a0002dc82310007339b0e8003ea840f400009,
0xd4aa00175c9a12000c5112040009afcdab00136a6ec6200004d64eb0000c8420380001261c300003217886000049bc270000cab6408000b70089c00009b4c6c00019444eb00002642188001fe338c40000930e18000190d10c00002446008000640bc4400009144780001906a400002b49d1e8005d68902000314e643400004c26bd0000caac578000124eb4000032c24aa00004ed4760000cb423b0000139795400032df626000a8a22080005eb9a0e8009af273c800009ca44000004e781a00016c1d178000133204c00032248b60002d8c428000026642b800013a206800032d99a40004253ee0000025486d8000656e4a8001f5464100010f71c3d000024,
0x432800012fc094000093040a000195169a0002114f080000131d93c000325a45c00004b1e470000c9790580015aa881c00009ba9ba00019160e7000024f17f000065469e8000ad5c8b600004d7c540000c857200000b6fc13c00009a2d3400056aea2a000c52550900067a84820005cde688400004be6b60000c8c1710000127d18c0003230d0600004dfcd90000c8e12e000012f9ad80003240c4e000a8ca4120005e90a358000134d270000327ac3e00004bdc2f0002132f8f0000135227400032d009000004a7c430000cb640e0000b79a86800084c450600004c82110000cb291b8000b7b88e000128d745000004aea0b0000cb2c0d0000b79115800084d,
0x57000004bea0f0000c8fa318001ac618f400009c2ca40001957a4e0000274b5f800108ff170000091a8440001943c6900002623188001094b3b4001513864c00004a8a990000c8a71d000012b91a0000322e4c600056a0627000ee25a090007c2898c800009d905a00004ecc3700016d6926000012fd13c000325b09400004b9c290000c9e8188000126181400032c70740002dc6a2e000359722a8000138c160000325e4160010f4aa1200091d1a47800ce3c5994000092f1340001929ef80000262541000064b48b80000963c8e000192f20b0002b5511280001216804000091503e00019128e100021172200000125e268000325d4540010f4b41200091d0,
0x260002f52a848001a347c100022e71440000024bd4d0000650a8bc0005b79480000049f8450000c9e8340000127b98c000328cd3e0000497a40000024fc228000b71a8b8001a397024000e621851000026ab5e800064b21440000998cac00004cc84c00016d771b800013bf0ec00032c588600004e30580002117869800012ff0c40003211e18000048d50b000211810580043d2a84800247478100022e716ac003a71ba7d800013520e000009d113a0002dad24f0000246295000064b6470000095c8de00004e8c690000274b3a0000b6bc82c0017a46810000d1f1eca000732503c0000138c9e400009c88320002d982b8000025f573800012fb83c0005b3c,
0xb0000422f098000026962d8000131613c00032190440002dc0431000212d2768001acc082c002c2e3c3a00175a3c90000c5250038000125e8140003238dee00004d189a0000c9392200015af2900000093f08a000193d068000024f73180006519a7c000092f480000049f84500016e35170003ebc40740021e4301000123cc289000024ec038000649a08c000094d84a0004215888000024a5300000126d9140005b8bd1000004d80f90002b4f3200000122d43800009ded4a0002dd42ec000025775e80006573bf80024795c240013823afe0000259234000064fa38800009aad7a0001940ac7000025467f000012c91a00005b8686e00004b12280000ca64,
0x78000120589c000094fc12000191221f000210f522800629c88740033d41010001b34c01d0000250a04000065309a0000093e8c6000193dc40000024fc22800064f88e400009d99ba00004efa1c00016c583c0000138b8e4000321643e0006b4267d000026bd940000650a8bc001f5978240010f21422000025a316000065001b800009b5616000194060400002410000000642a0880000904000000191223f0002b6231e8000121f004000329ec260002dbca2e000212411880043d2b848002474701000257716ac002da1b9200000127e114000327c49800004bf24f0000ca3f3600015ab2374000097b8da000192ee290000256305000065889cc00009d4c,
0x800004b24680000c9f434000012a18a40003262c500002dce01f000024a93c8000653b84c000d68163800004a8cb800002592340000b70d0dc000096246400004b162800016e642600048f2e84800270421900014cf221d00603db786000012d18b0000327f46e00004ad2280000ca644f8000131504400032868980002dce81300035a020000001235c30000328844400004860010000c89a2d8000b76dbc40008490c6200123f221d0009c11c4800053328378000094f886000191a4630000253612800108569ac00009990d80001941e1f00002613178001085718c000097b8f20001917811000025ee178000640701c00009bb54a000190b2400002b4dc1,
0x80001233460000091a07a0002d87c4a000026bd52000064fc9a80005b11d4800004ad84a0000c861768000121c004000320383e0002d8d45b00073108040003eb2f848005cde3c2400004a082e000025f78e00006560088000095fc4400004b042c00016d011600001221088000324080e0006b5be3a000024d261000064f1308000097945c0004269c3a000027252b800065b6b5c00247970240013821275000027403a800013a28680005bc848400004bef1c0000cac050000013b106c00032da4380002de1cd8000212df6b8001ff9c8e000009d1c7000004ed03700016f3f340000131d30800032b7dae0002deae3a000a6652090005848e820005a4e423,
0x4af0400000257b058000b79e08000009018fc00019608fa00016f3d8b000013b415c00032d6c74001384b412000a651e14000013bd0e800009df4380002de8f130000271c898000139e0e80005bd7cac00004afe2c0000c948250000b6e50a000084da02e000048a2020000c903458000b6210f400084e00ae00123a22080009c25e48000aa5c4a28000097ddd0000190cee50000256c25000064340f4000ad0f878000049383d0000caf31b0000b70e8c4000845846200004b022c00035847038000129290c000322b48a0002dad84a000210421e80015a30b94000090b4020001901aa900002438008000640707c000ad1a8b6001b323c08000e3e530f,
0x5852d848002eb4248a000049666300002539308000b67c18c000092ccc200019278bd000025f4268000124eac40003299098000425683d000024238600006577c4c001cc47010000faca6ae0014a7910e802aacdb1f0000099e05e0001962c2f000027191c800108030f4000090f8e600004938040000c816100000b62396c000ad149de00004882220000c8fe2d0000137922c000841541200004cd02f00002669098000b64683c000095209400019308320000258b1400010933a44000099bc5e00004cf2130003fc920f80077088820003e197c2400205710820000256c14000065998680005bda438000426be02000024421e800065c015c000ffc7076,
0x7fbe31c000025e107800064a9b98000092647e000192040700016ccf31800108cc1a0000ff84d2c00004aeebd0000ca9220000012ad26800032b39ca00056c2a2f0010ce5e090008b8849280000960c1c00004b462c00016d43318000131d470000325180e00004a5e440000c8cf8e0000126b98c00084649ea00004a5e200000273c1d000064570140005b4e01200056b9e2900091e52090004e08f82000715e399200004f1e4f000026308e000013378b80005b7ba4e000048167e0000cab00f8000120e27c00032b39ca00056be31c000025e107800064a9908000094080e0001919e6300016d98340001ad09b70000091524e000049221f00016e15178,
0x12d1a2c0003217862000049241f0000c83d1b000012c00b0000328c4220002dc04310002103e008001fe344a800009aaa200001913a3d00087a590900048e8f820004d7e20840000499e630000c977210000126798c00032660d000056bdc9f000025fa27800065070e8000090d5080001960e5000016e27180000124eac4000329a16200004cd44e0003fe0f890000131b1ac000099e4960002dc261f00002499180000124e8100005b9d05e0019ecbc12000d99120400071fc4828000092e80a000192044400016ccf31800108bb9c80000933cc600019330680003fdee93800012059f800032ac040000049241f0000c98b250000b60e27c00084b39ca0,
0x193346800016de53e800013351ac00032844e600004e08fa0000ca131780015af418c00009554c600004b346800016e3393800012ad004000090713e000195269a00021235170004e12e048002994487600004bbe660000c94625000012c0a9c0000968c580002daaadb0000262e33000013411e0000329b45c000423242c000026003480001333ac400032a3d2e000423346800087a5a0900048e8e02000552e2d58005b4368020000241c2d0000644907c0005b4084e000420843c000024171e0000121a9000005b1784e0000487a89000026e3938000641f004000841a25400004d55100000c89d1e80043d2f848002474491600004c04310000c8422d80,
0xb65f9180000961c04000049243f0000c9a2060001087d3ac00009a64f8000192024200073260090003ea8a23c004d7e411c00da1b661d0000251c48000065280f00000933a040001912c3a0000274b410000644b8f4000ad0f85800004d6d090000c8470f80001353c9c000321845800004b18a90000c80d548000120707c000841a8b60010f2120800091f8f470004e1300280000973c52000193346800016de525000012c792800009648520002dbd069000025f914000012ce128000327a41e0002dcf24b0002120c278001ad19c9c00009568b8000048389f0000ca934d0001091a8b80029944810001617108d000bae610900001285124000095b09400,
0x49b9280000ca935b000109010f4000090d87a0000487a0100016e41110000122d3ac00009268b60002dc863100087b990e80048e8fa40004ae950b000004870a10000cac95d000012b90a800032b390800056e3f150000272924000012d119000032d1034000426425c000024bd5b0000659f9cc000091748e000049383d00016f5a1d00048e8b02000270985580014cf1cf2000026d6438000137805c0005bdb06e00004ee6380002b71f3a800013a286800032c84b8000049705c000024bd5b0000b79f8ac0000967c18000193884700016c5d238000124e0f4000add6874001384c212000a6513300000127a914000322e4c600004dbed70000cb5390000,
0x125b91400032358860000496e43000024d5228000b69d0e4000097b9fc00019540410000262f6b80006492c7800009775640001924e090002b700870003ebcb0740021e980b8000049ee070000c8b6128000b69290c0008438cb800004e46b60000c939220001fef2b6000009bf9b20001945cfe0000262f7f0000127b98c000328cc4600004a72270000253f048000b7368b800270e543a0014ccc2120026950c1c8000124924c00032bf9b20002de9c730000272c3a000065af08c000093cc18000049f80700016f6d08800013000c40003211cd4000049245b0002137b2a8003ebcd8740021e4782600004c507800002633088000b7000b800009a0146000,
0x4c58820000cb2c34800013b00ec00032c5c7000004e30390002132d4e0000129e98400032d18360002def61c000213137c000013b607000032d30360002de48190004a334308000124c97000032d061400004ac2480000cb450d0005d7cb87400314984240026ba14ce000027193a000064bc9200005bd45b20004260c48000027638f8001ac6081c00009b7812000049ee070000cafb7b800108619cc00009bf9b2000191c288000026fb7b8000648189c00247e6c3a001384b6780000263026000013378b80005b7b83e000048209b0000ca13528000122c87c00032c5dc000004e30de000212a16b8000120826c00032b9dfc000e67341d0007d65d218000,
0x702bf80000953cd000019434d6000026d969800065321300017a95424000d1a3e080011739a340000127d18c000327b880000049f8450000c9f10d0000138c0e400032c083800004e2a390000cb041a00015a2c06800009df4380001962e3900016c590f8002a309900000092f480000049f84500016e15178005332f048002c24284400004b462c0000ca005a8000136ac2c0003280cb8000049705c000024bd5b0000b7118040000917402000049383d00016e41188003472b848001cc470100026bf36ac0049d1b2030000128109c000321091600004dd6a90000c85e13800013683ac000321a01200004cdaaf0000c89d1e8002a3cc8740017a97c500000,
0xe2257000027532c0000b7be9580021ee3c3a00123a2e0800140260398000126f89c00032151bc00004dce89000210ae110000122d008000324b8480002d9fe460000261a26000064f603c0005b4b01200042194060002b501210002a25e8bc0000902d4c000049be060000c8a3028000b69e824000842443e0006b1eaa6000024bf210000647e1140036644c10001c7f22ab000ee261300000127c01c000322b0720000480c390000240e028000126a91400032a2c680002de64390002108d0f8001fe79b8000009c603e00004ef23900016ea1548000127c01c00032b9dfc00123cae120009c11d7f000012b91a0000327d09e00004c02f000002642188000b,
0xcc1a00033da445400004b00820000258b06000064ec0a80005b6049000056aa60c000026e44500001372a200005b3b8c6000423ca38000026ff490000647318c0005b7b8da000942ee2d000025ca330000651a8b80005b9799400004cbe120002b4a3318001ad07c48000ff660d00019ed991c003d01ad5a800012ef92000032c443200004ea658000213406c0000136630800032d383000004bbe480000cb670e0000b79e8e800084c44b000056eba2e000024a3170000126508c0005bdb4aa00123f221d0009c1140e0000136cb6000009bdda60002de520b0000275c1d0000658882c00009c8032000196a6580002b7426c0000137bb4c00032d98ae00004,
0x180c0002115b78000013a3bcc0003262c180002dab80a0004a1de3280043cb91a0004ae7dc7000004e98820000cb1f2b8000b77b34c0008419dcc0000483a000000c88c0f8000b6194880000924808000190300000016c34008001fe3444800009b78e20001957c8200016f682b8001094b148000ad2582e000048a21f0000c846008000b75f20800084a58a400056ece57000358971e80071f1d1f400009c4c3400004f2c1d0000cb150c800108c6030000ad5802e00004dea320000c98b060000b6b08280015176054000bd2ee28000026bd0b0000657fa480005b84cda0004218a4e000025ca330000652f3280000997c240004241e6d0002b4ca318002f4,
0x6ac80017ac059e002804c829000025a0538000651e13c0005b784bc00004c22100000ca3c088000b72717800009844200001946e1100016e53358001ff00134001a3ae4dc00004b9a49000025a053800064e783800084b706400056aca0b000025cd2880001380abc0003273c1c0004253e320002b58614000347a3a080038f9a1220098c13a040285e46e78800012e483800032670560002dac219000024a64c0000138aa580005b58c14000423bc090000250a040000645b16c0000919d4e000195267a0002b562050001acef838001a3630ce00123adef8000024c51700001292b64000323c4c60002dd80c20002b55f58800012338c800009bcd4e0002db,
0x63c00016efe0c0001093a84c000ad4cd6400004a68c00000266b26000013288480003280dc800004c464e000213556000015b7f060000d69cc260009426d24000026c738000013aab000005b9cc260004224ac00000266b09800064972c8000ffc2528001b3392100000264f1700006542b1000009b8c6600042572320002b76a1b8001acb594800009af63600004bfc6b00002660268000b74f8c800084d2d040006b310280007d5d17a000012d70a0000096f81a0002da5a09000211d790800012c40a0000324b0120002dbb00e0004a2fa90800012c40a0000327601c0002da48d5000027890e800064da99c000096e0a600004b7c0d0002b538048001ace,
0x284000093690a0001957ad60004a016000002a22b0080017a10002007a01382d0000272c0b0000122000400032d61420002dcf04e000211e1660000130d040000329e0260002dc9c6b00021200268002a3150b40017acb42600004c6e300000ca58260000b7469a400009960980001952a7100035a0b168001ffa58dc002ebb68ca00004d1ee3000025ba328000654b148000848985a00056e5852000025e126000013001340005b8245a0004268c2d0000274b1b8003476e04c000098dc60000193c213000026371800006500134000adae4640006b41435000025f233000012fc8c00005b8985a0004253c7d00068f6a43800d34e19740000901cba000048a,
0xe10000277b5280006491b0000009ded4a000194da1d0000273d91000064e8af00000970c1c000194e0920002b76d888004e0358080029901c0e00004a3cb9000025bb15000012b2074000095b4160002db7c68000025f4368000655c95400009d2d04000424c0900005e864010003460603400009685160001923c8b000025bb268000132784c00009840200001944c4d00016e530900015adf0ac0000986900000192d6d600016eb906800012b827800032d2d040006b4c09000091c56010004e00f03800009c156400019246b2000027036780006536c44000ad14c040006b0460000202c35878000131e300000327453c00004bb00e0002118c6a80001315,
0x800009cb01a00004b1c0c0000c9653e8000b711a7800084d2c6e0006b5b8d600068c41008003980b80000314158bc00925936400000242d428000131521400009af5ac0002d8d6020002100e0700001382ac80003248ca000004e06cf0000ca6d8880015a2c808000d608c00000d185ca10000275e428000651521400009be90a00004e025000016ebd6b0001ac32008000ff0398600004b468b0000c91e45800012dda18000094089400004b20490000ca0277800108df034000095cd3e0001957a500000266d36000065a3a08000ad98120000fa83c0000087859200006cc198b800009e2c3a0001967b2200016dd15e000012e1838000329c1240006b1ca,
0x20005e8220b000013aaa8c000328a93600004b009d0000c8d84d800012c027400032d850a00056d7a820000272c4f000013a58dc0005bb71ac000d181c00000730691100071e18b4c000098a94200004f14370000278b0e8000b79cc44000848b1a600004d7ad5000026246a800013a32080005bb71ac000bd0d00200068c0d69800013a8284000328a93600004b009d0000c8d84d800012c027400032d850a00056d7acf0000277a5400006472aa000009db58c000425b8d600073066010003ea07000003e10cde600004acabb0000260677000012bc82c0003288d760002dd36f400035842008001fe0a8580000993c960001945485000024cf420000655ea,
0xc0003297d200007f86a010004a066090000126e904000324248200004c9eaa0000c912098000130293800009874200002dca61000002664258000133804c0005b9655c000d186801000730680100067a0613c00009b1c2c000196ae8400016cda428001091386c00009afc2c000191b48500016e2a278000131904400032d5d080002d9b485000212bd3b8000126701800032b142c0002dc78110002136b2a80015ba5a080029916404001610828400002627420000131521000009af50800004e96820002b457010001ac21004003e10502600004ba2b30000ca271b8000136c0c800032ac53e0002dc549f000026bd2a8000138896000032d2d04000a88b20,
0x277f0e000064c4030000d6bb52000004ddca50004a0e7620000136c240000093f54a000195b4c7000211906f0000129402400032bf8dc0002de6a75000027283a800013948dc0005bdc644001758b202000c50416100001264a1000009ac1e600004e787f00016d8261000013aa488000d615c040007f8840100117019678000138148000009c119a0002da466b000024f945000065af43c0005b9b57c00004d7ec0000026fa280000b79cc440017a10802000d18a65e0007301c6000001264b0000009d4d44000191c4c0000027549100015a1c804000d615c3e0007f83e00004da8994d8000128e330000096c9900001923e860000265b080000134fae,
0x32d1500000a88d0020005e8374f00001355a6c000325e42a00004c129e0000c9803f800013470d400032add3c00004d569b0000cb454e8002a2328080017a0e5dc00004af215000026094f000064c01c800009b5d4400004d82a5000026fa198000656505800084b70640006b56eee000027454e8003462f808001cc101dc00004af2d20000256a058000655b8540005bce57800042432bc0000274377000013a2a000012817004000a888401001a680d428000131521400009af50400004e589e0000274b1b8000b76e358000d6170040007f882c0000024c960000013aa4880005b0dc02000420cc220007300e048000125518c00032e04380002db0c61,
0x24402a800013641400003239438000049de070000caed528000b6919b800009d5580000195daa500016e6d40000013b086c00032b20a00002dedb1100073062010003ea03a0800009cb10800004e963700016d8c420000131521000009af5ac0006b03a000003fc530f80067a21004007e226004000048820100002466110000b603278000095e52200004aea0b0000cab60a8000b796068000848651400004e86ee000027454000025034008001510f584000049927f000027454e800064c121000009e54aa000196a92200035842008001fe301000029901d2a00004b86280000ca094f0000b6bcbc8000096711400019432bc000027432a800013b28dc,
0x324614e00004b5c280000259106000065c53200005babdfe0004236aa700002651660002a2310080017a01dfe00004a306d0000257115000065472e00005b369840004235cff000025b54200001315284000098b0220002d9b4c200021251660003460e800001cc14c3e001c788c0100355097790000130c840000328a9a600004eb4840000cabd6b00015a33808000d6038000007f86e3b000027370d0000650c8400005b8a9ca0000499ce9000026164d800065aba1000084af5ac000940c8020005440e4f00001313c9400009d5546000192f69f00016e2a08800012f34a4000325ed3e0002dd7ad60000274b410002a20f0000017a164800018a0721f0,
0xca634100001334164000098c822000194182d00016f4642000013a58dc000adbd522000e6046000007d4572000067a1bb38000097441c0001967a9e00016d79790000130cbc800009d0c0e00004ecc370000cb4540000250358080015101e2400004988c00000262e0e000013940dc00032d3a22000568c8020003580c6e0000129d370000099e582000049caa50000cb55600000b73d444000098c82600004e06700000c947330000b721b00000addedcc000d18ac020007301e5c800012861c8000098309e000191a42500016e9372800108890b40000986820000192d89f00016e595c800013c82380017a14c04000d18460000187c3d480000132ca380,
0x5b88d3c0004239210000025691400006532278000099a122000d18ac020007301c5e000012e1ba000009a58a40001944ca7000024e6638000655ca08000ad724fa00004aeabc0000ca64268000131a04400032ae5040002dcd0910007300c000003ea300840040a1017800004b869e000025c91c8000139d06800032848200002dcc89e00002668488001fe2c808001280650a00004c5485000026bd048000137f1b8000323be1600004a0207000212dc6b0001fe0700000128170420014c88c010037e09683000012ad8c0000097ee4400004eaa750000c99c830000b74a42c000d61ac040007f81a9f0000269b3e800065162080005b724d800004ad8f300,
0x9c4958800001376c3c0003248d0400004c80110000c9c9488000b73696000009d2c360001971457000027262c000065c8074000adce622000d18b20200073022420000131521000009af54e000049ca8a000024f1038000b76e358000d6038000007f8d222000c5037060000127f81c00032b710e0002db86480000255115000064bba9400009e24fc00004f1c1d00016d7a058001ad9ea78000ff7245000004c28100000ca6408000012ed254000329a122001238ac020009c01f5e000012e1b9000009724fa00004aeabc0000ca647200001334244000d6030000007f8ca22000ee03d060000127f81c00032b710e0002db860b000027293e800065130b400,
0x846046c00004c3a9b0000cb345e0001ff4dbd0001f5074000010f0822200091c5600000012230040003217cbc005c8928840000262a420000135eb580005b1ac040004201cd6000026ce420000659ca6c0005b47196000049c8410000cb016e0000b79ca6c0008496e4200004d02520000caf56e0000138286000084bb5d6000e60b2020007d423000005841bbc00000985820000194d4d500016cd166000012d92b8000323506e00004ad89f0000ca26410000b7673c00000985820000194d4d500016f5c4200039831008001f50302000004c4e110000c9e18100001387c6c000846310800004c5484000026bd6b0001fe2b0080012807400001b308001001,
0x24d44100001367354000098b104000196b8840003fc620100025020804003140302a00004c42bc0000c98c0a80001310af0000325a9aa0002dc54870000272803800012c30a000032cb06e0004245815000026941b0000655eb58001cc1ac04000fa81a8e0000260f5e8000655648800009b0d8200004c5a1c000026d80b8000647b2940005bd354000056da60b000025c907000065a21cc0005b6ed90000421a009000025c907000064bc1900005b478be000426b722000546fc510000125548400032bf8dc0018a04600000cf45720000af61c9fc00009cd178000192ca84000026bd42000013a5a080005b8190800004c58820000cb3d0d0000b706840000,
0x81a47e0017581cf3000025655d8000130302c0000988d7600019536f40002b456010001ac0e2100000989d5c00004c9e4b0000ca2a3e80001332244000325d53e0002dd7a840000274b41000250060000015118042001380849f000026a64e8000650b37000009a993a00019680a80000258d858000128001c00032b8186000426f6e600054439008002f411000001a31662400004988c00000262e0300001321b0000032d3a2200056818000003583d008001fe341740088624c0400004870ae000026172580006521a180005b4717200004a3cb9000025bb4e800013a0a6c000323850c0002dcb69000054467010002f41eb54000098b104000191a2820000,
0xd6338000013718cc00032d34ea0002db46660003fef70c00025098938000098b05a000192caa80000272d1b800064c30a0000ad58c6e00004aca280000c9a3330002517b060001514c812001614f8cf000f85cf60000013358d000009a446a0001957a21000024f7130000651e3000005bd2d040006b4ce130003fd354100001396080000095c93c0001969637000212660980015a9b024001f5be99e00123bbcb20030309142800013ad210000328a9a600004eb4840000cabd4580001277bf00000964418000196ecc3000212dc6b0002a22f8080017a1190800004c5484000026bd1a8000138e1dc0003263a0e00004b2e0c000212dc6b0001fe1c8040012,
0x8a5aa00004c5882000211c40700015a9cb40000d6bf96400242cf8cf0038848d4100001332a8800009d10b0000196968200016f070c0001093304c000d67686400004e14180000c9c4120000128c02000032e383a0002dcc2ac000211b285800012dd834000d6bd4300007fbaa0e0005ea7a8d80001218880000328b05a0002dd36520000243110000065160b40005bcb46e000425b0320004a3080c0002a2e2060000097541c000d1cf8cf001171256000001335bcc0000999826000193a6f30000266309800064eb250000adbe99e0007fa7e28000026291b800013aab00000328b104000425ec180002b535048001ad3d25c00009e283a0001967ee400016,
0x391080015ace198000d6c509600004c2921000024ac6f8000652c8bc00084568cc00056eeefc000732d04700001308960000092a0ac00004ed4590000c9de240000b7990e4000842ac480006b4b02f0004a2ec380002a2ada38000098452000004c3c4b0000cb331c8000b679090000849605e0006b518700003fd9e33000533af300004ae9c0b000004da86c000024d5310000655314c0005b5845e00004a24240000ca8a298000b6c0920000ffd8944000a8a48d60000257c05800065948a0000095d578000196cc370002b6f70c0001ac9c1ec00009d153a0001951420000026cd1a8000655314c000adbd8300006b272090007d5cd2e0000122f97800032,
0x104600004d06330000cabe2a0000b6c99280008405d3e0000486a40000358bd0780001310bb00003230e5200004d8d270000c8fc8500001368c240003240cc2000faa2c0800087b8946800a012c84801a767041a07d570da320000270c0c00006531a08000099943000004ccc130002b53e1e800012c43d000032c2c300002dcc6820000269e6a8000135e8c80005bc2430000424cc130004a13f5900043ce8a8800009d1d04000194d41300016f0c14000013a3a08000329a0260002de1a940003fd241a0000134894800032af5040002dccc1300021138410000133284c000324e4120007fdfcb200091dda0000001235808000320e02200004c0c6d0000c8,
0x6a0000139606800032e04ae0007fe3005000025f47f0000130d0dc0000972450000194184f00016e33368001ad8d10c000090e8860000493c3e00016f345a8000121f16c00032d05ec00004e9c550002137a1c80067a8482000366e5c9a00004d2eb60000c9e55b0000133784c0003288c5c00004b24290000ca411880015afa108000096148400004b864600016e1a1480001388b64000328ccda000faa100800087b980e800b9b2a48400009b246a000193aa2a00016c13150000124c880000ad2ddac00004d089a0000c8d5108000121688400009100020002d9b6a400002436030000121a804000321ac040002d934210002b4fb228004e1cb874002994,
0xc3e00004ce82f0003ff1a1a0000122c100000320e8fa00004d74d40000c89e1f00015b9a16c000097c96a000196f439000a67950e8005848637800009a0c1e00004e4c9800016cae10800012200040003236c7c0000482a400000cabe6b0000b6aca68000843d40c00004a4a3e0000252e048000b67d914001f5e403a0010f22623000026834c00006457184000093cc0c00004d06980000c92e120001085e08000009cfc74000192a3270000268c4d0001086e010000091a44e000048d60200016d3b010000120f888000323140c0002d986270002113f048002507a914002ebe383a0018a22c08002c5a53108000129f10c00032dac380002de5a1a0002136,
0x2b80001320934000325506e00004e721a0000c9692880001386b40000329f0260002db92b90000243242000012230040005bd7804000049245b0000cb7b1d8001acee1940021e4681000123f21050000272545800013869c4000322f8c20002d8c45c0002132d3a000013af1d400032daa0a00004f027600054512040002f5cb8740040a9385e00004cd0130000c9f25a8000b78c3f800009841e400004b86460000c992340000b70896c000098dcd4000194ec2f0003ff1a5c8000121d2e4000092787c0002de682f000025f25a800065bd0e400270e5c3a0014ca149a000025f25a8000658c07c000098382a00004d1c720000c8590f8000b7828d00008483,
0x5200004ae04c0000255205000064b902c000849a05a00056d346f0000271d8d000013921d00005b81c5a000425ea320005e98c23800013688d8000329a05a0002dad828000212d725000012a794800009750540002dcd02d0002116415800012b991c000095ec160002dc0e2d000211c3140002a36e21c0061fd252200004932040000c83e008000b632af00000998d22000192600900016c942e8001fe5d90c00128bfd64000a881049000025cb32000064813bc0005b26408000420b2020002b43f13800012581880003287dd60002d92604000210592000015a23804001a3069fc00004942430000c89f1f0000b75226000009a993a001f0e94d4005ef5c0,
0xc800065a686c0005bc90e80007fc4f1a000026f519000064c4b540005bc90e800042270ce0002b6a05080001219080000324c19c0002dd52ba0005462a140000135f208000329a13c00004af6840000264126800064a40280005b5c816000423b62b00035a6a168001fec20c000009948240001941a300000264d338000130003c0003294824000424242b0000277d1d800065208c40005bc76320004242cba00068e6316800398c4a1c00314af5e00030fe560e0000257027800012a39b80000972c1c000192b40a00021172058001ad350b4000ffa781c00004ae04f0000254737000012e58380003256814000422e40b00035a68168001ff4f8c800247614,
0x6008fcb7e47000026fc19800065598540005b5c8d0000425d4c70002b638610001ac50b64000092a9b20000497721000546bb27000012a31380000953cd00002dc542d0002136a4380015ab204800009e20b200004a2c080000ca53090000b7c7874000add946e0006b44e2d0003fd6c59800013a58dc0003272c1c0002dae4680002115a07000012bd9380000982c5a000196963700016d4705000108b902c000ad76c56000d1b0ad20000257705800064ea348000095bc16000193b6470002b54527000013a58dc00032810da00004c4e2d000211cb0700015ab91a0000d6548cc000e631828001692f955000013a686c000324ea0a0002de3b24000027792,
0x43dca82000009e583a002574aee00000269f4f80006404ba8000090ed5e00004920ea0000249f1f0001ac8d020000ff939c000004dcedc0000c8096100001264c7800009af50400019194060002103b308000125f98400009404c40002d9200600002526048000653a2bc0005b27c7c000faa260800087a53090006cdc89b0000092fcee00004a4a070000253c048000b6619b000009405ee00004d3ef20000c903138002512904800151429720000486a5d0000cb2f4e00001204c7800009a993a0002de80f20000262c74000013208440005bd763c00004e58590000cb4f0c800013950dc00032d507000056eea5500087a4d0900048e89020003e1e615,
0x426d48000002638258000640f1ac0000908cb80004270276000b0a59090005d7c40a4000095dc16000192a29a00016cc22800001362b0800032378d200004c70110000c8e312000012f703c00032900620002d84622000212947600015a7f09c001f5948240010f71c120000278f0e800af68ba4c00009badc000019012cf000027693a8000641d8380000949812000194f2af00016c90070000133784c00032d301c00004cde130000cb693a80015a4f8f8001f5468100010f712d90000269c4e8000658c10c000090ec860000493e3e00016f347d8000134e27400032cd4a200004d20350000c934440000127f01c000324f0be00056ef2390007d50904,
0x130d040000328fc620002dde48b0002102322800012c701c00009d990e000193240c00021062378000126009c0003287c620002dda3090002106b2e00048fc6074002704500c00004a74e200002605260000649e824000842dc2000004d5c7f0000c8342d0000b61189c00009b4612000190d65c000358bd200000121d88000009118020002da745c000024c2138000649e824000d63556c00004d08540000c8342d0000b611970000843f08a0019ea0c08000d9b9647800c3f2c848011556f09400004b1c10000025e507800065209340005bb814e00056e4a00000025753f0000130f840000325dc160004265a2b000025c214000064c73dc00009b814e,
0xd1f261d000e3e4e038000129582400032264400002d9c427000212ee7580015a10c7800009af65200004d9aa400016c3b420000126d818000322844e00004992060000c8bb2180015a2287c000099d15e0001913e3e0009c3920e80053289970000094d812000191fb09000026ee758001081086c00009c456400004e565800016c3b758000137942400032114ea00004bda7500002628350000b64f8f8001f5438100010f72a8f0014025327800013208c4000327960600004d4d210000c9f47f000012a7c0c00032c243400004ef4390000cb1c7100015b0d0c4000097e4d4000194666d0007311b040003ebc60740021e9504000004d9b270000c81d0d0,
0x121d0f80005b250400006b2e40b0000274057800013ae9540005b758540013823408000a664e228000127c9e0000093280c000191e84500016d3d3080015a60ad0000095684600004a88b80000ca8b3c8000b6f92d4000ad30c0200004834010000249e1f0000b670908000092b83800004eb4840000c8db228001088189c002c244c1000175ca6120017379456802162dd8c400009b3dd6000190423c0000240e1e0000122c9000005b0ec6200004d64eb0000c845578000137343c0003227c7c000bd2340800068f921a800012a58a800032264400002de7260000026b275800065abc3800009b2d08000196bc02000024922d800065bd9540017a464100,
0x1965e39000027652e000013b51d80005bd008e00004e3e570000cb5d578000130c138000091ac04000191343c00016e2f6b8001095926c000d6dd4aa0010f2280800091e59090008b9c6b50000096248a0000483b2a0000c98c86000013898e000032b01ae0002db1cc20000252411800065a735c0005b64818000bd4a41200068d1434000013099b400032a39c40002de72810000246b2e000065a0be800009164ba000190251b0000254b150000644c080000add5d16000048465c0000cb7c2a8003eb268480021e46d1e0020572655000027230c800064a61e400009844b800004a06610000ca1a36800108a7a0400009d00aa0001905a1f0000241a0000,
0x9afc90b000009889020001908afa000024592e8001099c9f400009d986e000191f86100016cab128000124a2bc000324c0c00006b680bb0000272c0d000065918640005bdb8fe00004e50370000cb711c0001adab9a4000092ac4a00004a606000016f5d2a800629270480033d47990001b3728ad008379ba1f8000139aacc00009d50b20002db12660000254405800012a30a40005b6306600004ea223000027541c0000b6c74840000964818000d1ca41200073396478003ea8788000009de472000196730b0000243e2d800064359700005bd0472000048243900002498100000b7aba2c0000908cb8000196f85500068d1b040003992a35c00009b3e1c00,
0x424343700002589140000653213000247954240013823e080017db8c5c80001221a0400009114440002d82645000026c62280001371c9c0005b0748a00004d8d270000c8621d000012670d40000933c4a0002d9325c0007325d090003ea862380021ee34f800004d9eeb0000c8211e000012070f000009164800002d8767c000026b27580006422abc00009b9a1e0001913e3e0005ea5e0900034682048000094746200004d9eeb0000c82185800012348080003203a52000048b2400002103b098000131384400032800620002dd64eb0002104418800013593ac00032114780000481c9f0000240f1e0000642c9000008427c7c0014cc9a12000b091f04000,
0x8f2bb8000009a7d3e0001901329000026ed878000641d8bc000099a42600019274af00016c90300000129b108000322f56a00004946a6000024b0028000646508c000843f1d40007f93e3e00091e4e090004e1c8aac00500481c0000048c0020000c88d020000b62247c00009268080001908a22000358133a8000131c0c00003281c1600004c582d0000ca220800015a0eca400009a9e4e000190c43a000024b00d8000138c8e400032ce4740002dd9435000210b1128001ac4c9700031495c240019ea3a07000024a5118000646798c0005b648d0000423e8460000257a85800012e38a000032608160004240ac70000254623000012ed99000032648d0000,
0x48aa020000c8211f0000b61e914000093a18a000190c12700035a9f7000001252bdc000093308a0002ddb858000026f819000065159a8000097945c000194582d0002b72d78000013a286800032c54fa00004e4c190000cb581d0000b7988e4000d6da9e40019ecbe12000d9b8816000012bb08000009cf4fe000192ee0b000210211e000012070f000009164800002d87660000026b27580006422ca400009b9a1e0001913e3e0007325e090003ebc4874005a44384800004e32390000caeb700000b60499800009da4ea00019076300000266a098000649d0e4000092acc0000194f2af0002b49033000013a619800009da4ea0002d93e3e00087b890e8004,
0x88109c00270e203a0014ca1e0800135e5f09800012f703c000329049a0002daa81a0000274a1b800064b484c000097241600004cc82c00002641088000653484c00084770ca000d1c9c1200073121568003ebc8aac012c66e52c000049f4420000c8ae590000139506400009cacb00002d87648000025c324000012e60380005b27c420007f97a2f0000240b178000124887c0005b3d47400004ee01c0000cb2d790000b67e1140027097c240014cf1ea6000024fc228000645f9000000916804000191ea0600002529120000647e114000ad308f800004842220000c8e3230000130d130000322f48a0002da02270007d65d0900043dc887400500418d40000,
0x17825000024c1218000646e09c000091a4040001903a9a0000243e200001087a91400299e4c3a001612084b000026cf75800064081ac00009a5de400004de70c00016c13258000127b904000320b41200004e04930000c894308000129e0240003226440000e621e080007d78946800a012f0b40000984dae00004c301000016e9f228000120743c000090f8800002ddb820000027572a8000659688000009ce44000004eae5500016f6a79000399c6874001f54287200004dcedc0000c80e528000122c97400084378440000485a010000c81a000000121680400032278b4000569c4020000240e2e8000647f03000009d981800004ef088000027810e00010,
0x760d000032a382000004c58110000cacf280000b75715400009cb4fe00004e821a00016f1c0c800013be15400032cf1c4000d1f261d0007324d2b800012ee11c000328013e00004c582d0000ca1a368000b701288000090f94800019696200000253312800065ae06c000ad905d60000485b0f0000243a008000b7218c40021ee343a00123ca81d000026550900090a8f86400009d68ae000192a8370000262c16800064b491c000099bcd200004cfe1300016dc9348000133504c00032770ca000bd2420800068f890e8003992b844000097d45c00004bec0f00016e0f25800013150b40003284c5e0006b15c27000024d21d00001209880000324d84a00042,
0x462c0009c15853800013ad46c00032654180002db94d90000263045000013911ec000329fc9a000423180c0002b5d1070002a2aea28000097da0800004c724d00016d8b06000108e6038000ad5891a00004cdc4d0000cb8026800013c0a9c000846501800056abcad00002512568000132cab80005b51c14000423422c0005e9c9328007c2bd02c000095648e00004ab44a00016c1726800012ee11c00032c7e040006b19ebe00002780820000641a894000093088800019132200002b5eb368001ac6d308000ffaad6000004b8e660000c8bb318000b70891c00009568cc0001971aad00016caa318001090d2f400128b2606001b332468003b15b419000013,
0x388c000094e412000569fc2700091d0e040004e1caa3c0055297c240093a366d40000262c3b800013a40dc000328145a0002ddb8d60002b5ca070001acbe0ac000ff6852200004daf260000262716800065b2a1c0008468c1800056ad80b000359dc2380043ca236400009d29a8000193be0e00016d6b7800001316114000090d480000195b8d6000211c70700015abe128001516864200004d74320000ca64798000b6c5830000846045800056bb84700091d46268000135d0c8000329a9aa0002db160c000211cc0700015ac1b9c000099905a000196d4d500016d6b05800108e88a4000ad6856000004d76320000ca6a6a8000b6b582c000847301c00056b,
0x110002b4e313800399c9874001f5458f200004cea4c0000c9c8240000b6bb9040000936c4c0001933046000358bf2c0000121b00400032084440002d9c446000025990600006480bb000009574580001930a4200002598060001088109c0027043c100014cf2e8f00135e5d7a8000126d81800032b15b20002d9829100002566240000644f8f80005b38642000048763e0000c9256d00001250814000323f00e0002da5609000358e25480001295890000322f4c20002da04270009c3920e8005328991400009a4d34000193c2fb000025f10780010861108000092f0c0000191bcf5000025a07a800013794240005b38c02000048aa020000c8dc030000b69,
0x9cc00084db5d6000048d6020000c83d108000126e21400084decaa001387301d000a6520568005852a37c00009ca85000004e563700016e28790000131644800009a0c66000192442300016f711c000109183f800009aae0600019622d900016e3308800399cc074001f54390e00004c38100000cb293a800013b30dc000848a0ac00004dac320000c9c6140000b7968e000009ce434000196d4f200035a2c3c0000126089c000324987000004df692000212307f00001355c0c000328cc220014ca2e08000b0b9256800a012db5000009bc1d8000191820a00002572248000646136400009be5a8000191c2280000262c520000127e01c000324a4120002dc6,
0xdc0000c8f5228005332e048002c245d1e0022e72600000025790580006509bc80000987020000426520f00002613080000651e0440005bc7c7400042696bb0000276a1b8001ada130c0000968c18000196cc370000258901000012d0bb00000968c18000426fa56000a6517040005852d820000099743200004bea0f0000c8e809800012fa83c0003249cc20005695ce5000024135d8000124c9700005b2f4400000481609000024910f8000b67a97000009cb5e4000191f845000879130400048f2f8480057be515a00a5936411000024d261000065a73d400009c3c32000196543e000027181c800065961d0000add78ba0000495ce00000cb357a800013af,
0x5c00009cae5200004ed23700016f5d4d8000134f9c400032bc9b000004de6a70002136d2a8003ebcc0740021e9548c00004af49d0000c890900000b79495c00009c616a00004e921b0000cb700e0000b78c8e4000add085000004b460c0000cb66230000129b108000322f58e000049ae260002137d2b00048fcb0740027095c240026ba42560000272d2a800013a60dc0005b615a800004b13030000259822800012611f00003268418000944bc120005451452800012749680000918804000191240400016d020380015a9d308000093980e000191c62700016d3e048002a2570bc00009869cc00004cfe3000016cbc278000120bb94000323705e00004d42,
0x20000cae56d8001081a908000093483400004e941b0000cb717a8000b765210001cc44410000faf2a1d0014025f09002b50d80dc00009dc83800019660b0000027422b000108c2c8c000096245e00004bca0f0000cb154b0000b65e898000846623000004a78090000c8d5228000b6619f000084684180010f4bc1200091f968a000012c2a1c000321606400004dd8e0000210b7450000127fa94000093140c0001926e0900016d012100015a5e888000090484400004876010000c898100001086ac0c000093140c0001926e0900016cbf210001087e114002c29702400175f301d0015ed0f2d0000129e17c00032de4e60002de8023000024d261000065a71,
0x8000ad5b042000048b00c00002459200000b6bda98000092fe2c00019318010000246a01000064071000005b66c940010f2340800091f9001000012fc9a800032bd0e00002dee8020000277b3a80015a23ca400009d78ea000190d48b00002583850000654a34800009630e800004ebc750000cb6a438001097842c0021e4481000123f2e1d00135e5d25000012e48a000032cac8600004984270000cb4c0d8000b622c84000092407c00056e8868000027220c8000659f9d400009d083400042694f20000273f0d000065b234800009cf034000196d2750002b7612c0005328c820002c2e387c00004e94f5000027500d8000b6192a400009a145a00004e5af,
0x2103e3900001380c3c000321848000004af64a0000c9853a800013b521c00084af88400004d0e42000026a3288000b76dca40021e4741000123f2e08000027980e800b9b2c9b4000095c8d0000191722c0000258c33800064b791800009ab9c40004217e6d0000254f36800012b91a00005b3e81800004b042c0000c901210003988d820001f5e401000004f2e6800002538128000647090c0005b2e46c00004b402c0000c847160000123542c000842fcd0000049a2060000c8c1050000125901400032488820002d9c243000358fa16000012cc83000032404840013822208000a67980e800a012d828000096608c0001917e0e000025990600006480c5,
0x3299098000a8a3e080005eb9504000013cb07c000090846e00004d389d00016f35430000124f994000095c8d000019176e90002135f638000122d0080003208ddc0000488e3f000213793d0000126d098000325648e00004a9e680000c97c8280015bc01cc0029947010001617301d0012ba5a57002778d782000009e5c1000004f301d00016e5479000013028f000009240ba0001943e100002101d578000122d008000322407c0002d8681a0000260508000064bda7c0005b0d4400007f84622000025a1458000655f4a40005b189dc00004aba5b0000263e18800064af0b0000841acb800175a3c08000c53961100001209abc0000914804000191325c,
0xca05130000130d0ec000097701c000194c84c0003fe5d09000251c8874004334680a000049b5210000c9ee6d8000138920800009be1640001964eb5000211f1250000120e27c000328a83400004adc690000257c058000b7160b4000d684d0400004cd42d0000ca9c300000135ba74000848545e0014ccbc12000b0b8e09000013c78fc0000938888000196e6da00016dee908000130d040000329b82000004cfe4d000211f11f800012710fc00009408880002dc26dc00002454938000124887c0005b8545e0010f4b61200091f910e800af68db28000099664200004ae4680000c9f45e8000139a868000328164200004a9e680000ca1a59000012ee038,
0x96705800004bb82b00016cbb11000012c18b0000323042200004ee01c0000cb4b3a0000b7a1014000094dcbe000196fae7000358da16000013593ac00032384860010f4bc1200091f9636800012b91a0000322ec4400004b062c0000c8c150000012999a0000094dc4a0002d9b423000026c0610000645a1a0000092e40a0001926e250002b4e1218003eb2e0480021ee603a002572246f0000269938000065601040000936984000195be330002b69f38000012ad12800032b00660002ddb84a0000262b2c0000137c3c0000328b05a0004265ab60000270f238000139306400032d4070000426d4f2000a665f09000585c7898000097d13e000048b32b0,
0x2770538000b69382400084751620006b60093000d9a6426000013433f0000099609800019528700002118b1400015b94a8c000090d18c00004880220000c85720000108b60a0000add905000004ecc37000732bc140000139485c000091a404000196e8c400016dd633800108a2ab8000095f016000193ac0e00016daf24000108b19980015161850000bd6560e0000259915800064dd1940005ba208c00004b74650000ca98298001acb40a0000ffd986e00175d7c0e0000259915800064a28380000966456000192c6660002b6db190001acb28d0000095509a00004aaa2b00016d8b140001094d9f4001a3d290400361cd091004d049f0201443a360840,
0x38f70c1600004b64290000ca8350800013600cc00084b6c6400056e943700035a06380000136c4900000956c9000004b786600016e9d19000109b321c000d68ac5a000facded600002652168000132f0480005b4d412000424e92a0000262b16800064990240005b9d826000945f8f30000278c0e8000652c93800009968e200004cbc120002b66c098001ac95ca8000098ac5a000192440900016e76580002f585ac400500725a000004a505a000024142d000012198fc0005bbec30000423aa0e0002b52f53800012e594c00009ab86a0001952c870000274c0d80006569148000addc14e0006b5f6180003fdd4070002a29829c0000972e3600004dc45200,
0x260578800013320b40005bc05b8000424b6090000270c0c000065b20700005b6694e000421cea7000024e9438000127d01c000ffbb9d60019e88e01000d981178800013b9310000326193e00004c76a40000c8c960800013aa28c00084af17200004c40bb0000c8f65c800013102ec00032df11400056db0f40007303f008003ea0a000005a4164800094e93c2e0000263e60000064cd1a00005b5148000004ae80b0000c99a060000b6d7900000095d016000193320c00016db1240001feb1998001a3b6ca000004cd86c0000263e600000653884c00084af06400056c14100000266c3780001385b34000329c4260004253a320002b62a16800347b4a1c00,
0x4705d3a00004ad6d50000260a860000130c840000326053a0002dd3cd60003586a010001fe03a74000095ad7200004a3c900000c9814e8000b7050d80000947920000193029d00016e9e6b0002503180800151030000014c86a0e0000266f68800064c28dc00009af4640001954cbd00016d865e8000136c1cc00009c4cec000196cc8700054433008002f40f85c00009dc18c0001930c87000027295e000013b30dc0005baf17200004c40bb0000c8f65c800013102ec00032df11400056db0f400068c1400000398200880038f1601600004d6e810000c9bb07000012b202c0003270120000569fa62000024d3030000651729400009d39400004223815000,
0x25868c000012cd29c000329bd7800004cec1300021229620000127e22800032b61e8000940140000054435008002f43480800f92268d000004dc4170000cb79448000b67e228000846143800004dc0170000c8fc450000b6c31a00000963818000196f28900016cfc450001096c164000093c80e000195ca1700016d9a06000109a79cc000add990e0014c86601000b086344800012c2a24000096191200004db089000027664380015a17004000d61a804001f081cb90000251e5700001327aa8000324851600004b760b0000269d4e800064e0240000ff158040009407f11000025cc42000012eac44000099bd0800004e18b10002b453010001ac23804002,
0x2d990e0006b378860000265b07000012b882c0003262ccc0002db6266000025b20680015b2f240002470d40200138040130000270a68000064932c800009c3162000193a1220002b434008001ac108000085d1591400004b0c8a000026d87a0000b622804000840502600004e14d00000c92637000013862c40003274244000568660100035821000003462ba80000099050c00019238120000260f5e8000656c1b80000974092000196d2870002b5bc430000132da2c000093785a00004c724d0000c95e868001092f240001f50cc020010f040c40000278045000064c322800009bf11400004e166e00016ed87a0001ac0a000000ff10c7c001b30b2f30000,
0xf06498001fe910b0000096e81a000192ec4600016ed1290001096c21c000ad71c1c0006b25687000025c2070000649702400151beda00014ccfcb1003928982f0000122a23c00009b2624000191ca820000266809800065291f00000960d02000194bc120002b60e5f000013c629000009d2c6e0001971a1d0002132f4f000012b22f0000328783a00004ca84b0000cab38800015bb6c4400299114020016102a060000251c27800012ac92800032b6ce600004ecc87000211bc4d8000132dbcc0000962ccc0001936266000025b2068001092f240001a310c02000e602e1200002643430000648e0c0000095f1000001940cf400016edb09000013072f00003,
0xe014e00242b982d0000272c16800013a58dc0005b9d826000425f2d40000269e24800012b40a000032da46e0002dd7a320002b664098001ad832c8001a3489a400004c34100000cb2c1680001309a7800032d2c6e00056df2180003592b2e80001300174000099049a0002dde8180002112e04800347363cc000096287c0000487c400000c98c438001093104c000ad4b9640006b5f6d0001215dc43800012e10c800009c0c300001938c18000025c70700015a9d96c000098adac000196021800016dc6438000134dbcc00009b60640002de0018000211c7070002509eb400021e9bd8a00004ed2870000c9c8070000b7818b400009da50e000193860e00016,
0xa168000652093400128bd030000a8a5809000b09dc588007c338a9c0000972c6a00004d18340000cad8108000126d898000326694e0002decc87000359ca070001fe96a1c00009ca4ca00004a90290000c99a538000b7b30dc000ad71c1c0006b2600900087afc588004e13eb4000c5e250000000488a010000c85a06000012b5928000321844200056c744d00035b1d32000012b79ac00009aa9c20001936a2a000211f72680015bacb8c001ccbc91e00004ae876000024af0c800013c895800032ce0740002d960250002b5ba150001ff66148001287f91e00004ae8900000257f320000659d8e80005b3384a000423742a00035a91290001ff2013400270,
0xc14e00056c9eed0000265b090001ff7c060001289d426000d1bb724000024580f800064c50a00005ba78e0000048b01f0000c98a140000b7958dc00084af4640009460818000546620c0000133a84c001a37710e00004b84c5000027413b000065b321c0005bc08300004238e0e00035a7e5880090a93a9c0000972daa00004b8e0e0000ca776a800012e3038000329e12600056df8b10003fd3d1b800013b829c000326285a00004b1887000212f40c00015a96824000d676d6a00004f101d0000cb347e8000b70014800009b0066000196dc5700016e41268001ff7c860001284a8ce00004b14280000ca0a60800013958dc000328a85a00056c0037000026,
0x32480001304b54000327197a00004d3c7d0000c98a438000b7321dc0000963818000192d42800016f6444800013b30dc000adbe122000e605c010007d42115800012aeba0000097fa2200004ee0570000ca3a740000b74b3b4000d6044000007f88a3e000cf46048000012daa3c000324498000004b66c000002652168000131804400032e21540002dd42dc00021259570002a21e0040017a055b800004a24890000258662000012c50300005b3f152000423664a000026101780006545a680005b3f152000424a4dc00002659570003460d800001cc0d040001c78ca020035509219000013828600003298804000049e8070000c986060000b7a60dc00084d,
0x50400004e54370002118a0a800012c1a78000328a42a00004d2c360000cad87a00039808800001f51147c002bd8c240002e44916a000012bcac0000099bc260001965ebc00016e1903000013a58dc00032d0da800004e8a800004a045008002a20ac9c0000939d4e00004b201b0000272a1b800065b8c88000ad10c020006b02eff0000253c7f800012ecaf80000940d50000196e0a700016ddb91000012c703800009c30a4000193c44d00016da15380015bafc10001a30d402000e60409b00002513340000134f150000323d4480002dd14fe0002111814000012be02c000328257a0002db6a9b00002795478002f41a004001a3084000030f8b887000025c,
0x4380001278a1c00009ba9e600004b14870000cb78448001fe1e0040012818c040018a02e89000026d844800013b321c0005b5acfc00004e7e9e0000ca0a44800012c521c00032cbc340002dada0b00021223700000130726c00032cfd3c0007fd3cd60007d41b0000043c31888002470d400000048ca020000c83e47800012b9a7c00032a822200004dbca80000258d3b8000127801c00032629500002dedcc30002b6ee080000133204c00032d04aa0002dcb6aa000210ed048000133204c0003285c960002da384100021375888002a37d314000092da54000195f650000c502e0080067a108540000960d3c00019418f300016d8603000013150b400032ca,
0x4e00004df86e00016f35910002f435008001a30d080000e6032a40000258c6c000012cd29c00032b955200042188a1000026bd26800013b028400032af9480004245d0100002534048000657d9400005bce4ae00004e54570000272c1b8000b7a7444002470cc02001380c6a9000024e54480001351b5400009cd8fc0002dc3ea90000276d888001ac17004000ff1a804001dc038a7000024e553800013b9b14000323f94e00004edb110002b461010001ac17080000ff0880000963120010000245a4d8000128e330000095e0c8000193428b00016d1e5d800013a22e40003240d160002db769b0000265b480002a2220040017a171e600004b14870000c8f0,
0xa0000131d214000325e52a00004cd02d0000c96c5e0000b70c96400009d206e000196869e00002745400002a2300080017a11c020034d022020000243f00800012318880005b0494e000049caa70000276d888000b630008000840fd1400004b0c87000027295e000013b30dc0005baf11400004db0f40003583d008001fe31888001cc0512200004c26100000cab30a8000b794868000845e57800004c330c0000274342800013a2a000012817004000a888ea9000024e53f000013a1aec0003287d1200004f20730000cb6d888001ac1b804000ff1a87e0014c82ab10000270792800013842bc0005b49890000049b2850000cb808c0000b6e829400009b81,
0xc000195788200016e68488003461a804001cc064cc00004b1e0c0000cadb438000b6e19f40000984d3c00019393060000269438000064c5b000000932d48000195b6870002b6644f00001334244001cc05c00000fa86e210010286901001b4c47b5400009830200001956a1500016f354f000108bcc30000098661800004e869e000027454000025035008001510f61800004c32150000256c5e0000651015000009ae98a00004dbabe000026fc198000657305c00084af0640006b56b0c000027435d80034634808001cc0f97800004d4eb90000ca190a800012b62f000032880fc00004d16340000cab55e00001353ae400032d0d76000a88c2020005e8466,
0x80001309a7800032725fa00004cc89e00002668488001ac0b800000ff11844001dc0b91d000026d18c0000649321c0000967818000194c89100016dd03b000013b307000032e20ea00004e46760000cb950e80015b9ac88001a30cc02000e603e45000024ab70000012f63b400009c65be00042028000002b44011000584302f00000970c7400004e5c1a0000c96e058000b6e4af0000099913c00004cd0910003fc33008002500e228000096181200004df6500000c8cd768000127181800084af11400004db0f40003fc14000002501e884002991957800004b860b0000260516800064e484000009cb0fa000193162800016d815e00010932044000093740,
0x4d62bb0000cb426080001316bb4000093800c0001957ea00002135f820002a2308080017a07c00000d186727000024e753800012c801c000096854e000196e3220002b417000001ac2e008000ff11d3a00004ad6d50000260a08000012c0a7400032a79ac0005686a010003581944800012c2b30000096c8c80001930c7d000025c94880006509af40005bb611200004ecc870004a017000002a21b884002701a87e0044311c0b0000267e4a800064e18b4000095bc16000193924d000025ee178000650daf800009e30fe00004f2e1d00016e1c080001ad97af0000ff99022000049ba060000cabc410000b734244002470d40200138044fd000025c33e,
0x12bb2e400032de512000425b0f40004a014000002a2218f80031418440000048d273000026e8370000646486c000093340c000195a2be00016d2628000013b829c00032b457c0002dba0800000277c0e000065741b80005bd5244000e6078010007d41544800012c321c00009ca51200004ecc3700016e29448000136c3d0000d606c000007f86820000cf46a01000fc446a2800009de9120001930c86000024cd718000131804400032d594000042578f10000277a448000656c3d00015119404000bd07c89000025861a0000138c964000328c9d200004c7211000212bc448000136c3d0000ff10002000940c240000bac145e80001358aec000325d9fe,
0x425a30900073033008003ea10800002c2181a400004aec0b0000c9c8798000b6782b80000993d98000191e27000002685388000647b01c0005bdc14e00042316870002b6ea69000012bb02c00032721e60002def0890008783c0080048e0ba24000096181600004b0a0c0000c9456f80001389490000848a51200004db0f40003fc35008002500d800003b81a40400361918d40000257905800064c33c400009de912000195b0f40002b444008001ac0a000000ff1817800004b0b1c00002770630000650c2f40005b6181800004a831c0000ca185e8000b76c3d000009d990e000a8866010005e8201d80001398068000325e4160002db0cfe000024f2838,
0x44800012c322400009b61e80002d88a01000210147a0000137522400032cd5720002da3cad000024c62f80006585bfc0005bcd572000423772a00002684380000657c3fc00009c28300
] : List ℕ).foldr (fun x y => (y <<< 2048) ||| x) 0
end Cap31

end

section
-- OracleOne

namespace Cap31
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def oOne : ℕ := ([
0x939c0e000191fae500016e7a220000129892400032100d6000049372500021283430000134d85800032b2c660002dcb852000026d01a00015b430540024751c500013815aa70000260f088000654d06800009d24380001964e840002b4246d00001382988000094584a000195d83a00016f064f00015a158040000982c22000195404d000024280080006504a800005ba942c0006b6481c000026fe0e000013880680005bcad460018a28628000cf4b107000012c993c000095d8940001932c0d0002112a3a0000121d48c000324c45800004a744a0000c96c0e0000126d01c000325f092000d1a8428000730b21180134b54348015a88dc5a06379eaad3,
0x2b66173800012f904000032c513a0002dce27e000027144e800064323f80005b9ece40010f2902800091e8a14800012c9834000328759800004bc02f0000ca210900015a3027c000097bda000004d068100016c6e5d00001386ae4000328988a00004b930d0000260008800064f00bc000848b55600123a86280009c28d41000a006602400009209c40001913c71000025ef3580006452a3c0000987424000191ea1200002595648000647e914001512b046000bd2ca2800068e6b51800012b609c000095f0920002d9284900002724518000644e16c000091b11e000191de5b00002465648000647c98c0017a52050000d1958930000248c590000653a014,
0x90e640000192583a000026ff5e00006499924000096d01c0001931812000024ee09000012800200005b64c94000bd2842800068cb0118012a755a1c01b6c8d06400004a8449000024c8220000644f05400009b68e2000193de15000025f235800108528340000987424000191ea790000262809000064558140005b444120004217a060002b4fd2280043d468c8002475103200004a6e2b0000c96c6d000012be124000842511e000049388f000024ef08800012d70a8000320b5ca0002d94ac9000025110480006460914000d63e4c6000fad183200087947140009ae659b40000963cd0000194a2680000258e150000656584000009a0c2a000195a4180,
0x9c0af11800533369f40052959094000048d8400000c81b900000b64b29000009630940001913e67000026e13b80006468870000095a43800004ae80c00016ce231000346a30a0001cc2b01000004c52120000c98f26800012b9830000326b85400056a58db000024f509000012f00400003205c800002d9ec450002b53305000012bd830000326d14e00004a5e0a0000c979230000b6dc838000d663024000049dc1200002500040000b6c992800314514500019e95c34000026682980006488000000097b8200001961ae400016d166280001208128000090b548000193832a0002111f298000129a0a8000094e4560002da44090007d5441400043c57c6c0,
0x5b244ba00004aa2670000c8a9310001ad9e81c00009c4834000192a26700016ca931000109a286800009bc016000048107e0000cb0e2c800109a301c0000947c4c0001969a1c000a666d190005845888c00552588640000495832000024b1118000b6b183c00009bc92c000191222c0000254a3380006454814000ad9548a000049222c0000254a33800064548140008498c9a00004cc2520000ca9626800012e0b6c00032a74a80010f1602300091e6c4f80001216a9000032885900002da210a000025b807000065660600005b4582200004e621b0000ca8f0c0000135801c00009ae02e0002dd40500003591f06800012d60ac000096bc1c0002da440900,
0xcace37800013289a00000999828000194fc1500016eae1980015b6a14c00270a38640014ca84080000259916000064621880005b4b89a00004d84520000ca551a80001338854000329942800056a5e080000252204800065681400005b7a08200004da0500000c9ef258001acc7834000094a492000195761700016e7e1a80010933148000adb2c1200004da0180003fdae67800012d88a80038fa2c64001dc28e28001a68ce190000125606800009cac2c0000486cc10000cb2c0d8001099eb8000009630940001913e6200016f450d8000138486800032d18a20000492e51000024a6210000b7a6870001f59b8640010f15c16000024362e800064a899c00,
0xd682c9a0007fbae0f000bae2130800012f71ac000329959200004a22ae0000244a0f8000648a09000084b952c0007f9f451000026ec4b0000652e16c00009ba96a000423140d0002b46c330000135013800009504cc000196823800016f2e6000015a2e00c000d66511e000e6204ab000c52253a8000135b1c0000326281a0002da00750000265938000064c28340005b414100007f8d061000025e83580006532b1400009afca2000193e01000016c125d8000134214400032135ce0006b5ca96000544fc558005331484800d028c82200004e62580000ca530400001314848000326189600004d5c330000cadc378000b6c79a0000d69681200004b680e000,
0x27250d800065880ec0005b2f8b000004cb0530000c8c5030002f5530c8001a351050000e621423003a71fb84800012fa84000032828600002db9251000026ec2b000065050440005b75c1e000423ce2f0004a0f08480001308844000327905e0002d8cc030002119a8480001308844000327905e0002d8ca030002119b068002a27d0bc00009828220001916402000024172000006468358000ad18c060006b3280d0003fd02558007c30ea7c00009515aa000191a0380000252614800064b2a1c000ad844220006b3d0300003fdc70800001307844000327382000004c12110000c9d530800013572c40000997dd800004d845200016ecb7b80015aef840000,
0xe5145000123d9232001690cc35000012c79a0000324a4d400004b0c6a0000258f340000b6a0b900000920c08000192240900016e4a09800108d51340000922808000192240900016e3a670000132504c000ad6c49200123a84280009c2c46900053267020000092380e000049ea080000c8a7310001085a8e800009cf438000195d32300016cb6818000121f31c000322f40e00004e8a1c0000c840540000b664018001f5a98640010f28c290000258f34000064de098000093498e0001939c18000025ad070000651e060000096903000004b5a0e00016e4e268002f4b10a0001a39acfa002052110800002651390000645a820000093600e0001917a1c0000,
0x5ce6e800013791580003232d3800004d50320000c9437980015ae383c000d68f8260007fbd02f000025e9028000127c82000032428fa00004b42d5000211bb0780015af2840000d692860001dc45a1200373dfa340000134c9c8000326f20a00004d32720000ca3a558000130d8b8000329102600056b9c0b0000256706000064cc9900005baecdc0004247836000026561a0000655993000009990e0000196968a00016ebb370001ad27134002c26885000175cd828000026c807000012c79a00003291c9c0002db79210000242405000012c59a0000329c4e40002d857260002b5ce04800012d6838000328f12600004b4809000025ad070000b7271340021,
0x7885e000fac9c4d000e3e1d250000127f020000326255a0002d8dcae000024fa75000012f5930000097d4200002db280d0002105c9580001284bcc000326281a0002d8d8030004a102558003eb12820000091b0a800004a5805000026ec3d0000651d84c0005b7381e000423ea4e0002b6554d0001fe7f020000096515c000bd44cfa00002684760000651f84c0005b75462000423d040000024091e000064dd83c0005b7d020000424950c000025f008000064df0b80005b93860000e6196bd0000266c19000064b1a1c0005b41da400138450500000272628000013969540005b3848200004e4caf0000272d2a8000b75f430000ff90426000943be1000054,
0x4124800065a0af000009c297800004e245600016f452b00001384840000090753c000196181a000213490e0003eaa38a00021e424460026bd4ce50000269b0b0000655f05c0005b9dc68000424a6e2000024a62100006409af40005b3e57a000049f8630002b65a568000123f2c800032a4c36000049661b000024bc030000b75194c0024750850001381a023000a66c469002162fcb6000009c850600004e627300016e4d09800108f224800009c850600004e627300016deb0800010923938001517556000004e1455000026f00c800065a7158000847d42000056b8878000027230d800065838680005bd2472000425e4d20000274e2b0001aceb83c000ff,
0x8ca6000fab3e2800087a6e6b00090a6599c00009d158c00019376c60000254a33800064ea91c00009984a40001947818000025ac83000013969d0000326c81c0004249c4d00068e6c19000398b246c000090e640000192584d000026216d8000649984c000096d01c00019318630000245d01800065170480005b3b80e0000497c060000c900648001acc9928001f5508500010f556870010cd071d000013a08e800009d24380002d9688f000024ef0380001255814000323c41000042172040000246801800065152b80005b10d52000421828b000027490e0000641eb180005b3100c00123a90280009c1086080001297030000094f0ce0002de7a44000025,
0x9040000b710818000093e410000194524f0005e9481400034684110000094c492000196827300016e7409800012da03800032b30300002dcf4080000259906800064da2bc0005b8742600004bd4100000ca25258001ad4186000009a610c00004d361600016e860a8004e0a38a0002994244600242d5087003b15f80a8000132f388000320360200004d3a540000caae020000122800800032ad58a0005683a1c000026f22b0000658287000009b903800004de45600016f0d4f0003eb648c80021e51e4800004d6c35000026d21a0000b729bf40000956816000193180d00016cf9318001092d06000009984a4000195261b000024b30d8000125e0180005ba,
0x86200004c9c4d0000c9c1520000127a91400032474c20002d978e8000024be1300015ae80200000963cd00001939ccc000025e017800064ea934000ad88412000049ee080000c86e558000b71493c00270520500014cd9032001548cc0a0000129d028000326f02800004a560a0000c9ce04000012c9834000328741a000048d8c90000ca25368002a2cf0a00017a9ada4000d19a00b000025aa14800064c79a00005b6f05c00004b4aa7000025ae238000b6e7020000096645200004d26530000c99b068001090e9a000009270c60001944a6d0007d66b1900043c8408c002475946200004c9c4d0000c9c1368000125e898000327400c000049de06000024f,
0x400000657b1d000084c289c00004a54490000cb0d4d800013682bc000323683400004d0c150000cad0578000b670a94000d6c9c740018a33e28000cf4af41000af7540e000009c9d820001904ac40000271e6200001393b040005b0d1ca00004cbe140000ca760a8000b75f05c00084a594e00004ccc140000ca760a8000b7571bc00009af82e00056d3aa400091cac118004e0b18a000299b11a4009633bc320000259e14000013642440005b32c5000004cd80b00002576250000642f2b4000091b806000420087e000027094d80006512bf80005b0548800004de0590000cb0293000012a591000009ba4b20001929c0b000213144e80043cd00a0002479b,
0x4002fb1982b0000258c060000129e028000326341a000422961a000026e991800064a640c000090f98e000192a61a000027450e000064202a00005b57816000e6160230007d59e38800013289c80003252ce400004a5c540000266181800064c98a80008454c2a00004dfc15000027070d0000b6aa0d800009960a6000192b60b000730ae118003ead08a000433a989a00004c044d00002612270000b64a134000098089a00004c244e00016c9c17800013168bc000098b8240002d9de5b00002465648000647c98c001cc68850000fa958040000264e4a8000640907c0000989e28000190309c0002b6ec0a800012af02c00032c1c6800004dcc1500002553,
0x10000644f188000098e8d60001914aa6000024db31800064342ac0005b3d4c600004a1a240000c861558000b67e914001a32b046000e62ca280007d6c469001e2eee1c000009aec94000048d8400000cabc2a000109289740000922a32000194c24a0000270e0d000064aa03400009c3834000192b60b0002b6713980001383068000325501000004b280d0000c95b0580015b3d9c8002996885000161515210000265139000064032240000996c680001960a9e0002b49b35800012e7134000328082400004b940f0000c8481f8000b702138000d62ac8a00004866a40000c8b672000012160940000947c4c00019066a4000210c822000584d08a0002eba2d,
0x2949964c00002629178000652b1580000989898000194c8b20000264e0980006565254000098f16400004c9c1300016ed1380002f5450c8001a359050000e620ea90000257506000064c613c000094d4140001931a0d0002b54a0680001294830000096181a00019282490002114f648000126da280003210d520002daae0d00002576060000641eb180005b568160013816423000a659e458000126b22400032cf5be00004876a30000cb411d0000124c188000323980a000049f2410000c8e70380015ba297c000094744a000191c46200016eec440000120f17400032388c40002de18560003ff490e0005325888c002c268050002d254c6b0000250d3,
0x8003ead02900000955d3e0001901a0900002502138000646d024000093758a0004203a1b0000273d0e0000658287c00009d20380001902e0000016e750a800108ad02c000adc353c0010f15a2300091da11400095d55a1c015a8768de00004d7d10000026da0c000065380d00005bb082e00056ca71f000024688b8000652d22400009b90ac000191461f00002473770000646010c000ad9d0a200004cbe6f0000ca862980048f470c8002706781600004a80490000c976750000b6044ac00084278d800004c14300000ca3a358000b6528480000970cee000048ba030000ca2e090000b7218bc000ad3d49e00004a584a0000c8fd2280048f468c80027067c5,
0x4a084300016c9c930003ea5908c0021eb2064002d22c4230000268a11800013640c80005b5901200004904e20000c89e36000013050c0000328e82800004baa0f0000ca413580015a52848000091b956000191ea120000246009000012372ac0005b3f48a000fad9232000878af948000132125000009b49260002d8eefe000024bd030000659206c0005bc2578000420fc180000248558800064d3834000095241a00004ab20b00016db7590003eb458c80021e429aa00242aca230000259e2c80001323938000324a64a00004882bc0000270d2c80006424c98000845041000004c52120000c9854780001310820000098a4240002db2c66000730af11,
0x13a116400032849de0002d929260002100d39000013330d800032ab98a0002d83a06000027261d000065709600005b96d9800004dc2190000cb4e0e0000b75b8d0000ffc155000004848a30000cb0d4f000532d08a0002c2a2d04002e69a0230000268a580000136c0d4000329901c00004c9c130000caca3800015b3a2780000902178000194f435000026b0498000137806400032964280002ddb235000212b20c0000135c05c000ffa0c1c00004a76ef0000253c85800012ca8b000084a182a00175a1223000c528d26800013108480003218c7c0002d8ae0e000024851e80015a1228800009cb57e000190566000002504218000644a180000093c848,
0x10f590320012b964250000127eb20000093f88a0002d92267000027457e800064549b40000994ca6000191e4600000246530000012362b80005b41086000d1960230007319e418000139586c00032cf4c400004e4e1b0000cb152c0000b7a0870000d6b9088000049b4710000251f130000b779180000093f4be0001968c60000024f5300000127e97c0005bd34ac0012395c230009c1a11400090b55a1c0140e7643200004cc8140000c892210000125b020000098ac620001919006000210a3028001fedf18400009204c2000049120400016c3643000108eba18000097549a000194041b000024b50d8000125e8180005b8489c0014cb4428000b0a8a390,
0x15a2b85400009a642c0001956034000026900a8000134c8580005bb094e0010f5923200091cb10a000012de03c000322f46200004988060002109b08800012de050000097381e0002d95723000027071d0000645b0bc000098ac6200019190440007328e190003ea8408c004ae58c4600004d1408000024b995800012608180005b24448000049f2410000cb457e8000b654a7c000091b15c000191e52b000024b44f80001232ab8000322ec0c00042208430007d50a1180043d46180000093f47200004ceee00000c8fe228001084881c00009bc8ac0001968afd00016ca930000012362b8000323c8c0000048ca600000246c570000b68210c001f52c0460,
0x2dc244e0007d5d81680043c6808c0092aa31a800b4f34428031d17541c00001374064000324a5d000004c20310000c94106800013158c4000320e9460002da980d0000262b18800064af1240017aa3864000d1b3d2000002475688000644b07c000097185e000191ea450002b410338000122ba9c000325bc2e000048a6020000c9c84d0000b6b8aa4000d605c5600004a80490000c94f72800012980e000009cac74000192d40c00016d8f15000108a0124000d655d3e0018a51a32000cf59f14000a52670c8000094204600004d909100016d62190000125605400009a406600019576a900016c3d900000129610c000092ac880001921a6200016d339580,
0x644e024000092a4c4000191de5b0000245f658000647c98c0017a7785a000d199444000024f8658000642cc940005b6fcc2000049f2630000c9c701800013170480003290c260002dc0406000024a8458000128089c0005b8489c000e63ba2d0007d4cb5e800013129b40003275c4e00004926440000cb0f4f0000b709138000d61047200004de6760000cb0d58000013a69cc00032c3d3c000568921b000027080d800013888680005bd043600004e101b000027110d0000b7a4aa0002c27645a0017599e760000245992800064df82800009bb0320001914408000024b60300006454014000ad71c2400004c86130000ca020d8000125986c000092f00c00,
0x4a02080000c9931500010930834000093d51c000190d0cc00016e713b0000120eaec000329ece4000e63bc2d0007d6a794800013148480003263db600004b260d0002105c70000012e38bc0003218ca400004d9c530000ca561b000013479c0000841cdb600004c19270000c989228000125509c000323e04e000049ac5f0000c8fb0400015accab4002c27645a00175d58870014a4ae94800013599500003295a3000004d9a180000ca980b0000b75d9c400009b406800056cc86a0000246e76000064fa1a40005bb489a00004ca04d00002667290000b76c9440021e3284600123bf62d0009c26d08800013220bc00032874da0002d928760000241d92800,
0xb6e118800009c2578000193920d000024f806800012808200005b8841a000049f00d00002501040000b71493c001cc7605a000fa99c230028828e410035e2d00c8000097603800004e04c4000027480e0000658a16000084c759600004a04270000c8d7220000b6eb93800084c903200004e9c1c0000caff198000133085000032b80700002de221a00035b2b0e0000138116000032cb8360014cd5832000b09da2c000013a487000032c7508000048183f0000c8e7220000b6e393800084c903800004dfe150000241c4f0000658086800084cad0000004e04580000cb2e0d8003eb540c80021e7745a002a915a35000026a038000065289a00000952654000,
0x94464f00016d040400015a4b4a0000095241000004980630000c98f150001084f8200000944c8a00004a280900016cb40d800012ff86c00009828220002d988620009c1dc1680053265184000092d18c000049886200016dc2120000128f89800032560940002d9fa0d0000254b058000640b1000005b3fc8a0007fb920d000024f806800012808200005b8841a000049f00d00002501040000b71493c0029976c5a0016119858000027052c000013921640005bbacb200004e0459000027212c0000b7799dc0000902178000196101b0000260a9300001260098000324e4560002dc9c300002b7113b00043ced0b400247334c20000496831000024c4310000,
0x3659c400032b08e200004db66e0002130f2c8001ff909b0000092380c00004e281a0000c9e7360000b653988000adc9c0c00004a3c260000cb310d80067b358c80036633c46002d23f032000024ca190000126788c0005b7e48a0000493045000024f212000064538140008496c94000049ea450000ca62490000123d2c00003293a300002dd660c0000274e530000642ba9c0005b17db60004257654000878ce1180048f3516000009c14b000004e485900016eeb26000013270c000032bccee00004810bc0000cb0800000012a802c000327900000004aa00b0000c9f40800015b889d8001f5334460010f4d67d0012b9fa048000127c98c0000963c1a0001,
0xcbc39000026ec448000127290800032bc8ac000425a4b10000251f048000654f9b40000994028000194e21500016ea40b0001ad6c944002c2aac6400175bb10e000026711a000064483a8000094ad340001914414000026a11b000064540bc00009ba87200019096070000274544800108791140000923884000190cecb00016d042180043d530c8002477745a002bd96032000024ca0d000013a487000032c79b400004de2590000cb21728000131093c00032258c40002de4e5300002490298000125410c0005bcc436000d1cde32000730cc52000012088e400009ad82e000190ae5d00016de7360001084c408000d6c797600004dfe1a0000caf15880001,
0x3f810000848ac24000568ce8f000358f4568006ccc60a4000095ecce000195c20a000026684c00006591960000ad3ca5200004c46120000c860948000122f80c0003289d5600056a08ad00068d8f85800012a042c0000957c920002dc4e120002110175800012a03ac0000957c920002dc481200021103040002a22e84800009406160000486811000025d5188000641db000008486c2400056a06080003fc64900000123a8140000921c080001923c9500016e460980010966248000d6870240007f8dd0b0000261b090000643780c0017a3d15a00219b260d0030d59f21000013a69580003295c1000004b260d0000ca1d1a0000120aaf400032894da00056,
0x9c130000ca0f09800012e3138000328442200056e4811000024c14a0000127d094000323080c0004264ec200002433930000120fb080003230948000426561b0009c28b19000532ed0b4002c242c460078bacb090000257b3380006570b0000009c8cb00004245c120002b46d570001ac7919c000091d4b6000048fe0400016c6d0180010913b64000091d4b6000048fe0400016c670180010915048001514115a0013830c0f000024a14b0000652e2d40005bb840c00004bf2110000c834600000b791b64000ff8b824000941f05f0000272b0d8000657097c00009c347400019646d90002b62b090001ac7da3c00247190bc000048ea2c0000241b00000064,
0xd8b400270b105a00004d8a32001400ae2380001323938000324a48e00004c7e4700002647270000b6a0820000098a4240001930a080000262104000013148480005b658cc000d1bb02d000732c96a0003ea58018000093f410000191526200016cd25180001261018000323e4100002d9aca4000024c9030000647e8200005b245480000496e060000c8f5120000b654988000ff36c100000497a060000c82a518000b67301c00299a2c64001613b80d0000262c658000642f144000098b556000190cc52000026b80b8000134d0d400032b4068000424a833000026bf288000652e4a4001a37e05a000e64da7d00135d0627000012ea9b000032c7a3600004c,
0x6810000c8561e800013460c800032b0dda00056b640e000359247a00001256a0400009c1434000193b2f3000211300500015ad30a4001cc54d1e00004dd67d000027130d000065a0b5400009d0c700004264e3a00035924050001fea702c001286cc560030fb320d0060e1648180001295498000320a90200004806000000c83a0c8000138206800032d30ec0002de4876000026ff620000139e07000032bc8320002de081a0002b72b518003eb1b8b40021e9a82e00004d3e160000cb2b518000b620c70000097322e00019092170000266729000064d711c0005b1423800042254090000264309800064d284c00009459a00001936a470002b5319300048ee,
0x38000d6550160007fa80ed00002660520000134d38c0005b6981c0004226cf50000260a8e80001256a080003282c9a000422480a0002b5b8158002f4af414000090b0b400019416e4000026dd2900006508134000ad6dc1c0006b24877000027024100001336b5000032cccb00004236a0e0002b52705000398afac8000094308200004bde9b0000cad067000108aa82c000ad4f08e0006b354490016918f5b8000138206800032bad0200004e221a0000caec1d00015aa682c000d6690520007fa6aa40000269a71800064988280005b6983400004e561b0000cb3d7c0000b656a7400009a3064000193b2f30003592a050001fed8038001a3548f800004be,
0x2f00016dc207800012521140003281db60006b45c120003fcef2a0000132c95000009b58e00002dc5612000210f1040003983684800009180e000004e08580000caf28a0000b71584800084184d400004b84fc0000265b4d0000b712848000841b806000bd1feae000e3d891380001290824000326c41c0002da782c0002115240000013840e8000329ac640002dc70d50002115e0580015a9709400009bac74000192980b00016d3c050002a2d9c28000095681600019260440000250c30000064a502c0005b500140006b36a2b000c50ad5e800013350c8000327e5040002da12d4000ee18b56800013701e0000329806c000048aced0000ca9a7180015ad3,
0xd8000323840e00123bba2d0009c1071180095d45890000092acc2000191f26300016e5765800012372ac000323bd7a000049e8630002125e55800012412c000032ae038000049b4070000cabf28800398ec0b4001f52c8460010f592d400469d63168000132033c00032a80e00002d9fe080002122d338000122ba2c00032a80e00002d9fa080002122f090002a2319bc00009b44e0000191fe0800016e262a0000125210400009424460001918445000210fb0400015b14848001511cc9600004bb6f20000c907798000b717048000841b55c000569e4a6000024da3080006483bcc0005b1b4060004244e120002b5045680090ac30b4000097905a00004c8e,
0x70002b6b30e0000126d2c000009d3838000191c207000212bb2a000629350c80033d7e89400004a940e0000259325000064ad19c0008470a36000048ab160000c9c965800012cb1900000949052000193360d0002122104000012701140003223dde0000492624000212292780048eec0b400270a3904002fb212ad000024fd040000645198c0005b3440a00004992060000c8f9040000b66c380000090b148000191be8600002724430000139586c0005b3880e000e63bc2d0007d5067500001331150000323602e00004e8c95000027141d800065a3870000843698800004de4050000265b2c0000124901400032988a8000425e63b000358df0b800013420,
0x8000323600a0000496e060000c8df0380015a80b2c001f57745a0010f20e230011728c41001ed2b103400009c50b000019688c400016d3a948001082206800009cac36000196761b000027022c000065a5b10000ad12c1a00004c5a120000ca43360000b6964a4000090ce50000192672b00091ec4190004e0ee94800009b38a6000194ae2f00002621090000647798c0005b9781200004dae180000cab80e0000126d01c00032afca2000bd4642d00068e6f6b0008b856c9000009b28a600004d98760000264109800064d98380005baf46c000425b6180003fe5b32800012a5128000096b8540002dcc516000027470e0000642ba9c0005b3694e000049c20,
0x16e56198000135da5000009a686a000195a034000212640b0000136505800009b5c300002dd70180000268f0c0000134c0580005bafca20010f4662d00091e6d6a0004e0591500000917a52000194ac33000026bb4a0000134d0d400032b4068000424c81c000024db0e0000127101c0005bae03000004d1e18000026980b0000b75f944001f59b4640010f20c2300091dfb15800012ad8200000954c16000193322c00021132340000126d898000324e40e00004e7a880000c852548000b6c601c000093bc10000193264a000731de168003ea832b4000093d55a00004b18ae00016c67530000136122c000321bc4e00004928630000c8f8028000125b81,
0x9aed520002d8681a000027490e0000658e86800009d043400004e921c00016f2e600003466508c001cc7e45a000fad92d400440d4819000013198b400009b15220002d95a2d0000266a93000012f0498000097924400004e14fa0000251b9100006589270000847964c00004bd326000025f4080002a31a0b40017a9bc5600004ab70300002553058000647c0200005b6645800056a6472000025a6070000647f8200005b6645800042296530000248d74800064ad82c000ff4e4d600004dc6760000c8f8090000123423c000324041000056b18db0000245c46800064808200005b64c940019ebbc2d000d9ac519000aa45713c00009ace3400004d6a54,
0x9c233810000122bb1800032c795000004e96750000cae82c0000b7923f8000097a4200001960476000027142c0001099387000009c457200004e261a00016f2b0d8003ea6608c0021e8e05a0026bd1609000025ac150000647e834000095e05800019208080002b4942d80001236a3c000322701200004952620000c8ef7280001298388000091ed600001935c2a000210f93180043d1b8b40024732a1c00004a1a930000c80202000012daa5400032051de000048463f0000c81a0e000013929640003271c2000004c4a2f0002130273800012e70c000032bacec0002de289d00087a321680048e66a1c004d7a314200004d76a90000c8252780001359a84,
0x17a32846000d1bf62d000732c96a001b9ea32fc000098449a0001953b20000026d40c0000654f150000ad9460400004b582a0000ca6108000013869fc000321a1980002dce23a00002530618000134b058000325b8180002db5c2a0002b67b390004e11c0b400299a986a00004d40700000ca5181000012d60a80003298512000049eb02000025fd2580006480820000841a19800056ce2760000241d5d8000653d9c8001cc8dc5a000fad4e8700135cae1800001310b08000091a0060001944412000211e00a8000138406800032d34e60002dbc8680000241f0a8000132b9c8000320a584000423d21a0000271e0d8000641528c0005b7d0200012399c230,
0x261d17000065239380005bb8c0c00004a02610000caf136000013729dc00032c20d800004dd81c0000272b1d0000b7889d8001a3a9c64000e63f42d0007d5090d8000138a06800032bb22c0002dbbe12000025bd088000130e848000327589c000423cce00000242c52000064f686800009c903400004e561b00016df0080003ea6808c0021e8cdd400004cc4540000c9e619800012de0cc00009804da0002dbd012000025fe0a800013658cc0003280422000423db070000246765800064f7840001cc33c46000fac682d0011728b240000127e914000322448a00004b12480000c8a90700001325ac0000324357e00004990440000c87f670000b68b9880,
0x32504140002dad4290003585c2c000013672c80003218d640000497c430000c8f1040000b70e32c000841cd5a000fab66650012159325800012e3c98000321a0060002dc4612000210f25680015acb03400c87510d800004c4a3d0000252e4b800065058440005b7c0200004245212000359be4a800012d6b44000321d1ee0002dbae380000272e0d8000650104000009894240001963a6b000026e31c0000659706c000ad8489c0014cd5832000b0a326580001252ca8000320b17400004cb0ba000026680a0000b6e70c0000840cc2000004c4a120000cb2e0d8000b7028480000977c2400004be01000016e0c520003eb558c80021e8cc5a0029495a3000,
0x25721580006491104000092580a00019246b20002b4fc040001ad1612400009070a600004d048100016cf90400010917848001a318cc6000049f6080000ca25318000127c020000328a024000568e6ad000a658c6b8000135931c000322f41800004b6a2b0000c8db3180015a3400c000d68b1540007f9e4e50000269c81800064508c80000942cc2000191bd170002b467018001ad12aa8000ff4115a00123b1b08000025cd2680006414934000090bd3c00004e82880000c8561e8001acd3038000ff5c82a00004daa180000caa1290000b642134000090bc7a000195bab10003596a060001feda0ac002475021e00004afa0c0000c92449000013920e000,
0x32c44340002de56a3000bacce11800629628c8005007e92800004b68cf0000c8756080001259c9400009c44340001965684000210850d800013828e400032bb0ee0002da1acb000024a5308000648bb44001cc33846000fac6724000027490e00006593b6800009cac36000425c0ad000026ce2980006573910000092f0de00004a3c2600016ef76d000012be48800032c841200004da0500000cb085c8000136914400032c2c3400056e6258000a64cc118005851c0b400500a390400a30286030000262f09000064790e8000092600a000193620e00016d7b060001089c94c000099e13e000192ec4a0003fc6d0180025114048001514115a000e630a41000,
0xb42d09800012d98380003264c940002db851b000024558b000064e4cac00247b10640013819f02000024269580006499098000092480a0001927203000024f4040000651632c0005b630c4000049de6a0000261c090000643700c0005b3d01000056b264a0007d6ab1900043c8308c005007e44600004d4f2b000024d1958000126c49c000093e9f400004cff270000c902210001086ccac0000937e56000049c4070005450b118002f55427c00009a0a140001927294000025b33280010815100000090f0b80001914a6100016cb42c00001334bb8000322f80c0006b07461000025d7270000658407000009bb074000196221a0002b7246d000013700e0000,
0xb7385800004a4a0a0000caf60c8000b6eb03c000ff98d340013811c62000a641b2e80139d03be0016236b4ce06a486711a000025c935800012e71b40003283cd8000420eb0300002698420000644281c000093f44a000195d87700016d0d038000128198400032b940e00004e9077000211176880043d560c8002478c996000049ea450000c932218000139096000032234c000004a44950002113922800012e493c000326302400004a02080000c99325000347558c8001cc8cc5a0022e16032000025061180001362a440005b7e064000049941300002683388000654d2840005b756360004204c15000026b70b8000654885c000099e8e200019542a10002,
0x478020001082909400009c34fe000194ded600016c6c2b0000132f388000321b480000e6152620007d4000d0000139586c0003298c280002da4a0a000212f60c80015ae322400009b497a00004da69300016dc7098000124401000032b31620002db9a4b000027591c00006493064000094a4140004239c0f0009c0a73100053201b38000092bd04000192880c00002546058001089ca7c00009aed520001927409000024ed22800064aba7c0005b988fe00004dc40f000026f20c8000b731a68001f5244c40010f0320c00002546058000649c82c0000960090000194a69800016d3a14000012769140003255d3e0002dcc40c0000255705800064a02d00005,
0xa0d360004265a0a000025ce07800065718e00005bcb836001613ce6c000baca731000bec108e800009974280001924a0a00016ee93c800108e7958000099792c000193a03100002609258000650c94c00009b11a4000194344f00068ca931000398f1000000091fc0800019098e700016e5e8380001379258000ad419a400004a14d20000250b69000012903480000948412000bd1226200068df35e00077013298000095d818000190b07c00002682408000642c88c00009b1430000190a40200016c760f00010815880000ad1c05800004be8310000c8711100039800174001f531cc40010f384040000245d1f0000642894c00009b1430000190ec3e00002,
0x92290000b6a982c000844b5d4000048861e0000ca917700001351148000845481600056a5e8d000024714680001318bb40005b52c160004226902000024c41d000013ac9540003283e22000422920b0002b535050005d6be030004ae6105000925b526c0000248e100000123800c000323ec4600004a445f0000c8fc1280015b95bac00009a842c000193f41100016cbd0300010996218000091c044000191c2a500016e714d80010996818000097e4220001965c1b0009c1f3360005324b01c000092f40c000191fc350000247001800064058800005b3fc4a0006b6560c000024d6038000645e8180005ba390400042658060000252213000064692940005b,
0xd42e000191aca8000211900680015a9c8ac0017a5e018002d228c2a00002535088000130ebe400032c903c00004d66f50000cb2547800013ac8e0000d64c4140007fb2e2c0004a172468000138eab800009d60700002d880730000264b668000646b2a0000d66401a0007fa820a0004a17315800584a3c100000922a3200019522eb000024737700006551148000ad5c8180006b2bc0b0003fd2f1d00001331b94000322d13e0000485a5d0000c9df8880015abc030000d6530540007fa6a4700091d838e00001348bd400009a48a40002dabc0b0002112d7700001398ab400009d813000004ec4730002114c0580015a9d91c0017a5ce3800004d22f4000026,
0x703800012270080005bad51000219afa0c0049d1a42580001388954000322d13e0000485a5d0000c9df8880015abb030000d66581a0007fa5e440000249573000012701140005b2d182000423260d0002b578060001ac9a830000094e81400123a8a0d0000252d5b8000120512c00009d64aa000195a0af00016cb48100015acb834000d64c86600004c40ac0000c8432e8000122380800032ad55200056b260d0003593b0500043cb92bc00009c40aa00004e2a8000016c8b17000012fd0b40003293d620006b25a0a0003fd9633000250bb034000094b41a00004a760a00016d774400001270114000322d1820002db260d000211341c000012203d400009a,
0x8d0000a8a6ec4000026c446000013628c80005b6481a000422848a0000242f1e8000642194800009ad510000423220d0002b544058002f49d35800009541ac00004ab00b00016d810b8000132d9bc00032a45dc0000495cd40000caa22900015a97828000d65551a00004d22f400002692290000b6968280008455816000d1b08660015497c6d0000132399000009b6d9a0002d9b807000212b71f800012054080003246c0800004d905b000026c90c0000b727334000d636c0e0007fd7007000026ba0b8003ea21c1400009a88a40001925e0a00016d8314000108aa058000090b5820001918a12000025c936000064f8c24000ad640c8000bd566070000244,
0x2d800012c099800032b002e0002d9a4c0000027211c000064c09980005baf42e000421aa070004a0403a80001246ca4000098dd9e0002dd7217000210e1758000135b05c000323900e0007f882880011717631800012c11a0000325320800004eba8d0000c9903200015b5b85c000d638dc600004ca2520000ca98280000b6a61c000009d751a0001932064000358d2038001ff5fa2c0021e101b000004c9c680000266b288000656db3400084af82e000569a714000026242d800013908e000032d7e1e000421c2070002b6b84480034620a200040a5dc3c0000485ac10000c8ae138000127408c0003222c7a0002dccc6f0002128c6a0001fea382c0012864,
0x4a0000491c620000c82d2e8000b71dbe0000ad63c1a0006b268af000027112a800064fe89400009238c40001905a5d00016e3b7c0001acc7034000ff4d4560010f2de3d0000244044000064c60340005b4b6040000491c97000024ab02800064e22dc0008461c1a00056a640a00054573560000130d0b400032728600002de22f80000271d7b000013ae0e000032cb8aa0007fb1c0d0004a125028000126a81c00032101100002db0c0d0002112d06800012978280021e5d8180044334428006d0d5d7c80001305c6000009a89420002d85a400000242e42800064fca080005b2ed820007fe426c0000240390000065971d40005b4f8cc000426b8380007303f,
0xd8000138826c0003214c040002d81c000004a08b1e8003ea310a8000091a56000004a2e620000c9c4360000b63e9f400009034000001908e7d000024090000006424808000ad2347c000a88e05a000ee026020000129102400032238c40002dc76f80002102d4a00001367b3c000327f4d80002d93e1300002522048000645a1880005b7096e0007f8f6130000251f09800012910240005b7f4d80004212c620002b4822e800ce2d096800009d783a000190b81e00016c290d800013aea34000321c47a0002dc79180002129c8e000250c9834001514d09a000049163d0000c8264b80001371b680003281df000056b200d00035939158004e0b4470000097f4,
0x4264811000027252c800250da838001514c13400004931020000c826718000121685800009b3430000192100900016cb4888001083d974001286c41c000a8a680a000c51680d800013700e0000327f6220002da6a0a000211ac488000136694800032829d00002da5e0a000211b3230002a2b6038000094b41c00004a680a00016d6e170000122187800032a488600004960230000cac8780000b68042800084a84a40007fb540e0004a12d0c800013991d000032c15d000004c18110000cb252c80015ad2838000d64c01400123ae60c001e41844a800013053a000032160040002d82600000210841c8000124a1100003245d280002d8b0020002100b0,
0x8004e04898800299208ba002a940e79000026654b00006571028000097381e000195c6410000260925800065ac040000098643600004992860000ca3009000109ac8e0001a3084ba000e613eb70007d64636001d38ad14c00009aec2e000192cd08000026f61d800064b9198000ad8dc5a0006b4d4b20000265829800064ed8b40005bb105a00004d8a3200068cae0000001388200000327605a0002dd92d4000210b068800012e245800032a2c640002dbb87d000211068b0000125190c000321f0ba00004820000000c88c5900015b458c8000d67685a0007fa16230010cd8307000012969d000009059740001960a4d0000245a0f000065678cc0005b709f,
0x2dd90910003fc80018000130a838000098e1e40002d8203a00002530328000653727c0005b1b4800007f9141b000024c195000013472900005b03d3a00004e1a7f0000ca6f4f8000b636100000ff22c08002428425d0012b91a310009aee4988000091ed040000498a07000024bd030000648209c000844285a00004c962d0000264c580000b685a0800009a65400001923c12000025ce18000065192c0000098dc260004223e09000878983100048e3f06c00009a2d040001916ae10000272b0d8000645e818000ad429ac000049fc450000c8e3228000128109c0008442d0400004d32a00000c91e3b000012203140003238c0c000049cc070002111f04,
0x12bc0b0000328c03600004d46360000c978160000b7188c4000d6070200000489c020000c978160000b7180c400084074000014c94e62000b087e2e800a52fea4c00009addfc0001900a10000026168b8000640313000009d9cac0001902410000025f9368000640980000151238c4000bd0725d00068e3b7c00234ea8b04000097081c00004a26930000cad72b000012902c000032b607600004e0438000027051c8000b7b28e400009c48ac000196cce10005e8772e8003465d988001cc7108800004c2649000026e2920000b6cf938000092c046000193062800016ec9488001fe3f814000092c1e2000049da2300016d9e028000125808c0003261050,
0x190260000016df593800012b6190000328c1e400004824000000c9dc200000135e15000032814220002dc6e13000211e9080001ff188c4002c2710d8001759892700002587348000134b2f8000326d4c8000421cc82000024c103000064758200005b4544a00004a3c090002b4e711800012d099000009688500002da088100002667768000648289c00247238c40013841ec1001690770d80001382868000320518400004e56010000272c0d8000b60aa08000092e108000195428600016c1c05000012b9830000321098a000048a2020002101d000003ea549880021e1ed3600004cb69a0000c842010000122f100000840482000004b8e6d0000c8131b0,
0xb795818000090bc020001965859000359c75280001350280000324792a0002db9a680000252607000012948280005b7381e0013814e62000a647e2e8009af03b04010365293600004e26760000cb2620800013b41d800032cb43600056dc40a000025ce05000012e783c0005bb8c1400004ae6460000cb580d8000125ab8400032a09360002deb23800087a433600048e538d400009a8612000196ce7300016de40d0000120900000032794be00004e561b0000c8b1228000b62896c000091488000056c525b0000245220000065150bc001f5434c40010f3a70d0012b82149800012d083800032924260002d824bb000024130000015afa004000091c0440,
0x4d0a810000c9e4098000130404c00009828220002dbca750000272d2a80006512098000093a810000191720600016f2d0d800108fc43800009828220006b44a2f0008790f3100048ee13e0002700e4fa00004d0a810000c9e4098000130404c00009828220002dbca410000272d2a8000651210400009cb436000193f031000026be280000658e9540005b828220006b44a2f000879c23600048e3d9740027031c00000048a20000002452010000b6be0000000914804000192fa48000026ce7a800064cb878000094a8140001933e0a000025a214000108cc0b0001cc2a4c4000fa8f6d900002525050000657b0640005b7182000004e2619000027150d00,
0x135bbf80003224cf000004cbeb40000c89426000013b3958000322814c00004d6efe0000c8a1028002a2001740017a2ecc4000d1c76f8003d013f360000128798800009919a20002d84262000025c4728000124da5c000092700a0002dcb6050000272b0d8000657b1ec0005b5d9ca00004b064a0002b65c720000124f394000092940a0002ddd2fa000026787d800065751e40021e448c400123ba60200002418038000128f0240003221c400002d8e02200021285408001acbe00800009bca28000192fa4a000025ed34800064cb898000093480e000192ec0c00016d2a05000108cf82800009688500006b3302c000a64a931000585231b00057b098fa00,
0x2daa60b0005e8112e8003468783c00009bc81e00004de61900016c93078000137903c00009bcc320002d928540000256f250000650c840000099389a000194344f0002b4a403800012e283c00032b88700002dade4a000212192780015a5281400299020ba00161234620012b9fd020000122e8f800032144a600004d8a180000c8761f0000123c010000841493400004cded60000c86c2b0000132f388000321b480000d1a2e62000730001d0000134c47000009a646a0002dca0a1000026981a80006528b78000097945e000196c05600016ee25a800013b087400032c50760002de4c56000027651d00015b719e00021e434c400123814bc0011720749800,
0x85581400247064ba00138224620012b9fd498000135bbf80003224c0e00004ae6c70000c89426000013b3958000322800e00004d6efe0000c8a1028002a2001740017a31cc4000d1c76f8003a7133028000132ba580003273da000004cd4f20000c9d040800012d08a0000329a9e40002dc326d000025ca2600006535b480005b8689e000d1a3462000731df2c800013758640003224c2800004dd6190000c8940280015ae7958000099792c000193a03100002609258000650c94c00009b11a4000194344f00073117310003eaf12f00040a0990400004d92910000c94536800012e3138000325188200004db0af0000c9524f000012e3bc800009858da000,
0x965cc000016e2a1780048ef81b00027043cc40026b84238000027627d0000646fa88000099b93e000191c0260002b6f220000013b13e80003237c4c0002dde6550000267a1a800064148800005b470fe00004e22760000c91d128001adb3b8400009c40aa000196d056000a65e23600058462188002eb1dc82000049da450000c8a20c8000139581800009cb0360002d946a4000024df2f80006550a180005b2a84a000049b6c5000024df038000b655814001cc06cba000faa1ea3000024f904000064588180005b3980e0004214013000025d407800064ee1e400009794da0004214207000024c1030000645520800009a906c000192f02c00016e30188001,
0x957a200069a5f03c000048361e000024392e8000b66f81c0008411c7a000048d8ae0000c9ee8380001306ba8000843600e0005689c020005eaae1e800012362b800032835d40002d9b0070002104d0f000013ae234000328a88a00004cf0e0000210d30380015a290080017aabd100019eafa0c0059d52c4300001333c300003216128000048d6030000c888020000b6038100000905800000568b2eb0000266977000064380000000921a2a000049100400016c71110003eaf99b00021e4350c00004ca2140000c8a8028000b77981400009bd83200056b8ca10000264e09800065281e00005b71e2600004cd5130000266b690000b714818000097e4220001,
0x9c0070000cab80280001334050000327380a00004decd9000026f73d80015a6e81c000d6aec2e000a888288000e3d782d8000120d974000323800e0002d88eb80000245b0f000064290080005b355120007fe4255000025520d800012c88340003254c560004233e28000025b9330001adae0e00021eab43c00004d38720000ca64380000b6c086000009a70e4000194c87000016d9f330001fe2880800128355da0000485ce80000ca3c48800012c099800032901240005689402000358de0380048f574a8000097b4ac00004eb8f50000ca0c7500010825008000ad374c400004c866c0000c81b0180001245084000320e4ba0005688a02000358e00380039,
0x5daa400270105100018a2e422000024a813000012551f00005bb042e000421b113000026f21d80006590b40000098f124000196b313000026f21d800065ae0e0000ff3900e00094576a90007d43f0b80001269ab8000090d0b600019302320000261a570000641a16c0005b67c4400004b220d0000c95b11000012ae02c00084688cc000bd5801700068cd86c8000138e8e000032d89f40002dbda0b0000240f4f8000650649c000d6af02e0007f9c607000c504044000aa4b981c00009ae05600004a8af4000025a1248000b64e0b80000973970000569be0700035aba3d800013aea34000328f07000004d9e92000210de0380015b5d85c001f51024e00004,
0xa0610000244d62800064520140005b75c1e00056cc2b8000732e4490000128810c000321cd1c000048083e0000c9047700015b9906c000d6c28740007fdd49a0000241195800065818680005bcadc2000048232b0000cb020d0000b79606c000ffbc8d800004c52120000c9d1388000124f1e8000329916a00056e141a00035ae97e8000123e0f8000324123a0002de001a000212f00c800347999d4005f6d647000c1c24e17000024e3038000135fa2c0005b1001200004b640e0000c99784800012d8838000326605800056a88ca0000263269000064c10b8000097352e00019324680005eac10b8003466c3c8000097e9e400004c332900016ce403800109,
0x783c0005b2500a000424cc7c0005eaeb5a800012e3bb8000099982800019138ee000024aa02800109b1074000adc1cd200004b2e0d0000cb651d000250e403c0017abcc320019ee4a33000026017c8000655b85c0005b38c5c00004d24330000c8d2038000b75fa2c000ff1008c00004a8a830000272b0d80006545bc40005b65c1a000422960b0002b5a1140001fe20a20002475dc8c00004a8eb800002447010000646d2940005b6d41c00042296a500002553058001acc18a0001285f65600004a9f2b00002550058000b6b9b6c000095d81800056b4466001217581d0000124e3140000921234000191560500016e628d00001331850000ad73a3400004b,
0x65d000878bb608006cd8e9ec0000975c9c0001928c0c000025b407000064e72e00005b53a5600004a9e0b0003ff660e8002518a96000151b900a00004cb6ee000026660a0000b7b207400084c405800004ccc140000cad4298000b61c0f800084d7c3a00056e2a3b0005eaeb4f000012ea03c00032251c80000493a050000c9c73c80015bb3074000d6c0e4a00004ba80f0000c894720000124e8140003271cf200056e101a00035b632c0003eb790180000982422000194c21400016c9502800108eb2d4000add903a0006b60e1a000027651d0002517986400671c906c00004b2e2c0000ca0f088000b6e703c000849702800056954620000260f08800064e,
0x3b4000097382200004876860000c9d52680010948858000ada1c2a0007fcc725000026e2000000137406400032c48760002de581b000213581c0001ad49858000ff999da00004d22160000ca680a0002f5409c400485add1000004afaa80000c879010000123797000032905a000056cf51c0000269b0b00006529c700000997c280001952a530002b683388003475d85c00cb0b11a40457266e4b000025f33600006486a2c00009101100001956edc00016df03600010887988000ff0b4d800004800120000245b7c800064fcc2c0000984946000424866c0002b4191f00001346058000320e886000049d0230000cac9678000b6fca8c000d67c0d80007f8f,
0x3e0000c86b1e8000b63c840000097ec220001939c4d00016e417b8001ff51058001289d13600004c86130000c8796c000012e713400032905ee00056d421600035a751a00048f31a6800009b88b800004956050000caec0c80010950858000ad960680006b50271000d9aaf2f00001224008000321bd28000048d63d0000c8792e00015b51058000d6968e40007fcf4a8000026e24b800013760640005b9682800042536f7000026e24b800013760640005b960280004253816000546833880053359b18000094f18600004b6a4700016c5b560000123a8f4000ada6c2c0006b50ced000024557680001272b180005ba682c0004250e1500068e550b00001343,
0x5c0048598dda00004b6aed0000264e588000b7528580008497d2e000048b63d0000ca690a0000b74d8d400128aed6000004dcab0000026ec2b0000b66e01c000845e41800056882350000252f1a800012c91a00005b5b018000421b6070002b455010003475e05c00314b2c680000492a9a0000caec710000b60b9700008440cc200056b7cf700035ab326800012df3dc00032a842c0002dcb034000212b425800013b09d400032c790800004dd83a0000cb241c00015b51058000d69487000004d28330004a2bb0a00001255984000323700e0002daf20c0002104119800012b60300003236c0e0002d8aa020004a2bc0b8008676c1c40105f9acb400004862,
0x70002b576060001ac208b000009a902c000195b67a000026dc0c000108b7030000ad37c0e0006b0aa020007d6b666800012bb0300003268a3200004b06280000ca374880015b6a860000d6a6962000048b68800002449010000643a8f400084b503000056d3616000732bd0b8008152aab000009739d0000195441600016ed43f8000138820000032739d00002dd4216000212d50c000250bb228000095f018000bd55a5c000024e603800064909840005b871ee00042548160002b6cc6c000012e713400032871ee0002dd4416000212ce0c0002f55b08c000097ec2200019344110000263748800108e72c4000097549a0006b522160003fed5378002515e8,
0x800032474880002dc244e000212e235000013b286800009d9c3a0002ddd4060000260919800012b41a00003282c22000426484e000024ab22000065959640021ea3864001239d68c0009c14501800013b387400032895980002d844bf000024831e8000641910800009258480001957015000026dc290000655f85c000ad94c2a00004d96330000cabf0b8000b72d4840021ea3864001239d44a000025666300001357a200005b099c800004990060000cb2d5f8000b616938000097389a0001940a270000259906800065100480005b7bc2000042418a40007d68b1900043c76230004ae519aa0077746822000026a40b0000656d8f400009b7030000421ca0,
0x16d466a8003471902000009d9c3a000190e4ad00016d100b8000135005800032200080002db700e000212cc0c00015a8b32c00009130c60000489c8a00016d1f0c000012d6214000095cc560001935e0e00021122048004e0c20a0002999b4640016115ed80000266129000065182b00005b1763800004cbd170000c8644b8000129425c000094e24200094308280005466c1d800013850bc00009bc832000196461b00016f0d1d00015baf0400000957816000196121a00016f605f8000123f8680000979020000192a60b00016d409180015bb2a3800009bfe4200004dc4190000cb040d000109b3874002c26045000175cdc32001214b00d8000125e01,
0x84a0ce200056912d0000359be95800013030440003277c960002dc9c13000212cb3880015aeb84c000097a0d6000190f25c00016e655b00048e7f964000096341a000196c438000026ec0c800064c60340005bd911c0006b0d2b10000246c47800064c3ac4000091e43c0001905ee800016c6501800109aebdc00009c90b2000190bc0300016f6301800013b207400151640b200004ec41d0000c85e8e000012208b000009c18340001964e1b00016ef22b0001082a808000d6d703a0007f8ccae0005e991560008b880b2c012c68585000004cda320000c8af14000013360a0000099b8640002d960230000268c19000064a288c00009a284600004d1a32,
0x257d1600006541aec0005b2816c000423aa5d000024041f00006570be00005b984a4000421143d0002b611268002f4c38e400009c4876000196ba1d00016cee3a000012a28a000032b24640002d96423000213580e80015a798200015165c8a00004c1a6a0000c9be1e8000130513400032905ee00056eb01d000358f2040001fecc2b0004331b41e00004bea6b0000ca558a000012e4040000097241e0002dc826b00021017138000130904400032908260002db7613000025c60780015af71ac000d61e4b8000d1cca13000025df09800012f20400005bbb1c4000423a06b0002b4792e0001ad429c4003143e15400004c8411000025ed080000652184c,
0xffc4034000945d88000002577330000641c33c00009a95800004265a1b0002b6e20c8001ad8615800247d89ee00004a02aa00002597480000b78906800084c9c3600056dc41a000026ec0c8001ffb1bcc000094cc540001928cf400016cf404000108cbab0000ad17d960006b6ca1d0035f614420000138f06c00032bc0320002de243b000213640e80015a801d00000951450000195923200016cb211800109af874000ad41520000d1b2002000026c00b8000652504c0005bb30a40004205e8b0000244c01000064070800005b0d87a000946be1d00054504480002f4c89d000009d903a000191ee080000276547800108cba3c0000966158002198be0a0,
0x26c819000064583540005bc3834000425ca89000025e61780006477a380005bc3034000425d28e0000264317800065830680005bbb19e00004c8e2f0000cb010d0000b77806400247cb8ea0022e6b890000024fd6c8000137b8e800009c487000004e663b000211990680015a2dbfc00009bb1fe00004e187700016d97068001082e80c0017a3fc5c000048ee1e0000cb0c0d0000b7920e000084bdc7400004e2438000027331d8001fe3680c00128620a400004e48380000c940050000b77b8e800009c487000004e663b0003585f018001fec903400270410100022e6bd0f0000244a18000012da8ac000324f8cc0002d8a2b00000248d2d8001ad9286c0,
0x17a91c5e00175ec3020000248772000064583f4000095e4ce00019344d50002b72e0d8001ad83164000ffb84f000004942960000c9d73f0000132393800084c943600056e201a00035ae84b0000137506400032c54760002d952620002104b5c8000138a8ec000324fcce0002d90a5d000210d9630002a38f374000098945e000195d41900016f101d800109919dc00433d9cac007c93b228000026c91900006457bcc000094291800004b42230000268a11800013468c80005b689aa000943b480000025d018800013270c00005b7802200004b9c300000c9e618800012f684000032a0d360002d8f29200021243178002f59686c001a3c30ac000e65d44300,
0x24852e800065150c0000092f540000194842f0002b7050d0001adb2874001f5c8e0e00004d06810000cb060d0000b7ae0e000084c9cee001f0de432000024b07a0000653b02c00009a182a0004260e8a000024531e000065388540005b56c160004202eff0000265e28800065418540005b01000000422ae9f0005470e1d000013882e40000937cbe000194244e00016e42178001099386c000adb88320006b62a1a000cf760580000124b9440000997c280001914c050002113a5a80015b70a7400009c3434000195ec190004a1c7388000127c32c000327401e0002dc4117000025ce0780006511848000d68382200004b9c0f0000ca557b8000b7160c400,
0x1e9b8640022e3f2280000266c14000013368c80005b7e8c600004d5e720000c9c533800013709dc0003277ca200004de4560000c9e17b80001328b9000009984a40002dc8e2f0005e9461400034745324000093bcc60001908263000024492f00010833800000097c102000190dec00000272b720000647c18c000092405400004a782c0000c8a22180010880b2c001f5514500010f5188200102a19168031668386800009c9cee000196b81b000027140d000065b2874000adb910200004ce27e0000cb0e0d0000b7b1204000099c4fc0001961a1a00016f630e8001ff8f1f80000971e0e00004b820f0000ca09258000b7240bc000adc34340006b6bcb0000,
0x6d6e060001fead06800009ba4b20001925c44000026e92c800064978a8000ad57816001b330628000e3e6d050000125281400032bc03400004ece3a0002114a0d0000137496400032530ee00004e0477000027144e8000b6ad11000009ba45400004de05900016d5e058003eac10a00021e9b8640030fbf0bc0000272760800064220d000009b002e000192d88800016cdb530000127301c000ad12c7000004dd0770000c9670d000012a602c000325e58c000e6308280007d66c120000126d90400032d782400004bd6100000c95e058000b78486800084d80360000498c060000c8db038000b67a82000084d94fe00004abcb90000cb670e8003eac08a0002,
0x93b908000048e0030000ca23090000b677a38000add9c3a0016151a32000bad816c8000129c308000095ccd00002d8b6770000254a15000064da8ac0005b4a0d00004217ac20002b46b0980001307844000328782600004bfb02000025796300006503844000848c15800123d16320009c1832d8000123fa4c0003270c8a00004d66db0000c9c904000013b2874000328992a00004d980e000026db0c0000b7210bc0017aa2864000d1b08280024a9dc140000133605c000093600e000192dc0c00016db5158001089f000000091e5b4000192f82c0003fd4a0d00001374964000325316200004a5e0a0000c9b9070000b6b62b0000096b81c0001926e0a0001,
0xac9190008b8fd9dc000093898c000193887200002528908000658a2740005b7807e0000482a9d0000c9e165800013148bc0015152050000bd514920000265123800012380f4000320ca420002dd9c68000026ad198000656a14c000d69841200004b5809000025b3070000b76624800009b6ca4000e6286280007d68d410007711b8b40124b3a51000004ae6680000c85b940000123fb380003299a320002d8d6130000260f088000650f04c000097f42200019460ac0005ea8e19000346c00e8000093f64a000048b6030000c8ff04000109af020000092d40c000191cc0700016c4e260000132f45c000add800c000049b6070000c8f5040000b7b2a400000,
0xc153a00004aa60b0000cb0d2c80043cd00a0002479b8d800004c524f0000c9bc34000012b9028000095b8d0000193682b000211ce898000133e93000009a142a0002de289d000211e02c800013790ec00032c093a0002dbd26d000879481400048f640c8005007e05000004cd828000026c8190000b6fd04800009d951e00019318ae00016c1005800012b9a280003205c1800004b2a8f00002598068000b6a7aa40000913114000192ae9f00068da214000399360a000009b223600004b208e00002765478000b62fb90000093980e0001955e1700016e774f8001083687400009199940001943813000025e109800012f50400005b8b196000faa8a2800087,
0x77158001085a818000ada59060006b060db000025b974800065498580005b2d40c0004206601000c51ce26800a0109844010da8edf004f22e2e620000257933800065708e400009c48ac000195e0190002b5c351800012732a00003271e3e00004eb81d0000ca24048000136c06000032accdc0002dc882f0007d5a21400043d452c4000096411c00004eca8f00016c5f5d80001255a900000947cc20002d8da1d00002466650000650e18400009955ee00019458cb00068da11400039945a08004337785000004cd843000027310d800065ac26000009d74ea000425d2a40000249606800012af02c00032494140002d94a050002b6f0058000120aa7400032,
0x142000004b8e0f00016e312680077106bb4000093a9da00004b008c00016e2a09000108ed21c00009100b800019022db0000244b2e800108380f40000958c5000019330ed0003fe1909000250f1840001f5735ac00004c54120000c9d819000012c02300003233118000048e03d0000cadd388000b754348000d689c240007fbba100005e9ce268007710920c000092f8e600004e86380000ca935f00010914848000ad769060000497c73000027431c00006549af8000847982000056c2c2d00068dcd2a800012b9118000323040c0002dd3038000026b1198000645e0180005ba740c00004d3c160004a02250000012163a8000095c8ce00004b16290000c9,
0xa080000130b0b40005b84c22002a949e4d0040d9c2580000138586800032d2cea0002deb884000027652b000013b3074000d689c240007fbb8f40000261409000064f29380017a7513400004dd675000027410e000065799d400009bd83200056b8c0f000359da1c8000137b06400032d088c00004cf5100000cb4b41800013ae9d4000d670c1e0007fbb82d00087a31268007c30641c00009d357c00004eb87300016de4080001090b15800009c50f000004dce750000cb4139800108ee040000ad8982000004c501200068dd4030000124f98800032385160002dd4c87000211db0800015ae2b68000095890e000193b01000016dc7078002a318040000097,
0x4200001942a10000026167a000012ed840000328a0240006b41c420000251630800064670c80000942046000192c6f40002b615090001acf0360000091e5b40001919c2b000024155e800064b1bd0000ad760200006b44a4b0007d61308800629270ac00009574ce000191a2c600016f4d148000121220c00032d70e60006b3c8100003fe160e8000137595800032c514e00004e8273000211dc0800015b13040000098a0240010f41d180000275c190000128817c000323b5960002deceb6000027680e8001ad12048000ff7681600004b3c280000ca6f790000b6670180000942046000192c6f400035a14090001fef00480000978c200013842412000025d,
0x7800071f36b50012746a5b400004ac4d50000c9e5080000b71995800009299d80001954cd200016de3080001091c04c00128821aa00004d56560000252004800064d68380005bb206400056c9013000359d82e800012ae99c0003245d6600004b5ad1000212450980015aed840001cc824220019ec60010000248a1e8000643409000009d7954000191f8ab0002b5dc080001ad220c800009b2dae00019048da00016ccd79000012b1354000ad768200006b48e130007d60853800013a0a0c00009d70e60002dc6e13000211e16d0000121f25c0000920d7a00004836000000cb13400000b6450f4000d68c8260007fbc810000732090880081518bd00000979,
0x4600004c669100016d623a000012cb034000324d0560002da9e740000252d05000064cb1980005b55c160007fac670000026d20c00006524a540005b20cd800004c84130000c88a670001ad0b0b4000ff42c7e00004865210000c8e9118000b71c354001a35901800004db6cd0000c8ce118000b7199880000912d8c000191982300016e38168001fec20a0004859b01a00004a5e0a0000c88a4a8000b7198b40008458850000569d8ca0000247a02000065271340005b16ce0000048f4040000ca4e098000b7ac234000ff8545a000942c8870005450a40800013328d8000325e0180002da6a0a0002114c84000012b9030000324bc540002dabc0b0004a183,
0x88000b6b10fc00009bc0e8000196285800016c381f0001092d260000ad4e9ac00004aae0b0000c92d6b000012a782c000324d08e00056b2c6600068d631680001335018000094812a000190652100016e381680010935c140000920c08000194921300016d1315800012450100003246c120006b3b82d0003fec5190003eab20a0006483a88c00004a751800002593250000b7560c8000848c85800004b264a0000caab190000b7198b4001285159e00004c702d0000caa66f800013a0b68000324c41a00004af849000212371680015b53a1c0012851c9a00004a760a0000c953058000b6c9928000848cc5a00056ac42800035a6e7800071e758b400009418,
0x7faa84d0000252f05000064a2934000094b4140001928c280002b5b7320003eb010a000009550c80001947e070000244e01000065a51640005bbac74000422986c000025e1348000646097c0005b6c4c8000946b8f5000ee2c20e0000122400800032330380000488a1c0000244c010000b66721c000d6b0d4e00a302e262000025c9360000640518800009710c400004ba66c00016c112e800012f39b000032260ba00004bc45d000025f3360000b64fc08001a36902200004bda300000c91f4a8000b6190f800009a3c66000194b52100035aac190001ff19254000095d0180001932c4600016eab19000109198b4001cc5186400004c662d000026c54,
0x80015ba4870000d6a987600004eb82b000027150d000065b387400084d1038000569cc8b00035aa7438008662807000009ad82e00019198420000251776000012f84440005bd34380004256c3a000026e327000013060440003208dee000048f01e0002135c1c0001ada5870000ffae03800004d72170007d4ce6e800012411740003277c6c00004d30a00000c9f058000012051740003290e220007f9b6070004a3490e0002a35302c0000903800000196ce1d00016f0301800013b187400032c28340006b5c6390000275c1c000251a5870001513580e000bd550870015ec568c8000129782800032685e000004d3c160000c92f050000b6ca8b0000846885,
0x4eb251000026eb0c800065ae8e0000ffd24380009457a8b000544cc1d800013ae0e000009da03a0002dd7e1700021344430000123c07800032a4cf0000048f01e0000ca957a8000131813400032944a40002dd3a450000269e0b0002a35e85c0017ad182e00004e8e1c0009c0ce03800013a487000032a985600004e2a1a0000cb670e8000b7718ec00009d707000056e881c000358e6458001ff5421c0057b13cb000004de4560000cb490e0000b75ea2c000843285600004b3c280000ca6b690000b70c878000091986800004e8c1c0000c9c8278000b660914000841b4800006b4dcd60005e8cd86800012ef8f000009260c40001948711000210e103,
0x1ffa7070002ebb8c6600004d58170000c850438000126fa2800084c443400056de0af000027100d0000657886400128d1d5e00004e201a0000caeb578000135014000032c1c340002dde61900035b4a388000137886400032bf8720002dd8417000210cf0380015a2497c000099389a000194a23300016cce038001095d85c000ad1590e000048b2020007334e01000013751d400032d3c3800242eb84d000026cc19800064e0948000098f05c000194aadb0002b424538000134b0cc000321d01a000048d23d0000cac3538000b74b0cc000846f14e00004ca2330000ca05170001fe3c87800247d747000858ace4d000026cc19800064120780005bb8074,
0x194462e00016c2409800012ec0b4000328105c0002d8be1e0003fecc538000121207800032b3466000d1b4466000b0ae05b0000136185c000323398e0002da6a92000025b51580015bb3074000d6c54b00007fe8c98000024c320800064f4a6c0005bd983a00042606500000262b55000065840680005bd8cb00009469a1a000026701a000065621440005b128040004219c870002b695198001ad6129c000ffd3c38001c7dc47500002746578000125eb9c00009141140001923e41000213140d00015bb2874000d6d1db800004ec81d0000cb070d000013b28e800084d35ea00004c40d80000cac20b8000b66781c00084124e600004d76170000c856010,
0x12e38bc000328646400004998230000ca1a1680015ad09840000971c5e000191982300016e1a16800108d104c000091e026000048f20400016db5098000123c04c000091e4080002db6c0e0009c04b2e800532f99b00052945da0000048f0040000c8121c000013a58e000009d30760002d826b2000026a41b000064bd17c000093184e000192f82c0002b46e1f000012450f4000321bc78000fabe06c0008784b6300048e8d4080134149cc400004c866c0000c80a900000124117400009788ba00004be66c00016d17630000128d408001284b03c00004d9a330000ca05538000122929c00009381520002dd2cdb000359846d0000134b0b400009918260,
0x48901f0000c8150000015aaf1680000905400000192beb8000024a54d0000652fc640005b65c46000049fe8f0000c94b058000b6bb030000846889400004b680e0003599816000532f39b0002c238a2000004b662b0000c8501e8000b62f9000008473c220000484a110000263c268000642f100000847408e00004b1e460000c95771800012c21280008498976000049d0080000c8b5420000b6551f00008498d340014c9b262000b09f086800b9a41174000097881800004aa60b0000c9a1118000130a9080000933c460001942c2d000211a24900001301018000094144e0001942469000211b525000012cb118000326d81c000fa8aa5d000879e70880,
0x64c40a4000ad4e89400004b0e4a00002588148000b72a0a4000094d414000195cc7900016dd63e0001092aa68002c2260c400175bcebc00169179338034ec3b9880000990cd80001901441000024eb568000641b8f8000090e844000420c024000024ea5680006430b8c000095d54e000195985c000026cd49000108440f8000091c07a000195989200016c891e00043c729880024790c1e00004bd0dc000027030d000064ea03c0005b7a42000056abce40000250b6a800064afc64000096b1fe00004b642a00016d9707800012ed8b400032590180002daa60b000211b11500015acc0b000270388c40014cc8c6c0014a41106000012da038000320500200,
0x4a26930000c9b3080000131c04c000326d08c000d19c462000731c457800012db038000327a02400004c0c110000c9b6070000b6f4840000d691c4600004c342d0000ca484c0000138a2e400032b48fa0000480c1f0000cae60f800013749e400084b4d26001239a2620009c1d33600090aa898800009710c400004b926c00016d5a1a80001368b3c000328640c00004866010000ca12188000b72492000009560940001949c1300035a1a2c000013749e4000324de1e00004b1a660002123707800013180c4000328e05a0012393e620009c1e24b800012eba6000009ba5320002da56450000246d200000649c8e000009ad5b60001930e4d0000244f1e800,
0x123016c00084aacb000004946050000c8f5228000b60b27c00084ab10e0014cbbe6c000b08e53100139c99988000097102600004a3e090000c9a101000012ba83000032630940002dd5887000211a22680001358a5c00009ac94e0002db6b0e000026d157800064db038001cc394c4000fab93030000249b0280006475a1c000099b5a800042342320000256b060000648c8240005b93826000423ba230000261a168001acd103000009d05860001936a0c0000252951000012cc834000324ac140004214679000026f73d8001acdb038002eb364c40018a3a66c0015ed4a118000130d0b40003258c5800004b42280002118514000012ee1b40003261826000,
0xda0c2300021247178001ad0ca4c00009a9864000192882800016d0a118001090d24c000098a45e0001946e180000251807000012900240005b8e05a001383e66c000a64d1008000130180400009810220002d98209000024ab028000646107c000099ddc0000191d8130000260d088000650f034000091b80600019440120002b4ed228003eaf81b00021e3503e00004d76e00000ca19030000127909000032510500002da14230002121a1a8000136824c000328dc1e00004c60310000ca3816800346f11b0001cc38866000048a0020000cb3c440000b75da24000845887000004e981c0000c98548000012c38a40008458d2600004e92890000c83b700000,
0xc8b988002477113600004e1aff0000cace668000b6ba038000094a414000192eab6000025d61680001310048000321b8440002dbae7c0002b6c211000012eb1f000032b0d4e000fa9306200087a4331000013231b0004d75749600004c24310000ca191a8000132d8d400009971c00002dc34210000247c0200006490084000091f00800019242090002b6375880001290024000328e05a000fa95262000879e2478000123087c0003291c5e0002dc3211000025bc08800012df83c0005b4ea520004243409000026d2498000651b8100000948012000194702d00073091310003eaf9af00045c6b4ce009f288811000025c7008000125b8940003258d0e0002,
0x3c4bc0012b93f31000012e21e4000092940a000195e079000024a4028000657887c00009c191c00004e88550000cb150d000109b3a04000091cc06000191d8030000250004000109b40e8001f5448c40010f3a674000026ea3c8000649c9a800009824600001927408000024cc11800064edaec0000932846000193b82d0002b58378000012dc038000324a8140002daf4a70000257c1600015ac2128002472a4c40013848c6c0014014a31000012e218800009918d80002dab41a000027592a800065a48700005b5c80e00004956050000caf63a0000b7a482800009bd832000196941c000359735a800013718e0000326145000004bb86d0000c9862300043,
0xae0e00021e82422001238466d000024de84000064978a80000924d920000492a0500016cf9368000127e40c000ad4d45c00004ca017000026cf19800065338f400009b34a400056aeb1b0000263c8c000064c947000247820220013804801001400c7030023a14ea1009dcac584e0000499c070000cabe0b8000b7a3910000093840e000196941c00035974890000125e398000325d55e00004b54780000263f668000b76109c000090710200019586a70008791a3100048eef92c000098486200019432350000265c948000650d044000097381e0001934a0e00016c89580001091b83c000095cc180001934a0e00016c88580001091c0b4001f545cc40010f,
0x8f260000c94b2a80001270b2400009430820002db1e0f000025ee080000650b1b40005b9c58800004b690f0000cab789000346fe844001cc0ec0200242980330000244349000012428f40003217db6000425c233000024750f0000659e1400000978096000196b26f00002490378000128890c0005bd7070000e6064010007d6034a800013a68ec000327a0ea00004c4875000026421e8000122207800032940f00002db4e64000212302680015b2512c0017a0c402000d1c0811000f84c40e8000138296400032cf06600004b824d000026236d8000b79e9d400009bb22200004e183a00016f593e000013a70ec00032bc57200004c8e4e0000cb0f2c80015b,
0x9c14000ffc522600004ec470000024532d800065b216000270084020014cc1a11001690c803002e334c8cc0000916c3c000196783d0000245f6d8000659e8cc000090f83c000196b2aa0000268237800064481bc000099b4a600019222430002b75c1c0003981c804001f580da200004dd8770000c9df49000013a08e0000328709a00004c74bc0000261a16800064f524800009878d2000424864b0005e8210080034709844003e12f52400004c9c4d0000ca236d8000b7708b800009944660001967833000025bc198000131e0b80005bd643e0000492a050000cb010d0000b7789f40000958daa0001961e5900035b5c1c00048f078440027008d3c00004b,
0x244000025c7270000658796400128d7070001b341811000e3c230880001212a6c000098ac24000196d03a00016f142c000109751b400009744de0000492a050000ca643e000109789dc00009d34760001961ea5000027591c000065a5164001f5808220010f0680100187cc700800013033cc000093ac86000195d025000024a502800065761dc0005b9a0a600042604f3000024eb21800065823e4000095988000004b280d0000c9a36b800109ae0ec0000936882000192124300016f622c0004e0188040029981e0a00004b6e480000c8eb218000b74394c00084b9e2600004e04f9000025353d8000648f0140000946412000191d64300016cd120800108d,
0xb6c000ffcf63600004a58290000cace198000b61f07800084d659a00004a34250000caf156000012cb034000321b0400002de1e5900035b5c1c0006cc1c8040038f80e3800004adc21000025cb07800065103e4000844b844000048d42200002484718000b69e0840000906042000048de2200016d7b6c000013a08e0000328e9240002db611b000878210080048f098440061f3042200004868010000260d428000b662948000095e88e0001959c3300016e20170001089636c000adcf1a800004b4e290000ca20170000b72ab6c00084cf49600004a189000002578230000648f10400084d64f800004e9c1c0000caff080000133785400032c043400056de,
0x1e0000248b2f80001290a5400032058b400004a46950000c8177500015aba148000097549a000194829200016db57400034749858001cc0ed460022e412850035f4bb048000124a18c0003232cee000048065d0000c90759000013343b80003250e3600004b40f30004a207088002a21dc4c00009aaca8000193cc4f00016cff728001089c88400009d3876000193a0ea00016d52228000130d23c0000927934000194524f000211580d000013761dc0003277dd400004c384b000211b3828004e0130040029984d0c0021997ce30000252c14800065670cc0005b16c3c00042678890000247a1e000064280f40005b17da800004b4e290000c85b0f0000b72a,
0x780005bb8c5c000048ea1e0000cb431e8000122193400009705b60002deb8380007d6120880043d4796000009ba84000004de2200000270f6a800012cf99800032178b60002ddc2580002134a2c8002510104400151a802c001dc06443000024934c800064be9980005bb80ba00004e8b110000cb5d6c8001aca18100000914880000190042900002576750000640a274000ad680da00004bb26d000026347980043c1200400247a8d0c00138410f90000266129000065573e400009984a400019596d70002b6e126800013108b800032944660002de7867000025286a000012c5b640005bcf4a000004a18410000cb591c00043d518580024708c3c0000489e,
0xb0000254424000064823b80005b5007000004b7c22000025d74c8001ad7b94c00009c09dc00004cb6340000ca6d298000b7b1474000099b4a6000196c8580009c0210080053350280005008314000004c1a85004ef0b80880001348058000320c42200004d1e11000026a00b0000b61900400009a542c00019410010000269400800013528580005b8250a000d1972650000251e30000065341bc0005b01c5400004bd0100000c87f020000b63580c0008406444000568862e000024571e8000642fa780000902e460000481c5e00016c652000043d0904400247a402c00138062200000270f6d0000128591000032d28b2000425c22e0000243d170000123a8,
0x4000096b528000190d8200002b6604c800012bec2c0003299c9a000048b63d0000cac315000012078e80000952854000190d820000212dd2900043d4b058002470e51800004a12230000c9d37a00001314048000328fc5c0002dbaa31000359dd1d8000126e0ec00009480be0002dbcc13000025e408000065358c80005b589a800004b44d50002b61a1d8000126e0ec00009480be0002dc524f000b0826008005d751a180057b820f800004e9c3b0000cae36a000012943500000962db20002de822e0000245b0f000065a196c000098ba16000195d44e000024791f800065a5164000add7070000fa8720100087a8f20000013311bc000329b4a60002ddce2,
0xca673e0000120e08800032b0d64000048f67a00002411200000643f81000084b74a400123c1e110009c2960b0005321889c00009d983a0001948e1300016e2e18800108e704800009719aa00004bac4e00016e4e26800250ee9cc00009370fe00004cd6150000cb111d8000b7a09cc00084480be0006b3cc330000245b56000064b7b6c0005b869b60000499eb9000025202f80006468114000848a49e001b354616000e3dfd19000013600d80003298070000048801e0000c8851e8000b71038c000099389a00056cce3b0000251f30800064813b00005bb0c7400004814200000cadd290003eb498580021e83c22002fb068b1000025ad1500006407ac,
0x32d7caa0004246e4e0002b406428000137b86400032d801e0000492c050000caf21d8000b7b1074000d67709c0007f9003f0007d74340800013b307400032c48e60002ddc2ee000024325a8000130684400032a4184000426b8380004a1dc270002a23c8fc0017ad28b20022e2801c00002412100000120b8000005bc24200000482e000000cb0c1d0001acb2c7000009284c60001930428000544491f8002f571a64001a38dc9400004b02280000c8d0118000b73598c000094044e000191962300016d8446000109369f4001288e1aa0018a2bf23005a78b676800012a09f000032a1dc200004da0180000ca6d190000b7600d8000d6982160000483822,
0x87a0f4580001241080000320f09a00004d9c330000c84a010000b6410800008416840000048e81e0004a032008002a3038440017aa813000004e28580000c8641f0000b704844000840980200056d4a860014001c3e800012fa9380003258d500002ddc4f1000025a014000064be9240005b7709c000425c632000024e0228000648009c0005b4245a00004d92d40002b5d7270001aca3124000ffd0812000049d08c0000c9657c00001307a18000326805000056bb84e000359416a0000134b858000328250a0002d87286000211d62700015aa3124001ccd0cb2002198fe23000026a8190000651c1380005b0187e00042684ba000027091780001376064,
0x1282d4b200004dc2020000248110000064c90a80005bc244e000049d0230000c98f150000b64225000084c30ee000a89b2160000242520000064701140005b5213e000424523e000026a50b000065048440005b0994800042454e0000b0a6223000012bebbc00032650ca0002da3c600002126810000012c90a8000324e4ca0002da0a1d000024ef04000065358540005bbacf4000422a27f0002b7148e8001ac52180000ff66992000d1dae6f00154805008000134a858000328380200004d28520000243c010000643f0f80005b0d0020004252a5b0000244b350000123d010000320f4ea0000488a020000c8750f00015a36900000ff0c8020009452e160,
0x2b5a26a80039902044001f5a8d0c002948680100002694648000128210c000322551800004d88320000c8cf648000125405c00009b1064000191c627000210ed218000127b1140017a0ec02000d1d2a6f0000249546000013358c80003233c24000048c04000002462018000b6769bc000093d88a0009404801000546a50b0006cd061ec0000937a100001925f180000256f32000064c90b800009b34a4000192eb1c00016e5e378000124aad400009d75b2000192589a000212610a000013560c8000329fa060010f0480100091ea3430004e106a14010882d02200004d2c160000c831608000121a00400009a500200004d4a1600016e0c5180001306a140,
0x906444000195863d00002574740000656e9480021e84c2200123d2d1f0000275c6c800064a18a4000095ecce000195c2d900016d810b800013358c8000323342e00004cd4320000c8ce6a80015acfc7c00009d71b200019340d40007d6120880043d4b858004ae0c8b000004dca58000027483b8000b6a1850000092980a000192444300016cf664800108c08c8000093345a00004cd42d0000266f190000b667354000ad67c640000499a140000266f190000650a3c40005b339aa00056b40d4000b0a950b0005d70909c000093344e00004a164400002495638000126c1140005b3ada8000422c46f000024950980001290824000323608a000421d6d400,
0xcb0f5a8000124416c00032b84b00002de945900054602088002f5500580038f3002200004d1e11000026900b0000b662bb4000091407a000194c08b000025f318800065338f400009b0c8600004a18770000250d16000012c0b50000326915e00056db659000024780f000064280f40005bb74a40010f52a1600091e080f00001227a4800009d6470000190821e00016c8b54800012c2128000325d12400004a54290000c964250000b710bd4000846d5d0000d1d281600073209428008b864018015040b42200004d2c160000c8314a000012a740c00032980f800004a08430000c8933b800012e225800032b8d3200056cc23a0000267e1a800065338f400,
0x323340e000049f4250000c90b2d0000123248400032425a80002da8cf1000025096a000064b1b540017aa4c2c000d1c2611002218bd088000134796800009a1cde0001912a8c000025466a80006467848000097989e000191da6f0000241a2d0000647b1140015184c22000bd5206f0000249546000012d13540003233cc800004c60120000ca34488000b6b10b400009aa10e000569da6f000024f6228002f502044001a3a802c001c797cac0000258c14800064bdc6c0005bb845c0000487c2e0000245b0f0000b7718b80000916c3c000196864d000025c16d800065ae0e0001a384822000e651e58000026ea1f8000128a11000032bc53600004c9510000,
0xc83d1e8000b76e94800270820220014cd2c11000026970b000a52638180136a0ac4a000049e6080000ca19090000b65381400084da0ac00056e285800035aea1f8000128a11000032bc4e6000049f405000024f3040000646781c0005b4604a00056e1eb200002643098000644416c0005bd28b20014cd4a16000b0a0256000012c60a4000325ee360002ddc21e00002651198000659e13c000099389a000193de4f0000264e268000651612c000adcf4660000487c1e0000cb591c0003eb518580021e80cd000004b44660000c93c238000b76dc60000845bd1e000048e2ac0000c98c26800012e09340000988db6000a8d28160005ea1254800012c2358000,
0x2c080000004bea100000ca348b0000b7821dc00009460be000196c458000732940b0003eb060c800009b006c000194c077000025c439000012e283c0005b99c9a000048ea3d0000cac36d8000121e8f400032b74a4000bd5261600068e0d428007c26204400009a3c2200004d2e1600016cc53e000013a70ec00032b8da800004a50d40000258b6c8000b7a08b8000091d43c000196860f000026416d000065751380000942c8800019694590002b75c1c0003eb060440021ea3cf000004a827c0000ca8211000013600d8000849802a00004d6e170000c85316000012fa0c4000321b84400056cce1e0000244b01000064370880005bb0e2000004b7c2e0000,
0x16825800012e7470000326183a00004de43b0000cb3c378000123280c000321d83c0002deb2d700073207088003eb500580040a2f84800004a34620000c8eb1f0000128290c00084ba03800004eb21d0000caec3b8000b78110c000096663a000196083e000024a8240000120a414000094e090000190343e00021109218001adb11600027083c220014cd28ca000025c846000013540c8000327743c00004d60170000ca6b190000b666840000099102600019216d500035a1956000012c5be4000327389a0002dc340300002443200000651513c002477f4220013854aa2001548c185000012adc74000323ac7c00004a4643000212e82f800013761dc0003,
0xa654e00004c12110000cb284200015a1336c000099dcc6000049f0250000ca5e1a8000b73c27c000ad0b40200004c22110000cb2e26800012148040003283d400002de661b00035a960b8000133805c00009a082a0002dd3aa4000c51441400067a57834000096c49c00004af8490000c9b407000108961bc000090ce50000192662b0000254124800064b785c000093840e000192ec4a00068d42140003985808c009a5cd9a400ad44322d031b2ac70880001347c3c00009c45cc000192d0a70000247156000064c307400009bc876000196783a000026f21d000013a70ec0005bd65ae000bd41e1100068e9754000013718e0000321703c0002dd98f500021,
0x9f4a00001286844000096405400019056e400016cab670000127982000032320880006b22e620007d71a1b80043ca28a0004d733010000048d0e20000c89b3b000012f41ac000322ad2800004c76130000c91309800012d9b380003246c88000a8958230005e963140003477ca90000095bc4c00004aec4a00016c96250000134b2900003227cb60000490c940000c90d2d8000123fb380003245cc4000bd28c2800068cac47000012392b400032c080a000049c0070000c91b720000b784114000094cc94000190866b0000249e9500010988a1400009ca436000196b23800016eea2b800013af0e4000adc503400123a8a280009c0ae0a8000135d85c00032,
0xb054000196b210000027110d000065b0074000adbbdd800004bd6100000ca864e8000b77f9f800009a193a000190fcfd00016f093b80043ca30a000247c605200004b620e0000ca3b68800012ef8bc000328fc26000568f49e000025e86580001388a000005b2217400004cfeb90000ca4422000012e3c200000980422000193be2f0002124b5800048ea20a000270c6d0400280196370000254225000012609140003226c3400004ed0760000c9e80d000012f59ac000842ac1c00004c76130000c9133c8000132304c000322940a0002d9e608000210c40300015a8d9100021ec6c6e00123a86140000253e16000064b7b6c000095d8940004212c94000024,
0x906000064c80240000991c260001935a2a0002b52a6d0000128984c0000977c200001903a3f00016d142200015a98828000095d4180001932ca70000252e05000064b99180005b66c1a0006b354130000250c098000128f0240005b6c4920018a28e28000cf4ad1c8000137b160000323c80000004bea100000ca7f728000b67c314000090349200004856a30000c9be9280010880960000094ec5400004a802c00016d04040003eaa18a00021e2c63800004865210000c92a1a80001338af4000324c49400004b2c0d0000c9aa098000128604c00009478120002db62490005e942140003465908c00953ce50e00db642c6c000025ad338000656f99c000096,
0x86e00004958150000269d0d80001217b0800032a782c0004255edf000025aa248000644e18c0005badc2c00004cf6150000cab82b0000124b95800009280840002dd7e170007d6fc1b80043c5686c000090bcbc0001929c6800016c922f000012a71a00003228cc60006b55e07000026840a800064a71a00005b28cc60004256e150000266205800012031f800032a00a8000425700700002501138000655f85c00299bec6e0016115e23001549641b800012560dc000092bc460002daca49000024861f8000640ac840005b2514600004b54490000c89c34000013299c8000323482e00004ad2170000257a060000b66d98c001a352050000e61584d0000257,
0x70000129592800032d24380002de183a000212f42b80015bac82000009d783a0007fb20ca0000259320800013af154000327a01200004a08080000cb5e2a8000b6f792c000d66b454001c7e3237000ee14514000d346803c000099912c000191242b0000254b3400006451814000adb8c88000049242b0000254b340000645181400084bc49a00004dde570000cb2426800012df36800032cacb20010f1642300091efa4f00001215a8c000328fd9a0002d9e5050000259a06800065ad0740005b3e02200004d46160000cb1d0e8000139f01c00009d18380002de5c550003590107000012c70b0000096441a0002da08080009c0b1118005337d9f40052958,
0xcc000195663300016ea03300001397300000ad1d8080006b364940007312058000629219c000009d10ea000193500e00016d1e38000013739d40003268c1c0002da46090003fc8262800013a6958000327a4200002d830bb000027122b0000642a3b0000d695cc200004bde6b0000caf34b0002a28d2c00029991c260068142811000026a329800065708240000991c26000193484b0000273c1c000065b51d00005b6b4ce0006b5d0080000259606800065ae1d000009b7dfa00004ce2150000cb0c0d0000b79e0e0000add88b00013863837000a654226800013a815c00032b8c7400004dfe1a0000caf30c80015a97024000096dc560001917a6300016d2f,
0x7800250874100000982c22000193cc2f00016c8002000108dc4100000982c22000193cc2f00016c7f02000108dc838001514605e00004c20110000c8b0010000120e8fc00032339aa000568fa04000359b2070001fe902c0003e18ed3c00004a8ed60000c8ce19800012930a40003258d0e00056c1611000359ef188001fee48400000983c220001939c610000273c208000134c18400009af4a00002deb2f70002b5e0080001ad08934000ff7402000004c12110000c9d5078005d71fb38000093cd66000048901f0000c8f6120001092b984000097d4d6000195e6960003fd182d8000132e158000099792c000195d4b5000211a80700015a4313c000094e8,
0x20004216c8a000026bb0b8000641f31c0005b2f40600004904040000ca48598000b6202a0000843200c00123a8c280009c0ea6100001297830000094d4d00002dd5e450000253a2500006559af4000099f17a00004d085100016eb7288000133d8400000905d3e000194fc15000212bb0b8003eaa28a00021e3ac460026be68e4000027290d800065a60700005bc1472000425c2e2000024a0210000640caf00005b45d7800004a34620002b6e859000012322b400032c842c0000496616000024c3030000b79896000247508500013819c23000a675269002162fdc10000097b820000194203100016dc72b0000132f14400032840220002dba00f000211e51,
0x8003ebab8dc0021e5165200004e883a000027601c8000b770bf80000954c16000193540e00016d17310001097407400009bbcae0001964216000024b30b000012618180005bcc4b0000fab022800087afc6a80090a661a000009add8e00019378c70000254b34000064e711c00009bbcae0001943c1d0000258e828000134f9bc000326501a000424604d00068efa1b800398b1470000090ca42000192544d0000263f6d00006498848000096581a000193546200002477020000652604c0005b4300e0000498a060000c91e670001acd8924001f5508500010f672870010cce91a800013598d400009aec2e0002d96a940000250d03800012528140003243c1,
0x4e42580000c9b9070001091d99c0000927cc4000194866c0007d6f91b80043c7508c0024758c6000004c604d0000c9be360000126209c0003275c0c00004a1a0600002517048000b71f8180000945c120001948e4e0005e9461400034675114000094cc94000195666e00016f0209000012cb03400032d683a0002de1009000025b707000064cb2a80005b8ec2400004be2100000ca43258001ad8885800009c990a00004e521b00016f140d0004e0a28a0002993ac4600242e6c87003b15fa0d00001376388000320420200004e56590000cb3c018000122b80800032d0d8a0005682e1700002664288000653b85c000099582e00004cc85100016e7f4f,
0x133da6c0003290dfa0002d83645000026622a0000653a4ac000095288a00004cb6540000c95105800109432740021e6085000123df8300000263026800064df28c0000944c88000191fe6100016cc3768000126289c000ad75da200004bbe2f0000c9ce04800012d699c000327549a00056c7e080000251504800064442c00005b91c9c0013828c28000a67561b800aa4658dc000096005000004eac8c00016ccc0c800012a0828000326ec3200004a520a0000c9d504800012d8838000328ec1c0000490cce0000ca43360002a2c00a00017abe5a4000d199c0b0000258c14800064d699c0005b6ec5c00004b0ea700002590238000b6ea824000096dc52,
0x2dc38c90000262c0900015ac99280024750850001386a4d2000a64d0048000124781c0000944c120001914263000210b41a8000135785c0003296e500002d97207000026b70b80006421aa40005b306040000487ac60000c8c4030003eb9a0dc0021e5205200004b5a670000c9bb1380001268b18000327543a00004b1e0d0000ca1e0e800012c30740000963c1a0002dc604d0005e964140003477c9f40040a3aa1a00004dbe770000c8b42980001373160000322f812000049ac070000c8c40b8000134b85800032a086c0002d98a060005eb341b800346a18a0001cc3b0460074e3f228000026fa05800012be124000321e1640000491004000210033f0,
0x1ad160c4003b892c26006e7bf067000027273b800064ddc2800009c9cee00019438b0000026391700006513048000ad7541600004ad00c0000c9b7320000b7a49cc000848787600004dc8390000cb4126000013791d400032af5160002de927300035a3026800584c20a0002ebbe85000004eac0d000025ad338000651493c0005b6ee400000484c0a000025a9338000657f9dc0005b0b65600056baa080000258f068000650f238000096181000004b1e0d00016e302680043ca38a000247d5c6e002d21966a000025ad33800064959a800009690d400004b5a6700016d3a728000123480c000323d0100002dc58120002118c268000123800c000323d0100,
0x94240b00007d6430480001243164000094a80a00004cbc7a0000ca1d090000b6ea83c000847b89e00056dc6990003fd1c04800012d92cc0017a911f400004e24e70000ca21090000b6e70c0000847bc7e000048123c0000c9bc078000b6f6840000848b20e00004bd2100000c9c1170000b7180c4001cc3317800004df4370000c965438000b674b4800270918aa00004d30550000269f280000b66d10400009a615400004d3e5000016f4c838001ff118480012878020000a8baadd00002664288000646627000009cd86e00019288f40002b5c9078001ad10048000ff7bc5e00004be0050000251704800064761f40000960dac000423780f0002b5e70800,
0x584c10a0005a4cd0d6000049de630000c89b318000130e1ac000322ad4c000049c4620000c882580000b689988000093bc48000190f6b000016d1b220003465608c001cc58c50000faea4d2003c5dde6c00001349a0c00009a8cdc0002dc5e12000211e64680001349a0c00009a8cdc0002dbe41000021229278002a2e72ac000099f0a000004cc4140000cac028800108f7040000ad714f000004d2a160000ca790a8000b75d8d000084991a400004d8051000359d0078001fef18bc001f58c09a001c7c76490000251c04800064d3ac80005b2216600004a304c000025ee77800012f90400005b6c81c000420ed26000024eb7a000064d40380005b2180800,
0x192364400091f1b1b8004e0c08a0005293309800004c8e2f0000cae4288000132213000032bc95a00004c60120000cb58480000130f2b4000098c0240002debe750005eb181b800346b10a0001cc3a55000004af60c0000c9aa270000129e028000326ac1c00056a960e0000252b06000012d2038000324e894000422980e0000257c060000641f31c0005b54d9c000049c48b0000c840540000b6af02c002702c0460014cb008a000024d84480006557b80000090d148000195663500002499318000646f8140000945c82000191c0070002b6b72f8000127f8940003236cc60002dcbc880000241f2f0000646d98c0005b9f8a20007fd7617000a64af11800,
0x28c08a00033d2c504002bde6c33000026996100006411b1000009a418800004d32c200016c3b720000137686400032c10340002de981c00021324538000137a06400032c10340002de78740000274c0e00015b95a8c002472b046001382ca28000a67526900258cee1d000009d322000004ed01d0000cafe1c8000b7a8070000adb863e00004905160000cae8448000132b144000322a43e0000491ae90000c8c72180015b8115800009bb4e8000196285800091f1c1b8004e0c002c000094e494000192f8ef00016c06930001084d9b40000984062000194386b00016cab09800012e19c8000091dc08000194981300016e251780015a89938000094a892000,
0x487ac60000c95a058003985908c001f5600ec00004dbe770000c94a1d8000137316000032550ee00004a5e59000026ef81000064d88a8000845683400004ce01a000026790a8000b6ad82c001cc2b446000fab06280010cf342680001302934000098309e0002d92c4d00002605268000130613c0005b27c5e00004c962f0000264c098000b68696c000091fd9c0001922e6200073184140003ea5607c0000991628000190240300002630480000640c270000ad9783400004aae0b0000ca791c8000132c0680000956902000194d06f0002127c2780001296128000329fc2a00004e281a0000cb5e550000b66d26c00009d7954000191c2a500035a991a8006,
0xc18a000485ce50e00a073b4750000274924800012430fc00032d28b2000425be5e000024708c8000657783800009a002a000192a849000026800a800064ad82c000adbfc1200004b640e0000c954370000133c0540003256c1600056e1277000a6584140005858c48000009b7cee0001901089000026e91c8000653ba7c000ad278d600004baa4d0000ca0509000012e883c00032128800002dc0e4f000358a5220000121d28c000322e5ca000048542500002501138000641d28c000843048a0016130628000baf1941000bec658b0000096a81800004a6a0a0000c9ab07000108a50540000996e500001929e15000026b70b80006421aa40005b55e040000,
0xa63260002b4500d0000139386c00032cf87200004e3c1a000027270d8000b7a829c0021ed5c6e0012395e30000024bd0c800012dd83c000323100c0004213c11000025bb0c800012ea83c0005b2965000004cf2350000c8b917800013248c0000323048a000e6638370007d4ea1180095cb29240000946d9a00004a384400016c92340000135bbf80003228cd800004dc2580000c910300000123f98000009219660002da444300068cb211800398c020c00009a742c0001955e63000026990b0000654394c0005bacc2e0006b4ac45000024e13b0000128089c0005b990c000004a365f0000cab830000012899800000946cbe0002dd7e5100091cad118004e,
0xa6390000094c86600004d3a350000c96b060000b6d68a8000844e4940006b2bc9e000c531b1b80067ac08a0005293404600004e3009000024b693000012640180005b2484800004a2e410000cab77f0000b651a7800009219660001922126000024b54f0000123facc000322e00c00042244430007d4ec1180043d8d1800000946c6800004e0adf0000c91c220001084901c00009990a20001956efe00016ca330000012432cc00032440c0000048fe6000002486598000b69110c001f52c8460010f6ac370012b9621b8000127508c00009d59180002dac837000024ac0d0000138f0e000032d25500002d87d210000252a2180001252914000323bcc60002d,
0x88bd0000267f2a00006425cac000844e81200004c8e130000c9a34a0000131f8240000991c260002db6866000730b1118003eac128c000095793c0001902008000025201300006470820000093918a0004202e16000026af0b8000653b87c00009c0c34000195741700016d53058001093fa7c001f52b8460010f306280012173943802afeec8cc000099682800019256e90000260a180000649d038000099246000019066a400016d4f07000013248c00003255c94000bd6383700068d80908000122db30000322503e00004b902f0000c9132200015a069a0000091414e000192d8170000244c01000064e32640005b5b9500006b03a2c0000253925000064,
0xb0580005b9ed7a000420c81d0000246b56000064c4838000095241c00004aa40b00016d99568003eb8c8dc0021e3b1ac00242ac6230000271855800013b30e800032bc81a00004c60120000cb583a80015b8127c000090197a000196103a0000273e470000133105000032b9c320002dece3a000213400e800013a3070000ffc441a00004a68ea0000253583000012d98ac00084c5034001759d623000c531b268000131f84c000321f47c0002d8a00d0000246b1e80015a1328800009a7d7e0001905a6000002522218000644b180000094404800004a444300016c9f958003ea5808c0021ed586e002d22c823000025802a0000131493c000324ae54000048,
0xe0300016c2f42800108e8214000097389a0001940a16000024b40b000012620180005b8309e0014cb0828000b0b183b8000135a15000032831d40002d92d2b000210103b8000137a0ec00032cf18a0002d82e06000026981a8000652994c0005bba5a200004ca6140000cac00b8000b7a28e4000ff9dd520000484ca40000ca7f4f800532c18a0002c2c6504002e699c230000271811800013ab0dc0005b58810000048d0e20000c89b36800013080c4000328703200004b9c0f0000ca233580015a5584c000092216000019226130000247a09800012442c00005b46c88000faeae37000878b1920000131223c00009d811c0002d8bafd000024c4030000654,
0x818000092891400004a3e2600016e0c27800398ed8b4001f53317800004c866c0000c9d0130000124a91400032a053e0002dc184f000358441a000013329c4000329fd5600004d7e6e0000ca814f80015a25858000099e82c00004d061500016eb30b0000133d05800009a0c2a0002dd76a9000b09da168005d6669c40000914a540001938409000024b90300006451028000099782800019150050002b5c90980001312848000328142c0000496616000024c3030000b70613c001f57605a0010f19c230024ab1a6a002d3cc20a00c745b182800004de4190000c891210000125c82400009924600001918206000210a9028001fee09840000919cc2000048d,
0x53000026bb0b80006547a100000903c80000191c04500016dc9278001094b05c000099c4340000482c9f0000ca730a8001094ea04000099d0a600019540160007d7361b80043ced8b4005522ba4800004e82590000cae48c000013ad87400032c98360002de92760000275e1c80015b791a800009221ce000193da6900016f60268000136f13400009bd4ae0002dece56000878ca1180048efc8b400270bec2200004c4c2f0000ca3b360000b64b1c40000905e540001913e08000024a3318000648696c000091e5a00001922e620005e9dc168003466511400009459a0000190a52a00016dc2308000128b988000327240800004c98130000ca25090000b702,
0x9c000095264a00004a3e090000c9b115000109778380000944d2600019104d100016eff388000120baec00032c24ee000e63b82d0007d735920000132384c000326b5b400004b620e000210766f800012e48bc000321f46800004d7e510000cae41d8000138e9d400084235b400004c25220000c9a72200001252098000324584c000049b05f0000c9190480015adbac8002c27685a00175e74870014a4ad1b800012ec05c000099d18800004d74170000ca862980010947b40000094804c000191b24500016dd0278001094b05000009b002e000194e207000026ba0b800065290cc0005ba0c2a0006b53a1700002674298000655005800299ce86e001613b2,
0x1000024b5638000125e98c0005b6fc4800004a02270000c95f248000b68d8380000952816000190383f00016d1d220001fee3838000094581c00004a3e0900016e3f070000128b0380000947c120002dc8e4e000a65dd168005846594c000099dca600004d2c5400016e5d2a0000133a15000009a4ca60002dcca72000024065e8000653d05800009842560000498e270000c940160000b7180c4000ada0ce20010f3b22d00091ccf308000125a8c0000092f4c60002db7e630000267b5e800064e3838000094581c00004a3e0900016e3f070000128b0380000947c120002dc8e4e000731d8168003ea6808c00a20c710400d78b043a0000272e3a8000656f9,
0x800032250c60002dd3258000024902c0000125110c0005ba8c2c000d1dfa37000730cb51800012070d000009d1038000190a05e00016de5368001084cc0c000d6a417600004ce2150000ca6356000013ac9d800032d40ec00004ed273000212812a0001ff499b40000923c0c00004d0c150000c9e5368000b65098c000ada640c00004a00270000caa30b00067b7c8dc0036633446002d23f437000024ca1b8000126688c0005b7ec1000004a2e62000025ad07000065209380005b488120005692923000025490480001263988000326b4540004213809000024f5220000127b0200005b2d42c00004bfe1600002610088000b65e98c002707785a0014c9946,
0x272f1d800064513bc000094a532000191502f0000265c1a0000642481c00009add1200042220440000248f2100006440b400005b488860010f6683700091ddb16800af659110000092648800004a20240000c8a102800109749240000944c88000195e08d0000246055800065184600005bd041800004d80a60000c850538000b63cb6800084d24b20010f1a02300091ef8298000133b94c00009a58a80002dcba4c0000263018800065329c8000090197a000194f4000000254d05800064f30000000953416000193da100002b683388003ea6788c0021ebe4fa002573f037000024ca0a8000135d85c00032a41b600004cc6540000ca93720000131f93,
0x1a36b60c00004a730600002558250000b72284c0008447dcc00004a72e600002558250000b72104c0008448412000a88ee130000251f08800012e70c0000320d20c00004876c0000212390980015a90824000ff1fa42000048b6050000246d01800064802400005b8a024000426b48d00035a3a098001fe44418000098e42600019112040005e91259000866d883800c356048400004d7e510000cae504800012d8838000328ec7200004836bc0000ca433600015b760d00000997912000049bc420000ca6428800109b02b000009404100001965a43000026860a8000657f8680005bcc8360006b6ce56000b0b391b8005d6ec43800009bfc720001912019,
0x87b576a00234eb2c10000095d4d0000194a6c000002695298001092604c000ad21d660006b220680000245b2d8000123280c0005b21c080004248ad90000245b2d8000123280c0005b20408000424901300054522590004e0d203c0000929d2c000195d4b500016e5303000012fd844000320ed800002dd2ad90003fe4c098002508b17c00009a742c000194a65f0000267f1a8000654ab64000ad924260006b2329400091c7e2e8000122d8ac0000905400000190ca03000212490980015a40a50000d644964001b33542900002575340000652982800009bd9300001952a530002b510920000132084c000321ea48000048f2040000ca455800015a912c8,
0x939c880001911cea000024951200010923938002477605a00138638820017d8eb590000128d824000322a4c40002d9a405000024c2030000648b8240005b3590a00004d2c850000269d0b0000b66db7c000090a946000191cc07000731dc168003ea743bc00009bc0b2000191ac1c000027121d8000646d07000009ae12000004d0c360000cab90b80010870b1000009990a800004ce866000026ad0b8000653b14c000849946c0006b1cc0700091ddb168004e07488c004aec64480000494a610000c917310000b772b4000009221600001921abc0000251231000109762c0000091a1560001968c17000024e103800065a6958001cc7605a000fa960230,
0x264b09800065129b40005b4aa4800004875230000c9319300048fa90dc0027076cae00004eb8580000cae5178000131f84c00032434c40002ddd808000027650e800065a305c000093840e0001969a560005ea14168003477eb540045c2ba5200004eb0580000275a3880001311848000326541a0002de963b000213690e8001ff749940000952c9200004b202a00016ef0538000126d45c00009ae42e000190a0a700016ce10380015ba0aac00009b002e000191b417000024e103800109a496400314be06e0019ebf0490000254b06800012d89240003254cd00004237f1c0000244e8b800064e3b40000096d0c800004a4a290000c9b9070001091f8240,
0x9ca074000196bc39000212f20b8000126d85c000093880e0002de8c1d0000271d0e8000139306c0005bd34ac000fadf637000878e81180048efc8b0000095501200004ab40b0000c9b7158001089819c000093884e0001928007000026af440000642caa00005b6a80e00004a1a090000c9b124800398ee0b4001f53a16400004a26b2000025aa598000b640a9800009d4114000191122600002496310000648b014000092e80c000191ac05000024ba030000647301c000ad47da0000fabb62d000878e9118008b98d20800f695901c00004d0c530000cab6620000b6a0c90000841042a00004d3a160000caad0b0000133a14c00032af588000568920e00,
0x211e795800012f6cac000097c020000a8c2c2d0005eafd16000012aa40800009568160001922c0900016db71580015a981dc000096201a0001923a0900016db715800108a5160000091cddc000192a80b0003fd40358000132a9c4000324582600004904940000c91f0480015ad5368000091d9240001923e0900016db12480067aee0b400366d4c6e002a915a370000261516800013a9a300005b2b89c00004e831a000027432c8000b7720e000009d251e00004e503a0000cb5e1c8001097906c00009d603600004eca1d00016f460e8000138e87400009c98360002de9a5600087a151680048f7db50002702c0b2000048f1240000cae41c000013a4a3c00,
0x93100c00019058a400016cdf51800012610180003246c120002d924a3000024ba03000064898900005b28cc60007f9c407000a67191b800584ef03800009929a0000190f0560000264b580000644015c00009d183800004e503a0000cb5e1c800109710e000009d34ac000195d52400068dfa168003997d9f4004d73a09e00004b9c6d0000ca908e00001318048000328242400004b904f0000ca0b0880015b4b044000093211e00004a30250000c8c9030001094cb04000090ea560000483cc10000c8c9518001094e85800270c646e0014cbb22d000b08ed11801e2eb18b400009be25600004bbf2b000025e6938000133e3e8000093f64e000195089c000,
0xc82c4000001202000000320cc2800004cec150000cabe388000b74b1c4000099c58800004d5c170000ca640a0000b73b054000ada7548000fac322d00087af80e0000139686c00032a75480002d8891b000025d38b0000642587000009bd4ae000193204700016c578d8001089602000009894240001930e12000024f865800064cb91c000ad4ce5600123bba2d0009c35216800013a98dc005002b48e00004c524f0000c92b238000131091c000098a49e0002da74090000264709800064d1824000098fc1200004c8e1300016db433000346ec0b4001ccd5da8000fa964060000251b048000645198c0005b3454800004992060000c917048000b66c024000,
0xd4a014000e62b0ad000024ee20800012f426c00032d7992000422b80b0002b535238001acc6128005a46b57000004cec150000ca5d4000001341854000329786a00056aa00b00035986148001fe9e28c00009ca1c6000192660a00016d880a8000134e85800032abdf20002d95c9d0000271a1b800064ed3d0000d64b0140007fb240d00068d593d800012f62000003213c7a00004e34370000cb517400015aca034000d6495e60000495c80000026770a800064ed3d0000844c81400056b10290007315a4a0000132e9f400009a142a00019566d6000026b5198001094c8d4000d6494140007faa20b0004a19516000c3edb8380183858a0400004a592b0000,
0x993068000b69a8ac000845650200004cf4350000caf91b8000b70d3580008455c1600056a5e250000265d1a800064a782c0005b4d414000a8b2b05000025530580006499114000093b8c0000192960b00016d39050001accb8b0003142b97800004df0370000c9fb410000b675b50003b86a56400004ca4780000caee1d80001227ba000032ca1c600056b100d0003595b058001fe9cba000009bb94600004e50e300016d88068001089ebd4000098423a0000495c820000ca112680010892828000ad66858000bd2aee50000276b2b80006505428000090a8b4000194224d0002b599068001ac929c8000099d10400004df6d40000caa529800108cb834000a,
0x92cd0000048a08a0000cb2e3a8000b68d8240008493426000a88fa740000275f3a8000648e8240005b910b20000495441000024eb1180006464910000844641200056c8e130005448d25800012eebc8000323a5e80002dc9813000210875980015a8829800009384c2000191d2f400016c87020001092284c000ad4896400242b482d000025e616800013148bc0005b6fc1e00004954440000ca046d0001ad2604c000ff434a600004dce53000027643a8000b72484c0008443c12000e610e130000247a3a8000133b14c00032992280002dc92130002107b35000012dfbf000009ba5320002dc861300021088020002f48eacc0038f69c4c00004a06080000c,
0x5e0b8000134e8d40005ba0ce2000d1e6a37000731f8168003ea7585800009a182a000194bd1700016de009800012e0044000098ec260001939e4f000211e40a8000134b05400009a742c0002dbd2df0000242a51800064fa040001f5338460010f42aef000026f02c800064f243000009205a0000193d038000025bb1c000013001b00005b7bc2600004bfa1a000027591c00006500044000847d020000e619a230007d616168008b98c9200000946c880001912444000025a72400006451834000098b556000191debf000024c12280006432b240005b3e4c6000bd1942300068df916800399abb5000dcf5205a00004c44ca0000cb2e3a8000b68e82400084,
0xec2a00004d76170000ca8f0a8000135985400009aec2e0002dd40c000068cca11800398fd8b4001f5d5da800881a8c6d000026431e80001297a5c00032844220002dbd21000021247098001ace0a400000963d98000190b4f700016dd01980001350058000328142000004c86130000ca8f358000132a8cc00032a802c00056c184f000a673a1b8005850a340000092ae4a00019054ba000026e65d0000137b0640005b7546200042074100000264309800065500580005b8082600004bc013000025e9080000b70928c001f5ce46e0010f42a2d0014a4ae188000131d8b8000328a49e0002dcaa060000251f30800065319b40000995ce4000194f46d000026,
0x63800065482a400009af4e0000194b45300016e967e800012f8040000329d0e200004d0c53000212990b80001341ae400009a142a0002dd3a160007d4cb1180043d0d0b4004d7c641000004b1c2a0000c91b07000012b90ac00032488120005692c5b000024874a0000644f8200000928cc60001921ae4000025327100001230aac00032640540004222e6200087a191680048e65438000093bd1c00019004ea00002425200000640a00c0000965d200001903417000026972a000064e48400000990c5e000424e8ec000025d5188000652e9c40005ba193a0010f4282d00091ccf438009af8d28400009d2550000190464e0000274150800013a4aa00005b0,
0x85a0028063882005181445f8000130593400032cae4200004ec41d0000cb2c2c80015b6fc0c0000963854000195de100000267f3f800064413440005bbfc6a00004a64c3000027240d800064b88300005b6405400056e12770009c21a168005339a0e800009cb8ea000195bf030000258e1500006577a240000944e0600004bfc4b0000c91f0480010841344000adbfce20000482ebb0000cb093b8003990c8b4001f5cd50e0026b95a310000263f60800012410100003290026000423be160000267a0a8000655f9b80005b7982a00004d20160000c82c520000b6f699c000090783400004dca770000c82860800108f804000247340460013842b030000245,
0x8e0000122745c0003271e4c00123ea4370009c0cd8180001212498000324c04e00004922050000c940020000128902400032929a00002db54630000250d350000131d04c00032220080002da24090002b5b1248003eb9c8dc0021e3a046002803f68f00002596650000642db08000092ce5400004d06150000ca9d4200010835858000099dc68000194bc7200016cef6800001255984000323e598000e61a0230007d615948000135d85c00032a65b600004d3a160002125259000013ae160000329648a000049867400002500138000b734b6c000095da4e00019526080000275e2a8000653d2e400009d80ac000194fa150002b6a3298005326588c002c286,
0x6e000e642a2d001170b2118000139ac980000934a4c000049ad22000025187d00001386c880003248084000421af26000024db930000127301c001513b446000bd66c9e0000271082800064a023c00009654ca000420583f0000243c2e000064559840005b2d4a600004deee90000c8c5030001ac19984000097409e000194f4170000265e1a80006541854000ada59b600004ca4330000ca830a8000b74ea90002eb340460018a6a637001401f81b8000127408c00009d4d180002dbf437000024ca09000013889d800032ca1420002db9d1c000210240d000013a287000032c7c3800004e10760000cb2f5080015a15848000096541a000193624900016dbf,
0xe800065b5ab0000d65ac180007fb2c2c00091d3987800012bb830000324951a00004d2c330000c93a050000b6b58a4000d61d8a600004eb8ad0000c87d568000126290c0003243c120002dc74d00002108d590003eaca994004856c49600004b932b0000c882020000b72084c000844416400056b680e00321d438d000012e39ac00009754d8000194126d0002105b8100001393210000321ac0e00004a36250000ca5e390000b67781c00009484c2000194ae07000026ba390001087cb300021ece86e00123c28d000002513220000649810c00009a4ca6000190e6600000250448000108a01100000971c9c00019354130000251f04800064d8924001a3ce4,
0x80004228058000027064f000064be124000ff21c080009448c130005452259000398d1904000095e0580001920841000024940280006482ab4000ad468120006b4944a000024162c000013882000005b45c120004249a1300068c7d310000128c8240003290cc400004a2c090000ca460980015a46ac8002996a9ae00004e80c60000c8c406000012cb8b000032388c4000569040400035a4a578001fe8839000009caa040001914e37000024ed3080006472c58000ad204080006b486af0003fd225900048ed5c34000097509a000190504d000024364f80001359a200003213c7a0006b3100d0003fd780d000013b187400032cbcae0002d8d44d000024361,
0x13b0a380005b72424000048dc030000cb5a560000b6ea12c00009b2c660001924c140000252b05000108ea83c00247284c600138008c9000024b141000064a18300000952016000422809e0000274954000064a08200000942c88000192bc9e00016ef03f8000132a03c00009990280002dde2990007d4923180043c098300000952016000192800b0000259e2400006570a600005b5045000004a16440000c95e4f0000b7780ac0000949014000194d01400016dcf06000012af02c000324e5680002dbaa0f0003fef14c8004e04798c00299054bc004d2c08f90057e98f3401a8cf55010000099342600019220350000249902800064c98340005b5d41,
0x4c1e4b0000ca372c000013a9348000328e09c000d194663000731e386000013320000000919406000190a6ec00016eec4b00015a74348000093b1a4000049dad20000250269000012818200017a248c6000d1bd8bd000ee02453000012be03000032144f600004e20800000c85211800013a987400032164040002d8b81e0002102d1000015a450ac000097b4600001911621000730012f0003ea6018c0021e6fc06000048ee3e0000c8582c000013a9874000321707c000048bc0300021059128000133f9fc00032bf5aa0002d90c51000026ec71000064438fc001cc28cc6000fa802150000269d0b000064920280005b9a0280004239089000027605e,
0x136a1b80008453c1600056a68470005e9790600095cd10a00124b62cda0000491e200000248a020000648c88c00009410be00019234250002b69d730000139786c000327e0220002d988060002129e4280001245084000323694a0002ddfe9b0002129f03000012fd84400032a802c001383d86d000a64940380001262018000324707400004914040000c80a100000b68e894000d6a7418000049b0070000c8c4030000b78e20800084a780c00004a08270000c8d1528000b788a6c00084a7c1400004baa0f0000ca55198000b750058002c2794da00175942630017d8220a8000135185800032490140002dcb679000211d628800013762580003275c60,
0x2d8e22e000025f81680006518ab0000d64b4140007fb68660004a17c0700001296838000094d0140002dafa0c00169148848000123846400032c7dcc0000491ae90000cb302b80015abc030000d655c160007fa5c35000026f1720000645aa78000090acbc000193c1120002b572060001aca78a8000ff4f08e00123b431b0000271f798000139015c0005b568160004225aef000024400f0000658fba400009cc0ae000422b20b0002b52e4900001245a480000993dd00002da940b0002113b818000125e8d400009b2ca00001941312000211490580015a9e028002eb5da3600004e3ef5000027202b8000b6ab82c000844b5d200004d46b2000026d24c0,
0x1347acc00009b28660002d8866e0000262d640000646c2a4000d66b81c0007fa740a0004a17916000584a292c00009a0ca00001916a9e0000242b2f000064f0448000ad5f0180006b3680e0003fd2e2280001249bac0000939c880002d96ac2000211b10700015ab9030000d64f01800004a820a00091d474400001273910000322d5840002db620e0002113b1980001221bd400009d0c38000191b0a9000211ae0700015aa00b00017a5c81c00004a5ab80000240b258000136594000032d79540002d96b030002b5b5070001ac980e0000098f962000190805e0000244601000065a1aa0000ad6c41c0006b2680a00087978550000134114000009a1d020,
0x2d9a2c00000269319800064cf9980005bd2c38000421a8070004a0433800001239c9000009865940002de8e1c000210da73000013a2070000323740e0007f888880011717c31000012d019c0003253e1200004d9e920000c9ae3200015ba2870000d63706a00004d06500000cb262a8000b6a79d400009b3d240001935c64000358d1038001ffa6a280021e10db000004c6067000026f92b000065b4b2000084d3038000569a714000026422d800013498cc00032b461e000421b4070002b74644800346222200040a5f4180093a30c2a0000253c088000131dbe000032a583c00004e82f50000ca974a000013658cc000d64cc140007fb6a2b0004a1784900,
0x659815c000ad4b8140006b2b8920000271f798000139015c0005b4b414000422ba0b00068da233000aa4bb36c000098a4c800004ed2c800016ce303800109a29000000902e06000191fa03000027562d800013ab8740005b8c1900006b1c4070003ff4603800013a4070001f51021400004e60570000c92e050000b6d08a00008456c3600004856c20000c8be09800012e39b4000327aa0800056b5c640005eb41038000122301c00009154040002de86880010cd777c00001308c6000009cc1420002d8563f0000243543000064fda080005b2e1840007fd266d0000240490800065501c00005b4dccc0004259c33000730422d800012cf99800032d383800,
0x4eb6570000ca10768000b697028000846548c000a8ade0d0000252d068000129d8280005b5c45c000048801e0000cb20218000125908c00032d59e00002da3d050002132f2b8001fec6034001284b42800004d486f0000ca77768000130904400032a5ca800056b0e0d000359320500048ebc830007906885000da1aac1e0000242b61000064568980000941846000190e23d00016ef43a0001098d350000ff5141600094360670005453e62000013a924400009d4c6e0002db600e00021142458000121b0f400032100ae00004e8688000211af0700015aa182c0017a505aa00004a9ad50000255f058000b6cf87000009ba4e80001963ee9000024ad6a000,
0x64b3434000099a06c000192f0660002b619168001ad7c2b400009b98b0000193ba2d00016f5216800013a98dc001a32b40000004d04810000c9d8168000b7abb50000842c99800004b8b170000cb191b8000b6ef1f4000843a22e00004952430000c8622f00001206800000321c95a00056e3237000359d9168001fe7688c004336841a00004a5a6f0000241c5d0000653b934000091d03c000196ba3800016dbf7c8001094b04400009a5ca80009432e0d000545324c8000124cc0c00032091c6000048561b0000275b0e800064750200005b2d624000420c25e0004a193068002a29d8280031459c2c00004ca4330000c9fe890000b69e0280008463918000,
0xdc3d180002132a8d800250d8838001514ec9a000048e23d0000c8244b8000132ab6c00032811f200056b5c0e00035940160004e0b3c6c000097f84a0000491e630000c82b2f0000b70ebe4000ad6b41c0006b276aa0000268328000064ff0940000923cc6000190565e00016e1d7c8001acd6038000ff4f0580010f2d83d0000244344000064d50380005b4b6060000491e97000024a502800064e2ae0000846941c00056a600a00054579588000131c0b400032744620002dd06f90000268f7b000013670cc00032a80a00007fb580e0004a124028000126a01c0003210d100002db480e0002112d07000012970280021e5f0180044330858000027490e0000,
0x611178001cc27170000fac506d003a715348000013083b400032144040002d832000002106a1a0000124b114000323e51e0002d8a2020002100a0b0000134126c00032130040002d822000004a0711e8003ea3e0a80000920d56000049f2630000c9c5368000b6319f400009040000001908c7d000024090000006425808000ad1cc7c000a89145a000ee02401800012820200003223cc60002dc3af90002102b47800013aeb28000327f8da0002d9381200002504040000645a98c0005b6fd700007f8c2120000250109000012820200005b7f8da00042128630002b4682f000ce2c196800009b4030000190ec1e00016c280b00001367a480003222c7a0002,
0x5fa9e00016c861f8001fe3880c00485088bc002571f86300135dc73180001230a08000092f80e00004988060000c92213000108760b4000098b45a00004c5cab00016ced4100001393a80000324002600004baa310000ca14558000130c84800084404100010f1326300091c640b0000138ca08000322d1c200004d3a160000c8c40300015a763540000947088000191b844000025201300010876a0800009c9d40000192007100002443628000646e0180000937c0e00042202080009c092318005323417800552810f200004de6960000ca5405000012ea83c000329548200004c1e4b0000caca080000131b858000093090a0001949c13000212cb1980034,
0xa2bf40003201c2000004c69160000c808260000136c944000320602000004bf66c0000c819000002a24798c0017a0c8bc000d1c3af900469d4e61000012df8d8000099d06600004cee3400016ed71a0000134214400032b601a000049ea8e0000cb6528800012812ac00032d99c2000bd0ba5e00068cb831800398e2800000091601800004e852400016d81278000125908c00032684500002deae8c0003fc6502800012593c40000942c460002db0005000024b211800064d10a00005bd59180007f8cc0d0000261a0200001319bc80005b0346a00004a64650000cafc4f0000b6438fc000ff1c02c00004991250000271c518000b606274000099fcfe00019,
0x48be0000c99791000012d29900008437d0400004990060000c909048000b67b8940000940010000569c0230000258332000012c20a00005b4890000004deae80000c9231300048e4798c0027082584002d20ba82000024bb4200006597a140005b0581400004af20c0000c83f628000122c0080008405c2c00004cee150000c81a608000134e80400009a782c0002d836000007d4a33180043c308ec000095c8560001949c16000027311d800064b90ac0005b93c600006b02c100000245501000064b90ac0005b938600004202e9b000026e94c8000641f808000091e07e0004203010000025c9360000640c80000299284c6001610c85e0014a5fe47000013,
0x5a6c00009a14e20001953041000026da388000654f858000ad9501400004baa0a000025d6078000b72a828000095e48c0001959416000024b4708000658826c0005bb2c660010f44a6d00091ca11d00001397c1000032b64dc0002dbcc150000241800000064f397c00009a742c0001915e4400016c582d8000122c8fc000ad91cb6000048b23f0000ca48178003ea7798c0021e73210002570448e0000258306800065158480005b0617600004832000002b5ed008000124508400032064000002dbdd220000256f32000065273c80000906000000193bc50000026d928800065010440005b86424000423e0100003fe4f18000584e29b4002eb2f4d200004e,
0x26300091dbf7c8004e0191f400009c4d00000193cc120000260e09000013080440005b79c8200004d3e500000ca42208000134f858000327e86000004e98550000ca8f280000b708044000d690c5e0010f37e6d00091c612f0004e0600000000916000000048b20200016d76000000122c808000325dc9000004eb8f50000c9b50f00001296028000326041400004b0828000211b6158003985198c001f5185b200004a480a0000ca680a0000b6e404000009a142800004d0e1500016e9d030000121b00400032a78a80006b392a50000272e50000064802400005b750ce00004a4c0d0000252b050000b6ea83c00270284c60014c8c85e00135e046100206ca,
0x3300005b088c600004b8ae50000249b72000012558140005b96df400004e0cfb0000ca5c720000124f25c0000927c0a0002ddd2050000269d0b000065341f00005b5f1c800004b42490002b6ea3c80043c7a18c002477300400004824070000250004000064368800005b228420004262680000359760100001332450000325dc9200004be8690000c9b5138000126881c000325f0180002da580a0002118105000012c20a0000d66d8560014c94663000b0a2836800af6121f400009c4d00000193cc120000260e09000013080440005b79ce000004d3e500000ca421380001284024000322d80c0002dd3e16000211fa8700001308044000d690c5e0010f1e,
0x7000025c4078000652a0cc0005b5b0920004246e4e0002b4ab0280053203178002c23f0c6002573fc03000024771f0000642c16000009d4c3a000190b83e0000245e018001082ca6400009bf5aa0001910c51000026ec71000064438fc001a33e4c6000e6002de000025e717800065691440005b9516a00004da6180000ca861b0000b74c14400009b5c6a00056caa35000027268d800013938e80005bb794200004e4c3a0000cadf3c00043c7798c0024702d7a0022e4088e000027457e8000644a9e000009bb5680001912c4c000026d9288000645329800009d15fa0001914e05000544012f0002f45c18c001a3875f2007a02706d000024f13180001314,
0x8c001a3875f20074e26205000026e54b000064eb32c00009be1e4000193ae8000002583140000657c3c80005b8dcd800004ba24c0000caf9690000b71c138001a33f0c6000e63c0540000265d0a0000644a86400009974280001912c050002b5d628800013762580003275c6000004c1e4b0000ca372c000013a9348000328e09c000e61f2630007d5e35e8008141220800009d5d180001928e6c000025c827800064a410400009d9954000192b29f000025c9790000131a1b00005b56816000bd01c5e00068cf1078000133203c00009994280002d92a0f0000266407800013328500005b258b200004ad8490000ca370800001318134000328e09c00056954,
0xa0000c828100000b67f1fc00009a0ce2000191fe2500035ad9708000134114000032b68a20014cbc66d000b08bd318005d62ea8c00009398be0001965e8500016ca41280001271314000093980e0002d94a410000250b220000645405000009a740c00004d3c1600016ca9028003980a978001f53c40e00004990060000c8a441000013990ec000325c8560002dc9c30000210a5520000128b824000322bc0c0002d9be07000210a609000012e683c00032778f200004bce6c000210a70280048e09978002703d0c6002573fc8e000027457e8000644a81c000095e58c0001912c4c000026d9288000645301c00009d15fa0001914e05000544012f0002f4601,
0x400009a3c66000195a8fa00016df405800012062780003284a440006b6941c0003fcdc0380062821a20005525e41800b3aa5485000026f58380006428a3c0000921408000190dc0300016c05018000120e000000ad149cc00004deee90000c88a0000001236454000091b8060002d916210007d5ec3680043c77a1400009b7c32000191440500016e650280001334050000ad7214200004c60120000cade3c0000b6e4c4c00009be22600004df2d200016e4703000012fd84400032a81800002dc902f00091de9368004e07898c004d70886600004da8fa0000c8e6510000137e2780003239c4e00056cc83f000026d47d0000647309c0005b994a000004e103,
0x27066f8001086981c000ad16404000bd67a88000cf5770e0000126e01c00009d35140002d886080000259406800064dac100000964c1a0001936c2b0002b543678000130a348000326805c00004ba8970000c9b0338002f5a7870001a3359e400004bf0f200002637920000b66e81c00084d25500013808888000c5178108000125109c00009290f60002de9e1c000210d689800013320d800032a4d9600004c3c8d0000cacb89800013320d800032b38660007f9ba070004a349540003ea210700000934d7e000049fcae0000c83b2d8000b6c0884000096bc1c000192a8210000255505800108c22cc000090ecb60001933e660005eb4e0e0003466b36,
0x96bc1c000192b42c0002118114000012cd998000d6b38660010f6761d0000272a3b800065791d40005b605b200004d2e700000caf23a8000b6cf998000ff16004000941a8e800002435768000650f2300000967ccc000194448d0002b448010001ac7281c00247cf24a00004be851000026ce7a800065093bc0008412004000569c86300002625368000640a810000091c044000190645e0002b445010001ac7381c001cccf5100034d2ec1e000024150f000012191780005b3980e0004208c3d0000248659800064fac300000984dde000421ac070002b455010002f59e0f4000092196600019426ef00016cd6038001082a07800009b39240001949044,
0xca750a8000b74eb840000903a4c000194e81500016e9e0b0001ff321b40000991c2600019394760000249b3d000065792d4000ad9f02a0006b4b6fe000024621f000064914740005b9c82a000424c41400068ea538000bed658cc018384a00e00004e8c2c0000254779800012c19280005b27c5c00004baab70002b4e6038001ada41f000009b3d240001943c330000275d468001087281c000add2438000fa88722000024e703800065a301400009bd832000193aa05000026686c800013349f0000ad3900e0006b6921c000544444400071eb916c00009054bc000191ce0700016c465b8000123a87800032164040002d9a8890003fe9328000012ac858,
0x33da5c8c00004a8ab7000024460100006470a940005b65c1a00042294a50000255a058001acd08a0001285dc7000004c00f80000cb450e0000b66e0b800009c8070000191a20700016f4d450001fe219180000951d0600004d3a160000cb19788000b6da838000845281600056b06280003fc444400048ebec98000095324c00004a9a0b00016d796d000012be030000ad610cc00242d94350000249f6280001235468000322940a0002dde11a000026f10c80015aea984000091518a000191540500016dd08d000012eb83c000adbbd6e000e64ac8d000024f22180006446a4c0000900c7c00019244e90002b6a40b0001ad3e0d4000ff971320000481d260,
0x16ed60c000109410ac00009bd032000196c45800016c311f00010968860000ada1c6c000bd4ba9f000025cd078000644b394000092680a00019392790002b6d80c0001ad3aca8000097341e0001912ce50000249a02800064e49e4000ad9e82a0006b5aa530007d664030000130784400032bbc320002d92605000211cf5a80015b6b060000d69e42a00004dae350004a2650a000ce34b0ec000096d456000194121100016dd50780010975064000ad290c600004c12110000c9d6078000b64b01400084bd0f6000bd4bae9000026f40c8000644fba4000092900a000425a8180002b67934800012da83800032b5c6a0009438cb5000025c9078002f5328500,
0x9c7c36000195ec190005eb0f3b00090ba2a20000095dd52000190be02000024892e00006511b2c000adc223600004e521b0000cae18d8000137686400032c8cb000056e227600068f490e001961a934808b36aa49600004bd86d0000c8ef4500001221a2000032d15b80002dbd26d000210f1318001fe159b40000900426000048eaf80000c9fb830000130629000084894da000568263e0000271a0d8000641990c0000941846000196aeca00016dfb520001acf49b4000ff184bc0010f170c2000d9a8f3e000012e813c000325224c00004a980c0000259606800064eaadc0005b544160007fdb0180004a287298002a32b01400009ba5d200004de81900,
0x91ef14c8000132a170000092940a000194bc140002132f0d80015b730e4000d6c3cec001b367a8f000024851e8000642f9740000912804000191125c0002b7300d8001ad741dc000ffc215200004ca8970000265e0a0000b77406400084ca5ee00004ca8970000265e0a0000b77306400084ca836000a8e2276000a6741588000122db1c000094d58600004b2e4700016c751e80015b9486c000d6c51d00000489ce8000024de638000b79406c00084c5434000d1dc61b00002714088000121a21400032739d000004baa4d0002131f0d80015b8a868000ffbc65400004ca8000000265a0a000065420d80005ba782c000425943300035b210d8001ff7a3a000,
0xad1107400004a5c3a000025b0338000b6b7830000843880e0005689c0200068f4a0e000629ac8e40000924d32000194bce200016c1d2e00010890984000ad705ee0006b6824d000025c17b8000659786c0005bb9872000426844b000026d33800006548210000099786a0001952c330002b7300d8001ad700cc00009c88700009469219000024a5308000647181c0005b5cc1800042088380000256f060000647101c0005b13804000946941c0010cf663b0020bf7c968000090e07c0001910a3d00016c5f08000012fc844000327549a0002dc46f70003ff300d8002518126c0000989424000190bed8000025d52680006511bdc000adcbc360006b60639000,
0xb7630e8001ad942200000912c04000190b6ac000024751e800109b1074000adca436000e66961c00102ae345800012bb2c400009755da000196601b00016f623f8000134120400032755da0002de5e1b000213630e800250be0300017acecb8000049be070000c903308000b71d3dc00084cc83600056eb4d8000025d5268000651d3dc0005bcc036000426b81d0005eb4456000012e708c000097e42200019308110000261946000108ea934000d6c7c360007fec6740004a34b0e00090b78ba00000965dd000004c60ac00016f330d80010976a5c000091d47a000195ee1900016f291d000251a4aac0000995d5600004cbc5100016ce303800108b9830000,
0x97bcd6000190be5c00016ef35b00048e8e950000096ac1c000195a8330000265e0a000064d50380005bb59260006b106ac000024864a000064d2ab00000917c3c0001906ced00016c7f0200010967bdc00009a58a8000190f00400016ed5020000136b060001516b8a800004da8180000c8788d800012220ac000099e02a000195321600016e642880010827008000d6b38300007f900b30005e9af588008b88fb40012c68d04200004e641b0000cb691e800013b5074000843780e00056af80c00035844158000139906c00032da4f400004ed41d000211710600015a7301c000d613804000fae88c80000257c06000064c24640000968450000194328c0002,
0x60b268002f4d28d000009a106c0001959e1800016d0c37800012a38a000032d5c6e0002d96023000212ca0c00015a88824001516d48800004c266a0000c9c11e800013081340003288dee00056d941800035910048001fedb2c40043321c1e00004bdc6b0000cae38a000012e30400000971c1e0002dc466b0002101d130000130604400032890240002db7812000025c80780015afa9ac000d617cb8000d1de612000025e009000012f30400005b979c4000423ae6b0002b45f2e0001ad899d8003144595e00004c4811000025f4080000651284800084c44ec000568decb000359c1930000130184400032780960002dc6012000213593b00015ae80480000,
0xb51ee00004a3eaf000025b54a8000b74205400084a642c00056ca8150000265e0a0001ff6abd0000094c45400019290f300016d1204800108daac4000ad1e5a00006b5ae180035f632420000134805800032988280002dd0836000212d60c00015a8f1bc0000951c50000196ae3700016cb01180010968860000ad48d2a000d1b5c8a0000245301000064088800005b0bc0400004e9c1c0000ca2c090000b7ad15c000840d87a000945a218000545224a8002f4d79bc00009b58300001922a09000026d74a000108daa50000096d962002198f20a000025771580006588aec0005b2996c0004239c5e000024031f00006529be40005bbbcae000420e03d0002b,
0x25178000653c0540005b9799400004c522f0000ca730a8000b73105000247a80e00022e59c950000251b6c800013348d400009a106600004d4a36000211b70700015a3abfc00009979fe00004cfc7200016db5070001083b8100017a4745c000048ba1e0000ca7e0a8000b74b0cc000849a46a00004d0833000026a51b0001fe4381000128698ae00004d2c330000c939050000b7348d400009a106600004d4a3600035879020001fed803800270488120022e5a10f0000244818800012cb8b0000324dccc0002d8b0ab000024732d8001ad4b858000ffa082a000944bc810000257d3300006418b2800009ccd800004253e160002b6540a0001ad3f14400247,
0xda20002d842bf000024691e8000641c90800009250480001968c1a0000276a2b800065a6870000adb843400004eb2380000cb4d0e0000b7744800021ec706e00123a104900002566638000139ea200005b091ca00004982060000ca9f5f8000b61593c000097549a0001940426000025b7070000651f04c0005b7a02000042424a30007d7191b80043c85244004ae521ac0077742c81000025d718000013180c40005b77c2200004baa310000c9e418000012fa04000032c45360002d8be8d00021225178002f54f858001a39f8a2000e64b843000027561b800064593580005ba002a000424ae89000025e41780006486a4c0005b9f82a000424b693000026,
0x4040004e0d10a000299bec6e00161162d8000026ef2b800065272c40005b1de3600004dd9160000c87e4b80001293a5c000094fe400009434428000546fa1b0000133e0bc00009990280001952a1600016e7f1a80015b680400000955c16000194f61500016ed25f800012328540000979820000192b40b00016d399400015b6ba4c000099c64000004ca8140000ca760a8001096c860002c267c5000175df837001214b20b00001261818000323fc8a0002dc184f00021254350000136b85400009b64300002dcb8060000260f1c000012b399c00032844220004252c4f000024a5228000654e9500021ec706e00123a12910009c147020000136c860000329,
0x1ac00056d401600035a782a0001ff299e00000929d2c000193a07e00002629278001094b858000ada082a0006b4b4960000265c0a000065438d80005b28cc600042092b9000026871b0000649c1a00005b1acbc000421aec7000546906e800013218bc00032970280002dd043600021295390008676c94400f927685000004df6370000c8b1140000137d0a000009bf06e0002d964230000271a1b800064a388c00009c604600004e363700016d486b0003470a02400009b643000019118b200016cf20e0000139706c00032198060002db340d0002135a0e80015a7c3280000914cc4000048aa8b00016d010e800012c7218000095e458000193220d0002110,
0xc0003eb4ac3000009c4500000194f01500016ece198001094c9c8003e19906e00004964f30000cb04058000138a068000849e516000048983c0000caff0d0000b6aa02c00084075fe00004dd8560000cb110d0000b601800000845793c000a8d0035000026825c8000127317c000328309e0002dc482f000212990b00015b2a050000d6a1c2a0019eda4ab000024972b00001376864000322800a00042282b50002b6534e8000133f854000329a02800094392760000251668000064eb83c0005b8fa2c00004baa0f0000ca41098001ad04044000097541e000195c6f700016e4a180002f5148bc002ebb4e06000048dae50000c8b27f000012b99a00003261,
0xa000004c8e2f00054546140002f58c23400009b7c8e000049143d0000c839900000b7ae19c00009cec70000196c45800035aef04000012c7020000096541a0002deb48d000027692b800398a20a0001f5c6d04001dc4322d00492d0714000013ab8dc000322c5e8000049d89100002583118000138c08c00009c6c6e0002db08d60004a1d90a8000134c9c800032b382c00004d0c150000cad70c00015b2b20000009bfcfc000195001500016ed4400000137f9f8000329fc2a0002ddaa180003fe903f000012e4c30000096f81e0001941e4b00016e2a1780015b3f854000d6b406200004988a00000ca245580001235978000329205e00056cee1500035ad7,
0x38000659e8700005bc153c0004210e1800002480678000651d048000097842400004be21000016e4a680003eaa38a00021ed5c6e0022e3f228000026fa218000135185800032b293000004d9e700002125b518000124a0380000955c16000192480a00016cab0280015b3102c0000906d3a000194ee9d0000255a058000653f9500021e6085000123df86d0000264727000064dd99c000095e01400004ae2670000c99616000108ea85800009b282c00004dae1800016e864e800108ef950000099906c000194e89d00016df03600043ca30a000247d586e002803f472000024db63800064e29dc0000949e400001950c9d00016ddf200000120da7400032785,
0x10f6348200102a371680320a7498c000095ccd0000194a634000026842880006531050000ad70d48000049bea90000c9c904000013b307400032d04e60002dc4d1f000026ce0c000065210bc001f5610500010f630ac000025ae498000136ba500005b1e5760000494aa300002501308000b643860000092019e0001947461000026e37b80006525340001a360c50000e6632820010cddc140000137d0a000009d586e0002dbf013000026d74a000064d52cc0005b0341600004af28b0000c81d06000012d9a50000096d81c0002da98a80000245345800064af278001a361050000e65f428000027568e000012d724c00009b5d280002d8f2e5000024df0,
0x126f8e400009d3838000192de8800016ce20380015a248cc00009968e4000192d0150000254f05800064b9b1c001cc68850000fadf424000024e2208000656804c000097c820000192ae0b00016e7b0a80010969058000092fc0c000191c40700016d13048001096b9fc0000955d72000195b2180007d59f1400043d7e0dc0045c7ecc400004e7a770000c9c434000013299c800032780ac00004cc8510000c9e17b8000136fb9400009bbcae0002dc522f0005e948140003478c33800009434c400019088620000244b2e80010840800000097a50000019112c00000269d728000648b188000092405400004a6a2b0000c8a8218001088fb40001f551c5,
0x2dc4809000026d70c000065220bc0017ac606e000d1b44280025f1de140000137d0a000009bec6e0002dbf028000026fa0e0000126b01c000325c4180002db2e2c00021137000000122fb6c000325d8560007fa96150000265b2a000064a7ab0000094b814000193360d00016d6f58800012c8034000324f8140002dae20c0003fd53228000132d950000324b82a00004cb6540000c92f1500015aab82c0036668450001c7df60a000024ab028000653105400009b646a00042296150000265b2a000064a79c8000099d0e400004d0c9d00016d53228000132d8a800009988a80002daae0b0007d5a01400043d7e0dc0061f7e97a00004d32c20000c84153,
0xb64284800009824220001947812000025fe08800065272c40017ac706e000d1b3c350000251b950000123a8100003247412000425a009000024b4030000646f81c0005b1549800004dd9160002b6d2030000127101c0003244c120002ddae950000250c420000124501000032904260002da1a930002b6d90c0005858d8dc002eb67dc000004884e000002451200000b6310b0000093110c000195088100016c726d800012bb8300003252c1800004aa60b000211896c8000129211c0003252cae00004a5c0a0000c970060000b6a982c000d66655a0014ce3237000b09a12d80001232a380003270c8800004e82da0000c9c748000013ad03400009da43a,
0x6b48a130003fdde798000131904c0003279c9e000bd39a990000265d380000135985c00032994e000004cd0140002b5c8078001acec8d0000099a028000195684600002708880000655ea0c00009b3ce00006b3860f0003fdde1680043d27934003e184a1800004d7ebe000026ce370000b6f3040000848d0a200004d0c780000265938000065599b8000847782000056c88100000264609800346e681800009270c6000191b48a00016f3443800108ee840000ad711b600004ac8870000c9d8080000b6e483c001519382000004b8810000025c9078000b727934003b884c220086d43af90278728944000012bc99c000321d646000048cac90000caf48c8,
0x250f1040001f5751aa00004c90130000c9d81b800012cf2440003232d22000049143d0000cb6b3b0000b79b348000d6914260007fbb6100005e9d5268007710620c00009314dc00004d6a330000cb215f0001092384c000ad765060000498a6e000026b51980006590af8000847902000056c682d00068dd428000012bc118000323200c0002de4c330000273f1c000064618180005bcac0c00004e581b0004a02150000012153bc000095e0d000004b52290000c97d160001085a018000adc91060006b06eda0000259b770000659086c0005b2d00c0004207401000c51d526800a0106aac000099f42a0001957a7000016ece420000136b94400009b60300,
0x4a04080000c98f068000b7ab0dc000ad8a8240006b3b05e00002556340000647cab80000963d980004244e120002b5dd08000399078440033d93802000048e03d0000c88212000013682bc000324696000056bbc1000035a261b800013acb5c00032099b60002d99ef2000025646b00015aec840000d68a424000fac1ca7000026b341800013671b80005b86424000423c2db0000243d4b80001234af000009054000001950a8100016c701e8001ad0a048000ff79820000e641e1100102a4f2680206cdfba000009421d000004b3c9100016e4809800108eca1c0000910cb80001901cda000024492f000108450f400009594500001936ce80003fe370980,
0x64680b00000906d78000192caf30002b5d8080001ad2192c001f5834220018a4602c00002556340000646931c0005bafc520000484c830000cace370001acf3040000ff8d03000004cba510000ca8653800013599b8000847782000056c8810000026460980043d0446000009b386e000049e45f0000c90b680000b76cad800009b68300006b484130003fdd905800012c00a000032bf5e40002d9a006000024ea11800064b2bcc000d68c8260007fbbe13000025e2080004e10604c000097642000004c682d00016e0d08800aa518b6c00009591ac000193ce1000016e15288000125039c00032cd1a40002dbc4100002121a090002510735800009ce4a200,
0x2da986f0000252d05000064da1980005b578160007faca0c00002769640000646808c0005b854c600004892c70000c8cb118000b70d0b4000ff6885000242df4cf0000246001800065181340005b1d4ea000048c0030000ca30090000b765248000ff8cc5a000942c487000544ec0700001297028000321c1200002dc2a2d000211641400015a8520000009bcc76000192e40c00016d3c05000108a7c34000095e0180001925c2a00016d5705800250d0bc00038fbeda80093a316f3000025e70800006519840000098d1e600004bba100000ca46098001ad04108000093e0c2000191a037000024ea11800064b2bcc000ad8cc260006b3bed80000245f6d800,
0x654314c0005b0c47c000425d0980002b5416a800012af02c000324b5aa00004a980b0000c93b2380015ada198001a35945000324210ca0000261a168000659a38000009acdb6000192660e00002576250001090c8b4000adcd50e0009428a46000025418c000012d89240005bce86e000424282b000025b1248000659c8dc0005b8545a0009428e4d0000253405000064ad02c0005b6c4920004242a2d0002b564140001ad7e3c00038f424ea00004ec01d0000ca2b480000b6349b40000989024000190e0c900035a34168001fe76900000090e6400001920e2300016e1a6b000346b10b4000093a04600004c2a8c00016d6437800012da038000324ec58000,
0xdb26640004a2ce7a800771a805c00009128040001919617000024450b800012298080005b3410e0006b6a2a70050396e31800012e39b40003202cc600004b8a63000025cc368000b60717800009794da000191325e000025e32f000012f61b40005b27206000d1b0c11000025f41880006480a400005b0e47c00004e3a380000cae8900001ad9d0dc000ff8512000004af40c0000c9b4230000b79c8dc000848545a000e62902d000026f80300001281240000320e6400002dc342d000212f9850000123480c000328ac240002d9ea2c00002470018000647e820000d67785a0007fea6370007d5621b8000130a8b400009d4d180002dac84000002662378000,
0xf9b21c00529158a600004cc8510000cabb0b8000b7a5a28000843285800004b00280000caf9690000b71b878000092007200004d70170000c9c6270000b6641100008421c7e0006b5f8d50005e8cf84000012f00f000009264c60001944b12000210da0380015b5d85c000d6cd06c00004d9c2c000026870a8000656c86000084ad82e000569be8a00035b35438008662bc64000094b81400019306f00000272c0d800064970280005b6cc5600042308280003fd5b26800012970280003251c9a00004a5a0a0000c9481400015acc990001f58145000004ab6640000ca21038000122a80800032af0a80002dcba350002114f36800012f09a400032320be0002,
0x3c03b0000272650000064f4aac0000902cbc0001944b120003fce2038002515d85c00151cd01600004822000000cad90c0000b73a81000009b5430000194f81500035a551a000013670cc00128af42e000a89b0070005eb3643800af6279f000009a086c0001904c1e00016e521a8000136595800009974280001959e330003febb0b800251a5a280015132c6c00004d9c33000026da0c0000b7a687000084ad8cc00004cd2700000cacb0f0000136785400009b5c5800004d0e150000cad80c0001ffa587000128ae03800004d7217000878d0038000135d85c00032cd05800004d0e150000cad90c0000b72a8d800009b386600056d6c17000358df450001f,
0x3c8540005b994280006b57876000026630a000065380d00005bd40380004219a070002b44b2f8000131813400032b7c700002d9a007000213490e00015a27a1c0000914804000e6580020000265c380000656085c00485b389a00004eb4380000c9be2b8000130f0b800032b8db40005684ca7000027241c0000642d0380000920c7a000196a2a700016f241c000108dda9c00009b7c70000194042e0003fc5f0f00048f678cc010b15a02e00004e881c0000c8cb210000127cb9c000097a6240002dd7e17000213441a8000132a93c00009848220001904af70000245e0f000109670cc000d6af42e0007fe8c17000027470e0003ea68374000091a0bc00019,
0x2e2c0002b6d80c0001ad4394c000ffae13000004978410000c9f04d8000b76c060000849d4aa00004c92af0000ca7a0a8000b76a94c00128afc2a00004dfc390000cb522b0000b624008000843410e00056e463800035b50538001ff6085c0038f950e000004d70aa000024c4760000122ba2c00032404820004250c150002b6d70c0001ad5cb7000009b5830000194f215000026d71a8001095fbd4000098f9b0000196a01c00016ccd03800108259b800009d24380001909e020003fec00b8005d72a8e000009ce838000190ae87000024e64580010941854000ad9895400004d04150000ca630a0002515caa800009a082a000194baaa0000272e2a800065,
0xf80c0005b6601a001380925e000a65ec36800a527cb2c00009178060001903033000026bd198000135f0d80005b0655a00004e643b0000c9742f8000125f898000325d856000569103e000024701e800064448f0001f57a4da0010f092c700091cfc818026d49418c00009894da0001901721000024682f000012f1978000097b0da0002d9f2c7000024fc818002509536c00009c905a00004c50120000ca41170000b613048000097605a0001940e2e00016c790f0001ffad29c000090983c000196b63800068d840f000013ad8e0000328094e000048b2a7000024e7540000b792368000d6688cc001614a4b6000027510e000064683180005b4f11a00004b,
0xa6d000b08db88000012ca8b00003215c7a0002d8f23f000211d60880001211844000098789a000190f03f000211d723800012d691800032579c600004b4449000212f05d8000128302400032410100002d96884000210a43d80015b78a64002c235cc600175bd3080017d8682f000012f18300000956816000193062300002633210000126688c000328d05a000423088d00002605030000129189800032830d20004232e49000025b423000064cc034001f5138bc0010f3ca11000025c9178000651b8dc0000932c46000194702d0002b58330800012e48bc0003232c460002dc702d00021184090000122f0480000917c060002db2e120000245e090000122,
0xb8c000095ed4e000196b45c0000275b46800108370f8000092287a000196b48d00016c6f2080001284ac8000320c07c00004866210002107a12000012842c8000321ec780010f1bc6300091e2507800012f7b70000099d42a0001939a0f00016df00800015aabb94000093b5ac000192b1190000258e7f800012ca0a80005b6d41e00004bba2d0000c962060000b6ad02c0008464c5400056b6c2b0009c0db31800533141b4005290381800004b2c0d0000c81a008000122507c0003206c0000056aae5a0000241b00000064ac2dc000092ad32000195db1900016db5118000128ea5000032528160002daf80c0002118424800012cb034000d66d8560014cbc,
0xb90000cb603e8000120407c000329603e00004cb679000213614700048e6918c00270730da00242a9c63000025c531800012e39b40005b54ca600004cb6790000c93e87800012d5998000848641e00004c9c300000ca1a1d000013afb28000328dc0c00004874010000ca0c180000b7159200000957c92000194601200035a381680048e4e18c0027078d2e00004ba0980000265b4d0000b6949100000921c7e0001928033000027436d000064d2934000091587a0001934c290002b54124800012d292400009698520002ddc4290000253c050000652c1e40005b73cf6000425c699000b0899318005d6f2af4005a45ccd000d3b0ba63000026253680006405,
0x1c000846109a00004e7e9700002740538000b6cbc3800009d7d54000193300d000730de318003eae3c08000092780a0001921287000026fb6a000108c18dc000095a818000191f60800016e3009000108ed88c000098e05a0006b3080c000026b361800064cba88000096dc1c000192520c0000252b05000108549e4000099a4f80006b3300d000bacd731800628e61b40057b52c24000049ea8e0000c995080000130d048000326584600004c702d0000c96515800012c18a00008468c5000004bbc6c0000c9a4230003466d98c001cc7155400004b300d0000c9ef0980001301844000326601a0002dbe01000035a29118000131c0b4000328a93000004d0c,
0x100002607088000b664020000092940a000191921f000027056f800064850480000984c22000194780e00002488020000651f04c000ad42c88000fabd26d000878d51d000013af238000328641e00004c9c300000ca1a0f800013a4b7c000328dc0c00004a20240000c943140000b67608c000848e05a000d1bc66d000730db1c0000122b80800032ab9100002de928900021164198000135f05c0003268d2a00004b4a2900021165470000135da24000320d1be000048f45b0002133929800012548140003244c880002d8389e0002133a43800532f01b4002c2378c6004e726263000025c509000012808200003260c0400004af60c0000c9aa248000b79d2,
0xc0021e894c600004c506d00135d56110000123100c0003240844000048c4030000c9030400015b0cab00000940810000194344b0000260c180000651b8e800009ba47400004dd4df00016e38168003ea5198c0021e78c1000004ec08e0000ca1901800012810200003286928000048f61f0000ca29178000b71b844000096ec2200004b840f00016d41920001091c0b4001cc248c6000fabd8bd0011718f340027ca20a380000991c5e000194321d000024fa06800012810200005b8682200004b9201000024ba12800064b2a1c0005b3a046000424522f00035a37470000139a0dc0003250c500002d9d82300021238168004e0f61b4002993480200004c0c0,
0x7d4f43180043ce61bc00009970f2000192806a0000260f18800064a08240000932c46000193babb000024ca11800064ef0b4000ad685e000004b340d0000c92c050000b6ba29c000095d85600056b444900091ca3318004e1141b40050052cc600004b8a6300002628368000b6a985400009b2ca0000195761700016d780380001252814000329a0de0002dd760a000026680a0000655e05c000d65e56a00004caa330000c9a314000012ef1b0000326908c0010f1f26300091dc54d8000133fbfc00032d71900002daf40d0000252b05000064bdad80000973c5a00004c7c130000c888108000b6e81ec000add404200004b9e7b0000cb51538003ea4c98,
0x965a1e0001968b1100068dfe088003981a0040048531c0c008e8656840277ce88130000126801c00032d30380002dd7245000024da038000655e05c000d65ea2200004986eb0000c97b55000012c61e000009885900002dea0260000241640000065a8a9c0021e3f0c600123bc011000025d507800064c38340005b1bd56000424320f0000257906000064c38340005b1b956000424344b0000260c180000651b8e800009baa48000194702d0007d4f93180043cf1af4004ae4e0c600004b8a79000024ab02800065311e4000092a80a000194c61f00002678498000135b14000032a1c2a000425b2800000248d02000064850100000947812000425b435,
0x1400c01c0000123a87800032ab87a000048f2da0000caaf1c0000121e87800032b2d5e00004e20740000c8903a0000137d960000323cc8600056d9c3300073032008003eb0333000009978e4000193c04d0000261c5e8000131c0b4000327c51a00004c78690002122546800013598cc000328e896000bd0440100068e0d088007c262234000098c09a00019482da00016e53170000136f8e000032ab87000004b76380000261e170000b76587c0000924c0a000194e61500016e633e800012b2b5800032a04a80006b59c3300091e09088004e012a7c00009726560001929450000024da67000012771040005b6b41e00004bea100000ca34360000b77fb10,
0x977c960001959674000024903a0000127990c0005bb3866000e6072010007d606480000135f8d8000327bce000004c483d000024410f0000656f1e00005b624c80004249c4d0002b62c380000132112c0017a0e002000d1c0e11000f84bd0c0000133b95000032ab87000004b7c4d000026416d0000b7579c00000997a2400004cfc3500016ecb3d800013600d80003298d7200004c524f0000ca812a00015b670cc0021e83c220012384a6c000024e586800064973380000924c540000492a0500016d17360000128d408000ad4f05c00004dbc1c0000275d1c0000657a8f400009d6cae00056af71c0000261e8c000064d846c00247838220013804c010,
0x21195850004e012004002998350a0021998ae30000252a14800065ae0e00005b1d43c0004255c89000024601e0000642b8f40005b1e5a800004b12290000c8750f0000b771b68000ffabe3800004a54290000cb5c1c0000b61e87800084b2d90000049f8250000ca6358800012da03800032218400002dd025400035ace198006cc190040038f81a3600004ae222000025d2078000651f3e0000844bc42000048d42100002484718000b69a8880000904844000049122100016d756c000013598cc000328711a0002db251c000878220080048f068440061f3200c00b8ce4e380000244046800012358f4000321e5b4000424a6380000245b0f000065571540,
0x95987e00004b640e0000c9856b800109670d80000938482000191d64300016ed4298004e01c004002998121400004b32480000c909218000b78a960000849662600004ce8f80000253c3e00006480014000093ec10000192124300016cd220800108cac28000ffa1a2600004da8750000244c2d8000656b14c00270088020014cc2611001690c1040000124b18800032330e4000048085e0000c8e9568000137b3a4000325123800004b04f40004a204088002a21a44c00009ce4b2000193c84e00016d1d72000108a008800009b006c000193aeef00016d59220000131c2500000926d320001948e4e0002115f0a8000132f1c800032781de00004c744b00,
0x2613430000b65f0440000908cae00004ae8470000cb5c1c0000b71f0b8000844a9b400056d5cd400002589148000651f0b80005bb8db40004255e4b000024ee4a800012b91180003240082000425967b000026c00b800065388bc00009af42e000194e6150002b66322800012e493c00032a04a80009459c33000d9a120880071e12a6c0000992426000195b43500016e86298001092e1b000009728e800004926050000caf23d800109319c800009afc6c00019502a5000026cb198000655e150001f5814220010f0760100187cc00080001301bd00000942486000194b425000024ab028000652f1c80005bbd8b0000424e8f400002509218000653b3e000,
0xd676c6c000049c636000025022f8000b6f20480000979820000195f23700016d646a000012c2358000ad8e06c000049c636000025022f8000b723938002c20900200175e62850015ee0e3d800013600d800032955a800004a4ed4000025a96c8000b7598b8000091d43c0001956a5b0000264c830000652e13c0000917c8000019578540002b6ce198003ea190040021ec747e00004de0740000cafb2c0000b72c8b00000950c9000019244e900016d3919800012e088400009741340006b4d2580000267474800013748e400032becb00002dda91d000026fb2c0000656b14c00270088020014ce5ca0001402125000001309a18013412ec220000487601000,
0x25cf278000b7181340012876cdc000049c67f000026f90d000065418d80005baccdc000422045f000359e41c0000123aac4000325b1b40002dc70da000024cd5c8000128117c00032338880004248e4e000d9b310d80071eff14000009ad4a8000194b23b000024a01b000012530140005b96886000049183e0000ca76940000120a0f800032b58a6000bd6421b00068e0908800af61dab00000963c5400019018ac0000258f4780006443080000adbb93400004aef060000caf5268000123a8f400032d445400004818350000254b150000644308000084dacae0010f6481b00091c32488000127588c00032731e600004c8c130000ca21170000b6e70c0000,
0x984c220001963cc1000212ce19800250ef13c0015117c80000bd57854001171390b8000120c08000009074000002dcf6100000241d000000653f0d4000d658e360000494e620000c9a0140002a2259000017a95534000d1c32490000259f140000646708c0005bbe4c400004a3e260000c8cc118000b6d124400084becfa00094434d6000c515894002d3c5cba0000094e8f60001962ae10000275e0e8000657d8dc0005bd38760006b5dd0600002416108000657a9ec0000905842000196a2ad000024613d000012070fc0003219406000426d65700091e09088004e19206c002990e04c00004db0180000ca29090000b7260c0000847542600004b90d60000,
0x73342800a000b1f4000097b89e000192caa900016e5478800012c10a0000325dc940002dbbc4f000212551b80001273910000324784c0002d9d62d000027576a00015ae813c000d6520940007fd68080000250648800064b1be4000098250a00019304280002b5de278001ac9d35000009c94360001941e8600016c3242800108e793c000ad52094000e656a540010cc65118000139b0dc000328689e0002d81040000212b45d0000133d8bc0000997828000195a250000212192780015a04218000099a428000195a40f0000249402800065320d80005bb50300006b3bc4f0003fc66200003eb5aa0000009b6030000195086e00016e53748000121cad40000,
0x83c220002d848a3000212486f80058578118000095ddd4000193646500016d00300001097b080000096c054000192806500016d230c0000128682400032be4340002dcba7a0002114e3f80015b43474000d62a8c00007fb70ce00068f653a000aa40380400009c8c360001941001000027222b8000121e008000321907c0002d87601000213232d800012249a800009180060001907c7000002445010000642d878000ad21c7e0007f872010004a3250d80043d04a28000091a04000019078200000245a6a8000133d0d400032120040002d8d020000210740f0002501c8040015181022000bd65c9800002686298000643f0f80005b83c2200042048010002b,
0x1a4e80015ac11b000009768d800004c2cf4000878260080048f98a14002708388200004da2500000cb3c7c0000137795c00032d65ae00056ca64d0000263f170000656f8e00005bab8d000004a4ed4000025a96c8000b757954000093b882000195963300087b310d80048e12878000091583c000048e25f00002503480000640e16800009415200001903aef0002b57a2b800012e71340003288d1a0002db2eed00068f210d8003981a2900045c83d0c006be97054000026530100001233880000326c0540002dcf6260000250611800064d68a80005b1a91e000424fc72000544d70d800012118fc0003239c880002da8c9e000212471f0000139986c00032,
0xd8ca00004a00600000caf63a0000b6028a8000097bc20000190ca0300016c850200010809884000ad1005c000048a03d0000c8794f800012054a000009044ba0002d8fe3f00087a0c0880048f8f06c002700e04000004d02db000024ed228000655e1500008494c5c0000487c2e0000245b0f0000b72a8b80000916c3c0001956a3d0000244026800012df3680005bb3866000fac181100087b1d298000132e0800000998c4000004d02d600002581330000643c16c0005b94ca600042578540004a205088002a39706c003b80e4860000492a9a0000c977330000b72917800009ade240001959ed900035944018000122c8fc000320085200004af8ef0000c8,
0x2670000129110c0003224d2200004ea4370000c8cd670000125107000009d486e000191b8260002110b218000128a1100017a0d002000d1e467400002493488000137c8dc0003233426000048f43f0000247c020000b6859d000009450880009404c01000547330d8006cd091f0000093961a0001925d180000256c32000064d80b800009d6cae000192f71b00016eec3a00001249ad400009b3db20001925499000212ef000000133b0540003298c6a0002de190200091c26008004e198a140029984d0c0085896a110000271e0d8000641c04400009c742200004e5c1b00016c39008000139186c000328380200004e4401000027330d8000b707a18001a32,
0x42200123e491f000026ce6c800064a207000009be46e0001919e1c000026f81b80006468358000ad6063e00004d9cd90000c98214800012ba9a00003294db20002db3ed40007d60c0880043d9286c004ae0e4a600004cae53000026ba390000b6a20dc0000933c5a00004df02d000026fd1b8000b668358000ad6046e0000499e19000026fd1b800065193c40005b341ac00056b0419000024a0028000648210c0005b4519c0004233ed4000b0b230d8005d7060980000933c4c000049da4500002493630000126b1100005b425a8000422c874000024930900001281820000323588800042212d40002b5846b00039903844001f5cc50a00294876010000272,
0x1f00001251428000094fc9000019028480000241a1f0001087590c000d6b50a60013841211000a672267800012e324400009cd86e000193b61e0000273e0e0000657c8dc0005b33c2000004c4c120000c8ed6b0001ad1bac4000096a5f0000193aa4d00016e3802000012200fc000329209c00123bfc110009c33351000aa464018013e50b42200004e481b0000c838610000121d80400009c880200004e661b00016e125200001309a18001282d02200004e481b0000c83847800012a8c0800032bb8f600004a44430000c89539000012e2a58000329553400056dde350000270c1d0000657a8f40000904c42000196a23d0000257a76800065b595c0021e83,
0x3400004e8a1c0000c84c15800012f68c0000322204200056dea1e0000244901000064440840005bd462000004b822e0000c83e1e8000b7b595c00270838220014ce4811000027250d800a526004400009c761e00004d06eb0000c9675380001245ac4000326903000004cc8360000caae1a800013320d400009b006c0002dd96d70005ea090880034792aa40000995466000190ec1e00016f5a7a800108b392c00009756360001934818000026641b000065571d0000091fc08000190b81e00016ecb6b80039902044001f5cb8360020518a24000024fc31800064848f80000948c86000424b417000026cb0c0000652f1c80005b9d08600004b6f1d0000ca76,
0x3002a08158f8000094160a00004aa91d0000c909218001092d17c00009978e4000194e800000025ee080000650b45c0005b9d8e4000049f45f0000cad4298003999106c001f5848a000004d6a540000ca593a0000120287c000322347c0002da0b1f000025092180015b2d1dc0000990c5e0001942d1700016e763a8000122616c00032b58a6000fae421b00087a13430008b85e84400009c742200004e4a1b00016cbe3d800013600d800032955a800004a4ed4000025a96c8000b7598b80000916c3c0001956a0f000026236d8000652e13c000093b48a00019578540002b6ce198003eb090440021ec74f000004a747b0000cb1010800013a70ec00084bb8,
0x8000192cad60005eb210d80034706844008863102200004e3a5a000027153a00006449a4400009521ac0001919a13000025e427000064859d000009050b400019228440005460d088002f58f1d00000924d2200004b08d60000c8cd320000132704c00032859180002dac82d000027364380015a859d00000945088000bd40e1100068f2e0d80071e62ac4000096a852000192eb1c00016e53170000121e8b8000091d43c0002dcaa2e000024750f0000655a934000096f9b40001959c3300068e0c088003998e94c0000997080000049ec450000ca634d8000131644000032a056a000048dc5b0000ca53298000b75e1500015181422000bd65c1b000e3cc70,
0x80001288824000328dc260002d94205000212da2880015b4314c000d697080000049ec450000ca630280001288824000323340e0002d9f46e000025181280015b40ab40000989424000190dc5b00016ebc2a0005339986c002c28156200004b54290000c9758e0000b72987800009b7c700001955c4e0000263026800064f4138000098c09a000194944b0002b6af1c0000121e87800032b2c66000fae621b00087a0633800012c2198000324d48e0002ded3180002116c4a00001245ac4000326a89a00004b7c4d000026416d0002a39106c0017a8315000004b44d50000c8cf038000128c094000323b4b4000048fd200000c8eb6a0000b6a43c4000093ada,
0x485c110000242f008000b664044000090bc02000191921900002765478000642d42c000090e8620000489a020000c83b008001082d80c000ff4103e00004876220000c9051380048e4718800270044ba0059fe46f80059d57933818a0f1b04400009c742200004e3c1b00016cbe740000122b8f400032bb91400004bd8300000caf51e800013a890c000093b8e4000049de2b0000259f6a000064c32a8000adda4a8000048bc1e0000c8571e8000b7b595c0021ec8c3600123c1c1e0000245646800013658cc000321103c0002d8e2a8000025a224800064bd234000094b052000192c44900016e3f7a800108cbbb4001a3c8836000e641e86001170c112,
0xb6398380000944c12000191180a0000265119800064218080000917c800004211a3e0007309f310003ea00038000095301600019270b800016e67270000126409c000329a4f80006b5d2c0000026ca6b800064e084000009848220001924a0a00016dd0078001ad7511c000091c44400004a0a270000caa1768001097a02800009758f8000194b0ed000026685a0001097a8640033d260c4001b30106b00002503110000128289c0005b7d02200004b9411000025cc078000b6fa844000090d002000190e22200016cc91b8000126701c0003240c4e0006b50c010000260908800064e88c40005b3204e000420e2ed0002b687408005844b188002eb02822,
0x193c0c2000024b350000064f4a6c000adb2d24000fa92c6200087b0c5e00095c109dc000092383200004eb2550000cb18030000138d86c00084820200000483a000000ca704d8000b704c2c0000940c4e000194240f0000253a5a80006509844001ccc30ee000fa922790000262927800065042e0000096f57000004b7c2e00016e09858000128289c000328482000004ba00f0000ca13088002f5821dc001a3260c40020504c230000275211800013a98dc0005bd244600004ea6370000cb4a12000012551800003247c820002debc11000025c717800065af8e4001a3000ba000e6176620007d6e1218000126409c000321c902000049905a000024c9138,
0x13b018c00009d84720002d8921c000026f20c800065ad15c0005b13d4a00004d96920000c820020000121180400084140040013812262000a64190c80001329a600003273c9800004ea61d0000cae04c00001371064000847404e00004a36250000c8ed6b0000b7312c0000091a1c4000194c69a0007308e310003ea0d97400a72c9d8200d122e200000025f508000064ab8ac0005bbd81400004b8e790000caf7908000127782000032328460002da8c2800021356770000135085800032c987400004e5a55000213572c00043c4f98800247c052c00004bac96000025d74c8000b6d516c000092240800019356940000247f4980006565080000093dd540,
0x48a08a0000cb342b0000139c87000084c4434000fadd0770008780a2e800a52621dc00009000ee000048145d00016cc70880001258018000320cc2200004960060000c886020000b62b0f4000841747c00056868010000260408800064e413c0005b3048a000420d811000024c1030000643b0100005b0e8b4000420a0860000241f00800064460100005b16004000940da40000c50a93100067a001d000009514500001915c11000024b00300010819914000098a49e00019068600000251d12800064609140005b1b04a000048f00200002488020000b636900001f529cc40010f00609000025b1070000643680c0005b07c0200042118040002b4481780,
0x12eb8c4000328a4240002db2c2c0002b6a2430003ea0d9740021eb95b20000483e010000c88c020000b62401c000094841200019362b300016caa048000126e01c000322ac880006b0924b0000259623000065880ec0005b13d84000048400400002423008000b62800800270064ba0014cdd0b7001400b43b80001200038000096045000019296e1000025b107000064a982c000adbf1ac00004d009f0000c9f14f8000134220400084bf45000004b1e460000cb1068000012df1ac000327c41600004be810000213110d0004e1761dc0029900d0400004b020b00002582140000b77e21c00009d350e00004e9c5600016efd14000012c791800032c402e00,
0x4d702f000026b9448000b64a03c0000950414000191481c000024d6038000647488c0005baad520004214a05000730082e8003eb762dc004d731d82009f2ace1f00002486100000642d11c000094c48e00004a70b800016c5b1c8000136a24c0003201c40000048ca1f00021078498000136ca50000321e43c000e6612770007d48e14000012c7a3c0003203c400000482c400002105a23800012c723c0003216c40000048ca1f0000cad2580000b63c11c000091ac4000019358b0000026d74a0001083c8780021ebfcee00123930620012143902800012e7814000097401e0002dc2405000025d00780006509a8800009d71ea00019542970000254108800,
0x1c8380000944c120001914468000025b104800012d90380005b28c5000004a9c2a0000c997160000b6550040000982422000193806b000025cf0780010855814001f506cba0010f5ca4c0000262326000013161ac0005b2800e00004892c70000c8a1860000126508c000323bd9c00004a3e41000210aa03800012e603c000328390c0002dd848b000210ab0280043c0c97400247ba16e00257176c00000253a2500006546a080005bce43400004a84280000c8e9410000127608c00084ce80200004e4a92000026fd0d000065931540005bd747000056ea01d000026fa0d8000137e0680005bd4438001380225d000a66e585000013339f00003224d26000,
0xae02490000267b0a800064a382c0005b7d0200004202402000026c20b8000659a1580005bb69600004244c3e0000247f0f80006513930000ff04c1c00004aae0b0000c81c490000124616800032074000013814e62000a67045e0009ae168a000009d5c6e0001915ec700002448540000645812c00009d98aa0001917858000025ca18000064f792c0005bd949600004ecc550002b4bd030003984f988001f5c0404000049100200002489020000b6028080000922004000049120400016c0654800012c21e8000094ec140001928c0b00016db907000108c9928000d60584000004b284a0000ca05520000b755aa40008405c000014c92c62000b0b0c5e000a,
0x238888000ad849d800004c422e0000c9cb05000012e603c0008484c220010f13e6200091c4603000012763c0000093240c000191da450002120c170000132aa68000328344400004824000000c829420000b73322c0000999cf800056c240a000026663e000064e08b8000097401e00042426110009c098310005322597400529c787200004c4afe0000c80508000013049b4000320194c00004db2b00000c8120800001312bf80003204c00000a891c620005e82d2e8003479ebe000f695753600004cde9f0000c81402000012d8810000096c81c0002d82a0e0000254414000064cb8b00005b070fe00004bd26b000025ed080000b60e800001cc2a4c4000f,
0xdc9000016e1c7b800109339f0001f5d14ee0010f130eb000026087580001304bbc000096fa48000048b2ef0000c9bf17000109073ac00009849d600004c2611000544d1310002f576408003e10982800004a4a0a0000c993250000b6d9838000845881400004b660e0000cab6448000b6b1a90000092948a00019306450000260c52000064c20a0001ccb94ee000fa96817000024e103800064d98380005b5882e000049c2070000c8c0318000b6b1848000094041000019306120000250009000012808200005b61050000e611c620007d72760800866222e400009c4d00000194185b0000248c108000650683c000099906c000191c22700016c701380001,
0x6d294000327f88200004c124b0002135f1c80043d709dc00247118ba0013817684000026a14300006457870000093680e0001916084000024bd0380001304044000320a5080002d990060002b68d6a000012398f80003205a500002dd1c820007d49f3100043c23088000094144e000194240f000026673e00006509938000adba44400004a0a270000ca12270000b77502400009b4d600001936e0c0000252a05000064dc8ac000adbd0d6000049da610000c8db450000b77a86400299260c4001610965d0014a72360801fc8ad0b80000982422000193ac2e0000260817000013048440005b75c1400004dc09a000026f74c0000b733298000091400400019,
0x96920005e8d931000347760cc00009b0986000193542a000024701100006440808000092240800042356a5000026097e0000131292c0005bb286200004b7e2e0000ca24258000b66da9400084b2d240010f13e6200091f483b8008b8109dc00009350c400004e90c600016c261d000013a90e800009d4c6e0002de0a1c0000272e0e0000139786c0005bc181000004b04280000cb1c450000139c9d400032cbc3600056ebca5000025fe0b0000126281800032c6c360002dc124b0002b75f1c8005326a188002c2b85f00017585a3a000027521d000013a98dc0005bc14200000482a1000002417000000b7832c00000936c82000195b0e100016f5e0e000012,
0x30100003217c800006b02a010000260d0880006550a180005b070d600004c18400000260d088000b60e80000270c78ee0014c95295000025104900001289a4c0005bb5d2600004a40b00000cad80d800013828e400032d947200004e24560000cb66708002f462188001a3b856e0024288c40000024764d0000122f80c000320a4020002d91a040002b40508800012f784000032730da0002d80d21000027572c0000640a3b400009501680001904e040000242a008001080a80000247c78ee0013812262000a64552e801e2ea898800009b941400004aea0c0000c9aa0100001244810000326ad28000048fe930000caca3b0000138d86c00032d2d4a0002dd,
0x4100000ca25090000b6e0930000097401e00056c267a000025d7078000652a1e8000097581e000194aa140002b6a13d000012eb83c00032950f400004bac0f0000ca550a00015b5121800314388c40019edcaa6000024cd530000126701c0005b1454c0000499c070000c85200000012408880000921c400002d8ca4f000024df038000652a9500005ba9a28000420cc400007d4a73100043da298800009d20ee002e684239000026257f00006402878000091a4b40001900ca6000026d9580000640913000009895fc00019026000005448e310002f59ebe0001a30e408000048764000002471110000b60a210000090d4020001910e5c00016c5e008000124,
0x100005b47cc20007f99c1d000026f41d8000659a29800009ce438000421b4af000025ab070000648810c0005bd789600004ebe550002b4db038005d6539880031412c5000004ea4370000c8cd7280001214804000322f1460000498606000210ce44800013af07000009d7caa0002d9b4890000275e25800013af9540005b36c0e000fa92c62000878552e800b499186400009bf4340001965a060000261208800065971a8000096f85c000194124b00016f583c8000128610400032824220002db7a790000265d4b000064df8b8000d6d64aa0010f04c5d00091ca95b8004e1a41dc00f17528b000004e5c1b0000c8b10d80001261018000848493600004bd,
0xc1000026e1078000124d83c000092700a0002da7297000026534c0000649d07000009c54e8000196388200016d830e0000138a06800032c6d040002db084a000730442e8003ea639880021eb954a00004d58870000c848020000120916c000090512000004eb01d0000c888020000b6350f400084068000007f8929400002480020000640d0f80005b1a16000004802000000c886100001ac27ac00000921c08000190c09400002480020000643380c000ad06800000048e4810000240500000064398f80015114004001f084c5d001028e53100086774188000091185000004ea4370000c8cd7100001288024000322f00c0002d9fe0e000024780700001243,
0xdc0017a2d0c4000d188887000026be52800064da0380005b5158e00004ea0c7000027510e0000b6a301400009458820001944a4b00016ebd578000135f294000ad548da00004cbd170000c9530580043c08974002473510000004a8e4a0000c85e948000122f900000848324e000048be400000ca0d748000125625000009a6c2c00019068c000016cae0300015a9001800009488be0007fc2410000025c1170000651292c0005ba091600004d06810002b613088005d60517400314364c4002d263c39000026257f0000644981c00009aa22e00019128a6000026d9580000645001c0000958d8e0001914205000544002e8002f45d988001a3cf5f00078ba7e,
0x700016ca1028002f400174001a331cc4000e667af80045f9333d8000124e81400032485280000493c050000c9230480015a6406c000098207200004e321b0000ca0908800108648f8000091e808000192460900016db18e8000134d3fc000ad409a400004da5130000c90313800533861dc002c23447200004e30e80000273f0e000065b10e40005bc6c3600056de49c000026d9580000657990c00009cc4b0000195d23900016f523c0000139f0e000032ba4f000004e7c380000caea1c80015ba995800270c24ee0014c9a8620016902607000012b183000032d2d4e00004d049b0000cb4c17000012d50a400032d608c00004bd24b0000cb592a8002a3809,
0xc00009d84720002d92689000026d07d8000644a06400009d5cb0000191442300002756078000137486400032d5cb00004214605000730032e8003ea7298800485c785000004abc2c0000c87214000012af0a00000957c580002d8e610000026090880006458844000093040c00042076860000242b0080006438888000ff230cc00004b540e0000c88d1f00048e71188002700003a000049f8080000c922218000b6558c4000095f4580001920827000358b14100001260a080000930904000049d882000024ed2280034668988001cc0657800242e4639000026257f00006449a2400009aa22e00019128a6000026d9580000645008c000093600e000192c6c,
0x35a6743000013349f00012807080000048f40200002488020000b60e838000096181a000195403600016d5b86000012af0b0000ad1c14a00004ae8470000ca512b000013ab96000032bd12e000568e222000d98e53100071f7f90c000092500a000195ec82000024c10300006449850000097481e00019128050002b6f7140000125808c00032d5a3200004d42160000cb261d0000139695400084d5cb00010f1c46200091f015e000c3e1096000009ba832000191442e000024660f80006574850000097481e000195d4190002b4a3078000130684400032a850c0002d95411000025ca08800012e603c0005b2ac0a0010f0365d00091cd417800013b00b,
0x21ed14ee00123814a00000242f108000643b0ac000096c41c000192880b00016c8d020001ac0e3b00000972d4000004c386b00016c1d200000120a8a8000090ac400001902e000002107015000012afc28000321c4440013861277000a64462e800aa46393c000093048a000190cad2000026ac54800064330380000947c1c00004a440900016c7f4a00001233a50000091a0780002d9001f00068c1b2e8003986a044000097d02000019394e700016c6883800012440f0000adbe1a400004df8d2000026fd690000138934800009c4c34000bd0065d00068ce53100077193b04013bc4b04000004970060000ca7c0a8000b75785c00084a342c00056c1c86,
0xb08d4310009ae1c97400009c05ca0000481a3d0000240e000000b632c5000009714d400004b8e2f00016c6672000012083940000905c000002d8fefa000024f67d8000644007c001cc154ba000fae08270000251359800064408f00000921c40000420caa40000242e2d000064408800000922478000420cc94000024674a000012340f00005b1fd28000048ce94000024681e0000b64007c0024706cba001386907700135cb43b8000122317400009d218c0002d988770000240002800012e38140000975c1e0002dde482000027253a8000657d0a000009d74ea000195f81a0002b6f30d000012a235000032a35040002dea405000024ce11800065a9958,
0x3254c1800004aae0b000211100480015a44810000d66c81c000fad943e0000248802000064888f8000091e80800019246090002b5b146800012cb834000325905c00004c1c4b0000c984068000b6bd030000d654c5000004aae0b0004a1b20700043d65a4800d5449c00000048c23c0000c8513b000012743c8000321486e00004954270000c8e8790000b755b1c000091314c000191d2d200016eac54800347861dc001cc3461c00004a3e0600002522048000b6550c400009728d600004c56310000c9cc0780010855814000092c0460001920081000025d607800064f59ac000097b02000042452b0000024685580006515048000ff4044e0014ce12770,
0x2114e0580015acb8b0001515924400004a9c0b0000c97a238000b6c2198001f56cc1c0019e8f04e0000274a54000064ba8300005b5781600042308c20000242e1e8000655929c0005b5dc180004228c0b0002b597068002f4d616c0000965c1a000192c9220000257a06000108a74900000959018000192bc0b00016d92150002516b060001514601200004db29400068db3218000120a8e000009c513a0002ddaa180002111815000012c18a0000329b46800004d68330000ca8c2980015a3994c00009d5d5a0007fa22090004a2d94a0003eada0380057b1e5cc00004ab20b0000c984330000b6ba92c0000954c160001933047000359b1080000131612c0,
0x84411da00004ba6ed000025f3360000b6c80340008441410000a88be0d0000250476800012280300000950458000190aea7000211870680015a82820000ff1b64a000048f0050000247e02000064902540005b6c81c000425949200035989068001fe383b40000961c1a000190e4030005e8ff65800867128b80000984c9c000195c60f000026655b000065a19d8000ad3e23800004b220d0000c85d8e0000123480c0003262d5a00056a02cb00068e290900186ba934807bd68d4f600004aea0c0000c95e058000b6c230c0000965c1a00056da81800035921680001fed62a00000971c9c000193240d00016d5e1d0000139f8e000032bfd360002dbae4e00,
0x2b6d71a00001286c84000091e0080001922409000212d90c000585458c8002eb3b11800242a8cd5003a73362c0000129ba60000329852e0002ddc60700002565060000642829c0005bd0dee0007fb300d0004a0f220800013a287000032b8c8200004dfe390000cb437b80015acb834000d63cd1c001238da4000002478188000120e80000032208080004232e0d0002b462470001ac7fb2c00366875d600004c264e0000cae353800013a19d8000846601a000568c8cc000358f8270000123c0f400009208080002d8c803000211917b8000123c0f400009208080002d8c40300021192068002a280b2c00270885da00004ba6ed000025f3360000b6c883400,
0x5b4b1c800004abc0b0000c9b3328000b699aa0000091414e000192de5000002448010000655905c0005b3840e000422ec4a0007d5811400043d370c8004d72c02a00004db2180000ca68298000b781048000096581a000196b41d00016f0838800012e51c400009730600002de221d000027261580001304a1400032ca436000426281a00087a8e1900048e75a30002705147a000048443d0000243206000012cb0b000032b08a40002dca71c000024688b8000652d48400128a3864000a89d495000025184480001244010000326a41c0002da36940002b6d003800012640180003245c120002dda409000024d6038000645e8180005b0e8ca00004dd323000,
0xca9c8e0000b61e97400084448c400056a6702000ee20f3600206d7c8a0000099b4640001915e280000266c14000013370c80005b2c04600004d18320000c945118000134508c00009a34640002da8cd500068f3409000012e3938000325f1500002d8f0c4000026d7048000136c8600005b2001600004ae68d000025fe61000064ba830000846a9500000483a9e0000c9b1598003eac20a00021e9b4640012395ec7000025e9368000651302000009da9580001945a120002b45d00000012a602c000327a4da0002dc5a1200021064090000136c86000032adce40002da5065000026ed4b8000649c4840024761050001384d86c000025fc360000130e8b8000,
0x96ac1c000195b21800016d1e1800001290024000ad5ecce0006b13e620003fc7e238000132894800032b5c40000048f0040000cad90c00015a9999c000d615cba0007fa24d100091dfd2e0000127f8200003230c0c0002d99c07000211200480015a48988000d66b4ce0007f8ae0e000026ca06000012d583800032480120002ddae09000026d90c0001ac9719c000ff388c4000940fc5d0009c207180000129002400032b29240002dad4670002107e7e80015a4f9040000946d66000193664f0000258c14800064b1a1c0005b6d01c0006b0ee5d0003fcd958000012430b8000096a81c0001911004000210442e80015a89188001f54b81c00004d94180000,
0xe5c2a0002f54d94800485a0ce200977d5081000026e67f000013748e40005b89c2400042424a6000024e083800064442c00005b898240004242611000545e9468000139086c00032bd0f200004dec990000272c0d800065a80ec000d68a0240007fbe867000024d17e8000643d3f400009361f4000195a6b00002b5e5080001ad168c40021e8217a00004bc87e000026e672000013748e40005b89c24000423e81000035a091800095ce11f800009191fc0001919cf1000025636a80010901844000ad8b5ae00004d6a170000c8e2630000b6b13540008411c8000004d02710000c84d1e0001ff01044001288b8240010f3d24c000025f4080004e0e4ad80000,
0x17cb8000191ce6100016ef38a0000122501c0000912c040002d94a610002106f2e00015ba19d80033d9e8a000004e880c000024df03800065a287000084404c200056de67600035840038000138095800032d40380002deb276000210a03080015a2c87000009b8cec000191b46100016c6f2e00048f40acc00009a5c2c000195a816000025aa070000648f0240005b20808000425ac340003fe5f2b800013310d400032a44f000004e80570000c935740000b72d85000084b3dee00004b54b30000ca540a0000b76a85000009b5830000a8d34b3000026d40c0000652a470000096fc4e00004a28090000c9ad070000b6442c00008474c1e0006b59c180003f,
0x5b1e8001089e25c00128b4430000a8d0c360005ea9b670000136b060000329e42a00004dae35000212a11a800013511480040a9557600004a40090000c886020000b6d224800084b583000056d04ce000024af11800064a41f40005bb44300004250e360005ea91498000129025400032b3c300002dce0ce000024af11800064a41f40005bb2830000424ea150004a2a1110000123d87c000321ac7a0002d8803d000027692b800065a1bdc000d6b28300007fce8150004a2a229000867318700000934438000049ac0700016c827100010881984000ad1490200004af80c0000cb440e0000b61e8700000912004000569c0610003586f2e0003997180800009,
0x702c00123d0c15001216d04b0000129c0280003299a1e00004b1e460000ca83808000133d85400032954660002dd44360004a1ab070002a28f0240017a20950000049c2410000cb5f3a8000b69f1d40000966ccc00056b660e00035878020001fe8d2c0002c2b51ee00004d0650000026a11b0000b690024000846b41c000568f00900002482020001ff6a98000009d586e00019160f400016e760a80010950948000ad954e20006b5ae1800373ea615000012d203800032218080002da4095000212d60c00015b41338000092bc46000192907d00016ed10c000109438d80017aa681e00004c5c120000cb5a560000b69a888000095b418000196a05700016c,
0x338800065388d8000099e0680006b3660e0003fd1a580002504027400009d59180001928cd500016d1c048001083db84000091ac40000195441600016e6338800109388d0000ad468120006b0fe89000026711a0000648a0240005b208ea00004e92890000c90f048000b643010002996d19e0020559c360000267f3b000013a807000032100c20000494e270000c8595b00001237970000d6a8c2c0007fca2ff000024827f8000128d3440005ba842c000424a6140007328176000012091700003215c1800004a78470000cb502b8000b634a5c000091c07a0007fcc6140004a2928c0000121eac00000940dd8000190ae97000024701e80015b2a850000d6a,
0x92400056dac180004a2ae118000138c44000009d603800004eb43800016cec118001098d10c000093480e000196a01c00016c552b800013a315c00009d34380002d8ae6c000027450e000064280080005b38d16000bd1642300068f561b800532b11bc00009cb436000195343500016c0f94000012a7b94000ad2c8460006b30045000024ad11800064c18a000151ce50e00219d6a0000002552058000120a0c0000090bc020001903400000211df4d8001ac41388000ff280c20009461ebb0005445f3800001367060000321ea060000487c020000c87b5800015a7d984000d605e0e0007fdc6f7000a66be3880190f35b8400009a0c6c000194b6e10000266,
0x470001091112c000092f082000193482a000024824a000064d5248000ad6601a0006b0b8920000258a46800251148fc000096fcd200004ba60f00016d8906800108383b40000961c1a000190e4030003fe2a09000815b332c00fe43a43000004d6ced000026f443800013a015c0005bb543000042534b30000271c6a8000656a0600005ba6c2c0009457ace000026d60c0000654c0580005bb082e000facaa1c000026e42b000064413880005b374c2000426b2cb0002b41d7e8000126801c00032d18380002db94e7000210827100015a81984000d6101ee0007fe22bb0007d663380000136a05000009b547000004dfe550000c91e048000b641010000846a,
0x1a000426c61d0004a20c18000013090440017a86dd600004956610000caae7b8000b6cd03400084d69d600004956610000caae7b8000b6cc03400084d703a000a8c48280000266e190000658e198000095cc1800019672370002b587068001adb1b24000ff8ac24002198daed0000272f76800013a815c0005b66c1a000420d23d000026514b8000643980c0005b6451e00094452560000247b2b000012412c00005b7a8200004241e110002b5bf47800012149c400009a71840002dc0411000211e90800015ae983c001a38a8240018a6b28e0000240720000064413880005ba14e20004214a610002b4407b8001ad10a9c00009101ee0001932e0d00016c62,
0x48000641c9740005bbbd6e000423ce6c0005e9a46e8000135ba2400032200080002da3c95000211a9688008b96cac000f9232c6400004eae8c0000c945798000137e0c800009c6c5000004cd8280000266e190000b78e35400128330a400004b340d0000cb6910000013b5074000847cc2000056c1811000359bf29000012cd03400032da44000004ed41d000212040880015af6840000d674c1e000fac48730000260c088000658e0c000009c48e600019672370002b7630e8001acc815c000099445c00004b8e0f0000cadf4b800109b1074000ad6441a000e6456120010285f29000012283a0000326601a0002dec4250000251e13000064283a00005b65c,
0x2d92405000210c1228002a28e250000094782400004a02080000c8b9030000b64a09000084d111200056b5a0e00035878020001fe9182400366b48ac000048125600002469018000640c000000840d0b6000568ee430000251b048000644601000128124ac00004cf4710000c852010000b75945c00009140040001956a170003597806000012280080003217dee0002dd7c8b0005eb49448005d769c0800009bc5c80001928cfd0000260f608000658e354000ad6d01c0006b228b30003fc7727000012628180003225086000049ea24000211ab0700015a8f024000d61f80200004900040000c9234a8000b60d97400084ca8ee00056b92a1000026023,
0x12198c00000915004000190680100021075020001fe9107c000090d042000192462600091c8f318004e00717800b3fa55f200b3aae6680312d61804800012d6b4400032b381c00004a44090000cad70c00015a3d09c000093bc48000192380900016ed413800012778900003246c120002ddaa180003fda43d80001261018000322484e000049e8240002111b0480015b682dc0000927a0e0000497a410000c8ff1280010889824000adb5c30000d1b530700002501138000648a0240005bb39240004235ad1000e3c8846000012a33d0000323d00c00004a0808000211155c800013109a4000323bc100002d98a06000210a545800012fa1a4000324041,
0xe6138630007d40106800012a782c000324fd6e0002ddea4f000024c1130000657b9ec000d696d8000004eb0d70000c9be080000130604400032490140002dbae0f00035a5c23800012458840000948c4c0001965ee80002126605000012e79ec00032b99d000004decb4000212670a00067a4c98c00366018d600004a422100002523130000b6f6844000097442200004ba60f00016dee088000121d8040003222c420002d98432000024d00380006490898000d6c500200004c1e110000c9ca180000b6608980008422dd000056e2a80000b0894318005d605844000090d4220000486c0100016cc1088000121b004000323082800004dae940000c87483,
0x1247c18000094844c000194180f000025415a8000650685000009b2ca000019514060000268d0b000109070400000905c00000195fc9b00016e0f088003993f1c8001f524a0c00004a46260000ca0c08000012eb83c00032834f200004c8e4e0000ca0e5b800012e02dc000097045c0002dc1e110005ea76390003464c98c0040a0904600004d8823000026c5190000b75d88c00009b14640001957824000024a430000064809040005bb402200004b922f0000cad11a00034600978001cc2e0c6000faca60d000024f5040000643902800009b7c700001908002000024791f8001083990c000093044c0001911880000024c12d000012610980005b2347c,
0x190400300002425008001082b80800270248c60014c82614000026e14c000064eb13000009b1430000194a498000026540a000108eb898000093f44a00019216d500016ef0558000124138800032bc532000e611e630007d4152f0014e54cb0801a245b80000004bdc100000c95e160000b73402800009724f2000194d3200000250d048000646508c0005b5205000042590e90000272f0d8000654c0d400009a7ca000042592530008789c3180048f39a580000973d2c00004ba09a00016d8c2d8000123780c000326351e000048ca8e0000cb58100000128aabc0003277d8200004966a00000c9f04d80015baca34001f5250c60010f4fcbd0012b822390,
0x12009c80000902cbc0002d98011000024b2030000641d044000092c80c000190d80300016c4f1e8001083b8f8000ad0ec0200004c0e110000c9c6270000b664110000842190a0000483c010000c872018000b628844000093200c000190b80300016c332d0001082b8080012821c7e0018a14663000cf40137800012a38a0000322b42200004964060002103a2200001323938000320ecc0000049fe250000c8c8220000b6430940000917804000048dc0300016c871f8003ea5098c0021e0101000004b260d0000c887020000b60f004000841c806000568942f000026d231000013698d00005b12c2e00004cc8140000cacc290000b62b29400009d651a0,
0x190e40300016c4a03800012818200003264d5c0002d94808000024e30380006452914000d612c9600004b68460000ca821b0000b62b30400009080060000484a0100016c57010004e00997800299969700028016a720000240106800012cf8a000032529c200004b260d0000c95a0580015b3735400009c393c000193d49e0000271240000109378a0000096b48c00019504cb000025c135800064f502c000097b42000042506150009c25e39000532022080000967c1600004b402800016e6e438000135fa1c00009b00a20002dcde28000025ad23000065410700000915d160001954c51000026ab0b80010941854001f5968e40010f0165e0014a4bd3900,
0xb79caa0000842ac0a000e600c5e0007d65e5c0009ae60308013e55a06800004ec48e0000c805100000123f87c000841791c00004ece8f0000c85f0f80001236080000321d08e00004a66470000253f5b8000b63a878001cc9ece4000fa91e200000247f0f800065b02ac0005b1788e0000490a200000c98e55800013b2a3c0008417c5000004b5a940000c80c100000120e0fc000841d08e00004b58940000c8750f00043d389c800247264c60024286405000025d602800012eb83c0005b8300a00004bae0f0000ca0d51000013673d400032cbd2e00004a7411000025d0180000652384c0005b6d05600056e60850007d4152f00043d2bb64000090780200,
0x4214a0d000024f5040000645419c0000964c1000004b280d00016ca9028003ea0a9780021e95d9200004a0307000024ca1180006486904000842900e00004ba60f0000ca08428000b7a8228000842949800004c824c0000264a358000b65301c0000912d8c0001914e05000878132f00048f2d2e0004ae2e18000004a82490000cb1b410000b75585400009508500001920e820000250a118001095600400009a5d1a00004cde150000ca98280000b7678cc000adb083000004cd8160000266e0a8000b76185c00270038bc0014ccaf05000026f53d8000644aa3800009d185e00004e8e8900016c96078000129d028000322a82e000049b0070000c90711800,
0xb6f6840000840600400004ea01c0000caa6288000b7b42ac000849107c000048ca1f0000ca45260001fe0c80000270284c60014ccecbd00135c2b14000013648c8000322c58c00004894a90000c8b2258000136c1400003230ca600004ba2310000c9e8258000b76b92c00009b60a000056988060007309c318003eb39808000091b804000048de0300016c070100001237008000091bc060002d810a8000025a23d0000129a02800032520160002db360d000211b1248001ac0e080000096c89200019404a300016f39540001080e80000299250c6001614fcbd0014003214000012a88a8000326d4560002d948010000260f08800064de9ac000097581e000,
0x388e210000241800000064142100005bbd11400004dea7b0002b60c050000137a1ec000326f85c00004bae0f0002120d03000012853c0000093080c0001921644000212121700001371a640003284c220013813263000a64492f000a53480d00000990dfa0001900e100000260f360000640429800009d9d560001903010000026437e8000640c8000015123cc6000bd0565e00068eaf7c801ed2ab0340000950c500001936a2b00016c163f800012f81ac000097d0200002d82e9b000026fd4f0000640d00c0000964c0600004b280d00016c1b000003985198c001f59cc1a00004abc0b0000c81646800012391680003205c9400004e121a0000c945058000,
0x4e10b800084821cc00004c18e60000260d73000013073980000983c22000a89a4630005ea5e818007c2120640000949014000193624900016d9506800108b2028000096541a000196888900016d655180001255910000326848800004c24a30000c9a2140003992b9c8001f52d438000049b4070000c995068000b6b2070000093680e0001918e6200016d65098000128f824000326842600004a3c130000251f048000b6d10a0001cc23cc6000fad32c20010cc4107800013790ec000323684c0002d914260000248b1080015b0639c000098fc5c000193a40a000025d30780010906ae400009a1502000194245b0000247211000065098440021e270c60012,
0xe5e850000c8b10b8000127081c000322c80e00004c1c110000c828420000b660a10000093100c00056e36d40000248d1f0000640e48c0005bc7104000fa93863000878471080001291898000328301e00004dea7b0000ca0d2780015b2d8840000948c4c000194184f00016e5c04000013b0aac000326641800004a580a0000c99b1600015b331ac0000942cc2000191c48b00016e670a0005324c98c002c2124bc00294d2ac2003f915317000013078440003273c5c00004c1c2e0000260f088000b6e8028000099493200004cd29800016ef4530000122b808000322212a0002dc74f7000212f53d8003eb5b9c80021e265d400004b8329000024527500006,
0x3780c000846354a00004c1efc00002643258000b7ac0c0000097085c000194844b00016ce252800109aca340021e270c600123d747200117022390000126a98c00009ae98e0002d84835000026c41a800013628c80005b9dc2e00004d4017000026a10b0000b73c02400009680500001951c8b000026ab3800006550858000adb414a00004bfa1b000024be03000065468580005b83c9600056da234000a64d53180058529be4002eb0ac6a00004d8835000026c5190000b73b8400000906c200000483a0000016e78558000127110400032d99c20002dda017000024e152800064fe9040000983c96000425a23400087a533900048e23978002702e10800004,
0xf23f0003581b000004e1481c80029928c2c00004cee340000cad71a0000134214400032b6120000049e48d000024f5470000b7b2a380000940956000196cce10005e8bd3180034729ae00048511c7e000048b8990000247902000064140040005b1cc060005680e11000025e808000064e99b00005b0224000004d92530000c81a740000129cad00003209c0600004858010002101b0000048f481c800270248c60014c89c5e003c5d4e318000132b828000095ec1800019318020000246f01800064c6a3c000091951c000196b0710000268d0b0000655ea940005bd651a000bd1ae6300068e5e1c000013a830c000326305400004914210000c86701000012,
0x783c00032b8c3200056e5e7a000025d007800065711e80000973c1e000195c6190002b730428006286d98c0033d95d4c0000499ea6000024d0038000b62c298000093400e000190b2000000246710800012368800005b1fc9c000049cc070000cae32c8000b79a450000842007e000fa9426300087ab7318000135d1c8005cd0886800004c86fd0000c8070f00001241968000320214c00004eceab0000c8182600001321bf40003206400000a891e630005eaaf7c800346190040000984c220001965e8500016c1635800013090fc0000984c220002d82e03000024341f800012458840005b069080000485c010000c86d2e0000b63c004000091b006000190,
0xa0d0000c8f2218000b76812c00009b44a0000569c407000baca131800628248a000009b10640001919ea4000024bc72000012140040003230c0c000421a089000026d00b800013689400005b3851200004da04b000026d1280000b67101c001f5250c60010f09c5e001692950a0000133785400032a7c0c00004c18110000caa035000012e08b80003283c960002dd9479000024ee20800065078440005b700f200004dd6960000c9c2170001ad659400021e090bc00123946b80009c2ba39001e2ea594c00009a802c0001915e16000024c9030001090626c000097c420000194861300016dbe26000012eb83c000ad834f400004ba00f0000cae23d000012e,
0x9bc00032a39040002db4217000026860a80006546a080005b68892000e60825e0007d4c03180043d2ba9400009ce90e0001909495000026ca0c0000643700c0005b2107a0004202803000024182d8000120d000000ff12d5600004800000000c86c478000123300c000320507c0002d9042000035856558000123680c000321e91e000048cc030000c8810200015a0a00000009231000000480e000000c88d1f0002a22b808003e1090bc002051bc630010ce5a31800012238a000009b10640001919e0d0000245e068000123600c0005b405c4000049e4080000c8c3030000b68e984000ff3403000004ccc360000caa6530000135585c000843855400004b1,
0x1700016d48028000127c1040003290c960002de96aa0000274c5280015aac9b000009bb22c000192b40b0008780e2f00048e6abb8000092b11e00004e521b0000c83b600000b656818000ad4080c00004a085f0003fe0c08000012df0b80003290c960002de208a000027114000015b06a040000951492000190f124000024791f80010909488000091e47e0001942611000bac0b2f0006286b98c005a4a406800004c86fd0000c895038000139b458000322594c00004eceab0000c8a603800012b2b180003229c0a000a88025e0005e8b83180034757be400f174e18400004ca60f0000249e078000124f8140005b5012e00004dc2980000c9410b80001343,
0x3c0000926c0a0001920a080002b4c10b000013070d000009a2c2c0001941e11000210c21f0000123000c00032414100002db271d000027287f80015a9034800009d82260001924226000a667e39000584690d000009a29da00004d62170000cad41a0000b746858000ad9913800004eceab0000ca65218000135194c0003296c680002dd8878000026b0198000652d9e000009ac066000194b8340002b6c5288004e13d9c800299354c6002d20480d00002565060000655ea9c00009c41360001957c2e0000258c1480006565118000097c096000195965000054673390002f45a98c001a31050e00004e98a50000c996068000b6a3b1800009b098c00004d86,
0xf0000265b0a0000656494c000842a40a000e60085e0007d4de3180090b480400000983c220001915e11000024c8030001081a214000090b40200019116210003fc7233000012c6034000321cc5000004aae2b0000c88c14000012ab8a000009560560002d91a3e00091cdb318004e0008600000946812000192084300016ca518000012bb8ac000324884c0006b15e82000024c84100001264a08000094290400004a164400068cd23180039809af400485a546800004c86fd0000c895448000139b458000322594c00004eceab0000c8a6118000126b01c000325958c0002d94e050005e8012f0003466018c001ccabdf2008bf2627c0000249a0280006481a,
0x800032cb8760002daa907000025571580015a4514400009b24a6000194cca50000257a238000656fa5c000ad22c42001b31bc63000e3e71218000124b014000329a10400004990060000c8950c800012e583c000322580a00056cd228000024b2118000656446400009cbc3600019530350000269f280001096494c0021e36cc600123ce6bd00187c22078000130984400032cbd0a0002d94811000025d108800012e983c0005b294a600004cb8140000c8a8170000124007c0003296c3200004b960f0000ca5c0a00015a548140021e054bc001239aa2f000026d217800013698d00005b2551200004ebcfb0000c8960a0000136494c000322a04600004d900,
0x3581673800012e9280000098e8d60002d82e3f0000241b15000012168800003207400000421142a000025588280006445884002709ece40014c88e5e001548c0068000128083400009410100002d8ca8f0000248147800012410f00005b1989c00004990440000c87f690000139d2a0000322003e000d182a5e000730d58600001237044000097b420000193a2ec00016c821e00015b35348000099b9a400004cded20000268469000013428540017a010bc000d19bc63000ee2996100277895080000092ec0c000196141a00016f3d0e0001098d86c000ad8210a0006b5ea85000026f73d8002500b0fc0000918004000048dc0300016c1706800012d203,
0x32199c8000048203d00002411000000b63fc5000009710d400004b922f00016c800f80039827178001f59d91e000049028f000024821e0000b632a3c000092051e000049043c00016c66130000127aab80003219c78000048da200002107f518000121a9680003219c40000048de3c000210800f80048e0a97800270ae8e40026b96a72000024472f0000135d31c0005b2f4e40000480205000025c902800012e803c0005b9910400004d2e700000ca6c14000013679c0000329b82a00056cca15000025436a0000658da080005bb100a000049a0230000cac52880043d5b9c80024702d400000486c220000c85c16000012c98340003250c160002d8e603,
0xc8f31f0000123000c000324141000056b2692000025b507000064b10b80000982096000193440e00016d74060001acad0a00000957816000943280d00087b5946801a0494000000091ec78000190b07100002506790000642c8c8000092904c0001920cf200016f396300001229a980003241da40002de74a800068e7e3900039869438000094040c00004a080800016ca418000012e89ac0000992460000193a60f000210a5028000125908c000324790000004b9e0f0000c9f235800012f98400008491d5600004904b00000ca48098001fe8f898002999ece4001611aa6300135c322f00001339b9400009035c80000483a0000016c657d0000128a3ec,
0x5b688cc000fab2a0d000cf45e278000135e2a4000325ec180002daae0b000211a2608000121a8f400032d014e0002dafa0c000211480580015ada8380017a638b600004b6a0e0000c96293800012ba030000845465200004ac40c0000c957058000b6d80a800128d903a000a89f4080000276747800346ca90c0000906c6600004d0c9d00016f630e8001087d0cc00009a186600004d465300016c8d2c00001364ac8000ad3cc100006b6ce8f00068d9606800a522fbac0000954816000193446600016d7b25800012ad02c000326d88e0006b326100000264a25800064ad0300000957816000421e4080002b46f018001acca034001f5d607c000048dc030,
0x91f0f570000139286c00032d883600004b180d0000c900040000b63400c00084d90720007fdda52000026f01d0000658f9e000009ac8a400019278ed00016ee90c800109aebdc000096315c000195c41900016f630c800013b207400151ca15c00004ec41d0000cae28d800012e1098000093d8100001931e0d00016c6e55800108e603c000d6d703a0007fdd4590005eb292b80090b889d8012efcd9a403dffc2e7c0000257b06000064ab82c0005b6898600004b6a0e0002b7620e8001ac81b2c000ff6395200004b924f0000c9b0070000b6ab8d400009ac466000194e29b00016dd027800108a882c000ad6d456000a8ac5270000255105800064ba11c0,
0x5bbf99200004962230000c9463e8000b7ac07400084c0c340009465e21000024610f800064428f40005b10c7a00004db6520000cab57b8001adac074000ffc083400094660570010cef10b8000126905c000093600e0002d8d0e2000211213080015a2ca00000095d8180001956c1700016c3e0b80001225008000ad39cc20006b1125c00073255010000123c97000032380c20002dccb140000244803800012248080005b2acc2000421125c0002b6b53880067b8415400009ad818000049cc070000cab70b8001088f984000ad994e20006b0860700002673288000656105c0005bb2ce20004214c610002b4520b8000132a9c400032384c20002d9125c00,
0x16d0204000108c7834000ad17810000048d0030003ff6330000013640c8000322c9e60002de081a0002132f2b80015b719d8000d6d943a006e7e682a00002586068000643600c0005b40920000426c81d0002b710648000125888c00032518fa0002debe1d000213151d8002f594084000095c018000195845200016c751e8001089a83c000099302600019598b100016d3c4b800251af87400151c5076000bd652c9000027640e8000658386800009d94740004265e3a000027302b80081571aec0000940810000190d80300016d8646800109b2074000adc419200004962230000c9463e8000b7af87400084c5476000bd63e8e0000250248000065ae87400,
0xad707600004e1a71000026c20b80006421984000092844c000190a4b6000024892e0001ad9886c000ffb7dfe000048d0ff000024fc660000b79786c00084b8432000e661ee7000024182e00006428030000094d48e000195845200016c834b800012450f4000ffbc43200094641180000243e5580001290b9c000321412e000049143d0002b6e30c8001ad9506c00247c503400242ebc960000253f050000657a43c000096b48c0001962301000027090d000065718e00005bcc0760009431a0d00054500040002f4342a40000936882000195a27000016d3738000012dc998000ad6541a0006b0bc030003fcfc55800585b13dc00009c44aa00004e5e3b000,
0x254c7200015a5808c000d6678880000495c230000c9a1140002a355a1c00433d0c0000004ab23100002436008000640a02c0000906800000423c09b00035868710001fe5318400128a0576000a88f2750000275c0e80006430408000090f404000190c2ab0002b519308001ac0ec30000ff955ee0014ce987600321ef970800013888ec00032ba5c200004de2760000caff1d800013830e4000d66541a0007f9f8ab0004a0664e8000136424400032521ac0002d9fc0800021061708000124288000032cc0360002dde276000212ff1c80015a7e020000d61951200004dfe390000c8f6040000b6341c000009aed12000191e20800016c6c01800532cb328004,
0x4ca15c00004d1cd60000cb620e8000b79486c00128d2d9200004ec81d0000cb260d8000b7a8070001f5b8c2e00004cac510000c868710000b67218400084b2da00005682efe000024ce038000655c05c0005b745d8000420d0e20002b521308001ac21bdc000ffa0d76000fade275000027620c800013b18cc000099c4a0000192000800016c6801800108c6234000add903a00094678230000268a880000136505c00009b30660002da14230002128c218000126881c00032b082e0002d89c52000026b8290000135f85c0005b140da00004d6e170000c857010000b66e2280017a2c046000d1d9032000a65643a0000134f85800032ca0740002d819230000,
0x1af7b8000122f0f4000091a0060002d8f804000211b0070002a28fb40002708fdd000004b98e8000025ec368000b6d783800084489d000004b98e8000025ec368000b6d70380008448c12000a88f20e00002522060000129d0ac00032141d0000048aea7000211a50700015a91824000ff21e54000048bc050000246401800064812400005b6501a000426b08d000359a7070001fe453a0000096941c00019118040005e91d68000867218b8000098349e000194aa0f000026f35b0000655a9c4000ad45a3600004b5e0e0000c8778d80001241810000326a56400056a3ed000068e470980186b6207400009d11d000004ccc87000026b2290000b7b18740008,
0x62c1a0002d9fa8f0002b75e0380001260818000323e4100002dec008000024d803800064620180005b0ccca00004cb7280002b7651c80001277c800000917806000191e808000213670e8005858c8dc002eb4292200242a90d6003a72a8298000129f26000032bbd2e0002dcaa0700002563060000642ba9c0005bad5ee0007fb6c0e0004a110208000135b85c000329548200004ce2340000cab57b80015ada838000d6445260012390e3f0000245e180000120b800000321a0060004236a0e0002b47c498001ac8eb40003668edcc00004c1a4f0000ca55538000135a9c4000846d81c000568fcd100035916278000122f0f4000091a0060002d8fc0400021,
0x7e09800013b387400032d14ee0002da4e650000265f4b8000649fc800024768850001385f46d000025fc368000131d8b80005b4a9ca00004aae0b0000c995328000b698aa40000915d4e000192d8550000244a01000065a00700005b3680e000422f8490007d59f1400043d7e0dc004d72c83400004ece1d0000caf62c0000b73a04c000096d01c000195981800016e7a38000012e89d80000974c620002dd0618000026981600001307a1800032a6c2c0004250c1500087b1c1b80048e84a440027051c7a000048423d0000243906000012da0ac00032d40ae0002ddc31b000024828b0000657448000128c706e000a8a1090000024fa448000123700c00032,
0x581a0006b0ba5e0003fcd755800012360b8000096301a000190dc03000210412f00015a7a18c001f54bc1a00004eb01d0000cb2a8d8000b61f178000843d0c600056a6303000ee209368020bf358a000009bec6e0001916228000026fa140000137e0dc0005b2c84600004e34370000c947118000138c08c00009c6c6e0002da90d600068ea609800012e493c000325d9520002d8bcc40000276504000013b38740005b1981600004af292000025fd60800064bd83000084631520000482e9f0000c993570003ead10a00021ebec6e00123962c6000025f0360000652202400009b716200019496130002b47700000012a782c000327c0d80002dc9613000210,
0x20b8000b66db1c00084591ac0005688c3f0000270f3b0000642a0f00012881422000a8c981300091df008000532e3ad8000096341a000196ce1d00016d001880001281020000ad5d4d00006b138630003fc64238000136f95c00032d9440000048bc030000cb670e80015a989a0000d6140bc0007f9e8cc00091dfe2e0000128e824000322f00c0002d9a007000211020400015a4918c000d663cd00007f8a00d0000275806000012c683400032408100002deca08000027670e8001ac979a0000ff36cc6000940c85e0009c204188000128102000032d611a0002dad668000210647f00015a4e104000093f55c0001932a4e000025aa14800064b2a1c0005b6,
0x81c0006b0ec8d000025a8490002512390000009708d200004b980f00016da707000108453a0000096941c00019118040003fe48098008156c34000fe441d0000004cb0fd0000265b1a0000b72284c000848314c000049cf0c0000c86e558000b72204c0008483422000a8be092000026930b000065331e4000099a13400004d3c160000cac21b0001ad2304c000ff7b4d0000049a4fe0000c8607f0000126b3e800032d855600056bce1000035a4b1800043d072f000009798fc00004cb0e50000265b1a0000b72284c000847b4200006b41e310012b9bf26000012f69f8000091f9fa000191a0f1000025656b00010903044000ad92c3000004d30160000cac,
0x7b8000b6dc03800084b31cc0000494a610000cb3c7b8000b6db03800084b3830000a8c8428000026fc1b80006547198000095e41800019556320002b5a5070001ad6ab38000ff924260021990ee8000026a174000013611480005b6e41c000421063d000026df4b800064468100005b6bd280009448e510000246128800012342ac0005b7c42000042412110002b5c24a000012141d800009ca9820002dc0a11000211f00800015ae603c001a3920260018a59693000024051f800064343880005bc4cec00042156610002b4437b8001ad1fa9c0000910dee0001936a0e00016c7c498001092012c0000930c820001930c2a0000246847800064c6234000ad6d,
0xe400056b8ea10000260534800064191780005b98570000423ca6d0005e9866e800013a2a2400032198060002da00900002118b660008b9b3aac00f92330ae00004b700e0000cadb100000136e060000847b02000056c2411000359c22b800012dc03800032b6c4000004db818000212070880015afa040000d67301e000fac846e0000261208800065470c400009a10dc00019556320002b6d50c0001acd70b8000097241e000194a252000026df4b8001096a060000ad6bc1c000e64921300102879188000130615c0000915dda0001936c0e00016ed4128000128009c0003215dda0002db6a0e000212d50c000251090440017a8e5cc0000494a610000cb3c,
0x5000012f69a40003247c120002d92205000210c8220002a27f23c000094002600004a3e090000c8b6030000b64b09000084ad91200056b1e0d0003585e018001fe8282000366d80a20000481251000024830200006409000000840ecb6000568ba43000024fd040000643900c0012812ca200004e10760000c859010000b7a04580000915c04000196861c00035972060000122b808000321e5ee0002de988a0005eabb448005d7b0c0c0000998dca00019290fe000026096100006547358000ad6581a0006b1ecae0003fc5d278000125f018000322588600004a26240002118d0680015a80020000d619002000048cc030000c905480000b60a97800084a70,
0xa0004203a00000b0894318005d63417800500558d0009b555ef9025f75f71b80001364a440003251de800004cdc370000268d140000137d0a000009bf06e0002dd1cd60004a0cb04000012c7b3000032d701a00004a08080000cb650e80015a300980000943448000191fc0800016f621300001286890000323f4100002dec61d0003fd863e00001264818000322444c00004a2424000210fd0400015baf2e00000926e1800004988410000c91d128001087a820000add943a000d1b170c0000251f130000647b0200005bd711a0004231ecc000e3c6e48800012a43cc000324480c00004a4409000210f75c8000131f9a400032434120002d97c06000210ab4,
0xb60d30400009a758200004d3c1600016c1b0000043c5198c002471842c00004e62850000c823010000121d804000840597400004e643b0000c974158000b7248c00008405c02000048a2020000c818288000132214400009914980002d83200000878a13180048e32178004d75388400004c97040000c8d8360000137cbcc000323641400004af60c0000c85124800012b231000084d253c00004874a30000cb4a448003464e18c001cc184a400004cc67a00002666290000654e9500008413d4e000048b0020000c88b108001fe038400000974cd8000190104e000025b18e8000135285800032cadc8000420383e000024755a00001330148000322287,
0x6b148660000262117000064ba0ac0005b924600004214b250000250a220000645303c0000996c1e00004cb81400016ca7028004e009978002993d0c600257262f30000275746000064a3b180000974d8c000048941f0000ca4336000108a410400009d9954000192b26c0000244b0f800065213700005b56816000e601c5e0007d4f1118000128f898000322541600004b58460000c9f04b000012f99b0000842580e00004982060000c8aa09000012c68a4000328fc9200004c804e000210ab028003ea031780021e3f0c60022e270bf0000259523000065972140005b05840000048aea300002421008000642c0080008405cde00004d3ac90000269e0b,
0x12bda9c00032a9c2e0002dcf034000212db728000125b16800009501680001917e0600016f2b4200015b6e0700000916404000195701700016e6e190001096e9480021e0988400004d4e170000ca781a0000b6793cc00009c11bc000192086e000026781a0000648810c001282ec0c000a886039000026fb2c00006431ca000009d7872000195f65800016c7d1f0001ac16804000ff2fd440014ce4883001402a00b001a0529a1000009099060001965c8500016ca4538000127301c000322942c00004cb8140000c8a80b0000132d85800009970280002d9520500068c152f000398788ec000095d0560001949298000027331d800064ba0ac0005b92860,
0x81b31689000024ef3180006465c3c00009605e20001966cd20002b66f0a8001ad698d0000ffb095800004c5ad80000263f348000b73b85400084b106400056d86520007d6984f8000137eb5400032b10300002dce015000212c32900015b4eab0000098709600019188a50000274e0e0000641d8040005b2f80c0004263ca00003fed10c0002513505400151b083000004ce4150000cac3290003994f21c00009af02e000194d487000026b90b80006537854000adb6d2a00004862010000c83d3e000012faa040003215c7a00056d561700035a722b800013a6070000320f4b8000049c0a90000c8571e80015b5305c000d69dc2a000fadba52000bae9f1e8,
0x12f59180000992460000193e610000211010400015a34a5000009c24740001916cf3000024bb770000121da18000322f80c0006b200080003fc6a4380001337c0000009514fa00019558f2000210f80400015a3807800009a3c2c000191900600016d097980010816c740000931c0c00019656840003fcf7040002503880c0040a8a4600000482e000000c9e2020000132404c00032708d80002dbd410000358f5040001fe34ab0001288b024002bdea4e5000025d018000064f10bc000097aa5000004bdc100002b62b090001ac7a820000ff1a4840000498e060000c8db8080001396210000329ee2400056c4812000358fd478001fe382b000247d4d180,
0x4846160000271e0d80006418c6c000090e40200056ed21d00035865470001ff15a40001513a16200004b5a0e0000c93b1c000013a607000032ac0a40002da78350000253305000064da8ac0005b56458000a8df6370005eac548800346b1178000099c53800004aae0b0000ca7b39000109538c8000adbeda80006b34428000b08ec4e800013640c8000325890e0002ddf2470000257923000065530c80005b685e0000425f60e0000253c45000012da8ac000325e23600004b5a0e0000c97a160001ad648c8000ff5153e00004e0a1a0000c94a3600001299028000325d13e00004aec0c0002115a230001fed10a0001289b0fa0013866cf3000ee0ed8400,
0x134a058000323040c0002d874010002106617000012e40bc00032bfc720002d9e44e000025df178000647a890000d61fd5000004e48a30000c8800f80067a0a97800366ae8e40030f93897000026e83c800065972140005b2902400004c96300000c9bd05000012eb03c00084294f200004a740a0000c8a836000012e41e4000322a40a000e602a5e0007d4d73180043d2f1f400009cd8380001949a3000016d744500010997214000ad0595800004906040000c821008000b6370f00008405c0e00004af60c0000c957058000b77ea7800084069440000484a3c000024740f0000b60d8000029928cc6001610925e000bae7e818020bec323c000091c24a00,
0x1919041000025092180006464aa000009d107800004ea41a000027573a8000b7a2870000adc909c00004af8a80000cb450e0000b792a8c001f5378c60010f4b40800002629090000643710800009bb12c000190df0f0000272d42800064440ac000097b460000191123c000544a3318002f55d1c80040a038bc00004cec720000c8992f0000133982c000097b4200001903a0000016c6509000012e20bc00032431f60002d8cc3d0000241015000012af02c0003204400000420fe12000025f4270000652504c0005b2003e0010f09c5e00091e76440000122b2200000915c040002d846a80000243c6580001240810000320f40400042076010004a0658e800,
0x1247814000324004e0002da12090002124b098001ac5b110000ff75c9c00094100c10000263b588000132584c0005b7189c00042190440002b4871f80071f7e110000090a80c00004a36440000c83a5f80001393a1000032320880002d90c3f0003fdc633000012d03cc00032311e60000498e06000211132200015a150c800009a5d4800019072850000274b2a80006477c480005ba7dea00004b2f090000caa4430002505b110001511fc880000490c3f0009c1d60b0000125f058000093040c0002d934440002103b9200015b23910000090a888000048743f00016e4827000a017eb5400f405b8c600004cb4720000c80b318000132b90c0000968646000,
0x4ea0830000275a2b8000b778964000847909c00056876100000262d18800064e31380005b0747e00042656a30005e90a7500001227a28000323602c00004d6c170000c856010000b66f81c000d6cd86e0007fb08280004a26c058000129992800032cd86e0002db02280002126e140000137d02c0000960c50000195f6990000253e16000064c833c000096dc900001932c990000253705000064cb834000ff52050000946ac37000732a636000012da038000324f0580002db0028000212f96900015b558c8004ae42c04000049be070000c907488000b76533c000846049e00004b946a0000c984460001fe4d9100012891c9c000a88766a0000263b660000,
0xae503c000d688c24000e63e03f000024c9220000644ba5c0000997484000049ce270000c891028000b73325c00084bad2c0009443812000545cf0b0000125c81800032bbc320002d95005000212565b80001372258000d686c240007fba00f000a65f336000c91238ac000092f10a000195eeb500016ded08000108e983c000ad871ec00004ea4ca0000ca695a8000b6f80400008472c2000004ba45b000026f75a800064f40400005b74c1e000a8c4210000025d307800065118b8002999209c009b5254630000265a390000640998c0000995cc600004cbc7200016c152f0000133b1c800032284bc00004ce65e0000267e390000b651c20001a35a10a0000,
0x90850000251804800065250c00005b7100a00004b3c0e0000c917048000b726930000847245e0009419a44000544801f80043d9628c003b87d0bc000049bcc70000c8c411000012198040003231c0c00056e5659000358481f8001fe8529000009884d2000192264400016c2a140000133602c0000968050000194dc09000026c51900015a5b110000d61fc880000490c3f00068f396a8005d6fab6400009c7a36000048e81e0000cb3d6b80010911048000ad7a1ee00004cc0f7000026ee5b0000b70d848000847b820000bd3a60b000026783f0000640a9840000936e10000423960f0002b622058000133c1f800032054c200004917070000c8db8400015,
0x6419800009940280001953e1600016ebb1a000109648c8002eb250c60018a4fcbd0014a57334002b502e98c00009adce400019027260000244e2f00001339978000099f8e40002d9b6cc000024de840002509407800009c7a16000048401e0000cb3d6b80010911848000ad9264800004af0930000259f330000b7110480008492860000bd3a70f0000273992000064e803c0005b8b856000049143d0000c8432e0000b7302b000009bb96c00056b9e0f00035a2f090002f51d9b00033d791a400004aca870000cb4a2c8000b685acc000840a81e0000494a050000c907690000b79d16400084201660005696e720000266c39000013370c80005b42c8800042,
0x90790000c93f2400015ad105400009a582c00019076a300016efc6a00001283b4800032bf5aa001239ae630009c25e0200001227808000320203e0002d8747f0000240700000064410100005b13c3e000048a4020002b43b61800013a887000032c91e200004b42d50000cb25518003ea4e18c0021eae8e4002802a61f0000274944800065559840000938cc2000049ca0700016f52460001095614000009a746a00019591060000252b33000065648c8001a3270c6000e64e60f000026500a000064a282c0005b4f8b600004b56660002b6ab038000122322400032d49180002dd59200000253e24000064a437800009bf4fa000195763400016d84140001ad,
0xf95400032a606a00004d3e50000212c9190003986d98c001f59cd7a002a92626300002657318000135d1c80005b52cd800004dfe9b0000ca29120000123f87c000328a82400056b2b0e0000276a64800065148480005b6586400004a6c0a0000c997320000b6b28ac0000960c5000056b46320000253605000064cb9900005b5905c00004dbcd80000c97a060001acd21180031436cc60019ecaeef0000245386000012eb3bc000321554c0004219ad5000024cf6a8000126835400009399aa000049ce07000544a1318002f55b98c00009ae8e400294a9c63000026570a8000136a14c000324f8900002ddf6d4000211a10780001252814000324f40a00004b,
0x6120000247a0f800064688d8000093880e000421da12000024f5040001ac382ac000091e9c400004be24c0000c87b0f80010838c7400009cc90600004e665800016f5a59000012d1354000323a86400004df27d0000c8ec4600015badab0002eb284c60018a4ecbd0017d98f340034ec209fc00009060fe000048322200016c48080000125c81800032028000002d916210002103a0080015a253980000922808000190120000016c3b2d800108258fc000091587e000048ae0200016f491f8000122b008000321ec3e0002de9489000bacde318006293887c00009d251200019556c40000245553000065a92300005bab0a000004d3a350000cac81d000013a,
0x81800009cad46000191544e000025c827000012e49e40005b2ac0a0010f1e86300091e5e39000af6a985400009ab02e000192f017000024d844800064bc9240000975a480001934650000025ef25800064d2118001513e4c6000bd4ae1c000024dd03800064b2070000093740e000192ca0c0002b6c228000013a5a9400032b0c4000004b26640000cacc1a000013370d000009aac640002dd9a520007d4ef3180043d2f1c8003e15590a00004d3e83000026a30b0000652f8d40005bb2ca000056d563a000026ea0c8000652f8d40000999828000425588c000026fd6a8000656405c00009a7db200004d2c330000cabe28000109648c80027028cc60014cce,
0xba000024c951800064a603000009578160004230629000026df3c0000650e088000090b402000190c40300016e2c090001acc227400009520fa000196ac0d0000261c55000064bc034000098b09600019346660002b75746000585389c8002eb3f0c6005102706300002657318000132d1c80005b52cc600004cae2400002509428000126281800032344480002da16230002b4a48280001284214000093140c0001921409000210d1030000127101c000d62940c00004e56a30000c8aa18800012e50c000009bc92c0002d95605000a64fc318005852d3a000009b796c0001938c0f000026ea3c800108520400000992c600001938c79000025d60780010852,
0xf40008405c000016112c62000bac822e800a00ae99c0136acf5f004beebed06000025a33300006555a2400009d414e000194cc1400016eac0200001290824000326c4920002ddfad5000212c81a0000134b10c00009a7c2c0002dd92320007d67e3900043c77c38000093680e000192f68700002751538001095dbe800009ba4f2000195788a0000264a18000065890c000009c4c760004268807000025647c000012a419c000325e8180004268a8900091e7b390004e078c180000968ccc000195563a000026ea0c8000652f8d4000099982800042558430000241b4e8000656405c00009a7c4600004aca0c0000cabe28000109648c8001f59cce40010f1f2,
0x2450520000121100400032144040004203a00000878a93100048e3d80400009160040001902456000026262b000013139300005b04c3600004d46860000c825010000121a004000840717400004d48360000c97a160000b7158c400084074000010f14e6200091c7e2e8009aea8908000098b612000191ac6d0000266b7a0000646b828000095d418000190b04a00002562620001095da7c000090cd48000195788900068c9f310003983d95c00009bc4f400004de8570000cb2b2c8001082b29c0000914404000190e2220003fc0508000012e61b4000320189e00004b271d000027330d8000654eb94000840587c000048b6b4000026ee2b800064380,
0x8000095e8580001945698000026a51b000064bd0b00005b8b0620006b154660000263f17000064bd0b00005b8ac6200042156050009c0192e80053289188004ae4cde800004d92910000c94563800012e631c000091203e0001944a6d00021146208000136c2bc00032548da000048921f0000ca246e0000b6a982c001cc044ba000faa1e2300002501138000644982c000096388c000193d296000025ec368001084a01c000093200c0001914813000025ab1480006510928000098889e0004214a050007d4082e80043c8d1880045c4fce800004e56ce0000272c0d8000b60a30800009cad8400004e581b00016c155f800012d991800032a810c0002d8382,
0x2575538000659a8700005bc1872000426d2e4000024b92d0000129cad0000323180c0002dd3a840002b76a0b8000122900800032d18380002ddf8370002136b2b80043c121cc00009c1872000191e442000027350e000065830e40005b441e800004cecde0000c922218002505c018001510de4600004da0340000ca6d298000b6318d0000099b4a6000190fa3e0003582b008001fe6328800299a59060028065c1b00340ae10d80001375064000322883600004dd21b000026ea0c8000b651a100000909106000195408600016caa538000126f81c000322ac0a000d18365d0007310f9500001276114000322801e00004dd20f000026ea0c8000b6508d,
0x10366a51200004a1a620000c8cc87800012cfbc400032aa1a400056dfa1a00035b611c8001ffa8360000098856200004c966900016f050d000109a90dc000add44ae000fae4c9e0000266f6b000065a90740005bbf834000426a2570002b72b588000131d12c000322f54a00004d80170000c834008000b66281800084a41400007febe1d0004a2f80d0002a3a807400009c0034000196a2570007332c43800013a507000032be10e00004e8e1c0000cafd0d00015bb4a40000090e0020001907c7b000025ee40000064280f4000adce4380006b60052000026be0b8000641f1700000939d50000190a03d0002b7340e0001ad82868001f5dacae00175e5a3d,
0x262b18800064f6434000097c8200004223e090002b4837a0000125c23c000099ec6a00019172e9000024344280006462818000d6478120007f90887000026fd80000012a39f400032ce9e40004222c090002b48a1f00001352058000323040c0002d9d6f40002102b8e8000126001800032a75080007fa2a090004a08b02000815238c40000907400000193c6030000262a09000064df9b40005b7c4200006b226090003fc83588002512504c0057bb11c800004bae310000c9e317800012f8c8c000097d42000056c921300035913048001fe41908000093000c000191c5010000269e4200006584c44000ad908260006b236940003fc8a5880048f62a44,
0x909638000048641b000026900b0000641c004000adb6c300006b0fe930003fe494a8002a2832b00000963c1a0001926833000026be0b8000659f15c0005b4d47400004a620a0000c997160000b6a90ac001519b464000bd6a68c00068d642e8000137fa7000009578160001961277000213351b80015b36b50000d661050001612149d000027561b800064b221c0005b9ac8e00004ae6460000cb341b8000b6c1bc0000849b41a00004a6a8b0000259716000064b94700000963c1a000192e82b00035b571b8001fea3a78000099dc2a000192966d0000253005000064bd278000095f018000422a6460003fd84140002517d1f400270aa1e8001dc216460,
0x244f44000012280080005b0955200004878d000002467018000641f008000840d002000940ff1d000027220d800064640180005b0cc02000421001f000cf41b2e8006cda41dc0061f27cf200004a820a0000c8a236800012e31e40003228d2e00004cb4790000caa0430000b65504c000098b462000193800a000025cf0780010855814001cc06cba000fa9b26200087aec03800012ba83000032578160002dcde9f0002101451000012118f0000091683c0002d82a7d000026a80b800065178c40005b5e91600042540860002b41c588000123480c00032088020002d9103c0002101d0000053254988002c212cba00175e190200417da44a000012454a80,
0x3230482000049d6430000c8c2548000135b0f000009b102a00004d927000016eb70b80015b4b13c000095d9520001956e1700016e97520003ea729880021eba21e00004d3e860000c86e16000012fa0c4000321bc1200004c8e130000c888210000132f2580003222478000a8952620005eb483b8008140897400009c10ee000191305d000027011e800012068a80000955c160001901c000002106509800012f693c000328b0240002d8cc0b000025f4080000640b8000005b1fc2600004b8a2f0000c8ee7d8000b64007c0021e154ba00123e082e000025c617800065388d00005b4409e00004bc02f0000c913120001ac32aa400009a5948000190cc8800,
0x248e028000648f0980005b3ac100004245a12000358b9228001fee813c001281998400004c3aac0000262d090000b6e413c000843048a000568da40000e3e6e2280001216018000093f48a00019066bf0000269942000064609140005b1b0800007fb9066000025827a0000645ebd0000093000c000421ea450002b42c1b80001392a8c000320c90c00004d7a500000c90d888000b796bd4000096d60800019664850004a0b9228002a232914000091b0800013839e1b000024c50d800012640180005b2748a00042069290002b6292280001216114000090cc800002dc544f0014026f6b001e80b898800009ba0ee0001901462000026e521800012c1ca000,
0x9b090600004d985200016e632a000108f313c000ad0d02000004c96300000c9c8278000b60b90000084a7548000bd1d8ef00002456458000646b06c00009d10380001909e0200016ce6038001ad540c8000ff68850000945f40b0000253124800065540c80005b67c50000425f8280000266c05800012d08a0000329b53400004a6e2b0000c9ae65000012cc920000326d13400004a7c0a0000c9b5070001fea30a000128b2064000e66686d00002596068000649a8ac0005b67850000424d6d20002b7391b80095c76808000093980e000191d28c00016f5865000108cf93800009744d400019344910003fc9e228002511493c001510d0d400004c3ad1000,
0xb5d1078001ad2084c001cc7a48000004984450000c8972100001270098000322480a0002dde8970002125d4b80001375a58001288e826000a8bacb8000026560d8000125b01800032984280002d94405000212e44b0001ad1c84c000ff75c1e0014cbd86d001922291600001261a18000329a56a0002dbe810000211cc0780015b1d0400000972cb600004cd2b50000c9ef080000b6e63d800009b119e000195eeb500016de908000108e903c001518fc2000004b980f0000ca41170005331513c0136a4b0c400004dd0770000c819310000137298800009bb0ee0002d8365d000027043b8000645397400009c04ba00004e187700016ca986800346b3a18000,
0x41290c000049f4080000ca2c188000b6e2814000096001a000191f20800016e2f26000108e38bc0012833c8a000a88cc4000087a9e52000770f6974000093958c0001917a210000243a0080006460018000ada74a80006b094400003fcec518000131f9a4000323d48a0002d85828000026fa05800012c10a000032bf01000004ea6370002b4b9228001ac32914000091b080000d1d56d6000badee6c80001348470000091683c0001955ed7000212400980015af7bdc00009981ee00004ddcb600016e3909800108fa8400017a7301600004e0c7e0000c81b3080001271434000847481e00056c800b000027063f0000640d984000091c618000191c50d0002,
0xb56330000136f06400032cb4360002de9239000213571b8005d64b18800314c317800294af2670056a07731000013a29dc0003206656000048aa5d000027012e800013861dc0005b389a2000049cb0d0004a1270f00001348418000090803c0001955ed7000212410980015b15ca4000095c91c00004b026600016e4009800109160c40017a7321e00004d57290000c9d7078000b7262c40000998058000048e03d0000c8402e0000b7772d8000ad7581e0006b49a130005ea1d3680067af33480000958d0e000195785400016ced570001081603c000092ac0a000191d2d200016eac2a000108332b8000ad2e8ee00004df477000026fc1b8000b6769140008,
0x718f200019270480002b5840d0000139206c000320d1480002dcdcd4000024e96900006537b5800247364c4001385d80300002456010000640307c0005b0ccfe0000480a000000c868018000b62b07c000091640400056868c3000026c30b8000654b3c40000960dac0001952ea40007d49f3100043da41dc005005683e00004d76890000cb39308000126e184000093780e0002dd88910002133a2a800013958e800032d5a1600004a52660000cb571b8003464f988001ccc041e00004dbc190000c947058000b69b96c00009634cc00056e72070000244744800065622440005bcea4200004a6e480000c9466f000013379f400032d24720002db442800035,
0xd128000065930e800009cb4aa000426ae37000730e2310003eb80af0005524ccc400004dca62000027483b8000b6a50dc000094f4140001936a6400016d6316000012d08a0000ad6146e00004a7a0a0000c9b5320000b6b10b800009941b0000192e80c000359863680001338a6c0003291c48000048ca1f0000ca480980015ad9c3800009b719c0001948e1300016db423000628711880033db95ac0000499ad6000024ce750000122641c0000973dd40001909ca6000210cf6b0000126fb58000093800e000a894e620005eb4531000013a41dc00529544c400004dca1a000027622c0000649b9200005b9b5a8000423060f000024ab028000649b01400009,
0x426000048c01f0000c8d21d8000126d81c0008442c2600004a26090003588a5800001230388000097a898000190c21f0002108b8e8000135220c00009a94a60002dd98ad000025846b000064840dc000099acfa00019214910002b6cd588005d65398800314c1178002fb35a670069d844080000125b0180003202c000002d8e222000210330080015a243ac000091c006000190120000016c342d800108249fc00009048fe000048262100016c4a200000122790000009140040002dd76400000244f010000643087c0005baf112001759ca62000c52ff0f8000135da2400032ce5880000489ca60000cac4488000b79d15400009cac74000196ac35000026,
0xc3c80010855040000098b4620001939079000025cf07800108558140021e448c400123dd8770015ed5a0d0000139d070000325c838000049ac890000c97325000012e7ca400032614aa00004bd04b0000c986230002a28b9880017ab942e000049c8070000c9620b8000127201c0003258c1800056ea055000026bd52800065a8880000096c4c8000196b439000026fc1c8000139c8dc0005bd6cae000faa1a6200087aec3b8007c2aea1800009cb46a00004cb8140000caed1d0000b7ac954000adce46a00004cb8140000caed1d0000137a06400084ce92200004cded60000cb560e00001396b6400009c90700001969855000213571b8004e05498800299c,
0xd7400004984a40000c94f06000012ab82c000846845200004ca2780000ca3a1080001215804000321f0080002dc9413000359a24e800012a31f400032b201c00004c74af0000c972070000132512c00032614cc00056d9291000b0aff3b8005d68d18800a204fcc400004dca62000026e83b8000b6a518800009b940c00004d3aa40000c8a418000012e88c4000099912c0002d94a24000024eb430000125f01800032348480002d9da230002b4aa8500001275218000092f80c000191d808000210d2030000126d81c000d62ac0a0014ca3462000b0ae8030000134ea90000322909e00004b8c4f000025c73c8000b652bb4000099416c000193900f0000265,
0x3200015b5385c000d63600e002050a0a700187d7d060023a19ebe00a1f46761600004b0a660000cb39448000136129c00032bd0320002de74030000250304000064c99280005b9bdac000426ac3900002724218000139686c0005bd5c6e000fae18770008790d45800013160c400032a106200004d0a36000212b603800012b13e400009518d0000192e80c000212b7870000127081c000325d50e00004d86a7000213497d0000132d9e400032d291200123e12770009c10f85800012c299800032ce46a00004cb8140000caed1d0000137a06400084ce8860000482a9d0000cb560e0000139688c0000958c180001969855000213571b8003eb809dc0021e45,
0x4600019544ed0003feab0b8002506a81c001f513dac00004d78170000c8ca1b800013450c8000327689c00004bfe4d0000cb6b658000b70b348000d6ae42e0007f99e070005e85053800770be0a40000955066000048481e0000ca8b380000b6c4990000adaec2e0006b19829000025546680001320a4800032624c8000421b0070002b6a843800398278a400009b3c30000194bc29000026cf0c0000653f144000adaec2e0006b1941e000026cf230000136ba80000095488c000195b0180002b6b80b8001ac6782c000094e414000193166800016e5e40800012378f0000329f8a20006b558170003fcd314800012aa27c000094e414000192966800016d89,
0xb8000646baa0001511588000004902cf0000263f098000644489800009230080005689002000358cc11000012460100003290140000049f1100000ca491480001367b3c000d6114040007f99c8700087ac353800770bb41c0000992cc800004d9ccd00016cd603800109542c0000094883c000048facf0000ca3f668001086701c000adae00e00004d741700068c563a800012e49b0000327bc620002dc282d000210cd0380015a23b68000097e05a000191940700016c49010002a36101c0000911c0e000048920200016ec353800770bbbb4000099b1da00004d143200016ebc0b8001086608c0000931e540000493e050000c901138001093309c000093a8,
0xc00004972060000c82e5080015b50300001a37e44600004e6a0b000027121d8000649c4840005b3a44600042675110000254b05800065a58700005bc157600004aa60b0000cb0d0d0001ac6708c000ffd4c6e000fabf4820019226c500000121a46000009a75480002dc342d0002133442000013b487400032c40760002ddd475000212191680015b9aa1c0017a2bcea00004e74370000ca146f8000131fb68000320ac2c00004c24a3000213391b80015b0a8b4001282c48600004b320d0000cb5f3a8000b79a8dc000847e05a000569d8f0000ee26d6a00211191878000094a4520001959c2a000026d7580000136c060000adae42e0006b19cf4000026a60,
0x136bb3800032968a60002dab6480002108d1f0004e075058000090a402000195e83b00016f351b800108fc0b4000ad9b84e000048de900000ca0e088000b617804000842da1000004c10110000c829420000b66401800128a34e000004dc8190000cb50538000b728b2800009b9032000196a01c00016eca198001ff538c8001287e85a000a8df8f0000e3ceb558000129110c000321900a00004ba60f0000cae91c8000b7888ec000844e2420007fc342d0004a3340e8000137a0ec000328645a0002de6a87000730b0118000139a88c00009d4c6e0002dbf065000024862d0000649f1200005b48886000420c83e0002b4346b000012608180003209da,
0x190b6030002b5042f8000125808c000324144e000fa8225d000878d41e8000122c8f8000091fc7e0002d84a9f000026634d00006419a480000988db600019522a7000025cd268000654920c000ad0d09a0000485e010000c87c170000123f87c000841789a0000485e010000c87c0f8000b62c0880008417c80001758145d000c50d931000af707b040192eb84c400004b926c0000c80a31000012e21880000974cd80002d8225d000025e7360000644c17400009788ba00004be66c00016c9f810003478f2c8000090100c0000486a010000c94d058000b6c30a4000845d85600056a7c4800035815058000136bb38000324e0900002dd0c530002107d15,
0x13360c800032330460002dc342d0002131c1e8000130f8f4000098809a0002de5f0e0000275f2a8000659806c001cc12cba000fabe66c001548b43f8000136cbfc00032c141600004a73280000cb06500000136c38400032d788c00004d20a00000cb5f1c8002a2f81b00017a1180a00004a22090000c8da2f800012888240003236c0e00056e9237000026ac43800065a50f800009488be000196c02300002494120000655d8d00005b1f048000048fe1f0002b7611c80048eef9b0002701558c002199765d000025e22e800012f39b00005b3101e00004a740a0000c8aa4b8000132f1e800032b09160002d9562c00002458010000642d31c000096381a,
0x2dbf20f0000261018800064a0b6c000095b4cc000424323100002541050000644a9140005b7382600004bac0f0002b61a168004e0f11b000299388360000497c4f0000249512000064c61900005b488be00056e9237000026ac43800065a50dc00009c386e00004e1e3a00016f602b8000139695c00009d30aa0002dec239000879df3600048e729880092a0b4ba00004bc42d000024eb8180001206800000329b5a800042636230000261508800013a80700003233c460002dc2c2d0002b71c088000131f9a400032cbc08000048464d0000246a0180006412804000840543e0000491a2100035b300d8005842a974002eb79c3800004e221a0000cb1b3f0,
0x1ff98af80021e5b09600004a3c090000ca48598000b640a50000842d98c000049a65f0000c9575c8000b795af800128b39040000497cbe0000cb417a8007c31804c000097181e000193b413000025c309800012e503c0005b7705a0006b4624d0051820722800012e703c000328e85c0002dc522f000211f8490000132504c00032a3c6c00004d2283000211f95a800012e38e40000991c5e0002dc322b00002415000000653ba7c0005b2908a000424342d0009c1f3360005326896800009191fc0001960a79000026d16e0000658323c00009d791e00004ebe390003fdf0360002506a13c000098e81e00004c941300016df80d8000125f06c000092fc0c0,
0x42484130002b5f4188001ad0a8b4004337382600004c48120000c9da760000127127000009c26220002dc9613000212244a0000123c85400009a6c7a00004d385200016ece4900015b2484c000d68982600004c4e12000731dc6e800013762dc00032344aa00004b1c460000c8e22b0000124c18800032d16220007fbd2100004a247098002a30a018000092700a000195b21800016d110a0000136a86000032460120006b0f293000026ce490002512484c0015179020000bd42c2d001549d482800012ae120000324e94e00004dbc380000c85d0f0000b69f198000d62f8020000490cce0000ca7f370000b68711800009c2604000194ee6e00016d182f80,
0x136724800009b68300002dc5a120002124205800012a00b000032624c800004aee660000c98b0b0000121880400032ca4ae0002d8b6ac000211934f800012ca0340017a8ac24000d1c88120000264509800532ee0400000991c26000194288500002523048000656c8600005b1e52a00004d9c920002b642098001acfa0c4000ff8585a002bdb9ab200002488580000652384c0005b8ac62000423b08500002719830000122910000032a30640002de68370002b4ec8a0000132204c000328ac620002d9d2d2000212ab6b0002f4edc3400009344ac000048145d0000cb4588800108f7840000ad91c260006b42895000026ce428000129182400032b643000,
0x56ba00f00035a452a8000128f024000322041e0000491204000212ce4900015b243d400009ac9b0000190f270000026a81900006567248000ad774200006b38e0f0003fe4c1e000013a41dc00032046560002db900f000211dc1680015b2684c003b88c00600004b188d0000c87678800013719e0000326311a0002dd9e9200035a47098001fee78c00012876938000048232b0000ca4b098000b6e40d000009a086c0001959e09000026d75b0000123c0100003248c120002ddb0180003fe4409800250e793c001cc7705a0019ec624d0040d9fd330000120b084000321d92800004d96ab000024810200006567a48000d691c260007fc56310004a1da4a800,
0x5afa8c4000d69105400004dae180000c8794680001367248000847d02000056c341200035a45230000129e82800032954660002dadcf9000210760f000013719e000032b3d240007fc8e550000251e048000644091800009d2caa0001922a0900016c89020001ad67248000ff9202600219b9c62000026e83b8000640cc3c000096545800019580ec00016cc853800012b703000032afc6c0002db2c90000210c9430002500d8cc000095bc18000195c41900016d365a0001084f988000adc11780006b0aa4a0000252905000064520140005b9792c000420225d0002b6e85b8001ac72c340038f75234000048f20d0000254f32000065672480008477020000,
0x6bb6100005460908800aa5180880000957016000191cc4400016d3125000012c7118000325b95600004b16680003fde908000251223f400009c321c00004e4e3b000027561b8000640daf00005bd20ee0006b3c0100003fe4b098004e0fc250000091e50600004d9c9200016e4909800108f0a0c00009b392400004db41800016e4209800108f5040001517e59e0000491805000026f33d80006491a54000847702000056c88eb0000270981000064ed0400005b91c26000a8c102d0000260908800b4918934019057086200004c88120000264509000012ed0400003291c9e00004c9013000359cd3c0000136782400009b5d6c00004db01800021219090001,
0x5b39cc00084154ba00056e086400002594150000658685800009c70ea000196b8730002b41b2e8001ada41dc001f52d11600004cc845000025001380006532bb00008406cba000569a822000024032e8000647298800128c9d82001b34203c000027351b80006475bd00005b78c20000424943b000027270d8000657d0ec000096141a000196ac370002b5e0080001ad2684c001a37e12a00004d9c8400002522048000643c8100005bb5c3000056c8a13000359e841800013670ec0000948c12000195b218000212420980015af5840001cc7e42600004c10010000248c020000652404c0005b761420000490c01000024490f8000644601000084914260005,
0xccced000211dc0800015b16048000d69156c0000490205000024c7030000648a8240005b2240800056d9c9200035a16090001fef7a9c0000916d1a0001959c9200016dda080001091612c001cc92026002a9414b200002488580000652384c0005b8ac62000423b118000026ce49000065168480005b9096400004a6e750000248d2d800064b6c50000095dccc00056c561200035a44090000132284c001a376de40000499c33000026b6198000135e0d00005b9b5e800056bde1000035a47098001ff0a25400009b3a54000048f2040000c923048000b76c860000ad908260006b3e8310003fe151680095d0597400009c043600004e82e5000025575c80006,
0x950a400032b399a0006b1ac070003fea85800001209884000324889a00004c7ecd000210ce0380015b5c01c00009ae82e0010f2f118000026ce6d000012fc0b4000329bce20002ddb25c000026da0c0001ad5b05c000ff3300c00004e30370000c8ed790000b6ee13c00009924260001943c4d00016df97a0001ff5305c001283482e000049aa07000a657c0b8000126601c00009aa10e0002dafa0c0015ef5153802162220200000923c0a0001945e1200016ddc2700010891824000adb64300006b0f22000002616090000648e0240005b2261200004bea100000ca16090000b643010000844852a0009459c9200091e423c8000135b8d000032b38300002d,
0xdc3c0000c921210000b72f1f800009b40a0000194fc51000358ce038001ffa323000009d65ae00019254da00016ddb79000012fc354000ad3300e0006b6921c00087972268000131f8a400009b399a0002de721c000210d36d000012de0f400009bb4c600004952050000c921130000b77a25c000d6cd0380007f9ac07000731730600086761bd00000935c0e0001954e07000026a87a0000126681c00032ae82e0006b2f046000027085d800064ee08c00009be8fa000193f2f40002b6a70b8001ac6936000009b8db4000193b868000024a331800064fcbd0000ad3280e0006b56ea50007d57d06000629a83b00000975c62000193be6c00016e4b1c000012,
0x806c0021e364c400123ba66c0015ef093b00001371064000322812400004c92920000264a4a8000b650960000096692000019420b90000255c4080006509218000ad9913000004de8970000ca654b0003ea711880021e724d800123e19020050382136000013a2b18000322624000004dd862000025c431000012e99b00005bc24d800004e19020004a0266d000012fc3540003235c0e0002de6a5100002418760000650a3480005b3540e000426741c0004a1726a8000130c8200000964c1a000196ac8c0002134a0e00015a650fc0000957c16000196ac1d00016f242c8001098496400009c9cee0006b68e1c0003fccd038003eab983000366b0898000048,
0xc0900016ca27a0000127408c0003228c0a0006b1905f000024a302800064649780000905c80000190d31900016ea115000013408d4000322d40c0002dc18110002131c520000139706c000d6a890c001611b262000badf086800c9176188000097116400004a18090000c8c1030000b64d814000843ad0e000049da2300035b1b2c0000127508c00032768fa0002dd58870002131c0e0000137107000009b8c320002de5e1c000026e20e000013718640005bcc0360014c9ca62000b09c9088000125e81800032c6d3800004d50320000c9dd118000130d0b400084c707a00004c3e200000265f290000642b0f40005b8809a00056e5ea4000026a0500000659,
0x14c0003295dc600004c164d0000cb5a5b000013ad8e000084bc9c600004c164d0000cb5a1c0000b779a580021e7ccd800123e8a02000024da6e0000128882400032158040002d9b6070002b4c8720000137eb54000323250800004e1aff00002714398000b7509540000963854000193f41100016cbd0300010995a10000ada890c001383e06c000a674863000a524fc4000009cb50a0001939c9700016e554d000108289d8000093a026000048f4040000c81c000000b68e984000ad149b800004900040000c8184e000012a58a80003207444000568d8610000266a0a800064a58a80005b07044000420da40000bade73600062871350000093a4100001922,
0x330000c85a0f0000b790af800084b094e00056e98a50005e93705000346b7030003e15683000004a26b30000ca3a4680001221a9c00009ad5b60002dc76cf00002482888000128d2500005bb2c4400004c98950000c8872f800013a4aa0000324756600056d9c92000879730600048e94884000097b210000190526f0000240537800012038000005b9ed8e00004cfd030002b42f168000130e0c4000098505a0001947469000025c827800064593040005b8ec5c0007fc171b0000273e8c0000654e470002995c818001612540a0015495d05802496c98a809ae8670d800004e8ac60000c8981680001346a90000328a59e00004c8e2f000212563f00001336,
0x94001a349c14000e62fa0c001029538e800013458c800032ad5b60002d8ee880000245b468000651d234000090f91a00004e7c8800016ecb1a000012038000003243c120002d90e23000025f96a8000648eacc000d6b392400123af20c0009c1292200001224c98000322d404000049c0070000caa8638000b6779a800009cba1e0001944aaf000025ef378000137f26c0005ba6624000d1ace0c000731410500090aab1b000009704a400004e3e380000ca556d8001083b87800009b7cf000019474aa000024d25280006565b24000090099200004e069d00016ece490003989c028001f55b47600004c96950000c8da678000135b33c00009d102c00004d94,
0x9000025fc4d0000134f05800032c75ae0004259c95000025e84d8000657da740005bb51640013826e0a000a65718280001398960000324155a0002d8fb13000025107c8000121788400032c400a000049ec080000c8e1208000b6efa6c00084cb60a0007fa4513000026d465000012e8ad400032b596400123a4e0a0009c17706000af6af02c015d163d1a00004ca2780000ca3a4b8000132ab6c000328ec6a00004b78780000cacb280000128032400032008b4000048623e0000cb034e80015b67248001cc4fc14000faada770000248268800064688e0000098fd240001955ca70000273c8d800012591cc000092f8be0001906c5d00016d1a3100015ba2a,
0x55255c1800004a740a00002577158000b6ad934000091c47a000196b83800016eb2198001081336c000ad8e91800004bf44f0000c85f6d8000b71dab000009a84a400004d18320000cac01b0001096588800009930260001921a07000024ed0400006487824000ad21cb200004892a80000c91d59800251672480033d5d818001b32520c0000252b2e800012110f800032489640002d900c7000024536480001203800000321b8440004210ed10000264b4a8000648e92c00009b2d2400019490b30007316c060003ea9d028005cd5741400004ae0f30000266d4e8000643f1fc0000905c0000019104d100016c7256800108883cc000099b53a00019224f,
0xc882100000b740b94000840cc6000004de43b0000c852750000b65e0f4000090907e00019020ad00002466200001086102400009209a2000191a30f0000250d2080010996c14002704b0140014cafa2c0010cd548d8000121307800032944f00002dc74d4000027211c000065289e00005b17dd2000048441e0000c9ce4b8000b72ab6c000ff8ee360000484c1e0000c9bc3c0000b7659e0000099815800004d865200016ece490005329f828002c25b63800004c08570000244d01000065593e4000840a0f800004cc07c000026ee718000b61b1ec00009298f600004cca7c00016e110f0000134b8cc00032cf0700002de551b000879270500048ebe83,
0x5b2410600004c18ea0000c8a2218001ad8d31c00009cd9e600123a540a0009c19916000532b93e4000091ad5800019438f90000246b56000065acb5c000ad1ddc200004854200000c85b468000b71d30400009089a800004d2ad900016e3b1c0000121e80800032b006c0002dd969200091d99068004e0949e0000097357200004e263b0000c8a45a0000138a8ec00032295d400056c1478000026f5830000131d8b800032944660002d84a1e000213431c00015b97ba0001f56241a0010f2824900135d7315801c42a8960000091c9dc0001915a1a000024065e800064ecb44000092456e000195f31b0000271a79800250b883000151504340000480c00,
0x68d4f218000126209c000321c9920002d92a0800002510048000646d01c0005b29cf80004238288000025d54b8000652a90000009ac4a400019540ca000026a6380001092da680021e5f01800123b0c0d0009c1373d0000128eb6800009bf53c00019490b30002107744000012dda2000009b7cf00002d8f21e000026df3c00006520a9c0000910d2e00004b82db00016ece490003eabe0300021e61564000049007a000024873d0000128ea9c00009d6c70000194a8b500016c7759000109242cc001285b018000a8b2c0d000ee13820000012028fc0003284d800002d8ecb7000026438880006567b64000d62b58e0000499705000024151f0000656794c,
0x9c71aa00056d5895000025185c8000129017c0005baed5200123a580a0009c1991600095cb921c0000914c44000190f2d4000024226a0000134ab640005b8fd1000004ca2780000ca413c0000133022000009b0ca40002dd9c9200068d3f05000398c2914000091b192000191d6ad00016c7d5d000013b196000032a19dc0002d87492000024403e0000122c8fc000d62355a00004a20b9000024c82f80006475ab40005bb523a000049d6ad0000cad6590004e093828002996588c002572ec460000257715802162a7030000096181a0001926e0c0000258506000012cb0340005b4e01400004b160d0000c97205000012c50280000966c1a0002dae62b0,
0x268b6a800013460c80005b33c9e00004cde6e0000269e2a0000b66c0e000009944a40001940adb00016eac5c8000128c2e400009480be0002dd76a90007d5990680043cb3a30000098b920000190d4310000260a268000655938c00009d414e000420e2bb0000260918000065423b00005b8c528000049307a0000cb6b56000398c4834001f55e4180022e274210000243a0f0000121d8880005b1a87e00004c270b0000c8713680001328a5c000328c5080000493a250000248210000065311e800084dad58000e63180d0007d53f6a80001345b5400009a30640002d99e95000025ea4a800013892e40005b36038000049ac070000c8e9118000b6fc3500,
0x843ac4600094674d5000b08c9168000131292c00032a09020002ddf687000027576a00015a2c8fc000d6901a800004b1a0d0000c973158000b69f8b0000841607e00056c824e000730b0270000123c0fc00009901660002d99a780000257706000064c31a00005b4fd1200004da2af0000c979160001ad20938000ff0ede200004e34820000c8791f8000b709bbc001a33384600004bf24e0000c8781f800013202cc0008439c880026bdd323005a794c4a0000137614000009b646a0001964c3a0002106a85800012551f0000321c444000049547c0000ca312c0000137294000009c74aa000195d2190002136b560003eabc8300021e6301a00123a6ed500,
0x2b5228e8001ac0b168000ffa90de000d1ecac90015489305000012c5834000325e01400004b14ac000025ba07800065742600005b4e81400042316b5000025c93a00001338060000099d4de0002dcc69a0002b538050001acc6834001cc5e44400004be6310000c9ba938000134f150000327201e0002ddd87a000212503d0000136f1e0001284e014000a8ae20c0005e9961f000012912c800032969300002dae60c0002112c0500015acd8b0004ae2a81a00004c3638000027310d8000650f0b8000847ee3800004826bd0000ca8c410001fee3938001281e47e000a8e72a40000268b19000064ef1f40005b3a57a00004d06810000c9d9168000b7470c800,
0x84250560000491a040000cad2578000127709000032988de0002dda818000358ce220001ff75264001cc9041e00004a700a0000c98d068000b6bc99c000841dddc00004a705b0000257706000064c31a000084b3924000a899c440005eae34c800347242cc0045c0e966000048ee0f000026eb1d0000654e2100005b45cd0000049d6630000ca991a8000b7770e800084469a2000a8bce0d0000252b25000064f727c0005b2c88a00042576980000259b06800064b98300005b4b09400042578e0000b086c5000001309bbc00032a78de0002de20ba000210723d0000134e210000320ccb40002dd0e22000024e103800064748200005b204400004217625000,
0x25e4080000646708c0005bc686e000424282d00035a6f4e8000133c27c001cc50414000fab16c9000024071900001274a30000327742e00004cac9a000026580a0000b737b24000099e13e000942540a0005459b06800770bb084000097b21000019052bd000024141080006505c700005b1a1920000480e5b000026cf6c80006413100000841ac0600004c348c0000c8fc8c00001302af800032a72060010f2540a00091d99160004e0bb8ac010b15281800004b180d0000c937338000129d028000096281400004b360d00016d7624800012bb8ac0012852cfa00004c2c8c0000c894220000b79d1640008490196000049eecb000024fe300000b79c964000,
0x21ddb20002dd1623000026a819000064ed848000093a118000193b8d50002b7198f8000136736400032c69a8000faaf80c0008798d0680095c9c2c8000091ed6400004c8cd100016cad1b0000125410c000321f87c0002dcf06f0002128b46000012ed88c00009a9c4600004d583200016ddc6a80015b8ca300000976c06000049da230000caa6788000b6ee354000adc69a8001613160d000bad7c40800012ed9b4000097989600004c464f00016e6d6a000108fc20400009bf51a00004c2a8d0000261a168000b736b5000084c71aa000d1adc0c0007319916000a009d02800009628de00004d0c9d0000c80719000013a923000032775a800004bf21a0000,
0x58506000012c30340005b56dda00004b9c970000c86a1880001272a2c000321c52e00004c629d000026fe688000137fa1800009a2da80001963c550002b76927000013711e0000327392e0002ded6ac0008798b0680048eb91e0000097349e00004d1ca40000ca0a268000138f0e000032bd43c00004dc6380000cab37a8000b797ba0001516281a000bd2e62b0010295e0580296499830000096301a0001926e3a000024b88180006435078000090e4440001900ad1000024461e0000643c8fc000ad1ad28000049f88f0000c8714b800012539f0000328c47600004c14e80000cb6b5600043cbe830002476323e00004d9cd90000c8ad4180001308b040003,
0x6241a000d1afa0c0021755306000012c2ad000009415920001900e32000024b06a800064ee85c0000936152000194deb4000026520a0000656c1400005b9e13e000bd2fa0c00068d8664800012038c800009c71aa000193ba73000026c20b8000659b0dc0005b7e10e00004c2c2d0002b66f648000133c27c0017a5b818000d1b2c0d000ee154598000132512c00032846360002d8ee88000025bc44000013289e00005b1e51000004ca2780000ca415380001221b6c00032b3924000d1af80c00073185590000124026400009c193c0001910e410000274c880000648eb04000097f896000190eeb200016e48598002a2b60300017a6581a001c7aac0c00002,
0x332d000064912c80005b2013200004e0c9e0000c887668000133e000000099d42a000193ba1000016f0a3f80015a8e96000009d1438000195e4b500016e485980043ccd834002475b0a400004d2c830000ca118d8000b63b9e00000916d1a0001947436000025d118800064709b40000986824000193a23100016ebe528001ad1d85400009aec2e000194c83600016ecb4900048ecc834002705b54e0000488620000024790f0000641b2840005bda6300004240a3500002667290000654b29c00009ad5b6000a8b140d0005e97c218000132d48400032beda80002d9604f0000268e6b000064edbc400009beda8000193f2100000267c3f8000657eb540017a,
0x281a000faaec8c0000262e480000643534400009119980000488e0200016c71538000136fa5c000328c5b600004b76970000cb6b560002f4c4834001a35dc56001f0ab40c0000258506000012c68340005b56d0e000048a6220000c8796a0000121135000009a55b20002dc7e88000026df3c00006520a9c00009d0c70000193847800016e674400001361948000adb3924000faaec0c00087985758000121d078000090ec440002d8d4080000262509000064e889c0000984862000194c87c0002b4713c000012e483c00032990f80002dc62f90000242f1e800064dda5c0005bdad5800123ae40c0009c18c06000012c68340050057416009f2a623e000024,
0xb6b800398b8830001f56581a00242aa809000024a6028000657b10c00009cc8b0000420fc13000026cb0c000064413440005b4407c00004d471d0000c9124c0000120d0f8000092882800004d0a360000c8a84c0001097da74000d6b5164001382f20c000a658a38000012250c800009859180001919e330000261e090000647488c0005bc686e000423b607000027460e0000657eb54000ffaaca400004d2af90000c850538000b756050000097053400019578a90009c16706000532cd9200057b55e140000498b1d0000ca6d4c0000138aa74000841f97200004904d10000c910028000127381c00032cda2c0002da24d10000270a5c8000656a2c8001cc6,
0x1900002d9b0070002133655800012820780000918d9400019442c8000210d00380015ba301c00009d2038000d189e70000025c736800064f40c00005b8c85a0004219e070002b4466d800012fd0b4000323280e0002d8960200054750038000122301c0000912c040002dea2a7000ee17d060023a157be40a26f5fc1800004b0b0f0000251f73000064ff060000092212a000194744d000026672900006548350000090883c000193762e00016e9a85800012dd8b800032a84a40006b596d70007d5790600043cc6938000091e43c000194a47800016f5a7a800108ff060000092212a00019474a5000024508e000065483240000996c28000195c07800016ec,
0xe80006586158000add24380006b1941e0000275d23000013b2a80000095648c000196cc1d0002b7460e0001ac6682c0000950014000193526700016eec40000012448f000032c30ac0006b6741c0003fcd314800012ada780000950014000192946700016da73200015b9a870000d63580e002050aea700187d770f000012958a400032d705400004ecaab000027660e80015ba3870000d6341e600004e681c0000c8d9548002a2278fc0000919d9400004c42120000c86f138000123900c000ad128040006b196210000247201800065112800000945a2000019456290000275d650001ac22808000ff3410e0010f6a2a7000ee17c860000131699000009d7,
0x6c0002dcb870000212371680015b53a1c0017a2c48600004b6e0e0000cad1380000b7538c8000847e85a00056a14f0000ee2fb6a0021114aba000009be9d000004e303700016f4a0e0001086588c000093024a00004938050000c91f130001097a098000094204600019660e80003ff390e0002506a01c001f5159aa00004e941c0000c8ca190000138c0dc000327649e00004bfe4d0000cadd680000b71a348000d6d1c380007f99a070005e85753800770bb0a40000956c700000484c1e0000cb193a8000b6d3990000add24380006b196290000255b6400001311a340003269cc8000421ac070002b736438003982b0a400009d743a000195d8290000275d,
0xa0000b7418d8000844fe400007fc702d0004a2a60c000013330d8000328dc5a0002dd4e87000730b2118000135382c00009a106c0001927f2000016d07118001095644800009528160001957a1700016e775d800012ad02c000329fc2a0006b1a0230003fec5190003eafc08c00009a9c4600004d8a3200016dfa3280001236168000324dc900002da08430002107e1f00015a1db54000093200c0001904ed5000024b6030000641aa84000adcb980000d1bf682001922fa38000013560c8000328c9c000004c42db0000c82d0d8000130629000084aac6400056c662d0004a0af500000121dc6000009cad460002dc702d000212a6420000136d86000032a08,
0xa0002d81c5e000025e5368000644c9780000978cbc00004bd86d00016c9c81800347482b40000900c0c0000485c010000c950058000b6d20a4000845f05800056a6e480003581b05800013b2b24000324fc900002de28580002106315000013b2b2400032ba0b00002daa848000210731f0004e0841d4000099582800019584a700016edf678000132b05000032b082e0002deb0380003ff351b800250fc0b4001519b83600004850010000ca661b0000b7538c8000847e85a00056df826000024894a800065040440005b0d802000421730d0000260e08800064142100005b3040c00094636f0000e3d09580000128210c000321f80a00004b980f0000ca5b1,
0x65a48e40005b18848000048ca1f0002b6d31a00048ef01b4002701398e002199705e000025e32f000012f29b40005b2f41e00004a820a0000c8a44b800013761e800032d41140002d94a2b00002451010000643a318000096b01c000190ea040002b5222f8000125908c0003248c4c000fa81c5e000878d51e800012290f800009194800002d8469e000026f14c8000641d23400009905b40001963ea7000025d4268000659020c000ad0ec9a0000486c010000c862170000123287c000841e09a0000486c010000c8620f8000b628884000841e47e001758165e000c50d731800af704b080192e94cc600004b8e6d0000c80b31800012e298c00009730d,
0x4251a2300002633088000136105c00032334460002dc682d0002b68e08800013109a400032a849a00004908040000c82301800012128040008406c3e000048e62200035aa20b00058427178002eb7942e00004d06150000ca8d3f0000137d0dc0003232c460002dc702d0002128e1e8000131e8f4000098f89a0002dd430e000026d12800006551058001cc124bc000fabd86d001548b53f800013b3bfc000329dc1600004a81230000ca7850000013b338400032b408c00004e3ca00000cad11a0002a2f49b40017a11c0a000049e6080000c8e12f80001279820000323880e00056d76320000273a438000655e0f800009410be000195a4230000249612,
0x6582a780005b2a888000424702d0009c1ec3680053269168000091f9fa000194ee790000275f6e0000653c25000009b412800004da2340003fde9368002506a938000098701e00004c581200016dfa0b00001262858000093180c0002dbf60f0000260a180000649d368000095c0cc0004246e12000025cf180000129d0280003224c880002dbaa0f0002b638168004e0f19b40029936c2c0000498a4e0000249312000064d51900005b410be00056d76320000273a438000655e0c800009a006400004d023500016ed2290000134f94800009af8a00002dda634000879e03680048e6f18c0092a0acbc00004bc62d00002509810000120800000032beda8,
0x4a0a080000cb670e80010912048000ad7b4600006b4662d0010cdd553800013280cc000321dc3c0002da6f0a0000255524000064a0998000d631402000048d8c90000cb0d398000b678118000099ee060001960a7300016cfa2f8001ff51af80021e5bd040000498abe0000cab32580001280020000328a95c0002d8ce8f000210b9638000126997c00032579720002dd3abe0004a35c7a8007c327048000097201e000193b212000025c309000012e883c0005b7785a0006b49e4d0051820422000012ea83c000328705c0002dc8e2f000211fa468000131604800032c747600004e3e83000211fb5a800012e48d0000098a45e0002dc6e2c0000241b000,
0x1ff248c0001287652000004eb88d000027680e8000b72584c000848901600004a722b0000c9a732000012be998000326a43600004870010000ca9b290000b63aac4000846c53c00004b640e0005ea49098003471304c0000989c240014cbbc100000262909000065192180000941410000196ce1d00016c5f48000013ae234000ad890240006b3da300003fe3416800af6ea2b4000091b956000194521200016e4918000108ec21800009a2e16000048b23f0000cb1a1b8000b7530c8000ad42a2800004c4c120000ca49180000b683b4800084ce5aa000bd3bb08000024d2288000120597800032ade24000423d0100002b629090001ad1924000009d710c0,
0x196ba08000027655b0000122f00c00032414100002decc1d0003fe2609000250eb138001cc7785a0019ec9e4d0040d9fe090000132104c00032765ce000049b69c0000267b890000b716848000849091e000048be1a000027291e8000139515c0005bd711a00056c561200035a44090000132284c001cc779ba00004cbcb80000c8d228000012d61180003236ca200004932630000cab7890001fef8040001288a424000a8c64060000249f02800065b38740005b3cc3200004ec61d0000c8fa040001ac2fa3800009d711a0009445612000545e6080002f51a0b400552734cc00004838220000c85c47800013acac00000919c06000196ba8d00035a290900,
0x65718e00005b5c5f0000420b81e000026553c000065aea34000ff8a4a000004a00080000c867230000135e940000323dc100002d8de0300035b5c468001ff150480043375634000048be0e0000254c32000065ae234000847782000056bae0f00035a2728000012800200003219c1e000048de030002135c4680015b153d400009d01b0000190be75000027361b800065ae234000ad76c200006b3920f0003fe2e1e0000135d1c80003203a4c0002db8c0f000211de1680015b17848003b89380800004b54920000c85c788000132a9e0000326a9240002deba8d00035a29090001feeb0c400128765380000481d260000ca2d090000b6e30e400009c407600,
0x56c4ce60000267b81800064ec8400005b8a424000a8c1c2d0000260f08800b4927934019576fcc600004cb4720000c81387800012d98ac00032d39ce0002d982a70000257106000065a68ec0005b6d12a00042184850004a0151c000012b603000032950280002da7ab40002109c3180015b3b2f4000d61389200004a560a0000c8aa028000b77625800084038bc00056cb4b8000358de8400071ee68c0000098982600004c4e13000025d90800006514938000098a8240006b3a8780000275d04000013b2ad800009d983a0004246e130002b5ee180001ad130a800009d943a000190be920000275c46800108f6840000ad8e0260006b44e460000253605000,
0x642f80c0005bd943a00056c4e12000359ef41800013ae0d80000941410000196ce1d000212240900015af9040001cc7ec2400004c1c010000247201800065150480005b76142000048d8010000244b0f8000643900c0008489c2400056bba100005460f08800aa5270840000955416000191be4500016d3324800012d6118000325c56000004b52670003fdf008000251133f8000099fa1c00004d3236000026c8190000640aaf40005bae8e40006b3be100003fe2d090004e0fd23c0000917d0600004eb88d00016e2b09000108f0a0c00009d711a00004ed01d00016e2409000108f8840001517ed94000048e405000026653e00006482a400008477820000,
0x96b88d00016dd9080001092512c001cc8a824002a9420ad0000246e55800065148480005b92460000423b1180000275c468000652584c0005b8915a00004a7c70000024732d800064b8450000095f4cc00056c921300035a260980001313848001a3775e4000049a09f0000268d0b0000138e86c000322bc460002dd58320002b6fb798001fef4040001288a424000a8c64900000275c928000122f80c00032414100002dece1d0002b624090001acf68c0000ff8cc5a002804223c000026a71900006484bcc0005b788200004245836000026990b000065360d80000968c1c00019590320002b5df080001ad17848001a37e92000004eb88400002504040000,
0x359b900000957972000195b26e0002104e2f00015b3b190000096c854000194fe1b0000268e38000065671b8000ad054bc0006b574720007d4b54500001379110000094784c000195e6e7000210152f00015a6a88400009010bc000191bc630004a299610006cd05024000092380a0001949a1300016dde2780010882820000add9c3a0006b0be2000002634098000647f0200005b1be0800004bdc100000ca34098000b63600c0008440d20000946b88d00091e243c800013a28e400032d703a0002dde8e8000211de0800015b2504c000d689d6c000048ce05000024c0030000647b8200005b1bc0600056eb88d00035a34098001fef429c000091d5240001,
0x1b20700016ea72b0000120939c000328c9a40002d9a807000212ac0b800250bc358000098dc1200004b620e0000cac8488001095e05c000ad3288000004ab00b0000cac80c0000b74b150000849eca800004d327200035ab90b8001fe6781c001f55e418001b36a04c000024881e000064819080005bbb0fc00004ebc550000cb0c2b0001ac6801c000ffae12200004d96d70000c92c6d8000b6eebc8000097e9ac000569960700035abb0b80043cbc134000098845200004eb8c800016eab0b80010869b6c000096ec7a00004cbe62000024a3028000648189c0005b9992e0006b54c170003fcd803800398bc83000433d454e008588825e000026730b00001,
0x3d2ec000327784600004cd87d0000c9fb7980015b9a870000d6345b000004caadb0000c9de3380001254988000327ede6000569940700035b45528003eabb83000314b09ce00004ba0300000c9e0368000b7168cc000094b052000196b8c8000358d8038001ff9b2ac0000906444000192084d00002621640001086801c000add180e00004e901c000879728c000013ae36c000097e85a000195fa7600016f672e000013b4074000d6d10380007f996060000268a1900006485bc80005b7789c00004c56120000ca3c268000b6fdbcc000ffcd038000941a21c000024d403800532bb0700000932c0e00004e6c8700016d7706000af761b6c000097e9ac00019,
0xaa1400016ea20b0005326f18c002c271c2200004988060000ca8d4e0000139b0dc0003276c4600004c702d0002128e1e8000131e88000009bb4ae0001909e3d00016e3e2680015b50a8c00009cb9400001954416000878d73180048ee61b40057b9ece200004ca8140000c8a64680001315a34000098b1200002d94e53000025b84a800065052e4000095550000019418850002b6f24c0000133325c00032bcd2c000fa9b663000879c73680048f3f40c01437088da00004d6ec70000c899908000132f18c00009714c600004b986d00016e7b368000133f40c00128091e6000049b2070000cb35038000139b3cc0000933c0e000196901c0003597223000013,
0xf9c400009418c2000568b2dc00002466018000640927000009528540001902e210002b4866a000012dc83800032a182a0002da942a000210161080015a438fc00314794da0019e9b6d400002507048000647c0200005b2a1e600004a0c230000c8a9028001ac6097c000092a40a000191845d0000241d1f80006441c640005bcbc5400004e1e3a0000c8b4030000b70904400084a394600004d401600035b30428005846b98c002eb7a61000338cbc63000025c55680001277020000323200c0002d93c0500021109438000128588c000d6a34a600004a10230000c9d93e8000b79d21c00084a382e00004ca817000026550a0000b75085c000099502e00004c,
0x6aa000025e83a0000133826c0005bc9e22000d1ad00c0007313a0500090aae82c012746c45404d88afc6d000026b7638000644cb8c000098449a00019598b6000026cd198001093238c000098449a000195983300016e6565000013148b400009c6d460001948e2f000212e43f0000137d16000032b952c0010f3d86d00091eb70100001270b70000093cc100001909e0200016ce20380015a60b94000099bdac00019184840000267f7f800013431b80005bcbca000004b582a0000c9f8088000b66201800084a750800056e60850009c1e9368005335d31c005292722000004d3e860000c9d54b8000b771a640008416024000048c0030000c816000000b67,
0x28005525592400004dbe780000ca1c4b80001371b68000328747400004b76780000cb592a8000128f33800032008b4000048703e0000ca754e80015bae234001cc4e014000faae07200002468660000646929c00009aba38000049606e000024c52f800064179780005b3f0c600056d6e3300002621468000659e294001a34a014000e62ee0c0010295a53800013488cc00032d0db40002d8ba8800002475490000650e248000090f52400004d608800016f591c80001202800000323c4100002d8da23000025fb6b0000647fab8000d6d711a00123ae60c0009c12b2280001225cac000322d004000049ce070000cb36630000b6869a800009a821e0001948,
0xce000026754e8000b7ae234001cc4fc14000faae0360000262d4800006470b2800009ad89a00004c86130000cac4190000b63a07800084a4d7c00056ea0a700035abe65000013a2294001a34f814000e62e20c001029530e8000127aab8000328712400004880a7000027436d0000b70eb28000091a224000049f88f00016f591080001317240000321b4be00004d76a90000c8ff5700015bae2340021e5e41800123a5622000025f386800064141d000009014e80000480e0000016f096300001386408000ad0d86000004c642d0000ca1c34800012e3138000322c1840002dc3a2d0000263a170001ff08c7000009ac230000196551b000a65780600058496,
0x300003234a1e000049de410002129f850004e095028002995dc5600219ab71c000024240f0000656f9e00005b871a800004d26330000cadf3c0000b63cbb8000090843c000193aa9700016ee36d0001ff0ec70000090903c000193767800016f593c000013772c400009d44ae0002deb88d000a653805000584b846c0000981ca4000048a8020000cb407c000108149ec00009980f600004ddce300016c2f3e000012501f000009bccf60002dc1631000026641b000065570cc0005ba72380010f2500a00091d7706000aa4af02c015d16b4da00004b7c57000026911980006571b68000841743c00004ca2780000ca1c5780001268a9400032d659c00004804,
0x2000210f27a0000137da74000323d1f000004bf8990000272c0d80006547b5c00084d712000004bde9b0000ca6d4e8000b7b12b4002704f8140014cadd0a000026a32980006491ac80005b18e26000049e4f80000243611000065410140000945012000191b44100016de04d8001094fc28000ff4122600004ec4cf000025ca5a800065b22b4002474a014001382fa0c0015ed5729800012463a4000322b82a00004810bc0000c9da66000012492e0000329ae3800004d18f40004a16e060002a29d0540000902000000190d02000016f0f720001081d0c4000099906c000190b2ef00016cc31e800012131000003203564000049003f000210c904000012343,
0x8002996d08c002572f8460000257d160020bea8830000095041400004afa2c00016d5406000012949340000922c7a0001959c3300016f401c00010812368000ad8712200004bf04e0000c8796d0000b70eac400009cbcae00004e34370000cb4e1d800109ac884000098b824000191de070000250b0480006478820000ad1b4a800004896a90000c8ff57000251ae2340033d5f018001b32565e000024211f000064822b40005b1998c00004898ce000024050000006444084000841b59800004c5a900000c8ff25800013aca34000328a95c000e62de0c0007d54105000b9aab028000095b5e800004df69d0000c8643f8000120e800000321a1980002d918b,
0x246810000065781e800084b7562000e63540e0007d5386b0000138cb5800009c686e0002d99a90000025f148000013422e40005b3582e000049b0070000c907118000b6fd35000009a39ac00056e7490000024fa5c8000128117c0005bd255000123a540a0009c1b71580095cbc21c0000913042000190bed4000024216a00001391b640005b8851000004dbe780000ca233c0000137722000009d44ae0002deb88d00068d3805000398d1910000092199c00019212b200016c635d0000136a94c00032c51d20002d8668d000024433d80001229100000d61cd64000049e4b9000024c12f80006484ac80005bd8a3a00004a12b20000cb64568004e09402,
0x169e53d1e00004cbc55000027671d0000654c0d4000842120c000049487b0000c88b10800012521ec0003293ca600004cae550000268f280000652d85000084b7562000faae60c000879aa0700048e9f35800009c65ac00004e343700016ccd270000137e9cc00009cb0b20002d9ac33000026df2b800065013680005bce972000049f4b9000025022f8000b7a4aa0001f56dc1c0010f2d0aa000026235700006431a540000904920000048300000016c644e8000137b260000323d25000004944980000cb64568002f4d3838001a35cc180020528222000024330f0000121a0840005b2108000004c1b060000c88b360000136fa5c0003293d080000493425,
0x12b8a4070000131c8cc00009a8c2c000194782e000211f98d8000120caf000032c69040007fb924f0004a05f200002a355a8c00009c646e000193b87d00016d075e00001388a00000327685a0002de3837000211091180025156358002c23085a00004c864b0000cb10400000b736a1c00009b25a8000568a44000035a226a000012d5838000325e4580002da702b000210512000015b1193c001cc2c89e000048bc4000002622570000b6679e0000095f418000193486700016d3844800013afaa8000325cc560006b4464f0003fc3478800013462080003217c800002dc1aea00068cd011800012fd93c000321788000004c44ae000210e0228009af2dca0,
0x96e41c000192f20c00016d2a24800109a537c002c22194000004c1aea0000cb2c3a0000b7412e800084230f400004e54840000c83a2d0000b78a884000093680e0001920e0900016c67100001085c094000ad4123a0006b0385a0003ff323a0003476bb38005522541400004b520e0000c97205000012d42c4000096e81e000194b49800016d4105000108d4ad40000971cde00004dfc1d000027033a0000b778a64000ad4fc140006b3560e0007317310800012f60c0000326e8f400004ca1220000272c2c800064e303c0005b978f4000425bc780004a13f050002a2b70300017a6d07c00004a08ad0000cae84c0000b6bc830000844a81400056b722b0,
0x26671a800013620c80003208c3c0002dd6a33000212a176800398d3838001f54e894002572f22c0037e14e3e8000131a244000322588a0002dd585400021222680000128ab4000009470c00002dd565400021096160000123980c00032d815400004a18240000caf03a0000b7b1074000d63408a0007fcb89a00073223078000129f828000326ac1c0002dae6680002105d748000129f96c000095f41800019348670002135c468002a2681140017a95534000d1c54ae00117033570000122e83c000099746a000196548400016cf9338000128498800032c9c740002dcc035000210fc660002a2f2838000094a492000193ea9e00016cb022000109a4a600,
0x21e68d5a000048cc7a0000246d3d0000127fa9c00009b3466000195c4b500016c5d56800109152b8001285bc18000a8b680e000ee13f1f8000120390000032835800002d8b8b80000262589000065aeb64000d62b98c000049990a0000241b1f000065ae9600005b2410600004c24ef0000c8a8218001ad4631800009aa1e800123a580a0009c1b715800532bc1d000009d7d5400019474f8000024855880006565b5c000ad175c200004858200000c875490000b70e30800009085a800004e46d900016e1d198000121f00800032d38760002deb28d00091db7070004e0959e0000097517200004d0a360000c8aa5a000013438d8000322adde00056c207800,
0x210853d0000123f810000321b51e0002da3518000026025f00006595408002474b0140013836e2b000a657d160021b4a5830000096901c0001927c0c000025a306000012da0380005b4fc1400004b520e0000c97805000012d4028000096e41c0002daf22c00068d4c218000125e898000322319c0002d92609000024f2040000647081c0005b284f60004237c88000025ce4b800065718fc00009cfcae0001965ccf000027343a80010974a640021e5d81800123b480e0009c13e3d0000127fb6c000099bd3e00019454ae0002105d44000012de22000009944f00002d8be1e000026513c00006511a9c000091012e00004b7cda00016f5c468003eabb03000,
0x321907c0002de0c74000213196a000584d4838002eb5d90000004bba6c000025e425800013209380005bbeda8000423f4800000266f4900001319a48000098e05a0002ddf6d40002128e6b000346b8830001cc6dc56002802820a000025a83a0000138a274000320146e00004d88910000c9db6a000012fd8540000979820000191a02300016e8c19000109190b4000d6bf53a00004e0c9e0007313a050003ead4b38000090146e00004a0e910000c9db0e0000137226400009b98320002ddface000027064f00025096028001516e41c001dc2f822000025f386800064142f00000906844000194231b00016c82670000120296c00009d75b2000190483f000,
0x25b9070000b6be128000095f458000942940c000025aa070000649f0d4000092ee04000191081e000024321080006403b300000911c78000190be400002b485478000128d2500003222d2e000049427b0000ca4f1b000013083b400032b75620010f2ee0c00091daa8f800013ae364000322b84600004e6c370000c9dd098000128324400032779ac00056d171f0000275c6c8000654620c0000982d84000190bad900016f196a0003eabb0300021e6ac1c0025727ead0000246156800013143300005b2b92200004bba2300002735118000139d0dc0005b779ac00056d1691000025dd020000128588c00032cd1e20002dbbcd60002b68c1d8000125110c000,
0x91b92000019438a5000024578d8000658f33800009ba432000194a47800016f596b800398b7030001f56d01c00242ab608000024a0028000653410c00009a90a6000420c812000027590e800064343300005b3c87c00004e631d0000c8f44c0000120a06400009c4c76000191443e000024a84c00010936a74000d6d895a001382e60c000a65a83a800012240dc000098d1220001919a330000263c098000648388c0005ba3064000423ba07000026b80b80006537b58000ffce4ae00004e46f80000c857538000b79d064000096f93200019694a80009c16806000532dc9200057b5781600a1ba660c000025aa070000649f1a0000095041400004b500a0000,
0x85f6a00001210b5000009c8db20002dc4288000026513c00006511a9c00009ad4660001937e7800016ef544000013a895c000add711a000faaf80c000879a37300001219878000090d0420002d908090000264309800064e50980000983060000195e47b0002b48b3c000012e383c00032bc8f60002dc9ef8000024361e800064de25c0005bb756200123af00c0009c1aa06000012d5838005005581800004b470f0000250175800064fe874000091b920000194384d000026f52b8000658f350000090843c000193782e00016f2883000012de0b800032cbcae0006b6b2d70007d5730600043cd593c0000917c3c000195c07800016ecc7a800108fe8740000,
0x17d1000004dbe780000ca23538000122036800032d711a000d1aec0c000731a35680001233268000099e13e000190da41000026be880000647fb08000097f496000190baad00016e2a570002a2b78300017a6d01c001c7aba0b0052c9314c00001343c14000092fa3a000195f69d000210645c80001234330000323c80a000049c0070000caa88b8000b67a330000099f172000196c4ad000731a8070003eabe2a80000988d5c000190c643000024361100006543c7c00009bed3a000420c8050000250b118000655445c0005b3d19e00004b94b50000cb6456800398d3838001f55f45800219aa60c000025a306000012d58380005b5510e00004898210000c,
0x5f0f00006417a840005bb6e30000424043a000026f52b8000659229c00009d0db4000a8b500e0005e9762180001374480000329b5a80002d9644e0000271c6a800064eebc4000099b5a8000193f6100000270a3f80006537b580017a69c1c000d1aee0c0021755a06000012d1ad00000948d9c0001900a37000024b26b000064ed8700000935950000195fab4000026e00c800065b31540005bc193c000bd2ee0c00068da467000012028dc00009a39ac000193b66e000027500e000065540c80005b7e90e00004c682d0002b6fd67000013832780017a5c418000d1b680e000ee15b570000131612c0003282e380002d8ba88000025bb440000136f9e00005b,
0x40a000056db64f000026543c000064eaa5c0005bb75620010f3520e00091d783c000012ea13800009c7146000194204d000026901980006533878000099546600019682f500016ea1768002a2d40380017a5e458002052ae3e0000243a2d000064822b40005b1993400004cf09f0000c86d00000013818680003276c200002dcf8c80000270a3f80015a7f94c00009adc2e000194c8b500016e2a5700043cdc838002475bcae00004e48830000ca0b8e0000b62e9e0000091d524000194383b000025ca180000646d1b0000098e026000193943000016f4c528001ad0e86800009d2438000195e43b00016f594680048edb838002705c14e0000488020000024,
0xf118000650d3c8000849e82a00056ccc780000258506800064af02c0005bbede6000422671d0000255d05800064d88a8000ff9e42a000944ce1400102abb4500001252814000323503200004e941c0000c844630000b66e01c000d69dc2a0007fcbe520004a2be0b800af762370000093e4c6000191a889000024dc940000127001c000adaf42e0006b4ee150003fe5f80800012d90a8000323e53800004aba0b0000c9e98900015b5b05c000d69fc6a0007fccc5200091ec519001fc94abe4098aa5841800004b460c000025a4070000b6aa3a0000097552e0001910830000024de4500006445a5c0000993d3a00004ce0cc00002671428000138cb5000032a,
0x9580002d86c670000242d0080006597a140005b30d0c000a8a12230005eb531b800346fc1b4000093bc8400004982060000c8f9660001090a8b4000ad425a80006b63882000b0a6e21800013ab0dc000327e05a0002da0e4f0000260f500000650a0b40005bc6de00004221270000026b88a0000135f9bc00009b6cdc000426ae370002b4af2280001289824000322d06a00004858010000ca0a228000130604400084311400007fe38370004a0ea1180043d1a3cc003669be10000049baa00000274b450000647281c00084a0c2a00056cbe94000027271d000064a63cc00009545dc00004a822c0000c954058001ad41054000ff9805a000049db00000024a,
0x2f00043cf636c000091b5ca000192944b0000255e05800064d68a8000ad4e62800004cca960000c93a15000012af124000326cc9600004abc4b0000255f248000b6da0ac001f5054bc0010f4506d0012b89c118000131a04c00032d3c760002dc1430000211b41580015a520ac000096541a0001924e0a00016e644b000108528400000984422000191a20700016cc10300010885910000ad2a18c000049b0230000250c120000b654814002c2054bc00175b8eb8000c50fc81802259480d40000999a4a00004a520d000025a4070000649bc6c000094fc1400056db61800035a5b1a0001ff5e8d8001519a8ae00004e4e1b0000c835188000132504c0003287,
0x1e0002da524b000025520300001276820000326381a0002daae0b0002b541050002a32dc74000096281a000192ae0b00016d40050001092e3e0000094cc1400019354d5000025ab2480010974938000096a892000195d479000c50a33180067b141b40061f0387a000048fc1f0000c9b4158000b60b05c00009d35140001907e0100002458010001080b87c000090d00200019034c60000244a0f8000640d800001cc28cc6000fabcabd000878682f000012f29b400032264bc00004bc69d0000271b91800064af26c00009bed3a000192be4e000026420b8000126987800009360480002dc86130002b5aa1f800013091380003290c260002db56490007d464,
0x7800064a09f0000097189c000191ce4d000025d727000065a52a0000ad6a8f200004bae4e0000c9ab2480039807178001f53c42000004cd410000025c417800065628c8000848642000004b882f0000cac4190000b70d090000094884c00019164de0000250b11800109ab30000009168060001932a0d00016e2947000109aba3000270018bc0014c9f86300135e0961002aad2998c0000971cda0001901663000025c5030000126f81c000322ac0a0002dcb617000024460f800065238bc0005bbf9f6000424b8970000249e42000012640180003227c0a000425d23a0000275a1c000065a60700005bba8f2001239e8630009c1cc17000012ea0b800009754,
0xe000195761700016ea065000012c61a40000987db000019354290002131d17000012c60a40003291c5e0002dbf452000024746c00006508044000d6c794000175bd26d000c50612f000a005c1780000978c1000004b180d0000c941248000b68535000009be5a400019216000000244b0f8000641c2880005b425a8000426360200002417000000641b800000091283e00019072a20002b71c6a80048e34178002707943200004b9a0f0000c8963c8000b6a0094000092540a000195d81900016dcd16800012e803c000ad504d200004c9e130000c9aa788000138db54000326ac92000fa81c5e00087a2836800a005e9380000942c880001928005000025c90,
0x8001ace3110000098e05a000192800a00016dc8320000126f81c0003225c0a0002da82b5000211c922000012ea264000097541e0002dc8e99000025d407800065729e40005b9205e0018a3d86d000cf4ef3c800013238bc00032864d400004ba64c0000cac4190000b70d2a80000964d1e000196ac250000253a25000064c723c0000965554000426ae8c000731e9368003ea7898c0057b0acda000048c25e00002628660000b65a9b400009005de00004ba30c0000245877800064e99300008476daa00004bbad5000025de6a800012fa354000097d420000a8c4a6d0005e813630000128690400032aec4800004c8e2f0000cabc0b80015b4fc3800009b70d,
0x194148500016f4b45000108528280000973c1e0001914cab0000274655800013a3a980005b29c0a0010f0265e00091e5a5c000a525c17c00009d3608000193cc4c0000250779800064f380400009844220001939ea3000025fa35000109239100000950092000194902f00068c0e2f0003992bab0000091b440000048e0ac0000c99357000108e6934000097581e000195ea7b0003fc95038000122ab180003225a3a00004b360d0000c9b15400001395b90000842a9b8000049a6070000c917128000b6761040000941c460005695605000bac062f0006292f2e0005293018400a1bc3af80000263a25800064fd80c0000966ccc000195883200016e1a16,
0x645898000009b206e00004bb62d0000cac9190001085911800009b60a000019186c6000025c93c800065a23700005b3100c000e6138630007d6733e80001388a000003201ca600004ec6390000cab61a0000b7220d0000099145e000568101000002557058000640e1f400009b2064000193f04900002637270001080e8000021e250c600123cfcbd001214324c800012af82c0003264c1a0002da4e29000211b41580015a521e8000097549200004a4e0a0000c9d60780010852b240000964cde00004b280d00016ca833800012c999c000096501a0002d952050009c0152f0005332b834000096dc56000192520f000025410500010852180000096e056,
0x1906c8600016e8a1900010883b48000ad8644600004d14230000268d190000b719270000099ee24000194561200016dcd18000108f3178000099ee24000194481200016dd407800108f6840001518d05a0026bdfad5003bba0415000012960a4000326d0560002d82c4d000025f4080000640b8340000919806000190340d00002465068000123300c0005b06c00000d1946630007327306800012db8ac00032d2c7c00004b722b0000ca0a428000b7a6228000d60581000004b260d0000c9b8158000b70521400084d2d140005682f25000026fc4f0000640c0080000919404000048cc0300016c19000005325098c002c29d97a0026b856f3000026c9190,
0x651493c000d6a38640007feacc00000268d19000065aba300017a764e000004c846a0000c834600000b7450c800084d49a400056bbc52000026d958000064f68400005b7506200042486670000248258000064f78400005b7241e0004249c130005461407800012f784000032cb9800002dd1432000212f96900015b0c8b4004ae42c5600004c9c29000026cc588000b66b1100008421c7e00056a8207000026bf45800064240fc0005b2ad3200042362490005eafc8d8000137635c000093680e0001968c56000211ed0800015b2184c000d6751d800004e90ec0000274d2b0000b6f3040000849282600056baa2f000025f0188003eb0a31800009cb8360,
0x1930a40000024210f000064c68a4000adb30b000004e38d50000ca6c168000128388c000329b86400056d9a52000ee0132f0007c27a18c0061fa658400cfdb7e630000265a390000640998c0000995cc600004cbc7200016c152f0000133b1c800032284bc00004ce65e0000267e390000b651c20001a37f81600004bda100000caf91b8000b7ac1d400084a2d5200004898c40000ca8e190001ffa4964001280347e000a8a82c40000273d0b800013470c800032bec340002de9a1c0002b4591f8001ad75264000ff530ce00004e7a570000274d0e0000b778964000841207e00056abc49000d990a068000131804800032908260002dba00d000026490980,
0x64f3904000096548c00019484e60000271d50000065218bc001519ece4000bd0c28c000024f604000064fd04c000097ac20000191ec0800016dfb088001ad180bc0000992496000194627a0000269d5f000065ad238000093b11c00004c328c00016f5b5600043d389c8002471a1980020518014000024a9028000649c850000092a028000049520500016d3a02800012608980003238496000049c441000211b3178000137f438000326d056000e602a5e0007d4f10b800013721e40003277c5800004be0100002126f0b8000133b854000d69987a0000490e200000cb6a2b8000b705048000097e82000004bf61100016e4e268001ff338f800009c8c7000,
0x2dd1c320002110b6a80015bab238000096313a00004b2a0d00016f574600043d389c8002473f0c6004a98645e000026732f0000133b1c80005b2d4bc00004ce6e8000024742e00006424008000092003e0004202c070000274d450000642407c00009160040004202e0b000025b1248000640e2a00000912950000048961f00016c1d0000043c34178002479d8fc00004df62b0000255b05800064ef9f80005bbf4fa0005682c1a000026c819000064fd2e40000984022000423be0b000025f0080001ac0b82c000096c492000190388b0000244c45000012440f00005b074000014c8c85e000b0a7e39000af65e9f400009c4d00000193cc2d0000250779800,
0x12af924000322d82200004990060002128d418000123a87800032ab8f800004a660a0000ca580a0000b75f05c000d6a388600004964230000cac8218000129f8280003296c6600004d7634000212c9190005333f1c8002c23bcfa00004e26800000c9e692000013a23700003279d2a00004c849500002643178001ff3d9c8001283c61c00004bd0100000ca111680001327934000848a5f4000048fe1f0000ca2a6f8000122592400009034040000483a0000016c650f80015b21040000097e85600004bdc300000ca1008800109218bc002709cce40014c9f3060000271d600000650c8bc000099389a000190e00300016e1a0300001308044000327645a000,
0x4c54120000c8e81680001313848000323b41000056ed23b0000253705000064dd8880000939c4e000193aa970002b619090001ac7813c0000992826000193762f000025ee27800064eaa5c000ad850240006b1ea080007d76b560005d6caa5c000098449a0001942a1200016cf647000109b4b940000953168000048745a0000c955058000b6d88a8000adda82600004bae0f0000ca26090000b67623000084dad580010f258c8000024f647000065813cc000094488600019632430000271a2c0001aca882c000ff4d88600004e34580000ca590b8000132805000032a8ca60002ddce9800035933050001feaa920002476a8520025732c0d0034085d300000,
0x2a90ac00032234b60002d9be07000210550100015b573d800009b10e0000190e65b00016ce2038001082681c000091516a0000491a5b0000c8da038000b62a80800151acc0e000048aa020000cab544000533a52a00140e090e400004b8e2f0000c9d98780001345bc4000328d1a4000569da0800035b61470001ff1802c000094fcce000193bd280000266c3e800064fd8b4000ad3d4100006b6a48c0003fe315600048ec71140000942daa000196a41d00016cee0400010918ab0000ad64ca400004d5ca50000c95a258000132604c00032504140002daa80b000211a4230001ffaf874001283a010000a8c601d000024f00400006518ab0001cc6505a0000,
0xa9a490007d63739000012f61b400032568f800004a720a0000c95d0580015ae3138000d66c4920007fdf8d5000cf4e76c800012d243c000096245200019476d7000212b40b80015a6d3dc000091a9ee000049085c00016ead0b8001087001c0017a1540c000049ec240000c8a35d800012f4c20000841340400056d6806000024f6120000645197000009bd60e000193d3080002b44c010001ad5a85c001cc3893c000048e03d0000c8091e80001233c2400009a68a4000190060000016c701e800108408f000128ab82e000a88a20d0000254f05800064428100005b06800000420c05d0000247a1e0001ad5685c000ff148040014c9cac6001923494280001,
0xa62280017a1561e00004c6f240000c852010000b7600740000962852000193822e00016ecc290001083514800009210b80006b0a2020003fec10b8003479eb1800366359a400004bf62d0000ca48270000b77e964000844c0040000482e000000caf9690000b71c13800084ba8b200056a9a6d0000255436800012ab8ac0005bbf4b20004238c05000025cc07800064cb0340005b4b014000422a84f000025960680006493ad0000094fc14000422ae2b000546ea2c8002f4ed938002476c892001f09cc880000258d06800064ad02c0005b6dc560004260a590002b5304100001275068000099a864000191d81a000027534600015b74964000d6530b200004,
0xae0b00016e6d7a00010898c740000955816000193262a0003ff070d0002517a8640040ad251600004956050000c8d50a0000135e05c000321058e0002d9c60700035b050d0001ff7695c00128d3038002bdea4dc00002517310000646aa240000938e46000049ce070002b74b0e0001ad82868000ffbb60200004b282a0000c9174e000012ab02c000327c22200056e881c00035b0d1d0001ff7a15c00247d4c6e007f2646f80262a9603900001312b30000322864c00004b986300002657318000132f1c80005b7a4e400004bd9080004a0223c000012d242c00009498f000019476d7000212b50b80015ba5c90000098387200004e32c000016eb40b800109,
0x588c0017ab1464000d1bf46c0000250d21000012640180003245da2000424662d0002b4eb6a0001ad47208002c2bf08600004d90320000c9fa168000b6749380000982540000194642d00016e8d78000108759d400009d1a2800004e9a740000276939800109648c8000ad2c488000049ea080000c8b51d00001215004000328408800004c2411000210bd500001ff470c800128420460010f42cf4000d9afd500000135ea2c0003237a1a000049c807000213110d00015b76bd0000095391e00004d32350000c94f748000129d0ac0003256c160006b6201a0003feee1680001285c00000092c44600019470f2000213080d00015b7a10c000096681a000192,
0xe2a0002b5408a00001379a58000325045400004aae4a0000c99525800012ab92c00009560940002db2c2c0007d41b2e80043d231b0004ae27c2000004c16110000c8d2038000b664018000843b48a00056944c7000024d611800012770900005b28c4600004c2c120000cac11b0000b7080c40008465858000569542c000025b307000064940280005bbc92c0004215605000b081b2e8005d6e4adc0031446a040089663c3a000026f49500001295c70000094e01c00004b0c0d0000c93e0500015bb4874000d6ba4720007fe963b000546f8290000134c858000320b86000004c58120000ca3c588000b6179a0000090ac02000195428600016cbc428002a27,
0x8b8000097381e0002da564b000025590300001285824000326b01c0002dabc0b0002b53a050002a374c74000096a01c000192bc0b00016d3905000109751e4003142a4c40019ec8c6c00187c110f8000121d804000320518e000048901f0000c8151e8000123207c00032658580002d8381c000026bf458000642100400009144040004203a00000730a9310003eaf3af00021e208ba00004bce6c0000c8982e800012f127400009a3650000192ae9b0000266d4e800064ac13c0000989038000049a61e000024d6120000b712848000ad6308000004c184f0000ca25090000b6c6928001f51f8ba0010f3e6da0000248772000064a592c0000955c160001931,
0xa90002b58c3c800012e813c0003263494000e60225d0007d50f080000137c040000097145e000196a6370002123708000012e28bc00032d486e0002dc7024000025041380006458378000093b44600042590c00000247402000064d98380005b91d2600042592910009c0082e8005328d188004d783d8200aab5c262000025c93600006405188000097112e0000493684000024c1030000644e0140008496c6a00004d98330000cabe0b8000b72e018000093980e0001914a0500016ee90e0000122387c000328a45e0002dce0fb000212ea3c80048e891880027074df200004a620a0000c98c6b000012c69280008496c9e00004b184a0000ca5c17000012e6,
0x400032d244800004c522f0000cb4a0e00015b96c3800009da8e8000196921c00016f2e500005d6f81b0003141ecba002801765d000025e204800012d5038000324e8940002d9d8d40000266b6900006476800000091243e00019062a200016ceb6a0001094680800009074000001906000000024480f80006419288000ada39ac001239045d0009c1e70a000012ea03c00032250f20002da722500002493028000652f0500005b7505a00004bae0f0002b53a348000131884800032631e200004d1ad60000c98d250003ea089740021e918d8002801884f000024ed228000649c8140000971c1e000192747b000025c82780006470134000097409e00019578,
0x60000cb521b8000b71c0b4000d67208a00004b9a9a000025ce078000b714a68000097341e000194ae7900016e2a17800628f99b00033d434f200004c522f0000ca3735000012e613000032d486e0002dc70af000025b14a0000656409400009504920001935894000025b35780010964a44001cc7c0d8000faa1e620015ec2d360000123d97400009919a20002d9686c000024006b000012edb5800009771d400004b95070000245175000064e613000084775ac00004bdad6000025ee080002a3219b00017a064d200004c7ad80000c98c67800012d50a400084a3c5c00004b54290000ca29178000b6fc15c00009169b0000194141100035a9063800012779,
0x328410c0002dd7a8b000210ab0280043c0c97400247ba16e002949765f000026bf84800064f2130000093a5e8000193ca010000260b08800064eb290000097e0d400042452450000253925000065150bc001a3044ba000e65cab10000248710000012452c4000326c566000423a84d000025cf07800065339f0000ff24c0e0000489cc70000c8948e800012dc8380003264d5200004d3ae5000210a42080001274b700000934c0e000191f22500016d0a1180015a52814002eb020ba0018a5d8b70014a4c76080286f1d914000098685a000192720a00016dc6320000127301c0003225c0a0002da74b5000211c77c8000130e12c000327e40800004b726,
0x27662a8000645e31c0000971cf20001956cdc00016cbd030003984f988001f5c04fa00004d06810000c8052c0000136a8d000032d10720002dc4c39000026271780015a0304000009578160001902c7d000027561b800064fd128000098649e0004202e00000878963100048f862f0004850e59c00004b6274000025b2070000b6511a0000096c4d000004b640e00016ca34d000012ac02c000326c41c0002da5029000211961600015a551e8000097389400004a500a0000c9cf07800108558140027006cba0014cdca0a000025d607800064502c000009ae16000004d72a600016ca107000012cc8b0000324ac1e00004a740a000210aa30000012cd0b,
0x9afca20002dbc8100002122c0900015ae70bc000097a460000fac64c7000026a00b00006417a140005bc606e000421d2d20002b637168009af37b5800eee81c1c00004900040000c814070000123f83800009200080002d82a2a0000252a14800064cb0b00005b0709a00004bda100000c81d0000034654988001ccc065400004cdc9f0000c812010000123f80800009200080002d8260e00002599160000655e8f80000966c58000194208600016ebe458001ac0e024000096c41c000193342c00016e10430001095ea2c000ad074000014c94e62000b0b045e0009ae16bd000009d5c6e0001915e600000275619000012ee8b400032d5c6e0004216046,
0x5e9da3a800013121a8000320ed800002de3037000212c46900015aee15c00009d9d56000193e81000016dcd18000109129a0000091a156000193d01000016dc70780010918048001518c81e00004bd0100000caa0600000b78c0dc000849ada400056c6e2d0012b8ed16000013180a400009d69580002d9b0450002106d2000015a9d01c00009d3514000190944000016ca54d000108c99280017a9b84600004e30230000271b1b8000b70a27000009c2622000194921300016dd418800108f217400009c2622000194841300016dcd07800108fa0400015185a3800004cbcd7000024e1038000655c144000847d02000056c4a12000359cd738000135d39c,
0x32be85a000049d2230000cafc1b80015bad95c003b8064ba001f0a246200187f27608033f6e118800009ba0ee0001903262000026e531000013761dc0005b06cba00004e08770000c8a72e8000138097400009c30ee0002d9530d00068dfd05800012fa040000329ac640002dd9470000213195400001229b1000032c706e0007fd76540004a010200002a29d31000009abc3800004e38370000ca6d0a8000b75f85c000ad148800006b4b89a0003fd4f340000135794800009afc2e0002dcc6540002104a2000015aab928003663b01c00004c9c130000ca24090000b6eb838000098ac240001948e4e00035b1c1b8001ff6430000009c6c6e00019592910,
0x547093b8002f43da440000945012000193f012000025f2080000648a0240005b7e4220006b49c2f0000262b25800065279e800009cad7c00019598930000250a498000131ba440005bb35620010f5fe7700091c8268800814638640000928c0a0001928019000024a20c800012518140005b5040a00004990270000c8da258000126d904000846545e00004ce10e0000c996160003980d974001f543c3800004cac790000c9e015800012f484000084bf43800004e0a1a00035af41e8000123688000032b70a40002dc2013000025f808000012fc8440005b8c09a0007fdea3e0000269519800064d18fc000090883c00019356290002b75a29800013473580,
0x5bb25220010f5fe7700091d1a310012a61c97400009c04ba00004e087700016cb42e8000138082c0000964c940001902ca900002448548000122487c0005b05dda000048b45c0000c84a010000123307c000840700e00004d7e8b0000c84a0f8000122880800084074000010f1045d00091f0405800012c99280003205914000048a68b0000246e1e0000b60b9f8000099b45800004aa80b0000c9e03f0000b7379f4000ad0702a00004eac370000c9f85c80001305044000847801600004bd2100003581d000005323f174002c2c30ee002bd9887d0000268540800064f20b4000093a5e8000193ca41000025b323000065123ac00009a3d400001944a2f00,
0xcb3c3d8000129882800032b98320002de981c00035b1c218000125808c00032d588600004a700a0000cae91c000013a48e400084d5c6e0014ce1877000b090d3e80001342a04000327925200004d6cdc0000c9e54800001312240000098945e0007fe12770004a10f700000122492800009040040000482e0000016c7f0f80015b12040000097e05800004bea310000ca0a0880010912c38000097bc20000194162d000026312680010923be8000091943e000194902f0009c3013b8005328bc2c00009a3d800001946e2f0000263026800064450100005b8e00c00004c14110000c9da168000b78e0dc000843b5ac00056d9093000025aa4e800012d983800,
0x94f8140001937821000024e013000064e725c000ad8dc260006b21c4e0000262c09000064de0bc000097d49c0001939c970002b632098001ac89824001f5b756200175b66970000260b268000651984c0005b45126000425b6e40000254f5a0000121996800032570160002db262a0002b6dc09000012e803c00032910260002da1491000212dd5880043c953340000945126000194e8f4000024f4218000654590c00009a30a60006b29c0b0003fd3d0e0000136f06400032cc4b00002dcb2430000268c2980006573a60000d64c4140007fab84800091d8c1480095cda03800d021dcc000004ab04a0000c8b9088000126081800084c6d06000048b61e000,
0x244d5a8000123996c000323840e0002d89cf6000027523a8000644696c0005b36c0e000420a80200054741038000122700800032d0d100014cd78a9005038263b800012e48bc0003276a1e00004e32f10000ca166900015a85824000d6b4d260007fc9c0b0000253834000064ee48c00009be8fa000193f22d0002b513048001ad62244000ff93d6200123b5844000024ed6b000065620600005b430120004249eb10002b5b12b8000139e2940003254c9600004c5c120000c93a050000b6ad82c000846188c0007fda2180004a106048002a32706000009438120001949eb1000731b2168000132404c000324185a00004c8a130000c90b0480015b6d8d8000,
0x25581600056b904f00035993250001ff373580033d381b200004b0d0f000025a7148000650eb5c00084d0838000569c2f70000246a7b800012421700005bcec38000421ce070005e84e030000128a090000322a57600004be10d000210540100015ba10180000945048000191525c0000266786000064f8434000ad14c040006b6861c000730db4f800012450f400032024c200004d88510000c804000000b6450f40008419c7a000049023c0004a33c0e0002a22c178000091801c00004a980b0000c86b018000b60a000000841e8780006b6761c0003fc59010005326f31c00648aed0c00004ab22c0000c8732d8000b67301c000841380400056e78070000,
0x46a0c000012d40a4000326f85c0002deb457000210842e0001ac2c008000ffd3c38000d1d5ec7000d98d869000012fc8b4000328a89e0002dcde5400021132010000120e800000329ada40002dc344f0002125c2a00015aa81b00000956cd800004abc2c00016e6f2a000108e40140000974c1e000193680e00016d2a05000108ad938000096d01c00019250b40000253805000108af0b000151970a8000bd3ba4f00091d94250007c26fa20000096ac1c000192a60b00016d99160001093b950000ad4c90400004a1015000026f81b8000648505400009b152200056cb6540003594f2a000012a8128001f5864ee00004be66c0000c9533d800012a00280003,
0xee00004c86d10000c8a795800012e998800009b94c400004dd87700016df03b800012f9c3400128084f000004b0d06000025263c0000650eb5c00084d0c3800056d7b29000026081a00001345b000005bd08380004257c8b0005e84e878000130cca400032164040002de9c5700002
] : List ℕ).foldr (fun x y => (y <<< 2048) ||| x) 0
end Cap31

end

section
-- Twin31

/-! Normalization of the five forbidden symbols, possibly with one twin. -/
namespace Cap31
open Finset

def X (b : Bool) (i : Fin 5) : Fin 7 := if b && i == 0 then 1 else Fin.castLE (by decide) i

private theorem relabel (x : Fin 5 → Fin 7) (hx : 4 ≤ #(univ.image x)) :
    ∃ (b : Bool) (σ : Equiv.Perm (Fin 5)) (τ : Equiv.Perm (Fin 7)), ∀ i, τ (x (σ i)) = X b i := by
  by_cases hi : Function.Injective x
  · obtain ⟨τ, h⟩ := Equiv.Perm.exists_extending_pair x (X false) hi (by decide)
    exact ⟨false, Equiv.refl _, τ, h⟩
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,hij,hn⟩ := hi
  obtain ⟨σ, he⟩ := Equiv.Perm.exists_extending_pair
    (fun k : Fin 2 => if k = 0 then (0 : Fin 5) else 1) (fun k => if k = 0 then i else j)
    (by decide) (by intro p q; fin_cases p <;> fin_cases q <;> simp [hn,Ne.symm hn])
  let y := fun k => x (σ k)
  have hy : y 0 = y 1 := by
    have h0 : σ 0 = i := he 0
    have h1 : σ 1 = j := he 1
    simp only [y,h0,h1,hij]
  let T := (univ : Finset (Fin 5)).erase 0
  have hit : univ.image x ⊆ T.image y := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    obtain ⟨w,rfl⟩ := σ.surjective u
    by_cases hw : w = 0
    · subst w; exact mem_image.mpr ⟨1, by decide, hy.symm⟩
    exact mem_image.mpr ⟨w, mem_erase.mpr ⟨hw, mem_univ _⟩,rfl⟩
  have hyi : Set.InjOn y ↑T := card_image_iff.mp (le_antisymm card_image_le
    (le_trans (show T.card ≤ 4 by decide) (hx.trans (card_le_card hit))))
  obtain ⟨τ,h⟩ := Equiv.Perm.exists_extending_pair
    (fun k : T => y k) (fun k => X true k) (by
      intro p q e
      exact Subtype.ext (hyi p.property q.property e)) (by decide)
  refine ⟨true,σ,τ,?_⟩
  intro k
  by_cases hk : k = 0
  · subst k
    change τ (y 0) = X true 1
    rw [hy]; exact h ⟨1,by decide⟩
  exact h ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩⟩

theorem twin (x : Fin 5 → Fin 7) (hx : 4 ≤ #(univ.image x))
    (f : Fin 30 → Fin 5 → Fin 7) (hi : ∀ z, Function.Injective (f z))
    (hd : ∀ z i, f z i ≠ x i) (hs : ∀ z i j, f z i = x j → f z j ≠ x i)
    (hp : ∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) :
    ∃ (b : Bool) (f : Fin 30 → Fin 5 → Fin 7), (∀ z, Function.Injective (f z)) ∧
      (∀ z i, f z i ≠ X b i) ∧ (∀ z i j, f z i = X b j → f z j ≠ X b i) ∧
      (∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) := by
  obtain ⟨b,σ,τ,h⟩ := relabel x hx
  refine ⟨b, fun z i => τ (f z (σ i)), fun z => τ.injective.comp ((hi z).comp σ.injective), ?_, ?_, ?_⟩
  · intro z i
    rw [← h]; exact fun e => hd z _ (τ.injective e)
  · intro z i j
    rw [← h, ← h]; exact fun e e' => hs z _ _ (τ.injective e) (τ.injective e')
  exact fun z w i j e u v => σ.injective (hp z w _ _ e (τ.injective u) (τ.injective v))

#print axioms twin
end Cap31

end

section
-- MDefs31

namespace Cap31
namespace M
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev I := Fin 5
abbrev V := Fin 7
abbrev Row := I → V
abbrev Key := I × I × V × V

def ok (b : Bool) (i j : I) (u v : V) : Bool :=
  u != v && (u != X b j || v != X b i)

def good (b : Bool) (i j : I) (u v : V) : Bool :=
  (u != X b i && v != X b j) && ok b i j u v

-- Construct the allowed tuples lexicographically, checking each new entry
-- against those already chosen; use the same order in the bitsets below.
def rows (b : Bool) : List Row :=
  let T := List.finRange 7
  T.flatMap fun x => if x != X b 0 then
    T.flatMap fun y => if y != X b 1 && ok b 0 1 x y then
      T.flatMap fun z => if z != X b 2 && ok b 0 2 x z && ok b 1 2 y z then
        T.flatMap fun t => if t != X b 3 && ok b 0 3 x t && ok b 1 3 y t && ok b 2 3 z t then
          T.flatMap fun s => if s != X b 4 && ok b 0 4 x s && ok b 1 4 y s && ok b 2 4 z s && ok b 3 4 t s then
            [![x,y,z,t,s]]
          else []
        else []
      else []
    else []
  else []

def pairs := ((List.finRange 5).product (List.finRange 5)).filter (fun p => p.1 < p.2)
def keys (b : Bool) : List Key := pairs.flatMap fun p =>
  (List.finRange 7).flatMap fun u => (List.finRange 7).flatMap fun v =>
    if good b p.1 p.2 u v then [(p.1,p.2,u,v)] else []

def mark (i : I) (v : V) : List Row → ℕ
  | [] => 0
  | x::xs => (if x i == v then 1 else 0) ||| (mark i v xs <<< 1)

-- Table of 35 masks of tuples with a specified entry at a specified position.
def table (b : Bool) : List (List ℕ) :=
  (List.finRange 5).map fun i => (List.finRange 7).map fun v => mark i v (rows b)

def atCell (T : List (List ℕ)) (i : I) (v : V) := (T.getD i.val []).getD v.val 0

def col (T : List (List ℕ)) (k : Key) :=
  atCell T k.1 k.2.2.1 &&& atCell T k.2.1 k.2.2.2

def unionMasks : List ℕ → ℕ
  | [] => 0
  | x::xs => x ||| unionMasks xs

def deny (T : List (List ℕ)) (x : Row) :=
  unionMasks (pairs.map fun p => col T (p.1,p.2,x p.1,x p.2))
end M
open M

def cols (b : Bool) : List ℕ := (keys b).map (col (table b))
def compat (b : Bool) : List ℕ := (rows b).map fun x => (2^(rows b).length-1) ^^^ deny (table b) x

end Cap31

end

section
-- Mask31

namespace Cap31
open Finset
namespace M
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem key_ok (b : Bool) (k : Key) (hk : k ∈ keys b) :
    k.1 < k.2.1 ∧ good b k.1 k.2.1 k.2.2.1 k.2.2.2 = true := by
  obtain ⟨⟨i,j⟩,hp,h⟩ := List.mem_flatMap.mp hk
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
  split at h
  · next he =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨of_decide_eq_true (List.mem_filter.mp hp).2,he⟩
  simp at h

theorem ok_tuple (b : Bool) (x : Row) (hi : Function.Injective x)
    (hs : ∀ i j, x i = X b j → x j ≠ X b i) (i j : I) (hne : i ≠ j) :
    ok b i j (x i) (x j) = true := by
  have ht : x i ≠ x j := fun h => hne (hi h)
  simp [ok,ht]; exact imp_iff_not_or.mp (hs i j)

theorem rows_mem (b : Bool) (x : Row) (hi : Function.Injective x)
    (hd : ∀ i, x i ≠ X b i) (hs : ∀ i j, x i = X b j → x j ≠ X b i) : x ∈ rows b := by
  have hh := ok_tuple b x hi hs
  apply List.mem_flatMap.mpr
  refine ⟨x 0, by simp, ?_⟩
  rw [ite_eq_left (by simpa using hd 0)]
  refine List.mem_flatMap.mpr ⟨x 1, by simp, ?_⟩
  rw [ite_eq_left (by simp [hd,hh 0 1 (by decide)])]
  refine List.mem_flatMap.mpr ⟨x 2, by simp, ?_⟩
  rw [ite_eq_left (by simp [hd,hh 0 2 (by decide),hh 1 2 (by decide)])]
  refine List.mem_flatMap.mpr ⟨x 3, by simp, ?_⟩
  rw [ite_eq_left (by simp [hd,hh 0 3 (by decide),hh 1 3 (by decide),hh 2 3 (by decide)])]
  refine List.mem_flatMap.mpr ⟨x 4, by simp, ?_⟩
  rw [ite_eq_left (by simp [hd,hh 0 4 (by decide),hh 1 4 (by decide),hh 2 4 (by decide),hh 3 4 (by decide)])]
  apply List.mem_singleton.mpr
  funext i; fin_cases i <;> rfl

theorem mark_bit (i : I) (v : V) (R : List Row) (k : ℕ) (hk : k < R.length) :
    (mark i v R).testBit k = true ↔ R[k] i = v := by
  induction R generalizing k with
  | nil => simp at hk
  | cons x r ih =>
    cases k with
    | zero => by_cases h : x i = v <;> simp [mark,h]
    | succ k =>
      have hl : k < r.length := by simpa using hk
      rw [mark,Nat.testBit_or,Nat.testBit_shiftLeft]
      split <;> simp [ih k hl,Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem atCell_eq (b : Bool) (i : I) (v : V) : atCell (table b) i v = mark i v (rows b) := by
  simp [atCell,table,List.getD_eq_getElem?_getD]

theorem col_bit (b : Bool) (p : Key) (k : ℕ) (hk : k < (rows b).length) :
    (col (table b) p).testBit k = true ↔
    (rows b)[k] p.1 = p.2.2.1 ∧ (rows b)[k] p.2.1 = p.2.2.2 := by
  simp [col,atCell_eq,Nat.testBit_and,mark_bit _ _ _ k hk]

theorem union_bit (L : List ℕ) (k : ℕ) :
    (unionMasks L).testBit k = true ↔ ∃ n ∈ L, n.testBit k = true := by
  induction L with
  | nil => simp [unionMasks]
  | cons x r ih => simp [unionMasks,Nat.testBit_or,ih]

theorem compat_bit (b : Bool) (i j : ℕ) (hi : i < (rows b).length) (hj : j < (rows b).length)
    (hp : ∀ a c, (rows b)[i] a = (rows b)[j] a → (rows b)[i] c = (rows b)[j] c → a = c) :
    ((compat b).getD i 0).testBit j = true := by
  have h : (deny (table b) (rows b)[i]).testBit j = false := by
    rw [← Bool.not_eq_true,deny,union_bit]
    rintro ⟨n,hm,h⟩
    obtain ⟨⟨a,c⟩,hmem,rfl⟩ := List.mem_map.mp hm
    have he := (col_bit _ _ _ hj).mp h
    have ha : a < c := of_decide_eq_true (List.mem_filter.mp hmem).2
    exact ha.ne (hp a c he.1.symm he.2.symm)
  rw [compat,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hi),Option.getD_some,List.getElem_map]
  simp [Nat.testBit_xor,h,Nat.testBit_two_pow_sub_one,hj]

-- Each pair of positions admits exactly 30 pairs of symbols. Since our
-- 30 tuples have pairwise distinct projections, every such column is hit.
def allowed (b : Bool) (i j : I) : Finset (V × V) :=
  univ.filter fun p => good b i j p.1 p.2 = true

theorem allowed_card : ∀ (b : Bool) (i j : I), i < j → (allowed b i j).card = 30 := by decide +kernel
theorem rows_bound : ∀ (b : Bool), (rows b).length < 1024 := by decide +kernel
theorem keys_len : ∀ (b : Bool), (keys b).length = 300 := by decide +kernel

theorem hits (b : Bool) (f : Fin 30 → Row) (hi : ∀ z, Function.Injective (f z))
    (hd : ∀ z i, f z i ≠ X b i) (hs : ∀ z i j, f z i = X b j → f z j ≠ X b i)
    (hp : ∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j)
    (k : Key) (hk : k ∈ keys b) : ∃ z, f z k.1 = k.2.2.1 ∧ f z k.2.1 = k.2.2.2 := by
  obtain ⟨i,j,u,v⟩ := k
  obtain ⟨hlt,h⟩ := key_ok b _ hk
  have hne : i ≠ j := hlt.ne
  let g (z : Fin 30) := (f z i, f z j)
  have gin : Function.Injective g := by
    intro z w e
    obtain ⟨he,ht⟩ := Prod.mk.inj e
    by_contra hzw
    exact hne (hp z w i j hzw he ht)
  have gsub : univ.image g ⊆ allowed b i j := by
    intro p hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simp [g,good,hd,ok_tuple b (f z) (hi z) (hs z) i j hne]⟩
  have eq := eq_of_subset_of_card_le gsub (by rw [card_image_of_injective _ gin,allowed_card b i j hlt]; simp)
  have hmem : (u,v) ∈ univ.image g := eq.symm ▸ mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨z,_,hz⟩ := mem_image.mp hmem
  exact ⟨z,Prod.mk.inj hz⟩
end M
open M

theorem maskOf (b : Bool) (f : Fin 30 → Fin 5 → Fin 7) (hi : ∀ z, Function.Injective (f z))
    (hd : ∀ z i, f z i ≠ X b i) (hs : ∀ z i j, f z i = X b j → f z j ≠ X b i)
    (hp : ∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) :
    ∃ Y : Finset ℕ, (∀ i ∈ Y, i < 1024) ∧
      (∀ c < 300, ∃ i ∈ Y, ((cols b).getD c 0).testBit i = true) ∧
      (∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ((compat b).getD i 0).testBit j = true) := by
  choose g hg hr using fun z => List.mem_iff_getElem.mp (rows_mem b (f z) (hi z) (hd z) (hs z))
  refine ⟨univ.image g,?_,?_,?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact (hg z).trans (rows_bound b)
  · intro c hc
    have h : c < (keys b).length := by rwa [keys_len]
    obtain ⟨z,hz,hz'⟩ := hits b f hi hd hs hp _ (List.getElem_mem h)
    refine ⟨g z,mem_image_of_mem g (mem_univ z),?_⟩
    rw [cols,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using h),Option.getD_some,List.getElem_map]
    exact (col_bit _ _ _ (hg z)).mpr (by rw [hr z]; exact ⟨hz,hz'⟩)
  · intro i hi j hj hn
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    obtain ⟨w,_,rfl⟩ := mem_image.mp hj
    apply compat_bit b _ _ (hg z) (hg w)
    rw [hr z,hr w]
    exact fun i j => hp z w i j (fun h => hn (congrArg g h))

#print axioms maskOf
end Cap31

end

section
-- Tuple31




namespace Cap31
set_option Elab.async false
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem zeroChecked : Cover.check (cols false) (compat false) oZero = true := by decide +kernel
theorem oneChecked : Cover.check (cols true) (compat true) oOne = true := by decide +kernel

theorem noTuples (x : Fin 5 → Fin 7) (hx : 4 ≤ #(univ.image x))
    (f : Fin 30 → Fin 5 → Fin 7) (hi : ∀ z, Function.Injective (f z))
    (hd : ∀ z i, f z i ≠ x i) (hs : ∀ z i j, f z i = x j → f z j ≠ x i)
    (hp : ∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) : False := by
  obtain ⟨b,g,gi,gd,gs,gp⟩ := twin x hx f hi hd hs hp
  obtain ⟨Y,sm,hit,ok⟩ := maskOf b g gi gd gs gp
  cases b
  · exact Cover.sound _ _ Y sm hit ok _ zeroChecked
  · exact Cover.sound _ _ Y sm hit ok _ oneChecked
#print axioms noTuples
end Cap31

end

section
-- End31





open Finset
namespace Cap31

theorem State.impossible (P : State) : False := by
  obtain ⟨i,hi,hs⟩ := P.someFive noSeven
  obtain ⟨B,hb,dis,_,hx⟩ := P.off hi hs
  obtain ⟨x,hx',f,hi',hd,hs',hp⟩ := P.tuples hi hs hb dis (P.cap hb) hx
  exact noTuples x hx' f hi' hd hs' hp

theorem main : CWBounds.UpperBound 42 12 7 30 := by
  intro C ⟨hw,hd⟩
  by_contra hc
  obtain ⟨T,ht,ts⟩ := exists_subset_card_eq (show 31 ≤ #C by omega)
  let o : Fin 43 := 0
  let f := o.succAboveEmb
  let D := T.image (fun A => A.map f)
  refine State.impossible ⟨D,o,?_,?_,?_⟩
  · intro A ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    intro he
    obtain ⟨x,_,eq⟩ := mem_map.mp he
    exact Fin.succAbove_ne o x eq
  · constructor
    · intro A ha
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      rw [card_map, hw _ (ht hb)]
    · intro A ha B hb hn
      obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
      rw [← map_inter, card_map]
      have d := hd _ (ht hx) _ (ht hy) (fun h => hn (by rw [h]))
      have b := card_union_le (X \ Y) (Y \ X)
      have l := card_sdiff_add_card_inter X Y
      have r := card_sdiff_add_card_inter Y X
      rw [inter_comm] at r
      have := hw _ (ht hx)
      have := hw _ (ht hy)
      omega
  · rw [show D = _ from rfl, card_image_of_injective _ (map_injective f), ts]
end Cap31
#print axioms Cap31.main

end

section
-- Lift31

namespace CWJohnson
open CWBounds Finset

/-- After fixing one coordinate to a given bit, the remaining code inherits
the corresponding upper bound on its cardinality. -/
theorem slice {n d w u k : ℕ} (h : UpperBound n d w u)
    {C : Finset (Finset (Fin (n+1)))} (hc : IsCode (n+1) d (w+k) C) (p : Fin (n+1)) :
    (C.filter (fun A => (if p ∈ A then 1 else 0) = k)).card ≤ u := by
  let S := C.filter (fun A => (if p ∈ A then 1 else 0) = k)
  let f (A : Finset (Fin (n+1))) := univ.filter (fun i : Fin n => p.succAbove i ∈ A)
  have fe (A : Finset (Fin (n+1))) : (f A).map p.succAboveEmb = A.erase p := by
    ext x
    rw [mem_map, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succAbove_ne p i, (mem_filter.mp hi).2⟩
    · rintro ⟨hxp,hx⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have heq {A B} (ha : A ∈ S) (hb : B ∈ S) : p ∈ A ↔ p ∈ B := by
    have hea := (mem_filter.mp ha).2
    have heb := (mem_filter.mp hb).2
    by_cases hpa : p ∈ A <;> by_cases hpb : p ∈ B <;> simp_all only [ite_true,ite_false] <;> omega
  have inj : Set.InjOn f ↑S := by
    intro A ha B hb he
    change f A = f B at he
    have hm : A.erase p = B.erase p := by rw [← fe, ← fe, he]
    ext x
    by_cases hxp : x = p
    · simpa [hxp] using heq ha hb
    · simpa [hxp] using (show x ∈ A.erase p ↔ x ∈ B.erase p by rw [hm])
  rw [← card_image_iff.mpr inj]
  apply h
  constructor
  · intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hA,hk⟩ := mem_filter.mp ha
    have hw := hc.1 A hA
    rw [← card_map (f:=p.succAboveEmb), fe]
    by_cases hp : p ∈ A
    · rw [card_erase_of_mem hp]; simp [hp] at hk; omega
    · rw [erase_eq_of_notMem hp]; simp [hp] at hk; omega
  · intro X hx Y hy hne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    have hd := hc.2 A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 (fun h => hne (congrArg f h))
    rw [← card_map (f:=p.succAboveEmb), map_union, Finset.map_sdiff, Finset.map_sdiff, fe, fe]
    have hm : (A.erase p \ B.erase p) ∪ (B.erase p \ A.erase p) = (A \ B) ∪ (B \ A) := by
      ext x
      by_cases hx : x = p
      · simp [hx,heq ha hb]
      · simp [hx]
    rwa [hm]

theorem j1 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(w+1)) :
    UpperBound (n+1) d (w+1) v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∈ A)).card = C.card * (w+1) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∈ A)).card) u
    (fun p _ => by simpa using slice (k:=1) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

theorem j2 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(n+1-w)) :
    UpperBound (n+1) d w v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∉ A)).card = C.card * (n+1-w) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter]
    have hf : univ.filter (· ∉ A) = univ \ A := by ext; simp
    rw [hf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∉ A)).card) u
    (fun p _ => by simpa using slice (k:=0) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

end CWJohnson

namespace Cap31

theorem bound43 : CWBounds.UpperBound 43 12 8 161 := CWJohnson.j1 main (by decide)

theorem seven43 : CWBounds.UpperBound 43 12 7 35 := CWJohnson.j2 main (by decide)

theorem seven44 : CWBounds.UpperBound 44 12 7 41 := CWJohnson.j2 seven43 (by decide)

theorem bound44 : CWBounds.UpperBound 44 12 8 192 := CWJohnson.j1 seven43 (by decide)

theorem bound45 : CWBounds.UpperBound 45 12 8 230 := CWJohnson.j1 seven44 (by decide)

end Cap31
#print axioms Cap31.bound45

end

section
-- Deg44


namespace Cap44
open Finset

private theorem six43 : CWBounds.UpperBound 43 12 6 7 := by
  intro C h
  have dis : (↑C : Set (Finset (Fin 43))).PairwiseDisjoint id := by
    intro A ha B hb ne
    change Disjoint A B
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    have hm := (h.2 A ha B hb ne).trans (card_union_le _ _)
    rw [card_sdiff, card_sdiff, inter_comm B, h.1 A ha, h.1 B hb] at hm
    omega
  have hu := card_le_card (subset_univ (C.biUnion id))
  have he : ∑ x ∈ C, #(id x) = #C * 6 := sum_const_nat (fun A ha => h.1 A ha)
  rw [card_biUnion dis, card_univ, Fintype.card_fin, he] at hu
  omega

variable (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41)
include hc hs

theorem deg44 : ∀ i, deg C i = 6 ∨ deg C i = 7 := by
  intro i
  have hhi : #(C.filter (i ∈ ·)) ≤ 7 := by
    simpa using CWJohnson.slice (k:=1) six43 hc i
  have hlo : #(C.filter (i ∉ ·)) ≤ 35 := by
    simpa using CWJohnson.slice (k:=0) Cap31.seven43 hc i
  have ht := card_filter_add_card_filter_not (s:=C) (fun A => i ∈ A)
  unfold deg
  omega

theorem size44 : #(lows C) = 21 := by
  have ht : ∑ i : Pt, deg C i = #C * 7 := by
    simp_rw [deg, card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hc.1 A ha]
  have he : ∑ i : Pt, (deg C i + if deg C i = 6 then 1 else 0) = #(univ : Finset Pt) * 7 := by
    apply sum_const_nat
    intro i _
    rcases deg44 C hc hs i with h|h <;> simp [h]
  rw [sum_add_distrib, ht, ← card_filter, card_univ, Fintype.card_fin] at he
  unfold lows
  omega
end Cap44
#print axioms Cap44.size44

end

section
-- Aux44

open Finset
namespace Cap44
variable (C : Fam) (hc : CWBounds.IsCode 44 12 7 C)

theorem gapsym (i j : Pt) : i ∈ gaps C j → j ∈ gaps C i := by
  intro h
  obtain ⟨_,hij,h⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,Ne.symm hij,fun A ha hi hj => h A ha hj hi⟩

theorem gapset (i : Pt) : gaps C i = (univ.erase i) \
    (C.filter (i ∈ ·)).biUnion (fun A => A.erase i) := by
  ext j
  simp [gaps, mem_biUnion]
  grind

include hc

theorem pencil44 (i : Pt) : (↑(C.filter (i ∈ ·)) : Set (Finset Pt)).PairwiseDisjoint
    (fun A => A.erase i) := by
  intro A ha B hb ne
  obtain ⟨ha,hi⟩ := mem_filter.mp ha
  obtain ⟨hb,hj⟩ := mem_filter.mp hb
  have hm := (hc.2 A ha B hb ne).trans (card_union_le _ _)
  rw [card_sdiff, card_sdiff, inter_comm B, hc.1 A ha, hc.1 B hb] at hm
  apply disjoint_left.mpr
  intro j h k
  obtain ⟨hne,h⟩ := mem_erase.mp h
  have u : ({j,i} : Finset Pt) ⊆ A ∩ B := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl
    · exact mem_inter.mpr ⟨h,(mem_erase.mp k).2⟩
    · exact mem_inter.mpr ⟨hi,hj⟩
  have v := card_le_card u
  simp [hne] at v
  omega

theorem gapcard (i : Pt) : #(gaps C i) + 1 + 6 * deg C i = 44 := by
  rw [gapset, card_sdiff_of_subset, card_biUnion (pencil44 C hc i)]
  · have h : ∑ A ∈ C.filter (i ∈ ·), #(A.erase i) = deg C i * 6 := by
      apply sum_const_nat
      intro A ha
      obtain ⟨ha,hi⟩ := mem_filter.mp ha
      rw [card_erase_of_mem hi, hc.1 A ha]
    rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    -- Need to bound 6 * deg independently of subtraction
    have hu := card_le_card (show (C.filter (i ∈ ·)).biUnion (fun A => A.erase i) ⊆ univ.erase i from by
      intro j hj
      obtain ⟨A,_,hm⟩ := mem_biUnion.mp hj
      exact mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_univ _⟩)
    rw [card_biUnion (pencil44 C hc i),h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hu
    omega
  · intro j hj
    obtain ⟨A,_,hm⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_univ _⟩

theorem gapvan (x : Pt → ℝ) (hx : Van C x) (i : Pt) :
    (deg C i : ℝ) * x i - x i = (∑ j ∈ gaps C i, x j) - ∑ j, x j := by
  have hu : (C.filter (i ∈ ·)).biUnion (fun A => A.erase i) ⊆ univ.erase i := by
    intro j hj
    obtain ⟨A,_,hm⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_univ _⟩
  have e := sum_sdiff (f:=x) hu
  rw [← gapset,sum_biUnion (pencil44 C hc i)] at e
  have s : (∑ A ∈ C.filter (i ∈ ·), ∑ j ∈ A.erase i, x j) = -(deg C i : ℝ) * x i := by
    calc
      _ = ∑ _A ∈ C.filter (i ∈ ·), -x i := by
        apply sum_congr rfl
        intro A ha
        obtain ⟨ha,hi⟩ := mem_filter.mp ha
        linarith [sum_erase_add A x hi, hx A ha]
      _ = _ := by simp [deg]
  rw [s] at e
  linarith [sum_erase_add univ x (mem_univ i)]
end Cap44

end

section
-- Ker44

open Finset Module
namespace Cap44
variable (C : Fam)

theorem ker44 (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41) :
    ∃ K : Submodule ℝ (Pt → ℝ), 3 ≤ finrank ℝ K ∧ ∀ x ∈ K, Van C x := by
  let f : (Pt → ℝ) →ₗ[ℝ] (↥C → ℝ) := {
    toFun := fun x A => ∑ i ∈ A.val, x i
    map_add' := by intros; ext; simp [sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_sum] }
  refine ⟨LinearMap.ker f, ?_, ?_⟩
  · have h := LinearMap.finrank_range_add_finrank_ker f
    have h' := Submodule.finrank_le (LinearMap.range f)
    simp [Pt, hs] at h h' ⊢
    omega
  · intro x hx A ha
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨A, ha⟩

theorem zero44 (hd : ∀ i, deg C i = 6 ∨ deg C i = 7) (x : Pt → ℝ) (hx : Van C x) :
    ∑ i ∈ lows C, x i = 7 * ∑ i, x i := by
  have h : (∑ A ∈ C, ∑ i : Pt, if i ∈ A then x i else 0) = 0 := by
    refine sum_eq_zero fun A ha => ?_
    rw [← sum_filter]
    simpa using hx A ha
  rw [sum_comm] at h
  unfold lows
  rw [sum_filter, mul_sum]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans (b := -(∑ i : Pt, ∑ A ∈ C, if i ∈ A then x i else 0)) ?_ (by rw [h, neg_zero])
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (if deg C i = 6 then x i else 0) - 7 * x i = -((deg C i : ℝ) * x i)
  rcases hd i with hi | hi <;> norm_num [hi]; ring
end Cap44
#print axioms Cap44.ker44
#print axioms Cap44.zero44

end

section
-- Trip44

namespace Cap44
open Finset

theorem tripleBound (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (S : Finset Pt) (F : Fam)
    (hf : F ⊆ C) (hs : ∀ A ∈ F, #(A ∩ S) = 3) : 9 * #F ≤ #S * (#F + 2) := by
  let f (i : Pt) (A : Finset Pt) : ℕ := if i ∈ A then 1 else 0
  let d (i : Pt) := ∑ A ∈ F, f i A
  have hf1 (A : Finset Pt) : ∑ i ∈ S, f i A = #(A ∩ S) := by
    unfold f
    rw [← card_filter, filter_mem_eq_inter, inter_comm]
  have hd : ∑ i ∈ S, d i = #F * 3 := by
    unfold d
    rw [sum_comm]
    exact sum_const_nat (fun A ha => (hf1 A).trans (hs A ha))
  have hpair (A B : Finset Pt) (ha : A ∈ F) (hb : B ∈ F) :
      ∑ i ∈ S, f i A * f i B ≤ 1 + if B = A then 2 else 0 := by
    have he : ∑ i ∈ S, f i A * f i B = #((A ∩ B) ∩ S) := by
      rw [← hf1]
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ A <;> simp [f,h]
    rw [he]
    by_cases e : B = A
    · simp [e, hs A ha]
    rw [if_neg e, add_zero]
    apply (card_le_card inter_subset_left).trans
    have hm := (hc.2 A (hf ha) B (hf hb) (Ne.symm e)).trans (card_union_le _ _)
    rw [card_sdiff, card_sdiff, inter_comm B A, hc.1 A (hf ha), hc.1 B (hf hb)] at hm
    omega
  have hd2 : ∑ i ∈ S, (d i)^2 ≤ #F * (#F + 2) := by
    simp_rw [pow_two, d, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _A ∈ F, (#F + 2) := by
        refine sum_le_sum fun A ha => ?_
        rw [sum_comm]
        refine (sum_le_sum (fun B hb => hpair A B ha hb)).trans ?_
        simp [sum_add_distrib,ha]
      _ = _ := by simp
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => 1 : Pt → ℕ) d
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one,hd] at cs
  by_cases hz : #F = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  exact (show #F * (9 * #F) = (#F * 3)^2 by ring).le.trans <| cs.trans <|
    (Nat.mul_le_mul_left _ hd2).trans (by simp [mul_left_comm])
end Cap44
#print axioms Cap44.tripleBound

end

section
-- Many44

namespace Cap44
open Finset

theorem many44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (S : Finset Pt) (D : Fam)
    (R : Finset Pt → Finset Pt → Prop) [DecidableRel R]
    (hd : #D = 6)
    (he : ∀ A ∈ D, ∑ B ∈ C.filter (R A), #(B ∩ S) = #S)
    (ht : ∑ A ∈ D, #(C.filter (R A)) = 7 + #S)
    (hr : ∀ B ∈ C, 0 < #{A ∈ D | R A B} → #(B ∩ S) ≤ 3 ∧ #{A ∈ D | R A B} + #(B ∩ S) ≤ 5) : #S ≤ 4 := by
  let r (B : Finset Pt) := #{A ∈ D | R A B}
  have cnt (f : Finset Pt → ℕ) : ∑ B ∈ C, r B * f B = ∑ A ∈ D, ∑ B ∈ C.filter (R A), f B := by
    simp only [sum_filter]
    rw [sum_comm (s := D)]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
  have hr1 : ∑ B ∈ C, r B = 7 + #S := by simpa [ht] using cnt (fun _ => 1)
  have hr2 : ∑ B ∈ C, r B * #(B ∩ S) = 6 * #S := by
    rw [cnt (fun B => #(B ∩ S)), sum_congr rfl he, sum_const, hd, smul_eq_mul]
  have h3 (A) (ha : A ∈ D) : #S ≤ #(C.filter (R A)) * 3 := by
    rw [← he A ha, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun B hb => (hr B (mem_filter.mp hb).1 ?_).1
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,(mem_filter.mp hb).2⟩⟩
  have hu := sum_le_sum h3
  rw [sum_const, smul_eq_mul, hd, ← sum_mul, ht] at hu
  have h6 : #S ≤ 6 := by
    by_contra! hn
    have aux := sum_le_sum (s:=D) (f:=fun _ => 3) (g:=fun A => #(C.filter (R A))) (fun A ha => by have := h3 A ha; omega)
    rw [sum_const, smul_eq_mul, hd, ht] at aux
    omega
  let F := C.filter fun B => #(B ∩ S) = 3
  have hb := tripleBound C hc S F (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hp : ∑ B ∈ C, r B * #(B ∩ S) ≤ ∑ B ∈ C, (r B * 2 + if #(B ∩ S) = 3 then 2 else 0) := by
    refine sum_le_sum fun B hB => ?_
    by_cases hz : r B = 0
    · simp [hz]
    have hh : #(B ∩ S) ≤ 3 ∧ r B + #(B ∩ S) ≤ 5 := hr B hB (Nat.pos_of_ne_zero hz)
    split_ifs with h
    · rw [h]; omega
    · exact le_trans (Nat.mul_le_mul_left (r B) (by omega : #(B ∩ S) ≤ 2)) (Nat.le_add_right _ _)
  rw [hr2, sum_add_distrib, ← sum_mul, hr1, ← sum_filter, sum_const, smul_eq_mul] at hp
  change 6 * #S ≤ (7 + #S) * 2 + #F * 2 at hp
  by_contra! h
  rcases (by omega : #S = 5 ∨ #S = 6) with h5|h5 <;> rw [h5] at hb <;> omega

#print axioms many44
end Cap44

end

section
-- Few44

open Finset
namespace Cap44

theorem few (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (S : Finset Pt) (D : Fam)
    (R : Finset Pt → Finset Pt → Prop) [∀ A B, Decidable (R A B)]
    (part : ∀ A ∈ D, ∑ B ∈ C with R A B, #(B ∩ S) = #S)
    (size : #D = 6)
    (tot : ∑ A ∈ D, #(C.filter (R A)) = 7 + #S)
    (bd : ∀ B ∈ C, 0 < #(D.filter (fun A => R A B)) →
       #(B ∩ S) ≤ 3 ∧ #(D.filter (fun A => R A B)) + #(B ∩ S) ≤ 5)
    (two : ∀ A ∈ D, #(C.filter (R A)) = 2 → 3 ≤ #S)
    (small : #S ≤ 4) : #S ≤ 1 := by
  by_contra! large
  obtain ⟨A,hA,h⟩ : ∃ A ∈ D, #(C.filter (R A)) ≤ 1 := by
    by_contra! ht
    have h : ∑ _ ∈ D, (2 : ℕ) ≤ ∑ A ∈ D, #(C.filter (R A)) :=
      sum_le_sum (fun i hi => ht i hi)
    rw [tot, sum_const, size, smul_eq_mul] at h
    omega
  have hp := part A hA
  have he : #(C.filter (R A)) = 1 := by
    rcases h.eq_or_lt with eq|lt
    · exact eq
    rw [card_eq_zero.mp (by omega : #(C.filter (R A)) = 0), sum_empty] at hp
    omega
  obtain ⟨B,hB⟩ := card_eq_one.mp he
  have hb := mem_filter.mp (hB.symm ▸ (mem_singleton_self B) : B ∈ C.filter (R A))
  rw [hB, sum_singleton] at hp
  have sub : S ⊆ B := by
    have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := B) (s₂ := S)) hp.ge
    exact fun i hi => (mem_inter.mp (eq.symm ▸ hi : i ∈ B ∩ S)).1
  have hr := bd B hb.1 (card_pos.mpr ⟨A, mem_filter.mpr ⟨hA,hb.2⟩⟩)
  have lower : ∑ _ ∈ D, (3 : ℕ) ≤ ∑ A ∈ D, (#(C.filter (R A)) + if R A B then 2 else 0) := by
    apply sum_le_sum
    intro a ha
    split_ifs with hab
    · have h : 0 < #(C.filter (R a)) := card_pos.mpr ⟨B, mem_filter.mpr ⟨hb.1,hab⟩⟩
      omega
    · have h : ∑ b ∈ C with R a b, #(b ∩ S) ≤ ∑ _ ∈ C.filter (R a), (1 : ℕ) := by
        apply sum_le_sum
        intro b hb'
        obtain ⟨hbc,hrb⟩ := mem_filter.mp hb'
        have ne : b ≠ B := by rintro rfl; contradiction
        apply le_trans (card_le_card (show b ∩ S ⊆ b ∩ B from fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1, sub (mem_inter.mp hi).2⟩))
        have dis := hc.2 b hbc B hb.1 ne
        have hl := card_union_le (b \ B) (B \ b)
        have e := card_sdiff_add_card_inter b B
        have e' := card_sdiff_add_card_inter B b
        rw [inter_comm] at e'
        have hb7 := hc.1 b hbc
        have := hc.1 B hb.1
        omega
      rw [part a ha, sum_const, smul_eq_mul, mul_one] at h
      specialize two a ha
      omega
  rw [sum_const, size, smul_eq_mul, sum_add_distrib, tot, ← sum_filter, sum_const, smul_eq_mul] at lower
  omega
end Cap44
#print axioms Cap44.few

end

section
-- Bd44

namespace Cap44
open Finset

theorem bd44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C)
    (dis : ∀ B ∈ C, #(C.filter (Disjoint B)) + #(B \ lows C) = 5)
    (i : Pt) (hi : i ∈ lows C) :
    ∀ B ∈ C, 0 < #((C.filter (i ∈ ·)).filter (fun A => Disjoint A B)) →
      #(B ∩ (gaps C i \ lows C)) ≤ 3 ∧
      #((C.filter (i ∈ ·)).filter (fun A => Disjoint A B)) + #(B ∩ (gaps C i \ lows C)) ≤ 5 := by
  let D := C.filter (i ∈ ·)
  let S := gaps C i \ lows C
  intro B hB hpos
  have h1 : #(D.filter (fun A => Disjoint A B)) + #(B ∩ S) ≤ 5 := by
    rw [← dis B hB]
    apply Nat.add_le_add <;> apply card_le_card <;> intro A hA
    · obtain ⟨hA,h⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨(mem_filter.mp hA).1, h.symm⟩
    · obtain ⟨hA,h⟩ := mem_inter.mp hA
      exact mem_sdiff.mpr ⟨hA,(mem_sdiff.mp h).2⟩
  refine ⟨?_,h1⟩
  obtain ⟨X,hX⟩ := card_pos.mp hpos
  have ni : i ∉ B := disjoint_left.mp (mem_filter.mp hX).2 (mem_filter.mp (mem_filter.mp hX).1).2
  let E := D.filter fun A => ¬ Disjoint A B
  have hh (A) (h : A ∈ E) : ∃ j, j ∈ A ∧ j ∈ B := not_disjoint_iff.mp (mem_filter.mp h).2
  choose! f hf using hh
  have h2 : #E ≤ #(B \ S) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro A hA
      obtain ⟨ha,hiA⟩ := mem_filter.mp (mem_filter.mp hA).1
      exact mem_sdiff.mpr ⟨(hf A hA).2,fun h => (mem_filter.mp (mem_sdiff.mp h).1).2.2 A ha hiA (hf A hA).1⟩
    · intro A hA X hXhe e
      obtain ⟨ha,hiA⟩ := mem_filter.mp (mem_filter.mp hA).1
      obtain ⟨hx,hiX⟩ := mem_filter.mp (mem_filter.mp hXhe).1
      by_contra ne
      have hm := (hc.2 A ha X hx ne).trans (card_union_le _ _)
      rw [card_sdiff, card_sdiff, inter_comm X, hc.1 A ha, hc.1 X hx] at hm
      have hni : i ≠ f A := by intro he; exact ni (he.symm ▸ (hf A hA).2)
      have sub : ({i, f A} : Finset Pt) ⊆ A ∩ X := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
        exact ⟨⟨hiA,hiX⟩, (hf A hA).1, e.symm ▸ (hf X hXhe).1⟩
      have hc2 := card_le_card sub
      rw [card_pair hni] at hc2
      omega
  rw [card_sdiff, inter_comm S B, hc.1 B hB] at h2
  have hd : #D = 6 := (mem_filter.mp hi).2
  have ht : #(D.filter (fun A => Disjoint A B)) + #E = 6 := (card_filter_add_card_filter_not (s:=D) (fun A => Disjoint A B)).trans hd
  change #(B ∩ S) ≤ 3
  omega

#print axioms bd44
end Cap44

end

section
-- Part44

namespace Cap44
open Finset

theorem part44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41)
    (i : Pt) (hi : i ∈ lows C) (hm : ∀ j ∈ lows C, #(gaps C j \ lows C) ≤ #(gaps C i \ lows C)) :
    ∀ A ∈ C.filter (i ∈ ·), ∑ B ∈ C with Disjoint A B, #(B ∩ (gaps C i \ lows C)) = #(gaps C i \ lows C) := by
  intro A ha
  obtain ⟨ha, hai⟩ := mem_filter.mp ha
  let S := gaps C i \ lows C
  have ov {B D : Finset Pt} (hb : B ∈ C) (hd : D ∈ C) (ne : B ≠ D) : #(B ∩ D) ≤ 1 := by
    have h := (hc.2 B hb D hd ne).trans (card_union_le _ _)
    rw [card_sdiff, card_sdiff, inter_comm D, hc.1 B hb, hc.1 D hd] at h
    omega
  have one (j : Pt) (hj : j ∈ S) : #((C.filter (Disjoint A)).filter (j ∈ ·)) = 1 := by
    obtain ⟨hj,hl⟩ := mem_sdiff.mp hj
    obtain ⟨ne,ng⟩ := (mem_filter.mp hj).2
    have nja := ng A ha hai
    let F := C.filter (j ∈ ·)
    have size : #F = 7 := (deg44 C hc hs j).resolve_left (fun h => hl (mem_filter.mpr ⟨mem_univ _, h⟩))
    have ni {B} (hb : B ∈ F) : i ∉ B := by
      obtain ⟨hb,hj⟩ := mem_filter.mp hb
      exact fun h => ng B hb h hj
    have pw : (↑F : Set (Finset Pt)).PairwiseDisjoint (fun B => B.erase j) := by
      intro B hb D hd neu
      obtain ⟨hb,hjb⟩ := mem_filter.mp hb
      obtain ⟨hd,hjd⟩ := mem_filter.mp hd
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨xn,xm⟩ := mem_erase.mp hx
      exact xn (card_le_one.mp (ov hb hd neu) x (mem_inter.mpr ⟨xm,(mem_erase.mp hy).2⟩) j (mem_inter.mpr ⟨hjb,hjd⟩))
    let U := F.biUnion (fun B => B.erase j)
    have sz : #U = 42 := by
      unfold U
      rw [card_biUnion pw]
      have h : ∑ B ∈ F, #(B.erase j) = #F * 6 := by
        apply sum_const_nat
        intro B hb
        obtain ⟨hb,hj⟩ := mem_filter.mp hb
        rw [card_erase_of_mem hj, hc.1 B hb]
      rw [h,size]
    have eq : U = ((univ : Finset Pt).erase j).erase i := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨B,hb,hx⟩ := mem_biUnion.mp hx
        exact mem_erase.mpr ⟨fun h => ni hb (h ▸ (mem_erase.mp hx).2), mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩⟩
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩), card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,sz]
    have cov : ∑ B ∈ F, #(A ∩ B) = 6 := by
      have ue : A ∩ U = A.erase i := by
        rw [eq]; ext x; simp only [mem_inter,mem_erase,mem_univ,and_true]
        by_cases h : x = j <;> simp [h,nja,and_comm]
      have h := congrArg card ue
      rw [card_erase_of_mem hai,hc.1 A ha] at h
      have h1 : A ∩ U = F.biUnion (fun B => A ∩ B) := by
        ext x
        by_cases hx : x = j
        · simp [hx,nja]
        simp [U,hx, and_comm, and_assoc, ← exists_and_left]
      rw [h1, card_biUnion] at h
      · exact h
      intro B hb D hd n
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨xa,xb⟩ := mem_inter.mp hx
      have xj : x ≠ j := fun e => nja (e ▸ xa)
      exact disjoint_left.mp (pw hb hd n) (mem_erase.mpr ⟨xj,xb⟩) (mem_erase.mpr ⟨xj,(mem_inter.mp hy).2⟩)
    have add : ∑ B ∈ F, (#(A ∩ B) + if Disjoint A B then 1 else 0) = #F * 1 := by
      apply sum_const_nat
      intro B hb
      have h := ov ha (mem_filter.mp hb).1 (fun e => ni hb (e ▸ hai))
      by_cases d : Disjoint A B
      · simp [d, disjoint_iff_inter_eq_empty.mp d]
      have hh : #(A ∩ B) ≠ 0 := fun e => d (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
      rw [if_neg d]; omega
    rw [sum_add_distrib,cov,← card_filter,size] at add
    have hh : (C.filter (Disjoint A)).filter (j ∈ ·) = F.filter (Disjoint A) := by ext; simp [F,and_comm,and_left_comm]
    rw [hh]; exact Nat.add_left_cancel (show 6 + #(F.filter (Disjoint A)) = 6 + 1 from add)
  have hf (B : Finset Pt) : #(B ∩ S) = ∑ j ∈ S, if j ∈ B then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter,inter_comm]
  change ∑ B ∈ C with Disjoint A B, #(B ∩ S) = #S
  simp_rw [hf]
  rw [sum_comm]
  simp_rw [← card_filter]
  simpa using sum_const_nat one
end Cap44
#print axioms Cap44.part44

end

section
-- Tot44

namespace Cap44
open Finset
variable (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41)
include hc hs
private theorem lin44 {A B : Finset Pt} (ha : A ∈ C) (hb : B ∈ C) (ne : A ≠ B) : #(A ∩ B) ≤ 1 := by
  have h := (hc.2 A ha B hb ne).trans (card_union_le _ _)
  rw [card_sdiff, card_sdiff, inter_comm B, hc.1 A ha, hc.1 B hb] at h
  omega

theorem dis44 (A : Finset Pt) (ha : A ∈ C) : #(C.filter (Disjoint A)) + #(A \ lows C) = 5 := by
  have h : ∑ B ∈ C, (#(A ∩ B) + if Disjoint A B then 1 else 0) =
      ∑ B ∈ C, (1 + if B = A then 6 else 0) := by
    apply sum_congr rfl
    intro B hb
    by_cases he : B = A
    · subst B
      simp only [disjoint_iff_inter_eq_empty, ← card_eq_zero, inter_self, hc.1 A ha]
      simp
    have hu := lin44 C hc hs ha hb (Ne.symm he)
    simp only [ite_eq_right he, disjoint_iff_inter_eq_empty, ← card_eq_zero]
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' _ A _ , ite_eq_left ha, ← card_filter,
    sum_const, smul_eq_mul, hs] at h
  have hg : ∑ B ∈ C, #(A ∩ B) = ∑ i ∈ A, (6 + if i ∉ lows C then 1 else 0) := by
    simp_rw [← filter_mem_eq_inter, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← card_filter]
    change deg C i = _
    rcases deg44 C hc hs i with hi|hi <;> simp [lows, hi]
  rw [hg, sum_add_distrib, ← card_filter, ← sdiff_eq_filter, sum_const, smul_eq_mul, hc.1 A ha] at h
  change 6 * 7 + #(A \ lows C) + #(C.filter (Disjoint A)) = 41 * 1 + 6 at h
  omega

theorem tot44 (i : Pt) (hi : i ∈ lows C)
    (hm : ∀ j ∈ lows C, #(gaps C j \ lows C) ≤ #(gaps C i \ lows C)) :
    ∑ A ∈ C.filter (i ∈ ·), #(C.filter (Disjoint A)) = 7 + #(gaps C i \ lows C) := by
  let D := C.filter (i ∈ ·)
  let H := univ \ lows C
  have hD : #D = 6 := (mem_filter.mp hi).2
  have hH : #H = 23 := by simp [H, card_sdiff, size44 C hc hs, Pt]
  have hs1 : ∑ A ∈ D, (#(C.filter (Disjoint A)) + #(A \ lows C)) = #D * 5 :=
    sum_const_nat fun A hA => dis44 C hc hs A (mem_filter.mp hA).1
  rw [sum_add_distrib, hD] at hs1
  have e (A : Finset Pt) : A \ lows C = H.filter (· ∈ A) := by ext; simp [H, and_comm]
  have hs2 : ∑ j ∈ H, (#(D.filter (j ∈ ·)) + if j ∈ gaps C i then 1 else 0) = #H * 1 := by
    apply sum_const_nat
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact (mem_sdiff.mp hj).2 hi
    by_cases hgap : j ∈ gaps C i
    · rw [ite_eq_left hgap]
      have he : D.filter (j ∈ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A ha
        obtain ⟨hd, ha⟩ := mem_filter.mp ha
        obtain ⟨hb, hiA⟩ := mem_filter.mp hd
        exact (mem_filter.mp hgap).2.2 A hb hiA ha
      simp [he]
    rw [ite_eq_right hgap, add_zero]
    simp [gaps, ne] at hgap
    obtain ⟨A, ha, hiA, hjA⟩ := hgap
    apply card_eq_one.mpr
    refine ⟨A, ?_⟩
    ext B
    simp only [mem_filter, D, mem_singleton]
    constructor
    · rintro ⟨⟨hb, hiB⟩, hjB⟩
      by_contra hn
      have hu := lin44 C hc hs hb ha hn
      have hs' : ({j,i} : Finset Pt) ⊆ B ∩ A := by simp [Finset.insert_subset_iff, hiB, hiA, hjB, hjA]
      have hcard := card_le_card hs'
      simp [ne] at hcard
      omega
    · rintro rfl; exact ⟨⟨ha, hiA⟩, hjA⟩
  rw [sum_add_distrib, ← card_filter, hH] at hs2
  have eg : H.filter (· ∈ gaps C i) = gaps C i \ lows C := (e _).symm
  rw [eg] at hs2
  simp_rw [e, card_filter] at hs1
  simp_rw [card_filter] at hs2
  rw [sum_comm] at hs2
  change ∑ A ∈ D, #(C.filter (Disjoint A)) = _
  simp_rw [card_filter]
  omega
end Cap44
#print axioms Cap44.tot44

end

section
-- Two44


namespace Cap44
open Finset

private theorem meet_one (C : Fam) (hc : CWBounds.IsCode 44 12 7 C)
    {A B : Finset Pt} (ha : A ∈ C) (hb : B ∈ C) (ne : A ≠ B) : #(A ∩ B) ≤ 1 := by
  have hm := (hc.2 A ha B hb ne).trans (card_union_le _ _)
  rw [card_sdiff, card_sdiff, inter_comm B, hc.1 A ha, hc.1 B hb] at hm
  omega

-- A point on A misses some point of every disjoint row B: at most six
-- rows other than A pass through the point and each covers at most one of B.
private theorem meet_gap (C : Fam) (hc : CWBounds.IsCode 44 12 7 C)
    {A B : Finset Pt} (ha : A ∈ C) (hb : B ∈ C) (dis : Disjoint A B)
    {y : Pt} (hy : y ∈ A) (hd : deg C y = 7) : ∃ x ∈ B, x ∈ gaps C y := by
  by_contra! h
  have hny := disjoint_left.mp dis hy
  let F := (C.filter (y ∈ ·)).erase A
  have size : #F = 6 := by
    unfold F
    rw [card_erase_of_mem (mem_filter.mpr ⟨ha,hy⟩)]
    change deg C y - 1 = 6
    omega
  have cov : B ⊆ F.biUnion (fun R => R ∩ B) := by
    intro x hx
    by_contra hn
    apply h x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rintro rfl
      exact hny hx
    intro R hr hyr hxr
    have ne : R ≠ A := by
      rintro rfl
      exact disjoint_left.mp dis hxr hx
    exact hn (mem_biUnion.mpr ⟨R, mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hr,hyr⟩⟩,
      mem_inter.mpr ⟨hxr,hx⟩⟩)
  have bound : #B ≤ ∑ _R ∈ F, 1 := by
    refine (card_le_card cov).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro R hr
    obtain ⟨hrc,hyr⟩ := mem_filter.mp (mem_erase.mp hr).2
    exact meet_one C hc hrc hb (by rintro rfl; exact hny hyr)
  simp [hc.1 B hb, size] at bound

theorem two44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41)
    (i : Pt) (_hi : i ∈ lows C) (hm : ∀ j ∈ lows C, #(gaps C j \ lows C) ≤ #(gaps C i \ lows C)) :
    ∀ A ∈ C.filter (i ∈ ·), #(C.filter (Disjoint A)) = 2 → 3 ≤ #(gaps C i \ lows C) := by
  intro A ha h2
  have hac := (mem_filter.mp ha).1
  have n : #(A \ lows C) = 3 := by have := dis44 C hc hs A hac; omega
  obtain ⟨B,D,ne,e⟩ := card_eq_two.mp h2
  obtain ⟨hb,db⟩ := mem_filter.mp (show B ∈ C.filter (Disjoint A) by simp [e])
  obtain ⟨hd,dd⟩ := mem_filter.mp (show D ∈ C.filter (Disjoint A) by simp [e])
  have sub (y : Pt) (hy : y ∈ A \ lows C) : ∃ x ∈ B ∩ D, y ∈ gaps C x := by
    obtain ⟨hya,hyl⟩ := mem_sdiff.mp hy
    have d : deg C y = 7 := (deg44 C hc hs y).resolve_left fun h =>
      hyl (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨x,hx,hg⟩ := meet_gap C hc hac hb db hya d
    obtain ⟨z,hz,hg'⟩ := meet_gap C hc hac hd dd hya d
    have s := gapcard C hc y
    have eq : z = x := card_le_one.mp (show #(gaps C y) ≤ 1 by omega) _ hg' _ hg
    subst z
    exact ⟨x,mem_inter.mpr ⟨hx,hz⟩,gapsym C x y hg⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(A \ lows C) by omega)
  obtain ⟨x,hx,_⟩ := sub y hy
  have inc : A \ lows C ⊆ gaps C x \ lows C := by
    intro z hz
    obtain ⟨w,hw,hwg⟩ := sub z hz
    have eq := card_le_one.mp (meet_one C hc hb hd ne) _ hw _ hx
    subst w
    exact mem_sdiff.mpr ⟨hwg,(mem_sdiff.mp hz).2⟩
  have ge := card_le_card inc
  have lo : x ∈ lows C := by
    have h := card_le_card (sdiff_subset (s := gaps C x) (t := lows C))
    have := gapcard C hc x
    exact mem_filter.mpr ⟨mem_univ _, (deg44 C hc hs x).resolve_right (by omega)⟩
  exact n ▸ ge.trans (hm x lo)
end Cap44

end

section
-- Gap44






namespace Cap44
open Finset

/-- The maximal number of high gaps at a low point is at most one. -/
theorem tle44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41) :
    ∀ i ∈ lows C, #(gaps C i \ lows C) ≤ 1 := by
  intro j hj
  obtain ⟨i, hi, hm⟩ := exists_max_image (lows C) (fun i => #(gaps C i \ lows C)) ⟨j,hj⟩
  refine (hm j hj).trans ?_
  let S := gaps C i \ lows C
  let D := C.filter (i ∈ ·)
  have size : #D = 6 := (mem_filter.mp hi).2
  have bd := bd44 C hc (dis44 C hc hs) i hi
  have part := part44 C hc hs i hi hm
  have tot := tot44 C hc hs i hi hm
  have two := two44 C hc hs i hi hm
  have small := many44 C hc S D Disjoint size part tot bd
  exact few C hc S D Disjoint part size tot bd two small

#print axioms tle44
end Cap44

end

section
-- Eigen44

open Finset Module
namespace Cap44.State
variable (P : State)

noncomputable def restrictLow : P.K →ₗ[ℝ] (↥P.L → ℝ) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma highGap {x : Pt → ℝ} (hx : x ∈ P.K) {i j : Pt}
    (hi : i ∉ P.L) (hj : j ∈ P.G i) : 6 * x i = x j - ∑ k, x k := by
  have hh : P.G i = {j} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
    (by rw [P.high i hi, card_singleton]) |>.symm
  rw [P.hiK x hx i hi,hh,sum_singleton]

lemma restrictInj : Function.Injective P.restrictLow := by
  intro x y he
  have low : ∀ i ∈ P.L, x.val i = y.val i := fun i hi => congrFun he ⟨i,hi⟩
  have hz : ∑ j, x.val j = ∑ j, y.val j := by
    have hs := sum_congr (s₁ := P.L) rfl low
    linarith [P.zeroL _ x.property, P.zeroL _ y.property]
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ P.L
  · exact low i hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(P.G i) by rw [P.high i hi]; decide)
  have ha := P.highGap x.property hi hj
  have hb := P.highGap y.property hi hj
  by_cases hl : j ∈ P.L
  · linarith [low j hl]
  · have hc := P.highGap x.property hl (P.sym j i hj)
    have hd := P.highGap y.property hl (P.sym j i hj)
    linarith

lemma lowAux {x : Pt → ℝ} (hx : x ∈ P.K) {i : Pt} (hi : i ∈ P.L) :
    ∑ j ∈ P.L ∩ P.G i, x j =
    5 * x i + (∑ k, x k) - (P.t i : ℝ) * x i / 6 + (P.t i : ℝ) * (∑ k, x k) / 6 := by
  have eq : (P.G i \ P.L : Finset Pt) ∪ (P.L ∩ P.G i) = P.G i := by
    ext; simp; tauto
  have dis : Disjoint (P.G i \ P.L) (P.L ∩ P.G i) := by
    exact disjoint_left.mpr fun j hj h => (mem_sdiff.mp hj).2 (mem_inter.mp h).1
  have hsub : ∑ j ∈ P.G i \ P.L, x j = (P.t i : ℝ) * ((x i - ∑ k, x k)/6) := by
    calc
      _ = ∑ _j ∈ P.G i \ P.L, ((x i - ∑ k, x k) / 6) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨hji,hj⟩ := mem_sdiff.mp hj
        linarith [P.highGap hx hj (P.sym j i hji)]
      _ = _ := by simp [t]
  have hsum := P.loK x hx i hi
  rw [← eq, sum_union dis,hsub] at hsum
  linarith

lemma lowWeight {x : Pt → ℝ} (hx : x ∈ P.K) :
    ∑ i ∈ P.L, ((P.t i : ℝ) + (42 + P.T)/35) * x i = 0 := by
  have hc (i : Pt) (hi : i ∈ P.L) : (#(P.L ∩ P.G i) : ℝ) = 7 - (P.t i : ℝ) := by
    have he : #(P.L ∩ P.G i) + P.t i = 7 := by
      rw [inter_comm, add_comm]; unfold t
      rw [card_sdiff_add_card_inter, P.low i hi]
    exact eq_sub_of_add_eq (by exact_mod_cast he)
  have he : ∑ i ∈ P.L, (5 * x i + (∑ k, x k) - (P.t i : ℝ) * x i / 6 +
      (P.t i : ℝ) * (∑ k, x k) / 6) = ∑ i ∈ P.L, (7 - (P.t i : ℝ)) * x i := by
    calc
      _ = ∑ i ∈ P.L, ∑ j ∈ P.L ∩ P.G i, x j := sum_congr rfl fun i hi => (P.lowAux hx hi).symm
      _ = ∑ i ∈ P.L, ∑ j ∈ P.L, if j ∈ P.G i then x j else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter]; congr 1
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← hc i hi]
        have hh : P.L.filter (fun j => i ∈ P.G j) = P.L ∩ P.G i := by
          ext j; simp only [mem_filter, mem_inter]
          exact and_congr_right fun _ => ⟨P.sym _ _, P.sym _ _⟩
        rw [hh]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, ← mul_sum,
      sum_const, P.size, nsmul_eq_mul, sub_mul, P.zeroL _ hx] at he
  rw [show (∑ i ∈ P.L, ((P.t i : ℝ) + (42 + P.T) / 35) * x i) =
      (∑ i ∈ P.L, (P.t i : ℝ) * x i) + (42 + P.T)/35 * ∑ i ∈ P.L, x i by
      simp only [add_mul, sum_add_distrib, mul_sum], P.zeroL _ hx]
  unfold T
  linarith

lemma lowSum {x : Pt → ℝ} (hx : x ∈ P.K) {i : Pt} (hi : i ∈ P.L) :
    ∑ j ∈ P.L, P.B i j * x j = 6 * x i := by
  have hb : ∑ j ∈ P.L, P.beta * ((P.t j : ℝ) + (42 + P.T)/35) * x j = 0 := by
    simp only [mul_assoc, ← mul_sum, P.lowWeight hx, mul_zero]
  simp only [B, sub_mul, sum_sub_distrib, hb]
  have inter : P.L.filter (fun j => j ∈ P.G i) = P.L ∩ P.G i := by ext; simp
  simp only [add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib]
  rw [← sum_filter, inter, sum_ite_eq' _ i, ite_eq_left hi, ← mul_sum,P.zeroL x hx]
  linarith [P.lowAux hx hi]

theorem eigen : ∃ K : Submodule ℝ (↥P.L → ℝ), 3 ≤ finrank ℝ K ∧ ∀ x ∈ K,
    ∀ i : ↥P.L, ∑ j : ↥P.L, P.B i j * x j = 6 * x i := by
  refine ⟨LinearMap.range P.restrictLow, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj P.restrictInj]
    exact P.dimK
  · rintro x ⟨y,rfl⟩ i
    change ∑ j ∈ P.L.attach, P.B i j.val * y.val j.val = 6 * y.val i.val
    rw [sum_attach P.L (fun j => P.B i j * y.val j)]
    exact P.lowSum y.property i.property

end Cap44.State

end

section
-- Frob44

open Finset Module WithLp
namespace Cap44

/-- Bessel's inequality applied to the rows of B and an orthonormal
basis of the given subspace of 6-eigenvectors. -/
theorem frob {ι : Type} [Fintype ι] (B : ι → ι → ℝ) (K : Submodule ℝ (ι → ℝ))
    (h : 3 ≤ finrank ℝ K) (g : ∀ x ∈ K, ∀ i, ∑ j, B i j * x j = 6 * x i) :
    108 ≤ ∑ i, ∑ j, B i j ^ 2 := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let L : Submodule ℝ (EuclideanSpace ℝ ι) := K.map e.toLinearMap
  have hd : 3 ≤ finrank ℝ L := (e.finrank_map_eq K).symm ▸ h
  let b := stdOrthonormalBasis ℝ L
  let v : Fin (finrank ℝ L) → EuclideanSpace ℝ ι := L.subtypeₗᵢ ∘ b
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have hinner (i : ι) (k : Fin (finrank ℝ L)) :
      inner ℝ (v k) (e (B i)) = 6 * v k i := by
    have mem : v k ∈ L := (b k).property
    obtain ⟨x, hx, he⟩ := mem
    rw [← he, PiLp.inner_apply]
    simpa [e, RCLike.inner_apply] using g x hx i
  have hrow (i : ι) : ∑ k, (6 * v k i)^2 ≤ ∑ j, B i j ^ 2 := by
    have r := hv.sum_inner_products_le (s := univ) (e (B i))
    rw [EuclideanSpace.real_norm_sq_eq] at r
    simp_rw [hinner] at r
    have eq : (e (B i)).ofLp = B i := rfl
    simp only [Real.norm_eq_abs, sq_abs, eq] at r
    exact r
  apply le_trans _ (sum_le_sum (s := univ) fun i _ => hrow i)
  rw [sum_comm]
  have hv1 (k : Fin (finrank ℝ L)) : ∑ i, (6 * v k i)^2 = 36 := by
    simp_rw [mul_pow, ← mul_sum, ← EuclideanSpace.real_norm_sq_eq, hv.1 k]
    norm_num
  simp_rw [hv1]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (3 : ℝ) ≤ finrank ℝ L := by exact_mod_cast hd
  linarith
end Cap44
#print axioms Cap44.frob

end

section
-- Upper44

open Finset
namespace Cap44.State
variable (P : State)

private theorem bit (i : Pt) (hi : i ∈ P.L) : (P.t i : ℝ) = 0 ∨ (P.t i : ℝ) = 1 := by
  have h : P.t i ≤ 1 := P.tle i hi
  exact_mod_cast (show P.t i = 0 ∨ P.t i = 1 by omega)

private noncomputable def R (a T b : ℝ) := (1+a/6)/7 + b*((42+T)/35)
private noncomputable def cost (a T b : ℝ) :=
  21 * (R a T b)^2 + (2*R a T b*b+b^2)*T +
    (7-a)*(1-2*R a T b-2*b*a) + ((1+a/6)^2-2*(1+a/6)*(R a T b+b*a))
private noncomputable def adj (i j : Pt) : ℝ :=
  if j ∈ P.G i then 2*P.beta*(P.t j-(P.t i : ℝ)) else 0

private theorem rowCost (i : Pt) (hi : i ∈ P.L) :
    ∑ j ∈ P.L, (P.B i j ^ 2 + P.adj i j) = cost (P.t i) P.T P.beta := by
  let b := P.beta
  let a := (P.t i : ℝ)
  let r := R a P.T b
  have h : P.t i + #(P.G i ∩ P.L) = 7 :=
    (card_sdiff_add_card_inter _ _).trans (P.low i hi)
  have h' : a + (#(P.G i ∩ P.L) : ℝ) = 7 := by unfold a; exact_mod_cast h
  calc
    _ = ∑ j ∈ P.L, (r^2 + (2*r*b+b^2)*(P.t j : ℝ) +
        (if j ∈ P.G i then 1-2*r-2*b*a else 0) +
        (if j = i then (1+a/6)^2-2*(1+a/6)*(r+b*a) else 0)) := by
      apply sum_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j
        simp only [B, adj, P.loop, ite_false, ite_true, r, R, a, b]
        rcases P.bit i hi with e|e <;> rw [e] <;> ring
      · by_cases hG : j ∈ P.G i <;>
          simp only [B, adj, hji, hG, ite_false, ite_true, r, R, a, b] <;>
          rcases P.bit j hj with e|e <;> rw [e] <;> ring
    _ = _ := by
      have he : P.L.filter (· ∈ P.G i) = P.G i ∩ P.L := by ext; simp [and_comm]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq' _ i, if_pos hi,
        ← sum_filter, he, sum_const, sum_const, P.size, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum,
        show (#(P.G i ∩ P.L) : ℝ) = 7-a by linarith]
      norm_num [cost, r, b, a, T]

private theorem cancel : ∑ i ∈ P.L, ∑ j ∈ P.L, P.adj i j = 0 := by
  have h : ∑ i ∈ P.L, ∑ j ∈ P.L, P.adj i j = -(∑ i ∈ P.L, ∑ j ∈ P.L, P.adj i j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    have e : i ∈ P.G j ↔ j ∈ P.G i := ⟨P.sym i j, P.sym j i⟩
    simp only [adj, e]
    split <;> ring
  linarith

private theorem finalCost (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 21) :
    let b : ℝ := if z ≤ 8 then 13/100 else 9/100
    21 * cost 0 z b + (cost 1 z b - cost 0 z b)*z < 108 := by
  dsimp [cost, R]
  split
  · nlinarith [mul_le_mul_of_nonneg_left (show z ≤ 8 by assumption) hz]
  · nlinarith [show 0 ≤ (z-8)*(21-z) by apply mul_nonneg <;> linarith]

theorem upper : ∑ i ∈ P.L, ∑ j ∈ P.L, P.B i j ^ 2 < 108 := by
  have hu : P.T ≤ 21 := by
    calc
      _ ≤ ∑ _ ∈ P.L, (1:ℝ) := sum_le_sum fun i hi => by rcases P.bit i hi with h|h <;> linarith
      _ = _ := by simp [P.size]
  calc
    _ = ∑ i ∈ P.L, ∑ j ∈ P.L, (P.B i j ^ 2 + P.adj i j) := by
      simp only [sum_add_distrib, P.cancel, add_zero]
    _ = ∑ i ∈ P.L, (cost 0 P.T P.beta + (cost 1 P.T P.beta - cost 0 P.T P.beta)*(P.t i : ℝ)) := by
      apply sum_congr rfl
      intro i hi
      rw [P.rowCost i hi]
      rcases P.bit i hi with h|h <;> rw [h] <;> ring
    _ < _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, P.size, ← mul_sum]
      push_cast
      exact finalCost P.T (by unfold T; positivity) hu
end Cap44.State
#print axioms Cap44.State.upper

end

section
-- End44






open Finset Module
namespace Cap44

theorem forb (P : State) : False := by
  obtain ⟨K,hd,he⟩ := P.eigen
  have h := frob (fun i j : ↥P.L => P.B i j) K hd he
  have e : (∑ i ∈ P.L, ∑ j ∈ P.L, P.B i j ^ 2) =
      ∑ i : ↥P.L, ∑ j : ↥P.L, P.B i j ^ 2 := by
    rw [sum_subtype P.L (p:=fun i => i ∈ P.L) (fun i => Iff.rfl)]
    apply sum_congr rfl
    intro i _
    exact sum_subtype P.L (p:=fun j => j ∈ P.L) (fun j => Iff.rfl) _
  exact (not_lt_of_ge (e.symm ▸ h)) P.upper

theorem forty : CWBounds.UpperBound 44 12 7 40 := by
  intro C hc
  by_contra h
  have hs : #C = 41 := by have := Cap31.seven44 C hc; omega
  obtain ⟨K,hd,hk⟩ := ker44 C hc hs
  have d := deg44 C hc hs
  have lo (i : Pt) (hi : i ∈ lows C) : deg C i = 6 := (mem_filter.mp hi).2
  have high (i : Pt) (hi : i ∉ lows C) : deg C i = 7 :=
    (d i).resolve_left (fun eq => hi (mem_filter.mpr ⟨mem_univ _,eq⟩))
  apply forb
  exact {
    L := lows C, size := size44 C hc hs, G := gaps C,
    loop := fun i hi => (mem_filter.mp hi).2.1 rfl,
    sym := gapsym C,
    low := fun i hi => by have := gapcard C hc i; rw [lo i hi] at this; omega
    high := fun i hi => by have := gapcard C hc i; rw [high i hi] at this; omega
    K := K, dimK := hd, tle := tle44 C hc hs,
    zeroL := fun x hx => zero44 C d x (hk x hx),
    loK := fun x hx i hi => by
      have hv := gapvan C hc x (hk x hx) i
      rw [lo i hi] at hv
      push_cast at hv
      linarith
    hiK := fun x hx i hi => by
      have hv := gapvan C hc x (hk x hx) i
      rw [high i hi] at hv
      push_cast at hv
      linarith }
end Cap44
#print axioms Cap44.forty

end

theorem solution : CWBounds.UpperBound 45 12 8 225 := CWJohnson.j1 Cap44.forty (by decide)
#print axioms solution
