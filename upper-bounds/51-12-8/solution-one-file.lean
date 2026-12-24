import CWBounds
import Mathlib

section
-- Base50

namespace Pack50

def δ {P : Type} [DecidableEq P] (i j : P) : ℤ := if i = j then 1 else 0

structure Model {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    (σ : Equiv.Perm I) (U V : I → G → ℤ) (W : I → I → ℤ) : Prop where
  fi : Fintype.card I = 42
  gx : Fintype.card G = 7
  sn : ∀ i, σ i ≠ i
  ss : ∀ i, σ (σ i) = i
  mv : ∀ i a, V i a = U (σ i) a
  ur : ∀ i, ∑ a, U i a = 1
  uu : ∀ a b, ∑ i, U i a * U i b = 6 * δ a b
  uv : ∀ a b, ∑ i, U i a * V i b = 1 - δ a b
  ww : ∀ i j, ∑ t, W i t * W j t =
    1 + 7 * δ i j - δ (σ i) j - ∑ a, U i a * U j a - ∑ a, V i a * V j a
  ub : ∀ i a, U i a = 0 ∨ U i a = 1
  wb : ∀ i j, W i j = 0 ∨ W i j = 1

end Pack50

end

section
-- Reduce50

/-! Nonexistence of a 57-block linear 7-uniform hypergraph on 50 vertices. Adapted from limits/37-10-6. -/

namespace Pack50
open Finset

section Common
variable {P : Type} [DecidableEq P]

abbrev z (s : Finset P) : ℤ := s.card

def inc (s : Finset P) (i : P) : ℤ := if i ∈ s then 1 else 0


theorem inc01 (s : Finset P) (i : P) : inc s i = 0 ∨ inc s i = 1 := by
  unfold inc; split <;> simp

theorem inc_nonneg (s : Finset P) (i : P) : 0 ≤ inc s i := by
  rcases inc01 s i with h|h <;> simp [h]

theorem inc_of_mem {s : Finset P} {i : P} (hi : i ∈ s) : inc s i = 1 := ite_eq_left hi

theorem inc_of_not {s : Finset P} {i : P} (hi : i ∉ s) : inc s i = 0 := ite_eq_right hi

theorem mem_of_inc {s : Finset P} {i : P} (hi : inc s i = 1) : i ∈ s := by simpa [inc] using hi

theorem δ_symm (i j : P) : δ i j = δ j i := by simp [δ, eq_comm]

theorem sumδ (s : Finset P) (i : P) : ∑ j ∈ s, δ i j = inc s i := by
  exact sum_ite_eq s i (fun _ => (1:ℤ))

theorem sumδ' (s : Finset P) (i : P) : ∑ j ∈ s, δ j i = inc s i := by
  exact sum_ite_eq' s i (fun _ => (1:ℤ))

theorem sumδmul {s : Finset P} {i : P} (hi : i ∈ s) (f : P → ℤ) :
    ∑ j ∈ s, δ i j * f j = f i := by
  simp only [δ, ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left hi]

theorem sum_inc (s t : Finset P) : ∑ i ∈ s, inc t i = z (s ∩ t) := by
  simp [inc, z]

theorem sum_inc_mul {s t : Finset P} (h : t ⊆ s) (f : P → ℤ) :
    ∑ i ∈ s, inc t i * f i = ∑ i ∈ t, f i := by
  simp only [inc, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]

theorem sum_inc_all [Fintype P] (s : Finset P) : ∑ i, inc s i = z s := by
  rw [sum_inc, univ_inter]

theorem one_indicator {f : P → ℤ} {s : Finset P}
    (h : ∀ i ∈ s, 0 ≤ f i) (hone : ∑ i ∈ s, f i = 1) :
    ∃ x ∈ s, ∀ i ∈ s, f i = δ x i := by
  obtain ⟨x,hx,hpos⟩ : ∃ x ∈ s, 0 < f x := by
    by_contra! hz
    have := sum_nonpos hz
    omega
  have heq := single_le_sum h hx
  have h1 : f x = 1 := by omega
  have h0 : ∑ i ∈ s.erase x, f i = 0 := by have := add_sum_erase s f hx; omega
  refine ⟨x,hx,fun i hi => ?_⟩
  by_cases h' : x = i
  · subst i; simp [δ, h1]
  · simpa [δ,h'] using (sum_eq_zero_iff_of_nonneg (fun j hj => h j (mem_of_mem_erase hj))).mp h0 i
      (mem_erase.mpr ⟨Ne.symm h',hi⟩)

end Common

variable {P : Type} [DecidableEq P] {C : Finset (Finset P)} {A B : Finset P} {x i j : P}

def deg (C : Finset (Finset P)) (i : P) : ℤ := ∑ T ∈ C, inc T i

def co (C : Finset (Finset P)) (i j : P) : ℤ := ∑ T ∈ C, inc T i * inc T j

structure Pack (C : Finset (Finset P)) : Prop where
  size : ∀ {A}, A ∈ C → z A = 7
  linear : ∀ {A B}, A ∈ C → B ∈ C → A ≠ B → z (A ∩ B) ≤ 1

theorem co_self (C : Finset (Finset P)) (i : P) : co C i i = deg C i := by
  exact sum_congr rfl (fun T _ => by rcases inc01 T i with h|h <;> simp [h])

theorem co_symm (C : Finset (Finset P)) (i j : P) : co C i j = co C j i := by
  exact sum_congr rfl (fun _ _ => mul_comm ..)

theorem co_nonneg (C : Finset (Finset P)) (i j : P) : 0 ≤ co C i j :=
  sum_nonneg (fun _ _ => mul_nonneg (inc_nonneg ..) (inc_nonneg ..))

theorem co_pos (hA : A ∈ C) (hi : i ∈ A) (hj : j ∈ A) : 1 ≤ co C i j := by
  unfold co
  simpa only [inc_of_mem hi, inc_of_mem hj, mul_one] using
    single_le_sum (f := fun T : Finset P => inc T i * inc T j)
      (fun _ _ => mul_nonneg (inc_nonneg ..) (inc_nonneg ..)) hA

theorem Pack.unique (p : Pack C) (hA : A ∈ C) (hB : B ∈ C) (hi : i ∈ A ∩ B)
    (hj : j ∈ A ∩ B) (h : i ≠ j) : A = B := by
  by_contra hh
  have hm := p.linear hA hB hh
  exact h (card_le_one.mp (by unfold z at hm; omega : #(A ∩ B) ≤ 1) i hi j hj)

theorem Pack.co_le (p : Pack C) (h : i ≠ j) : co C i j ≤ 1 := by
  let S := C.filter (fun T => i ∈ T ∧ j ∈ T)
  have hs : co C i j = z S := by
    unfold co z S
    rw [← sum_boole]
    exact sum_congr rfl (fun T _ => by
      by_cases h1 : i ∈ T <;> by_cases h2 : j ∈ T <;> simp [inc, h1, h2])
  have h1 : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨a,ai,aj⟩ := mem_filter.mp hA
    obtain ⟨b,bi,bj⟩ := mem_filter.mp hB
    exact p.unique a b (mem_inter.mpr ⟨ai,bi⟩) (mem_inter.mpr ⟨aj,bj⟩) h
  unfold z at hs
  omega

variable [Fintype P]

theorem Pack.co_sum (p : Pack C) (i : P) : ∑ j, co C i j = deg C i * 7 := by
  unfold co deg
  rw [sum_comm, sum_mul]
  exact sum_congr rfl (fun T hT => by rw [← mul_sum, sum_inc_all, p.size hT])

theorem Pack.deg_le (p : Pack C) (hn : Fintype.card P = 50) (i : P) : deg C i ≤ 8 := by
  have hk : ∑ j, co C i j ≤ ∑ j, (1 + (deg C i - 1) * δ i j) := by
    refine sum_le_sum (fun j _ => ?_)
    by_cases h : i = j
    · subst j; rw [co_self]; simp [δ]
    · simpa only [δ, ite_eq_right h, mul_zero, add_zero] using p.co_le h
  rw [p.co_sum, sum_add_distrib, sum_const, ← mul_sum, sumδ, inc_of_mem (mem_univ i),
    card_univ, hn] at hk
  norm_num at hk
  omega

structure Full (C : Finset (Finset P)) (x : P) : Prop extends Pack C where
  points : Fintype.card P = 50
  blocks : z C = 57
  degree : ∀ i, deg C i = 8 - δ x i

theorem Pack.deficient (p : Pack C) (hn : Fintype.card P = 50) (hb : 57 ≤ z C) :
    ∃ x, Full C x := by
  have tot : ∑ i, deg C i = z C * 7 := by
    unfold deg
    rw [sum_comm]
    calc
      _ = ∑ _T ∈ C, (7:ℤ) := sum_congr rfl (fun T hT => by rw [sum_inc_all, p.size hT])
      _ = _ := by simp [z]
  have rem : ∑ i, (8 - deg C i) = 50 * 8 - z C * 7 := by
    rw [sum_sub_distrib, tot, sum_const, card_univ, hn]; norm_num
  have dp : ∀ i ∈ (univ : Finset P), 0 ≤ 8 - deg C i :=
    fun i _ => sub_nonneg.mpr (p.deg_le hn i)
  have := sum_nonneg dp
  obtain ⟨x,_,h⟩ := one_indicator dp (by omega)
  exact ⟨x, p, hn, by omega, fun i => by have := h i (mem_univ i); omega⟩

end Pack50

/-! The leave. H is written L C x. -/
namespace Pack50
open Finset
variable {P : Type} [DecidableEq P] [Fintype P] {C : Finset (Finset P)}
  {A B : Finset P} {x i j : P}

/-- Leave neighborhoods; `L C x` will be called H. -/
def L (C : Finset (Finset P)) (i : P) := univ.filter (fun j => i ≠ j ∧ co C i j = 0)

def F (C : Finset (Finset P)) (x : P) := (univ.erase x) \ L C x

def k (C : Finset (Finset P)) (x : P) (A : Finset P) := z (L C x ∩ A)

def m (C : Finset (Finset P)) (A B : Finset P) := ∑ i ∈ A, k C i B

theorem k_nonneg (C : Finset (Finset P)) (i : P) (A : Finset P) : 0 ≤ k C i A :=
  Int.natCast_nonneg _

theorem m_nonneg (C : Finset (Finset P)) (A B : Finset P) : 0 ≤ m C A B :=
  sum_nonneg (fun _ _ => k_nonneg ..)

theorem k_le_m (C : Finset (Finset P)) (hi : i ∈ A) (B : Finset P) : k C i B ≤ m C A B :=
  single_le_sum (fun _ _ => k_nonneg ..) hi

theorem mem_L : j ∈ L C i ↔ i ≠ j ∧ co C i j = 0 := by simp [L]

theorem L_symm : j ∈ L C i ↔ i ∈ L C j := by rw [mem_L, mem_L, co_symm, ne_comm]

theorem not_L (C : Finset (Finset P)) (i : P) : i ∉ L C i := by simp [mem_L]

theorem L_avoid (hA : A ∈ C) (hi : i ∈ A) (hj : j ∈ A) : j ∉ L C i := by
  intro h
  have := co_pos hA hi hj
  have := (mem_L.mp h).2
  omega

theorem k_zero (hA : A ∈ C) (hi : i ∈ A) : k C i A = 0 := by
  have h : Disjoint (L C i) A := disjoint_left.mpr (fun _ hj h' => L_avoid hA hi h' hj)
  simp [k, z, disjoint_iff_inter_eq_empty.mp h]

theorem mem_F : i ∈ F C x ↔ x ≠ i ∧ i ∉ L C x := by simp [F, ne_comm]

theorem trich (C : Finset (Finset P)) (x i : P) : i = x ∨ i ∈ L C x ∨ i ∈ F C x := by
  rw [mem_F]; tauto

namespace Full
variable (p : Full C x)
include p

theorem inc_L (i j : P) : inc (L C i) j = 1 + (7 - δ x i) * δ i j - co C i j := by
  by_cases h : i = j
  · subst j; rw [co_self, p.degree, inc_of_not (not_L C i)]; simp [δ]; omega
  · have := p.co_le h
    have := co_nonneg C i j
    simp [inc, mem_L, δ, h]; split <;> omega

theorem co_eq (i j : P) : co C i j = 1 + (7 - δ x i) * δ i j - inc (L C i) j := by
  rw [p.inc_L]; ring

theorem L_size (i : P) : z (L C i) = 1 + 6 * δ x i := by
  rw [← sum_inc_all]
  simp only [p.inc_L]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, sumδ,
    inc_of_mem (mem_univ i), p.co_sum, p.degree, card_univ, p.points]
  norm_num; ring

theorem H_size : z (L C x) = 7 := by rw [p.L_size]; simp [δ]

theorem F_size : z (F C x) = 42 := by
  have hh := p.H_size
  have hs : L C x ⊆ univ.erase x := fun i hi =>
    mem_erase.mpr ⟨Ne.symm (mem_L.mp hi).1, mem_univ _⟩
  unfold F z
  rw [card_sdiff_of_subset hs, card_erase_of_mem (mem_univ x), card_univ, p.points]
  unfold z at hh; omega

theorem L_unique (h : x ≠ i) (hj : j ∈ L C i) : L C i = {j} := by
  have h1 := p.L_size i
  simp only [δ, ite_eq_right h, mul_zero, add_zero, z] at h1
  obtain ⟨y,hy⟩ := card_eq_one.mp (by omega : #(L C i) = 1)
  rw [hy, mem_singleton] at hj
  rw [hj, hy]

theorem H_leave (hi : i ∈ L C x) : L C i = {x} :=
  p.L_unique (mem_L.mp hi).1 (L_symm.mp hi)

theorem F_leave (hi : i ∈ F C x) : ∃ j ∈ F C x, j ≠ i ∧ L C i = {j} ∧ L C j = {i} := by
  obtain ⟨hne,hm⟩ := mem_F.mp hi
  have h1 := p.L_size i
  simp only [δ, ite_eq_right hne, mul_zero, add_zero, z] at h1
  obtain ⟨j,hj⟩ := card_eq_one.mp (by omega : #(L C i) = 1)
  have ha : j ∈ L C i := by simp [hj]
  have hb := L_symm.mp ha
  have hx : x ≠ j := fun h => hm (h ▸ hb : i ∈ L C x)
  have hf : j ∈ F C x := mem_F.mpr ⟨hx, fun h => by
    rw [p.H_leave h, mem_singleton] at hb; exact hne hb.symm⟩
  exact ⟨j,hf,(mem_L.mp hb).1,hj,p.L_unique hx hb⟩

end Full
end Pack50

/-! Disjointness graph and common neighbor identity. -/
namespace Pack50
open Finset
variable {P : Type} [DecidableEq P] {C : Finset (Finset P)}
  {A B T : Finset P} {x i j : P}

/-- Neighborhoods in the disjointness graph. -/
def N (C : Finset (Finset P)) (A : Finset P) := C.filter (fun T => z (A ∩ T) = 0)

def common (C : Finset (Finset P)) (A B : Finset P) := z (N C A ∩ N C B)

theorem common_symm (C : Finset (Finset P)) (A B : Finset P) :
    common C A B = common C B A := by unfold common; rw [inter_comm]

theorem mem_N : B ∈ N C A ↔ B ∈ C ∧ z (A ∩ B) = 0 := mem_filter

theorem N_sub : N C A ⊆ C := filter_subset ..

theorem N_symm (hA : A ∈ C) (h : B ∈ N C A) : A ∈ N C B :=
  mem_N.mpr ⟨hA,by rw [inter_comm]; exact (mem_N.mp h).2⟩

theorem N_avoid (h : B ∈ N C A) (hi : i ∈ A) : i ∉ B := by
  intro hj
  have hz := (mem_N.mp h).2
  have hp := card_pos.mpr (show (A ∩ B).Nonempty from ⟨i, mem_inter.mpr ⟨hi,hj⟩⟩)
  unfold z at hz; omega

variable [Fintype P]

theorem k_sum (C : Finset (Finset P)) (i : P) (A : Finset P) :
    ∑ j ∈ A, inc (L C i) j = k C i A := by rw [sum_inc, inter_comm]; rfl

omit [Fintype P] in
theorem sum_inc_mulδ (A : Finset P) (B : Finset P) (x : P) :
    ∑ j ∈ B, δ x j * inc A j = inc B x * inc A x := by
  simp only [δ, inc, ite_mul, one_mul, zero_mul, sum_ite_eq]

namespace Full
variable (p : Full C x)
include p

theorem N_not (hA : A ∈ C) : A ∉ N C A := by
  intro h
  have he := (mem_N.mp h).2
  rw [inter_self, p.size hA] at he
  omega

theorem N_inc (hA : A ∈ C) (hB : B ∈ C) :
    inc (N C A) B = 1 + 6 * δ A B - z (A ∩ B) := by
  by_cases h : A = B
  · subst B; rw [inc_of_not (p.N_not hA), inter_self, p.size hA]; simp [δ]
  · have h1 := p.linear hA hB h
    simp only [inc, mem_N, hB, true_and, δ, ite_eq_right h]
    unfold z at *; split <;> omega

theorem N_size (hA : A ∈ C) : z (N C A) = 7 + inc A x := by
  have hr : ∑ T ∈ C, z (A ∩ T) = 7*8 - inc A x := by
    simp_rw [← sum_inc]
    rw [sum_comm]
    change ∑ i ∈ A, deg C i = _
    simp_rw [p.degree]
    rw [sum_sub_distrib, sum_const, sumδ, nsmul_eq_mul]
    change z A * _ - _ = _
    rw [p.size hA]
  calc
    z (N C A) = ∑ T ∈ C, inc (N C A) T := by rw [sum_inc, inter_eq_right.mpr N_sub]
    _ = ∑ T ∈ C, (1 + 6 * δ A T - z (A ∩ T)) := sum_congr rfl (fun _ h => p.N_inc hA h)
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, sumδ, inc_of_mem hA,
        nsmul_eq_mul, hr]
      have := p.blocks; unfold z at *; omega

theorem N_deg (hA : A ∈ C) (i : P) :
    deg (N C A) i = 1 - δ x i - inc A i + δ x i * inc A i + k C i A := by
  have hr : ∑ T ∈ C, z (A ∩ T) * inc T i = 7 + (7-δ x i) * inc A i - k C i A := by
    calc
      _ = ∑ T ∈ C, ∑ j ∈ A, inc T i * inc T j := sum_congr rfl (fun T _ => by
        rw [← mul_sum, sum_inc, mul_comm])
      _ = ∑ j ∈ A, co C i j := sum_comm
      _ = _ := by
        simp_rw [p.co_eq]
        rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, sumδ, k_sum,
          nsmul_eq_mul, mul_one]
        exact congrArg (fun a => a + (7-δ x i) * inc A i - k C i A) (p.size hA)
  calc
    _ = ∑ T ∈ C, inc (N C A) T * inc T i := (sum_inc_mul N_sub _).symm
    _ = ∑ T ∈ C, (inc T i + 6 * (δ A T * inc T i) - z (A ∩ T) * inc T i) :=
      sum_congr rfl (fun T hT => by rw [p.N_inc hA hT]; ring)
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sumδmul hA, hr]
      change deg C i + _ - _ = _
      rw [p.degree]; ring

theorem N_deg_x (hA : A ∈ C) : deg (N C A) x = k C x A := by
  rw [p.N_deg hA]; simp [δ]

theorem common_eq (hA : A ∈ C) (hB : B ∈ C) (h : A ≠ B) :
    common C A B = 6 + inc A x + inc B x - inc A x * inc B x - 5 * z (A ∩ B) - m C A B := by
  have hr : ∑ T ∈ N C B, z (A ∩ T) =
      7 - inc A x - z (A ∩ B) + inc A x * inc B x + m C A B := by
    simp_rw [← sum_inc]
    rw [sum_comm]
    change ∑ i ∈ A, deg (N C B) i = _
    simp_rw [p.N_deg hB]
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sumδ,
      sum_const, nsmul_eq_mul, mul_one, sum_inc_mulδ]
    unfold m
    have := p.size hA; unfold z at *; omega
  calc
    common C A B = ∑ T ∈ N C B, inc (N C A) T := by rw [sum_inc, inter_comm]; rfl
    _ = ∑ T ∈ N C B, (1 + 6 * δ A T - z (A ∩ T)) :=
      sum_congr rfl (fun _ hT => p.N_inc hA (N_sub hT))
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum,
        sumδ, p.N_inc hB hA, hr, inter_comm B A]
      have := p.N_size hB
      rw [show δ B A = 0 from ite_eq_right h.symm]
      unfold z at *; omega

theorem common_N (hA : A ∈ C) (h : B ∈ N C A) :
    common C A B = 6 + inc A x + inc B x - inc A x * inc B x - m C A B := by
  have hn : A ≠ B := fun e => p.N_not hA (by rwa [← e] at h)
  rw [p.common_eq hA (N_sub h) hn, (mem_N.mp h).2, mul_zero, sub_zero]

end Full
end Pack50

/-! Degree sums in neighborhoods. -/
namespace Pack50
open Finset
variable {P : Type} [DecidableEq P] [Fintype P] {C : Finset (Finset P)}
  {A B : Finset P} {x i j : P}

theorem k_single (h : L C i = {j}) (A : Finset P) : k C i A = inc A j := by
  rw [k, h, ← sum_inc, sum_singleton]

namespace Full
variable (p : Full C x)
include p

theorem N_deg_two (hA : A ∈ C) (hi : i ∈ A) (hj : j ∈ L C i) (hne : x ≠ j) :
    deg (N C A) j = 2 := by
  have hm := p.L_unique hne (L_symm.mp hj)
  have h0 : j ∉ A := fun h => L_avoid hA hi h hj
  rw [p.N_deg hA, k_single hm, inc_of_mem hi, inc_of_not h0]
  simp [δ,hne]

theorem N_sum_k (hA : A ∈ C) (hi : i ∈ A) :
    ∑ T ∈ N C A, k C i T = 2 + 12 * δ x i + (k C x A - 2) * inc (L C x) i := by
  have he : ∑ T ∈ N C A, k C i T = ∑ j ∈ L C i, deg (N C A) j := by
    simp_rw [k, ← sum_inc]; exact sum_comm
  rw [he]
  rcases trich C x i with h|h|h
  · subst i
    calc
      _ = ∑ _j ∈ L C x, (2:ℤ) := sum_congr rfl (fun _ hj => p.N_deg_two hA hi hj (mem_L.mp hj).1)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, inc_of_not (not_L C x)]
        change z (L C x) * _ = _
        rw [p.H_size]; simp [δ]
  · rw [inc_of_mem h, p.H_leave h, sum_singleton, p.N_deg_x hA]
    rw [show δ x i = 0 from ite_eq_right (mem_L.mp h).1]; ring
  · obtain ⟨j,hj,_,hl,_⟩ := p.F_leave h
    rw [inc_of_not (mem_F.mp h).2, hl, sum_singleton, p.N_deg_two hA hi
      (show j ∈ L C i by simp [hl]) (mem_F.mp hj).1]
    rw [show δ x i = 0 from ite_eq_right (mem_F.mp h).1]; ring

theorem N_sum_m (hA : A ∈ C) :
    ∑ T ∈ N C A, m C A T = 14 + 12 * inc A x + (k C x A - 2) * k C x A := by
  unfold m
  rw [sum_comm]
  calc
    _ = ∑ i ∈ A, (2 + 12 * δ x i + (k C x A - 2) * inc (L C x) i) :=
      sum_congr rfl (fun _ hi => p.N_sum_k hA hi)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        ← mul_sum, sumδ, k_sum]
      have := p.size hA; unfold z at *; omega

theorem N_sum_common (hA : A ∈ C) :
    ∑ T ∈ N C A, common C A T =
      (7 + inc A x) * (6 + inc A x) + k C x A - inc A x * k C x A -
        (14 + 12 * inc A x + (k C x A - 2) * k C x A) := by
  calc
    _ = ∑ T ∈ N C A, (6 + inc A x + inc T x - inc A x * inc T x - m C A T) :=
      sum_congr rfl (fun _ hT => p.common_N hA hT)
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, p.N_sum_m hA]
      change z (N C A) * _ + deg (N C A) x - _ * deg (N C A) x - _ = _
      rw [p.N_size hA, p.N_deg_x hA]

end Full
end Pack50

/-! Clique partitions on six vertices. -/
namespace Pack50
open Finset

/-- A partition of 7 objects, with sum of squares between 35 and 37, has parts 6 and 1. -/
theorem partition7 {P : Type} [DecidableEq P] (s : Finset P) (R : P → Finset P)
    (hs : z s = 7) (hsu : ∀ i ∈ s, R i ⊆ s) (hr : ∀ i ∈ s, i ∈ R i)
    (hcl : ∀ i ∈ s, ∀ j ∈ s, ∀ a ∈ R i, a ∈ R j → j ∈ R i)
    (hlo : 35 ≤ ∑ i ∈ s, z (R i)) (hhi : ∑ i ∈ s, z (R i) ≤ 37) :
    ∑ i ∈ s, z (R i) = 37 ∧ ∀ i ∈ s, z (R i) = 1 ∨ z (R i) = 6 := by
  have pos : ∀ i ∈ s, 1 ≤ z (R i) := fun i hi => by
    have := card_pos.mpr (show (R i).Nonempty from ⟨i,hr i hi⟩); unfold z; omega
  have eq : ∀ i ∈ s, ∀ j ∈ R i, R j = R i := by
    intro i hi j hj
    have hj' := hsu i hi hj
    have hi' := hcl j hj' i hi j (hr j hj') hj
    ext a
    exact ⟨fun h => hcl i hi a (hsu j hj' h) j hj (hcl a (hsu j hj' h) j hj' a (hr a (hsu j hj' h)) h),
      fun h => hcl j hj' a (hsu i hi h) i hi' (hcl a (hsu i hi h) i hi a (hr a (hsu i hi h)) h)⟩
  have lb (i : P) (hi : i ∈ s) : 7 + (z (R i) - 1) * z (R i) ≤ ∑ j ∈ s, z (R j) := by
    calc
      _ = ∑ j ∈ s, (1 + (z (R i) - 1) * inc (R i) j) := by
        rw [sum_add_distrib, ← mul_sum, sum_inc, inter_eq_right.mpr (hsu i hi), sum_const,
          nsmul_eq_mul, mul_one]; unfold z at *; omega
      _ ≤ _ := by
        refine sum_le_sum (fun j hj => ?_)
        by_cases h : j ∈ R i
        · rw [inc_of_mem h, eq i hi j h]; omega
        · rw [inc_of_not h, mul_zero, add_zero]; exact pos j hj
  have ub (i : P) (hi : i ∈ s) :
      ∑ j ∈ s, z (R j) ≤ 7 * (7-z (R i)) + (2*z (R i)-7) * z (R i) := by
    calc
      _ ≤ ∑ j ∈ s, (7-z (R i) + (2*z (R i)-7) * inc (R i) j) := by
        refine sum_le_sum (fun j hj => ?_)
        by_cases h : j ∈ R i
        · rw [inc_of_mem h, eq i hi j h]; omega
        · have hd : Disjoint (R i) (R j) := disjoint_left.mpr (fun a ha h' => h (hcl i hi j hj a ha h'))
          have hu := card_le_card (union_subset (hsu i hi) (hsu j hj))
          rw [card_union_of_disjoint hd] at hu
          rw [inc_of_not h, mul_zero, add_zero]; unfold z at *; omega
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_inc, inter_eq_right.mpr (hsu i hi), sum_const,
          nsmul_eq_mul]
        change z s * _ + _ = _
        rw [hs]
  have part (i : P) (hi : i ∈ s) : z (R i) = 1 ∨ z (R i) = 6 := by
    have h1 := pos i hi
    have h2 := (lb i hi).trans hhi
    have h3 := hlo.trans (ub i hi)
    have h4 : z (R i) ≤ 7 := by rw [← hs]; exact_mod_cast card_le_card (hsu i hi)
    generalize z (R i) = n at h1 h2 h3 h4 ⊢
    interval_cases n <;> norm_num at *
  refine ⟨?_,part⟩
  obtain ⟨i,hi,h5⟩ : ∃ i ∈ s, z (R i) = 6 := by
    by_contra! h
    have he : ∑ j ∈ s, z (R j) = ∑ _j ∈ s, (1:ℤ) :=
      sum_congr rfl (fun j hj => (part j hj).resolve_right (h j hj))
    rw [sum_const, nsmul_eq_mul, mul_one] at he
    unfold z at *; omega
  have := lb i hi
  rw [h5] at this; omega

end Pack50

/-! Local cliques for k = 0 or 1. -/
namespace Pack50
open Finset
variable {P : Type} [DecidableEq P] [Fintype P] {C : Finset (Finset P)}
  {A B T U : Finset P} {x i j : P}

namespace Full
variable (p : Full C x)
include p

/-- In each of the cases k = 0,1, we prove that every open triangle
within the neighborhood closes. -/
theorem close (hA : A ∈ C) (hB : B ∈ N C A) (hT : T ∈ N C A)
    (hU : U ∈ N C A) (hUB : U ∈ N C B) (hUT : U ∈ N C T) (hne : B ≠ T)
    (hx : ∀ B ∈ N C A, x ∈ B → ∀ T ∈ N C A, T ≠ B → 1 ≤ k C x T) : T ∈ N C B := by
  have hb := N_sub hB
  have ht := N_sub hT
  have h2 : 2 ≤ common C B T := by
    have ha := mem_inter.mpr ⟨N_symm hA hB,N_symm hA hT⟩
    have hu := mem_inter.mpr ⟨hUB,hUT⟩
    by_contra! hh
    unfold common z at hh
    have e := card_le_one.mp (show #(N C B ∩ N C T) ≤ 1 by omega) A ha U hu
    exact p.N_not hA (e ▸ hU)
  have forward : 2 ≤ 6 + inc B x + inc T x - inc B x * inc T x -
      5 * z (B ∩ T) - m C B T := by rw [← p.common_eq hb ht hne]; exact h2
  refine mem_N.mpr ⟨ht,?_⟩
  have h0 : 0 ≤ z (B ∩ T) := Int.natCast_nonneg _
  by_cases hbx : x ∈ B
  · have hm := (hx B hB hbx T hT hne.symm).trans (k_le_m C hbx T)
    rw [inc_of_mem hbx, one_mul] at forward; omega
  · by_cases htx : x ∈ T
    · have hm := (hx T hT htx B hB hne).trans (k_le_m C htx B)
      rw [common_symm,p.common_eq ht hb hne.symm,inc_of_mem htx,one_mul,inter_comm T B] at h2
      omega
    · rw [inc_of_not hbx, inc_of_not htx, mul_zero] at forward
      have := m_nonneg C B T; omega

theorem local_cliques (hA : A ∈ C) (ha : x ∉ A) (hk : k C x A = 0 ∨ k C x A = 1)
    (hx : ∀ B ∈ N C A, x ∈ B → ∀ T ∈ N C A, T ≠ B → 1 ≤ k C x T) :
    k C x A = 1 ∧ ∀ B ∈ N C A, common C A B = 0 ∨ common C A B = 5 := by
  let R := fun B => insert B (N C A ∩ N C B)
  have hs := p.N_size hA
  rw [inc_of_not ha,add_zero] at hs
  have hsu : ∀ B ∈ N C A, R B ⊆ N C A := fun B hB U hU =>
    (mem_insert.mp hU).elim (fun e => e.symm ▸ hB) (fun h => (mem_inter.mp h).1)
  have hr : ∀ B ∈ N C A, B ∈ R B := fun _ _ => mem_insert_self ..
  have hcl : ∀ B ∈ N C A, ∀ T ∈ N C A, ∀ U ∈ R B, U ∈ R T → T ∈ R B := by
    intro B hB T hT U hUB hUT
    by_cases h : B = T
    · subst T; exact hr B hB
    refine mem_insert.mpr (Or.inr (mem_inter.mpr ⟨hT,?_⟩))
    rcases mem_insert.mp hUB with h'|h'
    · subst U
      have hBT := (mem_insert.mp hUT).resolve_left h
      exact N_symm (N_sub hT) (mem_inter.mp hBT).2
    · rcases mem_inter.mp h' with ⟨hU,hu⟩
      rcases mem_insert.mp hUT with h'|h'
      · subst U; exact hu
      · exact p.close hA hB hT hU hu (mem_inter.mp h').2 h hx
  have size : ∀ B ∈ N C A, z (R B) = common C A B + 1 := by
    intro B hB
    have hn : B ∉ N C A ∩ N C B := fun h => p.N_not (N_sub hB) (mem_inter.mp h).2
    simp [z,R,common,card_insert_of_notMem hn]
  have htot : ∑ B ∈ N C A, z (R B) = 35 + k C x A * (3 - k C x A) := by
    calc
      _ = ∑ B ∈ N C A, (common C A B + 1) := sum_congr rfl size
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, p.N_sum_common hA, inc_of_not ha]
        change _ + z (N C A) = _
        rw [hs]; ring
  have htot' : ∑ B ∈ N C A, z (R B) = 35 + 2 * k C x A := by
    rcases hk with h|h <;> rw [htot,h] <;> norm_num
  obtain ⟨h26,parts⟩ := partition7 _ R hs hsu hr hcl (by omega) (by omega)
  exact ⟨by omega, fun B hB => by have := parts B hB; rw [size B hB] at this; omega⟩

theorem k_at_least (hA : A ∈ C) (ha : x ∉ A) : 1 ≤ k C x A := by
  by_contra! h
  have h0 : k C x A = 0 := by have := k_nonneg C x A; omega
  have hd : ∑ B ∈ N C A, inc B x = 0 := (p.N_deg_x hA).trans h0
  have hu := (sum_eq_zero_iff_of_nonneg (fun B _ => inc_nonneg B x)).mp hd
  have hh := p.local_cliques hA ha (Or.inl h0) (fun B hB hb => by
    have := hu B hB; rw [inc_of_mem hb] at this; omega)
  omega

theorem zero_or_five (hA : A ∈ C) (ha : k C x A = 1) (hB : B ∈ N C A) :
    common C A B = 0 ∨ common C A B = 5 := by
  have hx : x ∉ A := fun h => by have := k_zero hA h; omega
  have hd : ∑ T ∈ N C A, inc T x = 1 := (p.N_deg_x hA).trans ha
  obtain ⟨U,_,hu⟩ := one_indicator (fun T _ => inc_nonneg T x) hd
  apply (p.local_cliques hA hx (Or.inr ha) ?_).2 B hB
  intro Y hy hxy T ht hne
  exact p.k_at_least (N_sub ht) (fun ht' => by
    have e1 := hu Y hy
    have e2 := hu T ht
    simp [inc,δ,hxy,ht'] at e1 e2
    exact hne (e2.symm.trans e1))

end Full
end Pack50

/-! Forcing the H block and exceptional disjoint pairs. -/
namespace Pack50
open Finset
variable {P : Type} [DecidableEq P] [Fintype P] {C : Finset (Finset P)}
  {A B : Finset P} {x i j : P}

namespace Full
variable (p : Full C x)
include p

theorem deg_x : deg C x = 7 := by rw [p.degree]; simp [δ]

theorem k_tot : ∑ A ∈ C, k C x A = 56 := by
  simp_rw [k, ← sum_inc]
  rw [sum_comm]
  calc
    ∑ i ∈ L C x, deg C i = ∑ _i ∈ L C x, (8:ℤ) := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [p.degree,show δ x i = 0 from ite_eq_right (mem_L.mp hi).1, sub_zero]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; have := p.H_size; unfold z at *; omega

theorem k_sq_tot : ∑ A ∈ C, k C x A * k C x A = 98 := by
  have hrow (i : P) (hi : i ∈ L C x) : ∑ j ∈ L C x, co C i j = 14 := by
    have he : ∑ j ∈ L C x, co C i j = ∑ j ∈ L C x, (1 + 7 * δ i j) := by
      refine sum_congr rfl (fun j hj => ?_)
      have h : j ∉ L C i := by rw [p.H_leave hi,mem_singleton]; exact (mem_L.mp hj).1.symm
      rw [p.co_eq, inc_of_not h, show δ x i = 0 from ite_eq_right (mem_L.mp hi).1, sub_zero, sub_zero]
    rw [he, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sumδ, inc_of_mem hi]
    have := p.H_size; unfold z at *; omega
  calc
    _ = ∑ i ∈ L C x, ∑ j ∈ L C x, co C i j := by
      simp_rw [k, ← sum_inc, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ _i ∈ L C x, (14:ℤ) := sum_congr rfl hrow
    _ = _ := by rw [sum_const,nsmul_eq_mul]; have := p.H_size; unfold z at *; omega

theorem H_block : L C x ∈ C := by
  by_contra hh
  have hi : ∀ A ∈ C, k C x A * k C x A ≤ 7 * k C x A - 6 + 6 * inc A x := by
    intro A hA
    by_cases h : x ∈ A
    · rw [k_zero hA h, inc_of_mem h]; norm_num
    · have h1 := p.k_at_least hA h
      have h2 : k C x A ≤ 6 := by
        have hn : L C x ∩ A ≠ A := by
          intro he
          have ha : A ⊆ L C x := inter_eq_right.mp he
          have hz : A = L C x := eq_of_subset_of_card_le ha (by
            have := p.size hA; have := p.H_size; unfold z at *; omega)
          exact hh (hz ▸ hA)
        have hk := card_lt_card (show L C x ∩ A ⊂ A from
          Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, hn⟩)
        have := p.size hA; unfold k z at *; omega
      rw [inc_of_not h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have h := sum_le_sum hi
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, p.k_tot, sum_const,
      nsmul_eq_mul, p.k_sq_tot] at h
  change _ ≤ _ - z C * _ + _ * deg C x at h
  rw [p.deg_x, p.blocks] at h
  omega

theorem k_one (hA : A ∈ C) (hx : x ∉ A) (ha : A ≠ L C x) : k C x A = 1 :=
  le_antisymm (p.linear p.H_block hA ha.symm) (p.k_at_least hA hx)

theorem has_exception (hA : A ∈ C) (hx : x ∈ A) :
    ∃ B ∈ N C A, k C x B = 1 ∧ m C A B = 7 := by
  have hn := p.N_size hA
  rw [inc_of_mem hx] at hn
  have ht := p.N_sum_common hA
  rw [inc_of_mem hx, k_zero hA hx] at ht
  by_contra! hh
  have hlow : ∀ B ∈ N C A, 5 - 5 * δ (L C x) B ≤ common C A B := by
    intro B hB
    by_cases he : B = L C x
    · subst B; simp [δ,common,z]
    · have h1 := p.k_one (N_sub hB) (N_avoid hB hx) he
      have h4 := p.zero_or_five (N_sub hB) h1 (N_symm hA hB)
      have hm := p.common_N hA hB
      have := hh B hB h1
      rw [inc_of_mem hx, one_mul] at hm
      rw [common_symm] at h4
      rw [show δ (L C x) B = 0 from ite_eq_right (Ne.symm he)]; omega
  have hl := sum_le_sum hlow
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sumδ] at hl
  have := inc01 (N C A) (L C x)
  unfold z at *; omega

end Full
end Pack50

/-! Identifying exceptional blocks via the matching. -/
namespace Pack50
open Finset

variable {P : Type} [DecidableEq P] [Fintype P] {C : Finset (Finset P)}
  {A B : Finset P} {x i j : P}

def X (C : Finset (Finset P)) (x : P) := C.filter (x ∈ ·)

omit [Fintype P] in
theorem mem_X : A ∈ X C x ↔ A ∈ C ∧ x ∈ A := mem_filter

theorem sum_sub {α : Type} (s : Finset α) (f : α → ℤ) :
    (∑ i : ↥s, f i) = ∑ i ∈ s, f i := by
  exact (sum_subtype s (fun _ => Iff.rfl) f).symm

theorem F_of_X (h : A ∈ X C x) (hi : i ∈ A) (hne : x ≠ i) : i ∈ F C x :=
  mem_F.mpr ⟨hne,L_avoid (mem_X.mp h).1 (mem_X.mp h).2 hi⟩

namespace Full
variable (p : Full C x)
include p

theorem X_size : z (X C x) = 7 := by simpa [deg,inc,X,z] using p.deg_x

theorem split_block (hA : A ∈ C) :
    (∑ i : ↥(F C x), inc A i) + k C x A + inc A x = 7 := by
  rw [sum_sub _ (inc A),sum_inc,inter_comm,← sum_inc,k,inter_comm,← sum_inc,← sumδ',
      ← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _i ∈ A,(1:ℤ) := by
      refine sum_congr rfl (fun i hi => ?_)
      rcases trich C x i with h|h|h
      · subst i; simp [inc,mem_F,not_L,δ]
      · simp [inc,mem_F,h,δ,(mem_L.mp h).1.symm]
      · rw [inc_of_mem h,inc_of_not (mem_F.mp h).2]; simp [δ,(mem_F.mp h).1.symm]
    _ = _ := by simpa [z] using p.size hA

theorem matching : ∃ σ : Equiv.Perm ↥(F C x), (∀ i, σ i ≠ i) ∧
    (∀ i, σ (σ i) = i) ∧ ∀ i, L C i.val = {(σ i).val} := by
  have h : ∀ i : ↥(F C x), ∃ j : ↥(F C x), j ≠ i ∧ L C i.val = {j.val} ∧
      L C j.val = {i.val} := by
    intro i
    obtain ⟨j,hj,hn,h1,h2⟩ := p.F_leave i.property
    exact ⟨⟨j,hj⟩,fun e => hn (congrArg Subtype.val e),h1,h2⟩
  choose f hf using h
  have h2 : Function.Involutive f := by
    intro i
    exact Subtype.ext (singleton_inj.mp ((hf (f i)).2.1.symm.trans (hf i).2.2))
  exact ⟨⟨f,f,h2,h2⟩,fun i => (hf i).1,h2,fun i => (hf i).2.1⟩

theorem all_mates (h : A ∈ X C x) (hk : k C x B = 1) (hm : m C A B = 7)
    (hi : i ∈ A) : k C i B = 1 := by
  have hl : ∀ j ∈ A, 0 ≤ 1 - k C j B := by
    intro j hj
    by_cases he : x = j
    · subst j; omega
    obtain ⟨i',_,_,h1,_⟩ := p.F_leave (F_of_X h hj he)
    rw [k_single h1]; rcases inc01 B i' with e|e <;> omega
  have hz : ∑ j ∈ A, (1 - k C j B) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    change z A * 1 - m C A B = 0
    rw [p.size (mem_X.mp h).1,hm]; norm_num
  have := (sum_eq_zero_iff_of_nonneg hl).mp hz i hi
  omega

theorem X_col (h : A ∈ X C x) : ∑ i : ↥(F C x), inc A i = 6 := by
  obtain ⟨hA,hx⟩ := mem_X.mp h
  have := p.split_block hA
  rw [k_zero hA hx,inc_of_mem hx] at this; omega

theorem X_row (i : ↥(F C x)) : ∑ a : ↥(X C x), inc a.val i = 1 := by
  rw [sum_sub (X C x) (fun A => inc A i.val)]
  have he : co C x i = 1 := by
    rw [p.co_eq,inc_of_not (mem_F.mp i.property).2]; simp [δ,(mem_F.mp i.property).1]
  simpa only [X,co,inc,ite_mul,one_mul,zero_mul,sum_filter] using he

theorem exception (σ : Equiv.Perm ↥(F C x)) (hs : ∀ i, σ (σ i) = i)
    (hL : ∀ i, L C i.val = {(σ i).val}) :
    ∃ E : ↥(X C x) → Finset P, ∀ a, E a ∈ N C a.val ∧ k C x (E a) = 1 ∧
        ∀ i, inc (E a) i.val = inc a.val (σ i).val := by
  choose E hE using fun a : ↥(X C x) => p.has_exception (mem_X.mp a.property).1
      (mem_X.mp a.property).2
  refine ⟨E, fun a => ⟨(hE a).1,(hE a).2.1,?_⟩⟩
  have hl : ∀ i : ↥(F C x), 0 ≤ inc (E a) i.val - inc a.val (σ i).val := by
    intro i
    by_cases h : (σ i).val ∈ a.val
    · have hh := p.all_mates a.property (hE a).2.1 (hE a).2.2 h
      rw [k_single (hL (σ i)),hs] at hh
      rw [hh,inc_of_mem h]; omega
    · rw [inc_of_not h,sub_zero]; exact inc_nonneg ..
  have hz : ∑ i, (inc (E a) i.val - inc a.val (σ i).val) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp σ (fun j => inc a.val j.val), p.X_col a.property]
    have ht := p.split_block (N_sub (hE a).1)
    rw [(hE a).2.1,inc_of_not (N_avoid (hE a).1 (mem_X.mp a.property).2)] at ht
    omega
  exact fun i => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => hl j)).mp hz i (mem_univ i))

end Full
end Pack50

/-! Incidence data for the arc-system argument. -/
namespace Pack50
open Finset

variable {P : Type} [DecidableEq P] [Fintype P] {C : Finset (Finset P)}
  {A B : Finset P} {x i j : P}

omit [Fintype P] in
theorem partial_inc (s A B : Finset P) :
    (∑ i : ↥s, inc A i * inc B i) = z (s ∩ (A ∩ B)) := by
  rw [sum_sub s (fun i => inc A i * inc B i), ← sum_inc]
  apply sum_congr rfl; intro i hi
  by_cases ha : i ∈ A <;> simp [inc,ha]

namespace Full
variable (p : Full C x)
include p

theorem XX (a b : ↥(X C x)) :
    (∑ i : ↥(F C x), inc a.val i * inc b.val i) = 6 * δ a b := by
  by_cases h : a = b
  · subst b
    rw [partial_inc,inter_self, ← sum_inc, ← sum_sub _ (inc a.val), p.X_col a.property]
    simp [δ]
  obtain ⟨ha,xa⟩ := mem_X.mp a.property
  obtain ⟨hb,xb⟩ := mem_X.mp b.property
  rw [show δ a b = 0 from ite_eq_right h,mul_zero]
  apply sum_eq_zero; intro i hi
  by_cases hia : i.val ∈ a.val
  · have hn : i.val ∉ b.val := fun hib => h (Subtype.ext
        (p.toPack.unique ha hb (mem_inter.mpr ⟨xa,xb⟩) (mem_inter.mpr ⟨hia,hib⟩) (mem_F.mp i.property).1))
    rw [inc_of_not hn,mul_zero]
  · rw [inc_of_not hia,zero_mul]

variable {σ : Equiv.Perm ↥(F C x)} {E : ↥(X C x) → Finset P}
    (hE : ∀ a, E a ∈ N C a.val ∧ k C x (E a) = 1 ∧
        ∀ i, inc (E a) i.val = inc a.val (σ i).val)
include hE

theorem E_inj : Function.Injective E := by
  intro a b he
  have h (i : ↥(F C x)) : inc a.val i = inc b.val i := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [← (hE a).2.2,← (hE b).2.2,he]
  by_contra hab
  have ht := p.XX a b
  simp_rw [h] at ht
  rw [p.XX,show δ a b = 0 from ite_eq_right hab] at ht
  simp [δ] at ht

theorem XE (a b : ↥(X C x)) :
    (∑ i : ↥(F C x), inc a.val i * inc (E b) i) = 1 - δ a b := by
  let f := fun a : ↥(X C x) => ∑ i : ↥(F C x), inc a.val i * inc (E b) i
  have hl : ∀ a, 0 ≤ 1 - δ a b - f a := by
    intro a
    rw [show f a = _ from partial_inc (F C x) a.val (E b)]
    have ht := card_le_card (inter_subset_right (s₁ := F C x) (s₂ := a.val ∩ E b))
    by_cases he : a = b
    · subst a
      have hz := (mem_N.mp (hE b).1).2
      rw [show δ b b = 1 from ite_eq_left rfl]; unfold z at *; omega
    · have hn : a.val ≠ E b := fun hh => N_avoid (hE b).1 (mem_X.mp b.property).2
          (hh ▸ (mem_X.mp a.property).2)
      have hz := p.linear (mem_X.mp a.property).1 (N_sub (hE b).1) hn
      rw [show δ a b = 0 from ite_eq_right he]; unfold z at *; omega
  have hf : (∑ a, f a) = 6 := by
    unfold f
    rw [sum_comm]
    simp_rw [← sum_mul, p.X_row, one_mul, (hE b).2.2]
    rw [Equiv.sum_comp σ (fun i => inc b.val i.val), p.X_col b.property]
  have hu : ∑ a, (1 - δ a b - f a) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, sumδ', inc_of_mem (mem_univ _),hf]
    simp; have := p.X_size; unfold z at *; omega
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun a _ => hl a)).mp hu a (mem_univ a))).symm

end Full
end Pack50

/-! Counting the residual columns, producing the model. -/
namespace Pack50
open Finset
variable {P : Type} [DecidableEq P] [Fintype P] {C : Finset (Finset P)} {x : P}

namespace Full
variable (p : Full C x)
include p

theorem residual {σ : Equiv.Perm ↥(F C x)} {E : ↥(X C x) → Finset P}
    (hE : ∀ a, E a ∈ N C a.val ∧ k C x (E a) = 1 ∧
        ∀ i, inc (E a) i.val = inc a.val (σ i).val) :
    ∃ r : ↥(F C x) → Finset P, ∀ f : Finset P → ℤ,
      ∑ t, f (r t) = ∑ T ∈ C, f T - ∑ a : ↥(X C x), f a.val - ∑ a, f (E a) - f (L C x) := by
  let Y := univ.image E
  have hX : X C x ⊆ C := filter_subset ..
  have hY : Y ⊆ C \ X C x := by
    intro B hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact mem_sdiff.mpr ⟨N_sub (hE a).1,fun ha =>
      N_avoid (hE a).1 (mem_X.mp a.property).2 (mem_X.mp ha).2⟩
  have hH : L C x ∈ (C \ X C x) \ Y := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨p.H_block,fun ha => not_L C x (mem_X.mp ha).2⟩,?_⟩
    intro hh
    obtain ⟨a,_,ha⟩ := mem_image.mp hh
    have h := (hE a).2.1
    rw [ha,k,inter_self,p.H_size] at h
    omega
  let R := ((C \ X C x) \ Y).erase (L C x)
  have hR (f : Finset P → ℤ) : ∑ t ∈ R, f t = ∑ T ∈ C, f T -
      ∑ a : ↥(X C x), f a.val - ∑ a, f (E a) - f (L C x) := by
    have hu := sum_sdiff hX (f := f)
    have hv := sum_sdiff hY (f := f)
    have hw := sum_erase_add _ f hH
    rw [show (∑ t ∈ Y, f t) = ∑ a, f (E a) from sum_image (p.E_inj hE).injOn] at hv
    rw [sum_sub _ f]; unfold R; omega
  have hcard : Fintype.card ↥(F C x) = Fintype.card ↥R := by
    have hs := hR (fun _ => 1)
    simp at hs ⊢
    have := p.X_size; have := p.blocks; have := p.F_size; unfold z at *; omega
  let e := Fintype.equivOfCardEq hcard
  exact ⟨fun i => (e i).val,fun f => (Equiv.sum_comp e (fun t => f t.val)).trans
    ((sum_sub R f).trans (hR f))⟩

theorem model : ∃ (σ : Equiv.Perm ↥(F C x)) (U V : ↥(F C x) → ↥(X C x) → ℤ)
    (W : ↥(F C x) → ↥(F C x) → ℤ), Model σ U V W := by
  obtain ⟨σ,hn,hs,hL⟩ := p.matching
  obtain ⟨E,hE⟩ := p.exception σ hs hL
  obtain ⟨r,hr⟩ := p.residual hE
  refine ⟨σ,fun i a => inc a.val i.val,fun i a => inc (E a) i.val,fun i t => inc (r t) i.val, ?_⟩
  refine ⟨by simp; have := p.F_size; unfold z at *; omega,by simp; have := p.X_size; unfold z at *; omega,hn,hs,
          fun i a => (hE a).2.2 i,p.X_row,p.XX,p.XE hE,?_,fun i a => inc01 _ _,fun i a => inc01 _ _⟩
  intro i j
  rw [hr (fun T => inc T i.val * inc T j.val),inc_of_not (mem_F.mp i.property).2,
      zero_mul,sub_zero]
  congr 2
  rw [show (∑ T ∈ C, inc T i.val * inc T j.val) = _ from p.co_eq i.val j.val,hL]
  rw [show δ x i.val = 0 from ite_eq_right (mem_F.mp i.property).1]
  simp only [δ,inc, mem_singleton,Subtype.ext_iff,sub_zero,eq_comm]

end Full
end Pack50

namespace Pack50
open Finset

theorem reduce (hc : ∀ {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ}, Model σ U V W → False) :
    CWBounds.UpperBound 50 12 7 56 := by
  intro C code
  have p : Pack C := by
    refine ⟨fun h => by rw [z,code.1 _ h]; norm_num,?_⟩
    intro A B ha hb hn
    have := code.1 A ha; have := code.1 B hb; have := code.2 A ha B hb hn
    have := card_union_le (A \ B) (B \ A)
    have := card_sdiff_add_card_inter A B
    have he := card_sdiff_add_card_inter B A
    rw [inter_comm] at he
    unfold z
    omega
  by_contra hz
  obtain ⟨x,h⟩ := p.deficient (Fintype.card_fin _) (by unfold z; omega)
  obtain ⟨σ,U,V,W,m⟩ := h.model
  exact hc m

end Pack50
#print axioms Pack50.reduce

end

section
-- PQ50

namespace Pack50
open Finset
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def dual (W : I → I → ℤ) (U : I → G → ℤ) (j : I) (a : G) := 1 - ∑ i, W i j * U i a

namespace Model
variable {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ}
    (D : Model σ U V W)
private theorem binary_sq {x : ℤ} (h : x = 0 ∨ x = 1) : x*x = x := by
  rcases h with rfl|rfl <;> simp

include D

theorem vb (i : I) (a : G) : V i a = 0 ∨ V i a = 1 := by
  rw [D.mv]; exact D.ub ..

theorem vr (i : I) : ∑ a, V i a = 1 := by simp_rw [D.mv, D.ur]

theorem vv (a b : G) : ∑ i, V i a * V i b = 6 * δ a b := by
  simp_rw [D.mv]
  rw [Equiv.sum_comp σ (fun i => U i a * U i b), D.uu]

theorem vu (a b : G) : ∑ i, V i a * U i b = 1 - δ a b := by
  simp_rw [mul_comm (V _ _), D.uv]
  simp [δ, eq_comm]

private theorem flipUV : Model σ V U W where
  fi := D.fi
  gx := D.gx
  sn := D.sn
  ss := D.ss
  mv := by intros; rw [D.mv, D.ss]
  ur := D.vr
  uu := D.vv
  uv := D.vu
  ww := by intros; rw [D.ww]; ring
  ub := D.vb
  wb := D.wb

theorem uc (a : G) : ∑ i, U i a = 6 := by
  have h := D.uu a a
  simp_rw [binary_sq (D.ub _ _)] at h
  simpa [δ] using h

theorem vc (a : G) : ∑ i, V i a = 6 := D.flipUV.uc a

theorem wr (i : I) : ∑ a, W i a = 6 := by
  have h := D.ww i i
  simp_rw [binary_sq (D.wb _ _), binary_sq (D.ub _ _), binary_sq (D.vb _ _), D.ur, D.vr] at h
  simpa [δ, D.sn] using h

private theorem wwSum (i : I) : ∑ j, ∑ t, W i t * W j t = 36 := by
  have hu : ∑ j, ∑ a, U i a * U j a = 6 := by
    rw [sum_comm]; simp_rw [← mul_sum, D.uc, ← sum_mul, D.ur]; norm_num
  have hv : ∑ j, ∑ a, V i a * V j a = 6 := by
    rw [sum_comm]; simp_rw [← mul_sum, D.vc, ← sum_mul, D.vr]; norm_num
  simp_rw [D.ww, sum_sub_distrib, sum_add_distrib, hu, hv, ← mul_sum]
  simp [δ, D.fi]

theorem wc (a : I) : ∑ i, W i a = 6 := by
  have h1 : ∑ t, ∑ i, W i t = 42 * 6 := by
    rw [sum_comm]; simp [D.wr, D.fi]
  have h2 : ∑ t, (∑ i, W i t) * (∑ i, W i t) = 42 * 36 := by
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := univ) (t := univ) (f := fun t j => W _ t * W j t), D.wwSum]
    simp [D.fi]
  have hz : ∑ t, ((∑ i, W i t) - 6)^2 = 0 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sq (∑ i, W i _), h2,
      ← sum_mul, ← mul_sum, h1]
    norm_num [D.fi]
  have ha := (sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hz a (mem_univ a)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)

theorem pr (i : I) : ∑ a, dual W U i a = 1 := by
  unfold dual
  rw [sum_sub_distrib, sum_comm (f := fun a j => W j i * U j a)]
  simp_rw [← mul_sum, D.ur, mul_one, D.wc]
  norm_num [D.gx]

theorem qr (i : I) : ∑ a, dual W V i a = 1 := D.flipUV.pr i

theorem pc (a : G) : ∑ i, dual W U i a = 6 := by
  unfold dual
  rw [sum_sub_distrib, sum_comm (f := fun i j => W j i * U j a)]
  simp_rw [← sum_mul, D.wr, ← mul_sum, D.uc]
  norm_num [D.fi]

theorem qc (a : G) : ∑ i, dual W V i a = 6 := D.flipUV.pc a

theorem wp (i : I) (a : G) : ∑ j, W i j * dual W U j a = 1 - U i a := by
  have hu : ∑ j, (∑ b, U i b * U j b) * U j a = 6 * U i a := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, D.uu]
    simp [δ, mul_comm]
  have hv : ∑ j, (∑ b, V i b * V j b) * U j a = 1 - V i a := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, D.vu, mul_sub, mul_one, sum_sub_distrib, D.vr]
    simp [δ]
  have h : ∑ j, (∑ t, W i t * W j t) * U j a = 5 + U i a := by
    simp_rw [D.ww, sub_mul, add_mul, one_mul, sum_sub_distrib, sum_add_distrib,
      hu, hv, D.uc, mul_assoc, ← mul_sum]
    simp [δ, ← D.mv]; ring
  unfold dual
  simp_rw [mul_sub, mul_one, sum_sub_distrib, D.wr, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h]
  ring

theorem wq (i : I) (a : G) : ∑ j, W i j * dual W V j a = 1 - V i a := D.flipUV.wp i a

private theorem pdual (X : I → G → ℤ) (hx : ∀ b, ∑ j, dual W X j b = 6)
    (hw : ∀ i b, ∑ j, W i j * dual W X j b = 1 - X i b) (a b : G) :
    ∑ j, dual W U j a * dual W X j b = ∑ i, U i a * X i b := by
  have hd (j : I) : dual W U j a = 1 - ∑ i, U i a * W i j := by
    simp [dual, mul_comm]
  simp_rw [hd, sub_mul, one_mul, sum_sub_distrib, hx, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, hw, mul_sub, mul_one, sum_sub_distrib, D.uc]
  ring

theorem pp (a b : G) : ∑ i, dual W U i a * dual W U i b = 6 * δ a b := by
  rw [D.pdual U D.pc D.wp, D.uu]

theorem qq (a b : G) : ∑ i, dual W V i a * dual W V i b = 6 * δ a b := D.flipUV.pp a b

theorem pq (a b : G) : ∑ i, dual W U i a * dual W V i b = 1 - δ a b := by
  rw [D.pdual V D.qc D.wq, D.uv]

theorem qp (a b : G) : ∑ i, dual W V i a * dual W U i b = 1 - δ a b := D.flipUV.pq a b

theorem pb (i : I) (a : G) : dual W U i a = 0 ∨ dual W U i a = 1 := by
  have hn (x : ℤ) : 0 ≤ x*x - x := by
    by_cases h : x ≤ 0 <;> nlinarith
  have hz : ∑ j, (dual W U j a * dual W U j a - dual W U j a) = 0 := by
    rw [sum_sub_distrib, D.pp, D.pc]; simp [δ]
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => hn _)).mp hz i (mem_univ i)
  rw [← mul_sub_one, mul_eq_zero, sub_eq_zero] at hi
  exact hi

theorem qb (i : I) (a : G) : dual W V i a = 0 ∨ dual W V i a = 1 := D.flipUV.pb i a

end Model
end Pack50

end

section
-- Perm50

namespace Pack50
open Finset

namespace Reflect

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ}

/- Dual reversal matrix on columns. -/
def R (U V : I → G → ℤ) (W : I → I → ℤ) (i j : I) : ℤ :=
  1 + 7 * δ i j - (∑ a, dual W U i a * dual W U j a) -
    (∑ a, dual W V i a * dual W V j a) - ∑ t, W t i * W t j

omit [DecidableEq G] in
lemma symm (i j : I) : R U V W i j = R U V W j i := by
  simp only [R,δ,eq_comm (a:=i) (b:=j),mul_comm]

omit [DecidableEq I] [DecidableEq G] in
lemma inner (p : G → ℤ) (q : I → G → ℤ) (f : I → ℤ) :
    (∑ j, (∑ a, p a * q j a) * f j) = ∑ a, p a * ∑ j, q j a * f j := by
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [DecidableEq G] in
lemma act (U V : I → G → ℤ) (W : I → I → ℤ) (i : I) (f : I → ℤ) :
    (∑ j, R U V W i j * f j) =
      (∑ j, f j) + 7 * f i - (∑ a, dual W U i a * ∑ j, dual W U j a * f j) -
        (∑ a, dual W V i a * ∑ j, dual W V j a * f j) -
        ∑ t, W t i * ∑ j, W t j * f j := by
  simp only [R, sub_mul,add_mul,one_mul,sum_sub_distrib,sum_add_distrib]
  rw [inner,inner,inner (fun t => W t i) (fun j t => W t j)]
  simp [δ,ite_mul]

variable (D : Model σ U V W)
include D

lemma diag (i : I) : R U V W i i = 0 := by
  have sq (x : ℤ) (h : x=0 ∨ x=1) : x*x=x := by rcases h with rfl|rfl <;> decide
  have bp (a : G) := sq _ (D.pb i a)
  have bq (a : G) := sq _ (D.qb i a)
  have bw (t : I) := sq _ (D.wb t i)
  simp [R,bp,bq,bw,D.pr,D.qr,D.wc,δ]

lemma row (i : I) : ∑ j, R U V W i j = 1 := by
  have h := act U V W i (fun _ => 1)
  simp only [mul_one,D.pc,D.qc,D.wr,← sum_mul,D.pr,D.qr,D.wc,sum_const,
    card_univ,D.fi] at h
  norm_num at h
  exact h

lemma RP (i : I) (a : G) : ∑ j, R U V W i j * dual W U j a = dual W V i a := by
  rw [act U V W i (fun j => dual W U j a)]
  have h : ∑ t, W t i * U t a = 1 - dual W U i a := by unfold dual;ring
  simp [D.pc,D.pp,D.qp,D.wp,mul_sub,sum_sub_distrib,h,D.wc,D.qr,δ]
  ring

lemma RQ (i : I) (a : G) : ∑ j, R U V W i j * dual W V j a = dual W U i a := by
  rw [act U V W i (fun j => dual W V j a)]
  have h : ∑ t, W t i * V t a = 1 - dual W V i a := by unfold dual;ring
  simp [D.qc,D.qq,D.pq,D.wq,mul_sub,sum_sub_distrib,h,D.wc,D.pr,δ]
  ring

lemma RW (i t : I) : ∑ j, R U V W i j * W t j = W (σ t) i := by
  rw [act U V W i (W t)]
  have wp (a : G) : ∑ j, dual W U j a * W t j = 1 - U t a := by
    simpa only [mul_comm] using D.wp t a
  have wq (a : G) : ∑ j, dual W V j a * W t j = 1 - V t a := by
    simpa only [mul_comm] using D.wq t a
  have ww (k : I) : ∑ j, W k j * W t j =
      1 + 7 * δ t k - δ (σ t) k - ∑ a, U t a * U k a - ∑ a, V t a * V k a := by
    simpa only [mul_comm] using D.ww t k
  have cancel (Y : I → G → ℤ) (hy : ∑ a, Y t a = 1) :
      (∑ k, W k i * ∑ a, Y t a * Y k a) = 1 - ∑ a, dual W Y i a * Y t a := by
    have h (a : G) : ∑ k, Y k a * W k i = 1 - dual W Y i a := by
      unfold dual; simp [mul_comm]
    simp_rw [mul_comm (W _ i)]
    rw [inner (Y t) Y (fun k => W k i)]
    simp only [h,mul_sub,sum_sub_distrib,mul_one,hy]
    simp only [mul_comm]
  simp only [D.wr,wp,wq,ww,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib]
  rw [cancel U (D.ur t), cancel V (D.vr t)]
  simp [D.pr,D.qr,D.wc,δ]
  ring

lemma norm (i : I) : ∑ j, R U V W i j * R U V W i j ≤ 1 := by
  rw [act U V W i (R U V W i)]
  have hp (a : G) : ∑ j, dual W U j a * R U V W i j = dual W V i a := by
    simpa only [mul_comm] using RP D i a
  have hq (a : G) : ∑ j, dual W V j a * R U V W i j = dual W U i a := by
    simpa only [mul_comm] using RQ D i a
  have hw (t : I) : ∑ j, W t j * R U V W i j = W (σ t) i := by
    simpa only [mul_comm] using RW D i t
  simp only [row D,diag D,hp,hq,hw,mul_zero,add_zero]
  have pn (a) : 0 ≤ dual W U i a := by rcases D.pb i a with h|h <;> omega
  have qn (a) : 0 ≤ dual W V i a := by rcases D.qb i a with h|h <;> omega
  have wn (t) : 0 ≤ W t i := by rcases D.wb t i with h|h <;> omega
  exact (sub_le_self _ (sum_nonneg fun t _ => mul_nonneg (wn t) (wn (σ t)))).trans
    ((sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (qn a) (pn a))).trans
    (sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (pn a) (qn a))))

lemma one (i : I) : ∃ j : I, ∀ k : I, R U V W i k = δ j k := by
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ k, R U V W i k ≠ 0 by rw [row D]; decide)
  have ht := norm D i
  rw [← add_sum_erase _ _ (mem_univ j)] at ht
  have hz : ∑ k ∈ univ.erase j, R U V W i k * R U V W i k = 0 := by
    have h : 0 < R U V W i j * R U V W i j := by rw [← sq]; exact sq_pos_of_ne_zero hj
    have h' : 0 ≤ ∑ k ∈ univ.erase j, R U V W i k * R U V W i k :=
      sum_nonneg fun _ _ => mul_self_nonneg _
    omega
  have hb (k : I) (hk : k ≠ j) : R U V W i k = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp hz k
      (mem_erase.mpr ⟨hk,mem_univ _⟩)
    exact mul_self_eq_zero.mp h
  refine ⟨j,fun k => ?_⟩
  by_cases h : k = j
  · subst k
    have e := row D i
    rw [sum_eq_single_of_mem j (mem_univ j) (fun k _ hk => hb k hk)] at e
    simpa [δ] using e
  simp [hb k h,δ,Ne.symm h]

end Reflect

open Reflect in
theorem Model.dualPerm {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ} (D : Model σ U V W) :
    ∃ τ : Equiv.Perm I, (∀ i, τ i ≠ i) ∧ (∀ i, τ (τ i) = i) ∧
      (∀ i a, dual W V i a = dual W U (τ i) a) ∧ (∀ i j, W (σ i) (τ j) = W i j) := by
  choose f hf using Reflect.one D
  have rev (i : I) : f (f i) = i := by
    have h := Reflect.symm (U:=U) (V:=V) (W:=W) i (f i)
    simp [hf,δ] at h
    exact h
  refine ⟨⟨f,f,rev,rev⟩,?_,rev,?_,?_⟩
  · intro i
    simpa [hf,δ] using Reflect.diag D i
  · intro i a
    simpa [hf,δ] using (RP D i a).symm
  · intro i j
    simpa [hf,δ,D.ss] using RW D j (σ i)

end Pack50

end

section
-- Arc50

namespace Pack50
open Finset

structure ArcSystem where
  R : Fin 7 → Fin 7 → Finset (Fin 7 × Fin 7)
  src : ∀ {i j}, i ≠ j → ∀ a, ((R i j).filter (fun p => p.1 = a)).card = if a = i then 0 else 1
  tgt : ∀ {i j}, i ≠ j → ∀ a, ((R i j).filter (fun p => p.2 = a)).card = if a = j then 0 else 1
  ne : ∀ {i j}, i ≠ j → ∀ {a b}, (a,b) ∈ R i j → a ≠ b
  rev : ∀ {i j}, i ≠ j → ∀ a b, (a,b) ∈ R i j ↔ (b,a) ∈ R j i
  dot : ∀ {i j k l}, i ≠ j → k ≠ l → (i,j) ≠ (k,l) →
      (R i j ∩ R k l).card = if i = k ∨ j = l ∨ (i = l ∧ j = k) then 0 else 1

end Pack50

end

section
-- Reindex50


namespace Pack50
open Finset
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
namespace ArcLabel

omit [Fintype I] [DecidableEq I] in
lemma onehot (A : I → G → ℤ) (hr : ∀ i, ∑ a, A i a = 1)
    (hb : ∀ i a, A i a = 0 ∨ A i a = 1) : ∃ f : I → G, ∀ i a, A i a = δ (f i) a := by
  have one (i : I) : ∃ x, ∀ a, A i a = δ x a := by
    have h1 : (univ.filter fun a => A i a = 1).card = 1 := by
      have hh := hr i
      have eq (a : G) : A i a = if A i a = 1 then 1 else 0 := by
        rcases hb i a with h|h <;> simp [h]
      rw [sum_congr rfl (fun a _ => eq a), sum_boole] at hh
      exact_mod_cast hh
    obtain ⟨x,hx⟩ := card_eq_one.mp h1
    refine ⟨x,fun a => ?_⟩
    have ha : A i a = 1 ↔ a = x := by
      have he := congrArg (fun s => a ∈ s) hx
      simpa using he
    unfold δ
    split_ifs with h
    · exact ha.mpr h.symm
    · exact (hb i a).resolve_right (mt ha.mp (Ne.symm h))
  choose f hf using one
  exact ⟨f,hf⟩

omit [Fintype G] in
lemma coord {x y : G} (h : ∀ a, δ x a = δ y a) : x = y := by
  by_contra bad
  simpa [δ,bad] using h y

lemma deltaDot (x y : G) : ∑ a, δ x a * δ y a = δ x y := by
  simp [δ]

omit [DecidableEq I] in
lemma relabel (M N : I → G → ℤ) (τ : Equiv.Perm I) (e : G ≃ Fin 7)
    (hs : ∀ i, τ (τ i) = i) (hm : ∀ i a, M (τ i) a = N i a)
    (hr : ∀ i, ∑ a, M i a = 1) (hb : ∀ i a, M i a = 0 ∨ M i a = 1)
    (hr' : ∀ i, ∑ a, N i a = 1) (hb' : ∀ i a, N i a = 0 ∨ N i a = 1)
    (hp : ∀ a b, ∑ i, M i a * N i b = 1 - δ a b) :
    ∃ f : I → Fin 7 × Fin 7,
    (∀ i a, M i a = δ (f i).1 (e a)) ∧ (∀ i a, N i a = δ (f i).2 (e a)) ∧
    (∀ i, f (τ i) = (f i).swap) ∧ Function.Injective f ∧ (∀ i, (f i).1 ≠ (f i).2) ∧
    (∀ a b, a ≠ b → ∃ i, f i = (a,b)) := by
  obtain ⟨u, hu⟩ := onehot M hr hb
  obtain ⟨v, hv⟩ := onehot N hr' hb'
  let f := fun i => (e (u i),e (v i))
  have eq (a b : Fin 7) : (univ.filter fun i => f i = (a,b)).card = if a = b then 0 else 1 := by
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    have he := hp a b
    have key (i : I) : M i a * N i b = if f i = (e a,e b) then 1 else 0 := by
      simp only [f,hu,hv,δ,Prod.mk.injEq,Equiv.apply_eq_iff_eq]
      split_ifs <;> simp_all only [zero_mul,one_mul,mul_zero,and_self,not_true_eq_false]
    rw [sum_congr rfl (fun i _ => key i),sum_boole] at he
    by_cases h : a = b
    · simp [δ,h] at he ⊢; exact he
    · simp [δ,h] at he ⊢; exact he
  have hvu (i : I) : u (τ i) = v i := coord fun a => by rw [← hu,← hv,hm]
  have hne (i : I) : (f i).1 ≠ (f i).2 := by
    intro h
    have ht := eq (f i).1 (f i).2
    rw [ite_eq_left h,card_eq_zero] at ht
    have hi : i ∈ univ.filter (fun j => f j = ((f i).1,(f i).2)) := by simp
    simp [ht] at hi
  refine ⟨f,fun i a => by simp [hu,f,δ],fun i a => by simp [hv,f,δ],?_,?_,hne,?_⟩
  · intro i
    simp only [f,Prod.swap_prod_mk,hvu]
    rw [← hvu (τ i),hs]
  · intro i j h
    have ht := eq (f i).1 (f i).2
    rw [ite_eq_right (hne i)] at ht
    obtain ⟨x,hx⟩ := card_eq_one.mp ht
    have hh (z) : f z = f i ↔ z = x := by
      have he := congrArg (fun s => z ∈ s) hx
      simpa using he
    exact ((hh i).mp rfl).trans ((hh j).mp h.symm).symm
  · intro a b hab
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter (fun i => f i = (a,b))).card by rw [eq,ite_eq_right hab]; decide)
    exact ⟨i,(mem_filter.mp hi).2⟩

lemma slice {A B : Type} [DecidableEq B] (f : A → B) (hf : Function.Injective f)
    (s : Finset A) (p : B → Prop) [DecidablePred p] :
    ((s.image f).filter p).card = (s.filter fun a => p (f a)).card := by
  rw [filter_image,card_image_of_injective _ hf]

lemma count {A : Type} [Fintype A] (g : A → ℤ) (hg : ∀ i, g i = 0 ∨ g i = 1)
    (f : A → Fin 7) (a : Fin 7) :
    (((univ.filter fun i => g i = 1).filter fun i => f i = a).card : ℤ) = ∑ i, g i * δ (f i) a := by
  rw [filter_filter,← sum_boole]
  apply sum_congr rfl
  intro i _
  rcases hg i with h|h <;> simp [h,δ]

lemma overlap {A : Type} [Fintype A] [DecidableEq A] (g h : A → ℤ)
    (hg : ∀ i, g i = 0 ∨ g i = 1) (hh : ∀ i, h i = 0 ∨ h i = 1) :
    (((univ.filter fun i => g i = 1) ∩ (univ.filter fun i => h i = 1)).card : ℤ) = ∑ i, g i * h i := by
  rw [show (univ.filter fun i => g i = 1) ∩ (univ.filter fun i => h i = 1) =
      univ.filter (fun i => g i = 1 ∧ h i = 1) by ext; simp,← sum_boole]
  apply sum_congr rfl
  intro i _
  rcases hg i with u|u <;> rcases hh i with v|v <;> simp [u,v]

lemma axis {A : Type} [Fintype A] (g : A → ℤ) (hg : ∀ i, g i = 0 ∨ g i = 1)
    (f : A → Fin 7 × Fin 7) (hf : Function.Injective f) (t : Fin 7 × Fin 7 → Fin 7)
    (a b : Fin 7) (h : ∑ i, g i * δ (t (f i)) a = 1 - δ b a) :
    ((((univ.filter fun i => g i = 1).image f).filter fun x => t x = a).card) =
      if a = b then 0 else 1 := by
  rw [slice _ hf]
  have hh := (count g hg (fun i => t (f i)) a).trans h
  by_cases ab : a = b
  · simp [δ,ab] at hh ⊢; exact hh
  · simp [δ,ab,Ne.symm ab] at hh ⊢; exact hh

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
lemma sameAxis {M : I → G → ℤ} {e : G ≃ Fin 7} {f : I → Fin 7}
    (hf : ∀ i a, M i a = δ (f i) (e a)) (i j : I) :
    ∑ a, M i a * M j a = δ (f i) (f j) := by
  simp_rw [hf]
  exact (Equiv.sum_comp e (fun b => δ (f i) b * δ (f j) b)).trans (deltaDot _ _)

end ArcLabel
open ArcLabel
variable {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ}

theorem Model.toArc (D : Model σ U V W) : Nonempty ArcSystem := by
  obtain ⟨τ,_,hs,hp,hw⟩ := D.dualPerm
  let e := Fintype.equivFinOfCardEq D.gx
  obtain ⟨f,hu,hv,hf,fi,fn,fs⟩ := relabel U V σ e D.ss (fun i a => (D.mv i a).symm)
    D.ur D.ub D.vr D.vb D.uv
  obtain ⟨g,hm,hn,hg,gi,gn,_⟩ := relabel _ _ τ e hs (fun i a => (hp i a).symm) D.pr D.pb D.qr D.qb D.pq
  have pos : 0 < Fintype.card I := by rw [D.fi]; decide
  have : Nonempty I := Fintype.card_pos_iff.mp pos
  let z (i j : Fin 7) := Function.invFun f (i,j)
  have hz {i j : Fin 7} (hij : i ≠ j) : f (z i j) = (i,j) :=
    Function.invFun_eq (fs _ _ hij)
  let s (i : I) := univ.filter fun k => W i k = 1
  let R (i j : Fin 7) := (s (z i j)).image g
  have rev {i j a b : Fin 7} (hij : i ≠ j) (h : (a,b) ∈ R i j) : (b,a) ∈ R j i := by
    obtain ⟨k,hk,rfl'⟩ := mem_image.mp h
    have hi : z j i = σ (z i j) := fi (by rw [hz hij.symm,hf,hz hij];rfl)
    refine mem_image.mpr ⟨τ k,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [hg,rfl'];rfl⟩
    rw [hi,hw];exact (mem_filter.mp hk).2
  refine ⟨R,?_,?_,?_,fun hij _ _ => ⟨rev hij,rev hij.symm⟩,?_⟩
  · intro i j hij a
    obtain ⟨a,rfl⟩ := e.surjective a
    apply axis _ (D.wb _) g gi Prod.fst
    have h := D.wp (z i j) a
    simp_rw [hm,hu,hz hij] at h
    exact h
  · intro i j hij a
    obtain ⟨a,rfl⟩ := e.surjective a
    apply axis _ (D.wb _) g gi Prod.snd
    have h := D.wq (z i j) a
    simp_rw [hn,hv,hz hij] at h
    exact h
  · intro i j hij a b h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    have hne := gn k
    rw [hk] at hne
    exact hne
  · intro i j k l hij hkl hne
    have hz' : z i j ≠ z k l := fun h => hne (by rw [← hz hij,← hz hkl,h])
    have hs' : σ (z i j) = z k l ↔ i = l ∧ j = k := by
      rw [← fi.eq_iff,hf,hz hij,hz hkl,Prod.swap_prod_mk,Prod.mk.injEq,and_comm]
    have hh := D.ww (z i j) (z k l)
    rw [sameAxis (f:=fun i => (f i).1) hu,sameAxis (f:=fun i => (f i).2) hv,hz hij,hz hkl] at hh
    unfold R
    rw [← image_inter _ _ gi,card_image_of_injective _ gi]
    have he := (overlap _ _ (D.wb _) (D.wb _)).trans hh
    simp only [δ,hz',hs'] at he
    change ((s (z i j) ∩ s (z k l)).card : ℤ) = _ at he
    split_ifs at * <;> omega
end Pack50

end

section
-- NoArc50

/-! Eliminate seven rows of the arc system by bit-mask intersection tests.
Each row is one permutation between the two surviving six-sets, packed
in both directions. The seven pools are filtered recursively by compatibility. -/
namespace Pack50.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev V := Fin 7
abbrev E := V × V
abbrev Row := ℕ × ℕ

def bit (e : E) : ℕ := 2^(7*e.1.val + e.2.val)
def mask : List E → ℕ
  | [] => 0
  | e :: es => bit e ||| mask es

def getRow (L : List E) : Row := (mask L, mask (L.map Prod.swap))

def poses (i : V) : List V := (List.finRange 7).erase i

def reps (e : E) := (poses e.2).permutations'.map ((poses e.1).zip ·)

def swaps := ([2,3,4,5,6] : List V).flatMap fun i => (([2,3,4,5,6] : List V).filter (· < i)).map fun j => (i,j)

def ren (p : E) (v : V) := if p.1 = v then p.2 else if p.2 = v then p.1 else v

def minimal (L : List E) := swaps.all fun p => mask L ≤ mask (L.map (Prod.map (ren p) (ren p)))

def first := ((reps (0,1)).filter fun L => ((getRow L).1 &&& (getRow L).2 == 0) && minimal L).map getRow

def pool (e : E) : List Row := ((reps e).map getRow).filter fun r => r.1 &&& r.2 == 0

def test (x y : ℕ) (e f : E) : Bool :=
  let z := x &&& y
  if e.1 == f.1 || e.2 == f.2 then z == 0 else z != 0 && z &&& (z-1) == 0

def fits (e : E) (r : Row) (f : E) (s : Row) := test r.1 s.1 e f && test r.2 s.1 e.swap f

abbrev Pool := E × List Row

def prune (e : E) (r : Row) (p : Pool) : Pool := (p.1, p.2.filter (fits e r p.1))

def fail : ℕ → List Pool → Bool
| 0, _ => false
| _+1, [] => false
| n+1, p :: ps => p.2.all fun r => fail n (ps.map (prune p.1 r))

def rest : List E := [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2)]

def pools : List Pool := ((0,1),first) :: rest.map fun e => (e,pool e)

theorem checked : fail 7 pools = true := by decide +kernel

open Finset

def renumber (Z : ArcSystem) (g : Equiv.Perm V) : ArcSystem where
  R i j := (Z.R (g.symm i) (g.symm j)).map (g.prodCongr g).toEmbedding
  src := by
    intro i j h a
    rw [filter_map,card_map]
    have e : (fun p : E => p.1 = a) ∘ (g.prodCongr g).toEmbedding =
        fun p : E => p.1 = g.symm a := by
      funext p; exact propext g.eq_symm_apply.symm
    simp only [e, Z.src (g.symm.injective.ne h),Equiv.apply_eq_iff_eq]
  tgt := by
    intro i j h a
    rw [filter_map,card_map]
    have e : (fun p : E => p.2 = a) ∘ (g.prodCongr g).toEmbedding =
        fun p : E => p.2 = g.symm a := by
      funext p; exact propext g.eq_symm_apply.symm
    simp only [e, Z.tgt (g.symm.injective.ne h),Equiv.apply_eq_iff_eq]
  ne := by
    intro i j h a b hab he
    subst b
    rw [mem_map_equiv] at hab
    exact Z.ne (g.symm.injective.ne h) (a := g.symm a) (b := g.symm a) hab rfl
  rev := by
    intro i j h a b
    rw [mem_map_equiv,mem_map_equiv]
    exact Z.rev (g.symm.injective.ne h) (g.symm a) (g.symm b)
  dot := by
    intro i j k l hij hkl h
    have h' : (g.symm i,g.symm j) ≠ (g.symm k,g.symm l) := by simpa using h
    rw [← map_inter,card_map,Z.dot (g.symm.injective.ne hij) (g.symm.injective.ne hkl) h']
    simp

theorem mem_poses {a i : V} : a ∈ poses i ↔ a ≠ i := by
  rw [poses,(List.nodup_finRange 7).mem_erase_iff]; simp

theorem rep_exists (Z : ArcSystem) (i j : V) (h : i ≠ j) :
    ∃ L ∈ reps (i,j), L.toFinset = Z.R i j := by
  have hx (a : V) : ∃ b, ∀ c, (a,c) ∈ Z.R i j ↔ a ≠ i ∧ b = c := by
    have H := Z.src h a
    by_cases e : a = i
    · rw [ite_eq_left e,card_eq_zero] at H
      refine ⟨0,fun c => ?_⟩
      have hh : (a,c) ∉ (Z.R i j).filter (fun p => p.1 = a) := by simp [H]
      simpa [e] using hh
    rw [ite_eq_right e,card_eq_one] at H
    obtain ⟨⟨b,d⟩,hd⟩ := H
    have hb := (mem_filter.mp (show (b,d) ∈ _ from hd.symm ▸ mem_singleton_self (b,d))).2
    change b = a at hb; subst b
    refine ⟨d, fun c => ?_⟩
    have hc := congrArg (fun t : Finset E => (a,c) ∈ t) hd
    simpa [e,eq_comm] using Iff.of_eq hc
  choose f hf using hx
  have hy (b : V) : ∃ a, ∀ c, (c,b) ∈ Z.R i j ↔ b ≠ j ∧ a = c := by
    have H := Z.tgt h b
    by_cases e : b = j
    · rw [ite_eq_left e,card_eq_zero] at H
      refine ⟨0,fun c => ?_⟩
      have hh : (c,b) ∉ (Z.R i j).filter (fun p => p.2 = b) := by simp [H]
      simpa [e] using hh
    rw [ite_eq_right e,card_eq_one] at H
    obtain ⟨⟨a,d⟩,hd⟩ := H
    have hb := (mem_filter.mp (show (a,d) ∈ _ from hd.symm ▸ mem_singleton_self (a,d))).2
    change d = b at hb; subst d
    refine ⟨a, fun c => ?_⟩
    have hc := congrArg (fun t : Finset E => (c,b) ∈ t) hd
    simpa [e,eq_comm] using Iff.of_eq hc
  choose g hg using hy
  have aux (a : V) (ha : a ∈ poses i) : f a ≠ j ∧ g (f a) = a :=
    (hg _ _).mp ((hf _ _).mpr ⟨mem_poses.mp ha,rfl⟩)
  have nod (a : V) : (poses a).Nodup := (List.nodup_finRange 7).erase _
  have nf : ((poses i).map f).Nodup := (nod i).map_on fun a ha b hb e =>
    (aux a ha).2.symm.trans ((congrArg g e).trans (aux b hb).2)
  have pm : ((poses i).map f).Perm (poses j) := by
    rw [List.perm_ext_iff_of_nodup nf (nod j)]
    intro a
    rw [mem_poses,List.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩; exact (aux b hb).1
    · intro e
      have hh := (hf _ _).mp ((hg a (g a)).mpr ⟨e,rfl⟩)
      exact ⟨g a,mem_poses.mpr hh.1,hh.2⟩
  refine ⟨(poses i).zip ((poses i).map f), List.mem_map.mpr ⟨_,List.mem_permutations'.mpr pm,rfl⟩,?_⟩
  have ez := List.zip_map' (f := id) (g := f) (l := poses i)
  rw [List.map_id] at ez
  rw [ez]
  ext ⟨a,b⟩; simp [mem_poses,hf]

def pos (e : E) := 7*e.1.val + e.2.val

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
    simp [bit,pos,Nat.testBit_two_pow,or_and_right,exists_or]

theorem mask_ext {L M : List E} (h : L.toFinset = M.toFinset) : mask L = mask M := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff,mask_spec,mask_spec,h]

theorem inter_bits (L M : List E) (i : ℕ) :
    (mask L &&& mask M).testBit i = true ↔ ∃ e ∈ L.toFinset ∩ M.toFinset, pos e = i := by
  rw [Nat.testBit_and,Bool.and_eq_true,mask_spec,mask_spec]
  constructor
  · rintro ⟨⟨e,he,rfl⟩,f,hf,h⟩
    have := pos_inj h; subst f
    exact ⟨e,mem_inter.mpr ⟨he,hf⟩,rfl⟩
  · rintro ⟨e,h,rfl⟩
    exact ⟨⟨_,(mem_inter.mp h).1,rfl⟩,_,(mem_inter.mp h).2,rfl⟩

theorem inter_zero {L M : List E} (h : (L.toFinset ∩ M.toFinset).card = 0) :
    mask L &&& mask M = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bool.eq_iff_iff,inter_bits,card_eq_zero.mp h]; simp

theorem inter_one {L M : List E} (h : (L.toFinset ∩ M.toFinset).card = 1) :
    ∃ n : ℕ, mask L &&& mask M = 2^n := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  refine ⟨pos x,Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [Bool.eq_iff_iff,inter_bits,hx,Nat.testBit_two_pow]; simp

theorem reversed {Z : ArcSystem} {e : E} (h : e.1 ≠ e.2) {L : List E}
    (hL : L.toFinset = Z.R e.1 e.2) : (L.map Prod.swap).toFinset = Z.R e.2 e.1 := by
  ext ⟨a,b⟩
  rw [← Z.rev h b a,← hL]
  simp

theorem test_ok {Z : ArcSystem} {e f : E} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (hne : e ≠ f) (hnr : e.swap ≠ f) {L M : List E}
    (hL : L.toFinset = Z.R e.1 e.2) (hM : M.toFinset = Z.R f.1 f.2) :
    test (mask L) (mask M) e f = true := by
  have hn : ¬(e.1 = f.2 ∧ e.2 = f.1) := fun h => hnr (Prod.ext h.2 h.1)
  have hh := Z.dot he hf hne
  rw [← hL,← hM] at hh
  by_cases h : e.1 = f.1 ∨ e.2 = f.2
  · rw [ite_eq_left (by tauto)] at hh
    simp [test,inter_zero hh]
    tauto
  · rw [ite_eq_right (by tauto)] at hh
    obtain ⟨n,hn⟩ := inter_one hh
    push Not at h
    simp [test,h.1,h.2,hn]

theorem ok {Z : ArcSystem} {e : E} (h : e.1 ≠ e.2) {L : List E}
    (hL : L.toFinset = Z.R e.1 e.2) : (getRow L).1 &&& (getRow L).2 = 0 := by
  apply inter_zero
  rw [reversed h hL,hL,Z.dot h h.symm (fun eq => h (congrArg Prod.fst eq))]
  simp

def Rep (Z : ArcSystem) (e : E) (r : Row) := ∃ L : List E, L.toFinset = Z.R e.1 e.2 ∧ getRow L = r

theorem fits_ok {Z : ArcSystem} {e f : E} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (hne : e ≠ f) (hnr : e.swap ≠ f) {r s : Row} (hr : Rep Z e r) (hs : Rep Z f s) :
    fits e r f s = true := by
  obtain ⟨L,hL,rfl⟩ := hr
  obtain ⟨M,hM,rfl⟩ := hs
  exact Bool.and_eq_true_iff.mpr ⟨test_ok he hf hne hnr hL hM,
    test_ok (e := e.swap) he.symm hf hnr hne (reversed he hL) hM⟩

-- Among all arc systems choose a minimum first mask. Swapping any two
-- labels from 2..6 cannot decrease this number, leaving seven candidates.
theorem first_exists (Z : ArcSystem) : ∃ Y : ArcSystem, ∃ r ∈ first, Rep Y (0,1) r := by
  classical
  let P (n : ℕ) := ∃ Y : ArcSystem, ∃ L : List E, L.toFinset = Y.R 0 1 ∧ mask L = n
  have hh : ∃ n, P n := by
    obtain ⟨L,_,hL⟩ := rep_exists Z 0 1 (by decide)
    exact ⟨_,Z,L,hL,rfl⟩
  obtain ⟨Y,M,hM,hmask⟩ := Nat.find_spec hh
  obtain ⟨L,hrep,hL⟩ := rep_exists Y 0 1 (by decide)
  have hmin : minimal L = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have fix : ∀ q ∈ swaps, ren q 0 = 0 ∧ ren q 1 = 1 := by decide +kernel
    let g := Equiv.swap p.1 p.2
    have hg : ren p = g := by
      funext a; simp [g,Equiv.swap_apply_def,ren,eq_comm]
    have h0 : g.symm 0 = 0 := g.symm_apply_eq.mpr ((congrFun hg 0).symm.trans (fix p hp).1).symm
    have h1 : g.symm 1 = 1 := g.symm_apply_eq.mpr ((congrFun hg 1).symm.trans (fix p hp).2).symm
    simp only [decide_eq_true_eq]
    rw [mask_ext (hL.trans hM.symm), hmask]
    refine Nat.find_min' hh ⟨renumber Y g,_,?_,rfl⟩
    change ((L.map (Prod.map (ren p) (ren p))).toFinset = (Y.R (g.symm 0) (g.symm 1)).map _)
    rw [h0,h1,←hL,hg]
    ext a
    rw [List.mem_toFinset,List.mem_map,mem_map]
    simp only [List.mem_toFinset]; rfl
  refine ⟨Y,getRow L,?_,L,hL,rfl⟩
  exact List.mem_map.mpr ⟨L,List.mem_filter.mpr ⟨hrep,by simp [ok (e := (0,1)) (Z := Y) (by decide) hL,hmin]⟩,rfl⟩

def witness (Z : ArcSystem) (p : Pool) := p.1.1 ≠ p.1.2 ∧ ∃ r ∈ p.2, Rep Z p.1 r

theorem pool_witness (Z : ArcSystem) (e : E) (he : e.1 ≠ e.2) : witness Z (e,pool e) := by
  obtain ⟨L,hrep,hL⟩ := rep_exists Z e.1 e.2 he
  refine ⟨he,getRow L, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨L,hrep,rfl⟩,?_⟩,L,hL,rfl⟩
  exact beq_iff_eq.mpr (ok (e := e) (Z := Z) he hL)

def apart (e f : E) := e ≠ f ∧ e.swap ≠ f
instance (e f : E) : Decidable (apart e f) := by unfold apart; infer_instance

theorem survives (Z : ArcSystem) (n : ℕ) (ps : List Pool)
    (hw : ∀ p ∈ ps, witness Z p) (hd : (ps.map Prod.fst).Pairwise apart) : fail n ps = false := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      obtain ⟨hp,r,hr,hR⟩ := hw p (by simp)
      rw [List.map_cons,List.pairwise_cons] at hd
      rw [fail,Bool.eq_false_iff]
      intro h
      have h' := List.all_eq_true.mp h r hr
      apply Bool.false_ne_true
      refine (ih _ ?_ ?_).symm.trans h'
      · intro z hz
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
        obtain ⟨hf,s,hs,hS⟩ := hw q (by simp [hq])
        obtain ⟨hne,hnr⟩ := hd.1 q.1 (List.mem_map.mpr ⟨q,hq,rfl⟩)
        exact ⟨hf,s,List.mem_filter.mpr ⟨hs,fits_ok hp hf hne hnr hR hS⟩,hS⟩
      · rw [List.map_map]; exact hd.2

end Pack50.Search

namespace Pack50
open Search

theorem noArc (Z : ArcSystem) : False := by
  obtain ⟨Y,r,hr,hR⟩ := first_exists Z
  have hw : ∀ p ∈ pools, witness Y p := by
    intro p hp
    obtain h | h := List.mem_cons.mp hp
    · subst p; exact ⟨by decide,r,hr,hR⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact pool_witness Y e ((show ∀ e ∈ rest, e.1 ≠ e.2 by decide +kernel) e he)
  have hd : (pools.map Prod.fst).Pairwise apart := by
    change ((0,1) :: rest).Pairwise apart
    decide +kernel
  exact Bool.false_ne_true ((survives Y 7 pools hw hd).symm.trans checked)
end Pack50
#print axioms Pack50.noArc

end



theorem s50_12_7 : CWBounds.UpperBound 50 12 7 56 := by
  apply Pack50.reduce
  intro I G _ _ _ _ σ U V W h
  obtain ⟨Z⟩ := h.toArc
  exact Pack50.noArc Z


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

theorem solution : CWBounds.UpperBound 51 12 8 357 := by
  apply CWJohnson.j1 (u:=56) _ (by decide)
  exact s50_12_7
#print axioms solution
