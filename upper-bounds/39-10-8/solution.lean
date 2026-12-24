import CWBounds

/-! Nonexistence of a 43-block linear 6-uniform hypergraph on 37 vertices. -/

namespace Pack37
open Finset

section Common
variable {P : Type} [DecidableEq P]

abbrev z (s : Finset P) : ℤ := s.card

def inc (s : Finset P) (i : P) : ℤ := if i ∈ s then 1 else 0

def δ (i j : P) : ℤ := if i = j then 1 else 0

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
  size : ∀ {A}, A ∈ C → z A = 6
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

theorem Pack.co_sum (p : Pack C) (i : P) : ∑ j, co C i j = deg C i * 6 := by
  unfold co deg
  rw [sum_comm, sum_mul]
  exact sum_congr rfl (fun T hT => by rw [← mul_sum, sum_inc_all, p.size hT])

theorem Pack.deg_le (p : Pack C) (hn : Fintype.card P = 37) (i : P) : deg C i ≤ 7 := by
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
  points : Fintype.card P = 37
  blocks : z C = 43
  degree : ∀ i, deg C i = 7 - δ x i

theorem Pack.deficient (p : Pack C) (hn : Fintype.card P = 37) (hb : 43 ≤ z C) :
    ∃ x, Full C x := by
  have tot : ∑ i, deg C i = z C * 6 := by
    unfold deg
    rw [sum_comm]
    calc
      _ = ∑ _T ∈ C, (6:ℤ) := sum_congr rfl (fun T hT => by rw [sum_inc_all, p.size hT])
      _ = _ := by simp [z]
  have rem : ∑ i, (7 - deg C i) = 37 * 7 - z C * 6 := by
    rw [sum_sub_distrib, tot, sum_const, card_univ, hn]; norm_num
  have dp : ∀ i ∈ (univ : Finset P), 0 ≤ 7 - deg C i :=
    fun i _ => sub_nonneg.mpr (p.deg_le hn i)
  have := sum_nonneg dp
  obtain ⟨x,_,h⟩ := one_indicator dp (by omega)
  exact ⟨x, p, hn, by omega, fun i => by have := h i (mem_univ i); omega⟩

end Pack37

/-! The leave. H is written L C x. -/
namespace Pack37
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

theorem inc_L (i j : P) : inc (L C i) j = 1 + (6 - δ x i) * δ i j - co C i j := by
  by_cases h : i = j
  · subst j; rw [co_self, p.degree, inc_of_not (not_L C i)]; simp [δ]; omega
  · have := p.co_le h
    have := co_nonneg C i j
    simp [inc, mem_L, δ, h]; split <;> omega

theorem co_eq (i j : P) : co C i j = 1 + (6 - δ x i) * δ i j - inc (L C i) j := by
  rw [p.inc_L]; ring

theorem L_size (i : P) : z (L C i) = 1 + 5 * δ x i := by
  rw [← sum_inc_all]
  simp only [p.inc_L]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, sumδ,
    inc_of_mem (mem_univ i), p.co_sum, p.degree, card_univ, p.points]
  norm_num; ring

theorem H_size : z (L C x) = 6 := by rw [p.L_size]; simp [δ]

theorem F_size : z (F C x) = 30 := by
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
end Pack37

/-! Disjointness graph and common neighbor identity. -/
namespace Pack37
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
    inc (N C A) B = 1 + 5 * δ A B - z (A ∩ B) := by
  by_cases h : A = B
  · subst B; rw [inc_of_not (p.N_not hA), inter_self, p.size hA]; simp [δ]
  · have h1 := p.linear hA hB h
    simp only [inc, mem_N, hB, true_and, δ, ite_eq_right h]
    unfold z at *; split <;> omega

theorem N_size (hA : A ∈ C) : z (N C A) = 6 + inc A x := by
  have hr : ∑ T ∈ C, z (A ∩ T) = 6*7 - inc A x := by
    simp_rw [← sum_inc]
    rw [sum_comm]
    change ∑ i ∈ A, deg C i = _
    simp_rw [p.degree]
    rw [sum_sub_distrib, sum_const, sumδ, nsmul_eq_mul]
    change z A * _ - _ = _
    rw [p.size hA]
  calc
    z (N C A) = ∑ T ∈ C, inc (N C A) T := by rw [sum_inc, inter_eq_right.mpr N_sub]
    _ = ∑ T ∈ C, (1 + 5 * δ A T - z (A ∩ T)) := sum_congr rfl (fun _ h => p.N_inc hA h)
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, sumδ, inc_of_mem hA,
        nsmul_eq_mul, hr]
      have := p.blocks; unfold z at *; omega

theorem N_deg (hA : A ∈ C) (i : P) :
    deg (N C A) i = 1 - δ x i - inc A i + δ x i * inc A i + k C i A := by
  have hr : ∑ T ∈ C, z (A ∩ T) * inc T i = 6 + (6-δ x i) * inc A i - k C i A := by
    calc
      _ = ∑ T ∈ C, ∑ j ∈ A, inc T i * inc T j := sum_congr rfl (fun T _ => by
        rw [← mul_sum, sum_inc, mul_comm])
      _ = ∑ j ∈ A, co C i j := sum_comm
      _ = _ := by
        simp_rw [p.co_eq]
        rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, sumδ, k_sum,
          nsmul_eq_mul, mul_one]
        exact congrArg (fun a => a + (6-δ x i) * inc A i - k C i A) (p.size hA)
  calc
    _ = ∑ T ∈ C, inc (N C A) T * inc T i := (sum_inc_mul N_sub _).symm
    _ = ∑ T ∈ C, (inc T i + 5 * (δ A T * inc T i) - z (A ∩ T) * inc T i) :=
      sum_congr rfl (fun T hT => by rw [p.N_inc hA hT]; ring)
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sumδmul hA, hr]
      change deg C i + _ - _ = _
      rw [p.degree]; ring

theorem N_deg_x (hA : A ∈ C) : deg (N C A) x = k C x A := by
  rw [p.N_deg hA]; simp [δ]

theorem common_eq (hA : A ∈ C) (hB : B ∈ C) (h : A ≠ B) :
    common C A B = 5 + inc A x + inc B x - inc A x * inc B x - 4 * z (A ∩ B) - m C A B := by
  have hr : ∑ T ∈ N C B, z (A ∩ T) =
      6 - inc A x - z (A ∩ B) + inc A x * inc B x + m C A B := by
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
    _ = ∑ T ∈ N C B, (1 + 5 * δ A T - z (A ∩ T)) :=
      sum_congr rfl (fun _ hT => p.N_inc hA (N_sub hT))
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum,
        sumδ, p.N_inc hB hA, hr, inter_comm B A]
      have := p.N_size hB
      rw [show δ B A = 0 from ite_eq_right h.symm]
      unfold z at *; omega

theorem common_N (hA : A ∈ C) (h : B ∈ N C A) :
    common C A B = 5 + inc A x + inc B x - inc A x * inc B x - m C A B := by
  have hn : A ≠ B := fun e => p.N_not hA (by rwa [← e] at h)
  rw [p.common_eq hA (N_sub h) hn, (mem_N.mp h).2, mul_zero, sub_zero]

end Full
end Pack37

/-! Degree sums in neighborhoods. -/
namespace Pack37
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
    ∑ T ∈ N C A, k C i T = 2 + 10 * δ x i + (k C x A - 2) * inc (L C x) i := by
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
    ∑ T ∈ N C A, m C A T = 12 + 10 * inc A x + (k C x A - 2) * k C x A := by
  unfold m
  rw [sum_comm]
  calc
    _ = ∑ i ∈ A, (2 + 10 * δ x i + (k C x A - 2) * inc (L C x) i) :=
      sum_congr rfl (fun _ hi => p.N_sum_k hA hi)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        ← mul_sum, sumδ, k_sum]
      have := p.size hA; unfold z at *; omega

theorem N_sum_common (hA : A ∈ C) :
    ∑ T ∈ N C A, common C A T =
      (6 + inc A x) * (5 + inc A x) + k C x A - inc A x * k C x A -
        (12 + 10 * inc A x + (k C x A - 2) * k C x A) := by
  calc
    _ = ∑ T ∈ N C A, (5 + inc A x + inc T x - inc A x * inc T x - m C A T) :=
      sum_congr rfl (fun _ hT => p.common_N hA hT)
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, p.N_sum_m hA]
      change z (N C A) * _ + deg (N C A) x - _ * deg (N C A) x - _ = _
      rw [p.N_size hA, p.N_deg_x hA]

end Full
end Pack37

/-! Clique partitions on six vertices. -/
namespace Pack37
open Finset

/-- A partition of 6 objects, with sum of squares between 24 and 26, has parts 5 and 1. -/
theorem partition6 {P : Type} [DecidableEq P] (s : Finset P) (R : P → Finset P)
    (hs : z s = 6) (hsu : ∀ i ∈ s, R i ⊆ s) (hr : ∀ i ∈ s, i ∈ R i)
    (hcl : ∀ i ∈ s, ∀ j ∈ s, ∀ a ∈ R i, a ∈ R j → j ∈ R i)
    (hlo : 24 ≤ ∑ i ∈ s, z (R i)) (hhi : ∑ i ∈ s, z (R i) ≤ 26) :
    ∑ i ∈ s, z (R i) = 26 ∧ ∀ i ∈ s, z (R i) = 1 ∨ z (R i) = 5 := by
  have pos : ∀ i ∈ s, 1 ≤ z (R i) := fun i hi => by
    have := card_pos.mpr (show (R i).Nonempty from ⟨i,hr i hi⟩); unfold z; omega
  have eq : ∀ i ∈ s, ∀ j ∈ R i, R j = R i := by
    intro i hi j hj
    have hj' := hsu i hi hj
    have hi' := hcl j hj' i hi j (hr j hj') hj
    ext a
    exact ⟨fun h => hcl i hi a (hsu j hj' h) j hj (hcl a (hsu j hj' h) j hj' a (hr a (hsu j hj' h)) h),
      fun h => hcl j hj' a (hsu i hi h) i hi' (hcl a (hsu i hi h) i hi a (hr a (hsu i hi h)) h)⟩
  have lb (i : P) (hi : i ∈ s) : 6 + (z (R i) - 1) * z (R i) ≤ ∑ j ∈ s, z (R j) := by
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
      ∑ j ∈ s, z (R j) ≤ 6 * (6-z (R i)) + (2*z (R i)-6) * z (R i) := by
    calc
      _ ≤ ∑ j ∈ s, (6-z (R i) + (2*z (R i)-6) * inc (R i) j) := by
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
  have part (i : P) (hi : i ∈ s) : z (R i) = 1 ∨ z (R i) = 5 := by
    have h1 := pos i hi
    have h2 := (lb i hi).trans hhi
    have h3 := hlo.trans (ub i hi)
    have h4 : z (R i) ≤ 6 := by rw [← hs]; exact_mod_cast card_le_card (hsu i hi)
    generalize z (R i) = n at h1 h2 h3 h4 ⊢
    interval_cases n <;> norm_num at *
  refine ⟨?_,part⟩
  obtain ⟨i,hi,h5⟩ : ∃ i ∈ s, z (R i) = 5 := by
    by_contra! h
    have he : ∑ j ∈ s, z (R j) = ∑ _j ∈ s, (1:ℤ) :=
      sum_congr rfl (fun j hj => (part j hj).resolve_right (h j hj))
    rw [sum_const, nsmul_eq_mul, mul_one] at he
    unfold z at *; omega
  have := lb i hi
  rw [h5] at this; omega

end Pack37

/-! Local cliques for k = 0 or 1. -/
namespace Pack37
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
  have forward : 2 ≤ 5 + inc B x + inc T x - inc B x * inc T x -
      4 * z (B ∩ T) - m C B T := by rw [← p.common_eq hb ht hne]; exact h2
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
    k C x A = 1 ∧ ∀ B ∈ N C A, common C A B = 0 ∨ common C A B = 4 := by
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
  have htot : ∑ B ∈ N C A, z (R B) = 24 + k C x A * (3 - k C x A) := by
    calc
      _ = ∑ B ∈ N C A, (common C A B + 1) := sum_congr rfl size
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, p.N_sum_common hA, inc_of_not ha]
        change _ + z (N C A) = _
        rw [hs]; ring
  have htot' : ∑ B ∈ N C A, z (R B) = 24 + 2 * k C x A := by
    rcases hk with h|h <;> rw [htot,h] <;> norm_num
  obtain ⟨h26,parts⟩ := partition6 _ R hs hsu hr hcl (by omega) (by omega)
  exact ⟨by omega, fun B hB => by have := parts B hB; rw [size B hB] at this; omega⟩

theorem k_at_least (hA : A ∈ C) (ha : x ∉ A) : 1 ≤ k C x A := by
  by_contra! h
  have h0 : k C x A = 0 := by have := k_nonneg C x A; omega
  have hd : ∑ B ∈ N C A, inc B x = 0 := (p.N_deg_x hA).trans h0
  have hu := (sum_eq_zero_iff_of_nonneg (fun B _ => inc_nonneg B x)).mp hd
  have hh := p.local_cliques hA ha (Or.inl h0) (fun B hB hb => by
    have := hu B hB; rw [inc_of_mem hb] at this; omega)
  omega

theorem zero_or_four (hA : A ∈ C) (ha : k C x A = 1) (hB : B ∈ N C A) :
    common C A B = 0 ∨ common C A B = 4 := by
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
end Pack37

/-! Forcing the H block and exceptional disjoint pairs. -/
namespace Pack37
open Finset
variable {P : Type} [DecidableEq P] [Fintype P] {C : Finset (Finset P)}
  {A B : Finset P} {x i j : P}

namespace Full
variable (p : Full C x)
include p

theorem deg_x : deg C x = 6 := by rw [p.degree]; simp [δ]

theorem k_tot : ∑ A ∈ C, k C x A = 42 := by
  simp_rw [k, ← sum_inc]
  rw [sum_comm]
  calc
    ∑ i ∈ L C x, deg C i = ∑ _i ∈ L C x, (7:ℤ) := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [p.degree,show δ x i = 0 from ite_eq_right (mem_L.mp hi).1, sub_zero]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; have := p.H_size; unfold z at *; omega

theorem k_sq_tot : ∑ A ∈ C, k C x A * k C x A = 72 := by
  have hrow (i : P) (hi : i ∈ L C x) : ∑ j ∈ L C x, co C i j = 12 := by
    have he : ∑ j ∈ L C x, co C i j = ∑ j ∈ L C x, (1 + 6 * δ i j) := by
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
    _ = ∑ _i ∈ L C x, (12:ℤ) := sum_congr rfl hrow
    _ = _ := by rw [sum_const,nsmul_eq_mul]; have := p.H_size; unfold z at *; omega

theorem H_block : L C x ∈ C := by
  by_contra hh
  have hi : ∀ A ∈ C, k C x A * k C x A ≤ 6 * k C x A - 5 + 5 * inc A x := by
    intro A hA
    by_cases h : x ∈ A
    · rw [k_zero hA h, inc_of_mem h]; norm_num
    · have h1 := p.k_at_least hA h
      have h2 : k C x A ≤ 5 := by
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
    ∃ B ∈ N C A, k C x B = 1 ∧ m C A B = 6 := by
  have hn := p.N_size hA
  rw [inc_of_mem hx] at hn
  have ht := p.N_sum_common hA
  rw [inc_of_mem hx, k_zero hA hx] at ht
  by_contra! hh
  have hlow : ∀ B ∈ N C A, 4 - 4 * δ (L C x) B ≤ common C A B := by
    intro B hB
    by_cases he : B = L C x
    · subst B; simp [δ,common,z]
    · have h1 := p.k_one (N_sub hB) (N_avoid hB hx) he
      have h4 := p.zero_or_four (N_sub hB) h1 (N_symm hA hB)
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
end Pack37

/-! Identifying exceptional blocks via the matching. -/
namespace Pack37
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

theorem X_size : z (X C x) = 6 := by simpa [deg,inc,X,z] using p.deg_x

theorem split_block (hA : A ∈ C) :
    (∑ i : ↥(F C x), inc A i) + k C x A + inc A x = 6 := by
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

theorem all_mates (h : A ∈ X C x) (hk : k C x B = 1) (hm : m C A B = 6)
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

theorem X_col (h : A ∈ X C x) : ∑ i : ↥(F C x), inc A i = 5 := by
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
end Pack37

/-! Incidence data for the determinant argument. -/
namespace Pack37
open Finset

structure Model {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    (σ : Equiv.Perm I) (U V : I → G → ℤ) (W : I → I → ℤ) : Prop where
  fi : Fintype.card I = 30
  gx : Fintype.card G = 6
  sn : ∀ i, σ i ≠ i
  ss : ∀ i, σ (σ i) = i
  mv : ∀ i a, V i a = U (σ i) a
  ur : ∀ i, ∑ a, U i a = 1
  uu : ∀ a b, ∑ i, U i a * U i b = 5 * δ a b
  uv : ∀ a b, ∑ i, U i a * V i b = 1 - δ a b
  ww : ∀ i j, ∑ t, W i t * W j t =
    1 + 6 * δ i j - δ (σ i) j - ∑ a, U i a * U j a - ∑ a, V i a * V j a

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
    (∑ i : ↥(F C x), inc a.val i * inc b.val i) = 5 * δ a b := by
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
  have hf : (∑ a, f a) = 5 := by
    unfold f
    rw [sum_comm]
    simp_rw [← sum_mul, p.X_row, one_mul, (hE b).2.2]
    rw [Equiv.sum_comp σ (fun i => inc b.val i.val), p.X_col b.property]
  have hu : ∑ a, (1 - δ a b - f a) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, sumδ', inc_of_mem (mem_univ _),hf]
    simp; have := p.X_size; unfold z at *; omega
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun a _ => hl a)).mp hu a (mem_univ a))).symm

end Full
end Pack37

/-! Counting the residual columns, producing the model. -/
namespace Pack37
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
          fun i a => (hE a).2.2 i,p.X_row,p.XX,p.XE hE,?_⟩
  intro i j
  rw [hr (fun T => inc T i.val * inc T j.val),inc_of_not (mem_F.mp i.property).2,
      zero_mul,sub_zero]
  congr 2
  rw [show (∑ T ∈ C, inc T i.val * inc T j.val) = _ from p.co_eq i.val j.val,hL]
  rw [show δ x i.val = 0 from ite_eq_right (mem_F.mp i.property).1]
  simp only [δ,inc, mem_singleton,Subtype.ext_iff,sub_zero,eq_comm]

end Full
end Pack37

/-! Determinant identities in characteristic three. -/
namespace Pack37
open Finset Matrix

abbrev K := ZMod 3

def J (i j : Type) := Matrix.of (fun (_ : i) (_ : j) => (1:K))

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

section
variable {A B : Type}

theorem dbl (M : Matrix A B K) : M + M = -M := by
  have hd : ∀ a : K, a + a = -a := by decide
  ext i j
  exact hd _
end

theorem detJ (h : (Fintype.card I : K) = 0) :
    (1 + J I I).det = 1 ∧ (1 - J I I).det = 1 := by
  have h1 : J I I = J I Unit * J Unit I := by ext i j; simp [J,Matrix.mul_apply]
  have h2 : J Unit I * J I Unit = 0 := by ext i j; simp [J,Matrix.mul_apply,h]
  rw [h1,det_one_add_mul_comm,det_one_sub_mul_comm,h2]
  simp

theorem detM (h : Fintype.card I = 30) (σ : Equiv.Perm I) (hn : ∀ i, σ i ≠ i)
    (hs : ∀ i, σ (σ i) = i) : (-(σ.permMatrix K)).det = -1 := by
  have hσ : σ ^ 2 = 1 := by ext i; exact hs i
  have hi : IsEmpty ↥(Function.fixedPoints σ) := ⟨fun i => hn i i.property⟩
  rw [det_neg,det_permutation,Equiv.Perm.sign_of_pow_two_eq_one hσ,
      h,Fintype.card_eq_zero]
  norm_num

theorem detAB (hi : Fintype.card I = 30) (hg : Fintype.card G = 6) (A B : Matrix I G K)
    (hA : Aᵀ * A = -1 - J G G) (hB : Bᵀ * B = J G G) :
    (1 - A * Aᵀ).det = 1 ∧ (1 + B * Bᵀ).det = 1 ∧ (1 + J I I).det = 1 := by
  have hj := detJ (I := G) (by rw [hg]; decide)
  rw [det_one_sub_mul_comm,det_one_add_mul_comm B,hA,hB]
  refine ⟨?_,hj.1,(detJ (I := I) (by rw [hi]; decide)).1⟩
  have he : 1 - (-1 - J G G) = -(1 - J G G) := by
    rw [show 1 - (-1 - J G G) = 1 + 1 + J G G by abel,dbl]; abel
  rw [he,det_neg,hg,hj.2]
  decide

omit [DecidableEq G] in
theorem factor (M : Matrix I I K) (A B : Matrix I G K)
    (hab : Aᵀ * B = 0) (hma : M * A = A) (hmb : M * B = -B) (hmj : M * J I I = J I I)
    (haj : A * Aᵀ * J I I = -J I I) (hbj : B * Bᵀ * J I I = 0) :
    -M * (1 - A * Aᵀ) * (1 + B * Bᵀ) * (1 + J I I) =
      J I I - M + A * Aᵀ + B * Bᵀ := by
  have hz : A * Aᵀ * (B * Bᵀ) = 0 := by rw [Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,hab,Matrix.zero_mul,Matrix.mul_zero]
  rw [mul_sub,mul_one,Matrix.neg_mul M,← Matrix.mul_assoc M,hma,sub_neg_eq_add,
      mul_add _ _ (B * Bᵀ),mul_one,add_mul _ _ (B * Bᵀ),hz,add_zero,Matrix.neg_mul M,← Matrix.mul_assoc M,hmb,Matrix.neg_mul,
      neg_neg,mul_add,mul_one,add_mul _ _ (J I I),add_mul _ _ (J I I),hbj,haj,Matrix.neg_mul,hmj,← neg_add,dbl]
  abel

end Pack37

/-! Reduction of the incidence identities modulo three. -/
namespace Pack37
open Finset Matrix
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

theorem contradiction {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ}
    (h : Model σ U V W) : False := by
  let u := Matrix.of (fun i a => (U i a : K))
  let v := Matrix.of (fun i a => (V i a : K))
  let w := Matrix.of (fun i j => (W i j : K))
  let M := σ.permMatrix K
  have hf : (5:K) = -1 := by decide
  have hg : (6:K) = 0 := by decide
  have huu : uᵀ * u = -1 := by
    ext a b
    simp only [Matrix.mul_apply,transpose_apply,u,of_apply,← Int.cast_mul,← Int.cast_sum,
      h.uu]
    simp only [Int.cast_mul,Int.cast_ofNat,hf,Matrix.neg_apply,Matrix.one_apply]
    split <;> simp_all [δ]
  have hvv : vᵀ * v = -1 := by
    rw [← huu]; ext a b
    simp only [Matrix.mul_apply,transpose_apply,v,u,of_apply,h.mv]
    exact Equiv.sum_comp σ (fun i => (U i a : K) * U i b)
  have huv : uᵀ * v = J G G - 1 := by
    ext a b
    simp only [Matrix.mul_apply,transpose_apply,v,u,of_apply,← Int.cast_mul,← Int.cast_sum,
      h.uv,Int.cast_sub,Int.cast_one,Matrix.sub_apply,Matrix.one_apply,J,δ]
    split <;> simp
  have hvu : vᵀ * u = J G G - 1 := by
    simpa only [transpose_mul,transpose_transpose,transpose_sub,transpose_one,
      show (J G G)ᵀ = J G G from rfl] using congrArg transpose huv
  have hww : w * wᵀ = J I I - M - u * uᵀ - v * vᵀ := by
    ext i j
    simp only [Matrix.mul_apply,transpose_apply,w,v,u,of_apply,← Int.cast_mul,← Int.cast_sum,
      h.ww]
    simp only [Int.cast_sub,Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_ofNat,hg,
      zero_mul,add_zero,Matrix.sub_apply,J,δ,M,Equiv.Perm.permMatrix]
    simp [PEquiv.toMatrix,Matrix.mul_apply]
  have hju : u * J G I = J I I := by
    ext i j; simp [u,J,Matrix.mul_apply,← Int.cast_sum,h.ur]
  have hjv : v * J G I = J I I := by
    ext i j; simp [v,J,Matrix.mul_apply,← Int.cast_sum,h.mv,h.ur]
  have huj : uᵀ * J I I = - J G I := by
    rw [← hju,← Matrix.mul_assoc,huu,Matrix.neg_mul,Matrix.one_mul]
  have hvj : vᵀ * J I I = - J G I := by
    rw [← hjv,← Matrix.mul_assoc,hvv,Matrix.neg_mul,Matrix.one_mul]
  have hmu : M * u = v := by
    ext i a; simp [Matrix.mul_apply,u,v,h.mv,M,PEquiv.toMatrix]
  have hmv : M * v = u := by
    ext i a; simp [Matrix.mul_apply,u,v,h.mv,h.ss,M,PEquiv.toMatrix]
  have hmj : M * J I I = J I I := by rw [← hju,← Matrix.mul_assoc,hmu,hjv,hju]
  let A := u + v
  let B := u - v
  have ha : Aᵀ * A = -1 - J G G := by
    unfold A
    rw [transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,huu,huv,hvu,hvv]
    have hd := dbl (J G G); have he := dbl (1 : Matrix G G K)
    calc
      _ = (J G G + J G G) - (1 + 1) - (1 + 1) := by abel
      _ = _ := by rw [hd,he]; have := dbl (1 : Matrix G G K); rw [sub_neg_eq_add,sub_neg_eq_add,add_assoc,this]; abel
  have hb : Bᵀ * B = J G G := by
    unfold B
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,huu,huv,hvu,hvv]
    rw [show -1 - (J G G - 1) - (J G G - 1 - -1) = -(J G G + J G G) by abel,dbl,neg_neg]
  have hab : Aᵀ * B = 0 := by
    unfold A B
    rw [transpose_add,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,huu,huv,hvu,hvv]; abel
  have hma : M * A = A := by unfold A; rw [Matrix.mul_add,hmu,hmv,add_comm]
  have hmb : M * B = -B := by unfold B; rw [Matrix.mul_sub,hmu,hmv,neg_sub]
  have haj : A * Aᵀ * J I I = -J I I := by
    unfold A
    rw [Matrix.mul_assoc,transpose_add,Matrix.add_mul uᵀ,huj,hvj,← neg_add,dbl,neg_neg,
      Matrix.add_mul,hju,hjv,dbl]
  have hbj : B * Bᵀ * J I I = 0 := by
    unfold B
    rw [Matrix.mul_assoc,transpose_sub,Matrix.sub_mul uᵀ,huj,hvj,sub_self,Matrix.mul_zero]
  have hw : w * wᵀ = J I I - M + A * Aᵀ + B * Bᵀ := by
    unfold A B
    rw [hww,transpose_add,transpose_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
        Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,sub_eq_add_neg _ (v * vᵀ),
        sub_eq_add_neg _ (u * uᵀ),← dbl,← dbl (v * vᵀ)]
    abel
  rw [← factor M A B hab hma hmb hmj haj hbj] at hw
  obtain ⟨da,db,dj⟩ := detAB h.fi h.gx A B ha hb
  have hd := congrArg det hw
  rw [det_mul,det_transpose,det_mul,det_mul,det_mul,da,db,dj,detM h.fi σ h.sn h.ss,mul_one,mul_one,mul_one] at hd
  exact (by decide : ∀ x : K, x*x ≠ -1) w.det hd

end Pack37

open Pack37 Finset


namespace Lift37

def Bound (n w b : ℕ) := ∀ {P : Type} [DecidableEq P] [Fintype P], Fintype.card P = n →
  ∀ C : Finset (Finset P), (∀ A ∈ C, #A = w) →
    (∀ A ∈ C, ∀ B ∈ C, A ≠ B → #(A ∩ B) + 5 ≤ w) → #C ≤ b

theorem base : Bound 37 6 42 := by
  intro P d f n C size linear
  have p : Pack C := by
    refine ⟨fun h => by rw [z,size _ h]; norm_num,?_⟩
    intro A B ha hb hn
    have := linear A ha B hb hn
    unfold z; omega
  by_contra hz
  obtain ⟨x,h⟩ := p.deficient n (by unfold z; omega)
  obtain ⟨σ,U,V,W,m⟩ := h.model
  exact Pack37.contradiction m

theorem cw {n w b : ℕ} (h : Bound n w b) : CWBounds.UpperBound n 10 w b := by
  intro C code
  apply h (Fintype.card_fin _) C code.1
  intro A ha B hb hn
  have := code.1 A ha; have := code.1 B hb; have := code.2 A ha B hb hn
  have := card_union_le (A \ B) (B \ A)
  have := card_sdiff_add_card_inter A B
  have he := card_sdiff_add_card_inter B A
  rw [inter_comm] at he
  omega

theorem step {n w b : ℕ} (h : Bound n w b) : Bound (n+1) (w+1) ((n+1)*b/(w+1)) := by
  intro P d f hn C size linear
  have one (i : P) : #{A ∈ C | i ∈ A} ≤ b := by
    let Q := {j : P // j ≠ i}
    have hQ : Fintype.card Q = n := by
      simp [Q,Ne,Fintype.card_subtype_compl,hn]
    let S := C.filter (i ∈ ·)
    let r := Finset.subtype (fun j => j ≠ i)
    have hc (A : Finset P) (ha : i ∈ A) : #(r A) = #A - 1 := by
      have he : A.filter (fun j => j ≠ i) = A.erase i := by ext; simp [and_comm]
      rw [show #(r A) = _ from card_subtype _ _,he,card_erase_of_mem ha]
    have inj : Set.InjOn r ↑S := by
      intro A hA B hB he
      ext j
      by_cases hj : j = i
      · subst j; exact iff_of_true (mem_filter.mp hA).2 (mem_filter.mp hB).2
      simpa [r] using (show (⟨j,hj⟩ : Q) ∈ r A ↔ (⟨j,hj⟩ : Q) ∈ r B by rw [he])
    change #S ≤ b
    rw [← card_image_of_injOn inj]
    apply h hQ
    · intro a ha
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨hA,hi⟩ := mem_filter.mp hA
      rw [hc A hi,size A hA]; omega
    · intro a ha a' ha' hn
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha'
      obtain ⟨hA,hi⟩ := mem_filter.mp hA
      obtain ⟨hB,hj⟩ := mem_filter.mp hB
      have hi' := mem_inter.mpr ⟨hi,hj⟩
      have he : r A ∩ r B = r (A ∩ B) := by ext; simp [r]
      rw [he,hc _ hi']
      have := linear A hA B hB (fun he => hn (congrArg r he))
      have := card_pos.mpr ⟨i,hi'⟩
      omega
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  calc
    _ = ∑ A ∈ C, ∑ i : P, if i ∈ A then 1 else 0 := by simp [sum_congr rfl (fun A hA => size A hA)]
    _ = ∑ i : P, #{A ∈ C | i ∈ A} := by rw [sum_comm]; simp
    _ ≤ ∑ _ : P, b := sum_le_sum (fun i _ => one i)
    _ = _ := by simp [hn]

end Lift37

theorem solution : CWBounds.UpperBound 39 10 8 1111 := Lift37.cw (Lift37.step (Lift37.step Lift37.base))
