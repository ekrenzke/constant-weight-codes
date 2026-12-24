import FourDet
namespace P58.Four
open Finset Plan.Tiny
set_option maxHeartbeats 5000000

def edges (f : Fin 4 → Fin 4 → ℕ) : Edges :=
  ⟨f 1 2, f 0 2, f 0 1, f 0 3, f 1 3, f 2 3⟩

theorem rsum (Z : Plan 4) (i : Fin 4) :
    336 * (∑ j, Z.S i j) = 2240 - (280 * (Z.d i : ℚ) + 280 * ∑ j, (Z.g i j : ℚ) + 40 * ∑ j, (Z.a i j : ℚ)) := by
  have ht : (∑ j, (Z.d j : ℚ)) = 8 := by exact_mod_cast Z.tot
  have hh (j : Fin 4) : Z.S i j = (Z.d i:ℚ)*Z.d j/6 +
      (if i=j then ((7 - (Z.d i : ℚ)) - (2 + 7 * (Z.d i : ℚ) - ∑ t, (Z.g i t : ℚ)) / 6 +
      (∑ t, (Z.a i t : ℚ)) / 42 + (∑ t, (Z.b i t : ℚ)) / 48) else 0) -
      (Z.g i j : ℚ) - (Z.a i j : ℚ) / 7 - (Z.b i j : ℚ) / 48 := by
    by_cases h : i = j
    · subst j; simp [Plan.S,Z.gd,Z.ad,Z.bd]
    · simp [Plan.S,h]; ring
  simp only [hh,sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum,ht,sum_ite_eq,mem_univ,ite_true]
  ring

theorem rows (Z : Plan 4) (i : Fin 4) (g a : ℕ) (hg : ∑ j, Z.g i j = g) (ha : ∑ j, Z.a i j = a)
    (h : 0 < row (Z.d i) g a) : 336 * (∑ j, Z.S i j) = row (Z.d i) g a := by
  unfold row at *
  rw [rsum,Nat.cast_sub (by omega),← hg,← ha]
  push_cast
  rfl

theorem diags (Z : Plan 4) (i : Fin 4) (g a b c t x : ℕ)
    (hg : ∑ j, Z.g i j = g) (ha : ∑ j, Z.a i j = a) (hb : ∑ j, Z.b i j = b+c)
    (h : 0 < diag t (Z.d i) g a x) :
    336*t*Z.S i i-(x:ℚ)*x = (↑(diag t (Z.d i) g a x + 7*t*b + 7*t*c) : ℚ) := by
  unfold diag at *
  rw [diagS,hg,ha,hb]
  simp only [Nat.cast_add,Nat.cast_sub (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp h)),diagZ]
  push_cast
  ring

theorem offs (Z : Plan 4) (i j : Fin 4) (hn : i ≠ j) (t x y : ℕ)
    (h : 0 < off t (Z.d i) (Z.d j) (Z.g i j) (Z.a i j) x y) :
    (x:ℚ)*y-336*t*Z.S i j = (↑(off t (Z.d i) (Z.d j) (Z.g i j) (Z.a i j) x y + 7*t*Z.b i j) : ℚ) := by
  unfold off at *
  rw [offS Z i j hn]
  simp only [Nat.cast_add,Nat.cast_sub (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp h)),offZ]
  push_cast
  ring

theorem sums (f : Fin 4 → Fin 4 → ℕ) (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2*(edges f).sum := by
  simp only [Fin.sum_univ_four,hd,hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2,Edges.sum,edges]
  omega

theorem total (Z : Plan 4) (G A : Edges) (hg : ∑ i, ∑ j, Z.g i j = 2*G.sum)
    (ha : ∑ i, ∑ j, Z.a i j = 2*A.sum) (h : 0 < 6720 - (560*G.sum+80*A.sum)) :
    336 * (∑ i, ∑ j, Z.S i j) = (↑(6720 - (560*G.sum+80*A.sum)) : ℚ) := by
  rw [Nat.cast_sub (by omega),mul_sum]
  simp only [rsum,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin]
  have ht := Z.tot
  have he := congrArg Nat.cast (α := ℕ) (β := ℚ) hg
  have hf := congrArg Nat.cast (α := ℕ) (β := ℚ) ha
  have hh := congrArg Nat.cast (α := ℕ) (β := ℚ) ht
  push_cast at he hf hh ⊢
  rw [he,hf,hh]; norm_num; ring

theorem remains (Z : Plan 4) (i : Fin 4) (g a b : ℕ)
    (hg : ∑ j, Z.g i j = g) (ha : ∑ j, Z.a i j = a) (hb : ∑ j, Z.b i j = b) :
    ∃ k, b + 2*k = remn (Z.d i) g a := by
  obtain ⟨k,hk⟩ := Z.rem i
  simp only [sum_add_distrib,hg,ha,hb] at hk
  exact ⟨k,by unfold remn; omega⟩

end P58.Four
namespace P58.Plan
open Finset Four
set_option maxHeartbeats 5000000

theorem small4 (Z : Plan 4) : ¬ Z.Valid := by
  let G := edges Z.g
  let A := edges Z.a
  let B := edges Z.b
  let W := raw (Z.d 0) (Z.d 1) (Z.d 2) G A
  have hg : ∑ i, ∑ j, Z.g i j = 2*G.sum := sums _ Z.gs Z.gd
  have ha : ∑ i, ∑ j, Z.a i j = 2*A.sum := sums _ Z.asy Z.ad
  have hx : Z.X = A.sum := by unfold X; omega
  have hb := Z.bound
  have hc := Z.count
  simp only [sum_add_distrib,← mul_sum,hg,ha] at hc
  have hs := passed G A (Z.pos 0) (Z.sorted (show (0:Fin 4) ≤ 1 by decide))
    (Z.sorted (show (1:Fin 4) ≤ 2 by decide)) (Z.sorted (show (2:Fin 4) ≤ 3 by decide))
    (by simpa [Fin.sum_univ_four] using Z.tot)
    ⟨Z.gg _ _,Z.gg _ _,Z.gg _ _,Z.gg _ _,Z.gg _ _,Z.gg _ _⟩ (by omega) (by omega)
  have h : 0 < W.d ∧ 0 < W.e ∧ 0 < W.f ∧ 0 < W.g ∧ 0 < W.h ∧ 0 < W.i ∧
      0 < W.x ∧ 0 < W.y ∧ 0 < W.z ∧ 0 < W.t ∧ outer W := by
    simpa only [trial,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hs
  obtain ⟨hd,he,hf,hu,hv,hw,hX,hY,hZ,ht,ho⟩ := h
  have g0 : ∑ j, Z.g 0 j = G.x := by
    simp only [Fin.sum_univ_four,Z.gd,G,edges,Edges.x]; omega
  have a0 : ∑ j, Z.a 0 j = A.x := by
    simp only [Fin.sum_univ_four,Z.ad,A,edges,Edges.x]; omega
  have b0 : ∑ j, Z.b 0 j = B.x := by
    simp only [Fin.sum_univ_four,Z.bd,B,edges,Edges.x]; omega
  have g1 : ∑ j, Z.g 1 j = G.y := by
    simp only [Fin.sum_univ_four,Z.gd,Z.gs 1 0,G,edges,Edges.y]; omega
  have a1 : ∑ j, Z.a 1 j = A.y := by
    simp only [Fin.sum_univ_four,Z.ad,Z.asy 1 0,A,edges,Edges.y]; omega
  have b1 : ∑ j, Z.b 1 j = B.y := by
    simp only [Fin.sum_univ_four,Z.bd,Z.bs 1 0,B,edges,Edges.y]; omega
  have g2 : ∑ j, Z.g 2 j = G.z := by
    simp only [Fin.sum_univ_four,Z.gd,Z.gs 2 0,Z.gs 2 1,G,edges,Edges.z]; omega
  have a2 : ∑ j, Z.a 2 j = A.z := by
    simp only [Fin.sum_univ_four,Z.ad,Z.asy 2 0,Z.asy 2 1,A,edges,Edges.z]; omega
  have b2 : ∑ j, Z.b 2 j = B.z := by
    simp only [Fin.sum_univ_four,Z.bd,Z.bs 2 0,Z.bs 2 1,B,edges,Edges.z]; omega
  refine blocked Z W B hd he hf ho (remains Z 0 _ _ _ g0 a0 b0)
    (remains Z 1 _ _ _ g1 a1 b1) (remains Z 2 _ _ _ g2 a2 b2) (by omega) ?_
    (rows Z 0 _ _ g0 a0 hX) (rows Z 1 _ _ g1 a1 hY) (rows Z 2 _ _ g2 a2 hZ)
    (total Z G A hg ha ht) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [W,raw,hx]
  · exact diags Z 0 _ _ (B.v+B.w) B.l W.t W.x g0 a0 b0 hd
  · exact diags Z 1 _ _ (B.u+B.w) B.m W.t W.y g1 a1 b1 he
  · exact diags Z 2 _ _ (B.u+B.v) B.n W.t W.z g2 a2 b2 hf
  · exact offs Z 1 2 (by decide) W.t W.y W.z hu
  · exact offs Z 0 2 (by decide) W.t W.x W.z hv
  · exact offs Z 0 1 (by decide) W.t W.x W.y hw

#print axioms small4
