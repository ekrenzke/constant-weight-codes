import Profiles58
import Stats58
import Matching58
import Plan58
import Schur58
import Transfer58
open Finset
namespace P58.Design
variable (P : Design) {m : ℕ}
private theorem v_split (i : Pt) :
    (P.low ∩ P.gap i).card + (P.high ∩ P.gap i).card = 2 + 7 * P.d i := by
  have e := card_inter_add_card_sdiff (P.gap i) P.low
  rw [inter_comm, show P.gap i \ P.low = P.high ∩ P.gap i by ext; simp [high,and_comm],P.card_gap] at e
  exact e
private theorem v_high (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1)
    (i : Pt) (hi : i ∈ P.high) :
    (P.low ∩ P.gap i).card = 1 + if i ∈ P.iso then 1 else 0 := by
  have d : P.d i = 0 := by simpa [high,low] using hi
  have e := P.v_split i
  rw [inter_comm P.high,d] at e
  split
  · rename_i h'
    have hz : P.gap i ∩ P.high = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨ha,hb⟩ := mem_inter.mp hj
      exact (mem_sdiff.mp hb).2 ((mem_filter.mp h').2 ha)
    rw [hz,card_empty] at e; omega
  · rename_i h'
    have hz : 0 < (P.gap i ∩ P.high).card := by
      by_contra! hn
      apply h'
      apply mem_filter.mpr
      refine ⟨hi,?_⟩
      intro j hj
      by_contra hc
      exact not_lt.mpr hn (card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,mem_sdiff.mpr ⟨mem_univ _,hc⟩⟩⟩)
    have := h i hi; omega
private lemma v_swap (A B : Finset Pt) :
    ∑ i ∈ A, (B ∩ P.gap i).card = ∑ j ∈ B, (A ∩ P.gap j).card := by
  simp_rw [← filter_mem_eq_inter, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [P.symm_gap i j]
private lemma v_sum {T : Type} [AddCommMonoid T] (f : Fin m ≃ ↥P.low) (u : Pt → T) :
    ∑ i, u (f i) = ∑ j ∈ P.low, u j := by
  rw [← sum_coe_sort P.low u]; exact Equiv.sum_comp f fun x => u x.val
private lemma v_tot (f : Fin m ≃ ↥P.low) : ∑ i, P.d (f i) = 8 := by
  rw [P.v_sum f P.d, ← P.sum_d]
  exact sum_subset (subset_univ _) fun i _ h => by simpa [low] using h
private lemma v_count (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) :
    (∑ i ∈ P.low, (P.high ∩ P.gap i).card) = P.high.card + P.iso.card := by
  rw [v_swap,sum_congr rfl (P.v_high h),sum_add_distrib,sum_ite_mem]
  have e : P.high ∩ P.iso = P.iso := by ext; simp [iso]
  simp [e]
private lemma v_iso : (∑ i ∈ P.low, (P.iso ∩ P.gap i).card) = 2 * P.iso.card := by
  have q (i) (hi : i ∈ P.iso) : (P.low ∩ P.gap i).card = 2 := by
    rw [inter_eq_right.mpr (mem_filter.mp hi).2, P.twoGapHigh (mem_filter.mp hi).1]
  rw [v_swap,sum_congr rfl q,sum_const,smul_eq_mul,mul_comm]
private lemma v_sort (hm : P.low.card = m) : ∃ f : Fin m ≃ ↥P.low, Monotone (fun i => P.d (f i)) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥P.low = m by simpa)).symm
  let p := fun i => P.d (e i)
  exact ⟨(Tuple.sort p).trans e,Tuple.monotone_sort p⟩
private lemma sum_off (v : Fin m → ℕ) (i : Fin m) :
    (∑ j, if i = j then 0 else v j) + v i = ∑ j, v j := by
  have h : ∀ j, (if i = j then 0 else v j) + (if i = j then v i else 0) = v j := by
    intro j; split <;> simp_all
  have e := sum_congr (s₁:=univ) rfl (fun j _ => h j)
  simpa [sum_add_distrib] using e

set_option maxHeartbeats 1200000 in
theorem valid (hm : P.low.card = m) (hm5 : m ≤ 5) : ∃ Z : Plan m, Z.Valid := by
  obtain ⟨f,ord⟩ := P.v_sort hm
  let t := fun i => (f i).val
  have ht (i) : t i ∈ P.low := (f i).property
  have ti : Function.Injective t := fun _ _ h => f.injective (Subtype.ext h)
  let g := fun i j => if t j ∈ P.gap (t i) then 1 else 0
  let a := fun i j => if i = j then 0 else P.u (t i) (t j)
  let b := fun i j => if i = j then 0 else P.p (t i) (t j)
  have h := P.highMatch (by omega)
  have gs (i) : (∑ j, g i j) = (P.low ∩ P.gap (t i)).card := by
    rw [← filter_mem_eq_inter,card_filter]
    exact P.v_sum f (fun j => if j ∈ P.gap (t i) then 1 else 0)
  have as' (i) : (∑ j, a i j) = P.u (t i) (t i) := by
    have e := sum_off (fun j => P.u (t i) (t j)) i
    change (∑ j, a i j) + _ = ∑ j, P.u (t i) (f j) at e
    rw [P.v_sum f (P.u (t i)), P.usum] at e
    omega
  have bs (i) : (∑ j, b i j) + P.p (t i) (t i) + P.u (t i) (t i) = (P.high ∩ P.gap (t i)).card := by
    have e := sum_off (fun j => P.p (t i) (t j)) i
    change (∑ j, b i j) + _ = ∑ j, P.p (t i) (f j) at e
    rw [P.v_sum f (P.p (t i))] at e
    rw [e,P.psum h]
  have sa : ∑ i, ∑ j, a i j = 2 * P.iso.card := by
    simp_rw [as',u,inter_assoc,inter_self]
    rw [← P.v_iso]; exact P.v_sum f (fun i => (P.iso ∩ P.gap i).card)
  have tc : P.high.card + m = 59 := by rw [← hm,high,card_sdiff_add_card_eq_card (subset_univ _)]; simp [Pt]
  have sg : (∑ i, ∑ j, g i j) + P.high.card + P.iso.card = 2 * m + 7 * 8 := by
    have q (i) : (∑ j, g i j) + (P.high ∩ P.gap (f i)).card = 2 + 7 * P.d (f i) := by
      rw [gs]; exact P.v_split _
    have e := sum_congr (s₁:=univ) rfl (fun i _ => q i)
    rw [sum_add_distrib,sum_add_distrib,P.v_sum f (fun i => (P.high ∩ P.gap i).card),
      P.v_count h,← mul_sum,P.v_tot f,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
    omega
  have bound : (10 - m) * (∑ i, ∑ j, a i j) ≤ 2 * (8 * m - 8) := by
    have e := P.isoBound (by omega) h
    rw [hm] at e
    rw [sa,mul_left_comm]; omega
  have count : (∑ i, ∑ j, (2 * g i j + a i j)) + 6 = 6 * m := by
    simp_rw [sum_add_distrib,← mul_sum]; omega
  have rem (i) : ∃ k : ℕ, (∑ j, (g i j + a i j + b i j)) + 2 * k = 2 + 7 * P.d (t i) := by
    obtain ⟨k,hk⟩ := P.peven (t i)
    refine ⟨k,?_⟩
    rw [sum_add_distrib,sum_add_distrib,as',gs]
    have := P.v_split (t i); have := bs i; omega
  let Z : Plan m := {
    d := fun i => P.d (t i)
    g := g, a := a, b := b
    pos := fun i => (mem_filter.mp (ht i)).2
    sorted := ord
    tot := P.v_tot f
    gg := by intro i j; unfold g; split <;> omega
    gs := by intro i j; simp only [g,P.symm_gap (t j) (t i)]
    asy := by intro i j; simp only [a,eq_comm (a:=i),P.usymm (t i) (t j)]
    bs := by intro i j; simp only [b,eq_comm (a:=i),P.psymm (t i) (t j)]
    gd := by intro i; simp [g,gap]
    ad := by intro i; simp [a]
    bd := by intro i; simp [b]
    bound, count, rem }
  have w : Z.S = P.W f := by
    ext i j
    simp only [Z, Plan.S, W, Matrix.of_apply,s,← show ∀ i, t i = (f i).val from fun _ => rfl]
    rcases eq_or_ne i j with rfl|hne
    · simp only [M, Matrix.of_apply,ite_true,inter_assoc,inter_self,← Nat.cast_sum,gs,as']
      have e : ((∑ j, b i j : ℕ) : ℚ) + ↑(P.p (t i) (t i)) + ↑(P.u (t i) (t i)) =
          ↑(P.high ∩ P.gap (t i)).card := by exact_mod_cast bs i
      have e' : ((P.low ∩ P.gap (t i)).card : ℚ) + ↑(P.high ∩ P.gap (t i)).card =
          2 + 7 * (P.d (t i) : ℚ) := by exact_mod_cast P.v_split (t i)
      simp only [u,p,inter_assoc,inter_self] at e e' ⊢
      linarith
    · have ne := ti.ne hne
      simp only [M,Matrix.of_apply,a,b,g,ite_eq_right hne,ite_eq_right ne,P.common (ht i) (ht j) ne,u,p]
      by_cases hij : t j ∈ P.gap (t i) <;> simp [hij] <;> ring
  have x : Z.X = P.iso.card := by
    change (∑ i, ∑ j, a i j) / 2 = _; omega
  refine ⟨Z,?_⟩
  rw [Plan.Valid,w,x,show 59-m = P.high.card by omega]
  exact P.schur P.squareM.1 P.squareM.2 h f
end P58.Design
