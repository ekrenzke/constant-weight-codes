import Inter29
open Finset CWBounds
namespace K8
namespace Core
set_option maxHeartbeats 900000
variable {C : Fam} {x y : P} {u v s t : Word}
def F (C : Fam) (y : P) (w : Word) := ∑ r ∈ star C y, D r w

theorem nn (o : One C x) (y : P) {w : Word} (hw : w ∈ C) : 0 ≤ F C y w := by
  exact sum_nonneg fun r hr => sub_nonneg.mpr (dot_le o.h r (mem_filter.mp hr).1 w hw)

theorem sumF (C : Fam) (y : P) : ∑ w ∈ C, F C y w = ∑ r ∈ star C y, ∑ w ∈ C, D r w := by
  unfold F; rw [sum_comm]

theorem fc (C : Fam) (y z : P) : corr C y z = ∑ w ∈ star C z, F C y w := by
  unfold F corr; rw [sum_comm]

theorem lower (o : One C x) (a : Duo C u v) (yu : y ∈ u) : 2 ≤ F C y v := by
  rw [← a.d]
  exact single_le_sum (f := fun r => D r v) (fun r hr => sub_nonneg.mpr
    (dot_le o.h r (mem_filter.mp hr).1 v a.hv)) (mem_filter.mpr ⟨a.hu,yu⟩)

theorem cut (o : One C x) (y z : P) {w : Word} (hw : w ∈ C) (zw : z ∉ w) :
    F C y w + corr C y z ≤ ∑ r ∈ C, F C y r := by
  rw [fc, ← add_sum_erase _ _ hw, add_le_add_iff_left]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun e => zw (e ▸ hz), hi⟩
  exact fun r hr _ => nn o y (mem_erase.mp hr).2

theorem corner (o : One C x) (a : Duo C u v) (b : Duo C s t) (vt : v ≠ t)
    (yu : y ∈ u) (ys : y ∈ s) (lim : ∑ w ∈ C, F C y w ≤ 5)
    {z : P} (zv : z ∉ v) (cz : 2 ≤ corr C y z) : z ∈ t := by
  by_contra zt
  have h : F C y v + (F C y t + corr C y z) ≤ ∑ w ∈ C, F C y w := by
    rw [fc, ← add_sum_erase _ _ a.hv, ← add_sum_erase _ _ (mem_erase.mpr ⟨vt.symm,b.hv⟩ : t ∈ C.erase v)]
    apply add_le_add le_rfl; apply add_le_add le_rfl
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun e => zt (e ▸ hz), mem_erase.mpr ⟨fun e => zv (e ▸ hz),hi⟩⟩
    exact fun r hr _ => nn o y (mem_erase.mp (mem_erase.mp hr).2).2
  linarith [lower o a yu,lower o b ys]

theorem seen (o : One C x) (hy : loss C y = 1) {w : Word} (hw : w ∈ C) :
    ((N C y ∩ w).card : ℤ) = 2 + F C y w := by
  have e (z : P) (_ : z ∈ w) : E2 C y z = if E2 C y z = 1 then 1 else 0 := by
    rcases (reg o.h hy).1 z with h|h <;> simp [h]
  have h := ae o.h hw y
  rw [sum_congr rfl e,hy] at h
  have d (r : Word) : D w r = D r w := by simp [D,dot,cap,inter_comm w r,eq_comm (a := w)]
  simp only [d] at h
  have q : N C y ∩ w = w.filter (fun z => E2 C y z = 1) := by ext; simp [N,and_comm]
  rw [q]; simpa [F] using h

theorem cheap (o : One C x) (hy : loss C y = 1) (a : Duo C u v) (b : Duo C s t)
    (vt : v ≠ t) (yu : y ∈ u) (ys : y ∈ s) (lim : ∑ w ∈ C, F C y w ≤ 5)
    {A : Word} (sub : A ⊆ N C y) (ca : A.card = 4) (av : (A ∩ v).card ≤ 2)
    (at' : (A ∩ t).card ≤ 2) : ∃ z ∈ A, corr C y z ≤ 2 := by
  by_contra! bad
  have lo : (12:ℤ) ≤ ∑ z ∈ A, corr C y z := by
    calc
      _ = ∑ _z ∈ A, (3:ℤ) := by simp [ca]
      _ ≤ _ := sum_le_sum fun z hz => by have := bad z hz; omega
  have e : ∑ z ∈ A, corr C y z = ∑ w ∈ C, ((A ∩ w).card : ℤ) * F C y w := by
    simp only [fc,star,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro w _
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  have hz : t ∈ C.erase v := mem_erase.mpr ⟨vt.symm,b.hv⟩
  rw [e,← add_sum_erase _ _ a.hv,← add_sum_erase _ _ hz] at lo
  rw [← add_sum_erase _ _ a.hv,← add_sum_erase _ _ hz] at lim
  have hm := lower o a yu
  have hn := lower o b ys
  have extra : ∑ w ∈ (C.erase v).erase t, F C y w ≤ 1 := by omega
  have up : ∑ w ∈ (C.erase v).erase t, ((A ∩ w).card : ℤ) * F C y w ≤
      3 * ∑ w ∈ (C.erase v).erase t, F C y w := by
    rw [mul_sum]
    apply sum_le_sum; intro w hw
    have h := (mem_erase.mp (mem_erase.mp hw).2).2
    have mx := (single_le_sum (f := F C y) (fun r hr => nn o y
      (mem_erase.mp (mem_erase.mp hr).2).2) hw).trans extra
    have p := card_le_card (show A ∩ w ⊆ N C y ∩ w from fun i hi => mem_inter.mpr ⟨sub (mem_inter.mp hi).1, (mem_inter.mp hi).2⟩)
    apply mul_le_mul_of_nonneg_right _ (nn o y h)
    have := seen o hy h; omega
  have j : ((A ∩ v).card : ℤ) * F C y v ≤ 2 * F C y v := by
    apply mul_le_mul_of_nonneg_right _ (nn o y a.hv); omega
  have k : ((A ∩ t).card : ℤ) * F C y t ≤ 2 * F C y t := by
    apply mul_le_mul_of_nonneg_right _ (nn o y b.hv); omega
  omega
end Core
end K8
