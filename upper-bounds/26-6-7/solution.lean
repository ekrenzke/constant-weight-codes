import CWBounds

/- Counting and support of the deficits from nested Johnson bounds. -/
open CWBounds Finset
namespace SmallLeave
variable {n d w h r s e q : ℕ} {C : Finset (Finset (Fin n))} {D : Finset (Fin n)}

def deg (C : Finset (Finset (Fin n))) (A : Finset (Fin n)) :=
  (C.filter (A ⊆ ·)).card

def Cap (C : Finset (Finset (Fin n))) (h r : ℕ) :=
  ∀ A : Finset (Fin n), A.card = h → deg C A ≤ r

def Near (C : Finset (Finset (Fin n))) (h r e : ℕ) :=
  ∀ A : Finset (Fin n), A.card = h → r ≤ deg C A + e

def Off (C : Finset (Finset (Fin n))) (D : Finset (Fin n)) (h r e : ℕ) :=
  ∀ A : Finset (Fin n), A.card = h → ¬ A ⊆ D → r ≤ deg C A + e

lemma pack (hc : IsCode n d w C) (ht : 2*w < d+2*h) : Cap C h 1 := by
  intro A hA
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hax⟩ := mem_filter.mp hx
  obtain ⟨hy,hay⟩ := mem_filter.mp hy
  by_contra hxy
  have hdist := (hc.2 x hx y hy hxy).trans (card_union_le _ _)
  have h1 := card_le_card (subset_inter hax hay)
  have h2 := card_sdiff_add_card_inter x y
  have h3 := card_sdiff_add_card_inter y x
  rw [inter_comm] at h3
  have hx' := hc.1 x hx
  have hy' := hc.1 y hy
  omega

lemma count (hc : IsCode n d w C) {A : Finset (Fin n)} (ha : A.card = h) :
    ∑ x ∈ univ \ A, deg C (insert x A) = deg C A * (w-h) := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro B hb
  by_cases hab : A ⊆ B
  · simp only [insert_subset_iff, hab, and_true, ite_true, one_mul]
    rw [← card_filter]
    have eq : (univ \ A).filter (· ∈ B) = B \ A := by ext; simp [and_comm]
    rw [eq, card_sdiff_of_subset hab, ha, hc.1 B hb]
  · simp [insert_subset_iff, hab]

lemma deficit (hc : IsCode n d w C) (hu : Cap C (h+1) s)
    {A : Finset (Fin n)} (ha : A.card = h) :
    ∑ x ∈ univ \ A, (s - deg C (insert x A)) + deg C A * (w-h) = (n-h) * s := by
  rw [← count hc ha, ← sum_add_distrib]
  have t : (univ \ A).card = n-h := by simp [card_sdiff_of_subset, ha]
  rw [← t]
  apply sum_const_nat
  intro x hx
  exact Nat.sub_add_cancel (hu _ (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,ha]))

lemma step (hc : IsCode n d w C) (hu : Cap C (h+1) s)
    (hr : (n-h)*s < (r+1)*(w-h)) : Cap C h r := by
  intro A ha
  have t := deficit hc hu ha
  by_contra! hh
  have := Nat.mul_le_mul_right (w-h) hh
  rw [Nat.succ_eq_add_one] at this
  omega

lemma offStep (hc : IsCode n d w C) (hu : Cap C (h+1) s)
    (ho : Off C D h r 0) (hw : 0 < h) (he : (n-h)*s ≤ r*(w-h)+e) : Off C D (h+1) s e := by
  intro B hb hbd
  obtain ⟨x,hxb,hxd⟩ : ∃ x ∈ B, x ∉ D := by simpa [subset_iff] using hbd
  obtain ⟨y, hyb, hyx⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset _).card < B.card by simp [hb, hw])
  have ha : (B.erase y).card = h := by simp [card_erase_of_mem hyb, hb]
  have hl := ho _ ha (fun hs => hxd (hs (mem_erase.mpr ⟨by simpa [eq_comm] using hyx,hxb⟩)))
  have hh := Nat.mul_le_mul_right (w-h) (show r ≤ deg C (B.erase y) by omega)
  have ht := deficit hc hu ha
  have hl' := single_le_sum (f := fun z => s - deg C (insert z (B.erase y)))
    (fun _ _ => Nat.zero_le _) (show y ∈ univ \ B.erase y by simp)
  rw [insert_erase hyb] at hl'
  omega

lemma outside (hc : IsCode n d w C) (hu : Cap C 1 r) (hm : n*r ≤ C.card*w + q) :
    ∃ D : Finset (Fin n), D.card ≤ q ∧ Off C D 1 r 0 := by
  let D := univ.filter (fun x : Fin n => deg C {x} < r)
  refine ⟨D,?_,?_⟩
  · have ht := deficit (h:=0) hc hu (card_empty (α:=Fin n))
    have emp : deg C ∅ = C.card := by simp [deg]
    rw [emp, Nat.sub_zero, Nat.sub_zero] at ht
    have hs : D.card ≤ ∑ x ∈ univ \ (∅ : Finset (Fin n)), (r - deg C (insert x ∅)) := by
      unfold D
      rw [card_filter, sdiff_empty]
      apply sum_le_sum
      intro x _
      rw [insert_empty_eq]
      split <;> omega
    omega
  · intro A ha hn
    obtain ⟨x,rfl⟩ := card_eq_one.mp ha
    simpa [D] using hn


lemma allStep {e' : ℕ} (hc : IsCode n d w C) (hl : Near C (h+1) s e')
    (he : r*(w-h) + (n-h)*e' < (n-h)*s + (e+1)*(w-h)) : Near C h r e := by
  intro A ha
  have hs : ∑ _x ∈ univ \ A, s ≤ ∑ x ∈ univ \ A, (deg C (insert x A) + e') := by
    apply sum_le_sum
    intro x hx
    exact hl _ (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,ha])
  rw [sum_add_distrib, count hc ha, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ha] at hs
  by_contra! hh
  have hf := Nat.mul_le_mul_right (w-h) (show deg C A + (e+1) ≤ r by omega)
  rw [add_mul] at hf
  omega
lemma noRoom (hd : D.card ≤ q) (hq : q < h) (ho : Off C D h r e) : Near C h r e := by
  intro A ha
  exact ho _ ha (fun h => by have := card_le_card h; omega)

lemma nearStep {e' : ℕ} (hc : IsCode n d w C) (hu : Cap C (h+1) s)
    (hd : D.card ≤ q) (ho : Off C D (h+1) s 0) (hl : Near C (h+1) s e')
    (he : r*(w-h) + (q-h)*e' < (n-h)*s + (e+1)*(w-h)) : Near C h r e := by
  intro A ha
  have ht := deficit hc hu ha
  have hs : ∑ x ∈ univ \ A, (s - deg C (insert x A)) ≤ (q-h)*e' := by
    by_cases had : A ⊆ D
    · have hs := sum_sdiff (f := fun z => s - deg C (insert z A))
        (sdiff_subset_sdiff (subset_univ D) (Subset.refl A))
      have hz : ∑ x ∈ (univ \ A) \ (D \ A), (s - deg C (insert x A)) = 0 := by
        apply sum_eq_zero
        intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        have hxa := (mem_sdiff.mp hx).2
        have hi := ho (insert x A) (by rw [card_insert_of_notMem hxa,ha])
          (fun h => hn (mem_sdiff.mpr ⟨h (mem_insert_self _ _),hxa⟩))
        omega
      rw [← hs, hz, zero_add]
      apply le_trans (sum_le_card_nsmul _ _ e' ?_)
      · rw [smul_eq_mul, card_sdiff_of_subset had, ha]
        exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hd _)
      · intro x hx
        have := hl (insert x A) (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,ha])
        omega
    · apply le_trans (b := 0) _ (Nat.zero_le _)
      apply le_of_eq
      apply sum_eq_zero
      intro x hx
      have hi := ho (insert x A) (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,ha])
        (fun h => had (insert_subset_iff.mp h).2)
      omega
  by_contra! hh
  have hf := Nat.mul_le_mul_right (w-h) (show deg C A + (e+1) ≤ r by omega)
  rw [add_mul] at hf
  omega

lemma finish (hc : IsCode n d w C) (hu : Cap C 1 r) (hl : Near C 1 r 0)
    (hne : C.card*w < n*r) : False := by
  have ht := deficit (h:=0) hc hu (card_empty (α:=Fin n))
  have emp : deg C ∅ = C.card := by simp [deg]
  rw [emp, Nat.sub_zero, Nat.sub_zero, sum_eq_zero] at ht
  · omega
  · intro x _
    have := hl {x} rfl
    simpa using Nat.sub_eq_zero_of_le (show r ≤ deg C {x} by omega)

end SmallLeave

open SmallLeave

theorem solution : CWBounds.UpperBound 26 6 7 2970 := by
  intro C hc
  have u5 : Cap C 5 1 := pack hc (by decide)
  have u4 : Cap C 4 7 := step hc u5 (by decide)
  have u3 : Cap C 3 40 := step hc u4 (by decide)
  have u2 : Cap C 2 192 := step hc u3 (by decide)
  have u1 : Cap C 1 800 := step hc u2 (by decide)
  have u0 : Cap C 0 2971 := step hc u1 (by decide)
  have hmax : C.card ≤ 2971 := by simpa [deg] using u0 ∅ rfl
  by_contra! hmin
  obtain ⟨D,hd,h1⟩ := outside (q:=3) hc u1 (by omega)
  have h2 : Off C D 2 192 0 := offStep hc u2 h1 (by decide) (by decide)
  have h3 : Off C D 3 40 0 := offStep hc u3 h2 (by decide) (by decide)
  have h4 : Off C D 4 7 1 := offStep hc u4 h3 (by decide) (by decide)
  have l4 := noRoom hd (by decide : 3 < 4) h4
  have l3 : Near C 3 40 5 := allStep hc l4 (by decide)
  have l2 : Near C 2 192 1 := nearStep hc u3 hd h3 l3 (by decide)
  have l1 : Near C 1 800 0 := nearStep hc u2 hd h2 l2 (by decide)
  exact finish hc u1 l1 (by omega)
