import CWBounds

/- Counting and support of the deficits from nested Johnson bounds. -/
open CWBounds Finset
namespace SmallLeave
variable {n d w h r s e q : ℕ} {C : Finset (Finset (Fin n))} {D : Finset (Fin n)}

def deg (C : Finset (Finset (Fin n))) (A : Finset (Fin n)) :=
  (C.filter (A ⊆ ·)).card

def Cap (C : Finset (Finset (Fin n))) (h r : ℕ) :=
  ∀ A : Finset (Fin n), A.card = h → deg C A ≤ r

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


lemma restricted (hc : IsCode n d w C) (hu : Cap C (h+1) s)
    (ho : Off C D (h+1) s 0) {A : Finset (Fin n)} (ha : A.card = h) :
    ∑ x ∈ D \ A, (s - deg C (insert x A)) + deg C A * (w-h) = (n-h) * s := by
  have h0 := deficit hc hu ha
  rw [← sum_sdiff (f := fun z => s - deg C (insert z A))
    (sdiff_subset_sdiff (subset_univ D) (Subset.refl A))] at h0
  have hz : ∑ x ∈ (univ \ A) \ (D \ A), (s - deg C (insert x A)) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hxa := (mem_sdiff.mp hx).2
    have hi := ho (insert x A) (by rw [card_insert_of_notMem hxa,ha])
      (fun h => hn (mem_sdiff.mpr ⟨h (mem_insert_self _ _),hxa⟩))
    omega
  rwa [hz,zero_add] at h0


lemma pair136 {C : Finset (Finset (Fin 55))} (hc : IsCode 55 8 7 C) : Cap C 2 136 := by
  have u4 : Cap C 4 1 := pack hc (by decide)
  have u3 : Cap C 3 13 := step hc u4 (by decide)
  have u2 : Cap C 2 137 := step hc u3 (by decide)
  intro A ha
  by_contra! hg
  have h0 := deficit hc u3 ha
  have h1 := u2 A ha
  have hs : ∑ x ∈ univ \ A, (13 - deg C (insert x A)) = 4 := by omega
  obtain ⟨x,hx,hpos⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x ∈ univ \ A, (13 - deg C (insert x A)) ≠ 0 by omega)
  have nx := (mem_sdiff.mp hx).2
  have h4 : (insert x A).card = 3 := by rw [card_insert_of_notMem nx, ha]
  have h2 := deficit hc u4 h4
  rw [← add_sum_erase _ _ hx, ← sdiff_insert] at hs
  have hl : ∑ y ∈ univ \ insert x A, (1 - deg C (insert y (insert x A))) ≤
      ∑ y ∈ univ \ insert x A, (13 - deg C (insert y A)) := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hyx,nya⟩ : y ≠ x ∧ y ∉ A := by simpa using (mem_sdiff.mp hy).2
    have h4' : (insert y A).card = 3 := by rw [card_insert_of_notMem nya,ha]
    have h3 := deficit hc u4 h4'
    have h4'' := single_le_sum (f:= fun z => 1 - deg C (insert z (insert y A)))
      (fun _ _ => Nat.zero_le _) (show x ∈ univ \ insert y A by simp [hyx.symm, nx])
    rw [insert_comm] at h4''
    omega
  omega

end SmallLeave
open SmallLeave

theorem solution : CWBounds.UpperBound 55 8 7 9616 := by
  intro C hc
  have u2 := pair136 hc
  have u1 : Cap C 1 1224 := step hc u2 (by decide)
  have u0 : Cap C 0 9617 := step hc u1 (by decide)
  have hmax : C.card ≤ 9617 := by simpa [deg] using u0 ∅ rfl
  by_contra! hmin
  obtain ⟨D,hd,off1⟩ := outside (q:=1) hc u1 (by omega)
  have off2 : Off C D 2 136 0 := offStep hc u2 off1 (by decide) (by decide)
  have hfull (A : Finset (Fin 55)) (ha : A.card = 1) : deg C A = 1224 := by
    have h := restricted hc u2 off2 ha
    have hz : ∑ x ∈ D \ A, (136 - deg C (insert x A)) = 0 := by
      apply sum_eq_zero
      intro x hx
      have e : (insert x A).card = 2 := by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,ha]
      have hn : ¬insert x A ⊆ D := fun hsub => by have := card_le_card hsub; omega
      have hb := off2 _ e hn
      omega
    omega
  have h := deficit (h:=0) hc u1 (card_empty (α:=Fin 55))
  have emp : deg C ∅ = C.card := by simp [deg]
  rw [sum_eq_zero] at h
  · omega
  · intro x hx
    simp [hfull {x} rfl]

#print axioms solution
