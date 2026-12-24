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

set_option maxHeartbeats 1500000 in
lemma sharp {C : Finset (Finset (Fin n))} {u v t : ℕ}
    (hc : IsCode n d 8 C) (h3 : Cap C 3 t) (h2 : Cap C 2 v) (h1 : Cap C 1 u)
    (hn : 4 ≤ n) (hm : n*u = C.card*8 + 4) (he : (n-1)*v = u*7) (hf : (n-2)*t = v*6) : False := by
  obtain ⟨E,hE,h1'⟩ := outside (q:=4) hc h1 hm.le
  obtain ⟨D,ed,_,hd⟩ := exists_subsuperset_card_eq (subset_univ E) hE (by simpa using hn)
  have off1 : Off C D 1 u 0 := fun A ha hx => h1' A ha (fun h => hx (h.trans ed))
  have off2 : Off C D 2 v 0 := offStep hc h2 off1 (by decide) (by omega)
  have off3 : Off C D 3 t 0 := offStep hc h3 off2 (by decide) (by omega)
  obtain ⟨a,b,c,e,ab,ac,ae,bc,be,ce,rfl⟩ := card_eq_four.mp hd
  have p := restricted (h:=0) hc h1 off1 (card_empty (α:=Fin n))
  have emp : deg C ∅ = C.card := by simp [deg]
  have pa := restricted hc h2 off2 (card_singleton a)
  have pb := restricted hc h2 off2 (card_singleton b)
  have pc := restricted hc h2 off2 (card_singleton c)
  have pe := restricted hc h2 off2 (card_singleton e)
  have pab := restricted hc h3 off3 (A:={a,b}) (by simp [ab])
  have pac := restricted hc h3 off3 (A:={a,c}) (by simp [ac])
  have pae := restricted hc h3 off3 (A:={a,e}) (by simp [ae])
  have pbc := restricted hc h3 off3 (A:={b,c}) (by simp [bc])
  have pbe := restricted hc h3 off3 (A:={b,e}) (by simp [be])
  have pce := restricted hc h3 off3 (A:={c,e}) (by simp [ce])
  simp [emp, sdiff_insert, sdiff_singleton_eq_erase, erase_insert_of_ne, ab,ac,ae,bc,be,ce] at p pa pb pc pe pab pac pae pbc pbe pce
  have : ( { b, a } : Finset (Fin n)) = { a, b } := by ext; simp; tauto
  rw [this] at pa
  have : ( { c, a } : Finset (Fin n)) = { a, c } := by ext; simp; tauto
  rw [this] at pa
  have : ( { e, a } : Finset (Fin n)) = { a, e } := by ext; simp; tauto
  rw [this] at pa
  have : ( { c, b } : Finset (Fin n)) = { b, c } := by ext; simp; tauto
  rw [this] at pb
  have : ( { e, b } : Finset (Fin n)) = { b, e } := by ext; simp; tauto
  rw [this] at pb
  have : ( { e, c } : Finset (Fin n)) = { c, e } := by ext; simp; tauto
  rw [this] at pc
  have : ( { c, a, b } : Finset (Fin n)) = { a, b, c } := by ext; simp; tauto
  rw [this] at pab
  have : ( { e, a, b } : Finset (Fin n)) = { a, b, e } := by ext; simp; tauto
  rw [this] at pab
  have : ( { b, a, c } : Finset (Fin n)) = { a, b, c } := by ext; simp; tauto
  rw [this] at pac
  have : ( { e, a, c } : Finset (Fin n)) = { a, c, e } := by ext; simp; tauto
  rw [this] at pac
  have : ( { b, a, e } : Finset (Fin n)) = { a, b, e } := by ext; simp; tauto
  rw [this] at pae
  have : ( { c, a, e } : Finset (Fin n)) = { a, c, e } := by ext; simp; tauto
  rw [this] at pae
  have : ( { e, b, c } : Finset (Fin n)) = { b, c, e } := by ext; simp; tauto
  rw [this] at pbc
  have : ( { c, b, e } : Finset (Fin n)) = { b, c, e } := by ext; simp; tauto
  rw [this] at pbe
  rw [hm] at p
  rw [he] at pa pb pc pe
  rw [hf] at pab pac pae pbc pbe pce
  have a1 := h1 {a} rfl; have b1 := h1 {b} rfl
  have c1 := h1 {c} rfl; have e1 := h1 {e} rfl
  have m := h2 {a,b} (by simp [ab])
  have m' := h2 {c,e} (by simp [ce])
  have m1 := Nat.sub_add_cancel m; have m2 := Nat.sub_add_cancel m'
  have m3 := Nat.sub_add_cancel (h2 {a,c} (by simp [ac]))
  have m4 := Nat.sub_add_cancel (h2 {a,e} (by simp [ae]))
  have m5 := Nat.sub_add_cancel (h2 {b,c} (by simp [bc]))
  have m6 := Nat.sub_add_cancel (h2 {b,e} (by simp [be]))
  have s1 := Nat.sub_add_cancel a1; have s2 := Nat.sub_add_cancel b1
  have s3 := Nat.sub_add_cancel c1; have s4 := Nat.sub_add_cancel e1
  have l1 : deg C {a,b} + deg C {c,e} = deg C {a,c} + deg C {b,e} := by
    linarith only [pab,pce,pac,pbe]
  have l2 : deg C {a,b} + deg C {c,e} = deg C {a,e} + deg C {b,c} := by
    linarith only [pab,pce,pae,pbc]
  have final : (v - deg C {a,b} + (v - deg C {c,e})) * 3 = 14 := by
    linarith only [p,pa,pb,pc,pe,s1,s2,s3,s4,l1,l2,m1,m2,m3,m4,m5,m6]
  clear * - final
  omega

lemma fiftyOne {C : Finset (Finset (Fin 36))} (hc : IsCode 36 8 8 C) : Cap C 3 51 := by
  have u5 : Cap C 5 1 := pack hc (by decide)
  have u4 : Cap C 4 8 := step hc u5 (by decide)
  have u3 : Cap C 3 52 := step hc u4 (by decide)
  intro A ha
  by_contra! hg
  have h0 := deficit hc u4 ha
  have h1 := u3 A ha
  have hs : ∑ x ∈ univ \ A, (8 - deg C (insert x A)) = 4 := by omega
  obtain ⟨x,hx,hpos⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x ∈ univ \ A, (8 - deg C (insert x A)) ≠ 0 by omega)
  have nx := (mem_sdiff.mp hx).2
  have h4 : (insert x A).card = 4 := by rw [card_insert_of_notMem nx, ha]
  have h2 := deficit hc u5 h4
  rw [← add_sum_erase _ _ hx, ← sdiff_insert] at hs
  have hl : ∑ y ∈ univ \ insert x A, (1 - deg C (insert y (insert x A))) ≤
      ∑ y ∈ univ \ insert x A, (8 - deg C (insert y A)) := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hyx,nya⟩ : y ≠ x ∧ y ∉ A := by simpa using (mem_sdiff.mp hy).2
    have h4' : (insert y A).card = 4 := by rw [card_insert_of_notMem nya,ha]
    have h3 := deficit hc u5 h4'
    have h4'' := single_le_sum (f:= fun z => 1 - deg C (insert z (insert y A)))
      (fun _ _ => Nat.zero_le _) (show x ∈ univ \ insert y A by simp [hyx.symm, nx])
    rw [insert_comm] at h4''
    omega
  omega

end SmallLeave
open SmallLeave

theorem solution : CWBounds.UpperBound 36 8 8 6501 := by
  intro C hc
  have u3 := fiftyOne hc
  have u2 : Cap C 2 289 := step hc u3 (by decide)
  have u1 : Cap C 1 1445 := step hc u2 (by decide)
  have u0 : Cap C 0 6502 := step hc u1 (by decide)
  have hmax : C.card ≤ 6502 := by simpa [deg] using u0 ∅ rfl
  by_contra! hmin
  exact sharp hc u3 u2 u1 (by decide) (by omega) (by decide) (by decide)

#print axioms solution
