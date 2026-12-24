import Cap4
open CWBounds Finset Function SmallLeave
namespace Rook
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

structure Seed4 (C : Code) : Prop where
  hc : IsCode 23 8 6 C
  q : C.card = 78
  line : ∀ w ∈ model4, insert 22 w ∈ C

def outer4 (C : Code) := C.filter (22 ∉ ·)

variable {C : Code} {w : Word}
lemma Seed4.arc (hc : Seed4 C) (m : w ∈ outer4 C) : mask w ∈ arcs4 := by
  obtain ⟨u,z⟩ := mem_filter.mp m
  apply arc4 (hc.hc.1 w u) z
  intro a ha
  have ne : w ≠ insert 22 a := fun h => z (by simp [h])
  apply le_trans _ (pk hc.hc u (hc.line _ ha) ne)
  exact card_le_card (inter_subset_inter (Subset.refl w) (subset_insert _ _))

lemma Seed4.exists (hc : Seed4 C) : ∃ w ∈ outer4 C, 0 ∈ w := by
  have s := SmallLeave.count hc.hc (A:=∅) (h:=0) (by simp)
  simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg],hc.q] at s
  have u := sum_le_sum (s:=univ.erase 0) (fun x _ => cap1 hc.hc x)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id] at u
  have v := add_sum_erase univ (fun x => deg C {x}) (mem_univ 0)
  rw [← v] at s
  by_contra! h
  have b : deg C {0} ≤ deg C {0,22} := by
    apply card_le_card
    intro w hw
    obtain ⟨m,a⟩ := mem_filter.mp hw
    have p : (0:Y) ∈ w := singleton_subset_iff.mp a
    have z : (22:Y) ∈ w := by by_contra f;exact h w (mem_filter.mpr ⟨m,f⟩) p
    exact mem_filter.mpr ⟨m,by simp [insert_subset_iff,z,p]⟩
  have := two hc.hc (show (0:Y) ≠ 22 by decide)
  have r := Nat.add_le_add (b.trans this) u
  rw [s] at r
  exact absurd r (by decide)

lemma Seed4.cap (hc : Seed4 C) (v : Word) : deg (outer4 C) v + deg model4 v ≤ degMax v.card := by
  let f : Word → Word := insert 22
  let s := model4.filter (v ⊆ ·)
  let t := (outer4 C).filter (v ⊆ ·)
  have a : ∀ w ∈ model4, (22:Y) ∉ w := by
    intro w hw
    simp only [model4,mem_insert,mem_singleton] at hw
    rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  have fi : Set.InjOn f s := by
    intro u hu w hw h
    have b := congrArg (fun z : Word => z.erase 22) h
    simpa [f,a u (mem_filter.mp hu).1,a w (mem_filter.mp hw).1] using b
  have d : Disjoint t (s.image f) := by
    rw [disjoint_left]
    intro w hw he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp (mem_filter.mp hw).1).2 (mem_insert_self _ _)
  have ss : t ∪ s.image f ⊆ C.filter (v ⊆ ·) := by
    intro w hw
    apply mem_filter.mpr
    rcases mem_union.mp hw with g|g
    · exact ⟨(mem_filter.mp (mem_filter.mp g).1).1,(mem_filter.mp g).2⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp g
    exact ⟨hc.line _ (mem_filter.mp hu).1,(mem_filter.mp hu).2.trans (subset_insert _ _)⟩
  have t' := card_le_card ss
  rw [card_union_of_disjoint d,card_image_of_injOn fi] at t'
  exact t'.trans (degMax_le hc.hc hc.q v)

lemma Seed4.residual (hc : Seed4 C) (m : w ∈ outer4 C) (t : ℕ) :
    (((outer4 C).erase w).filter fun u => t &&& mask u = t).card ≤ lpCap4 (mask w) t := by
  let v := bits4 t
  let b := ((outer4 C).erase w).filter fun u => t &&& mask u = t
  have ss : b ⊆ (outer4 C).filter (v ⊆ ·) := by
    intro u hu
    obtain ⟨e,a⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_of_mem_erase e,bits4_sub a⟩
  have s : b.card ≤ deg (outer4 C) v := card_le_card ss
  have c := hc.cap v
  change b.card ≤ degMax v.card - deg model4 v - _
  split
  · next p =>
    have a : insert w b ⊆ (outer4 C).filter (v ⊆ ·) := insert_subset (mem_filter.mpr ⟨m,bits4_sub p⟩) ss
    have t' : (insert w b).card ≤ deg (outer4 C) v := card_le_card a
    rw [card_insert_of_notMem (by simp [b])] at t'
    omega
  · omega

lemma Seed4.large (hc : Seed4 C) (m : w ∈ outer4 C) : 56 ≤ ((outer4 C).erase w).card := by
  have p := card_filter_add_card_filter_not (s:=C) (fun w => (22:Y) ∈ w)
  have u := cap1 hc.hc 22
  simp only [deg,singleton_subset_iff] at u
  rw [card_erase_of_mem m,outer4]
  have := hc.q
  rw [hc.q] at p
  have t := Nat.add_le_add_left u ((C.filter fun w => (22:Y) ∉ w).card)
  rw [add_comm, p] at t
  have b : (C.filter fun w => (22:Y) ∉ w).card ≥ 57 := by omega
  exact Nat.le_sub_of_add_le b
end Rook
