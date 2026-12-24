import Base29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000
private def cost (A B : Fam) : ℤ := ∑ u ∈ A, ∑ v ∈ B, D u v
private theorem flip (A B : Fam) : cost A B = cost B A := by
  unfold cost; rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
    simp [D,cap,dot,eq_comm,inter_comm]

private theorem splitCost {C : Fam} (_h : IsCode 29 12 8 C) {A B : Fam}
    (_ha : A ⊆ C) (hb : B ⊆ A) :
    cost B B + 2 * cost B (A \ B) + cost (A \ B) (A \ B) = cost A A := by
  have sp (F : Word → ℤ) : ∑ i ∈ A, F i = (∑ i ∈ B, F i) + ∑ i ∈ A \ B, F i := by
    rw [add_comm, sum_sdiff hb]
  change _ = ∑ u ∈ A, ∑ v ∈ A, D u v
  rw [sp]
  simp_rw [sp (D _), sum_add_distrib]
  change _ = cost B B + cost B (A \ B) + (cost (A \ B) B + cost (A \ B) (A \ B))
  rw [flip (A \ B) B]; ring

private theorem peel {C : Fam} (h : IsCode 29 12 8 C) (k : ℕ) (m : ℤ) (hm : 0 ≤ m)
    (S : Fam) (hs : S ⊆ C) (hk : k ≤ S.card) (hc : cost S S + 2 * k ≤ 2 * (S.card : ℤ) + m) :
    ∃ T : Fam, T ⊆ S ∧ T.card = k ∧ cost T T ≤ m := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have pos (u : Word) (hu : u ∈ S) (v : Word) (hv : v ∈ S) : 0 ≤ D u v :=
      sub_nonneg.mpr (dot_le h u (hs hu) v (hs hv))
    by_cases eq : S.card = k
    · exact ⟨S,Subset.rfl,eq,by omega⟩
    by_cases all : ∀ u ∈ S, ∀ v ∈ S, D u v = 0
    · obtain ⟨T,ts,ct⟩ := exists_subset_card_eq hk
      have z : cost T T = 0 := sum_eq_zero fun u hu => sum_eq_zero fun v hv => all u (ts hu) v (ts hv)
      exact ⟨T,ts,ct,by omega⟩
    push Not at all
    obtain ⟨u,hu,v,hv,ne⟩ := all
    have uv : v ≠ u := by rintro rfl; exact ne (by simp [D,cap,dot,h.1 v (hs hu)])
    have a := erase_ssubset hu
    have b : ({u} : Fam) ⊆ S := singleton_subset_iff.mpr hu
    have e := splitCost h hs b
    rw [sdiff_singleton_eq_erase] at e
    have dv := pos u hu v hv
    have d : D u v ≤ ∑ w ∈ S.erase u, D u w :=
      single_le_sum (fun w hw => pos u hu w (mem_of_mem_erase hw)) (mem_erase.mpr ⟨uv,hv⟩)
    have p : cost {u} {u} = 0 := by simp [cost,D,cap,dot,h.1 u (hs hu)]
    have f : cost {u} (S.erase u) = ∑ w ∈ S.erase u, D u w := by simp [cost]
    have := card_erase_add_one hu
    obtain ⟨T,t,ct,good⟩ := ih _ a (Subset.trans a.1 hs) (by omega) (by omega)
    exact ⟨T,Subset.trans t a.1,ct,good⟩
theorem extract24 {C : Fam} (h : IsCode 29 12 8 C) (hc : C.card = 24) {x : P}
    (hx : loss C x ≤ 1) (hf : (∑ u ∈ star C x, ∑ v ∈ C, D u v) ≤ 5)
    (hd : (∑ u ∈ C, ∑ v ∈ C, D u v) ≤ 16 + 2 * loss C x) :
    ∃ S T : Fam, S ⊆ C ∧ T ⊆ S ∧ S.card = 12 ∧ T.card = 8 ∧
    (∀ u ∈ S, x ∉ u ∧ ∀ v ∈ star C x, D v u = 0) ∧ (∀ u ∈ T, ∀ v ∈ T, D u v = 0) ∧
    (∑ u ∈ S, ∑ v ∈ S, D u v) ≤ 8 := by
  classical
  let A := star C x
  let B := C \ A
  have ac : A ⊆ C := filter_subset _ _
  have bc : B ⊆ C := sdiff_subset
  have pos {u v : Word} (hu : u ∈ C) (hv : v ∈ C) : 0 ≤ D u v :=
    sub_nonneg.mpr (dot_le h u hu v hv)
  have cp {U V : Fam} (hu : U ⊆ C) (hv : V ⊆ C) : 0 ≤ cost U V :=
    sum_nonneg fun _ h₁ => sum_nonneg fun _ h₂ => pos (hu h₁) (hv h₂)
  have cab : cost A B ≤ 5 := by
    refine le_trans (sum_le_sum fun u hu => ?_) hf
    exact sum_le_sum_of_subset_of_nonneg bc (fun v hv _ => pos (ac hu) hv)
  have full (e : loss C x = 0) : cost A B = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have ne : u ≠ v := by rintro rfl; exact (mem_sdiff.mp hv).2 hu
    simp [D,cap,dot,ne,exact_full h e hu (bc hv) ne]
  let S := B.filter fun u => ∀ v ∈ A, D v u = 0
  have sb : S ⊆ B := filter_subset _ _
  have sc := Subset.trans sb bc
  have size : (B.card : ℤ) ≤ S.card + cost A B := by
    rw [flip]
    have bound (u : Word) (hu : u ∈ B) :
        (1 : ℤ) ≤ (if u ∈ S then 1 else 0) + ∑ v ∈ A, D u v := by
      have p (v : Word) (hv : v ∈ A) := pos (bc hu) (ac hv)
      split
      · exact le_add_of_nonneg_right (sum_nonneg p)
      · next hs =>
          have fail : ¬ ∀ v ∈ A, D v u = 0 := fun t => hs (mem_filter.mpr ⟨hu,t⟩)
          push Not at fail
          obtain ⟨v,hv,d⟩ := fail
          have eq : D v u = D u v := by simp [D,cap,dot,inter_comm,eq_comm]
          have := single_le_sum p hv
          have := p v hv
          omega
    have z := sum_le_sum bound
    rw [sum_add_distrib, ← sum_filter] at z
    have ft : B.filter (fun u => u ∈ S) = S := by ext u; simp [and_iff_right_of_imp (@sb u)]
    simpa [ft,cost] using z
  have bcard : (B.card : ℤ) = 16 + loss C x := by
    have := card_sdiff_add_card_eq_card ac
    have ca : (A.card : ℤ) = deg C x := star_card C x
    unfold loss; change B.card + A.card = C.card at this; omega
  have small : 12 ≤ S.card := by
    have := deg_bound h x
    by_cases e : loss C x = 0
    · have := full e; omega
    omega
  have bound : cost S S + 2 * (12 : ℕ) ≤ 2 * (S.card : ℤ) + 8 := by
    have z := splitCost h (Subset.rfl : C ⊆ C) ac
    change cost A A + 2 * cost A B + cost B B = cost C C at z
    have z' := splitCost h bc sb
    have ec : B \ S ⊆ C := Subset.trans sdiff_subset bc
    have := cp sc ec
    have := cp ec ec
    have := cp ac ac
    change cost C C ≤ _ at hd
    omega
  obtain ⟨R,rs,rcard,rgood⟩ := peel h 12 8 (by decide) S sc small bound
  have rc := Subset.trans rs sc
  obtain ⟨T,tr,tcard,tgood⟩ := peel h 8 0 (by decide) R rc (by omega) (by omega)
  refine ⟨R,T,rc,tr,rcard,tcard,?_,?_,rgood⟩
  · intro u hr
    have hu := rs hr
    exact ⟨fun hu' => (mem_sdiff.mp (sb hu)).2 (mem_filter.mpr ⟨sc hu,hu'⟩), (mem_filter.mp hu).2⟩
  · intro u hu v hv
    have tc := Subset.trans tr rc
    have a : D u v ≤ ∑ w ∈ T, D u w := single_le_sum (fun w hw => pos (tc hu) (tc hw)) hv
    have b : (∑ w ∈ T, D u w) ≤ cost T T :=
      single_le_sum (fun i hi => sum_nonneg fun j hj => pos (tc hi) (tc hj)) hu
    exact le_antisymm (a.trans (b.trans tgood)) (pos (tc hu) (tc hv))
end K8
#print axioms K8.extract24
