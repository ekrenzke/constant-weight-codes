import Cycle24

/- Charge arcs against translates of {0, jump, offset}. Every arc has
   score ≥ 6; every triple occurs in at most one arc. Thus there are
   at most ⌊23·16/6⌋ = 61 arcs outside a full point. -/
namespace CyclicLink
open Finset Function
namespace Weighted

def jump : Fin 16 → R := ![1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4]
def offset : Fin 16 → R := ![4,5,6,7,7,7,9,11,12,16,19,20,21,21,12,18]

def charge (W : Finset R) (i : R) : ℕ :=
  if i ∈ W then ∑ j, if i+jump j ∈ W ∧ i+offset j ∈ W then 1 else 0 else 0

def score (W : Finset R) := ∑ i, charge W i

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
lemma packed85 :
    ∀ a : R, 0 < a.val →
    ∀ b : R, a.val < b.val → ok 0 a b →
    ∀ x : R, b.val < x.val → ok 0 a x → ok 0 b x → ok a b x →
    ∀ y : R, x.val < y.val → ok 0 a y → ok 0 b y → ok 0 x y → ok a b y → ok a x y → ok b x y →
    ∀ z : R, y.val < z.val → ok 0 a z → ok 0 b z → ok 0 x z → ok 0 y z → ok a b z → ok a x z → ok a y z → ok b x z → ok b y z → ok x y z →
    6 ≤ score {0,a,b,x,y,z} := by decide +kernel

lemma score0 {W : Finset R} (h : valid W) (hw : W.card = 6) (h0 : 0 ∈ W) : 6 ≤ score W := by
  obtain ⟨a,b,x,y,z,h1,h2,h3,h4,hset⟩ := sorted5 (s:=W.erase 0) (by rw [card_erase_of_mem h0,hw])
  have ha : a ∈ W.erase 0 := by simp [hset]
  have hb : b ∈ W.erase 0 := by simp [hset]
  have hx : x ∈ W.erase 0 := by simp [hset]
  have hy : y ∈ W.erase 0 := by simp [hset]
  have hz : z ∈ W.erase 0 := by simp [hset]
  have hp : 0 < a.val := Nat.pos_of_ne_zero (fun e => (mem_erase.mp ha).1 (Fin.ext e))
  have hw' : W = {0,a,b,x,y,z} := by rw [← hset,insert_erase h0]
  have ia := (mem_erase.mp ha).2
  have ib := (mem_erase.mp hb).2
  have ix := (mem_erase.mp hx).2
  have iy := (mem_erase.mp hy).2
  have iz := (mem_erase.mp hz).2
  have i0 := h0
  rw [hw']
  exact packed85 a hp
    b h1
    (h _ i0 _ ia _ ib)
    x h2
    (h _ i0 _ ia _ ix)
    (h _ i0 _ ib _ ix)
    (h _ ia _ ib _ ix)
    y h3
    (h _ i0 _ ia _ iy)
    (h _ i0 _ ib _ iy)
    (h _ i0 _ ix _ iy)
    (h _ ia _ ib _ iy)
    (h _ ia _ ix _ iy)
    (h _ ib _ ix _ iy)
    z h4
    (h _ i0 _ ia _ iz)
    (h _ i0 _ ib _ iz)
    (h _ i0 _ ix _ iz)
    (h _ i0 _ iy _ iz)
    (h _ ia _ ib _ iz)
    (h _ ia _ ix _ iz)
    (h _ ia _ iy _ iz)
    (h _ ib _ ix _ iz)
    (h _ ib _ iy _ iz)
    (h _ ix _ iy _ iz)
lemma score_ge {W : Finset R} (h : valid W) (hw : W.card = 6) : 6 ≤ score W := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < W.card by omega)
  have hh : 0 ∈ slideBy (-t) W := by simpa using (slide_mem (i:=t) (t:=-t) (W:=W)).mpr ht
  refine (score0 (shift_valid h (-t)) ((slide_card _ _).trans hw) hh).trans_eq ?_
  symm
  apply Fintype.sum_equiv (Equiv.addRight (-t))
  intro i
  simp only [Equiv.coe_addRight, charge, add_right_comm i (-t), slide_mem]

variable {X : Type} [Fintype X]
lemma impossible85 (f : X → Finset R) (n : 62 ≤ Fintype.card X)
    (pk : ∀ x y, x ≠ y → (f x ∩ f y).card ≤ 2)
    (hw : ∀ x, (f x).card = 6) (hv : ∀ x, valid (f x)) : False := by
  classical
  have h (i : R) (j : Fin 16) :
      (∑ x, if i ∈ f x ∧ i+jump j ∈ f x ∧ i+offset j ∈ f x then 1 else 0) ≤ 1 := by
    rw [← card_filter]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_,hx1,hx2,hx3⟩ := mem_filter.mp hx
    obtain ⟨_,hy1,hy2,hy3⟩ := mem_filter.mp hy
    by_contra hn
    have ⟨a,b,c⟩ := (by decide +kernel : ∀ (i : R) (j : Fin 16),
      i ≠ i+jump j ∧ i ≠ i+offset j ∧ i+jump j ≠ i+offset j) i j
    exact (pk x y hn).not_gt (two_lt_card.mpr ⟨i,mem_inter.mpr ⟨hx1,hy1⟩,
      i+jump j,mem_inter.mpr ⟨hx2,hy2⟩,i+offset j,mem_inter.mpr ⟨hx3,hy3⟩,a,b,c⟩)
  have lo : (∑ _ : X, 6) ≤ ∑ x : X, score (f x) := sum_le_sum fun x _ => score_ge (hv x) (hw x)
  have hi : (∑ x : X, score (f x)) ≤ ∑ _ : R, ∑ _ : Fin 16, 1 := by
    unfold score
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    refine le_trans ?_ (sum_le_sum (fun j _ => h i j))
    rw [sum_comm (s:= (univ : Finset (Fin 16)))]
    apply sum_le_sum
    intro x _
    by_cases h1 : i ∈ f x <;> simp [charge,h1]
  simp [R] at lo hi
  omega

end Weighted
open Weighted
open CWBounds SmallLeave
theorem cap22_85 (C : Code) (hc : IsCode 24 8 6 C) (h : 85 ≤ C.card) : Cap C 1 22 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have size : Cap C 2 5 := step hc h3 (by decide)
  have h1 : Cap C 1 23 := step hc size (by decide)
  intro A ha
  obtain ⟨z,rfl⟩ := card_eq_one.mp ha
  by_contra! hn
  have d1 : deg C {z} = 23 := by have := h1 {z} (by simp); omega
  have d2 (y : Y) (e : z ≠ y) : deg C {z,y} = 5 := by
    have t := deficit hc size (A:={z}) (h:=1) (by simp)
    have b := single_le_sum (f:=fun x => 5 - deg C (insert x {z}))
      (fun _ _ => Nat.zero_le _) (show y ∈ univ \ ({z} : Word) by simp [e.symm])
    have b' : 5 - deg C {y,z} = 0 := by omega
    rw [Finset.pair_comm] at b'
    have := size {z,y} (by simp [e])
    omega
  have countL : (lines z C).card = 23 := by simpa [deg, lines] using d1
  let S : Plane (points z) (lines z C) := {
    np := by rw [Fintype.card_coe];simp [points,Y]
    nl := (Fintype.card_coe _).trans countL
    i := fun p l => if p.val ∈ l.val then 1 else 0
    le := by intros;split <;> decide
    row := fun p => (rowcnt p).trans (d2 _ (nz p).symm)
    col := colcnt hc
    uniq := by
      intro p q l k e a b c d
      simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not] at a b c d
      exact Subtype.ext (no3 hc (lk l).1 (lk k).1 (nz p) (fun eq => e (Subtype.ext eq))
        (nz q).symm (mem_inter.mpr ⟨a,b⟩) (mem_inter.mpr ⟨(lk l).2,(lk k).2⟩) (mem_inter.mpr ⟨c,d⟩)) }
  obtain ⟨e,he,H⟩ := S.model
  let g : R → Y := fun i => (e i).val
  have hg : Injective g := Subtype.val_injective.comp he.1
  let f : rest z C → Finset R := fun x => univ.filter (fun i => g i ∈ x.val)
  have mem (x : rest z C) (i : R) : i ∈ f x ↔ g i ∈ x.val := by simp [f]
  apply impossible85 f
  · have t := card_filter_add_card_filter_not (s:=C) (z ∈ ·)
    change (lines z C).card + (rest z C).card = C.card at t
    rw [Fintype.card_coe];omega
  · intro x y hxy
    refine le_trans ?_ (pk hc (extw x).1 (extw y).1 (fun a => hxy (Subtype.ext a)))
    apply card_le_card_of_injOn g _ hg.injOn
    intro i hi
    simpa only [coe_inter,Set.mem_inter_iff,mem_coe,mem] using hi
  · intro x
    have eq : (f x).image g = x.val := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (mem x i).mp hi
      · intro hp
        have hn : p ≠ z := by rintro rfl;exact (extw x).2 hp
        obtain ⟨i,hi⟩ := he.2 ⟨p,mem_erase.mpr ⟨hn,mem_univ _⟩⟩
        have eg : g i = p := congrArg Subtype.val hi
        exact mem_image.mpr ⟨i,(mem x i).mpr (eg.symm ▸ hp),eg⟩
    rw [← card_image_of_injective _ hg,eq,hc.1 _ (extw x).1]
  · intro x a ha b hb c hcx
    by_contra h
    obtain ⟨ba,ca,bc,t,ht,hb',hc'⟩ := blockTable _ _ h
    obtain ⟨l,hl⟩ := H (a-t)
    have hit (z : R) (hz : t+(z-a) ∈ D) : g z ∈ l.val := by
      have u := hl _ hz
      rw [show t+(z-a)+(a-t)=z by abel] at u
      simpa [S,g] using u
    have eq := no3 hc (extw x).1 (lk l).1
      (hg.ne (sub_ne_zero.mp ba).symm) (hg.ne (sub_ne_zero.mp ca).symm)
      (hg.ne (show b ≠ c by rintro rfl;exact bc rfl))
      (mem_inter.mpr ⟨(mem x a).mp ha,hit a (by simpa)⟩)
      (mem_inter.mpr ⟨(mem x b).mp hb,hit b hb'⟩)
      (mem_inter.mpr ⟨(mem x c).mp hcx,hit c hc'⟩)
    exact (extw x).2 (eq.symm ▸ (lk l).2)

theorem cap22_86 (C : Code) (hc : IsCode 24 8 6 C) (h : 86 ≤ C.card) : Cap C 1 22 :=
  cap22_85 C hc (by omega)
end CyclicLink
