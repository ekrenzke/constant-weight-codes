import CWBounds

/-
In a packing of 4-sets by 5-sets, the leave is the family of uncovered
4-sets. We exploit the structure of leaves when the length is 1 mod 6
and the packing is very large.
-/
namespace Leave4
open Finset CWBounds

variable {α : Type} [DecidableEq α] [Fintype α]
variable {C L : Finset (Finset α)} {p : Finset α} {k : ℕ}

def deg (C : Finset (Finset α)) (p : Finset α) := #{s ∈ C | p ⊆ s}

def Uniform (C : Finset (Finset α)) (k : ℕ) := ∀ s ∈ C, #s = k

lemma step (u : Uniform C k) (p : Finset α) :
    ∑ z ∈ univ \ p, deg C (insert z p) = deg C p * (k - #p) := by
  unfold deg
  simp only [card_filter, sum_comm (s := univ \ p)]
  rw [sum_mul]
  apply sum_congr rfl
  intro s hs
  by_cases hp : p ⊆ s
  · simp only [insert_subset_iff, hp, and_true, ite_true, one_mul]
    rw [← card_filter]
    have h : {z ∈ univ \ p | z ∈ s} = s \ p := by ext; simp [and_comm]
    rw [h, card_sdiff_of_subset hp, u _ hs]
  · simp [insert_subset_iff, hp]

lemma step_empty (u : Uniform C k) : ∑ z, deg C {z} = #C * k := by
  simpa [deg] using step u ∅

omit [Fintype α] in
lemma deg_card (u : Uniform C k) (h : #p = k) :
    deg C p = if p ∈ C then 1 else 0 := by
  have eq : {s ∈ C | p ⊆ s} = {s ∈ C | s = p} := by
    ext s
    rw [mem_filter, mem_filter]
    refine and_congr_right fun hs => ⟨fun hps => ?_, fun he => he ▸ Subset.rfl⟩
    exact (eq_of_subset_of_card_le hps (by rw [u _ hs, h])).symm
  rw [deg, eq]
  by_cases h : p ∈ C <;> simp [filter_eq',h]

lemma deg_four {n : ℕ} {D : Finset (Finset (Fin n))} (hD : IsCode n 4 5 D)
    {q : Finset (Fin n)} (h : #q = 4) : deg D q ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, hqx⟩ := mem_filter.mp hx
  obtain ⟨hy, hqy⟩ := mem_filter.mp hy
  by_contra hne
  have hxy : x \ y ⊆ x \ q := fun a ha =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, fun h => (mem_sdiff.mp ha).2 (hqy h)⟩
  have hyx : y \ x ⊆ y \ q := fun a ha =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, fun h => (mem_sdiff.mp ha).2 (hqx h)⟩
  have hd := hD.2 x hx y hy hne
  have ha := card_le_card hxy
  have hb := card_le_card hyx
  have hc := card_union_le (x \ y) (y \ x)
  rw [card_sdiff_of_subset hqx, hD.1 _ hx, h] at ha
  rw [card_sdiff_of_subset hqy, hD.1 _ hy, h] at hb
  omega

lemma add_ones {n : ℕ} {D : Finset (Finset (Fin n))} (hD : IsCode n 4 5 D) :
    ∃ L, Uniform L 4 ∧ ∀ q, #q = 4 → deg L q + deg D q = 1 := by
  let L : Finset (Finset (Fin n)) := {q ∈ powersetCard 4 univ | deg D q = 0}
  have u : Uniform L 4 := fun s hs => (mem_powersetCard.mp (mem_filter.mp hs).1).2
  refine ⟨L, u, fun q hq => ?_⟩
  rw [deg_card u hq]
  have := deg_four hD hq
  simp only [L, mem_filter, mem_powersetCard, subset_univ, hq, and_self, true_and]
  split <;> omega

lemma descend {a b t : ℕ} (u : Uniform L 4) (v : Uniform C 5)
    (hp : #p = t)
    (h : ∀ q, #q = t + 1 → deg L q + a * deg C q = b) :
    deg L p * (4 - t) + a * (deg C p * (5 - t)) = (Fintype.card α - t) * b := by
  subst t
  rw [← step u, ← step v, mul_sum, ← sum_add_distrib]
  have hs : ∀ z ∈ univ \ p, deg L (insert z p) + a * deg C (insert z p) = b :=
    fun z hz => h _ (card_insert_of_notMem (mem_sdiff.mp hz).2)
  rw [sum_congr rfl hs, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ]

lemma descend3 (u : Uniform L 4) (v : Uniform C 5)
    (h : ∀ q, #q = 4 → deg L q + deg C q = 1) :
    ∀ q, #q = 3 → deg L q + 2 * deg C q = Fintype.card α - 3 := by
  intro q hq
  have := descend (a := 1) (b := 1) u v hq (by simpa using h)
  omega

lemma descend2 (u : Uniform L 4) (v : Uniform C 5)
    (h : ∀ q, #q = 4 → deg L q + deg C q = 1) :
    ∀ q, #q = 2 → 2 * deg L q + 6 * deg C q = (Fintype.card α - 2) * (Fintype.card α - 3) := by
  intro q hq
  have := descend u v hq (descend3 u v h)
  omega

end Leave4


namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L : Finset (Finset α)} {x y z w v : α}

/- Q x y z is the neighborhood of z in the graph linking x,y. -/
def Q (L : Finset (Finset α)) (x y z : α) : Finset α := {w | {x,y,z,w} ∈ L}

def N (L : Finset (Finset α)) (x y : α) : Finset α := {z | (Q L x y z).Nonempty}

lemma memQ : w ∈ Q L x y z ↔ {x,y,z,w} ∈ L := by simp [Q]
lemma memN : z ∈ N L x y ↔ (Q L x y z).Nonempty := by simp [N]

lemma Q12 : Q L x y z = Q L y x z := by
  ext; rw [memQ, memQ, insert_comm]
lemma Q23 : Q L x y z = Q L x z y := by
  ext; rw [memQ, memQ, insert_comm y]
lemma Q34 : w ∈ Q L x y z ↔ z ∈ Q L x y w := by
  rw [memQ, memQ, pair_comm z]

lemma Qne12 (u : Uniform L 4) (h : w ∈ Q L x y z) : x ≠ y := by
  have hk := u _ (memQ.mp h)
  rintro rfl
  rw [insert_idem] at hk
  have := card_insert_le x {z,w}
  have := card_insert_le z {w}
  rw [card_singleton] at this
  omega

lemma Qne34 (u : Uniform L 4) (h : w ∈ Q L x y z) : z ≠ w := by
  rw [Q23, Q12, Q34, Q23] at h
  exact Qne12 u h

lemma Qnot (u : Uniform L 4) : z ∉ Q L x y z := fun h => Qne34 u h rfl
lemma Qsub : Q L x y z ⊆ N L x y := fun _ h => memN.mpr ⟨z, Q34.mp h⟩

lemma cardQ (u : Uniform L 4) (h : #({x,y,z} : Finset α) = 3) :
    #(Q L x y z) = deg L {x,y,z} := by
  have hq : Q L x y z = {w ∈ univ \ {x,y,z} | insert w {x,y,z} ∈ L} := by
    ext w
    have he : insert w {x,y,z} = ({x,y,z,w} : Finset α) := by ext; simp; tauto
    rw [mem_filter, memQ, he, iff_comm, and_iff_right_iff_imp]
    intro hw
    refine mem_sdiff.mpr ⟨mem_univ _, fun e => ?_⟩
    have hk := u _ hw
    rw [← he, insert_eq_of_mem e, h] at hk
    omega
  rw [hq, card_filter, ← one_mul (deg L _)]
  have hs := step u {x,y,z}
  rw [h] at hs
  rw [one_mul, show deg L {x,y,z} = _ from (by simpa using hs.symm : deg L {x,y,z} = ∑ w ∈ univ \ {x,y,z}, deg L (insert w {x,y,z}))]
  exact sum_congr rfl fun w hw => (deg_card u (show #(insert w {x,y,z}) = 4 by
    rw [card_insert_of_notMem (mem_sdiff.mp hw).2,h])).symm

lemma cardQ' (u : Uniform L 4) (e : x ≠ y) (h : z ∉ ({x,y} : Finset α)) :
    #(Q L x y z) = deg L (insert z {x,y}) := by
  rw [Q23, Q12]
  apply cardQ u
  rw [card_insert_of_notMem h, card_pair e]

lemma Nnot (u : Uniform L 4) (h : z ∈ N L x y) : z ∉ ({x,y} : Finset α) := by
  obtain ⟨w, hw⟩ := memN.mp h
  rw [Q23] at hw
  have ha := Qne12 u hw
  rw [Q12, Q23] at hw
  have hb := Qne12 u hw
  simp [Ne.symm ha,hb]

lemma Nsum (u : Uniform L 4) (e : x ≠ y) :
    ∑ z ∈ N L x y, #(Q L x y z) = deg L {x,y} * 2 := by
  have hs : ∑ z ∈ univ \ {x,y}, #(Q L x y z) = deg L {x,y} * 2 := by
    rw [sum_congr rfl (fun z hz => cardQ' (z := z) u e (mem_sdiff.mp hz).2)]
    simpa [card_pair e] using step u {x,y}
  rw [← hs]
  apply sum_subset
  · exact fun z hz => mem_sdiff.mpr ⟨mem_univ _, Nnot u hz⟩
  intro z _ hz
  by_contra h
  exact hz (memN.mpr (card_ne_zero.mp h))

structure EvenLinks (L : Finset (Finset α)) : Prop where
  u : Uniform L 4
  even : ∀ p, #p = 3 → deg L p % 2 = 0

namespace EvenLinks
variable (h : EvenLinks L)
include h

lemma pairMode (e : x ≠ y) (hz : z ∈ N L x y) :
    2 ≤ #(Q L x y z) ∧ #(Q L x y z) % 2 = 0 := by
  have hp := Nnot h.u hz
  have he : #(Q L x y z) % 2 = 0 := by
    rw [cardQ' h.u e hp]
    exact h.even _ (by rw [card_insert_of_notMem hp, card_pair e])
  have := card_pos.mpr (memN.mp hz)
  omega

lemma limits (e : x ≠ y) : #(N L x y) ≤ deg L {x,y} ∧
    ∀ z ∈ N L x y, #(Q L x y z) < #(N L x y) := by
  constructor
  · have hs : ∑ _ ∈ N L x y, 2 ≤ ∑ z ∈ N L x y, #(Q L x y z) :=
      sum_le_sum fun _ hz => (h.pairMode e hz).1
    rw [sum_const, smul_eq_mul, Nsum h.u e] at hs
    omega
  · intro z hz
    apply card_lt_card
    exact ⟨Qsub, fun hsub => Qnot h.u (hsub hz)⟩

lemma noSingle (e : x ≠ y) : deg L {x,y} ≠ 1 := by
  intro h1
  have hn := (h.limits e).1
  have hs := Nsum h.u e
  have : (N L x y).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, h1] at hs
    omega
  obtain ⟨z,hz⟩ := this
  have hlt := (h.limits e).2 _ hz
  have := h.pairMode e hz
  omega

end EvenLinks
end Leave4

namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L : Finset (Finset α)} {x y z w v : α}
variable {A B C D : Finset α}

/- Good vertices are those whose links have the minimum pair degrees.
Each link at a good vertex is a disjoint union of octahedra. -/
structure Good (L : Finset (Finset α)) (x : α) : Prop extends EvenLinks L where
  tight : ∀ y, x ≠ y → deg L {x,y} = 4

namespace Good
variable (g : Good L x)
include g

lemma card2 (e : x ≠ y) (hz : z ∈ N L x y) : #(Q L x y z) = 2 := by
  have := g.tight _ e
  have := g.limits e
  have := g.pairMode e hz
  have := (g.limits e).2 _ hz
  omega

lemma card4 (e : x ≠ y) : #(N L x y) = 4 := by
  have hs := Nsum g.u e
  rw [sum_congr rfl (fun z hz => g.card2 e hz), sum_const, smul_eq_mul, g.tight _ e] at hs
  omega

/- A vertex not adjacent to z has exactly the same two neighbors as z. -/
lemma same (e : x ≠ y) (hz : z ∈ N L x y) (hv : v ∈ N L x y)
    (h : v ∉ Q L x y z) : Q L x y z = Q L x y v := by
  by_cases hvz : v = z
  · rw [hvz]
  let R := N L x y \ {v,z}
  have he : #(R) = 2 := by
    have hsub : ({v,z} : Finset α) ⊆ N L x y := by simp [insert_subset_iff,hv,hz]
    unfold R
    rw [card_sdiff_of_subset hsub, g.card4 e, card_pair hvz]
  have hs : Q L x y z ⊆ R := by
    intro r hr
    refine mem_sdiff.mpr ⟨Qsub hr, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl) <;> first | exact h hr | exact Qnot g.u hr
  have ht : Q L x y v ⊆ R := by
    intro r hr
    refine mem_sdiff.mpr ⟨Qsub hr, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl) <;> first | exact h (Q34.mp hr) | exact Qnot g.u hr
  exact (eq_of_subset_of_card_le hs (by rw [he,g.card2 e hz])).trans
    (eq_of_subset_of_card_le ht (by rw [he,g.card2 e hv])).symm

lemma comp (h : w ∈ Q L x y z) : Q L x y w = N L x y \ Q L x y z := by
  have e := Qne12 g.u h
  have hz : z ∈ N L x y := memN.mpr ⟨w,h⟩
  have hw := Qsub h
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨hv,h'⟩ := mem_sdiff.mp hv
    rw [Q34, ← g.same e hz hv h']
    exact (show w ∈ Q L x y z from by assumption)
  rw [card_sdiff_of_subset Qsub,g.card2 e hz,g.card2 e hw,g.card4 e]

lemma parallel (h : w ∈ Q L x y z) (hv : v ∈ Q L x y z) : Q L x y w = Q L x y v :=
  (g.comp h).trans (g.comp hv).symm

lemma card (h : w ∈ Q L x y z) : #(Q L x y z) = 2 :=
  g.card2 (Qne12 g.u h) (memN.mpr ⟨w,h⟩)

end Good

structure Fan (L : Finset (Finset α)) (x : α) (A B C : Finset α) : Prop where
  a : #A = 2
  b : #B = 2
  c : #C = 2
  faces : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, c ∈ Q L x a b

lemma Good.fan (g : Good L x) (h : w ∈ Q L x y z) :
    Fan L x (Q L x z w) (Q L x y w) (Q L x y z) := by
  have h1 : y ∈ Q L x z w := by rw [Q34, Q23]; exact h
  have h2 := Q34.mp h
  refine ⟨g.card h1, g.card h2, g.card h, ?_⟩
  intro a ha b hb c hc
  have hb' : b ∈ Q L x w a := by
    rw [g.parallel (show a ∈ Q L x w z by rw [Q23]; exact ha) (show y ∈ Q L x w z by rw [Q23]; exact h1), Q23]; exact hb
  have hc' : c ∈ Q L x a z := by
    rw [Q23, g.parallel ha h1, Q23]; exact hc
  rw [g.parallel (show b ∈ Q L x a w by rw [Q23]; exact hb') (show z ∈ Q L x a w by rw [Q23,Q34,Q23]; exact ha)]
  exact hc'

omit [DecidableEq α] [Fintype α] in
lemma pick {S : Finset α} (h : #S = 2) : S.Nonempty := card_pos.mp (by omega)

namespace Fan
variable (f : Fan L x A B C)
include f

lemma swap : Fan L x B A C :=
  ⟨f.b, f.a, f.c, fun b hb a ha c hc => by rw [Q23]; exact f.faces _ ha _ hb _ hc⟩
lemma flip : Fan L x A C B :=
  ⟨f.a, f.c, f.b, fun _ ha _ hc _ hb => Q34.mp (f.faces _ ha _ hb _ hc)⟩

lemma complete (g : Good L x) (hy : y ∈ A) (hz : z ∈ B) : Q L x y z = C := by
  obtain ⟨w,hw⟩ := pick f.c
  exact (eq_of_subset_of_card_le (fun c hc => f.faces y hy z hz c hc)
    (by rw [g.card (f.faces y hy z hz w hw),f.c])).symm

lemma union (g : Good L x) (hy : y ∈ A) : B ∪ C = N L x y := by
  obtain ⟨z,hz⟩ := pick f.b
  obtain ⟨w,hw⟩ := pick f.c
  have h := g.comp (f.faces _ hy _ hz _ hw)
  rw [f.complete g hy hz,f.flip.complete g hy hw] at h
  rw [h,sdiff_union_of_subset]
  rw [← f.complete g hy hz]
  exact Qsub

lemma unique (g : Good L x) {A' B' C' : Finset α} (f' : Fan L x A' B' C')
    (hy : y ∈ A) (hy' : y ∈ A') :
    A = A' ∧ ((B = B' ∧ C = C') ∨ (B = C' ∧ C = B')) := by
  obtain ⟨z,hz⟩ := pick f.b
  obtain ⟨w,hw⟩ := pick f.c
  have hz' : z ∈ B' ∪ C' := by rw [f'.union g hy', ← f.union g hy]; exact mem_union_left _ hz
  rcases mem_union.mp hz' with h|h
  · have ec := (f.complete g hy hz).symm.trans (f'.complete g hy' h)
    have hw' : w ∈ C' := ec ▸ hw
    exact ⟨(f.swap.flip.complete g hz hw).symm.trans (f'.swap.flip.complete g h hw'),
      Or.inl ⟨(f.flip.complete g hy hw).symm.trans (f'.flip.complete g hy' hw'),ec⟩⟩
  · have ec := (f.complete g hy hz).symm.trans (f'.flip.complete g hy' h)
    have hw' : w ∈ B' := ec ▸ hw
    exact ⟨(f.swap.flip.complete g hz hw).symm.trans (f'.flip.swap.flip.complete g h hw'),
      Or.inr ⟨(f.flip.complete g hy hw).symm.trans (f'.complete g hy' hw'),ec⟩⟩
end Fan
end Leave4

namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L : Finset (Finset α)} {x y z w v : α}
variable {A B C D : Finset α}

lemma Fan.sep (u : Uniform L 4) (f : Fan L x A B C) : Disjoint A B := by
  obtain ⟨c,hc⟩ := pick f.c
  exact disjoint_left.mpr fun a ha hb =>
    Qne12 u (show c ∈ Q L a a x by rw [Q23,Q12]; exact f.faces _ ha _ hb _ hc) rfl

lemma Fan.next (g : Good L x) (f : Fan L x B C D) (gy : Good L y)
    (hy : y ∈ B) (hz : z ∈ C) (hw : w ∈ D) : Fan L y (Q L y z w) C D := by
  have h : w ∈ Q L y x z := by rw [Q12]; exact f.faces _ hy _ hz _ hw
  have h' := gy.fan h
  rw [Q12 (x := y) (y := x) (z := w),Q12 (x := y) (y := x) (z := z),
    f.complete g hy hz,f.flip.complete g hy hw] at h'
  exact h'

structure Frame (L : Finset (Finset α)) (A B C D : Finset α) : Prop where
  a : #A = 2
  b : #B = 2
  c : #C = 2
  d : #D = 2
  faces : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, d ∈ Q L a b c

/- Three good vertices with compatible fans suffice to force a frame. -/
structure Seed (L : Finset (Finset α)) (A B C D : Finset α) (x y z : α) : Prop where
  gx : Good L x
  gy : Good L y
  gz : Good L z
  hx : x ∈ A
  hy : y ∈ B
  hz : z ∈ C
  fx : Fan L x B C D
  fy : Fan L y A C D
  fz : Fan L z A B D

namespace Seed
variable (s : Seed L A B C D x y z)
include s
lemma swap : Seed L B A C D y x z :=
  ⟨s.gy,s.gx,s.gz,s.hy,s.hx,s.hz,s.fy,s.fx,s.fz.swap⟩
lemma flip : Seed L A C B D x z y :=
  ⟨s.gx,s.gz,s.gy,s.hx,s.hz,s.hy,s.fx.swap,s.fz,s.fy⟩

lemma more (g : Good L v) (hv : v ∈ A) : Fan L v B C D := by
  obtain ⟨w,hw⟩ := pick s.fx.c
  have f := s.fy.next s.gy g hv s.hz hw
  rw [Q12,s.fz.flip.complete s.gz hv hw] at f
  exact f

lemma last (g : Good L v) (hv : v ∈ D) : Fan L v A B C := by
  have f := s.fx.flip.swap.next s.gx g hv s.hy s.hz
  rw [Q12,Q23,s.fy.swap.flip.complete s.gy s.hz hv] at f
  exact f

end Seed

namespace Frame
variable (f : Frame L A B C D)
include f
lemma swap : Frame L B A C D :=
  ⟨f.b,f.a,f.c,f.d,fun _ ha _ hb _ hc _ hd => by rw [Q12]; exact f.faces _ hb _ ha _ hc _ hd⟩
lemma flip : Frame L A C B D :=
  ⟨f.a,f.c,f.b,f.d,fun _ ha _ hb _ hc _ hd => by rw [Q23]; exact f.faces _ ha _ hc _ hb _ hd⟩
lemma turn : Frame L A B D C :=
  ⟨f.a,f.b,f.d,f.c,fun _ ha _ hb _ hc _ hd => Q34.mp (f.faces _ ha _ hb _ hd _ hc)⟩
lemma fan (hx : x ∈ A) : Fan L x B C D := ⟨f.b,f.c,f.d,f.faces _ hx⟩
end Frame

end Leave4

namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U : Finset (Finset α)} {x y z w v : α}
variable {A B C D q : Finset α}

/- A frame gives a tile of 16 leave elements. Order of the four pairs is immaterial. -/
def tile (A B C D : Finset α) : Finset (Finset α) :=
  (A ×ˢ B ×ˢ C ×ˢ D).image fun p => {p.1,p.2.1,p.2.2.1,p.2.2.2}

omit [Fintype α] in
lemma mem_tile : q ∈ tile A B C D ↔
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, {a,b,c,d} = q := by
  simp only [tile,mem_image,Prod.exists,mem_product]
  grind

lemma tile12 : tile A B C D = tile B A C D := by
  ext q; simp only [mem_tile]
  constructor <;> rintro ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ <;>
    exact ⟨_,hb,_,ha,_,hc,_,hd,insert_comm ..⟩
lemma tile23 : tile A B C D = tile A C B D := by
  ext q; simp only [mem_tile]
  constructor <;> rintro ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ <;>
    exact ⟨_,ha,_,hc,_,hb,_,hd,by rw [insert_comm b]⟩
lemma tile34 : tile A B C D = tile A B D C := by
  ext q; simp only [mem_tile]
  constructor <;> rintro ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ <;>
    exact ⟨_,ha,_,hb,_,hd,_,hc,by rw [pair_comm c]⟩

structure Part (L T : Finset (Finset α)) (A B C D : Finset α) : Prop extends Frame L A B C D where
  eq : T = tile A B C D

def Through (L T : Finset (Finset α)) (x y z w : α) : Prop :=
  ∃ A B C D, Part L T A B C D ∧ x ∈ A ∧ y ∈ B ∧ z ∈ C ∧ w ∈ D

namespace Part
variable (p : Part L T A B C D)
include p
lemma p12 : Part L T B A C D := ⟨p.swap,p.eq.trans tile12⟩
lemma p23 : Part L T A C B D := ⟨p.flip,p.eq.trans tile23⟩
lemma p34 : Part L T A B D C := ⟨p.turn,p.eq.trans tile34⟩

lemma sub : T ⊆ L := by
  rw [p.eq]
  intro q hq
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := mem_tile.mp hq
  exact memQ.mp (p.faces _ ha _ hb _ hc _ hd)

lemma first (hq : q ∈ T) (hx : x ∈ q) :
    ∃ A B C D, Part L T A B C D ∧ x ∈ A ∧ ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, {x,b,c,d} = q := by
  rw [p.eq] at hq
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := mem_tile.mp hq
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,p,ha,_,hb,_,hc,_,hd,rfl⟩
  · exact ⟨_,_,_,_,p.p12,hb,_,ha,_,hc,_,hd,insert_comm ..⟩
  · exact ⟨_,_,_,_,p.p23.p12,hc,_,ha,_,hb,_,hd,by rw [insert_comm, insert_comm x b]⟩
  · exact ⟨_,_,_,_,p.p34.p23.p12,hd,_,ha,_,hb,_,hc,by rw [insert_comm,insert_comm x b,pair_comm x]⟩

lemma second (hq : q ∈ T) (hx : x ∈ q) (hy : y ∈ q) (e : x ≠ y) :
    ∃ A B C D, Part L T A B C D ∧ x ∈ A ∧ y ∈ B ∧ ∃ c ∈ C, ∃ d ∈ D, {x,y,c,d} = q := by
  obtain ⟨A,B,C,D,r,ha,b,hb,c,hc,d,hd,rfl⟩ := p.first hq hx
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with h|rfl|rfl|rfl
  · exact (e h.symm).elim
  · exact ⟨_,_,_,_,r,ha,hb,_,hc,_,hd,rfl⟩
  · exact ⟨_,_,_,_,r.p23,ha,hc,_,hb,_,hd,by rw [insert_comm y b]⟩
  · exact ⟨_,_,_,_,r.p34.p23,ha,hd,_,hb,_,hc,by rw [insert_comm y b,pair_comm y]⟩

lemma through (hq : ({x,y,z,w} : Finset α) ∈ T)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    Through L T x y z w := by
  obtain ⟨A,B,C,D,r,ha,hb,c,hc,d,hd,e⟩ := p.second hq (x := x) (y := y) (by simp) (by simp) xy
  have hz : z ∈ ({x,y,c,d} : Finset α) := by rw [e]; simp
  have hw : w ∈ ({x,y,c,d} : Finset α) := by rw [e]; simp
  simp only [mem_insert,mem_singleton,Ne.symm xz,Ne.symm yz,Ne.symm xw,Ne.symm yw,false_or] at hz hw
  rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
  · exact (zw rfl).elim
  · exact ⟨_,_,_,_,r,ha,hb,hc,hd⟩
  · exact ⟨_,_,_,_,r.p34,ha,hb,hd,hc⟩
  · exact (zw rfl).elim
end Part
end Leave4

namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U : Finset (Finset α)} {x y z w v : α}
variable {A B C D q : Finset α}

lemma Frame.one (f : Frame L A B C D) (u : Uniform L 4)
    (_ha : x ∈ A) (hb : y ∈ B) (hc : z ∈ C) (hd : w ∈ D) (hv : v ∈ A)
    (hv' : v ∈ ({x,y,z,w} : Finset α)) : v = x := by
  have h := f.faces _ hv _ hb _ hc _ hd
  simp only [mem_insert, mem_singleton] at hv'
  rcases hv' with e|rfl|rfl|rfl
  · exact e
  · exact (Qne12 u h rfl).elim
  · rw [Q23] at h; exact (Qne12 u h rfl).elim
  · rw [Q34,Q23] at h; exact (Qne12 u h rfl).elim

lemma Part.size (p : Part L T A B C D) (u : Uniform L 4) : #T = 16 := by
  rw [p.eq,tile,card_image_of_injOn]
  · simp only [card_product,p.a,p.b,p.c,p.d]
  rintro ⟨a,b,c,d⟩ hp ⟨a',b',c',d'⟩ hp' eq
  simp only [mem_coe,mem_product] at hp hp'
  obtain ⟨ha,hb,hc,hd⟩ := hp
  obtain ⟨ha',hb',hc',hd'⟩ := hp'
  change ({a,b,c,d} : Finset α) = {a',b',c',d'} at eq
  have ea := p.one u ha hb hc hd ha' (by rw [eq]; simp)
  have eb := p.swap.one u hb ha hc hd hb' (by rw [insert_comm,eq]; simp)
  have ec := p.flip.swap.one u hc ha hb hd hc' (by rw [insert_comm,insert_comm c b,eq]; simp)
  have ed := p.turn.flip.swap.one u hd ha hb hc hd' (by rw [insert_comm,insert_comm d b,pair_comm d,eq]; simp)
  simp [ea,eb,ec,ed]

end Leave4
namespace Leave4
open Finset CWBounds
variable {α : Type} [DecidableEq α] [Fintype α]
variable {C L : Finset (Finset α)} {m b : ℕ}

/- m = Johnson limit on each pair, b = Johnson limit on each vertex. -/
lemma gaps (v : Uniform C 5) (h : EvenLinks L)
    (pairs : ∀ p, #p = 2 → 2 * deg L p + 6 * deg C p = 8 + 6*m)
    (hm : (Fintype.card α - 1) * m = 4*b) (x : α) :
    3 * deg L {x} + 12 * deg C {x} = 4 * (Fintype.card α - 1) + 12*b ∧
    deg C {x} ≤ b ∧ (deg C {x} = b → Good L x) := by
  have u := h.u
  have step1 := step u {x}
  have step2 := step v {x}
  have tot : ∑ z ∈ univ \ {x}, (2 * deg L (insert z {x}) + 6 * deg C (insert z {x})) =
      (Fintype.card α - 1) * (8 + 6*m) := by
    rw [sum_congr rfl (fun z hz => pairs _ (by
      rw [card_insert_of_notMem (mem_sdiff.mp hz).2,card_singleton])),sum_const,
      smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_singleton,card_univ]
  rw [sum_add_distrib,← mul_sum,← mul_sum,step1,step2,card_singleton,mul_add,
    mul_left_comm (Fintype.card α - 1) 6,hm] at tot
  have base : ∑ _z ∈ univ \ {x}, 4 = (Fintype.card α - 1) * 4 := by
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_singleton,card_univ]
  have lb : ∀ z ∈ univ \ {x}, 4 ≤ deg L (insert z {x}) := by
    intro z hz
    have e := (mem_sdiff.mp hz).2
    have := pairs (insert z {x}) (by rw [card_insert_of_notMem e,card_singleton])
    have := h.noSingle (show z ≠ x by simpa using e)
    omega
  have low := sum_le_sum lb
  rw [step1,base,card_singleton] at low
  refine ⟨by omega,by omega,fun he => ⟨h,?_⟩⟩
  intro y e
  rw [pair_comm]
  have hy : y ∈ univ \ {x} := by simp [Ne.symm e]
  by_contra hn
  have lt := sum_lt_sum lb ⟨y,hy,lt_of_le_of_ne (lb y hy) (Ne.symm hn)⟩
  rw [step1,base,card_singleton] at lt
  omega

lemma total (v : Uniform C 5) (h : EvenLinks L)
    (pairs : ∀ p, #p = 2 → 2 * deg L p + 6 * deg C p = 8 + 6*m)
    (hm : (Fintype.card α - 1) * m = 4*b) :
    12 * #L + 60 * #C = Fintype.card α * (4 * (Fintype.card α - 1) + 12*b) := by
  have ht := sum_congr (s₁ := univ) rfl (fun x _ => (gaps v h pairs hm x).1)
  rw [sum_add_distrib,← mul_sum,← mul_sum,step_empty h.u,step_empty v,
    sum_const,smul_eq_mul,card_univ] at ht
  omega

end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}

structure Black (L : Finset (Finset α)) (K : Finset α) : Prop where
  u : Uniform L 4
  five : #K = 5
  good : ∀ {x}, x ∉ K → Good L x

/- Complete tiles seen by three white points, even if their all-black
transversals are not actually in L. -/
structure Dense (L : Finset (Finset α)) (K : Finset α) (T : Finset (Finset α)) : Prop where
  u : Uniform T 4
  part : ∃ A B C D, Part T T A B C D
  mixed : ∀ {q}, q ∈ T → ¬q ⊆ K → q ∈ L
  rich : ∃ q ∈ T, 3 ≤ #(q \ K)

lemma nonblack {x : α} (hx : x ∉ K) (h : x ∈ q) : ¬q ⊆ K := fun hf => hx (hf h)

namespace Dense
variable (t : Dense L K T)
include t

lemma fan (p : Part T T A B C D) (hx : x ∈ A) (gx : x ∉ K) : Fan L x B C D := by
  refine ⟨p.b,p.c,p.d,?_⟩
  intro y hy z hz w hw
  exact memQ.mpr (t.mixed (memQ.mp (p.faces _ hx _ hy _ hz _ hw)) (nonblack gx (by simp)))

lemma two (p : Part T T A B C D) : ¬ (B ⊆ K ∧ C ⊆ K) := by
  rintro ⟨bk,ck⟩
  obtain ⟨q,hq,large⟩ := t.rich
  rw [p.eq] at hq
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := mem_tile.mp hq
  have sub : ({a,b,c,d} : Finset α) \ K ⊆ {a,d} := by
    intro i hi
    obtain ⟨hi,wi⟩ := mem_sdiff.mp hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · simp
    · exact (wi (bk hb)).elim
    · exact (wi (ck hc)).elim
    · simp
  have := card_le_card sub
  have := card_insert_le a ({d} : Finset α)
  rw [card_singleton] at this
  omega

lemma det (h : Black L K) (p : Part T T A B C D) (r : Dense L K U)
    {A' : Finset α} (p' : Part U U A' B C D) : A = A' := by
  obtain ⟨w,hw⟩ := pick p.d
  by_cases b : B ⊆ K
  · obtain ⟨z,hz,gz⟩ := not_subset.mp (fun c => t.two p ⟨b,c⟩)
    obtain ⟨y,hy⟩ := pick p.b
    exact ((t.fan p.p23.p12 hz gz).swap.flip.complete (h.good gz) hy hw).symm.trans
      ((r.fan p'.p23.p12 hz gz).swap.flip.complete (h.good gz) hy hw)
  obtain ⟨y,hy,gy⟩ := not_subset.mp b
  obtain ⟨z,hz⟩ := pick p.c
  exact ((t.fan p.p12 hy gy).swap.flip.complete (h.good gy) hz hw).symm.trans
    ((r.fan p'.p12 hy gy).swap.flip.complete (h.good gy) hz hw)

lemma unique (h : Black L K) (r : Dense L K U) (a : q ∈ T) (b : q ∈ U) (g : ¬q ⊆ K) : T = U := by
  obtain ⟨_,_,_,_,pt⟩ := t.part
  obtain ⟨_,_,_,_,pu⟩ := r.part
  obtain ⟨x,hx,wx⟩ := not_subset.mp g
  obtain ⟨A,B,C,D,p,ha,y,hb,z,hc,w,hd,rfl⟩ := pt.first a hx
  have gx := h.good wx
  have f := t.fan p ha wx
  have l := f.faces _ hb _ hc _ hd
  have ne : ∀ {i j k l : α}, l ∈ Q L i j k → i ≠ j := fun hq => Qne12 h.u hq
  have xy := ne l
  have xz := ne (show w ∈ Q L x z y by rw [Q23]; exact l)
  have xw := ne (show z ∈ Q L x w y by rw [Q23,Q34]; exact l)
  have yz := ne (show w ∈ Q L y z x by rw [Q23,Q12]; exact l)
  have yw := ne (show z ∈ Q L y w x by rw [Q23,Q12,Q34]; exact l)
  have zw := Qne34 h.u l
  obtain ⟨A',B',C',D',p',ha',hb',hc',hd'⟩ := pu.through b xy xz xw yz yw zw
  have f' := r.fan p' ha' wx
  have eb := (f.swap.flip.complete gx hc hd).symm.trans (f'.swap.flip.complete gx hc' hd')
  have ec := (f.flip.complete gx hb hd).symm.trans (f'.flip.complete gx hb' hd')
  have ed := (f.complete gx hb hc).symm.trans (f'.complete gx hb' hc')
  subst B' C' D'
  have ea := t.det h p r p'
  exact p.eq.trans (by rw [ea]; exact p'.eq.symm)
end Dense

lemma sep_ne (d : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  fun e => disjoint_left.mp d (e ▸ hx : y ∈ A) hy

lemma Seed.dense (s : Seed L A B C D x y z) (h : Black L K) (gx : x ∉ K) (gy : y ∉ K) (gz : z ∉ K) :
    Dense L K (tile A B C D) := by
  have ab := s.fz.sep h.u
  have ac := s.fy.sep h.u
  have ad := s.fy.flip.sep h.u
  have bc := s.fx.sep h.u
  have bd := s.fx.flip.sep h.u
  have cd := s.fx.swap.flip.sep h.u
  constructor
  · intro q hq
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := mem_tile.mp hq
    exact card_eq_four.mpr ⟨_,_,_,_,sep_ne ab ha hb,sep_ne ac ha hc,sep_ne ad ha hd,
      sep_ne bc hb hc,sep_ne bd hb hd,sep_ne cd hc hd,rfl⟩
  · refine ⟨A,B,C,D,⟨⟨s.fy.a,s.fx.a,s.fx.b,s.fx.c,?_⟩,rfl⟩⟩
    intro a ha b hb c hc d hd
    exact memQ.mpr (mem_tile.mpr ⟨_,ha,_,hb,_,hc,_,hd,rfl⟩)
  · intro q hq g
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := mem_tile.mp hq
    by_cases wa : a ∉ K
    · exact memQ.mp ((s.more (h.good wa) ha).faces _ hb _ hc _ hd)
    by_cases wb : b ∉ K
    · rw [insert_comm]; exact memQ.mp ((s.swap.more (h.good wb) hb).faces _ ha _ hc _ hd)
    by_cases wc : c ∉ K
    · rw [insert_comm b,insert_comm]; exact memQ.mp ((s.flip.swap.more (h.good wc) hc).faces _ ha _ hb _ hd)
    have wd : d ∉ K := by simpa [insert_subset_iff,not_not.mp wa,not_not.mp wb,not_not.mp wc] using g
    rw [pair_comm c,insert_comm b,insert_comm]
    exact memQ.mp ((s.last (h.good wd) hd).faces _ ha _ hb _ hc)
  obtain ⟨d,hd⟩ := pick s.fx.c
  refine ⟨_,mem_tile.mpr ⟨_,s.hx,_,s.hy,_,s.hz,_,hd,rfl⟩,?_⟩
  have h3 : #({x,y,z} : Finset α) = 3 := card_eq_three.mpr ⟨_,_,_,sep_ne ab s.hx s.hy,
    sep_ne ac s.hx s.hz,sep_ne bc s.hy s.hz,rfl⟩
  rw [← h3]
  exact card_le_card (by simp [insert_subset_iff,gx,gy,gz])

lemma Fan.dense (h : Black L K) (wx : x ∉ K) (f : Fan L x B C D)
    (gb : ¬ B ⊆ K) (gc : ¬ C ⊆ K) : ∃ A, x ∈ A ∧ Dense L K (tile A B C D) := by
  obtain ⟨y,hy,wy⟩ := not_subset.mp gb
  obtain ⟨z,hz,wz⟩ := not_subset.mp gc
  have gx := h.good wx
  have gy := h.good wy
  have gz := h.good wz
  obtain ⟨w,hw⟩ := pick f.c
  have hx : x ∈ Q L y z w := by rw [Q34,Q23,Q12]; exact f.faces _ hy _ hz _ hw
  have fz := f.swap.next gx gz hz hy hw
  rw [Q12] at fz
  exact ⟨_,hx,Seed.dense ⟨gx,gy,gz,hx,hy,hz,f,f.next gx gy hy hz hw,fz⟩ h wx wy wz⟩

noncomputable def panels (L : Finset (Finset α)) (K : Finset α) : Finset (Finset (Finset α)) := by
  classical
  exact {T | Dense L K T}

lemma mem_panels : T ∈ panels L K ↔ Dense L K T := by classical simp [panels]
end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}

lemma Dense.size (t : Dense L K T) : #T = 16 := by
  obtain ⟨_,_,_,_,p⟩ := t.part
  exact p.size t.u

lemma Part.count (p : Part T T A B C D) (u : Uniform T 4) (f : Finset α → ℕ) :
    ∑ q ∈ T, f q = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f {a,b,c,d} := by
  have inj : Set.InjOn (fun t : α × α × α × α => ({t.1,t.2.1,t.2.2.1,t.2.2.2} : Finset α))
      (A ×ˢ B ×ˢ C ×ˢ D : Finset _) := by
    apply injOn_of_card_image_eq
    change #(tile A B C D) = _
    rw [← p.eq,p.size u]
    simp [p.a,p.b,p.c,p.d]
  conv_lhs => rw [p.eq,tile,sum_image inj]
  simp only [sum_product]

namespace Dense
variable (t : Dense L K T)
include t
lemma point (x : α) : 4 ∣ deg T {x} := by
  by_cases hn : {q ∈ T | {x} ⊆ q} = ∅
  · rw [deg,hn,card_empty]; exact dvd_zero _
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨hq,hx⟩ := mem_filter.mp hq
  obtain ⟨_,_,_,_,p⟩ := t.part
  obtain ⟨A,B,C,D,r,ha,-⟩ := p.first hq (singleton_subset_iff.mp hx)
  rw [deg,card_filter,r.count t.u]
  have e : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D,
      ({x} : Finset α) ⊆ {a,b,c,d} ↔ x = a := by
    intro a a' b b' c c' d d'
    rw [singleton_subset_iff]
    exact ⟨r.one t.u a' b' c' d' ha,fun ex => by simp [ex]⟩
  simp +contextual only [e]
  simp [r.b,r.c,r.d,ha]

lemma pair (he : #e = 2) : deg T e = 0 ∨ deg T e = 4 := by
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp he
  by_cases hn : {q ∈ T | {x,y} ⊆ q} = ∅
  · exact .inl (by simp [deg,hn])
  right
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨hq,hx⟩ := mem_filter.mp hq
  obtain ⟨_,_,_,_,p⟩ := t.part
  obtain ⟨A,B,C,D,r,ha,hb,-⟩ := p.second hq (hx (by simp)) (hx (by simp)) xy
  rw [deg,card_filter,r.count t.u]
  have e : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D,
      ({x,y} : Finset α) ⊆ {a,b,c,d} ↔ x = a ∧ y = b := by
    intro a a' b b' c c' d d'
    rw [insert_subset_iff,singleton_subset_iff]
    refine ⟨fun h => ⟨r.one t.u a' b' c' d' ha h.1, r.swap.one t.u b' a' c' d' hb ?_⟩,
      fun h => by simp [h]⟩
    rw [insert_comm]; exact h.2
  simp +contextual only [e]
  simp [r.c,r.d,ha,hb,ite_and]
end Dense

def dark (T : Finset (Finset α)) (K : Finset α) := T.filter (· ⊆ K)

lemma Dense.small (t : Dense L K T) : #(dark T K) ≤ 2 := by
  obtain ⟨A,B,C,D,p⟩ := t.part
  have bd : ∀ {E : Finset α}, #E = 2 → #(E ∩ K) ≤ 2 ∧ (#(E ∩ K) = 2 → E ⊆ K) := by
    intro E he
    have sub := inter_subset_left (s₁ := E) (s₂ := K)
    refine ⟨le_trans (card_le_card sub) he.le,fun h => ?_⟩
    exact (eq_of_subset_of_card_le sub (by omega)) ▸ inter_subset_right
  obtain ⟨aa,ak⟩ := bd p.a
  obtain ⟨bb,bk⟩ := bd p.b
  obtain ⟨cc,ck⟩ := bd p.c
  obtain ⟨dd,dk⟩ := bd p.d
  have ab : ¬(#(A ∩ K) = 2 ∧ #(B ∩ K) = 2) := fun h => t.two p.p23.p12 ⟨ak h.1,bk h.2⟩
  have ac : ¬(#(A ∩ K) = 2 ∧ #(C ∩ K) = 2) := fun h => t.two p.p12 ⟨ak h.1,ck h.2⟩
  have ad : ¬(#(A ∩ K) = 2 ∧ #(D ∩ K) = 2) := fun h => t.two p.p12.p34 ⟨ak h.1,dk h.2⟩
  have bc : ¬(#(B ∩ K) = 2 ∧ #(C ∩ K) = 2) := fun h => t.two p ⟨bk h.1,ck h.2⟩
  have bD : ¬(#(B ∩ K) = 2 ∧ #(D ∩ K) = 2) := fun h => t.two p.p34 ⟨bk h.1,dk h.2⟩
  have cd : ¬(#(C ∩ K) = 2 ∧ #(D ∩ K) = 2) := fun h => t.two p.p23.p34 ⟨ck h.1,dk h.2⟩
  have e : #(dark T K) = #(A ∩ K) * (#(B ∩ K) * (#(C ∩ K) * #(D ∩ K))) := by
    rw [dark,card_filter,p.count t.u]
    simp only [insert_subset_iff,singleton_subset_iff,ite_and,←ite_sum_zero,←card_filter,
      ←sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]
  rw [e]
  clear ak bk ck dk p t
  have all : (#(A ∩ K) ≤ 1 ∧ #(B ∩ K) ≤ 1 ∧ #(C ∩ K) ≤ 1) ∨
      (#(A ∩ K) ≤ 1 ∧ #(B ∩ K) ≤ 1 ∧ #(D ∩ K) ≤ 1) ∨
      (#(A ∩ K) ≤ 1 ∧ #(C ∩ K) ≤ 1 ∧ #(D ∩ K) ≤ 1) ∨
      (#(B ∩ K) ≤ 1 ∧ #(C ∩ K) ≤ 1 ∧ #(D ∩ K) ≤ 1) := by omega
  rcases all with h|h|h|h
  · exact Nat.mul_le_mul h.1 (Nat.mul_le_mul h.2.1 (Nat.mul_le_mul h.2.2 dd))
  · exact Nat.mul_le_mul h.1 (Nat.mul_le_mul h.2.1 (Nat.mul_le_mul cc h.2.2))
  · exact Nat.mul_le_mul h.1 (Nat.mul_le_mul bb (Nat.mul_le_mul h.2.1 h.2.2))
  exact Nat.mul_le_mul aa (Nat.mul_le_mul h.1 (Nat.mul_le_mul h.2.1 h.2.2))

def load (T : Finset (Finset α)) (K : Finset α) : ℕ := ∑ e ∈ K.powersetCard 2, deg T e

lemma in_pairs (q K : Finset α) :
    {e ∈ K.powersetCard 2 | e ⊆ q} = (K ∩ q).powersetCard 2 := by
  ext e; simp [mem_powersetCard,subset_inter_iff,and_assoc,and_left_comm,and_comm]

lemma deg_pos {p : Finset α} (hq : q ∈ T) (sub : p ⊆ q) : 0 < deg T p :=
  card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,sub⟩⟩

lemma Dense.lower (t : Dense L K T) : 18 * #(dark T K) ≤ load T K := by
  let S := {e ∈ K.powersetCard 2 | 0 < deg T e}
  have lb : 4 * #S ≤ load T K := by
    calc
      _ = ∑ _ ∈ S, 4 := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ e ∈ S, deg T e := by
        refine sum_le_sum ?_
        intro e he
        obtain ⟨he,hpos⟩ := mem_filter.mp he
        have := t.pair (mem_powersetCard.mp he).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have sub : ∀ q ∈ dark T K, q.powersetCard 2 ⊆ S ∧ #(q.powersetCard 2) = 6 ∧ #q = 4 := by
    intro q hq
    obtain ⟨hq,qk⟩ := mem_filter.mp hq
    refine ⟨?_,by rw [card_powersetCard,t.u _ hq]; decide,t.u _ hq⟩
    intro e he
    obtain ⟨eq,h2⟩ := mem_powersetCard.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.trans eq qk,h2⟩,deg_pos hq eq⟩
  have := t.small
  by_cases h2 : #(dark T K) = 2
  · obtain ⟨q,r,ne,eq⟩ := card_eq_two.mp h2
    obtain ⟨sq,cq,hq⟩ := sub q (by simp [eq])
    obtain ⟨sr,cr,hr⟩ := sub r (by simp [eq])
    have low := card_le_card (union_subset sq sr)
    have ci : #(q ∩ r) ≤ 3 := by
      by_contra! hn
      have eq1 : q ∩ r = q := eq_of_subset_of_card_le inter_subset_left (by omega)
      have eq2 : q ∩ r = r := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ne (eq1.symm.trans eq2)
    have eqi : q.powersetCard 2 ∩ r.powersetCard 2 = (q ∩ r).powersetCard 2 := by
      ext e; simp only [mem_inter,mem_powersetCard,subset_inter_iff]; tauto
    have li : #((q ∩ r).powersetCard 2) ≤ 3 := by
      rw [card_powersetCard]
      exact (Nat.choose_le_choose 2 ci).trans (by decide)
    have := card_union_add_card_inter (q.powersetCard 2) (r.powersetCard 2)
    rw [eqi] at this
    omega
  by_cases h1 : #(dark T K) = 1
  · obtain ⟨q,hq⟩ := card_pos.mp (show 0 < #(dark T K) by omega)
    obtain ⟨s,c,-⟩ := sub q hq
    have := card_le_card s; omega
  omega
end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}

lemma overlap {β : Type} [DecidableEq β] {A B K : Finset β}
    (a : A ⊆ K) (b : B ⊆ K) (l : #K < #A + #B) : ∃ x ∈ A, x ∈ B := by
  have := card_union_add_card_inter A B
  have := card_le_card (union_subset a b)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(A ∩ B) by omega)
  exact ⟨_,mem_inter.mp hx⟩

lemma omit_one {K A : Finset α} (a : A ⊆ K) (c : #K = #A + 1) :
    ∃ p ∈ K, A = K.erase p := by
  obtain ⟨p,e⟩ := card_eq_one.mp (show #(K \ A) = 1 by rw [card_sdiff_of_subset a,c];omega)
  have hp : p ∈ K \ A := by simp [e]
  obtain ⟨pk,pa⟩ := mem_sdiff.mp hp
  refine ⟨p,pk,eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz; exact mem_erase.mpr ⟨fun e => pa (e ▸ hz),a hz⟩
  rw [card_erase_of_mem pk,c]; omega

lemma erase_inj (a : x ∈ K) (_b : y ∈ K) (e : K.erase x = K.erase y) : x = y := by
  by_contra hn
  have hy : x ∈ K.erase y := mem_erase.mpr ⟨hn,a⟩
  rw [← e] at hy; simp at hy

def cross (C D : Finset α) : Finset (Finset α) :=
  (C ×ˢ D).image fun p => {p.1,p.2}

lemma mem_cross : e ∈ cross C D ↔ ∃ c ∈ C, ∃ d ∈ D, {c,d} = e := by
  simp only [cross,mem_image,Prod.exists,mem_product]; grind

lemma cross_comm : cross C D = cross D C := by
  ext e; rw [mem_cross,mem_cross]
  constructor <;> rintro ⟨c,hc,d,hd,rfl⟩ <;> exact ⟨_,hd,_,hc,pair_comm ..⟩

structure Thin (L : Finset (Finset α)) (K : Finset α) (x : α) (A C D : Finset α) : Prop where
  f : Fan L x A C D
  wx : x ∉ K
  ck : C ⊆ K
  dk : D ⊆ K

namespace Thin
variable {A' C' D' : Finset α} (s : Thin L K x A C D) (h : Black L K)
include s
lemma flip : Thin L K x A D C := ⟨s.f.flip,s.wx,s.dk,s.ck⟩
include h
lemma cd : Disjoint C D := s.f.swap.flip.sep h.u
lemma four : #(C ∪ D) = 4 := by rw [card_union_of_disjoint (s.cd h),s.f.b,s.f.c]
lemma missing : ∃ p ∈ K, C ∪ D = K.erase p :=
  omit_one (union_subset s.ck s.dk) (by rw [h.five,s.four h])
lemma white : ¬A ⊆ K := by
  intro a
  obtain ⟨z,hz,hz'⟩ := overlap a (union_subset s.ck s.dk) (by rw [h.five,s.f.a,s.four h];decide)
  rcases mem_union.mp hz' with hz'|hz'
  · exact disjoint_left.mp (s.f.sep h.u) hz hz'
  exact disjoint_left.mp (s.f.flip.sep h.u) hz hz'
lemma ne (hy : y ∈ A) : x ≠ y := by
  obtain ⟨z,hz⟩ := pick s.f.b
  obtain ⟨w,hw⟩ := pick s.f.c
  exact Qne12 h.u (s.f.faces _ hy _ hz _ hw)
lemma share (r : Thin L K x A' C' D') (hz : z ∈ C) (hz' : z ∈ C') : A = A' ∧ C = C' ∧ D = D' := by
  obtain ⟨ec,ed⟩ := s.f.swap.unique (h.good s.wx) r.f.swap hz hz'
  rcases ed with ⟨ea,ed⟩|⟨ea,ed⟩
  · exact ⟨ea,ec,ed⟩
  exact (s.white h (ea ▸ r.dk)).elim
lemma unique (r : Thin L K x A' C' D') :
    A = A' ∧ cross C D = cross C' D' ∧ C ∪ D = C' ∪ D' := by
  obtain ⟨z,hz,hz'⟩ := overlap s.ck (union_subset r.ck r.dk) (by rw [h.five,s.f.b,r.four h]; decide)
  rcases mem_union.mp hz' with hz'|hz'
  · obtain ⟨ea,ec,ed⟩ := s.share h r hz hz'
    rw [ea,ec,ed]; simp
  obtain ⟨ea,ec,ed⟩ := s.share h r.flip hz hz'
  rw [ea,ec,ed,cross_comm,union_comm]; simp
lemma other (hy : y ∈ A) (wy : y ∉ K) : ∃ A', Thin L K y A' C D ∧ x ∈ A' := by
  obtain ⟨z,hz⟩ := pick s.f.b
  obtain ⟨w,hw⟩ := pick s.f.c
  have f := s.f.next (h.good s.wx) (h.good wy) hy hz hw
  exact ⟨_,⟨f,wy,s.ck,s.dk⟩,by rw [Q34,Q23,Q12]; exact s.f.faces _ hy _ hz _ hw⟩
end Thin
end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}

/- Index a sparse piece by (omitted black point, edge through the white
point, cycle on the four other black points). It contains four quads. -/
abbrev Index (α : Type) := α × Finset α × Finset (Finset α)
variable {i j : Index α} {p : α}

def Block (L : Finset (Finset α)) (K : Finset α) (i : Index α) : Prop :=
  i.1 ∈ K ∧ ∃ x A C D y, Thin L K x A C D ∧ y ∈ A ∧ C ∪ D = K.erase i.1 ∧
    i.2.1 = {x,y} ∧ i.2.2 = cross C D

noncomputable def pieces (L : Finset (Finset α)) (K : Finset α) : Finset (Index α) := by
  classical exact {i | Block L K i}
lemma mem_pieces : i ∈ pieces L K ↔ Block L K i := by classical simp [pieces]

def trace (i : Index α) := i.2.2.image fun z => i.2.1 ∪ z

lemma trace_pair : q ∈ trace (p,({x,y} : Finset α),cross C D) ↔
    ∃ z ∈ C, ∃ w ∈ D, {x,y,z,w} = q := by
  constructor
  · intro hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_cross.mp he
    exact ⟨_,hz,_,hw,by ext; simp; tauto⟩
  rintro ⟨z,hz,w,hw,rfl⟩
  exact mem_image.mpr ⟨_,mem_cross.mpr ⟨_,hz,_,hw,rfl⟩,by ext; simp; tauto⟩

lemma Thin.block (s : Thin L K x A C D) (hy : y ∈ A) (pk : p ∈ K) (ep : C ∪ D = K.erase p) :
    Block L K (p,{x,y},cross C D) := ⟨pk,x,A,C,D,y,s,hy,ep,rfl,rfl⟩

namespace Block
variable (b : Block L K i) (h : Black L K)
include b
lemma form : ∃ x A C D y, Thin L K x A C D ∧ y ∈ A ∧ C ∪ D = K.erase i.1 ∧
    i = (i.1,{x,y},cross C D) := by
  obtain ⟨_,x,A,C,D,y,s,hy,ep,ef,eg⟩ := b
  exact ⟨_,_,_,_,_,s,hy,ep,by rw [←ef,←eg]⟩

lemma mixed (hq : q ∈ trace i) : q ∈ L ∧ ¬q ⊆ K := by
  obtain ⟨x,A,C,D,y,s,hy,-,eq⟩ := b.form
  rw [eq] at hq
  obtain ⟨z,hz,w,hw,rfl⟩ := trace_pair.mp hq
  exact ⟨memQ.mp (s.f.faces _ hy _ hz _ hw),nonblack s.wx (by simp)⟩

include h
lemma orient (hq : q ∈ trace i) (hx : x ∈ q) (wx : x ∉ K) :
    ∃ A C D y, Thin L K x A C D ∧ y ∈ A ∧ C ∪ D = K.erase i.1 ∧ i = (i.1,{x,y},cross C D) := by
  obtain ⟨a,A,C,D,y,s,hy,ep,eq⟩ := b.form
  rw [eq] at hq
  obtain ⟨z,hz,w,hw,rfl⟩ := trace_pair.mp hq
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,s,hy,ep,eq⟩
  · obtain ⟨A',s',ha⟩ := s.other h hy wx
    exact ⟨_,_,_,_,s',ha,ep,by rw [pair_comm]; exact eq⟩
  · exact (wx (s.ck hz)).elim
  exact (wx (s.dk hw)).elim

lemma unique (b' : Block L K j) (hq : q ∈ trace i) (hq' : q ∈ trace j) : i = j := by
  obtain ⟨x,hx,wx⟩ := not_subset.mp (b.mixed hq).2
  obtain ⟨A,C,D,y,s,hy,ep,ei⟩ := b.orient h hq hx wx
  obtain ⟨A',C',D',y',s',hy',ep',ej⟩ := b'.orient h hq' hx wx
  obtain ⟨ea,ec,ed⟩ := s.unique h s'
  have pe := erase_inj b.1 b'.1 (ep.symm.trans (ed.trans ep'))
  subst A'
  rw [ei] at hq; rw [ej] at hq'
  obtain ⟨z,hz,w,hw,rfl⟩ := trace_pair.mp hq
  obtain ⟨z',hz',w',hw',e⟩ := trace_pair.mp hq'
  have yy : y' ∈ ({x,y,z,w} : Finset α) := by rw [←e]; simp
  have ye : y' = y := by
    simp only [mem_insert,mem_singleton] at yy
    rcases yy with rfl|he|rfl|rfl
    · exact (s.ne h hy' rfl).elim
    · exact he
    · exact (disjoint_left.mp (s.f.sep h.u) hy' hz).elim
    exact (disjoint_left.mp (s.f.flip.sep h.u) hy' hw).elim
  exact ei.trans (by rw [ec,pe,←ye]; exact ej.symm)

lemma notDense (t : Dense L K T) (hq : q ∈ trace i) (hq' : q ∈ T) : False := by
  obtain ⟨x,A,C,D,y,s,hy,-,eq⟩ := b.form
  rw [eq] at hq
  obtain ⟨z,hz,w,hw,rfl⟩ := trace_pair.mp hq
  obtain ⟨_,_,_,_,p⟩ := t.part
  have l := s.f.faces _ hy _ hz _ hw
  have ne : ∀ {i j k l : α}, l ∈ Q L i j k → i ≠ j := fun hq => Qne12 h.u hq
  have xy := ne l
  have xz := ne (show w ∈ Q L x z y by rw [Q23]; exact l)
  have xw := ne (show z ∈ Q L x w y by rw [Q23,Q34]; exact l)
  have yz := ne (show w ∈ Q L y z x by rw [Q23,Q12]; exact l)
  have yw := ne (show z ∈ Q L y w x by rw [Q23,Q12,Q34]; exact l)
  have zw := Qne34 h.u l
  obtain ⟨A',B',C',D',r,ha',hb',hc',hd'⟩ := p.through hq' xy xz xw yz yw zw
  have f := t.fan r ha' s.wx
  have gx := h.good s.wx
  have ec := (s.f.flip.complete gx hy hw).symm.trans (f.flip.complete gx hb' hd')
  have ed := (s.f.complete gx hy hz).symm.trans (f.complete gx hb' hc')
  subst C' D'
  exact t.two r.p23.p34 ⟨s.ck,s.dk⟩
end Block

lemma Thin.piece (h : Black L K) (s : Thin L K x A C D) (hy : y ∈ A) (hz : z ∈ C) (hw : w ∈ D) :
    ∃ i ∈ pieces L K, ({x,y,z,w} : Finset α) ∈ trace i := by
  obtain ⟨p,pk,ep⟩ := s.missing h
  exact ⟨_,mem_pieces.mpr (s.block hy pk ep),trace_pair.mpr ⟨_,hz,_,hw,rfl⟩⟩

lemma Fan.tile (h : Black L K) (wx : x ∉ K) (f : Fan L x A C D) (hy : y ∈ A) (hz : z ∈ C) (hw : w ∈ D)
    (a : ¬ A ⊆ K) (c : ¬ C ⊆ K) : ∃ T ∈ panels L K, ({x,y,z,w} : Finset α) ∈ T := by
  obtain ⟨B,hb,t⟩ := f.dense h wx a c
  exact ⟨_,mem_panels.mpr t,mem_tile.mpr ⟨_,hb,_,hy,_,hz,_,hw,rfl⟩⟩

lemma Fan.cover (h : Black L K) (wx : x ∉ K) (f : Fan L x A C D) (hy : y ∈ A) (hz : z ∈ C) (hw : w ∈ D) :
    (∃ T ∈ panels L K, ({x,y,z,w} : Finset α) ∈ T) ∨ ∃ i ∈ pieces L K, ({x,y,z,w} : Finset α) ∈ trace i := by
  by_cases a : A ⊆ K
  · by_cases c : C ⊆ K
    · right; rw [pair_comm z,insert_comm y]
      exact Thin.piece h ⟨f.flip.swap,wx,a,c⟩ hw hy hz
    by_cases d : D ⊆ K
    · right; rw [insert_comm y]; exact Thin.piece h ⟨f.swap,wx,a,d⟩ hz hy hw
    left; rw [insert_comm y,pair_comm y]; exact f.swap.flip.tile h wx hz hw hy c d
  by_cases c : C ⊆ K
  · by_cases d : D ⊆ K
    · exact .inr (Thin.piece h ⟨f,wx,c,d⟩ hy hz hw)
    left; rw [pair_comm z]; exact f.flip.tile h wx hy hw hz a d
  exact .inl (f.tile h wx hy hz hw a c)

lemma Black.cover (h : Black L K) (hq : q ∈ L) (g : ¬q ⊆ K) :
    (∃ T ∈ panels L K, q ∈ T) ∨ ∃ i ∈ pieces L K, q ∈ trace i := by
  obtain ⟨x,hx,wx⟩ := not_subset.mp g
  obtain ⟨y,z,w,_,_,_,eq⟩ := card_eq_three.mp (show #(q.erase x) = 3 by rw [card_erase_of_mem hx,h.u _ hq])
  have : q = {x,y,z,w} := by rw [←eq,insert_erase hx]
  subst q
  have l := memQ.mpr hq
  exact ((h.good wx).fan l).cover h wx (by rw [Q34,Q23]; exact l) (Q34.mp l) l
end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}
variable {i j : Index α} {p : α}

lemma cross_inj (d : Disjoint C D) : Set.InjOn (fun t : α × α => ({t.1,t.2} : Finset α))
    (C ×ˢ D : Finset _) := by
  rintro ⟨z,w⟩ h1 ⟨z',w'⟩ h2 eq
  simp only [mem_coe,mem_product] at h1 h2
  change ({z,w} : Finset α) = {z',w'} at eq
  have a : z = z' := by
    have hz : z ∈ ({z',w'} : Finset α) := by rw [←eq];simp
    simpa [sep_ne d h1.1 h2.2] using hz
  have b : w = w' := by
    have hw : w ∈ ({z',w'} : Finset α) := by rw [←eq];simp
    simpa [(sep_ne d h2.1 h1.2).symm] using hw
  simp [a,b]

lemma cross_two (d : Disjoint C D) (n : #D = 2) (hz : z ∈ C) : deg (cross C D) {z} = 2 := by
  rw [deg,card_filter,cross,sum_image (cross_inj d),sum_product]
  have e : ∀ c ∈ C, ∀ w ∈ D, ({z} : Finset α) ⊆ {c,w} ↔ z = c := by
    intro c hc w hw; simp [sep_ne d hz hw]
  simp +contextual only [e]
  simp [n,hz]

lemma deg_empty (T : Finset (Finset α)) : deg T ∅ = #T := by simp [deg]

namespace Block
variable (b : Block L K i) (h : Black L K)
include b h
lemma cycle : #i.2.2 = 4 ∧ i.2.2 ⊆ (K.erase i.1).powersetCard 2 ∧
    Disjoint i.2.1 (K.erase i.1) ∧ ∀ z ∈ K.erase i.1, deg i.2.2 {z} = 2 := by
  obtain ⟨_,x,A,C,D,y,s,hy,ep,ef,eg⟩ := b
  rw [ef,eg,←ep]
  have d := s.cd h
  refine ⟨?_,?_,?_,?_⟩
  · rw [cross,card_image_of_injOn (cross_inj d),card_product,s.f.b,s.f.c]
  · intro e he
    obtain ⟨c,hc,w,hw,rfl⟩ := mem_cross.mp he
    exact mem_powersetCard.mpr ⟨insert_subset (mem_union_left _ hc)
      (singleton_subset_iff.mpr (mem_union_right _ hw)),card_eq_two.mpr ⟨_,_,sep_ne d hc hw,rfl⟩⟩
  · refine disjoint_left.mpr ?_
    intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact s.wx (union_subset s.ck s.dk hz')
    rcases mem_union.mp hz' with hz'|hz'
    · exact disjoint_left.mp (s.f.sep h.u) hy hz'
    exact disjoint_left.mp (s.f.flip.sep h.u) hy hz'
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · exact cross_two d s.f.c hz
  rw [cross_comm]; exact cross_two d.symm s.f.b hz

lemma incl : i.2.2 ⊆ K.powersetCard 2 := by
  intro e he
  obtain ⟨sub,c⟩ := mem_powersetCard.mp ((b.cycle h).2.1 he)
  exact mem_powersetCard.mpr ⟨Subset.trans sub (erase_subset ..),c⟩

lemma value (e : Finset α) : deg (trace i) e = deg i.2.2 (e \ i.2.1) := by
  obtain ⟨-,inc,dis,-⟩ := b.cycle h
  have inj : Set.InjOn (fun z => i.2.1 ∪ z) i.2.2 := by
    intro z hz w hw eq
    have a := (mem_powersetCard.mp (inc hz)).1
    have c := (mem_powersetCard.mp (inc hw)).1
    ext x
    by_cases hx : x ∈ K.erase i.1
    · have hn : x ∉ i.2.1 := fun hp => disjoint_left.mp dis hp hx
      change i.2.1 ∪ z = i.2.1 ∪ w at eq
      have : x ∈ i.2.1 ∪ z ↔ x ∈ i.2.1 ∪ w := by rw [eq]
      simpa [hn] using this
    exact iff_of_false (fun h => hx (a h)) (fun h => hx (c h))
  rw [deg,card_filter,trace,sum_image inj,deg,card_filter]
  refine sum_congr rfl fun z _ => ?_
  have eq : e ⊆ i.2.1 ∪ z ↔ e \ i.2.1 ⊆ z := by
    constructor
    · intro sub x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (sub hx)).resolve_left hn
    intro sub x hx
    by_cases hn : x ∈ i.2.1
    · exact mem_union_left _ hn
    exact mem_union_right _ (sub (mem_sdiff.mpr ⟨hx,hn⟩))
  simp only [eq]

lemma size : #(trace i) = 4 := by simpa [deg_empty,(b.cycle h).1] using b.value h ∅

lemma point (pk : p ∈ K) :
    (deg (trace i) {p} + 2 * (if i.1 = p then 1 else 0)) % 4 = 2 := by
  obtain ⟨c,inc,dis,two⟩ := b.cycle h
  rw [b.value h]
  by_cases eq : i.1 = p
  · rw [ite_eq_left eq]
    subst p
    by_cases z : i.1 ∈ i.2.1
    · have : ({i.1} : Finset α) \ i.2.1 = ∅ := by ext a; simp; intro e; simp [e,z]
      simp [this,deg_empty,c]
    have zero : deg i.2.2 {i.1} = 0 := by
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,s⟩ := mem_filter.mp he
      exact notMem_erase _ _ ((mem_powersetCard.mp (inc he)).1 (singleton_subset_iff.mp s))
    have : ({i.1} : Finset α) \ i.2.1 = {i.1} := by ext a; simp; intro e; simp [e,z]
    simp [this,zero]
  have pe := mem_erase.mpr ⟨Ne.symm eq,pk⟩
  have z : p ∉ i.2.1 := fun h => disjoint_left.mp dis h pe
  have : ({p} : Finset α) \ i.2.1 = {p} := by ext a; simp; intro e; simp [e,z]
  simp [this,two _ pe,eq]

lemma one (he : #e = 2) (v : deg (trace i) e = 1) : e ∈ i.2.2 := by
  obtain ⟨c,inc,-,two⟩ := b.cycle h
  rw [b.value h] at v
  let f := e \ i.2.1
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #{z ∈ i.2.2 | f ⊆ z} from show 0 < deg i.2.2 (e \ i.2.1) by omega)
  obtain ⟨hz,sub⟩ := mem_filter.mp hz
  obtain ⟨zu,zc⟩ := mem_powersetCard.mp (inc hz)
  have sz := card_le_card sub
  by_cases eq : #f = 0
  · have eq0 : e \ i.2.1 = ∅ := card_eq_zero.mp eq
    rw [eq0,deg_empty,c] at v; contradiction
  by_cases eq : #f = 1
  · obtain ⟨a,ha⟩ := card_eq_one.mp eq
    have az : a ∈ K.erase i.1 := zu (sub (by simp [ha]))
    change deg i.2.2 f = _ at v
    rw [ha,two _ az] at v; contradiction
  have eq1 := eq_of_subset_of_card_le sub (show #z ≤ #f by omega)
  have eq2 := eq_of_subset_of_card_le (sdiff_subset (s := e) (t := i.2.1)) (show #e ≤ #f by omega)
  have ez : e = z := eq2.symm.trans eq1
  exact ez ▸ hz

omit h in
lemma pos (he : e ∈ i.2.2) : 0 < deg (trace i) e :=
  deg_pos (mem_image.mpr ⟨e,he,rfl⟩) subset_union_right

lemma lower : 4 ≤ load (trace i) K := by
  calc
    4 = ∑ _ ∈ i.2.2, 1 := by rw [sum_const,smul_eq_mul,(b.cycle h).1]
    _ ≤ ∑ e ∈ i.2.2, deg (trace i) e := sum_le_sum (fun _ he => b.pos he)
    _ ≤ _ := sum_le_sum_of_subset (b.incl h)
end Block

lemma mate (n : #A = 2) (hy : y ∈ A) : ∃ v ∈ A, v ≠ y := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(A.erase y) by rw [card_erase_of_mem hy,n];decide)
  exact ⟨_,(mem_erase.mp hv).2,(mem_erase.mp hv).1⟩

noncomputable def group (L : Finset (Finset α)) (K : Finset α) (p : α) (Z : Finset (Finset α)) :=
  {i ∈ pieces L K | i.1 = p ∧ i.2.2 = Z}

lemma Block.three (b : Block L K i) (h : Black L K) : 3 ≤ #(group L K i.1 i.2.2) := by
  obtain ⟨pk,x,A,C,D,_,s,_,ep,-,eq⟩ := b
  obtain ⟨y,hy,wy⟩ := not_subset.mp (s.white h)
  obtain ⟨v,hv,vy⟩ := mate s.f.a hy
  obtain ⟨B,r,hx⟩ := s.other h hy wy
  obtain ⟨z,hz,zx⟩ := mate r.f.a hx
  let a : Index α := (i.1,{x,y},cross C D)
  let b : Index α := (i.1,{x,v},cross C D)
  let c : Index α := (i.1,{y,z},cross C D)
  have ab : a ≠ b := by
    intro he
    have m : v ∈ a.2.1 := by rw [he];simp [b]
    simp [a,vy,(s.ne h hv).symm] at m
  have nac : ∀ u, (i.1,({x,u} : Finset α),cross C D) ≠ c := by
    intro u he
    have m : x ∈ c.2.1 := by rw [←he];simp
    simp [c,s.ne h hy,zx.symm] at m
  have hc : #({a,b,c} : Finset (Index α)) = 3 := card_eq_three.mpr ⟨_,_,_,ab,nac _,nac _,rfl⟩
  rw [←hc]
  have ha : a ∈ group L K i.1 i.2.2 :=
    mem_filter.mpr ⟨mem_pieces.mpr (s.block hy pk ep),rfl,eq.symm⟩
  have hb : b ∈ group L K i.1 i.2.2 :=
    mem_filter.mpr ⟨mem_pieces.mpr (s.block hv pk ep),rfl,eq.symm⟩
  have hc : c ∈ group L K i.1 i.2.2 :=
    mem_filter.mpr ⟨mem_pieces.mpr (r.block hz pk ep),rfl,eq.symm⟩
  exact card_le_card (by simp [insert_subset_iff,ha,hb,hc])
end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}
noncomputable section

def den (L : Finset (Finset α)) (K : Finset α) (f : Finset (Finset α) → ℕ) :=
  ∑ T ∈ panels L K, f T

def spa (L : Finset (Finset α)) (K : Finset α) (f : Finset (Finset α) → ℕ) :=
  ∑ i ∈ pieces L K, f (trace i)

lemma split_deg (e : Finset α) (T : Finset (Finset α)) :
    deg T e = ∑ q : Finset α, if q ∈ T then (if e ⊆ q then 1 else 0) else 0 := by
  rw [deg,card_filter,← sum_filter];simp

namespace Black
variable (h : Black L K)
include h

lemma balance (e : Finset α) :
    deg L e + den L K (fun T => deg (dark T K) e) =
    den L K (fun T => deg T e) + spa L K (fun T => deg T e) + deg (dark L K) e := by
  unfold den spa
  simp only [split_deg e, sum_comm (s := panels L K),sum_comm (s := pieces L K)]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases d : q ⊆ K
  · have a : ∀ i ∈ pieces L K, q ∉ trace i := fun i hi he => ((mem_pieces.mp hi).mixed he).2 d
    rw [sum_eq_zero (s := pieces L K) (fun i hi => ite_eq_right (a i hi))]
    simp [dark,d,add_comm]
  simp only [dark,mem_filter,d,and_false,ite_false,sum_const_zero,add_zero]
  by_cases ql : q ∈ L
  · rw [ite_eq_left ql]
    rcases h.cover ql d with ⟨T,ht,qt⟩|⟨i,hi,qi⟩
    · have t := mem_panels.mp ht
      rw [sum_eq_single_of_mem T ht, ite_eq_left qt,
        sum_eq_zero (s := pieces L K),add_zero]
      · exact fun i hi => ite_eq_right (fun qi => (mem_pieces.mp hi).notDense h t qi qt)
      exact fun U hu ne => ite_eq_right (fun qu => ne ((mem_panels.mp hu).unique h t qu qt d))
    have b := mem_pieces.mp hi
    rw [sum_eq_single_of_mem i hi,ite_eq_left qi,
      sum_eq_zero (s := panels L K),zero_add]
    · exact fun T ht => ite_eq_right (fun qt => b.notDense h (mem_panels.mp ht) qi qt)
    exact fun j hj ne => ite_eq_right (fun qj => ne ((mem_pieces.mp hj).unique h b qj qi))
  rw [ite_eq_right ql,sum_eq_zero (s := panels L K),sum_eq_zero (s := pieces L K),zero_add]
  · exact fun i hi => ite_eq_right (fun qi => ql ((mem_pieces.mp hi).mixed qi).1)
  exact fun T ht => ite_eq_right (fun qt => ql ((mem_panels.mp ht).mixed qt d))

lemma counts : #L + den L K (fun T => #(dark T K)) =
    #(panels L K) * 16 + #(pieces L K) * 4 + #(dark L K) := by
  have t := h.balance ∅
  simp only [deg_empty,den,spa] at t
  rw [sum_congr (s₁ := panels L K) rfl (fun T ht => (mem_panels.mp ht).size),
    sum_congr (s₁ := pieces L K) rfl (fun i hi => (mem_pieces.mp hi).size h),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at t
  exact t

omit h in
lemma load_dark (u : Uniform T 4) : load (dark T K) K = #(dark T K) * 6 := by
  unfold load deg
  simp only [card_filter,sum_comm (s := K.powersetCard 2)]
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro q hq
  obtain ⟨a,b⟩ := mem_filter.mp hq
  rw [← card_filter,in_pairs,inter_eq_right.mpr b,card_powersetCard,u q a]
  decide

lemma limit : 12 * den L K (fun T => #(dark T K)) + #(pieces L K) * 4 + #(dark L K) * 6 ≤ load L K := by
  have t := sum_congr (s₁ := K.powersetCard 2) rfl (fun e _ => h.balance e)
  simp only [sum_add_distrib,den,spa,sum_comm (s := K.powersetCard 2) (t := panels L K),
    sum_comm (s := K.powersetCard 2) (t := pieces L K)] at t
  change load L K + (∑ T ∈ panels L K, load (dark T K) K) = (∑ T ∈ panels L K, load T K) + (∑ i ∈ pieces L K, load (trace i) K) + load (dark L K) K at t
  rw [sum_congr rfl (fun T ht => load_dark (K := K) (mem_panels.mp ht).u),← sum_mul,
    load_dark h.u] at t
  have a := sum_le_sum (s := panels L K) (fun T ht => (mem_panels.mp ht).lower)
  have b := sum_le_sum (s := pieces L K) (fun i hi => (mem_pieces.mp hi).lower h)
  rw [← mul_sum] at a
  rw [sum_const,smul_eq_mul] at b
  simp only [den]
  omega
end Black
end
end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}
noncomputable section
variable {p : α}

def miss (T : Finset (Finset α)) (K : Finset α) (p : α) := if K.erase p ∈ T then 1 else 0

def dm (L : Finset (Finset α)) (K : Finset α) (p : α) := den L K (fun T => miss T K p)

def sm (L : Finset (Finset α)) (K : Finset α) (p : α) := #{i ∈ pieces L K | i.1 = p}

def de (L : Finset (Finset α)) (K e : Finset α) := den L K (fun T => deg T e)

def se (L : Finset (Finset α)) (K e : Finset α) := spa L K (fun T => deg T e)

def delta (L : Finset (Finset α)) (K : Finset α) := den L K (fun T => #(dark T K))

lemma dark_deg (u : Uniform T 4) (k : #K = 5) (a : e ⊆ K) :
    deg (dark T K) e = ∑ p ∈ K \ e, miss T K p := by
  simp only [deg,miss,← card_filter]
  symm
  apply card_bij (fun p _ => K.erase p)
  · intro p hp
    obtain ⟨pe,pt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨pt,erase_subset _ _⟩,fun x hx =>
      mem_erase.mpr ⟨fun eq => (mem_sdiff.mp pe).2 (eq ▸ hx),a hx⟩⟩
  · intro p hp y hy
    exact erase_inj (mem_sdiff.mp (mem_filter.mp hp).1).1 (mem_sdiff.mp (mem_filter.mp hy).1).1
  intro q hq
  obtain ⟨d,b⟩ := mem_filter.mp hq
  obtain ⟨t,c⟩ := mem_filter.mp d
  obtain ⟨p,pk,rfl⟩ := omit_one c (by rw [k,u q t])
  exact ⟨p,mem_filter.mpr ⟨mem_sdiff.mpr ⟨pk,fun he => (notMem_erase _ _) (b he)⟩,t⟩,rfl⟩

lemma residues {β : Type} {S : Finset β} {f : β → ℕ} (a : ∀ i ∈ S, f i % 4 = 2) :
    (∑ i ∈ S, f i) % 4 = (2 * #S) % 4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    rw [sum_insert hn,card_insert_of_notMem hn]
    have := ih (fun j hj => a j (mem_insert_of_mem hj))
    have := a i (mem_insert_self _ _)
    omega

namespace Black
variable (h : Black L K)
include h

lemma eqn (a : e ⊆ K) :
    deg L e + (∑ p ∈ K \ e, dm L K p) = de L K e + se L K e + ∑ p ∈ K \ e, miss L K p := by
  have t := h.balance e
  simp only [den] at t
  rw [dark_deg h.u h.five a,sum_congr rfl (fun T ht => dark_deg (mem_panels.mp ht).u h.five a),
    sum_comm (s := panels L K)] at t
  exact t

lemma miss_sum : ∑ p ∈ K, miss L K p = #(dark L K) := by
  simpa [deg_empty] using (dark_deg h.u h.five (empty_subset _)).symm

lemma dm_sum : ∑ p ∈ K, dm L K p = delta L K := by
  simp only [dm,delta,den]
  rw [sum_comm]
  exact sum_congr rfl (fun T ht => by
    simpa [deg_empty] using (dark_deg (mem_panels.mp ht).u h.five (empty_subset _)).symm)

omit h in
lemma sm_sum : ∑ p ∈ K, sm L K p = #(pieces L K) := by
  simp only [sm,card_filter]
  rw [sum_comm]
  simp [sum_ite_eq]
  rw [filter_true_of_mem (fun i hi => (mem_pieces.mp hi).1)]

lemma sm_min (p : α) : sm L K p = 0 ∨ 3 ≤ sm L K p := by
  rcases (Nat.eq_zero_or_pos (sm L K p)) with e|e
  · exact .inl e
  obtain ⟨i,hi⟩ := card_pos.mp e
  obtain ⟨hi',rfl⟩ := mem_filter.mp hi
  refine .inr (((mem_pieces.mp hi').three h).trans (card_le_card ?_))
  intro j hj
  obtain ⟨hj,a,-⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,a⟩

lemma point (pk : p ∈ K) (dp : 4 ∣ deg L {p}) :
    (2 * #(pieces L K) + miss L K p) % 4 = (#L + 2 * sm L K p + dm L K p) % 4 := by
  have t := h.eqn (singleton_subset_iff.mpr pk)
  have a := sum_sdiff (f := dm L K) (singleton_subset_iff.mpr pk)
  have b := sum_sdiff (f := miss L K) (singleton_subset_iff.mpr pk)
  rw [sum_singleton,h.dm_sum] at a
  rw [sum_singleton,h.miss_sum] at b
  have c := h.counts
  change #L + delta L K = _ at c
  have d : 4 ∣ de L K {p} := dvd_sum (fun T ht => (mem_panels.mp ht).point p)
  have f : (se L K {p} + 2 * sm L K p) % 4 = (2 * #(pieces L K)) % 4 := by
    simp only [se,spa,sm,card_filter,mul_sum,← sum_add_distrib]
    exact residues (fun i hi => (mem_pieces.mp hi).point h pk)
  omega
end Black
end
end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}
noncomputable section
variable {i j : Index α} {p : α}

lemma group_sub (e : Finset α) (he : e ∈ Z) (p : α) :
    group L K p Z ⊆ {i ∈ pieces L K | 0 < deg (trace i) e} := by
  intro i hi
  obtain ⟨a,_,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨a,(mem_pieces.mp a).pos (by rw [b];exact he)⟩

lemma at_most (L : Finset (Finset α)) (K e : Finset α) :
    #{i ∈ pieces L K | 0 < deg (trace i) e} ≤ se L K e := by
  simp only [card_filter,se,spa]
  exact sum_le_sum (fun i _ => by split <;> omega)

lemma de_mod (he : #e = 2) : 4 ∣ de L K e := by
  apply dvd_sum
  intro T ht
  rcases (mem_panels.mp ht).pair he with a|a <;> rw [a] ; simp

namespace Black
variable (h : Black L K)
include h

lemma se_ne (he : #e = 2) : se L K e ≠ 1 := by
  intro n
  obtain ⟨i,hi,v⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ pieces L K, deg (trace i) e) ≠ 0 by
    change se L K e ≠ 0;omega)
  have u : deg (trace i) e ≤ se L K e := single_le_sum (f := fun i => deg (trace i) e) (by simp) hi
  have b := mem_pieces.mp hi
  have y := b.one h he (by omega)
  have a := (b.three h).trans ((card_le_card (group_sub e y i.1)).trans (at_most L K e))
  omega

lemma sm_max (mx : ∀ e ∈ K.powersetCard 2, se L K e ≤ 4) (pk : p ∈ K) : sm L K p ≤ 4 := by
  rcases Nat.eq_zero_or_pos (sm L K p) with a|a
  · omega
  obtain ⟨i,hi⟩ := card_pos.mp a
  obtain ⟨pi,rfl⟩ := mem_filter.mp hi
  have b := mem_pieces.mp pi
  obtain ⟨ni,si,-⟩ := b.cycle h
  have sub : {j ∈ pieces L K | j.1 = i.1} ⊆ group L K i.1 i.2.2 := by
    intro j hj
    obtain ⟨pj,eq⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨pj,eq,?_⟩
    by_contra ne
    have c := mem_pieces.mp pj
    obtain ⟨nj,sj,-⟩ := c.cycle h
    rw [eq] at sj
    obtain ⟨e,ei,ej⟩ := overlap si sj (by rw [card_powersetCard,card_erase_of_mem pk,h.five,ni,nj];decide)
    have dj : Disjoint (group L K i.1 i.2.2) (group L K j.1 j.2.2) := by
      rw [disjoint_left]
      intro a ha hb
      exact ne ((mem_filter.mp hb).2.2.symm.trans (mem_filter.mp ha).2.2)
    have bound := (card_le_card (union_subset (group_sub e ei i.1) (group_sub e ej j.1))).trans
      ((at_most L K e).trans (mx e (b.incl h ei)))
    rw [card_union_of_disjoint dj] at bound
    have := b.three h
    have := c.three h
    omega
  obtain ⟨e,ei⟩ := card_pos.mp (show 0 < #i.2.2 by omega)
  exact (card_le_card (sub.trans (group_sub e ei i.1))).trans
    ((at_most L K e).trans (mx e (b.incl h ei)))

lemma fourth (mx : ∀ e ∈ K.powersetCard 2, se L K e ≤ 4)
    (even : ∀ p ∈ K, sm L K p % 2 = 0) : 4 ∣ #(pieces L K) := by
  rw [← sm_sum]
  apply dvd_sum
  intro p pk
  have := h.sm_max mx pk
  have := h.sm_min p
  have := even p pk
  omega

end Black
end
end Leave4
namespace Leave4
lemma scalar {l d f r s t : ℕ}
    (n : ((l = 200 ∨ l = 310) ∧ t = 40) ∨ ((l = 205 ∨ l = 315) ∧ t = 70))
    (a : l + d = f * 16 + s * 4 + r) (b : 12*d + s*4 + r*6 ≤ t)
    (c : r ≤ 5) (e : s = 0 ∨ 3 ≤ s)
    (even : l % 2 = 0 → r ≤ d) (odd : l % 2 = 1 → 5 ≤ r+d)
    (one : (l + 2*s) % 4 = 1 → 30 ≤ s + 3*d + 6*r)
    (three : (l + 2*s) % 4 = 3 → 30 ≤ s + 6*d + 3*r) :
    (l = 315 ∧ d = 5 ∧ r = 0 ∧ s = 0) ∨
    (d = 0 ∧ s % 4 = 2 ∧ ((l = 200 ∧ r = 0) ∨ (l = 205 ∧ r = 5))) := by
  have dm : d ≤ 5 := by omega
  generalize h : f*4 + s = g
  have m : l + d = g*4 + r := by omega
  clear a
  rcases n with ⟨nl,rfl⟩|⟨nl,rfl⟩
  · specialize even (by omega)
    clear odd one three
    have ds : 2 ≤ s → 6 ≤ s ∨ s % 4 ≠ 2 := by omega
    rcases nl with rfl|rfl
    · have : g = 50 := by omega
      omega
    have : g = 78 := by omega
    omega
  specialize odd (by omega)
  clear even
  have o : (l + 2*s) % 4 = (l + 2*g) % 4 := by omega
  rw [o] at one three
  rcases nl with rfl|rfl
  · obtain ⟨l,u⟩ : 50 ≤ g ∧ g ≤ 52 := by omega
    interval_cases g <;> by_cases x : d ≤ 2 <;> omega
  obtain ⟨l,u⟩ : 78 ≤ g ∧ g ≤ 80 := by omega
  interval_cases g <;> omega
end Leave4
namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U Z : Finset (Finset α)} {x y z w v : α}
variable {K A B C D q e : Finset α}
namespace Black
variable (h : Black L K)
include h
lemma classify
    (n : ((#L = 200 ∨ #L = 310) ∧ load L K = 40) ∨
      ((#L = 205 ∨ #L = 315) ∧ load L K = 70))
    (dp : ∀ p ∈ K, 4 ∣ deg L {p}) :
    (#L = 315 ∧ delta L K = 5 ∧ #(dark L K) = 0 ∧ #(pieces L K) = 0) ∨
    (delta L K = 0 ∧ #(pieces L K) % 4 = 2 ∧
      ((#L = 200 ∧ #(dark L K) = 0) ∨ (#L = 205 ∧ #(dark L K) = 5))) := by
  have r : ∀ p, miss L K p ≤ 1 := by intro p;unfold miss;split <;> omega
  refine scalar n h.counts h.limit ?_ ?_ ?_ ?_ ?_ ?_
  · have := sum_le_sum (s := K) (fun p _ => r p)
    rwa [h.miss_sum,sum_const,smul_eq_mul,h.five] at this
  · rcases Nat.eq_zero_or_pos #(pieces L K) with a|a
    · exact .inl a
    obtain ⟨i,hi⟩ := card_pos.mp a
    exact .inr (((mem_pieces.mp hi).three h).trans (card_le_card (filter_subset _ _)))
  · intro j
    rw [← h.dm_sum,← h.miss_sum]
    apply sum_le_sum
    intro p pk
    have := r p
    have := h.point pk (dp p pk)
    omega
  · intro j
    have a : ∀ p ∈ K, 1 ≤ miss L K p + dm L K p := by
      intro p pk
      have := h.point pk (dp p pk)
      omega
    have b := sum_le_sum a
    rwa [sum_add_distrib,h.miss_sum,h.dm_sum,sum_const,smul_eq_mul,h.five] at b
  · intro j
    have a : ∀ p ∈ K, 6 ≤ sm L K p + 3*dm L K p + 6*miss L K p := by
      intro p pk
      have := h.point pk (dp p pk)
      have := h.sm_min p
      by_cases y : miss L K p = 0 <;> by_cases x : dm L K p = 0 <;> omega
    have b := sum_le_sum a
    rwa [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sm_sum,h.miss_sum,h.dm_sum,
      sum_const,smul_eq_mul,h.five] at b
  intro j
  have a : ∀ p ∈ K, 6 ≤ sm L K p + 6*dm L K p + 3*miss L K p := by
    intro p pk
    have := h.point pk (dp p pk)
    have := h.sm_min p
    by_cases y : miss L K p = 0 <;> by_cases x : dm L K p = 0 <;> omega
  have b := sum_le_sum a
  rwa [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sm_sum,h.miss_sum,h.dm_sum,
    sum_const,smul_eq_mul,h.five] at b

omit h in
lemma flat {f : α → ℕ} {c : ℕ} (tot : ∑ x ∈ K, f x = #K * c)
    (u : ∀ x ∈ K, c ≤ f x) : ∀ x ∈ K, f x = c := by
  intro x hx
  by_contra ne
  have a := sum_lt_sum u ⟨x,hx,lt_of_le_of_ne (u x hx) (Ne.symm ne)⟩
  rw [sum_const,smul_eq_mul,tot] at a
  exact (lt_irrefl _ a)

lemma miss_all (r : #(dark L K) = 5) : ∀ p ∈ K, miss L K p = 1 := by
  intro p pk
  by_contra ne
  have u : ∀ a ∈ K, miss L K a ≤ 1 := by intro a _;unfold miss;split <;> omega
  have a := sum_lt_sum u ⟨p,pk,lt_of_le_of_ne (u p pk) ne⟩
  rw [sum_const,smul_eq_mul,h.miss_sum,r,h.five] at a
  omega

lemma impossible
    (n : ((#L = 200 ∨ #L = 310) ∧ load L K = 40) ∨
      ((#L = 205 ∨ #L = 315) ∧ load L K = 70))
    (dp : ∀ p ∈ K, 4 ∣ deg L {p})
    (pair : ∀ e ∈ K.powersetCard 2, 4 ≤ deg L e ∧ deg L e % 3 = 1) : False := by
  rcases h.classify n dp with ⟨l,d,r,s⟩|⟨d,s,c⟩
  · have v : ∀ p ∈ K, miss L K p = 0 := (sum_eq_zero_iff_of_nonneg (by simp)).mp (h.miss_sum.trans r)
    have u : ∀ p ∈ K, dm L K p = 1 := by
      apply flat (by rw [h.dm_sum,d,h.five])
      intro p pk
      have := h.point pk (dp p pk)
      have := v p pk
      omega
    have b : ∀ e ∈ K.powersetCard 2, 13 ≤ deg L e := by
      intro e he
      obtain ⟨a,k⟩ := mem_powersetCard.mp he
      have t := h.eqn a
      rw [sum_congr rfl (fun p hp => u p (mem_sdiff.mp hp).1),sum_const,smul_eq_mul,
        card_sdiff_of_subset a,h.five,k,sum_eq_zero (fun p hp => v p (mem_sdiff.mp hp).1)] at t
      have z : se L K e = 0 := by simp [se,spa,card_eq_zero.mp s]
      have := pair e he
      have := de_mod (L := L) (K := K) k
      omega
    have y := sum_le_sum b
    rw [sum_const,smul_eq_mul,card_powersetCard,h.five] at y
    change 130 ≤ load L K at y
    omega
  have u : ∀ p ∈ K, dm L K p = 0 := (sum_eq_zero_iff_of_nonneg (by simp)).mp (h.dm_sum.trans d)
  have w : ∀ p ∈ K, #L = 200 + 5 * miss L K p := by
    intro p pk
    rcases c with ⟨l,r⟩|⟨l,r⟩
    · have := single_le_sum (f := miss L K) (by simp) pk
      rw [h.miss_sum] at this
      omega
    rw [h.miss_all r p pk,l]
  have r : ∀ p ∈ K, sm L K p % 2 = 0 := by
    intro p pk
    have := h.point pk (dp p pk)
    have := u p pk
    have := w p pk
    omega
  obtain ⟨p,pk⟩ := card_pos.mp (show 0 < #K by rw [h.five];decide)
  let z := miss L K p
  have val : load L K = 10 * (4 + 3*z) := by unfold z;have := w p pk;omega
  have t : ∀ e ∈ K.powersetCard 2, deg L e = de L K e + se L K e + 3*z := by
    intro e he
    obtain ⟨a,k⟩ := mem_powersetCard.mp he
    have v := h.eqn a
    have eq : ∀ x ∈ K \ e, miss L K x = z := by
      intro x hx
      have := w x (mem_sdiff.mp hx).1
      have := w p pk
      unfold z;omega
    rwa [sum_eq_zero (fun x hx => u x (mem_sdiff.mp hx).1),add_zero,sum_congr rfl eq,
      sum_const,smul_eq_mul,card_sdiff_of_subset a,h.five,k] at v
  have f : ∀ e ∈ K.powersetCard 2, deg L e = 4 + 3*z := by
    apply flat (by rw [card_powersetCard,h.five];exact val)
    intro e he
    have k := (mem_powersetCard.mp he).2
    have := t e he
    have := de_mod (L := L) (K := K) k
    have := h.se_ne k
    have := pair e he
    omega
  have dv := h.fourth (fun e he => by have := t e he;have := f e he;omega) r
  omega
end Black
end Leave4
namespace Leave4
open Finset CWBounds
variable {α : Type} [DecidableEq α] [Fintype α]
variable {C L : Finset (Finset α)} {m b : ℕ} {K : Finset α}

lemma Black.load_eq (h : Black L K) :
    load L K + ((Fintype.card α).choose 2 - 10) * 4 = #L * 6 := by
  have eq : ∑ e ∈ univ.powersetCard 2, deg L e = #L * 6 := by
    simpa [dark,load] using load_dark (K := univ) h.u
  have a : K.powersetCard 2 ⊆ univ.powersetCard 2 := by
    intro e he
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩
  rw [← sum_sdiff a,add_comm] at eq
  have v : ∀ e ∈ univ.powersetCard 2 \ K.powersetCard 2, deg L e = 4 := by
    intro e he
    obtain ⟨hu,hk⟩ := mem_sdiff.mp he
    have k := (mem_powersetCard.mp hu).2
    have ne : ¬e ⊆ K := fun s => hk (mem_powersetCard.mpr ⟨s,k⟩)
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp k
    by_cases hx : x ∈ K
    · have hy : y ∉ K := fun h => ne (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr h⟩)
      rw [pair_comm]
      exact (h.good hy).tight _ xy.symm
    exact (h.good hx).tight _ xy
  rw [sum_congr rfl v,sum_const,smul_eq_mul,card_sdiff_of_subset a,card_powersetCard,
    card_powersetCard,card_univ,h.five] at eq
  exact eq

lemma black_of_gaps (v : Uniform C 5) (h : EvenLinks L)
    (pairs : ∀ p, #p = 2 → 2 * deg L p + 6 * deg C p = 8 + 6*m)
    (hm : (Fintype.card α - 1) * m = 4*b) (near : Fintype.card α * b ≤ 5 * #C + 5)
    (n : 5 ≤ Fintype.card α) : ∃ K, Black L K := by
  let S : Finset α := {x ∈ univ | deg C {x} < b}
  have g := gaps v h pairs hm
  have hs : ∑ _ ∈ S, 1 ≤ ∑ i, (b - deg C {i}) := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (subset_univ S))
    intro x hx
    have := (mem_filter.mp hx).2
    omega
  have tot : ∑ i, (b - deg C {i}) + ∑ i, deg C {i} = Fintype.card α * b := by
    rw [← sum_add_distrib,sum_congr rfl (fun i _ => Nat.sub_add_cancel (g i).2.1),
      sum_const,smul_eq_mul,card_univ]
  rw [step_empty v] at tot
  rw [sum_const,smul_eq_mul] at hs
  obtain ⟨K,sk,_,k⟩ := exists_subsuperset_card_eq (subset_univ S) (show #S ≤ 5 by omega) (by simpa)
  refine ⟨K,h.u,k,?_⟩
  intro x hx
  obtain ⟨-,le,t⟩ := g x
  have : ¬deg C {x} < b := fun lt => hx (sk (mem_filter.mpr ⟨mem_univ _,lt⟩))
  exact t (by omega)

lemma bound {n t : ℕ} (m b : ℕ) (even : (n - 3) % 2 = 0)
    (res : (n - 2) * (n - 3) = 8 + 6*m)
    (hm : (n - 1) * m = 4*b) (near : n*b ≤ 5*(t+1) + 5) (big : 5 ≤ n)
    (nd : ∀ l r w : ℕ, t < r → 5*r ≤ n*b → 12*l + 60*r = n*(4*(n-1)+12*b) →
      w + (n.choose 2 - 10) * 4 = l * 6 →
      ((l = 200 ∨ l = 310) ∧ w = 40) ∨ ((l = 205 ∨ l = 315) ∧ w = 70)) :
    UpperBound n 4 5 t := by
  intro C hC
  by_contra! hc
  have v : Uniform C 5 := hC.1
  obtain ⟨L,u,hh⟩ := add_ones hC
  have h : EvenLinks L := by
    refine ⟨u,?_⟩
    intro p hp
    have ht := descend3 u v hh p hp
    rw [Fintype.card_fin] at ht
    omega
  have pairs := descend2 u v hh
  rw [Fintype.card_fin,res] at pairs
  have hm' : (Fintype.card (Fin n) - 1) * m = 4*b := by simpa
  obtain ⟨K,g⟩ := black_of_gaps v h pairs hm' (by rw [Fintype.card_fin]; omega) (by simpa)
  refine g.impossible (nd _ _ _ hc ?_ ?_ ?_) ?_ ?_
  · have htop := sum_le_sum (s := univ) (fun x _ => (gaps v h pairs hm' x).2.1)
    rw [step_empty v,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at htop
    omega
  · simpa using total v h pairs hm'
  · simpa using g.load_eq
  · intro p _
    have := (gaps v h pairs hm' p).1
    omega
  intro e he
  have k := (mem_powersetCard.mp he).2
  have := pairs e k
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp k
  have := h.noSingle xy
  omega
end Leave4

theorem solution : CWBounds.UpperBound 31 4 5 6229 := by
  apply Leave4.bound 134 1005 <;> first | decide | (norm_num [show Nat.choose 31 2 = 465 by decide]; intros; omega)
