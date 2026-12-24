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

structure Few (L : Finset (Finset α)) : Prop where
  u : Uniform L 4
  four : ∀ {x y z w : α}, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    Good L x ∨ Good L y ∨ Good L z ∨ Good L w

lemma Few.two (h : Few L) (f : Fan L x A B C) :
    (∃ a ∈ A, Good L a) ∨ (∃ b ∈ B, Good L b) := by
  obtain ⟨x,y,e,hA⟩ := card_eq_two.mp f.a
  obtain ⟨z,w,e',hB⟩ := card_eq_two.mp f.b
  have hx : x ∈ A := by simp [hA]
  have hy : y ∈ A := by simp [hA]
  have hz : z ∈ B := by simp [hB]
  have hw : w ∈ B := by simp [hB]
  have ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb he =>
    disjoint_left.mp (f.sep h.u) (he ▸ ha : b ∈ A) hb
  rcases h.four e (ne _ hx _ hz) (ne _ hx _ hw) (ne _ hy _ hz) (ne _ hy _ hw) e' with g|g|g|g
  · exact .inl ⟨_,hx,g⟩
  · exact .inl ⟨_,hy,g⟩
  · exact .inr ⟨_,hz,g⟩
  · exact .inr ⟨_,hw,g⟩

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

lemma frame (h : Few L) : Frame L A B C D := by
  refine ⟨s.fy.a,s.fx.a,s.fx.b,s.fx.c,?_⟩
  intro a ha b hb c hc d hd
  have ne : ∀ {a b : α} {S T : Finset α}, Disjoint S T → a ∈ S → b ∈ T → a ≠ b :=
    fun e ha hb he => disjoint_left.mp e (he ▸ ha) hb
  rcases h.four (ne (s.fz.sep h.u) ha hb) (ne (s.fy.sep h.u) ha hc)
      (ne (s.fy.flip.sep h.u) ha hd) (ne (s.fx.sep h.u) hb hc)
      (ne (s.fx.flip.sep h.u) hb hd) (ne (s.fx.swap.flip.sep h.u) hc hd) with g|g|g|g
  · exact (s.more g ha).faces _ hb _ hc _ hd
  · rw [Q12]; exact (s.swap.more g hb).faces _ ha _ hc _ hd
  · rw [Q23,Q12]; exact (s.flip.swap.more g hc).faces _ ha _ hb _ hd
  · rw [Q34,Q23,Q12]; exact (s.last g hd).faces _ ha _ hb _ hc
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

lemma generate (h : Few L) (gx : Good L x) (f : Fan L x B C D)
    (gy : ∃ y ∈ B, Good L y) (gz : ∃ z ∈ C, Good L z) :
    ∃ A, x ∈ A ∧ Frame L A B C D := by
  obtain ⟨y,hy,gy⟩ := gy
  obtain ⟨z,hz,gz⟩ := gz
  obtain ⟨w,hw⟩ := pick f.c
  have hx : x ∈ Q L y z w := by rw [Q34,Q23,Q12]; exact f.faces _ hy _ hz _ hw
  have fz := f.swap.next gx gz hz hy hw
  rw [Q12] at fz
  exact ⟨_,hx,Seed.frame ⟨gx,gy,gz,hx,hy,hz,f,f.next gx gy hy hz hw,fz⟩ h⟩

lemma generate' (h : Few L) (gx : Good L x) (f : Fan L x B C D) :
    ∃ A, x ∈ A ∧ Frame L A B C D := by
  by_cases gy : ∃ y ∈ B, Good L y
  · rcases h.two f.swap.flip with gz|gw
    · exact generate h gx f gy gz
    obtain ⟨A,ha,F⟩ := generate h gx f.flip gy gw
    exact ⟨_,ha,F.turn⟩
  obtain ⟨A,ha,F⟩ := generate h gx f.swap.flip ((h.two f).resolve_left gy)
    ((h.two f.flip).resolve_left gy)
  exact ⟨_,ha,F.turn.flip⟩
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

lemma Frame.det (f : Frame L A B C D) (h : Few L) (_gx : Good L x) (hx : x ∈ A)
    {A' : Finset α} (f' : Frame L A' B C D) : A = A' := by
  obtain ⟨w,hw⟩ := pick f.d
  rcases h.two (f.fan hx) with ⟨y,hy,gy⟩|⟨z,hz,gz⟩
  · obtain ⟨z,hz⟩ := pick f.c
    exact ((f.swap.fan hy).swap.flip.complete gy hz hw).symm.trans
      ((f'.swap.fan hy).swap.flip.complete gy hz hw)
  · obtain ⟨y,hy⟩ := pick f.b
    exact ((f.flip.swap.fan hz).swap.flip.complete gz hy hw).symm.trans
      ((f'.flip.swap.fan hz).swap.flip.complete gz hy hw)

lemma Through.uniq (p : Through L T x y z w) (r : Through L U x y z w) (h : Few L) (gx : Good L x) :
    T = U := by
  obtain ⟨A,B,C,D,p,ha,hb,hc,hd⟩ := p
  obtain ⟨A',B',C',D',r,ha',hb',hc',hd'⟩ := r
  have f := p.fan ha
  have f' := r.fan ha'
  have eb := (f.swap.flip.complete gx hc hd).symm.trans (f'.swap.flip.complete gx hc' hd')
  have ec := (f.flip.complete gx hb hd).symm.trans (f'.flip.complete gx hb' hd')
  have ed := (f.complete gx hb hc).symm.trans (f'.complete gx hb' hc')
  subst B' C' D'
  have ea := p.det h gx ha r.toFrame
  rw [p.eq,r.eq,ea]
end Leave4

namespace Leave4
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {L T U : Finset (Finset α)} {x y z w v : α}
variable {A B C D q : Finset α}

omit [Fintype α] in
lemma Few.order (h : Few L) (hq : q ∈ L) :
    ∃ x y z w, Good L x ∧ x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ q = {x,y,z,w} := by
  obtain ⟨x,y,z,w,a,b,c,d,e,f,rfl⟩ := card_eq_four.mp (h.u _ hq)
  rcases h.four a b c d e f with g|g|g|g
  · exact ⟨_,_,_,_,g,a,b,c,d,e,f,rfl⟩
  · exact ⟨_,_,_,_,g,a.symm,d,e,b,c,f,insert_comm ..⟩
  · exact ⟨_,_,_,_,g,b.symm,d.symm,f,a,c,e,by rw [insert_comm z x,insert_comm z y]⟩
  · exact ⟨_,_,_,_,g,c.symm,e.symm,f.symm,a,b,d,by rw [insert_comm w x,insert_comm w y,pair_comm w]⟩

noncomputable def parts (L : Finset (Finset α)) : Finset (Finset (Finset α)) := by
  classical
  exact {T ∈ L.powerset | ∃ A B C D, Part L T A B C D}

lemma mem_parts : T ∈ parts L ↔ ∃ A B C D, Part L T A B C D := by
  classical
  rw [parts,mem_filter,mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  obtain ⟨A,B,C,D,p⟩ := h
  exact p.sub

lemma Few.onePart (h : Few L) (hq : q ∈ L) : #{T ∈ parts L | q ∈ T} = 1 := by
  obtain ⟨x,y,z,w,g,a,b,c,d,e,f,rfl⟩ := h.order hq
  have hu := memQ.mpr hq
  obtain ⟨A,ha,F⟩ := generate' h g (g.fan hu)
  let T := tile A (Q L x z w) (Q L x y w) (Q L x y z)
  have p : Part L T A (Q L x z w) (Q L x y w) (Q L x y z) := ⟨F,rfl⟩
  have ht : Through L T x y z w :=
    ⟨_,_,_,_,p,ha,by rw [Q34,Q23]; exact hu,Q34.mp hu,hu⟩
  apply card_eq_one.mpr
  refine ⟨T,?_⟩
  ext U
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hU,hq⟩
    obtain ⟨_,_,_,_,r⟩ := mem_parts.mp hU
    exact (r.through hq a b c d e f).uniq ht h g
  intro eq; subst U
  refine ⟨mem_parts.mpr ⟨_,_,_,_,p⟩,?_⟩
  rw [p.eq]
  exact mem_tile.mpr ⟨_,ha,_,by rw [Q34,Q23]; exact hu,_,Q34.mp hu,_,hu,rfl⟩

lemma Few.div (h : Few L) : 16 ∣ #L := by
  have hc : ∀ T ∈ parts L, #{q ∈ L | q ∈ T} = 16 := by
    intro T ht
    obtain ⟨_,_,_,_,p⟩ := mem_parts.mp ht
    have e : {q ∈ L | q ∈ T} = T := by
      ext q; exact mem_filter.trans (and_iff_right_of_imp fun h => p.sub h)
    rw [e,p.size h.u]
  have e : ∑ q ∈ L, #{T ∈ parts L | q ∈ T} = ∑ T ∈ parts L, #{q ∈ L | q ∈ T} := by
    simp only [card_filter]; rw [sum_comm]
  rw [sum_congr rfl (fun q hq => h.onePart hq),sum_congr rfl hc,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm] at e
  exact ⟨_,e⟩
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

lemma few_of_gaps (v : Uniform C 5) (h : EvenLinks L)
    (pairs : ∀ p, #p = 2 → 2 * deg L p + 6 * deg C p = 8 + 6*m)
    (hm : (Fintype.card α - 1) * m = 4*b) (near : Fintype.card α * b ≤ 5 * #C + 3) : Few L := by
  have g := gaps v h pairs hm
  refine ⟨h.u,?_⟩
  intro x y z w a b' c d e f
  by_contra! bad
  have strict : ∀ i, ¬Good L i → 1 ≤ b - deg C {i} := by
    intro i hi
    obtain ⟨_,hle,hh⟩ := g i
    have := mt hh hi
    omega
  let S : Finset α := {x,y,z,w}
  have hS : #S = 4 := card_eq_four.mpr ⟨_,_,_,_,a,b',c,d,e,f,rfl⟩
  have hs : ∑ _ ∈ S, 1 ≤ ∑ i, (b - deg C {i}) := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (subset_univ S))
    intro i hi
    apply strict
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> tauto
  rw [sum_const,smul_eq_mul,hS,← Nat.sub_eq_zero_iff_le] at hs
  have tot : ∑ i, (b - deg C {i}) + ∑ i, deg C {i} = Fintype.card α * b := by
    rw [← sum_add_distrib,sum_congr rfl (fun i _ => Nat.sub_add_cancel (g i).2.1),
      sum_const,smul_eq_mul,card_univ]
  rw [step_empty v] at tot
  omega

lemma total (v : Uniform C 5) (h : EvenLinks L)
    (pairs : ∀ p, #p = 2 → 2 * deg L p + 6 * deg C p = 8 + 6*m)
    (hm : (Fintype.card α - 1) * m = 4*b) :
    12 * #L + 60 * #C = Fintype.card α * (4 * (Fintype.card α - 1) + 12*b) := by
  have ht := sum_congr (s₁ := univ) rfl (fun x _ => (gaps v h pairs hm x).1)
  rw [sum_add_distrib,← mul_sum,← mul_sum,step_empty h.u,step_empty v,
    sum_const,smul_eq_mul,card_univ] at ht
  omega

lemma bound {n t : ℕ} (m b : ℕ) (even : (n - 3) % 2 = 0)
    (res : (n - 2) * (n - 3) = 8 + 6*m)
    (hm : (n - 1) * m = 4*b) (near : n*b ≤ 5*(t+1) + 3)
    (nd : ∀ l r : ℕ, 16 ∣ l → t < r → 5*r ≤ n*b → 12*l + 60*r ≠ n*(4*(n-1)+12*b)) :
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
  have few := few_of_gaps v h pairs hm' (by rw [Fintype.card_fin]; omega)
  apply nd _ _ few.div hc
  · have htop := sum_le_sum (s := univ) (fun x _ => (gaps v h pairs hm' x).2.1)
    rw [step_empty v,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at htop
    omega
  simpa using total v h pairs hm'
end Leave4

theorem solution : CWBounds.UpperBound 37 4 5 13119 := by
  apply Leave4.bound 197 1773 <;> first | decide | (norm_num; intros; omega)
