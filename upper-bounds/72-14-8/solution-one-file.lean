import CWBounds
import Mathlib

section
-- Wedge72

/- Global counting step for 72 points. Pairs are ordered throughout. -/
namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] (n : E → Finset E)

def H (p : E × E) := n p.1 ∩ n p.2
def pairs (p : E × E) := (H n p).offDiag
variable [Fintype E]

def links := univ.filter (fun p : E × E => p.2 ∈ n p.1)
def gaps := univ.filter (fun p : E × E => p.2 ≠ p.1 ∧ p.2 ∉ n p.1)

def holes (p : E × E) := (gaps n ∩ pairs n p).card

theorem swap (sym : ∀ a b, b ∈ n a ↔ a ∈ n b) (irr : ∀ a, a ∉ n a) :
    ∑ p ∈ links n, holes n p ≤ ∑ q ∈ gaps n, (pairs n q).card := by
  have eq (p : E × E) : holes n p = ∑ q ∈ gaps n, if q ∈ pairs n p then 1 else 0 := by
    simp [holes]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro q hq
  rw [← card_filter]
  apply card_le_card
  intro p hp
  obtain ⟨hp,hq'⟩ := mem_filter.mp hp
  have adj := (mem_filter.mp hp).2
  have ne : p.1 ≠ p.2 := by
    intro h
    rw [h] at adj
    exact irr _ adj
  simp only [pairs, H, mem_offDiag, mem_inter] at hq' ⊢
  exact ⟨⟨(sym _ _).mp hq'.1.1, (sym _ _).mp hq'.2.1.1⟩,
    ⟨(sym _ _).mp hq'.1.2, (sym _ _).mp hq'.2.1.2⟩, ne⟩

variable (t : E × E → ℕ)

def pen (p : E × E) := t p * t p - t p

theorem count (sym : ∀ a b, b ∈ n a ↔ a ∈ n b) (irr : ∀ a, a ∉ n a)
    (mu : ∀ p ∈ gaps n, (H n p).card + t p = 3)
    (gc : (gaps n).card = 6480) (gt : ∑ p ∈ gaps n, t p = 5040)
    (pt : (∑ p ∈ gaps n, pen t p) + ∑ p ∈ links n, pen t p = 5040) :
    ∑ p ∈ links n, (holes n p + pen t p) ≤ 23760 := by
  have h : ∀ p ∈ gaps n, (pairs n p).card + 4 * t p = 6 + pen t p := by
    intro p hp
    have m := mu p hp
    rw [pairs, offDiag_card, pen]
    have b : t p ≤ 3 := by omega
    have e : (H n p).card = 3 - t p := by omega
    rw [e]
    generalize t p = k at *
    interval_cases k <;> decide
  have a := sum_congr (s₁ := gaps n) rfl h
  rw [sum_add_distrib, ← mul_sum, gt, sum_add_distrib, sum_const, gc, smul_eq_mul] at a
  have := swap n sym irr
  rw [sum_add_distrib]
  omega

theorem row (f : E × E → ℕ) :
    ∑ p ∈ links n, f p = ∑ u, ∑ v ∈ n u, f (u,v) := by
  rw [links, sum_filter, ← univ_product_univ, sum_product]
  apply sum_congr rfl
  intro u _
  rw [← sum_filter]
  simp

theorem best (sz : Fintype.card E = 90)
    (h : ∑ p ∈ links n, (holes n p + pen t p) ≤ 23760) :
    ∃ u, ∑ v ∈ n u, (holes n (u,v) + pen t (u,v)) ≤ 264 := by
  rw [row] at h
  by_contra! bad
  have g := sum_le_sum (s := univ) (fun u _ => Nat.succ_le_of_lt (bad u))
  rw [sum_const,card_univ,sz,smul_eq_mul] at g
  omega

theorem splitAll (irr : ∀ a, a ∉ n a) (f : E × E → ℕ) :
    (∑ p ∈ gaps n, f p) + (∑ p ∈ links n, f p) + ∑ u, f (u,u) = ∑ p, f p := by
  rw [gaps, links, sum_filter, sum_filter, ← sum_add_distrib]
  have ds : (∑ u, f (u,u)) = ∑ p : E × E, if p.2 = p.1 then f p else 0 := by
    rw [← univ_product_univ, sum_product]
    simp
  rw [ds, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨u,v⟩ _
  by_cases h : v = u
  · simp [h,irr]
  · by_cases a : v ∈ n u <;> simp [h,a]

theorem chooseRow (sz : Fintype.card E = 90)
    (sym : ∀ a b, b ∈ n a ↔ a ∈ n b) (irr : ∀ a, a ∉ n a)
    (reg : ∀ a, (n a).card = 17)
    (mu : ∀ p ∈ gaps n, (H n p).card + t p = 3)
    (diag : ∀ u, t (u,u) = 0) (total : ∀ u, ∑ v, t (u,v) = 80)
    (double : ∀ u, ∑ v, pen t (u,v) = 56)
    (edge : ∀ u, ∑ v ∈ n u, t (u,v) = 24) :
    ∃ u, ∑ v ∈ n u, (holes n (u,v) + pen t (u,v)) ≤ 264 := by
  apply best n t sz
  apply count n t sym irr mu
  · have h := splitAll n irr (fun _ => 1)
    rw [row] at h
    simp [reg,sz] at h
    omega
  · have h := splitAll n irr t
    rw [row, ← univ_product_univ, sum_product] at h
    simp [edge,diag,total,sz] at h
    omega
  · have h := splitAll n irr (pen t)
    have hd (u : E) : pen t (u,u) = 0 := by simp [pen,diag]
    rw [← univ_product_univ, sum_product] at h
    simpa [double,hd,sz] using h

end Packing72.Wedge

end

section
-- Dense72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] (n : E → Finset E)

def linksTo (S : Finset E) (v : E) := S ∩ n v
def edges (A B : Finset E) := ∑ v ∈ A, (linksTo n B v).card
def Clique (S : Finset E) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∈ n x
def Thin (S : Finset E) (r : ℕ) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ n x →
    (S ∩ (n x ∩ n y)).card ≤ r
variable {n}

theorem thinNext {S : Finset E} {r : ℕ} (h : Thin n S (r+1))
    (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x) {v : E} (hv : v ∈ S) :
    Thin n (linksTo n S v) r := by
  intro x hx y hy ne ng
  obtain ⟨sx,ax⟩ := mem_inter.mp hx
  obtain ⟨sy,ay⟩ := mem_inter.mp hy
  have a : insert v (linksTo n S v ∩ (n x ∩ n y)) ⊆ S ∩ (n x ∩ n y) := by
    apply insert_subset_iff.mpr
    exact ⟨mem_inter.mpr ⟨hv,mem_inter.mpr ⟨(sym _ _).mp ax,(sym _ _).mp ay⟩⟩,
      inter_subset_inter (inter_subset_left) (Subset.refl _)⟩
  have b := (card_le_card a).trans (h x sx y sy ne ng)
  rw [card_insert_of_notMem (by simp [linksTo,irr])] at b
  omega

theorem extend {S : Finset E} {r : ℕ} (sym : ∀ x y, y ∈ n x ↔ x ∈ n y)
    (irr : ∀ x, x ∉ n x) {v : E} (hv : v ∈ S)
    (h : ∃ T ⊆ linksTo n S v, T.card = r ∧ Clique n T) :
    ∃ T ⊆ S, T.card = r+1 ∧ Clique n T := by
  obtain ⟨T,ht,c,g⟩ := h
  have vn : v ∉ T := fun w => irr v (mem_inter.mp (ht w)).2
  refine ⟨insert v T, insert_subset_iff.mpr ⟨hv,ht.trans inter_subset_left⟩,
    by rw [card_insert_of_notMem vn,c], ?_⟩
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
  · contradiction
  · exact (mem_inter.mp (ht b)).2
  · exact (sym _ _).mp (mem_inter.mp (ht a)).2
  · exact g x a y b ne

theorem close {S : Finset E} (_sym : ∀ x y, y ∈ n x ↔ x ∈ n y)
    (h : Thin n S 0) {x y z : E} (sx : x ∈ S) (sy : y ∈ S) (sz : z ∈ S)
    (xz : z ∈ n x) (yz : z ∈ n y) (ne : x ≠ y) : y ∈ n x := by
  by_contra ng
  exact (Nat.not_lt.mpr (h x sx y sy ne ng)) (card_pos.mpr
    ⟨z,mem_inter.mpr ⟨sz,mem_inter.mpr ⟨xz,yz⟩⟩⟩)

theorem low {S : Finset E} (sym : ∀ x y, y ∈ n x ↔ x ∈ n y)
    (irr : ∀ x, x ∉ n x) (h : Thin n S 0)
    (no4 : ¬∃ T ⊆ S, T.card = 4 ∧ Clique n T) (v : E) (hv : v ∈ S) :
    (linksTo n S v).card ≤ 2 := by
  by_contra! bad
  obtain ⟨T,t,c⟩ := exists_subset_card_eq (show 3 ≤ (linksTo n S v).card by omega)
  apply no4
  apply extend sym irr hv (r := 3)
  refine ⟨T,t,c,?_⟩
  intro x hx y hy ne
  obtain ⟨sx,ax⟩ := mem_inter.mp (t hx)
  obtain ⟨sy,ay⟩ := mem_inter.mp (t hy)
  exact close sym h sx sy hv ((sym _ _).mp ax) ((sym _ _).mp ay) ne

theorem splitEdges (sym : ∀ x y, y ∈ n x ↔ x ∈ n y)
    {S A : Finset E} (h : A ⊆ S) :
    edges n S S = edges n A A + 2 * edges n (S \ A) A + edges n (S \ A) (S \ A) := by
  have f (U : Finset E) : edges n U S = edges n U A + edges n U (S \ A) := by
    unfold edges
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have t := card_sdiff_add_card_eq_card (inter_subset_inter h (Subset.refl (n v)))
    have e : (S ∩ n v) \ (A ∩ n v) = (S \ A) ∩ n v := by ext; simp; tauto
    rw [e] at t
    unfold linksTo
    omega
  have g : edges n A (S \ A) = edges n (S \ A) A := by
    have p (U V : Finset E) : edges n U V = ∑ x ∈ U, ∑ y ∈ V, if y ∈ n x then 1 else 0 := by
      simp [edges,linksTo]
    rw [p,p,sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [sym x y]
  have m : edges n (S \ A) S + edges n A S = edges n S S := sum_sdiff h
  rw [f (S \ A),f A,g] at m
  omega

theorem sparseFive {S : Finset E} (sym : ∀ x y, y ∈ n x ↔ x ∈ n y)
    (irr : ∀ x, x ∉ n x) (h : Thin n S 0)
    (le : ∀ x ∈ S, (linksTo n S x).card ≤ 2) (c : S.card = 5) :
    edges n S S < 10 := by
  by_contra! hi
  have g : (∑ _ ∈ S, (2:ℕ)) = 10 := by simp [c]
  have all : ∀ x ∈ S, (linksTo n S x).card = 2 := by
    apply (sum_eq_sum_iff_of_le le).mp
    exact le_antisymm (sum_le_sum le) (by rw [g]; exact hi)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  let T := insert x (linksTo n S x)
  have ts : T ⊆ S := insert_subset_iff.mpr ⟨hx,inter_subset_left⟩
  have ct : T.card = 3 := by
    rw [show T = _ from rfl,card_insert_of_notMem (by simp [linksTo,irr]), all x hx]
  have d := card_sdiff_add_card_eq_card ts
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S \ T).card by omega)
  obtain ⟨sy,ny⟩ := mem_sdiff.mp hy
  have xy : x ≠ y := by rintro rfl; exact ny (mem_insert_self _ _)
  have ng : y ∉ n x := fun a => ny (mem_insert_of_mem (mem_inter.mpr ⟨sy,a⟩))
  have sub : insert y (linksTo n S y) ⊆ S \ T := by
    apply insert_subset_iff.mpr
    refine ⟨hy,?_⟩
    intro z hz
    obtain ⟨sz,az⟩ := mem_inter.mp hz
    refine mem_sdiff.mpr ⟨sz,?_⟩
    intro q
    rcases mem_insert.mp q with eq | e
    · subst z; exact ng ((sym _ _).mp az)
    · exact ng (close sym h hx sy sz (mem_inter.mp e).2 az xy)
  have l := card_le_card sub
  rw [card_insert_of_notMem (by simp [linksTo,irr]), all y sy] at l
  omega

theorem bound {S : Finset E} (sym : ∀ x y, y ∈ n x ↔ x ∈ n y)
    (irr : ∀ x, x ∉ n x) (h : Thin n S 1)
    (no5 : ¬∃ T ⊆ S, T.card = 5 ∧ Clique n T)
    (v : E) (hv : v ∈ S) :
    let k := (linksTo n S v).card
    let z := S.card - k - 1
    edges n S S ≤ 2*k + 2*(k+z) + z*(z-1) ∧ (k=5 → edges n S S < 2*k + 2*(k+z) + z*(z-1)) := by
  let A := linksTo n S v
  let R := (S \ A).erase v
  have sa : A ⊆ S := inter_subset_left
  have av : v ∉ A := by simp [A,linksTo,irr]
  have vb : v ∈ S \ A := mem_sdiff.mpr ⟨hv,av⟩
  have cr : R.card = S.card - A.card - 1 := by rw [show R = _ from rfl,card_erase_of_mem vb,card_sdiff_of_subset sa]
  have hh : Thin n A 0 := thinNext h sym irr hv
  have g := low sym irr hh (fun e => no5 (extend sym irr hv e))
  have aa : edges n A A ≤ 2*A.card := by
    have gg := sum_le_sum g
    rw [sum_const,smul_eq_mul,mul_comm] at gg
    exact gg
  have ba : edges n (S \ A) A ≤ A.card + R.card := by
    unfold edges
    rw [←add_sum_erase _ _ vb]
    apply Nat.add_le_add (card_le_card inter_subset_left)
    have l (x : E) (hx : x ∈ R) : (linksTo n A x).card ≤ 1 := by
      obtain ⟨ne,u⟩ := mem_erase.mp hx
      obtain ⟨sx,ng⟩ := mem_sdiff.mp u
      have z := h v hv x sx ne.symm (fun a => ng (mem_inter.mpr ⟨sx,a⟩))
      simpa [linksTo,A,inter_assoc] using z
    simpa using sum_le_sum l
  have bb : edges n (S \ A) (S \ A) ≤ R.card * (R.card-1) := by
    have e : linksTo n (S \ A) v = ∅ := by ext x; simp [A,linksTo]
    unfold edges
    rw [← add_sum_erase _ _ vb,e,card_empty,zero_add]
    have l (x : E) (hx : x ∈ R) : (linksTo n (S \ A) x).card ≤ R.card-1 := by
      have s : linksTo n (S \ A) x ⊆ R.erase x := by
        intro y hy
        obtain ⟨b,a⟩ := mem_inter.mp hy
        apply mem_erase.mpr
        refine ⟨fun e => irr x (e ▸ a),mem_erase.mpr ⟨?_,b⟩⟩
        intro e
        subst y
        obtain ⟨sx,nx⟩ := mem_sdiff.mp (mem_erase.mp hx).2
        exact nx (mem_inter.mpr ⟨sx,(sym _ _).mp a⟩)
      rw [←card_erase_of_mem hx]
      exact card_le_card s
    have t := sum_le_sum l
    rw [sum_const,smul_eq_mul] at t
    exact t
  change edges n S S ≤ 2*A.card + 2*(A.card + (S.card-A.card-1)) + _ ∧ _
  rw [splitEdges sym sa]
  rw [cr] at ba bb
  dsimp [A] at aa ba bb ⊢
  constructor
  · omega
  · intro eq
    have z := sparseFive sym irr hh g eq
    dsimp [A] at z
    omega

theorem evenEdges (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    (S : Finset E) : Even (edges n S S) := by
  induction S using Finset.induction_on with
  | empty => simp [edges]
  | @insert x S hx ih =>
    have a : edges n {x} {x} = 0 := by simp [edges,linksTo,irr]
    have b : insert x S \ ({x} : Finset E) = S := by ext y; simp; grind
    rw [splitEdges sym (singleton_subset_iff.mpr (mem_insert_self x S)),a,b]
    exact ⟨ih.choose + edges n S {x}, by have := ih.choose_spec; omega⟩

theorem dense {S : Finset E} (sym : ∀ x y, y ∈ n x ↔ x ∈ n y)
    (irr : ∀ x, x ∉ n x) (h : Thin n S 1)
    (d : S.card ≤ 8)
    (big : 2 * (S.card * S.card) + 66 < edges n S S + 20 * S.card) :
    ∃ T ⊆ S, T.card = 5 ∧ Clique n T := by
  by_contra no5
  have a : ∃ v ∈ S, 4 ≤ (linksTo n S v).card := by
    by_contra! low
    have t := sum_le_sum (s := S) (fun v hv => Nat.le_of_lt_succ (low v hv))
    rw [sum_const,smul_eq_mul] at t
    unfold edges at big
    interval_cases S.card <;> omega
  obtain ⟨v,hv,g⟩ := a
  have b := bound sym irr h no5 v hv
  have w : insert v (linksTo n S v) ⊆ S := insert_subset_iff.mpr ⟨hv,inter_subset_left⟩
  have k := card_le_card w
  rw [card_insert_of_notMem (by simp [linksTo,irr])] at k
  have y : (linksTo n S v).card ≤ 7 := by omega
  have z : 5 ≤ S.card := by omega
  have al (D K L : ℕ) (ev : Even L) (e : D ≤ 8) (f : 5 ≤ D) (i : 4 ≤ K) (j : K ≤ 7)
      (r : K+1 ≤ D) (s : 2 * (D*D) + 66 < L + 20*D)
      (p : L ≤ 2*K + 2*(K+(D-K-1)) + (D-K-1)*(D-K-1-1) ∧
        (K=5 → L < 2*K + 2*(K+(D-K-1)) + (D-K-1)*(D-K-1-1))) : False := by
    clear d g k big b y z
    obtain ⟨w,hw⟩ := ev
    interval_cases D <;> interval_cases K <;> norm_num at * <;> omega
  exact al _ _ _ (evenEdges sym irr S) d z g y k big b

end Packing72.Wedge

end

section
-- Cover72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

/-- The five large cliques cover every vertex twice except one in A. -/
theorem cover72 {X C A D R B F : Finset E}
    (eq : X = C ∪ A ∪ D ∪ R) (sx : X.card = 11)
    (sc : C.card = 2) (sa : A.card = 3) (sd : D.card = 2) (sr : R.card = 4)
    (ba : B ⊆ A) (fr : F ⊆ R) (sb : B.card = 2) (sf : F.card = 2)
    (ca : Clique n (C ∪ A)) (cd : Clique n (C ∪ D)) (df : Clique n (D ∪ F))
    (cr : Clique n R) (bj : Clique n (B ∪ (R \ F)))
    (f : E → ℕ) (cap : ∀ v ∈ X, f v ≤ 2)
    (lim : ∀ T ⊆ X, Clique n T → 4 ≤ T.card → ∑ v ∈ T, f v ≤ T.card) :
    ∑ v ∈ X, f v ≤ 11 := by
  subst X
  have p := card_union_le C A
  have q := card_union_le (C ∪ A) D
  have r := card_union_le (C ∪ A ∪ D) R
  have u : Disjoint C A := card_union_eq_card_add_card.mp (by omega)
  have v : Disjoint (C ∪ A) D := card_union_eq_card_add_card.mp (by omega)
  have w : Disjoint (C ∪ A ∪ D) R := card_union_eq_card_add_card.mp (by omega)
  have x : Disjoint C D := v.mono_left subset_union_left
  have y : Disjoint D F := w.mono subset_union_right fr
  have z : Disjoint B (R \ F) := w.mono
    ((ba.trans subset_union_right).trans subset_union_left) sdiff_subset
  have a := lim _ (subset_union_left.trans subset_union_left) ca (by omega)
  have b := lim _ (by grind) cd (by rw [card_union_of_disjoint x]; omega)
  have c := lim _ (by grind) df (by rw [card_union_of_disjoint y]; omega)
  have d := lim _ subset_union_right cr (by omega)
  have sj := card_sdiff_of_subset fr
  have e := lim _ (by grind) bj (by rw [card_union_of_disjoint z]; omega)
  have g := sum_le_sum (s := A \ B) (fun i hi => cap i (by grind))
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset ba] at g
  rw [sum_union u] at a
  rw [sum_union x, card_union_of_disjoint x] at b
  rw [sum_union y, card_union_of_disjoint y] at c
  rw [sum_union z, card_union_of_disjoint z] at e
  rw [sum_union w, sum_union v, sum_union u]
  have h := sum_sdiff ba (f := f)
  have i := sum_sdiff fr (f := f)
  omega
end Packing72.Wedge

end

section
-- Base72

namespace Packing72
open Finset
abbrev P := Fin 72
abbrev W := Finset P
abbrev Cds := Finset W

def pencil (C : Cds) (x : P) := C.filter (x ∈ ·)
def cross (C : Cds) (x y : P) := (pencil C x).filter (y ∈ ·)

variable {C : Cds}

theorem small (h : CWBounds.IsCode 72 14 8 C) {A B : W} (a : A ∈ C) (b : B ∈ C)
    (ne : A ≠ B) : (A ∩ B).card ≤ 1 := by
  have r := h.2 A a B b ne
  have s := card_union_le (A \ B) (B \ A)
  have t := card_sdiff_add_card_inter A B
  have u := card_sdiff_add_card_inter B A
  rw [inter_comm B] at u
  have := h.1 A a
  have := h.1 B b
  omega

theorem cross_le (h : CWBounds.IsCode 72 14 8 C) {x y : P} (ne : x ≠ y) :
    (cross C x y).card ≤ 1 := by
  rw [card_le_one]
  intro A a B b
  simp [cross, pencil] at a b
  by_contra e
  have k : ({x,y} : W) ⊆ A ∩ B := by simp [insert_subset_iff, a, b]
  have g := (card_le_card k).trans (small h a.1.1 b.1.1 e)
  simp [ne] at g

theorem pencils (h : CWBounds.IsCode 72 14 8 C) :
    ∑ x, (pencil C x).card = C.card * 8 := by
  simp only [pencil,card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro A a
  simpa using h.1 A a

def miss (C : Cds) (x : P) := (univ.erase x).filter fun y => cross C x y = ∅

theorem count (h : CWBounds.IsCode 72 14 8 C) (x : P) :
    (miss C x).card + (pencil C x).card * 7 = 71 := by
  have t : ∑ y, (cross C x y).card = (pencil C x).card * 8 := by
    simp only [cross, card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A a
    simpa using h.1 A (mem_filter.mp a).1
  have d : cross C x x = pencil C x := by ext; simp [cross,pencil]
  rw [← add_sum_erase _ _ (mem_univ x),d] at t
  have r : (miss C x).card + ∑ y ∈ univ.erase x, (cross C x y).card = 71 := by
    rw [miss,card_filter,← sum_add_distrib]
    have s : (univ.erase x).card = 71 := by simp
    rw [← s, ← Nat.mul_one (univ.erase x).card]
    apply sum_const_nat
    intro y hy
    have b := cross_le h (mem_erase.mp hy).1.symm
    split_ifs with w
    · simp [w]
    · have p := card_pos.mpr (nonempty_iff_ne_empty.mpr w)
      omega
  omega

structure Full (C : Cds) (m : P → P) : Prop where
  code : CWBounds.IsCode 72 14 8 C
  size : C.card = 90
  deg : ∀ x, (pencil C x).card = 10
  ne : ∀ x, x ≠ m x
  inv : Function.Involutive m
  empty : ∀ x, cross C x (m x) = ∅
  once : ∀ x y, x ≠ y → m x ≠ y → (cross C x y).card = 1

theorem full (h : CWBounds.IsCode 72 14 8 C) (big : 90 ≤ C.card) : ∃ m, Full C m := by
  have b (x : P) (_ : x ∈ univ) : (pencil C x).card ≤ 10 := by have := count h x; omega
  have t : ∑ _ : P, 10 = (720 : ℕ) := by simp [P]
  have e := pencils h
  have z := sum_le_sum b
  rw [t,e] at z
  have sz : C.card = 90 := by omega
  have d (x : P) : (pencil C x).card = 10 := by
    apply (sum_eq_sum_iff_of_le b).mp _ x (mem_univ _)
    rw [t,e,sz]
  have a (x : P) : ∃ y, miss C x = {y} := by
    apply card_eq_one.mp
    have := count h x
    rw [d] at this
    omega
  choose m hm using a
  have spec (x y : P) : y ≠ x ∧ cross C x y = ∅ ↔ y = m x := by
    simpa [miss] using (show y ∈ miss C x ↔ y = m x by rw [hm,mem_singleton])
  have l (x : P) := (spec x (m x)).mpr rfl
  refine ⟨m,h,sz,d,fun x => (l x).1.symm,?_,fun x => (l x).2,?_⟩
  · intro x
    symm
    apply (spec _ _).mp
    refine ⟨(l x).1.symm,?_⟩
    rw [← (l x).2]
    ext; simp [cross,pencil,and_assoc,and_left_comm,and_comm]
  · intro x y n k
    have g : cross C x y ≠ ∅ := fun w => k ((spec _ _).mp ⟨n.symm,w⟩).symm
    exact le_antisymm (cross_le h n) (card_pos.mpr (nonempty_iff_ne_empty.mpr g))
end Packing72

end

section
-- Apply72


namespace Packing72.Wedge
open Finset
variable {C : Cds} {m : P → P}

def nb (u : C) : Finset C := univ.filter fun v => (u.val ∩ v.val).card = 0
def mates (m : P → P) (p : C × C) := (p.1.val.image m ∩ p.2.val).card
def num (S : Finset C) (x : P) := (S.filter fun v => x ∈ v.val).card

theorem nsym (u v : C) : v ∈ nb u ↔ u ∈ nb v := by simp [nb,inter_comm]

theorem wt (h : Full C m) (u : C) : u.val.card = 8 := h.code.1 _ u.property

theorem nir (h : Full C m) (u : C) : u ∉ nb u := by
  intro g
  have := (mem_filter.mp g).2
  rw [inter_self,wt h] at this
  contradiction

theorem no (h : Full C m) (u : C) (x : P) (hx : x ∈ u.val) : m x ∉ u.val := by
  intro hy
  have hz : u.val ∈ cross C x (m x) := mem_filter.mpr ⟨mem_filter.mpr ⟨u.property,hx⟩,hy⟩
  rw [h.empty x] at hz
  exact notMem_empty _ hz

theorem ten (h : Full C m) (x : P) : num (C := C) univ x = 10 := by
  rw [← h.deg x]
  simp only [num,pencil,card_filter]
  exact sum_coe_sort C (fun B : W => if x ∈ B then (1:ℕ) else 0)

theorem once (h : Full C m) (x y : P) (ne : x ≠ y) (nm : m x ≠ y) :
    num (C := C) (univ.filter fun v => x ∈ v.val) y = 1 := by
  rw [← h.once x y ne nm]
  simp only [num,cross,pencil,filter_filter,card_filter]
  exact sum_coe_sort C (fun B : W => if x ∈ B ∧ y ∈ B then (1:ℕ) else 0)

theorem total (S : Finset C) (A : W) :
    ∑ v ∈ S, (A ∩ v.val).card = ∑ x ∈ A, num S x := by
  simp only [num,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp

theorem meet (h : Full C m) (S : Finset C) (u : C) :
    (∑ x ∈ u.val, num S x) + (S ∩ nb u).card = S.card + (if u ∈ S then 7 else 0) := by
  rw [← total]
  have a : (S ∩ nb u).card = ∑ v ∈ S, if v ∈ nb u then 1 else 0 := by simp
  have b : (if u ∈ S then 7 else 0 : ℕ) = ∑ v ∈ S, if u = v then 7 else 0 := by simp
  have c : S.card = ∑ _ ∈ S, (1:ℕ) := by simp
  rw [a,b,c,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases e : u = v
  · subst v; simp [wt h,nir h]
  · have l := small h.code u.property v.property (fun g => e (Subtype.ext g))
    simp only [nb,mem_filter,mem_univ,true_and,ite_eq_right e]
    split <;> omega

theorem reg (h : Full C m) (u : C) : (nb u).card = 17 := by
  have a := meet h univ u
  simp only [ten h,sum_const,smul_eq_mul,wt h,univ_inter,card_univ,Fintype.card_coe,h.size,mem_univ,ite_true] at a
  omega

theorem occ (h : Full C m) (u : C) (x : P) :
    num (nb u) x = (if x ∈ u.val then 0 else 2) + (if x ∈ u.val.image m then 1 else 0) := by
  let S : Finset C := univ.filter fun v => x ∈ v.val
  have a := meet h S u
  have b : S.card = 10 := ten h x
  have c : S ∩ nb u = (nb u).filter (fun v => x ∈ v.val) := by ext; simp [S,and_comm]
  rw [b,c] at a
  by_cases e : x ∈ u.val
  · have z : x ∉ u.val.image m := by
      rintro g
      obtain ⟨y,hy,rfl⟩ := mem_image.mp g
      exact no h u y hy e
    simp only [num,ite_eq_right z,ite_eq_left e,zero_add,card_eq_zero,filter_eq_empty_iff]
    intro v hv xv
    have c := (mem_filter.mp hv).2
    have d := card_pos.mpr (show (u.val ∩ v.val).Nonempty from ⟨x,mem_inter.mpr ⟨e,xv⟩⟩)
    omega
  have f : u ∉ S := by simp [S,e]
  have g : ∑ y ∈ u.val, (num S y + if m y = x then 1 else 0) = 8 := by
    rw [← wt h u,← Nat.mul_one u.val.card]
    apply sum_const_nat
    intro y hy
    by_cases w : m y = x
    · have zz : num S y = 0 := by
        simp only [num,S,card_eq_zero,filter_eq_empty_iff,mem_filter,mem_univ,true_and]
        intro v hx hv
        exact no h v y hv (w.symm ▸ hx)
      simp [w,zz]
    · have l : m x ≠ y := fun eq => w (by rw [←eq,h.inv x])
      have q : num S y = 1 := once h x y (by rintro rfl; contradiction) l
      simp [q,w]
  have j : (∑ y ∈ u.val, if m y = x then 1 else 0) = (if x ∈ u.val.image m then 1 else 0 : ℕ) := by
    rw [← sum_image (h.inv.injective.injOn : Set.InjOn m ↑u.val) (f := fun y => if y = x then (1:ℕ) else 0)]
    simp
  rw [sum_add_distrib,j] at g
  rw [ite_eq_right f] at a
  rw [ite_eq_right e,num]
  omega

theorem common (h : Full C m) (u v : C) (ne : u ≠ v) :
    (H nb (u,v)).card + mates m (u,v) = if v ∈ nb u then 8 else 3 := by
  have a := meet h (nb u) v
  have b : ∑ x ∈ v.val, num (nb u) x =
      ((v.val \ u.val).card * 2 + mates m (u,v)) := by
    simp_rw [occ h]
    rw [sum_add_distrib]
    congr 1
    · have q : v.val \ u.val = v.val.filter (fun x => x ∉ u.val) := by ext; simp
      rw [q,card_filter,sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ u.val <;> simp [hx]
    · rw [←card_filter]
      unfold mates
      congr 1
      ext; simp [and_comm]
  rw [b,reg h] at a
  have l := small h.code u.property v.property (fun g => ne (Subtype.ext g))
  have d := card_sdiff_add_card_inter v.val u.val
  rw [inter_comm,wt h] at d
  change (nb u ∩ nb v).card + _ = _
  have e : v ∈ nb u ↔ (u.val ∩ v.val).card = 0 := by rw [nb,mem_filter]; simp
  by_cases g : v ∈ nb u
  · rw [ite_eq_left g] at a ⊢
    have := e.mp g
    omega
  · rw [ite_eq_right g] at a ⊢
    have z := mt e.mpr g
    omega

theorem md (h : Full C m) (u : C) : mates m (u,u) = 0 := by
  rw [mates,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp a
  exact no h u y hy b

theorem mt (h : Full C m) (u : C) : ∑ v : C, mates m (u,v) = 80 := by
  unfold mates
  change ∑ v : C, (u.val.image m ∩ v.val).card = 80
  rw [total]
  simp only [ten h,sum_const,smul_eq_mul,card_image_of_injective _ h.inv.injective,wt h]

theorem me (h : Full C m) (u : C) : ∑ v ∈ nb u, mates m (u,v) = 24 := by
  change ∑ v ∈ nb u, (u.val.image m ∩ v.val).card = 24
  rw [total]
  have z : ∑ x ∈ u.val.image m, num (nb u) x = (u.val.image m).card * 3 := by
    apply sum_const_nat
    intro x hx
    rw [occ h,ite_eq_left hx]
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [ite_eq_right (no h u y hy)]
  rw [z,card_image_of_injective _ h.inv.injective,wt h]

theorem dbl (h : Full C m) (u : C) : ∑ v : C, pen (mates m) (u,v) = 56 := by
  let A := u.val.image m
  have r (v : C) : pen (mates m) (u,v) =
      ∑ p ∈ A.offDiag, if p.1 ∈ v.val ∧ p.2 ∈ v.val then 1 else 0 := by
    change (A ∩ v.val).card * (A ∩ v.val).card - (A ∩ v.val).card = _
    rw [←offDiag_card, ←card_filter]
    congr 1
    ext p
    simp only [mem_filter,mem_offDiag,mem_inter]
    tauto
  simp_rw [r]
  rw [sum_comm]
  have q : A.offDiag.card = 56 := by
    rw [offDiag_card, show A.card = 8 from (card_image_of_injective _ h.inv.injective).trans (wt h u)]
  rw [←q,←Nat.mul_one A.offDiag.card]
  apply sum_const_nat
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hp
  have z : m x ≠ y := by
    obtain ⟨a,ha,ea⟩ := mem_image.mp hx
    obtain ⟨b,hb,eb⟩ := mem_image.mp hy
    change m a = x at ea
    change m b = y at eb
    rw [←ea,←eb,h.inv a]
    exact fun e => no h u b hb (e ▸ ha)
  simpa only [num,filter_filter,card_filter] using once h x y ne z

theorem selectRow (h : Full C m) :
    ∃ u : C, ∑ v ∈ nb u, (holes nb (u,v) + pen (mates m) (u,v)) ≤ 264 := by
  apply chooseRow nb (mates m) (by simpa using h.size) nsym (nir h) (reg h) _ (md h) (mt h) (dbl h) (me h)
  rintro ⟨u,v⟩ hp
  obtain ⟨ne,ng⟩ := (mem_filter.mp hp).2
  exact (common h u v (Ne.symm ne)).trans (ite_eq_right ng)

end Packing72.Wedge
#print axioms Packing72.Wedge.selectRow

end

section
-- Seven72


namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] [Fintype E] {n : E → Finset E}

theorem holesEq (irr : ∀ a, a ∉ n a) (p : E × E) :
    holes n p + edges n (H n p) (H n p) = (H n p).card * (H n p).card - (H n p).card := by
  let S := H n p
  let L := (S ×ˢ S).filter (fun q => q.2 ∈ n q.1)
  have a : edges n S S = L.card := by
    rw [show L = _ from rfl,card_filter,sum_product]
    simp [edges,linksTo]
  have b : L ⊆ S.offDiag := by
    rintro ⟨u,v⟩ h
    obtain ⟨g,z⟩ := mem_filter.mp h
    obtain ⟨sx,sy⟩ := mem_product.mp g
    exact mem_offDiag.mpr ⟨sx,sy,by intro e; change u = v at e; subst v; exact irr u z⟩
  have g : gaps n ∩ pairs n p = S.offDiag \ L := by
    ext q
    simp only [pairs, gaps, L, S, mem_inter, mem_filter, mem_sdiff, mem_offDiag,
      mem_product,mem_univ]
    tauto
  change _ + edges n S S = S.card * S.card - S.card
  rw [holes,g,a,card_sdiff_add_card_eq_card b,offDiag_card]

variable {C : Cds} {m : P → P}

theorem thinN (h : Full C m) : Thin (nb (C := C)) univ 3 := by
  intro u _ v _ ne ng
  rw [univ_inter]
  have t := common h u v ne
  rw [ite_eq_right ng] at t
  exact (Nat.le_add_right _ _).trans_eq t

theorem rowSum (h : Full C m) (u : C) :
    ∑ v ∈ nb u, (H nb (u,v)).card = 112 := by
  have a (v : C) (hv : v ∈ nb u) : (H nb (u,v)).card + mates m (u,v) = 8 := by
    exact (common h u v (by rintro rfl; exact nir h _ hv)).trans (ite_eq_left hv)
  have z := sum_const_nat a
  rw [sum_add_distrib, me h, reg h] at z
  omega

theorem pick (h : Full C m) :
    ∃ u : C, ∃ v ∈ nb u, holes nb (u,v) + pen (mates m) (u,v) + 10 < 4 * (H nb (u,v)).card := by
  obtain ⟨u,a⟩ := selectRow h
  refine ⟨u,?_⟩
  by_contra! g
  have b := sum_le_sum g
  rw [←mul_sum,rowSum h,sum_add_distrib,sum_const,smul_eq_mul,reg h] at b
  omega

theorem seven (h : Full C m) : ∃ T : Finset C, T.card = 7 ∧ Clique nb T := by
  obtain ⟨u,v,uv,g⟩ := pick h
  have k := common h u v (by rintro rfl; exact nir h u uv)
  rw [ite_eq_left uv] at k
  have e := holesEq (nir h) (u,v)
  unfold pen at g
  have t := thinNext (thinN h) nsym (nir h) (mem_univ u)
  have id : linksTo nb univ u = nb u := univ_inter _
  rw [id] at t
  have r : Thin nb (H nb (u,v)) 1 := thinNext t nsym (nir h) uv
  have d : (H nb (u,v)).card ≤ 8 := by omega
  have l : 2 * ((H nb (u,v)).card * (H nb (u,v)).card) + 66 <
      edges nb (H nb (u,v)) (H nb (u,v)) + 20 * (H nb (u,v)).card := by
    have y : mates m (u,v) = 8 - (H nb (u,v)).card := by omega
    rw [y] at g
    interval_cases (H nb (u,v)).card <;> omega
  have c := dense nsym (nir h) r d l
  have j := extend nsym (nir h) uv (r := 5) c
  rw [←id] at j
  obtain ⟨T,_,ct,q⟩ := extend nsym (nir h) (mem_univ u) (r := 6) j
  exact ⟨T,ct,q⟩

end Packing72.Wedge
#print axioms Packing72.Wedge.seven

end

section
-- Gap72

namespace Packing72.Wedge
open Finset
variable {C : Cds} {m : P → P}

def cover (S : Finset C) := S.biUnion fun v => v.val
def left (m : P → P) (S : Finset C) (u : C) := u.val.image m \ cover S

theorem sep {S : Finset C} (cl : Clique nb S) :
    (S : Set C).PairwiseDisjoint (fun v : C => v.val) := by
  intro u hu v hv ne
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp (cl u hu v hv ne)).2)

theorem coverSize (h : Full C m) {S : Finset C} (cl : Clique nb S) :
    (cover S).card = S.card * 8 := by
  unfold cover
  rw [card_biUnion (sep cl)]
  simp [wt h]

theorem few (h : Full C m) {S : Finset C} (cl : Clique nb S) :
    (∑ u ∈ S, (left m S u).card) + S.card * 8 ≤ 72 := by
  have p : (S : Set C).PairwiseDisjoint (left m S) := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_sdiff.mp hx).1
    obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_sdiff.mp hy).1
    have e := h.inv.injective (ea.trans eb.symm)
    exact disjoint_left.mp (sep cl hu hv ne) ha (e.symm ▸ hb)
  have sub : S.biUnion (left m S) ⊆ (cover S)ᶜ := by
    intro x hx
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr (mem_sdiff.mp hu).2
  have l := card_le_card sub
  rw [card_biUnion p,card_compl,coverSize h cl,Fintype.card_fin] at l
  have d := card_le_univ (cover S)
  rw [coverSize h cl,Fintype.card_fin] at d
  omega

theorem minLeft (h : Full C m) {k : ℕ} (pos : 0 < k)
    (ex : ∃ S : Finset C, S.card = k ∧ Clique nb S) :
    ∃ S : Finset C, S.card = k ∧ Clique nb S ∧ ∃ u ∈ S,
      k * (left m S u).card + k * 8 ≤ 72 ∧
      ∀ T : Finset C, T.card = k → Clique nb T → ∀ v ∈ T,
        (left m S u).card ≤ (left m T v).card := by
  classical
  let A := univ.filter fun p : Finset C × C => p.1.card = k ∧ Clique nb p.1 ∧ p.2 ∈ p.1
  have ha : A.Nonempty := by
    obtain ⟨S,sz,cl⟩ := ex
    obtain ⟨u,hu⟩ := card_pos.mp (sz.symm ▸ pos : 0 < S.card)
    exact ⟨(S,u),mem_filter.mpr ⟨mem_univ _,sz,cl,hu⟩⟩
  obtain ⟨⟨S,u⟩,mem,best⟩ := exists_min_image A (fun p => (left m p.1 p.2).card) ha
  obtain ⟨sz,cl,hu⟩ := (mem_filter.mp mem).2
  change S.card = k at sz
  have b (T : Finset C) (t : T.card = k) (c : Clique nb T) (v : C) (hv : v ∈ T) :
      (left m S u).card ≤ (left m T v).card := best (T,v) (mem_filter.mpr ⟨mem_univ _,t,c,hv⟩)
  refine ⟨S,sz,cl,u,hu,?_,b⟩
  have l : (∑ _ ∈ S, (left m S u).card) ≤ ∑ v ∈ S, (left m S v).card := sum_le_sum (b S sz cl)
  rw [sum_const,smul_eq_mul,sz] at l
  have r := few h cl
  change (∑ v ∈ S, (left m S v).card) + S.card * 8 ≤ 72 at r
  rw [sz] at r
  omega

theorem leftCount (h : Full C m) {S : Finset C} (cl : Clique nb S) (u : C) :
    (left m S u).card + (∑ v ∈ S, mates m (u,v)) = 8 := by
  have e : u.val.image m ∩ cover S = S.biUnion (fun v => u.val.image m ∩ v.val) := by
    ext x
    simp [cover]; grind
  have d : (S : Set C).PairwiseDisjoint (fun v => u.val.image m ∩ v.val) := by
    intro a ha b hb ne
    exact Disjoint.mono inter_subset_right inter_subset_right (sep cl ha hb ne)
  have a := card_sdiff_add_card_inter (u.val.image m) (cover S)
  rw [e,card_biUnion d,card_image_of_injective _ h.inv.injective,wt h] at a
  exact a

theorem cliqueDeg (h : Full C m) {S : Finset C} (cl : Clique nb S) {u : C} (hu : u ∈ S) :
    edges nb (S.erase u) (nb u) + 8 = (S.erase u).card * 8 + (left m S u).card := by
  have t := leftCount h cl u
  rw [← add_sum_erase _ (fun v => mates m (u,v)) hu,md h,zero_add] at t
  have s : edges nb (S.erase u) (nb u) + (∑ v ∈ S.erase u, mates m (u,v)) =
      ∑ _ ∈ S.erase u, (8:ℕ) := by
    unfold edges
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    obtain ⟨ne,mem⟩ := mem_erase.mp hv
    have l := common h u v ne.symm
    rw [ite_eq_left (cl u hu v mem ne.symm)] at l
    exact l
  rw [sum_const,smul_eq_mul] at s
  omega

theorem cliqueE {E : Type} [DecidableEq E] {n : E → Finset E} (irr : ∀ x, x ∉ n x)
    {S : Finset E} (cl : Clique n S) : edges n S S = S.card * (S.card - 1) := by
  have a (x : E) (hx : x ∈ S) : linksTo n S x = S.erase x := by
    ext y
    simp only [linksTo,mem_inter,mem_erase]
    exact ⟨fun ⟨m,l⟩ => ⟨fun e => irr x (e ▸ l),m⟩,fun ⟨e,m⟩ => ⟨m,cl x hx y m e.symm⟩⟩
  calc
    _ = ∑ _ ∈ S, (S.card - 1) := by
      apply sum_congr rfl
      intro x hx
      rw [a x hx,card_erase_of_mem hx]
    _ = _ := by simp

theorem remainder (h : Full C m) {S : Finset C} (cl : Clique nb S) {u : C} (hu : u ∈ S) :
    let A := S.erase u
    let R := nb u \ A
    R.card + A.card = 17 ∧
      edges nb R R + 2 * (A.card * 8 + (left m S u).card) = 128 + A.card * (A.card - 1) := by
  let A := S.erase u
  let R := nb u \ A
  have sub : A ⊆ nb u := by
    intro v hv
    obtain ⟨ne,mem⟩ := mem_erase.mp hv
    exact cl u hu v mem ne.symm
  refine ⟨(card_sdiff_add_card_eq_card sub).trans (reg h u),?_⟩
  have b : Clique nb A := fun x hx y hy => cl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have e : nb u \ R = A := by
    ext v; simp only [R,mem_sdiff]; specialize @sub v; tauto
  have s := splitEdges nsym (show R ⊆ nb u from sdiff_subset)
  rw [e,cliqueE (nir h) b,show edges nb (nb u) (nb u) = 112 from rowSum h u] at s
  have d : edges nb A (nb u) = edges nb A A + edges nb A R := by
    unfold edges
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have t := card_sdiff_add_card_eq_card (inter_subset_inter sub (Subset.refl (nb v)))
    have i : (nb u ∩ nb v) \ (A ∩ nb v) = (R ∩ nb v) := by ext; simp [R]; tauto
    rw [i,add_comm] at t
    exact t.symm
  rw [cliqueE (nir h) b] at d
  have l := cliqueDeg h cl hu
  change edges nb A (nb u) + 8 = A.card * 8 + (left m S u).card at l
  change edges nb R R + 2 * (A.card * 8 + (left m S u).card) = 128 + A.card * (A.card - 1)
  omega

theorem gapStart (h : Full C m) {k : ℕ} (sz : k = 7 ∨ k = 8)
    (ex : ∃ S : Finset C, S.card = k ∧ Clique nb S) :
    ∃ S : Finset C, S.card = k ∧ Clique nb S ∧ ∃ u ∈ S,
      (∀ T : Finset C, T.card = k → Clique nb T → ∀ v ∈ T,
        (left m S u).card ≤ (left m T v).card) ∧
      let R := nb u \ S.erase u
      Thin nb R 2 ∧ R.card + k = 18 ∧ 72 ≤ edges nb R R + 2 * k := by
  obtain ⟨S,sc,cl,u,hu,small,least⟩ := minLeft h (by omega) ex
  refine ⟨S,sc,cl,u,hu,least,?_,?_⟩
  · have t := thinNext (thinN h) nsym (nir h) (mem_univ u)
    rw [linksTo,univ_inter] at t
    intro x hx y hy ne miss
    exact (card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))).trans
      (t x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 ne miss)
  · obtain ⟨rs,l⟩ := remainder h cl hu
    simp only [card_erase_of_mem hu,sc] at rs l
    rcases sz with rfl | rfl <;> norm_num at small l <;> omega

end Packing72.Wedge
#print axioms Packing72.Wedge.gapStart

end

section
-- Charge72

namespace Packing72.Wedge
open Finset
variable {C : Cds} {m : P → P}

theorem uncovered (h : Full C m) {S : Finset C} (cl : Clique nb S) {v : C} (out : v ∉ S) :
    (v.val \ cover S).card + S.card = 8 + (linksTo nb S v).card := by
  have t := meet h S v
  rw [← total, ite_eq_right out] at t
  have e : v.val ∩ cover S = S.biUnion (fun u => v.val ∩ u.val) := by
    ext x; simp [cover]; grind
  have d : (S : Set C).PairwiseDisjoint (fun u => v.val ∩ u.val) := by
    intro a ha b hb ne
    exact Disjoint.mono inter_subset_right inter_subset_right (sep cl ha hb ne)
  have a := card_sdiff_add_card_inter v.val (cover S)
  rw [e,card_biUnion d,wt h] at a
  unfold linksTo; omega

theorem noCharge (h : Full C m) {S : Finset C} (cl : Clique nb S) {u v : C}
    (hu : u ∈ S) (out : v ∉ S) (miss : u ∉ nb v) (big : 3 ≤ (linksTo nb S v).card) :
    Disjoint (left m S u) v.val := by
  have a := common h u v (by rintro rfl; contradiction)
  rw [ite_eq_right (show v ∉ nb u from fun t => miss ((nsym u v).mp t))] at a
  have b : linksTo nb S v ⊆ H nb (u,v) := by
    intro w hw
    obtain ⟨hs,hn⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨cl u hu w hs (by rintro rfl; contradiction),hn⟩
  have c := card_le_card b
  have d : mates m (u,v) = 0 := by omega
  exact Disjoint.mono_left sdiff_subset (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp d))

theorem twiceOutside (h : Full C m) {u : C} {x : P} (hx : x ∉ u.val)
    {A : Finset C} (cl : Clique nb A) : ∃ v ∈ nb u, v ∉ A ∧ x ∈ v.val := by
  have p := occ h u x
  rw [ite_eq_right hx] at p
  have a : 1 < ((nb u).filter fun v => x ∈ v.val).card := by change 1 < num (nb u) x; omega
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp a
  obtain ⟨nv,xv⟩ := mem_filter.mp hv
  obtain ⟨nw,xw⟩ := mem_filter.mp hw
  by_cases va : v ∈ A
  · exact ⟨w,nw,fun wa => disjoint_left.mp (sep cl va wa ne) xv xw,xw⟩
  exact ⟨v,nv,va,xv⟩

theorem charge (h : Full C m) {S A U N : Finset C} (cl : Clique nb S) (ca : Clique nb A)
    {u : C} (hu : u ∈ S) (us : U ⊆ S) {r : ℕ} (least : ∀ v ∈ U, r ≤ (left m S v).card)
    (ns : Disjoint N S)
    (rule : ∀ v ∈ nb u, v ∉ S → v ∉ A → v ∉ N →
      3 ≤ (linksTo nb S v).card ∧ Disjoint U (nb v)) :
    U.card * r + N.card * S.card ≤ N.card * 8 + edges nb N S := by
  have p : (U : Set C).PairwiseDisjoint (left m S) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,ei⟩ := mem_image.mp (mem_sdiff.mp hx).1
    obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_sdiff.mp hy).1
    have e := h.inv.injective (ei.trans ej.symm)
    exact disjoint_left.mp (sep cl (us ha) (us hb) ne) hi (e.symm ▸ hj)
  have sub : U.biUnion (left m S) ⊆ N.biUnion (fun v => v.val \ cover S) := by
    intro x hx
    obtain ⟨a,ha,ax⟩ := mem_biUnion.mp hx
    have avoid := (mem_sdiff.mp ax).2
    have avoid' (v : C) (hv : v ∈ S) (xv : x ∈ v.val) : False :=
      avoid (mem_biUnion.mpr ⟨v,hv,xv⟩)
    obtain ⟨v,hv,va,xv⟩ := twiceOutside h (avoid' u hu) ca
    refine mem_biUnion.mpr ⟨v,?_,mem_sdiff.mpr ⟨xv,avoid⟩⟩
    by_contra vn
    have vs : v ∉ S := fun t => avoid' v t xv
    obtain ⟨big,d⟩ := rule v hv vs va vn
    exact disjoint_left.mp (noCharge h cl (us ha) vs (disjoint_left.mp d ha) big) ax xv
  have b := (card_le_card sub).trans card_biUnion_le
  rw [card_biUnion p] at b
  have c := (sum_le_sum least).trans b
  rw [sum_const,smul_eq_mul] at c
  have d := sum_congr (s₁ := N) rfl (fun v hv => uncovered h cl (disjoint_left.mp ns hv))
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at d
  unfold edges; omega
end Packing72.Wedge
#print axioms Packing72.Wedge.charge

end

section
-- Cross72

namespace Packing72.Wedge
open Finset
variable {C : Cds} {m : P → P}

/-- A disjoint family outside a clique has to meet many of its words. -/
theorem crossGap (h : Full C m) {S A : Finset C} (cl : Clique nb S) (ca : Clique nb A)
    (dis : Disjoint A S) :
    edges nb A S + A.card * 8 + S.card * 8 ≤ 72 + A.card * S.card := by
  have d : (A : Set C).PairwiseDisjoint (fun v => v.val \ cover S) := by
    intro a ha b hb ne
    exact Disjoint.mono sdiff_subset sdiff_subset (sep ca ha hb ne)
  have sub : A.biUnion (fun v => v.val \ cover S) ⊆ (cover S)ᶜ := by
    intro x hx
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr (mem_sdiff.mp hv).2
  have t := card_le_card sub
  rw [card_biUnion d,card_compl,coverSize h cl,Fintype.card_fin] at t
  have s := card_le_univ (cover S)
  rw [coverSize h cl,Fintype.card_fin] at s
  have z := sum_congr (s₁ := A) rfl (fun v hv => uncovered h cl (disjoint_left.mp dis hv))
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at z
  unfold edges; omega

theorem crossSide (h : Full C m) {S A : Finset C} (cl : Clique nb S) (ca : Clique nb A)
    (dis : Disjoint A S) {u : C} (hu : u ∈ S) (sub : A ⊆ nb u) :
    edges nb A (S.erase u) + A.card * 9 + S.card * 8 ≤ 72 + A.card * S.card := by
  have e : edges nb A S = edges nb A (S.erase u) + A.card := by
    rw [edges,edges,show A.card = ∑ _ ∈ A, (1:ℕ) by simp,← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    have a : u ∈ S ∩ nb v := mem_inter.mpr ⟨hu,(nsym u v).mp (sub hv)⟩
    have b : S.erase u ∩ nb v = (S ∩ nb v).erase u := by ext; simp
    unfold linksTo
    rw [b,card_erase_of_mem a]
    have c := card_pos.mpr ⟨u,a⟩; omega
  have z := crossGap h cl ca dis
  omega
end Packing72.Wedge
#print axioms Packing72.Wedge.crossSide

end

section
-- Eight72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

lemma simpleEdges (irr : ∀ v, v ∉ n v) (A : Finset E) :
    edges n A A ≤ A.card * (A.card - 1) := by
  have b (v : E) (hv : v ∈ A) : (linksTo n A v).card ≤ A.card - 1 := by
    rw [←card_erase_of_mem hv]
    apply card_le_card
    intro w hw
    obtain ⟨ha,hn⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨fun e => irr v (e ▸ hn),ha⟩
  simpa [edges,smul_eq_mul] using sum_le_sum b

lemma growFive (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ v, v ∉ n v)
    {S : Finset E} (h : Thin n S 1) (sz : 6 ≤ S.card) (up : S.card ≤ 8)
    (big : 2 * (S.card * S.card) + 66 < edges n S S + 20 * S.card)
    (many : 5 * S.card ≤ edges n S S + 4) : ∃ T ⊆ S, T.card = 6 ∧ Clique n T := by
  obtain ⟨A,sub,c,cl⟩ := dense sym irr h up big
  by_contra no6
  have b (x : E) (hx : x ∈ S \ A) : (linksTo n A x).card ≤ 1 := by
    obtain ⟨sx,ax⟩ := mem_sdiff.mp hx
    have miss : ∃ y ∈ A, y ∉ n x := by
      by_contra! all
      exact no6 (extend sym irr sx ⟨A,subset_inter sub (fun y hy => all y hy),c,cl⟩)
    obtain ⟨y,hy,ng⟩ := miss
    apply le_trans _ (h x sx y (sub hy) (by rintro rfl; contradiction) ng)
    apply card_le_card
    intro z hz
    obtain ⟨az,l⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨sub az,mem_inter.mpr ⟨l,cl y hy z az (by rintro rfl; contradiction)⟩⟩
  have l : edges n (S \ A) A ≤ (S \ A).card := by simpa [edges] using sum_le_sum b
  have p := splitEdges sym sub
  rw [cliqueE irr cl,c] at p
  have t := simpleEdges irr (S \ A)
  rw [card_sdiff_of_subset sub,c] at l t
  interval_cases S.card <;> norm_num at many big t l <;> omega

lemma highNeighbors (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ v, v ∉ n v)
    {S : Finset E} (h : Thin n S 2) {v : E} (hv : v ∈ S) :
    let A := linksTo n S v
    let r := S.card - A.card - 1
    edges n S S ≤ edges n A A + 2 * (A.card + r*2) + r*(r-1) := by
  let A := linksTo n S v
  let R := (S \ A).erase v
  have sa : A ⊆ S := inter_subset_left
  have av : v ∉ A := by simp [A,linksTo,irr]
  have vb : v ∈ S \ A := mem_sdiff.mpr ⟨hv,av⟩
  have cr : R.card = S.card - A.card - 1 := by rw [show R = _ from rfl,card_erase_of_mem vb,card_sdiff_of_subset sa]
  have ba : edges n (S \ A) A ≤ A.card + R.card * 2 := by
    unfold edges
    rw [←add_sum_erase _ _ vb]
    apply Nat.add_le_add (card_le_card inter_subset_left)
    have l (x : E) (hx : x ∈ R) : (linksTo n A x).card ≤ 2 := by
      obtain ⟨ne,u⟩ := mem_erase.mp hx
      obtain ⟨sx,ng⟩ := mem_sdiff.mp u
      have z := h v hv x sx ne.symm (fun a => ng (mem_inter.mpr ⟨sx,a⟩))
      simpa [linksTo,A,inter_assoc] using z
    simpa [smul_eq_mul] using sum_le_sum l
  have bb : edges n (S \ A) (S \ A) = edges n R R := by
    have e : linksTo n (S \ A) v = ∅ := by ext x; simp [A,linksTo]
    unfold edges
    rw [← add_sum_erase _ _ vb,e,card_empty,zero_add]
    apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    simp only [linksTo,R,mem_inter,mem_erase]
    have z : y ∈ n x → y ≠ v := by
      rintro a rfl
      obtain ⟨sx,nx⟩ := mem_sdiff.mp (mem_erase.mp hx).2
      exact nx (mem_inter.mpr ⟨sx,(sym _ _).mp a⟩)
    tauto
  have cc := simpleEdges irr R
  rw [cr] at ba cc
  rw [splitEdges sym sa,bb]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ba) _) cc

variable {C : Cds} {m : P → P}

theorem secondSeven (h : Full C m) {u : C} {S : Finset C} (sub : S ⊆ nb u)
    (thin : Thin nb S 2) (sz : S.card = 10) (e : 56 ≤ edges nb S S) :
    ∃ Q ⊆ S, Q.card = 7 ∧ Clique nb Q := by
  have a : ∃ v ∈ S, 6 ≤ (linksTo nb S v).card := by
    by_contra! low
    have t := sum_le_sum (s := S) (fun v hv => Nat.le_of_lt_succ (low v hv))
    rw [sum_const,smul_eq_mul,sz] at t
    unfold edges at e
    omega
  obtain ⟨v,hv,l⟩ := a
  have uv : u ≠ v := by rintro rfl; exact nir h _ (sub hv)
  have p := common h u v uv
  rw [ite_eq_left (sub hv)] at p
  have b : (linksTo nb S v).card ≤ 8 := by
    exact (card_le_card (inter_subset_inter sub (Subset.refl (nb v)))).trans
      (show (H nb (u,v)).card ≤ 8 by omega)
  have t := highNeighbors nsym (nir h) thin hv
  dsimp only at t
  rw [sz] at t
  apply extend nsym (nir h) hv
  apply growFive nsym (nir h) (thinNext thin nsym (nir h) hv) l b <;>
    interval_cases (linksTo nb S v).card <;> norm_num at t ⊢ <;> omega

theorem twoEights (h : Full C m) (ex : ∃ S : Finset C, S.card = 8 ∧ Clique nb S) :
    ∃ S : Finset C, S.card = 8 ∧ Clique nb S ∧ ∃ u ∈ S,
      (∀ T : Finset C, T.card = 8 → Clique nb T → ∀ v ∈ T,
        (left m S u).card ≤ (left m T v).card) ∧
      ∃ Q ⊆ nb u \ S.erase u, Q.card = 7 ∧ Clique nb Q := by
  obtain ⟨S,c,cl,u,hu,least,t,s,b⟩ := gapStart h (Or.inr rfl) ex
  exact ⟨S,c,cl,u,hu,least,secondSeven h sdiff_subset t (by omega) (by omega)⟩

end Packing72.Wedge
#print axioms Packing72.Wedge.twoEights

end

section
-- Tail72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

lemma tailSwap (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (A B : Finset E) :
    edges n A B = edges n B A := by
  have p (U V : Finset E) : edges n U V = ∑ x ∈ U, ∑ y ∈ V, if y ∈ n x then 1 else 0 := by
    simp [edges,linksTo]
  rw [p,p,sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [sym x y]

lemma tailUpper {A B : Finset E} {d : ℕ} (h : ∀ x ∈ A, (linksTo n B x).card ≤ d) :
    edges n A B ≤ A.card * d := by
  simpa [edges,smul_eq_mul] using sum_le_sum h

theorem tailEight (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    {Q R : Finset E} {r : ℕ} (rc : R.card = 3)
    (cap : ∀ q ∈ Q, (linksTo n R q).card ≤ 2)
    (lim : ∀ x ∈ R, (linksTo n Q x).card ≤ 2)
    (z : 5 + r ≤ edges n R Q) (w : edges n R R + 2 * (edges n R Q + r) = 16)
    (dbl : ∀ x ∈ R, (linksTo n Q x).card = 2 → ∀ y ∈ R, y ∈ n x →
      linksTo n Q y ⊆ linksTo n Q x)
    (gap : (∀ x ∈ R, (linksTo n Q x).card = 2) → r = 0) : False := by
  have a := tailUpper lim
  rw [rc] at a
  have rem (x : E) (hx : x ∈ R) : edges n R Q ≤ (linksTo n Q x).card + 4 := by
    have b := tailUpper (A := R.erase x) (fun y hy => lim y (mem_of_mem_erase hy))
    rw [card_erase_of_mem hx,rc] at b
    unfold edges at b ⊢
    rw [←add_sum_erase _ _ hx]
    omega
  have r0 : r = 0 := by
    by_contra ne
    exact ne (gap (fun x hx => by have := rem x hx; have := lim x hx; omega))
  obtain ⟨x,hx,deg⟩ : ∃ x ∈ R, 2 ≤ (linksTo n R x).card := by
    by_contra! low
    have b := tailUpper (d := 1) (fun x hx => Nat.le_of_lt_succ (low x hx))
    rw [rc] at b
    omega
  have all : R.erase x ⊆ linksTo n R x := by
    have s : linksTo n R x ⊆ R.erase x := by
      intro y hy
      obtain ⟨m,l⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨fun e => irr x (e ▸ l),m⟩
    exact (eq_of_subset_of_card_le s (by rw [card_erase_of_mem hx,rc]; omega)).ge
  have b := tailUpper (A := linksTo n Q x) (fun q hq => cap q (mem_inter.mp hq).1)
  rw [tailSwap sym] at b
  by_cases two : (linksTo n Q x).card = 2
  · have eq : edges n R (linksTo n Q x) = edges n R Q := by
      unfold edges
      apply sum_congr rfl
      intro y hy
      have s : linksTo n Q y ⊆ linksTo n Q x := by
        by_cases e : y = x
        · subst y; exact Subset.refl _
        exact dbl x hx two y hy (mem_inter.mp (all (mem_erase.mpr ⟨e,hy⟩))).2
      apply congrArg Finset.card
      exact Subset.antisymm (inter_subset_inter inter_subset_left (Subset.refl _))
        (fun _ h => mem_inter.mpr ⟨s h,(mem_inter.mp h).2⟩)
    omega
  have l := lim x hx
  have lower (y : E) (hy : y ∈ R) : 1 ≤ (linksTo n (linksTo n Q x) y).card := by
    have s : linksTo n Q x ⊆ linksTo n Q y := by
      by_cases e : y = x
      · subst y; exact Subset.refl _
      have t : edges n R Q ≤ (linksTo n Q x).card + (linksTo n Q y).card + 2 := by
        have hy' := mem_erase.mpr ⟨e,hy⟩
        have ub := tailUpper (A := (R.erase x).erase y)
          (fun v hv => lim v (mem_of_mem_erase (mem_of_mem_erase hv)))
        rw [card_erase_of_mem hy',card_erase_of_mem hx,rc] at ub
        unfold edges at ub ⊢
        rw [←add_sum_erase _ _ hx,←add_sum_erase _ _ hy']
        omega
      have ly := lim y hy
      exact dbl y hy (by omega) x hx ((sym x y).mp (mem_inter.mp (all (mem_erase.mpr ⟨e,hy⟩))).2)
    have d : linksTo n Q x ⊆ linksTo n (linksTo n Q x) y :=
      fun _ h => mem_inter.mpr ⟨h,(mem_inter.mp (s h)).2⟩
    exact le_trans (by have := rem x hx; omega) (card_le_card d)
  have c := sum_le_sum lower
  rw [sum_const,smul_eq_mul,rc] at c
  unfold edges at b
  omega

lemma tailDouble (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) {S Q R : Finset E}
    (thin : Thin n S 2) (qs : Q ⊆ S) (rs : R ⊆ S) (dj : Disjoint R Q)
    (cl : Clique n Q) (x : E) (hx : x ∈ R) (two : (linksTo n Q x).card = 2)
    (y : E) (hy : y ∈ R) (l : y ∈ n x) : linksTo n Q y ⊆ linksTo n Q x := by
  intro q hq
  obtain ⟨m,a⟩ := mem_inter.mp hq
  refine mem_inter.mpr ⟨m,?_⟩
  by_contra no
  have s : insert y (linksTo n Q x) ⊆ S ∩ (n x ∩ n q) := by
    refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨rs hy,mem_inter.mpr ⟨l,(sym _ _).mp a⟩⟩,?_⟩
    intro z hz
    obtain ⟨b,d⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨qs b,mem_inter.mpr ⟨d,cl q m z b (fun e => no (e ▸ d))⟩⟩
  have t := (card_le_card s).trans (thin x (rs hx) q (qs m)
    (fun e => disjoint_left.mp dj hx (e.symm ▸ m)) no)
  rw [card_insert_of_notMem (show y ∉ linksTo n Q x from fun h => disjoint_left.mp dj hy (mem_inter.mp h).1),two] at t
  omega

theorem tailGap {C : Cds} {m : P → P} (h : Full C m) {Q R A : Finset C} {u : C}
    {r : ℕ} (qc : Q.card = 7) (rc : R.card = 3) (cl : Clique nb (insert u Q))
    (ca : Clique nb A) (out : u ∉ Q)
    (least : ∀ v ∈ Q, r ≤ (left m (insert u Q) v).card)
    (rest : ∀ v ∈ nb u, v ∉ Q → v ∉ A → v ∈ R)
    (two : ∀ x ∈ R, (linksTo nb Q x).card = 2) : r = 0 := by
  have z := tailUpper (n := nb) (B := Q) (d := 2) (A := R) (fun x hx => (two x hx).le)
  rw [rc,tailSwap nsym] at z
  obtain ⟨q,hq,zero⟩ : ∃ q ∈ Q, (linksTo nb R q).card = 0 := by
    by_contra! no
    have t := sum_le_sum (s := Q) (fun q hq => Nat.one_le_iff_ne_zero.mpr (no q hq))
    rw [sum_const,smul_eq_mul,qc] at t
    unfold edges at z
    omega
  have s : ({q} : Finset C) ⊆ insert u Q := singleton_subset_iff.mpr (mem_insert_of_mem hq)
  have small : ∀ v ∈ ({q} : Finset C), r ≤ (left m (insert u Q) v).card := by
    simpa using least q hq
  have t := charge h cl ca (mem_insert_self u Q) s small (N := ∅) (by simp)
  have f := t (by
    intro v hv nv na _
    have vr := rest v hv (fun hq => nv (mem_insert_of_mem hq)) na
    constructor
    · have sub : insert u (linksTo nb Q v) ⊆ linksTo nb (insert u Q) v := by
        refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨mem_insert_self _ _,(nsym u v).mp hv⟩,?_⟩
        exact inter_subset_inter (subset_insert _ _) (Subset.refl _)
      have a := card_le_card sub
      rw [card_insert_of_notMem (show u ∉ linksTo nb Q v from fun e => out (mem_inter.mp e).1),two v vr] at a
      exact a
    · apply disjoint_left.mpr
      intro x hx l
      obtain rfl := mem_singleton.mp hx
      have m : v ∈ linksTo nb R x := mem_inter.mpr ⟨vr,(nsym v x).mp l⟩
      rw [card_eq_zero.mp zero] at m
      exact notMem_empty _ m)
  simpa [edges] using f

end Packing72.Wedge
#print axioms Packing72.Wedge.tailEight
#print axioms Packing72.Wedge.tailDouble
#print axioms Packing72.Wedge.tailGap

end

section
-- Join72



namespace Packing72.Wedge
open Finset
variable {C : Cds} {m : P → P}

lemma edgeParts {U V : Finset C} (sub : V ⊆ U) (T : Finset C) :
    edges nb T U = edges nb T V + edges nb T (U \ V) := by
  unfold edges
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have t := card_sdiff_add_card_eq_card (inter_subset_inter sub (Subset.refl (nb v)))
  have e : (U ∩ nb v) \ (V ∩ nb v) = (U \ V) ∩ nb v := by ext; simp; tauto
  rw [e,add_comm] at t
  exact t.symm

lemma tailCounts (h : Full C m) {S Q : Finset C} {u : C} (cl : Clique nb S) (hu : u ∈ S)
    (sub : Q ⊆ nb u \ S.erase u) (cq : Clique nb Q) (size : Q.card + 1 = S.card)
    (least : (left m S u).card ≤ (left m (insert u Q) u).card) :
    let R := (nb u \ S.erase u) \ Q
    let r := (left m S u).card
    let z := edges nb R Q
    R.card + 2 * Q.card = 17 ∧
    (S.card = 8 → 5 + r ≤ z ∧ edges nb R R + 2 * (z + r) = 16) ∧
    (S.card = 7 → 6 + r ≤ z ∧ edges nb R R + 2 * (z + r) = 32) := by
  have qa : Q ⊆ nb u := sub.trans sdiff_subset
  have out : u ∉ Q := fun a => nir h u (qa a)
  have big : Clique nb (insert u Q) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
    · contradiction
    · exact qa b
    · exact (nsym _ _).mp (qa a)
    · exact cq x a y b ne
  have dis : Disjoint Q S := by
    apply disjoint_left.mpr
    intro x hx sx
    exact (mem_sdiff.mp (sub hx)).2 (mem_erase.mpr ⟨by rintro rfl; contradiction,sx⟩)
  have cross := crossSide h cl cq dis hu qa
  have a : S.erase u ⊆ nb u := by
    intro x hx
    obtain ⟨ne,sx⟩ := mem_erase.mp hx
    exact cl u hu x sx ne.symm
  have deg := cliqueDeg h big (mem_insert_self u Q)
  rw [erase_insert out,edgeParts a,edgeParts sub,cliqueE (nir h) cq,
    tailSwap nsym Q ((nb u \ S.erase u) \ Q)] at deg
  obtain ⟨sc,w⟩ := remainder h cl hu
  have l := card_sdiff_add_card_eq_card sub
  rw [splitEdges nsym sub,cliqueE (nir h) cq,card_erase_of_mem hu] at w
  rw [card_erase_of_mem hu] at sc
  dsimp only
  refine ⟨by omega,?_,?_⟩ <;> intro eq <;>
    have val : Q.card = S.card - 1 := by omega
  all_goals rw [val,eq] at cross w deg; norm_num at cross w deg; constructor <;> omega

lemma tailCap (h : Full C m) {Q R : Finset C} {u : C} (qa : Q ⊆ nb u) (ra : R ⊆ nb u)
    (dj : Disjoint R Q) (cq : Clique nb Q) (q : C) (hq : q ∈ Q) :
    (linksTo nb R q).card + (Q.card - 1) ≤ 8 := by
  have a := common h u q (by rintro rfl; exact nir h _ (qa hq))
  rw [ite_eq_left (qa hq)] at a
  have d : Disjoint (linksTo nb R q) (Q.erase q) :=
    Disjoint.mono inter_subset_left (erase_subset _ _) dj
  have s : linksTo nb R q ∪ Q.erase q ⊆ H nb (u,q) := by
    apply union_subset (inter_subset_inter ra (Subset.refl _))
    intro x hx
    obtain ⟨ne,mx⟩ := mem_erase.mp hx
    exact mem_inter.mpr ⟨qa mx,cq q hq x mx ne.symm⟩
  have b := card_le_card s
  rw [card_union_of_disjoint d,card_erase_of_mem hq] at b
  omega

lemma tailLim (h : Full C m) {Q R : Finset C} {u : C} (qa : Q ⊆ nb u) (ra : R ⊆ nb u)
    (dj : Disjoint R Q) (cq : Clique nb Q)
    (no : ¬ ∃ T : Finset C, T.card = Q.card + 2 ∧ Clique nb T)
    (x : C) (hx : x ∈ R) : (linksTo nb Q x).card ≤ 2 := by
  have t := thinNext (thinN h) nsym (nir h) (mem_univ u)
  rw [linksTo,univ_inter] at t
  obtain ⟨y,hy,miss⟩ : ∃ y ∈ Q, y ∉ nb x := by
    by_contra! all
    have e := extend nsym (nir h) (ra hx) (r := Q.card)
      ⟨Q,subset_inter qa (fun y hy => all y hy),rfl,cq⟩
    rw [←show linksTo nb univ u = nb u from univ_inter _] at e
    obtain ⟨T,_,sz,c⟩ := extend nsym (nir h) (mem_univ u) e
    exact no ⟨T,sz,c⟩
  apply le_trans _ (t x (ra hx) y (qa hy) (by rintro rfl; exact disjoint_left.mp dj hx hy) miss)
  apply card_le_card
  intro z hz
  obtain ⟨mz,l⟩ := mem_inter.mp hz
  exact mem_inter.mpr ⟨qa mz,mem_inter.mpr ⟨l,cq y hy z mz (by rintro rfl; contradiction)⟩⟩

theorem nineFromEight (h : Full C m) (ex : ∃ S : Finset C, S.card = 8 ∧ Clique nb S) :
    ∃ T : Finset C, T.card = 9 ∧ Clique nb T := by
  by_contra no
  obtain ⟨S,sc,cl,u,hu,least,Q,sub,qc,cq⟩ := twoEights h ex
  let R := (nb u \ S.erase u) \ Q
  have qa : Q ⊆ nb u := sub.trans sdiff_subset
  have ra : R ⊆ nb u := sdiff_subset.trans sdiff_subset
  have dj : Disjoint R Q := sdiff_disjoint
  have out : u ∉ Q := fun a => nir h u (qa a)
  have big : Clique nb (insert u Q) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
    · contradiction
    · exact qa b
    · exact (nsym _ _).mp (qa a)
    · exact cq x a y b ne
  have minQ := least _ (by rw [card_insert_of_notMem out,qc]) big
  obtain ⟨sz,k,_⟩ := tailCounts h cl hu sub cq (by omega) (minQ u (mem_insert_self _ _))
  obtain ⟨z,w⟩ := k sc
  have rc : R.card = 3 := by unfold R; omega
  have t := thinNext (thinN h) nsym (nir h) (mem_univ u)
  rw [linksTo,univ_inter] at t
  refine tailEight nsym (nir h) rc ?_ (tailLim h qa ra dj cq (by rw [qc]; exact no)) z w
    (tailDouble nsym t qa ra dj cq) ?_
  · intro q hq
    have b := tailCap h qa ra dj cq q hq
    omega
  · apply tailGap h qc rc big (A := S.erase u) _ out (fun v hv => minQ v (mem_insert_of_mem hv))
    · exact fun v hv nq na => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,na⟩,nq⟩
    · exact fun x hx y hy => cl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)

end Packing72.Wedge
#print axioms Packing72.Wedge.nineFromEight

end

section
-- Parallel72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

theorem maxE (irr : ∀ x, x ∉ n x) (S : Finset E) :
    edges n S S ≤ S.card * (S.card-1) := by
  calc
    _ ≤ ∑ _ ∈ S, (S.card - 1) := by
      apply sum_le_sum
      intro x hx
      rw [← card_erase_of_mem hx]
      apply card_le_card
      intro y hy
      obtain ⟨s,a⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨by rintro rfl; exact irr _ a,s⟩
    _ = _ := by simp

theorem degPair (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    {S : Finset E} (thin : Thin n S 2) {x y : E} (a : x ∈ S) (b : y ∈ S)
    (ne : x ≠ y) (na : y ∉ n x) :
    (linksTo n S x).card + (linksTo n S y).card ≤ S.card := by
  have sub : linksTo n S x ∪ linksTo n S y ⊆ (S.erase x).erase y := by
    intro v hv
    have nb : x ∉ n y := fun q => na ((sym _ _).mpr q)
    simp only [linksTo,mem_union,mem_inter] at hv
    simp only [mem_erase]
    refine ⟨?_,?_,by tauto⟩
    · rintro rfl; exact hv.elim (fun z => na z.2) (fun z => irr _ z.2)
    · rintro rfl; exact hv.elim (fun z => irr _ z.2) (fun z => nb z.2)
  have d := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,b⟩),card_erase_of_mem a] at d
  have l := card_le_card (show ({x,y} : Finset E) ⊆ S from insert_subset_iff.mpr ⟨a,singleton_subset_iff.mpr b⟩)
  simp [ne] at l
  have u := card_union_add_card_inter (linksTo n S x) (linksTo n S y)
  have e : linksTo n S x ∩ linksTo n S y = S ∩ (n x ∩ n y) := by ext; simp [linksTo]; tauto
  rw [e] at u
  specialize thin x a y b ne na
  omega

theorem eraseE (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    {S : Finset E} {x : E} (a : x ∈ S) :
    edges n S S = edges n (S.erase x) (S.erase x) + 2*(linksTo n S x).card := by
  have p := splitEdges sym (erase_subset x S)
  have eq : S \ S.erase x = {x} := by ext v; simp; grind
  rw [eq] at p
  have e : linksTo n (S.erase x) x = linksTo n S x := by
    ext y; simp only [linksTo,mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by rintro rfl; exact irr _ h.2,h.1⟩,h.2⟩⟩
  have z : edges n {x} {x} = 0 := by simp [edges,linksTo,irr]
  rw [z,add_zero] at p
  simpa only [edges,sum_singleton,e] using p

theorem coreEight (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    {S : Finset E} (thin : Thin n S 2) (sz : S.card = 9) (ed : edges n S S = 56) :
    ∃ x ∈ S, Clique n (S.erase x) ∧ (linksTo n S x).card = 0 := by
  have low : ∃ x ∈ S, (linksTo n S x).card ≤ 4 := by
    by_contra! hi
    have cl : Clique n S := by
      intro x hx y hy ne
      by_contra na
      have d := degPair sym irr thin hx hy ne na
      have u := hi x hx; have v := hi y hy
      omega
    rw [cliqueE irr cl,sz] at ed
    contradiction
  obtain ⟨x,hx,l⟩ := low
  have a := eraseE sym irr hx
  let T := S.erase x
  have szT : T.card = 8 := by simp [T,card_erase_of_mem hx,sz]
  have hi : 48 ≤ edges n T T := by unfold T; omega
  have cl : Clique n T := by
    intro y hy z hz ne
    by_contra na
    have th : Thin n T 2 := by
      intro u hu v hv uv e
      exact (card_le_card (inter_subset_inter (erase_subset _ _) (Subset.refl _))).trans
        (thin u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) uv e)
    have d := degPair sym irr th hy hz ne na
    have b := eraseE sym irr hy
    have c := eraseE sym irr (mem_erase.mpr ⟨ne.symm,hz⟩)
    have mz : (linksTo n (T.erase y) z).card ≤ (linksTo n T z).card :=
      card_le_card (inter_subset_inter (erase_subset _ _) (Subset.refl _))
    have mx := maxE irr ((T.erase y).erase z)
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hz⟩), card_erase_of_mem hy,szT] at mx
    omega
  refine ⟨x,hx,cl,?_⟩
  rw [cliqueE irr cl,szT] at a
  omega

variable {C : Cds} {m : P → P}

theorem allCover (h : Full C m) {S : Finset C} (cl : Clique nb S) (sz : S.card = 9) :
    cover S = univ := eq_univ_of_card _ (by rw [coverSize h cl,sz,Fintype.card_fin])

theorem uniqueMiss (h : Full C m) {S : Finset C} (cl : Clique nb S) (sz : S.card = 9)
    {v : C} (hv : v ∉ S) : (S ∩ nb v).card = 1 := by
  have a := meet h S v
  have one (x : P) : num S x = 1 := by
    obtain ⟨u,hu,mx⟩ := mem_biUnion.mp (show x ∈ cover S by rw [allCover h cl sz]; simp)
    have e : S.filter (fun w => x ∈ w.val) = {u} := by
      ext w
      simp only [mem_filter,mem_singleton]
      refine ⟨fun ⟨hw,xw⟩ => ?_,by rintro rfl; exact ⟨hu,mx⟩⟩
      by_contra ne
      exact disjoint_left.mp (sep cl hw hu ne) xw mx
    simp [num,e]
  simp [one,wt h,sz,hv] at a
  omega

theorem secondClass (h : Full C m) {S : Finset C} (cl : Clique nb S) (sz : S.card = 9)
    {u : C} (hu : u ∈ S) :
    let R := nb u \ S.erase u
    ∃ x ∈ R, u.val.image m = x.val ∧ Clique nb (R.erase x) ∧ (R.erase x).card = 8 := by
  let R := nb u \ S.erase u
  have sub : R ⊆ nb u := sdiff_subset
  have l : (left m S u).card = 0 := by simp [left,allCover h cl sz]
  obtain ⟨cr,er⟩ := remainder h cl hu
  rw [card_erase_of_mem hu,sz] at cr
  rw [card_erase_of_mem hu,sz,l] at er
  have size : R.card = 9 := by unfold R; omega
  have ed : edges nb R R = 56 := by unfold R; omega
  have th := thinNext (thinN h) nsym (nir h) (mem_univ u)
  rw [linksTo,univ_inter] at th
  have t : Thin nb R 2 := fun a ha b hb ne na =>
    (card_le_card (inter_subset_inter sub (Subset.refl _))).trans (th a (sub ha) b (sub hb) ne na)
  obtain ⟨x,hx,cx,zero⟩ := coreEight nsym (nir h) t size ed
  refine ⟨x,hx,?_,cx,by rw [card_erase_of_mem hx,size]⟩
  have ax := sub hx
  have ne : u ≠ x := by rintro rfl; exact nir h _ ax
  have xn : x ∉ S := fun xm => (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨ne.symm,xm⟩)
  have one := uniqueMiss h cl sz xn
  have e : H nb (u,x) ⊆ linksTo nb R x := by
    intro v hv
    obtain ⟨av,bv⟩ := mem_inter.mp hv
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨av,?_⟩,bv⟩
    intro vs
    have d := card_le_card (show ({v,u} : Finset C) ⊆ S ∩ nb x from
      insert_subset_iff.mpr ⟨mem_inter.mpr ⟨mem_of_mem_erase vs,bv⟩,
      singleton_subset_iff.mpr (mem_inter.mpr ⟨hu,(nsym _ _).mp ax⟩)⟩)
    rw [card_insert_of_notMem (by simpa using (mem_erase.mp vs).1),card_singleton] at d
    omega
  have z := card_le_card e
  have p := common h u x ne
  rw [ite_eq_left ax] at p
  have q : (u.val.image m ∩ x.val).card = 8 := by change mates m (u,x) = 8; omega
  exact (eq_of_subset_of_card_le inter_subset_left (by rw [q,card_image_of_injective _ h.inv.injective,wt h])).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by rw [q,wt h]))

theorem parallel (h : Full C m) {S : Finset C} (cl : Clique nb S) (sz : S.card = 9) :
    ∀ B ∈ C, B.image m ∈ C := by
  have get {T : Finset C} (c : Clique nb T) (s : T.card = 9) {u : C} (a : u ∈ T) :
      u.val.image m ∈ C := by
    obtain ⟨x,_,e,_⟩ := secondClass h c s a
    rw [e]; exact x.property
  intro B hb
  let v : C := ⟨B,hb⟩
  change v.val.image m ∈ C
  by_cases hv : v ∈ S
  · exact get cl sz hv
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (S ∩ nb v).card by rw [uniqueMiss h cl sz hv]; decide)
  obtain ⟨su,au⟩ := mem_inter.mp hu
  obtain ⟨x,hx,e,cx,sx⟩ := secondClass h cl sz su
  by_cases eq : v = x
  · rw [eq,← e,image_image,show m ∘ m = id from funext h.inv,image_id]
    exact u.property
  let T := (nb u \ S.erase u).erase x
  have sub : T ⊆ nb u := (erase_subset _ _).trans sdiff_subset
  have vt : v ∈ T := mem_erase.mpr ⟨eq,mem_sdiff.mpr ⟨(nsym _ _).mp au,fun a => hv (mem_of_mem_erase a)⟩⟩
  have ct : Clique nb (insert u T) := by
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|a <;> rcases mem_insert.mp hz with rfl|b
    · contradiction
    · exact sub b
    · exact (nsym _ _).mp (sub a)
    · exact cx y a z b ne
  exact get ct (by rw [card_insert_of_notMem (fun a => nir h u (sub a)),sx]) (mem_insert_of_mem vt)
end Packing72.Wedge
#print axioms Packing72.Wedge.parallel

end

section
-- Four72


namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

lemma fourFibers (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    {S Q R : Finset E} (thin : Thin n S 2) (qs : Q ⊆ S) (rs : R ⊆ S)
    (dj : Disjoint R Q) (cl : Clique n Q) (cap : ∀ q ∈ Q, (linksTo n R q).card ≤ 3)
    {v : E} (hv : v ∈ R) (rc : R.card = 5)
    (two : ∀ x ∈ R.erase v, (linksTo n Q x).card = 2) :
    let D := R.erase v
    let f := linksTo n Q
    let k := (D.image f).card
    2 ≤ k ∧ edges n R R + 2*k ≤ (if (f v).card = 0 then 16 else 12) ∧
    (edges n R R ≥ 8 → ∃ x ∈ D, v ∈ n x) := by
  let D := R.erase v
  let f := linksTo n Q
  let I := D.image f
  let F := fun j => D.filter (fun x => f x = j)
  have dc : D.card = 4 := by rw [show D = R.erase v from rfl,card_erase_of_mem hv,rc]
  have dr : D ⊆ R := erase_subset _ _
  have maps : ∀ x ∈ D, f x ∈ I := fun x hx => mem_image_of_mem f hx
  have dist := tailDouble sym thin qs rs dj cl
  have info (j) (hj : j ∈ I) : 1 ≤ (F j).card ∧ (F j).card ≤ 3 ∧
      ∑ x ∈ F j, (linksTo n D x).card ≤ (F j).card * ((F j).card - 1) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (f x).card by rw [show (f x).card = 2 from two _ hx]; decide)
    refine ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩, le_trans (card_le_card ?_) (cap q (mem_inter.mp hq).1),?_⟩
    · intro y hy
      obtain ⟨dy,e⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨dr dy,(sym q y).mpr (mem_inter.mp (show q ∈ f y by rwa [e])).2⟩
    refine le_trans ?_ (maxE irr (F (f x)))
    apply sum_le_sum
    intro y hy
    obtain ⟨dy,e⟩ := mem_filter.mp hy
    apply card_le_card
    intro z hz
    obtain ⟨dz,l⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨dz,(eq_of_subset_of_card_le
      (dist y (dr dy) (two y dy) z (dr dz) l) (by rw [two y dy,two z dz])).trans e⟩,l⟩
  let t := fun j => if (F j).card = 3 then 1 else (0 : ℕ)
  have tot : ∑ j ∈ I, (F j).card = 4 := by
    simpa [F,dc] using sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  have bound : edges n D D + 2*I.card ≤ 8 + 2 * ∑ j ∈ I, t j := by
    have l (j) (hj : j ∈ I) : (∑ x ∈ F j, (linksTo n D x).card) + 2 ≤ 2*(F j).card + 2*t j := by
      obtain ⟨a,b,c⟩ := info j hj
      interval_cases h : (F j).card <;> simp [t,h] at * <;> omega
    have a := sum_le_sum l
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,←mul_sum,←mul_sum,tot] at a
    rw [show edges n D D = ∑ j ∈ I, ∑ x ∈ F j, (linksTo n D x).card from
      (sum_fiberwise_of_maps_to maps _).symm]
    omega
  have small (j) (hj : j ∈ I) : 3 * t j ≤ (F j).card := by unfold t; split <;> omega
  have a := sum_le_sum small
  rw [←mul_sum,tot] at a
  have k : 2 ≤ I.card := by
    have a := sum_le_sum (s := I) (f := fun j => (F j).card) (g := fun _ => 3) (fun j hj => (info j hj).2.1)
    rw [tot,sum_const,smul_eq_mul] at a
    omega
  let L := linksTo n R v
  have ld : L ⊆ D := by
    intro x hx
    obtain ⟨rx,l⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨by rintro rfl; exact irr _ l,rx⟩
  have e : edges n R R = edges n D D + 2*L.card := eraseE sym irr hv
  refine ⟨k,?_,?_⟩
  case refine_2 =>
    intro high
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
    exact ⟨x,ld hx,(sym _ _).mp (mem_inter.mp hx).2⟩
  have triple (p : 0 < ∑ j ∈ I, t j) : ∃ x ∈ D, (F (f x)).card = 3 := by
    by_contra! no
    have z : ∑ j ∈ I, t j = 0 := by
      apply sum_eq_zero
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      simp [t,no x hx]
    omega
  have fs (x) (hx : x ∈ D) (q) (hq : q ∈ f x) : F (f x) ⊆ linksTo n R q := by
    intro y hy
    obtain ⟨dy,eq⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨dr dy,(sym _ _).mpr (mem_inter.mp (show q ∈ f y by rwa [eq])).2⟩
  change edges n R R + 2*I.card ≤ if (f v).card = 0 then 16 else 12
  split
  next blank =>
    have := card_le_card ld
    by_contra! hi
    obtain ⟨x,hx,sz⟩ := triple (by omega)
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (f x).card by rw [show (f x).card = 2 from two _ hx]; decide)
    have mq := (mem_inter.mp hq).1
    have ne : v ≠ q := by rintro rfl; exact disjoint_left.mp dj hv mq
    have miss : q ∉ n v := by
      intro l
      have m : q ∈ f v := mem_inter.mpr ⟨mq,l⟩
      rw [card_eq_zero.mp blank] at m; contradiction
    have eq : D = L := (eq_of_subset_of_card_le ld (by omega)).symm
    have b := le_trans (card_le_card (show F (f x) ⊆ S ∩ (n v ∩ n q) from by
      intro y hy
      obtain ⟨ry,ly⟩ := mem_inter.mp (fs x hx q hq hy)
      have dy := (mem_filter.mp hy).1
      rw [eq] at dy
      exact mem_inter.mpr ⟨rs ry,mem_inter.mpr ⟨(mem_inter.mp dy).2,ly⟩⟩)) (thin v (rs hv) q (qs mq) ne miss)
    omega
  next pos =>
    obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
    have mq := (mem_inter.mp hq).1
    have use : ∀ y ∈ L, q ∈ f y := by
      intro y hy
      exact dist y (dr (ld hy)) (two _ (ld hy)) v hv ((sym _ _).mp (mem_inter.mp hy).2) hq
    have vn : v ∉ L := fun l => irr _ (mem_inter.mp l).2
    have b := cap q mq
    have sub : insert v L ⊆ linksTo n R q := by
      apply insert_subset_iff.mpr
      exact ⟨mem_inter.mpr ⟨hv,(sym _ _).mpr (mem_inter.mp hq).2⟩,
        fun y hy => mem_inter.mpr ⟨dr (ld hy),(sym _ _).mpr (mem_inter.mp (use y hy)).2⟩⟩
    have c := card_le_card sub
    rw [card_insert_of_notMem vn] at c
    by_contra! hi
    obtain ⟨x,hx,sz⟩ := triple (by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (L ∩ F (f x)).card by
      have := card_le_card (union_subset ld (show F (f x) ⊆ D from filter_subset _ _))
      have := card_union_add_card_inter L (F (f x))
      omega)
    obtain ⟨ly,fy⟩ := mem_inter.mp hy
    have fx : q ∈ f x := (mem_filter.mp fy).2 ▸ use y ly
    have c := card_le_card (insert_subset_iff.mpr ⟨sub (mem_insert_self _ _),fs x hx q fx⟩ :
      insert v (F (f x)) ⊆ linksTo n R q)
    rw [card_insert_of_notMem (show v ∉ F (f x) from fun h => notMem_erase _ _ (mem_filter.mp h).1)] at c
    omega

variable {C : Cds} {m : P → P}
theorem noFour72 (h : Full C m) {u : C} {A Q R : Finset C} (ca : Clique nb A)
    (cq : Clique nb (insert u Q)) (sub : Q ⊆ nb u) (ra : R ⊆ nb u) (dj : Disjoint R Q)
    (qc : Q.card = 6) (rc : R.card = 5)
    (rest : ∀ v ∈ nb u, v ∉ A → v ∉ Q → v ∈ R)
    {r : ℕ} (least : ∀ a ∈ Q, r ≤ (left m (insert u Q) a).card) (low : r ≤ 2)
    (cap : ∀ q ∈ Q, (linksTo nb R q).card ≤ 3)
    (lim : ∀ x ∈ R, (linksTo nb Q x).card ≤ 2)
    (w : edges nb R R + 2 * (edges nb R Q + r) = 32) :
    (R.filter (fun v => (linksTo nb Q v).card = 2)).card ≤ 3 := by
  by_contra! many
  let f := linksTo nb Q
  obtain ⟨v,hv,two⟩ : ∃ v ∈ R, ∀ x ∈ R.erase v, (linksTo nb Q x).card = 2 := by
    by_cases all : ∀ x ∈ R, (linksTo nb Q x).card = 2
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < R.card by omega)
      exact ⟨v,hv,fun x hx => all x (mem_of_mem_erase hx)⟩
    push Not at all
    obtain ⟨v,hv,ne⟩ := all
    refine ⟨v,hv,?_⟩
    have incl : R.filter (fun v => (linksTo nb Q v).card = 2) ⊆ R.erase v := by
      intro x hx
      obtain ⟨rx,tx⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,rx⟩
    have eq := eq_of_subset_of_card_le incl (by rw [card_erase_of_mem hv,rc]; omega)
    exact fun x hx => (mem_filter.mp (eq.ge hx)).2
  let D := R.erase v
  let I := D.image f
  have thin := thinNext (thinN h) nsym (nir h) (mem_univ u)
  rw [linksTo,univ_inter] at thin
  have cl : Clique nb Q := fun x hx y hy => cq x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
  obtain ⟨k,b,c⟩ := fourFibers nsym (nir h) thin sub ra dj cl cap hv rc two
  change 2 ≤ I.card at k
  change edges nb R R + 2*I.card ≤ (if (f v).card = 0 then 16 else 12) at b
  have cnt : edges nb R Q = (f v).card + 8 := by
    unfold edges
    rw [←add_sum_erase _ _ hv,sum_congr rfl two,sum_const,smul_eq_mul,card_erase_of_mem hv,rc]
  have l : (f v).card ≤ 2 := lim v hv
  have eqs : I.card = 2 ∧ r = 2 ∧ ((f v).card = 0 ∨ (f v).card = 2) ∧ 8 ≤ edges nb R R := by
    split at b <;> omega
  let U := Q \ I.biUnion id
  have us : U ⊆ Q := sdiff_subset
  have ub : 2 ≤ U.card := by
    have l (j) (hj : j ∈ I) : (id j).card = 2 := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact two x hx
    have le := card_biUnion_le (s := I) (t := id)
    rw [sum_congr rfl l,sum_const,smul_eq_mul,eqs.1] at le
    have t : Q.card ≤ U.card + (I.biUnion id).card := by
      apply le_trans _ (card_union_le U (I.biUnion id))
      exact card_le_card (by intro y hy; simp [U,hy])
    omega
  have out : u ∉ Q := fun hu => nir h u (sub hu)
  have sc : (insert u Q).card = 7 := by rw [card_insert_of_notMem out,qc]
  have vn : v ∉ insert u Q := by
    intro a
    rcases mem_insert.mp a with rfl|h'
    · exact nir h _ (ra hv)
    exact disjoint_left.mp dj hv h'
  let N := if (f v).card = 0 then ({v} : Finset C) else ∅
  have ns : Disjoint N (insert u Q) := by unfold N; split <;> simp [vn]
  have bound : N.card * 8 + edges nb N (insert u Q) ≤ N.card * 7 + 2 := by
    unfold N
    split
    next blank =>
      have e : linksTo nb (insert u Q) v ⊆ {u} := by
        intro y hy
        obtain ⟨m,l⟩ := mem_inter.mp hy
        rcases mem_insert.mp m with rfl|q
        · simp
        have := (show y ∈ f v from mem_inter.mpr ⟨q,l⟩)
        rw [card_eq_zero.mp blank] at this
        contradiction
      have := card_le_card e
      simp only [edges,card_singleton,sum_singleton] at *
      omega
    simp [edges]
  have a := charge h cq ca (mem_insert_self _ _) (us.trans (subset_insert _ _))
    (fun a ha => least a (us ha)) ns
  have rule (x) (hx : x ∈ nb u) (sx : x ∉ insert u Q) (ax : x ∉ A) (nx : x ∉ N) :
      3 ≤ (linksTo nb (insert u Q) x).card ∧ Disjoint U (nb x) := by
    have rx := rest x hx ax (fun q => sx (mem_insert_of_mem q))
    have p : (f x).card = 2 ∧ f x ∈ I := by
      by_cases ne : x = v
      · subst x
        have fv := eqs.2.2.1.resolve_left (fun e => nx (by simp [N,e]))
        obtain ⟨y,dy,vy⟩ := c eqs.2.2.2
        have incl := tailDouble nsym thin sub ra dj cl y (mem_of_mem_erase dy) (two _ dy) v hv vy
        have eq : f v = f y := eq_of_subset_of_card_le incl (by rw [two y dy]; exact fv.ge)
        exact ⟨fv,eq.symm ▸ mem_image_of_mem f dy⟩
      have dx := mem_erase.mpr ⟨ne,rx⟩
      exact ⟨two _ dx,mem_image_of_mem f dx⟩
    have incl : insert u (f x) ⊆ linksTo nb (insert u Q) x := insert_subset_iff.mpr
      ⟨mem_inter.mpr ⟨mem_insert_self _ _,(nsym _ _).mp hx⟩,
       inter_subset_inter (subset_insert _ _) (Subset.refl _)⟩
    have le := card_le_card incl
    rw [card_insert_of_notMem (show u ∉ f x from fun q => out (mem_inter.mp q).1),p.1] at le
    refine ⟨le,disjoint_left.mpr ?_⟩
    intro y hy ly
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨f x,p.2,mem_inter.mpr ⟨us hy,ly⟩⟩)
  specialize a rule
  rw [sc,eqs.2.1] at a
  omega
end Packing72.Wedge
#print axioms Packing72.Wedge.noFour72

end

section
-- Sparse72


namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

lemma tailClique (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) {S Q R : Finset E}
    (thin : Thin n S 2) (qs : Q ⊆ S) (rs : R ⊆ S) (dj : Disjoint R Q)
    (cl : Clique n Q) (cap : ∀ q ∈ Q, (linksTo n R q).card ≤ 3)
    (lim : ∀ x ∈ R, (linksTo n Q x).card ≤ 2)
    {T : Finset E} (tr : T ⊆ R) (ct : Clique n T) (sz : 4 ≤ T.card) :
    edges n T Q ≤ T.card := by
  by_cases h : ∀ x ∈ T, (linksTo n Q x).card ≤ 1
  · simpa using tailUpper h
  push Not at h
  obtain ⟨x,hx,d⟩ := h
  have two : (linksTo n Q x).card = 2 := by have := lim x (tr hx); omega
  have sub (y : E) (hy : y ∈ T) : linksTo n Q y ⊆ linksTo n Q x := by
    by_cases e : x = y
    · subst y; exact Subset.refl _
    exact tailDouble sym thin qs rs dj cl x (tr hx) two y (tr hy) (ct x hx y hy e)
  have bound (q : E) (hq : q ∈ linksTo n Q x) : (linksTo n T q).card ≤ 2 := by
    have mq := (mem_inter.mp hq).1
    obtain ⟨v,hv,no⟩ : ∃ v ∈ T, v ∉ n q := by
      by_contra! all
      have a := card_le_card (show T ⊆ linksTo n R q from fun y hy => mem_inter.mpr ⟨tr hy,all y hy⟩)
      have := cap q mq
      omega
    have ne : q ≠ v := by rintro rfl; exact disjoint_left.mp dj (tr hv) mq
    refine le_trans (card_le_card ?_) (thin q (qs mq) v (rs (tr hv)) ne no)
    intro y hy
    obtain ⟨ty,ay⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨rs (tr ty),mem_inter.mpr ⟨ay,ct v hv y ty (by rintro rfl; contradiction)⟩⟩
  have eq : edges n T Q = edges n T (linksTo n Q x) := by
    apply sum_congr rfl
    intro y hy
    exact congrArg card (Subset.antisymm (fun _ h => mem_inter.mpr ⟨sub y hy h,(mem_inter.mp h).2⟩)
      (inter_subset_inter inter_subset_left (Subset.refl _)))
  rw [eq,tailSwap sym]
  have a := tailUpper bound
  rw [two] at a
  omega

theorem tailSparse (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    {S Q R : Finset E} {r : ℕ} (thin : Thin n S 2) (qs : Q ⊆ S) (rs : R ⊆ S)
    (dj : Disjoint R Q) (cl : Clique n Q) (rc : R.card = 5)
    (cap : ∀ q ∈ Q, (linksTo n R q).card ≤ 3)
    (lim : ∀ x ∈ R, (linksTo n Q x).card ≤ 2)
    (z : 6 + r ≤ edges n R Q) (w : edges n R R + 2 * (edges n R Q + r) = 32) :
    edges n R R ≤ 14 ∧ 8 ≤ edges n R Q := by
  suffices a : edges n R R ≤ 14 by omega
  by_contra! hi
  have low : ∃ x ∈ R, (linksTo n R x).card ≤ 2 := by
    by_contra! big
    have c : Clique n R := by
      intro x hx y hy ne
      by_contra no
      have th : Thin n R 2 := fun a ha b hb e l =>
        (card_le_card (inter_subset_inter rs (Subset.refl _))).trans (thin a (rs ha) b (rs hb) e l)
      have := degPair sym irr th hx hy ne no
      have := big x hx; have := big y hy
      omega
    have := tailClique sym thin qs rs dj cl cap lim (Subset.refl R) c (by omega)
    omega
  obtain ⟨x,hx,l⟩ := low
  let T := R.erase x
  have tr : T ⊆ R := erase_subset _ _
  have sz : T.card = 4 := by simp [T,card_erase_of_mem hx,rc]
  have e := eraseE sym irr hx
  obtain ⟨k,hk⟩ := evenEdges sym irr R
  have big : 12 ≤ edges n T T := by unfold T; omega
  have ct : Clique n T := by
    intro y hy v hv ne
    by_contra no
    have d : linksTo n T y ⊆ (T.erase y).erase v := by
      intro u hu
      obtain ⟨tu,au⟩ := mem_inter.mp hu
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; exact irr _ au,tu⟩⟩
    have b := card_le_card d
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hv⟩),card_erase_of_mem hy,sz] at b
    have a := maxE irr (T.erase y)
    rw [card_erase_of_mem hy,sz] at a
    have := eraseE sym irr hy
    omega
  have a := tailClique sym thin qs rs dj cl cap lim tr ct (by omega)
  have b : edges n R Q = (linksTo n Q x).card + edges n T Q := (add_sum_erase _ _ hx).symm
  have := lim x hx
  have u := maxE irr T
  rw [sz] at u
  change edges n R R = edges n T T + _ at e
  omega
end Packing72.Wedge
#print axioms Packing72.Wedge.tailSparse

end

section
-- Few72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}
set_option maxHeartbeats 900000

theorem tailFew (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    {S Q R : Finset E} {r : ℕ} (thin : Thin n S 2) (qs : Q ⊆ S) (rs : R ⊆ S)
    (dj : Disjoint R Q) (cl : Clique n Q) (rc : R.card = 5)
    (cap : ∀ q ∈ Q, (linksTo n R q).card ≤ 3)
    (lim : ∀ x ∈ R, (linksTo n Q x).card ≤ 2)
    (z : 6 + r ≤ edges n R Q) (w : edges n R R + 2 * (edges n R Q + r) = 32)
    (few : (R.filter (fun v => (linksTo n Q v).card = 2)).card ≤ 3) : False := by
  let D := R.filter (fun v => (linksTo n Q v).card = 2)
  change D.card ≤ 3 at few
  have dr : D ⊆ R := filter_subset _ _
  have sd := card_sdiff_add_card_eq_card dr
  have low (x : E) (hx : x ∈ R \ D) : (linksTo n Q x).card ≤ 1 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    have ne : (linksTo n Q x).card ≠ 2 := fun h => b (mem_filter.mpr ⟨a,h⟩)
    have := lim x a; omega
  have l := tailUpper low
  have t := tailUpper (A := D) (fun x hx => lim x (dr hx))
  have e : edges n (R \ D) Q + edges n D Q = edges n R Q := sum_sdiff dr
  have sp := tailSparse sym irr thin qs rs dj cl rc cap lim z w
  have dc : D.card = 3 := by omega
  have sc : (R \ D).card = 2 := by omega
  have big : 12 ≤ edges n R R := by omega
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp sc
  have hx : x ∈ R \ D := by rw [eq]; simp
  have hy : y ∈ R \ D := by rw [eq]; simp
  obtain ⟨xr,xd⟩ := mem_sdiff.mp hx
  obtain ⟨yr,yd⟩ := mem_sdiff.mp hy
  have pair (B : Finset E) : edges n (R \ D) B = (linksTo n B x).card + (linksTo n B y).card := by
    simp [edges,eq,ne]
  rw [pair] at e
  have lx := low x hx; have ly := low y hy
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (linksTo n Q x).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (linksTo n Q y).card by omega)
  obtain ⟨aq,ax⟩ := mem_inter.mp ha
  obtain ⟨bq,by'⟩ := mem_inter.mp hb
  have dbl (v : E) (hv : v ∈ D) := tailDouble sym thin qs rs dj cl v (dr hv) (mem_filter.mp hv).2
  have bound (v q : E) (vr : v ∈ R) (vd : v ∉ D) (qh : q ∈ linksTo n Q v) :
      (linksTo n D v).card ≤ 2 := by
    have sub : insert v (linksTo n D v) ⊆ linksTo n R q := by
      refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨vr,(sym _ _).mp (mem_inter.mp qh).2⟩,?_⟩
      intro u hu
      obtain ⟨ud,uv⟩ := mem_inter.mp hu
      exact mem_inter.mpr ⟨dr ud,(sym _ _).mp (mem_inter.mp (dbl u ud v vr ((sym _ _).mp uv) qh)).2⟩
    have c := (card_le_card sub).trans (cap q (mem_inter.mp qh).1)
    rw [card_insert_of_notMem (show v ∉ linksTo n D v from fun h => vd (mem_inter.mp h).1)] at c
    omega
  have bx := bound x a xr xd ha
  have byy := bound y b yr yd hb
  have se := splitEdges sym dr
  rw [pair D] at se
  have sm := maxE irr (R \ D)
  rw [sc] at sm
  have dm := maxE irr D
  rw [dc] at dm
  have small : edges n D D ≤ 2 := by
    by_contra! large
    obtain ⟨k,hk⟩ := evenEdges sym irr D
    obtain ⟨v,hv,deg⟩ : ∃ v ∈ D, 2 ≤ (linksTo n D v).card := by
      by_contra! no
      have c := tailUpper (d := 1) (fun v hv => Nat.le_of_lt_succ (no v hv))
      omega
    have sub : linksTo n D v ⊆ D.erase v := by
      intro u hu
      obtain ⟨ud,uv⟩ := mem_inter.mp hu
      exact mem_erase.mpr ⟨by rintro rfl; exact irr _ uv,ud⟩
    have full := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hv,dc]; omega)
    have same (u : E) (hu : u ∈ D) : linksTo n Q u = linksTo n Q v := by
      by_cases p : u = v
      · rw [p]
      have uv := (mem_inter.mp (show u ∈ linksTo n D v by rw [full]; exact mem_erase.mpr ⟨p,hu⟩)).2
      exact Subset.antisymm (dbl v hv u (dr hu) uv) (dbl u hu v (dr hv) ((sym _ _).mp uv))
    have zero (s q : E) (sr : s ∈ R) (sn : s ∉ D) (qh : q ∈ linksTo n Q s) :
        (linksTo n D s).card = 0 := by
      by_contra! pos
      obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨ud,us⟩ := mem_inter.mp hu
      have qu := dbl u ud s sr ((sym _ _).mp us) qh
      have sub : insert s D ⊆ linksTo n R q := by
        refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨sr,(sym _ _).mp (mem_inter.mp qh).2⟩,?_⟩
        intro j hj
        have qj : q ∈ linksTo n Q j := by rw [same j hj,←same u ud]; exact qu
        exact mem_inter.mpr ⟨dr hj,(sym _ _).mp (mem_inter.mp qj).2⟩
      have c := (card_le_card sub).trans (cap q (mem_inter.mp qh).1)
      rw [card_insert_of_notMem sn,dc] at c
      omega
    have := zero x a xr xd ha; have := zero y b yr yd hb
    omega
  have xy : y ∈ n x := by
    by_contra no
    have ny : x ∉ n y := fun h => no ((sym _ _).mpr h)
    have null : edges n (R \ D) (R \ D) = 0 := by
      rw [pair,eq]
      simp [linksTo,insert_inter_of_notMem,irr,no,ny,singleton_inter_of_notMem]
    omega
  by_cases ay : a ∈ n y
  · have sub : insert x (insert y (linksTo n D x)) ⊆ linksTo n R a := by
      refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨xr,(sym _ _).mp ax⟩,?_⟩
      refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨yr,(sym _ _).mp ay⟩,?_⟩
      intro u hu
      obtain ⟨ud,ux⟩ := mem_inter.mp hu
      exact mem_inter.mpr ⟨dr ud,(sym _ _).mp (mem_inter.mp (dbl u ud x xr ((sym _ _).mp ux) ha)).2⟩
    have c := (card_le_card sub).trans (cap a aq)
    have nx : x ∉ linksTo n D x := fun h => xd (mem_inter.mp h).1
    have ny : y ∉ linksTo n D x := fun h => yd (mem_inter.mp h).1
    rw [card_insert_of_notMem (by simp [ne,nx]),card_insert_of_notMem ny] at c
    omega
  obtain ⟨u,ux,uy⟩ : ∃ u ∈ linksTo n D x, u ∈ linksTo n D y := by
    by_contra! dis
    have c := card_le_card (show linksTo n D x ∪ linksTo n D y ⊆ D from union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (disjoint_left.mpr dis)] at c
    omega
  obtain ⟨ud,un⟩ := mem_inter.mp ux
  have ur := dr ud
  have ua := (sym _ _).mp (mem_inter.mp (dbl u ud x xr ((sym _ _).mp un) ha)).2
  have ab : a ≠ b := by rintro rfl; contradiction
  have sub : insert x (insert b ({u} : Finset E)) ⊆ S ∩ (n y ∩ n a) := by
    refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨rs xr,mem_inter.mpr ⟨(sym _ _).mp xy,(sym _ _).mp ax⟩⟩,?_⟩
    refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨qs bq,mem_inter.mpr ⟨by',cl a aq b bq ab⟩⟩,?_⟩
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨rs ur,mem_inter.mpr ⟨(mem_inter.mp uy).2,ua⟩⟩)
  have sep (v q : E) (hv : v ∈ R) (hq : q ∈ Q) : v ≠ q := by
    rintro rfl; exact disjoint_left.mp dj hv hq
  have c := (card_le_card sub).trans (thin y (rs yr) a (qs aq) (sep y a yr aq) ay)
  have xu : x ≠ u := by rintro rfl; contradiction
  simp [sep x b xr bq,xu,(sep u b ur bq).symm] at c
end Packing72.Wedge
#print axioms Packing72.Wedge.tailFew

end

section
-- Eleven72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

lemma denseSixToEight (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ v, v ∉ n v)
    {S : Finset E} (h : Thin n S 1) (lo : 6 ≤ S.card) (hi : S.card ≤ 8)
    (big : 3 * S.card < edges n S S) (extra : S.card = 7 → 24 < edges n S S)
    (more : S.card = 8 → 28 < edges n S S) : ∃ T ⊆ S, T.card = 5 ∧ Clique n T := by
  by_contra no5
  have a : ∃ v ∈ S, 4 ≤ (linksTo n S v).card := by
    by_contra! low
    have t := sum_le_sum (s := S) (fun v hv => Nat.le_of_lt_succ (low v hv))
    rw [sum_const,smul_eq_mul] at t
    unfold edges at big
    omega
  obtain ⟨v,hv,g⟩ := a
  have b := bound sym irr h no5 v hv
  have w : insert v (linksTo n S v) ⊆ S := insert_subset_iff.mpr ⟨hv,inter_subset_left⟩
  have k := card_le_card w
  rw [card_insert_of_notMem (by simp [linksTo,irr])] at k
  have y : (linksTo n S v).card ≤ 7 := by omega
  obtain ⟨p,hp⟩ := evenEdges sym irr S
  interval_cases S.card <;> interval_cases (linksTo n S v).card <;> norm_num at * <;> omega

variable {C : Cds} {m : P → P}

theorem elevenTight (h : Full C m) {u : C} {S : Finset C} (sub : S ⊆ nb u)
    (thin : Thin nb S 2) (sz : S.card = 11) (e : 58 ≤ edges nb S S)
    (no : ¬ ∃ Q ⊆ S, Q.card = 6 ∧ Clique nb Q) :
    edges nb S S = 58 ∧ (∀ v ∈ S, (linksTo nb S v).card ≤ 6) ∧
    3 ≤ (S.filter fun v => (linksTo nb S v).card = 6).card := by
  have tight (v : C) (hv : v ∈ S) (l : 6 ≤ (linksTo nb S v).card) :
      edges nb S S = 58 ∧ (linksTo nb S v).card = 6 := by
    have uv : u ≠ v := by rintro rfl; exact nir h _ (sub hv)
    have p := common h u v uv
    rw [ite_eq_left (sub hv)] at p
    have b : (linksTo nb S v).card ≤ 8 := by
      exact (card_le_card (inter_subset_inter sub (Subset.refl (nb v)))).trans
        (show (H nb (u,v)).card ≤ 8 by omega)
    have t := highNeighbors nsym (nir h) thin hv
    dsimp only at t
    rw [sz] at t
    by_contra fail
    apply no
    apply extend nsym (nir h) hv
    apply denseSixToEight nsym (nir h) (thinNext thin nsym (nir h) hv) l b <;>
      interval_cases (linksTo nb S v).card <;> norm_num at t ⊢ <;> omega
  have cap (v : C) (hv : v ∈ S) : (linksTo nb S v).card ≤ 6 := by
    by_contra! high
    have := tight v hv (by omega)
    omega
  let A := S.filter fun v => (linksTo nb S v).card = 6
  have asub : A ⊆ S := filter_subset _ _
  have low (v : C) (hv : v ∈ S \ A) : (linksTo nb S v).card ≤ 5 := by
    obtain ⟨sv,nv⟩ := mem_sdiff.mp hv
    have := cap v sv
    simp [A,sv] at nv
    omega
  have a := sum_le_sum (s := A) (fun v hv => cap v (asub hv))
  have b := sum_le_sum low
  rw [sum_const,smul_eq_mul] at a
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset asub,sz] at b
  unfold edges at e
  rw [←sum_sdiff asub] at e
  have num : 3 ≤ A.card := by omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨sv,eq⟩ := mem_filter.mp hv
  exact ⟨(tight v sv eq.ge).1,cap,num⟩

end Packing72.Wedge
#print axioms Packing72.Wedge.elevenTight

end

section
-- Local72

namespace Sign72
open Finset
variable {E : Type} [DecidableEq E]
structure Reg (n : E → Finset E) : Prop where
  loop : ∀ a, a ∉ n a
  sym : ∀ {a b}, a ∈ n b → b ∈ n a
  deg : ∀ a, (n a).card = 16
  adj : ∀ {a b}, a ∈ n b → (n a ∩ n b).card = 8
  sep : ∀ {a b}, a ≠ b → a ∉ n b → (n a ∩ n b).card = 4

variable {n : E → Finset E}
def anti (n : E → Finset E) (x a : E) := n x \ insert a (n a)
namespace Reg
variable (h : Reg n)
include h
lemma antisz {a x : E} (ha : a ∈ n x) : (anti n x a).card = 7 := by
  have eq : n x ∩ insert a (n a) = insert a (n a ∩ n x) := by
    ext; simp; grind
  have t := card_sdiff_add_card_inter (n x) (insert a (n a))
  rw [eq, card_insert_of_notMem (by simp [h.loop]), h.adj ha, h.deg] at t
  unfold anti; omega

lemma small {a b x : E} (ha : a ∈ n x) (hb : b ∈ n x) (hab : a ≠ b) (hn : a ∉ n b) :
    ((n a ∩ n x) ∩ (n b ∩ n x)).card ≤ 3 := by
  have t : insert x ((n a ∩ n x) ∩ (n b ∩ n x)) ⊆ n a ∩ n b := by
    have := h.sym ha; have := h.sym hb
    intro y; simp; grind
  have s := card_le_card t
  rw [card_insert_of_notMem (by simp [h.loop]), h.sep hab hn] at s
  omega

lemma claw {a b c x : E} (ha : a ∈ n x) (hb : b ∈ n x) (hc : c ∈ n x)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : a ∉ n b) (q : a ∉ n c) (r : b ∉ n c) : False := by
  let A := n a ∩ n x
  let B := n b ∩ n x
  let C := n c ∩ n x
  have s : insert a (insert b (insert c ((A ∪ B) ∪ C))) ⊆ n x := by
    intro z; simp [A,B,C]; grind
  have u := card_le_card s
  have p' : b ∉ n a := fun e => p (h.sym e)
  have q' : c ∉ n a := fun e => q (h.sym e)
  have r' : c ∉ n b := fun e => r (h.sym e)
  rw [card_insert_of_notMem (by simp [A,B,C,ab,ac,h.loop,p,q]),
      card_insert_of_notMem (by simp [A,B,C,bc,h.loop,p',r]),
      card_insert_of_notMem (by simp [A,B,C,h.loop,q',r']), h.deg] at u
  have v : ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
    rw [union_inter_distrib_right]; apply card_union_le
  have := card_union_add_card_inter A B
  have := card_union_add_card_inter (A ∪ B) C
  have := h.small ha hb ab p
  have := h.small ha hc ac q
  have := h.small hb hc bc r
  have := h.adj ha; have := h.adj hb; have := h.adj hc
  unfold A B C at *; omega

lemma ov {x a b : E} (ha : a ∈ n x) (hb : b ∈ n x)
    (p : (anti n x a ∩ anti n x b).Nonempty) : b = a ∨ b ∈ n a := by
  obtain ⟨z,hz⟩ := p
  simp [anti] at hz
  by_contra! hn
  exact h.claw hz.1.1 hb ha hz.2.2.1 hz.1.2.1 hn.1 hz.2.2.2 hz.1.2.2 hn.2
omit h in
lemma memanti {a b x : E} : b ∈ anti n x a ↔ b ∈ n x ∧ b ≠ a ∧ b ∉ n a := by simp [anti]
lemma flip {a b x : E} (ha : a ∈ n x) (hb : b ∈ anti n x a) : a ∈ anti n x b := by
  rw [memanti] at *
  exact ⟨ha, hb.2.1.symm, fun e => hb.2.2 (h.sym e)⟩

lemma side {x a : E} (ha : a ∈ n x) :
    ∃ S : Finset E, S ⊆ n x ∧ S.card = 8 ∧ a ∈ S ∧
      ∀ u ∈ S, ∀ v ∈ S, v = u ∨ v ∈ n u := by
  let S := (anti n x a).biUnion (anti n x)
  have prop {u} (hu : u ∈ S) : u ∈ n x ∧ (anti n x u ∩ anti n x a).Nonempty := by
    obtain ⟨b,hb,hub⟩ := mem_biUnion.mp hu
    exact ⟨(memanti.mp hub).1,b,mem_inter.mpr ⟨h.flip (memanti.mp hb).1 hub,hb⟩⟩
  have inc : S ⊆ n x := fun _ e => (prop e).1
  have ind : ∀ u ∈ S, ∀ v ∈ S, v = u ∨ v ∈ n u := by
    intro u hu v hv
    obtain ⟨hux,pu⟩ := prop hu
    obtain ⟨hvx,pv⟩ := prop hv
    apply h.ov hux hvx
    let U := anti n x u
    let V := anti n x v
    let A := anti n x a
    have bound {w} (hw : w ∈ n x) (p : (anti n x w ∩ A).Nonempty) :
        (anti n x w ∩ A).card ≥ 5 := by
      obtain ⟨b,hb⟩ := p
      obtain ⟨bw,ba⟩ := mem_inter.mp hb
      have bx := (memanti.mp bw).1
      have t : anti n x w ∪ A ⊆ insert b (n b ∩ n x) := by
        intro z hz
        have g {j} (bj : b ∈ anti n x j) (zj : z ∈ anti n x j) (jx : j ∈ n x) :
            z ∈ insert b (n b ∩ n x) := by
          have zx := (memanti.mp zj).1
          rcases h.ov bx zx ⟨j, mem_inter.mpr ⟨h.flip jx bj,h.flip jx zj⟩⟩ with e|e
          · simp [e]
          · exact mem_insert_of_mem (mem_inter.mpr ⟨e,zx⟩)
        exact (mem_union.mp hz).elim (fun e => g bw e hw) (fun e => g ba e ha)
      have d := card_le_card t
      rw [card_insert_of_notMem (by simp [h.loop]),h.adj bx] at d
      have e := card_union_add_card_inter (anti n x w) A
      rw [h.antisz hw,show A.card = 7 from h.antisz ha] at e
      omega
    have := bound hux pu
    have := bound hvx pv
    have r : U ∩ A ∪ (V ∩ A) ⊆ A := by intro z; simp; grind
    have := card_le_card r
    have := card_union_add_card_inter (U ∩ A) (V ∩ A)
    have t : (U ∩ A) ∩ (V ∩ A) ⊆ U ∩ V := by intro z; simp; grind
    have := card_le_card t
    have := h.antisz ha
    rw [← card_pos]; unfold A U V at *; omega
  obtain ⟨b,hb⟩ := card_pos.mp (show (anti n x a).card > 0 by rw [h.antisz ha]; decide)
  have aS : a ∈ S := mem_biUnion.mpr ⟨b,hb,h.flip ha hb⟩
  refine ⟨S, inc, ?_, aS, ind⟩
  have lower : anti n x b ⊆ S := fun z hz => mem_biUnion.mpr ⟨b,hb,hz⟩
  have l := card_le_card lower
  rw [h.antisz (memanti.mp hb).1] at l
  have disj {u} (hu : u ∈ S) : anti n x u ⊆ n x \ S := by
    intro v hv
    obtain ⟨vx,ne,nv⟩ := memanti.mp hv
    exact mem_sdiff.mpr ⟨vx,fun e => nv ((ind u hu v e).resolve_left ne)⟩
  have k := card_le_card (disj aS)
  rw [card_sdiff_of_subset inc,h.antisz ha,h.deg] at k
  have lo : 8 ≤ S.card := by
    by_contra! hn
    have sat {u} (hu : u ∈ S) : anti n x u = anti n x a := by
      apply eq_of_subset_of_card_le _ (by rw [h.antisz ha,h.antisz (inc hu)])
      intro v hv
      by_contra e
      have w : anti n x a ⊆ anti n x u := by
        intro z hz
        have sub : anti n x z ⊆ S := fun t ht => mem_biUnion.mpr ⟨z,hz,ht⟩
        have zx := (memanti.mp hz).1
        have eq := eq_of_subset_of_card_le sub (by rw [h.antisz zx];omega)
        exact h.flip zx (eq.symm ▸ hu : u ∈ anti n x z)
      have eq := eq_of_subset_of_card_le w (by rw [h.antisz ha,h.antisz (inc hu)])
      exact e (eq.symm ▸ hv)
    have sub : S ∪ anti n x a ⊆ n x := union_subset inc (fun _ e => (memanti.mp e).1)
    have w := card_union_le S (anti n x a)
    rw [h.antisz ha] at w
    obtain ⟨z,hz⟩ := card_pos.mp (show (n x \ (S ∪ anti n x a)).card > 0 by
      rw [card_sdiff_of_subset sub,h.deg];omega)
    obtain ⟨zx,zout⟩ := mem_sdiff.mp hz
    have r : anti n x z ⊆ n x \ (S ∪ anti n x a) := by
      intro t ht
      refine mem_sdiff.mpr ⟨(memanti.mp ht).1,fun e => zout ?_⟩
      have zt := h.flip zx ht
      rcases mem_union.mp e with f|f
      · rw [sat f] at zt; exact mem_union_right S zt
      · exact mem_union_left _ (show z ∈ S from mem_biUnion.mpr ⟨t,f,zt⟩)
    have bad := card_le_card r
    have eq := card_union_of_disjoint (show Disjoint S (anti n x a) from
      disjoint_left.mpr fun t ht e => (mem_sdiff.mp (disj aS e)).2 ht)
    rw [h.antisz zx,card_sdiff_of_subset sub,h.deg,eq,h.antisz ha] at bad
    omega
  by_contra hn
  have sub : S ⊆ anti n x b := by
    intro u hu
    have eq := eq_of_subset_of_card_le (disj hu) (by
      rw [card_sdiff_of_subset inc,h.deg,h.antisz (inc hu)];omega)
    apply h.flip (inc hu)
    rw [eq]; exact disj aS hb
  have bad := card_le_card sub
  rw [h.antisz (memanti.mp hb).1] at bad
  omega
end Reg
#print axioms Reg.side
end Sign72

end

section
-- Sign72

namespace Sign72
open Finset
variable {E : Type} [DecidableEq E]

def sg (n : ℕ) : ℤ := if n % 4 < 2 then 1 else -1

def totals : ℕ → ℤ × ℤ
| 0 => (1,1)
| n+1 => (fun p : ℤ × ℤ => (p.1 + p.2, p.2 - p.1)) (totals n)

theorem eval (s : Finset E) :
    ((∑ y ∈ s.powerset, sg y.card), (∑ y ∈ s.powerset, sg (y.card+1))) = totals s.card := by
  induction s using Finset.induction_on with
  | empty => simp [totals, sg]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, sum_powerset_insert ha, card_insert_of_notMem ha, totals, ← ih]
    simp only
    congr 1
    · congr 1
      exact sum_congr rfl fun y hy => by rw [card_insert_of_notMem (fun h => ha (mem_powerset.mp hy h))]
    · rw [sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun y hy => by
        rw [card_insert_of_notMem (fun h => ha (mem_powerset.mp hy h))]
        unfold sg
        split_ifs <;> omega

theorem size (a b : Finset E) :
    (symmDiff a b).card + 2*(a ∩ b).card = a.card + b.card := by
  have h : symmDiff a b = (a ∪ b) \ (a ∩ b) := by
    ext; simp [mem_symmDiff]; tauto
  rw [h]
  have h' := card_sdiff_add_card_eq_card (show a ∩ b ⊆ a ∪ b from
    fun _ hx => mem_union_left _ (mem_inter.mp hx).1)
  have := card_union_add_card_inter a b
  omega

variable {I : Type}

theorem witness (u : Finset E) (c : I → Finset E) (hu : u.card = 45)
    (hc : ∀ i, c i ⊆ u) (ht : ∀ i, (c i).card = 10)
    (hp : ∀ i j, (c i ∩ c j).card % 2 = 0) :
    ∃ y ⊆ u, y.card % 4 ≥ 2 ∧ ∀ i, (y ∩ c i).card % 2 = 1 := by
  classical
  let bad (y : Finset E) : Set I := {i | (y ∩ c i).card % 2 = 0}
  let p (y : Finset E) := (bad y).Nonempty
  let s := u.powerset.filter p
  let pick (t : Set I) (h : t.Nonempty) := Classical.choose h
  let ix (y : Finset E) (h : y ∈ s) := pick (bad y) (mem_filter.mp h).2
  let g (y : Finset E) (h : y ∈ s) := symmDiff y (c (ix y h))
  have stable (y : Finset E) (h : y ∈ s) : bad (g y h) = bad y := by
    ext j
    change (symmDiff y (c (ix y h)) ∩ c j).card % 2 = 0 ↔ _
    change _ ↔ (y ∩ c j).card % 2 = 0
    have e : symmDiff y (c (ix y h)) ∩ c j = symmDiff (y ∩ c j) (c (ix y h) ∩ c j) := by
      ext; simp [mem_symmDiff]; tauto
    rw [e]
    have := size (y ∩ c j) (c (ix y h) ∩ c j)
    have := hp (ix y h) j
    omega
  have stay (y : Finset E) (h : y ∈ s) : g y h ∈ s := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      rcases mem_symmDiff.mp hx with hx|hx
      · exact mem_powerset.mp (mem_filter.mp h).1 hx.1
      · exact hc _ hx.1
    · change (bad (g y h)).Nonempty
      rw [stable y h]; exact (mem_filter.mp h).2
  have flip (y : Finset E) (h : y ∈ s) : sg y.card + sg (g y h).card = 0 := by
    have he : (y ∩ c (ix y h)).card % 2 = 0 :=
      Classical.choose_spec (show (bad y).Nonempty from (mem_filter.mp h).2)
    have := size y (c (ix y h))
    have := ht (ix y h)
    unfold sg g
    split_ifs <;> omega
  have zero : (∑ y ∈ s, sg y.card) = 0 := by
    refine sum_involution g flip ?_ stay ?_
    · intro y h hn eq
      have := flip y h
      rw [eq] at this
      omega
    · intro y h
      have eq : ix (g y h) (stay y h) = ix y h := by
        unfold ix
        congr 1
        exact stable y h
      change symmDiff (g y h) (c (ix (g y h) (stay y h))) = y
      rw [eq]; exact symmDiff_symmDiff_cancel_right _ _
  have neg := congrArg Prod.fst (eval u)
  rw [hu, show totals 45 = (-8388608,0) from by decide] at neg
  simp only at neg
  rw [← sum_filter_add_sum_filter_not u.powerset p, zero] at neg
  by_contra! h
  have nn : 0 ≤ ∑ y ∈ u.powerset.filter (fun y => ¬ p y), sg y.card := by
    apply sum_nonneg
    intro y hy
    obtain ⟨hy, hn⟩ := mem_filter.mp hy
    have hm : y.card % 4 < 2 := by
      by_contra! hm
      obtain ⟨i, hi⟩ := h y (mem_powerset.mp hy) hm
      exact hn ⟨i, show (y ∩ c i).card % 2 = 0 by omega⟩
    simp [sg, hm]
  omega
end Sign72

end

section
-- Gram72

namespace Sign72
open Finset
variable {E I V : Type} [DecidableEq E] [Fintype I]

def through (c : I → Finset E) (a : E) := univ.filter (fun i => a ∈ c i)
def common (c : I → Finset E) (a b : E) :=
  (univ.filter fun i => a ∈ c i ∧ b ∈ c i).card

theorem sum_boole_nat {α : Type} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    (∑ x ∈ s, if p x then 1 else 0) = (s.filter p).card := by
  simp

theorem dot (y : Finset E) (c : I → Finset E) (a : E) :
    ∑ b ∈ y, common c a b = ∑ i ∈ through c a, (y ∩ c i).card := by
  unfold common through
  simp only [← sum_boole_nat, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : a ∈ c i
  · simp [h]
  · simp [h]

theorem squares (y : Finset E) (c : I → Finset E) :
    (∑ a ∈ y, ∑ b ∈ y, common c a b) = ∑ i, (y ∩ c i).card * (y ∩ c i).card := by
  simp only [dot, through, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]

theorem count (y : Finset E) (c : I → Finset E) :
    ∑ i, (y ∩ c i).card = ∑ a ∈ y, (through c a).card := by
  simp only [through, ← sum_boole_nat]
  rw [sum_comm]
  simp

theorem sqmod (n : ℕ) : n*n ≡ (if n % 2 = 1 then 1 else 2*n) [MOD 8] := by
  unfold Nat.ModEq
  rw [Nat.mul_mod n n]
  have : n % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 8 <;> split <;> omega

variable [Fintype E] [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000 in
theorem obstruction (c : I → Finset E) (d : V → Finset E)
    (hu : Fintype.card E = 45) (hi : Fintype.card I = 36) (hv : Fintype.card V = 10)
    (hc : ∀ i, (c i).card = 10) (hp : ∀ i j, (c i ∩ c j).card % 2 = 0)
    (hd : ∀ a, (through d a).card = 2)
    (hj : ∀ v w, v ≠ w → ∃ a, through d a = {v,w})
    (hg : ∀ a b, common c a b + common d a b = 2 + if a = b then 8 else 0) : False := by
  obtain ⟨y, _, _, ho⟩ := witness univ c (by simpa using hu) (fun _ => subset_univ _) hc hp
  have gram (a : E) : (∑ b ∈ y, (common c a b + common d a b)) =
      y.card * 2 + (if a ∈ y then 8 else 0) := by
    simp [hg, sum_add_distrib]
  have allsq : (∑ i, (y ∩ c i).card * (y ∩ c i).card) +
      (∑ v, (y ∩ d v).card * (y ∩ d v).card) = y.card * (y.card * 2 + 8) := by
    rw [← squares, ← squares, ← sum_add_distrib]
    calc
      _ = ∑ _a ∈ y, (y.card * 2 + 8) := by
        refine sum_congr rfl fun a ha => ?_
        rw [← sum_add_distrib, gram, ite_eq_left ha]
      _ = _ := by simp
  have par (v w : V) : (y ∩ d v).card % 2 = (y ∩ d w).card % 2 := by
    by_cases e : v = w
    · rw [e]
    obtain ⟨a, ha⟩ := hj v w e
    have h := gram a
    rw [sum_add_distrib, dot, dot, ha, sum_pair e] at h
    have row : (through c a).card = 8 := by
      have g := hg a a
      have hda := hd a
      simp only [common, and_self, through, ite_true] at g hda ⊢
      omega
    have hm : (∑ i ∈ through c a, (y ∩ c i).card) ≡ ∑ _i ∈ through c a, 1 [MOD 2] :=
      Nat.ModEq.sum fun i _ => ho i
    simp only [sum_const, smul_eq_mul, row, Nat.ModEq] at hm
    split at h <;> omega
  have odd : (∑ i, (y ∩ c i).card * (y ∩ c i).card) ≡ ∑ _i : I, 1 [MOD 8] := by
    refine Nat.ModEq.sum fun i _ => ?_
    simpa [ho i] using sqmod (y ∩ c i).card
  simp only [sum_const, card_univ, hi, smul_eq_mul, Nat.ModEq] at odd
  have rhs : (y.card * (y.card * 2 + 8)) % 8 = (if y.card % 2 = 1 then 2 else 0) := by
    rw [show y.card * (y.card * 2 + 8) = 2*(y.card*y.card) + 8*y.card by ring]
    have hm := sqmod y.card
    unfold Nat.ModEq at hm
    split_ifs at * <;> omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  by_cases e : (y ∩ d v).card % 2 = 1
  · have q : (∑ w, (y ∩ d w).card * (y ∩ d w).card) ≡ ∑ _w : V, 1 [MOD 8] := by
      refine Nat.ModEq.sum fun w _ => ?_
      simpa [par w v, e] using sqmod (y ∩ d w).card
    simp only [sum_const, card_univ, hv, smul_eq_mul, Nat.ModEq] at q
    split at rhs <;> omega
  · have q : (∑ w, (y ∩ d w).card * (y ∩ d w).card) ≡ ∑ w, 2*(y ∩ d w).card [MOD 8] := by
      refine Nat.ModEq.sum fun w _ => ?_
      simpa [par w v, e] using sqmod (y ∩ d w).card
    rw [← mul_sum, count] at q
    simp only [hd, sum_const, smul_eq_mul, Nat.ModEq] at q
    split at rhs <;> omega

#print axioms obstruction
end Sign72

end

section
-- Groups72


namespace Sign72
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}
namespace Reg

def Group (n : E → Finset E) (s : Finset E) := s.card = 9 ∧
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → y ∈ n x

variable (h : Reg n)
include h
lemma cover {x a : E} (ha : a ∈ n x) : ∃ s, Group n s ∧ x ∈ s ∧ a ∈ s := by
  obtain ⟨s,ss,sz,as',p⟩ := h.side ha
  have xo : x ∉ s := fun e => h.loop x (ss e)
  refine ⟨insert x s,⟨by rw [card_insert_of_notMem xo,sz],?_⟩,mem_insert_self ..,
    mem_insert_of_mem as'⟩
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|us
  · exact ss ((mem_insert.mp hv).resolve_left (Ne.symm ne))
  rcases mem_insert.mp hv with rfl|vs
  · exact h.sym (ss us)
  exact (p u us v vs).resolve_left (Ne.symm ne)

lemma out {s : Finset E} (hs : Group n s) {x : E} (hx : x ∉ s) :
    (s ∩ n x).card ≤ 4 := by
  by_cases e : s ⊆ n x
  · obtain ⟨a,ha⟩ := card_pos.mp (show s.card > 0 by rw [hs.1]; decide)
    obtain ⟨b,hb⟩ := card_pos.mp (show (anti n x a).card > 0 by rw [h.antisz (e ha)];decide)
    obtain ⟨bx,ba,bna⟩ := memanti.mp hb
    obtain ⟨t,ts,tc,bt,tp⟩ := h.side bx
    have inter : (s ∩ t).card ≤ 4 := by
      have sub : s ∩ t ⊆ n a ∩ n b := by
        intro z hz
        obtain ⟨zs,zt⟩ := mem_inter.mp hz
        have ne : z ≠ b := by rintro rfl; exact bna (hs.2 a ha z zs ba.symm)
        have zb := (tp b bt z zt).resolve_left ne
        have az : a ≠ z := by rintro rfl; exact bna (h.sym zb)
        exact mem_inter.mpr ⟨hs.2 a ha z zs az,zb⟩
      exact (card_le_card sub).trans (by rw [inter_comm,h.sep ba bna])
    have := card_le_card (union_subset e ts)
    rw [h.deg] at this
    -- every vertex in the intersection sees both cliques
    have w := card_union_add_card_inter s t
    have sc := hs.1
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (s ∩ t).card by omega)
    obtain ⟨zs,zt⟩ := mem_inter.mp hz
    have subz : s ∪ t ⊆ insert z (n z ∩ n x) := by
      intro y hy
      rcases mem_union.mp hy with ys|yt
      · by_cases ez : y = z
        · simp [ez]
        exact mem_insert_of_mem (mem_inter.mpr ⟨hs.2 z zs y ys (Ne.symm ez),e ys⟩)
      rcases tp z zt y yt with ez|yz
      · simp [ez]
      exact mem_insert_of_mem (mem_inter.mpr ⟨yz,ts yt⟩)
    have bad := card_le_card subz
    rw [card_insert_of_notMem (by simp [h.loop]),h.adj (e zs)] at bad
    omega
  obtain ⟨a,ha,ax⟩ := not_subset.mp e
  have sub : s ∩ n x ⊆ n a ∩ n x := by
    intro y hy
    obtain ⟨ys,yx⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨hs.2 a ha y ys (by rintro rfl; contradiction),yx⟩
  exact (card_le_card sub).trans_eq (h.sep (by rintro rfl; contradiction) ax)
lemma uniq {s t : Finset E} (hs : Group n s) (ht : Group n t) {x y : E}
    (xs : x ∈ s) (xt : x ∈ t) (ys : y ∈ s) (yt : y ∈ t) (ne : x ≠ y) : s = t := by
  apply eq_of_subset_of_card_le _ (by rw [hs.1,ht.1])
  intro z zs
  by_contra zt
  have sub : s ∪ t ⊆ insert x (insert y (n x ∩ n y)) := by
    intro a ha
    by_cases e : a = x
    · simp [e]
    by_cases f : a = y
    · simp [f]
    apply mem_insert_of_mem; apply mem_insert_of_mem; apply mem_inter.mpr
    rcases mem_union.mp ha with u|u
    · exact ⟨hs.2 x xs a u (Ne.symm e), hs.2 y ys a u (Ne.symm f)⟩
    · exact ⟨ht.2 x xt a u (Ne.symm e), ht.2 y yt a u (Ne.symm f)⟩
  have ub := card_le_card sub
  rw [card_insert_of_notMem (by simp [h.loop,ne]),card_insert_of_notMem (by simp [h.loop]),
    h.adj (hs.2 y ys x xs ne.symm)] at ub
  have sub' : s ∩ t ⊆ t ∩ n z := by
    intro a ha
    obtain ⟨as',at'⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨at',hs.2 z zs a as' (by rintro rfl; contradiction)⟩
  have := (card_le_card sub').trans (h.out ht zt)
  have w := card_union_add_card_inter s t
  rw [hs.1,ht.1] at w
  omega

variable [Fintype E]
noncomputable section
open scoped Classical
abbrev V (n : E → Finset E) := {s : Finset E // Group n s}
abbrev d (n : E → Finset E) (s : V n) := s.val

lemma off {a b : E} (ne : a ≠ b) : common (d n) a b = if b ∈ n a then 1 else 0 := by
  unfold common
  split_ifs with hb
  · obtain ⟨s,hs,as',bs⟩ := h.cover hb
    apply card_eq_one.mpr
    refine ⟨⟨s,hs⟩,?_⟩
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · exact fun e => Subtype.ext (h.uniq t.property hs e.1 as' e.2 bs ne)
    · rintro rfl; exact ⟨as',bs⟩
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨_,at',bt⟩ := mem_filter.mp ht
    exact hb (t.property.2 a at' b bt ne)

lemma two (a : E) : (through (d n) a).card = 2 := by
  have f (b : E) : common (d n) a b =
      (if a = b then (through (d n) a).card else 0) + (if b ∈ n a then 1 else 0) := by
    by_cases e : a = b
    · subst b; simp [h.loop,common,through]
    rw [h.off e,ite_eq_right e,zero_add]
  have w := dot univ (d n) a
  simp only [f,sum_add_distrib,univ_inter] at w
  have g (t : V n) : (d n t).card = 9 := t.property.1
  simp [g,h.deg] at w
  omega

lemma ten (he : Fintype.card E = 45) : Fintype.card (V n) = 10 := by
  have w := count univ (d n)
  have g (t : V n) : (d n t).card = 9 := t.property.1
  simp [h.two,g,he] at w
  omega

lemma join (he : Fintype.card E = 45) (v w : V n) (ne : v ≠ w) :
    ∃ a, through (d n) a = {v,w} := by
  let F := fun a => (through (d n) a).erase v
  have vin {a} (ha : a ∈ d n v) : v ∈ through (d n) a := mem_filter.mpr ⟨mem_univ _,ha⟩
  have dis : Set.PairwiseDisjoint (↑(d n v) : Set E) F := by
    intro a ha b hb nab
    apply disjoint_left.mpr
    intro u au bu
    obtain ⟨uv,au⟩ := mem_erase.mp au
    exact uv (Subtype.ext (h.uniq u.property v.property (mem_filter.mp au).2 ha
      (mem_filter.mp (mem_erase.mp bu).2).2 hb nab))
  have sz : ((d n v).biUnion F).card = 9 := by
    rw [card_biUnion dis]
    have g : ∀ a ∈ d n v, (F a).card = 1 := by
      intro a ha
      unfold F
      rw [card_erase_of_mem (vin ha),h.two]
    rw [sum_congr rfl g,sum_const,smul_eq_mul,mul_one]
    exact v.property.1
  have eq : (d n v).biUnion F = univ.erase v := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,_,az⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp az).1,mem_univ _⟩
    rw [sz,card_erase_of_mem (mem_univ _),card_univ,h.ten he]
  have hw : w ∈ (d n v).biUnion F := by rw [eq]; simp [Ne.symm ne]
  obtain ⟨a,ha,aw⟩ := mem_biUnion.mp hw
  refine ⟨a,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact vin ha
    · rw [mem_singleton] at hz; subst z; exact (mem_erase.mp aw).2
  rw [h.two,card_pair ne]

lemma impossible {I : Type} [Fintype I] (c : I → Finset E)
    (he : Fintype.card E = 45) (hi : Fintype.card I = 36)
    (hc : ∀ i, (c i).card = 10) (hp : ∀ i j, (c i ∩ c j).card % 2 = 0)
    (diag : ∀ a, common c a a = 8)
    (offdiag : ∀ a b, a ≠ b → common c a b = if b ∈ n a then 1 else 2) : False := by
  refine obstruction c (d n) he hi (h.ten he) hc hp h.two (h.join he) ?_
  intro a b
  split_ifs with e
  · subst b
    have t : common (d n) a a = (through (d n) a).card := by simp [common,through]
    rw [diag,t,h.two]
  rw [h.off e,offdiag a b e]
  split <;> decide
end
end Reg
#print axioms Reg.impossible
end Sign72

end

section
-- Pair72

namespace Sign72
open Finset
variable {E I : Type} [DecidableEq E] [Fintype E] [Fintype I]

theorem paired (c : I → Finset E)
    (he : Fintype.card E = 45) (hi : Fintype.card I = 36)
    (hc : ∀ i, (c i).card = 10) (hp : ∀ i j, i ≠ j → (c i ∩ c j).card = 2) : False := by
  classical
  have diag (a : E) : (through c a).card = 8 := by
    let t := through c
    have dt (i : I) : through t i = c i := by ext; simp [through,t]
    have cm (i j : I) : common t i j = 2 + if i = j then 8 else 0 := by
      have f : common t i j = (c i ∩ c j).card := by
        unfold common; congr 1; ext; simp [t,through]
      rw [f]
      by_cases e : i = j
      · simp [e,hc]
      simp [e,hp i j e]
    have d := count univ t
    simp [dt,hc,hi] at d
    have s := squares univ t
    simp [cm,sum_add_distrib,hi] at s
    have le (z : E) (_ : z ∈ (univ : Finset E)) : 16 * (t z).card ≤ (t z).card * (t z).card + 64 := by
      nlinarith [sq_nonneg (((t z).card : ℤ) - 8)]
    have w : (∑ z, 16 * (t z).card) = ∑ z, ((t z).card * (t z).card + 64) := by
      rw [← mul_sum,sum_add_distrib,sum_const,card_univ,he,smul_eq_mul]; omega
    have g := (sum_eq_sum_iff_of_le le).mp w a (mem_univ _)
    change (t a).card = 8
    nlinarith
  let n := fun a => univ.filter (fun b => common c a b = 1)
  have dg (a : E) : common c a a = 8 := by simpa [through,common] using diag a
  have eq (a b : E) : b ∈ n a ↔ common c a b = 1 := by simp [n]
  have lp (a : E) : a ∉ n a := by simp [eq,dg]
  have row (a : E) : ∑ b, common c a b = 80 := by simp [dot,hc,diag]
  have row2 (a b : E) : (∑ z, common c a z * common c b z) = 128 + 8 * common c a b := by
    have times (z : E) : common c a z * common c b z =
        ∑ i ∈ through c a, if z ∈ c i then common c b z else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul]
      simp [through,common,filter_filter]
    simp_rw [times]
    rw [sum_comm]
    have t (i : I) : (∑ z, if z ∈ c i then common c b z else 0) =
        16 + if b ∈ c i then 8 else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,dot]
      have p (j : I) : (c i ∩ c j).card = 2 + if i = j then 8 else 0 := by
        by_cases e : i = j
        · simp [e,hc]
        · simp [e,hp i j e]
      simp [p,sum_add_distrib,through]
      exact congrArg (· * 2) (diag b)
    simp_rw [t]
    rw [sum_add_distrib,sum_const,diag,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul]
    simp [through,filter_filter,common,mul_comm]
  have offdiag (a b : E) (ne : a ≠ b) : common c a b = 1 ∨ common c a b = 2 := by
    have le (z : E) (_ : z ∈ (univ : Finset E)) :
        3 * common c a z + (if a = z then 42 else 0) ≤ common c a z * common c a z + 2 := by
      split_ifs with e
      · subst z; rw [dg]
      rcases le_or_gt (common c a z) 1 with w|w
      · interval_cases common c a z <;> decide
      nlinarith
    have sum : (∑ z, (3 * common c a z + if a = z then 42 else 0)) =
        ∑ z, (common c a z * common c a z + 2) := by
      simp [sum_add_distrib,← mul_sum,row,row2,dg,he]
    have g := (sum_eq_sum_iff_of_le le).mp sum b (mem_univ _)
    rw [ite_eq_right ne] at g
    rcases le_or_gt (common c a b) 2 with w|w
    · interval_cases common c a b <;> omega
    nlinarith
  have od (a b : E) (ne : a ≠ b) : common c a b = if b ∈ n a then 1 else 2 := by
    simp only [eq]
    rcases offdiag a b ne with h|h <;> simp [h]
  have sy (a b : E) : common c a b = common c b a := by simp [common,and_comm]
  have form (a b : E) : common c a b + (if b ∈ n a then 1 else 0) =
      2 + if a = b then 6 else 0 := by
    by_cases e : a = b
    · subst b; simp [dg,lp]
    rw [od a b e]; split_ifs <;> omega
  have deg (a : E) : (n a).card = 16 := by
    have w := sum_congr (s₁ := univ) rfl (fun b _ => form a b)
    simp [sum_add_distrib,row,he] at w
    omega
  have r (a b : E) : (∑ z ∈ n b, common c a z) + (n b ∩ n a).card =
      32 + if a ∈ n b then 6 else 0 := by
    have w := sum_congr (s₁ := n b) rfl (fun z _ => form a z)
    simpa [sum_add_distrib,deg] using w
  have calc2 (a b : E) (ne : a ≠ b) : (n b ∩ n a).card = 4 + if a ∈ n b then 4 else 0 := by
    have w := sum_congr (s₁ := univ) rfl (fun z _ => congrArg (common c a z * ·) (form b z))
    simp only [mul_add,sum_add_distrib,row2,← sum_mul,row,mul_ite,mul_zero,mul_one] at w
    simp at w
    have f := r a b
    have g := form b a
    rw [sy a b] at w
    rw [ite_eq_right ne.symm] at g
    split_ifs at f g ⊢ <;> omega
  have reg : Reg n := by
    refine ⟨lp,?_,deg,?_,?_⟩
    · intro a b h; rwa [eq,sy,←eq]
    · intro a b h
      rw [inter_comm,calc2 _ _ (by rintro rfl; exact lp _ h),ite_eq_left h]
    · intro a b e h
      rw [inter_comm,calc2 _ _ e,ite_eq_right h]
  apply reg.impossible c he hi hc _ dg od
  intro i j
  by_cases e : i = j
  · simp [e,hc]
  rw [hp i j e]
#print axioms paired
end Sign72

end

section
-- Mate72


namespace Sign72
open Finset
variable {A : Type} [Fintype A]
noncomputable def reps (f : A → A) : Finset A := by
  classical
  exact univ.filter fun a => Fintype.equivFin A a < Fintype.equivFin A (f a)

theorem sep (f : A → A) (hf : Function.Involutive f) {a b : A}
    (ha : a ∈ reps f) (hb : b ∈ reps f) : a ≠ f b := by
  rintro rfl
  simp [reps,hf b] at ha hb
  omega

theorem half (f : A → A) (hf : Function.Involutive f) (hn : ∀ x, x ≠ f x)
    (p : A → Prop) [DecidablePred p] (hp : ∀ x, p (f x) ↔ p x) :
    (univ.filter p).card = 2 * ((reps f).filter p).card := by
  classical
  let S := (reps f).filter p
  have e : univ.filter p = S ∪ S.image f := by
    ext x
    simp only [S,mem_union,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · intro px
      rcases lt_or_gt_of_ne ((Fintype.equivFin A).injective.ne (hn x)) with h|h
      · exact Or.inl ⟨by simpa [reps], px⟩
      exact Or.inr ⟨f x,⟨by simpa [reps,hf x],(hp x).mpr px⟩,hf x⟩
    rintro (⟨_,h⟩|⟨y,⟨_,h⟩,rfl⟩)
    · exact h
    exact (hp y).mpr h
  have d : Disjoint S (S.image f) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,e'⟩ := mem_image.mp hx'
    exact sep f hf (mem_filter.mp hx).1 (mem_filter.mp hy).1 e'.symm
  rw [e,card_union_of_disjoint d,card_image_of_injective _ hf.injective,two_mul]

theorem sizeReps (f : A → A) (hf : Function.Involutive f) (hn : ∀ x, x ≠ f x) :
    Fintype.card A = 2 * Fintype.card ↥(reps f) := by
  simpa using half f hf hn (fun _ => True) (by simp)

theorem halve (f : A → A) (hf : Function.Involutive f) (hn : ∀ x, x ≠ f x)
    (p : A → Prop) [DecidablePred p] (hp : ∀ x, p (f x) ↔ p x) :
    (univ.filter p).card = 2 * (univ.filter fun a : reps f => p a).card := by
  rw [half f hf hn p hp, ← sum_boole_nat, ← sum_boole_nat]
  congr 1
  exact (sum_coe_sort (reps f) (fun a => if p a then (1:ℕ) else 0)).symm

variable {P W : Type} [Fintype P] [Fintype W] [DecidableEq P]
set_option maxHeartbeats 800000 in
theorem mate (c : W → Finset P) (m : P → P) (f : W → W)
    (hc : Fintype.card W = 90) (hn : Fintype.card P = 72)
    (hm : Function.Involutive m) (hm' : ∀ x, x ≠ m x)
    (hf : Function.Involutive f) (hf' : ∀ x, x ≠ f x)
    (act : ∀ w x, x ∈ c (f w) ↔ m x ∈ c w)
    (deg : ∀ x, (through c x).card = 10)
    (miss : ∀ x w, x ∈ c w → m x ∉ c w)
    (hit : ∀ x y, x ≠ y → x ≠ m y → common c x y = 1) : False := by
  classical
  let p := fun x w => x ∈ c w ∨ m x ∈ c w
  have inv (x w) : p x (f w) ↔ p x w := by simp [p,act,hm x,or_comm]
  let d := fun x : reps m => univ.filter fun w : reps f => p x w
  refine paired d (by have := sizeReps f hf hf'; omega) (by have := sizeReps m hm hm'; omega) ?_ ?_
  · intro x
    have e : univ.filter (p x) = through c x ∪ through c (m x) := by ext; simp [p,through]
    have dis : Disjoint (through c x) (through c (m x)) := by
      simp only [disjoint_left,through,mem_filter,mem_univ,true_and]
      exact fun _ => miss x _
    have eq := halve f hf hf' (p x) (inv x)
    rw [e,card_union_of_disjoint dis,deg,deg] at eq
    unfold d
    omega
  intro x y ne
  have h : (x:P) ≠ y := fun e => ne (Subtype.ext e)
  have h' := sep m hm x.property y.property
  have a (u v : P) (huv : u ≠ v) (huv' : u ≠ m v) :
      (univ.filter fun w => u ∈ c w ∧ p v w).card = 2 := by
    let r := fun t => (univ.filter fun w => u ∈ c w ∧ t ∈ c w)
    have e : (univ.filter fun w => u ∈ c w ∧ p v w) = r v ∪ r (m v) := by
      ext; simp [r,p,and_or_left]
    have dis : Disjoint (r v) (r (m v)) := by
      simp only [disjoint_left,r,mem_filter,mem_univ,true_and]
      exact fun w h₁ h₂ => miss v w h₁.2 h₂.2
    rw [e,card_union_of_disjoint dis]
    change common c u v + common c u (m v) = 2
    rw [hit u v huv huv',hit u (m v) huv' (by rwa [hm v])]
  let s := fun t => (univ.filter fun w => t ∈ c w ∧ p y w)
  have e : (univ.filter fun w => p x w ∧ p y w) = s x ∪ s (m x) := by
    ext; simp [s,p,or_and_right]
  have dis : Disjoint (s x) (s (m x)) := by
    simp only [disjoint_left,s,mem_filter,mem_univ,true_and]
    exact fun w h₁ h₂ => miss x w h₁.1 h₂.1
  have eq := halve f hf hf' (fun w => p x w ∧ p y w) (fun w => and_congr (inv x w) (inv y w))
  rw [e,card_union_of_disjoint dis] at eq
  have b : m x ≠ (y:P) := fun z => h' (by rw [← z,hm x])
  have r₁ : (s x).card = 2 := a x y h h'
  have r₂ : (s (m x)).card = 2 := a (m x) y b (hm.injective.ne h)
  have e' : d x ∩ d y = (univ.filter fun w : reps f => p x w ∧ p y w) := by ext; simp [d]
  rw [e']
  omega

end Sign72
end

section
-- Reduce72


namespace Packing72
open Finset
variable {C : Cds} {m : P → P}

theorem noMates (h : Full C m) (g : ∀ B ∈ C, B.image m ∈ C) : False := by
  let c := fun B : C => (B : W)
  let f := fun B : C => (⟨B.val.image m, g _ B.property⟩ : C)
  have act (B : C) (x : P) : x ∈ c (f B) ↔ m x ∈ c B := by
    change x ∈ B.val.image m ↔ m x ∈ B.val
    rw [mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [h.inv y]
    exact fun hx => ⟨m x,hx,h.inv x⟩
  have fi : Function.Involutive f := by
    intro B
    apply Subtype.ext
    change c (f (f B)) = c B
    ext x
    rw [act,act,h.inv x]
  have miss (x : P) (B : C) (hx : x ∈ c B) : m x ∉ c B := by
    intro hy
    have hz : B.val ∈ cross C x (m x) := mem_filter.mpr ⟨mem_filter.mpr ⟨B.property,hx⟩,hy⟩
    rw [h.empty x] at hz
    exact notMem_empty _ hz
  have fn (B : C) : B ≠ f B := by
    intro e
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (c B).card by change 0 < B.val.card; rw [h.code.1 _ B.property]; decide)
    exact miss x B hx ((act B x).mp (by rwa [← e]))
  refine Sign72.mate c m f (by simpa using h.size) (by simp [P]) h.inv h.ne fi fn act ?_ miss ?_
  · intro x
    rw [← h.deg x]
    simp only [Sign72.through, pencil, card_filter]
    exact sum_coe_sort C (fun B : W => if x ∈ B then (1:ℕ) else 0)
  intro x y ne ne'
  have r : m x ≠ y := fun e => ne' (by rw [← e,h.inv x])
  rw [← h.once x y ne r]
  simp only [Sign72.common, cross, pencil, filter_filter, card_filter]
  exact sum_coe_sort C (fun B : W => if x ∈ B ∧ y ∈ B then (1:ℕ) else 0)
end Packing72
#print axioms Packing72.noMates

end

section
-- Assemble72





namespace Packing72.Wedge
open Finset
variable {C : Cds} {m : P → P}

-- The only residual configuration, expressed independently of the packing.
def TightBound (n : C → Finset C) : Prop :=
  ∀ (X : Finset C), Thin n X 2 → X.card = 11 → edges n X X = 58 →
    (∀ v ∈ X, (linksTo n X v).card ≤ 6) →
    (∃ v ∈ X, (linksTo n X v).card = 6) →
    (¬ ∃ T ⊆ X, T.card = 6 ∧ Clique n T) →
    ∀ f : C → ℕ, (∀ v ∈ X, f v ≤ 2) →
    (∀ T ⊆ X, Clique n T → 4 ≤ T.card → ∑ v ∈ T, f v ≤ T.card) →
    ∑ v ∈ X, f v ≤ 11

theorem eightFromSeven (h : Full C m) (bound : TightBound (nb (C := C))) :
    ∃ T : Finset C, T.card = 8 ∧ Clique nb T := by
  by_contra no
  obtain ⟨S,sc,cl,u,hu,least,th,szX,ex⟩ := gapStart h (.inl rfl) (seven h)
  let A := S.erase u
  let X := nb u \ A
  have ca : Clique nb A := fun x hx y hy => cl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have ac : A.card = 6 := by rw [show A = S.erase u from rfl, card_erase_of_mem hu,sc]
  have au : A ⊆ nb u := fun x hx => cl u hu x (mem_of_mem_erase hx) (mem_erase.mp hx).1.symm
  have xu : X ⊆ nb u := sdiff_subset
  have t := thinNext (thinN h) nsym (nir h) (mem_univ u)
  rw [linksTo,univ_inter] at t
  change X.card + 7 = 18 at szX
  change 72 ≤ edges nb X X + 2 * 7 at ex
  have eq := (remainder h cl hu).2
  change edges nb X X + 2 * (A.card * 8 + (left m S u).card) = 128 + A.card * (A.card - 1) at eq
  rw [ac] at eq
  obtain ⟨Q,sub,qc,cq⟩ : ∃ Q ⊆ X, Q.card = 6 ∧ Clique nb Q := by
    by_contra small
    obtain ⟨e,maxd,many⟩ := elevenTight h xu th (by omega) (by omega) small
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) many)
    have cap (a : C) (ha : a ∈ A) : (linksTo nb X a).card ≤ 3 := by
      have b := tailCap h au xu sdiff_disjoint ca a ha
      omega
    have lim := tailLim h au xu sdiff_disjoint ca (by rw [ac]; exact no)
    have l : edges nb X A ≤ 11 := bound X th (by omega) e maxd ⟨v,mem_filter.mp hv⟩ small
      _ lim (fun _ tr ct s => tailClique nsym t au xu sdiff_disjoint ca cap lim tr ct s)
    have d := splitEdges nsym au
    rw [cliqueE (nir h) ca,ac,show edges nb (nb u) (nb u) = 112 from rowSum h u] at d
    change 112 = _ at d
    unfold X at l e
    omega
  let R := (nb u \ S.erase u) \ Q
  have qa : Q ⊆ nb u := sub.trans sdiff_subset
  have ra : R ⊆ nb u := sdiff_subset.trans sdiff_subset
  have dj : Disjoint R Q := sdiff_disjoint
  have out : u ∉ Q := fun a => nir h u (qa a)
  have big : Clique nb (insert u Q) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
    · contradiction
    · exact qa b
    · exact (nsym _ _).mp (qa a)
    · exact cq x a y b ne
  have minQ := least _ (by rw [card_insert_of_notMem out,qc]) big
  obtain ⟨sz,_,k⟩ := tailCounts h cl hu sub cq (by omega) (minQ u (mem_insert_self _ _))
  obtain ⟨z,w⟩ := k sc
  have rc : R.card = 5 := by unfold R; omega
  have cap (q : C) (hq : q ∈ Q) : (linksTo nb R q).card ≤ 3 := by
    have b := tailCap h qa ra dj cq q hq
    omega
  have lim := tailLim h qa ra dj cq (by rw [qc]; exact no)
  apply tailFew nsym (nir h) t qa ra dj cq rc cap lim z w
  exact noFour72 h ca big qa ra dj qc rc (fun _ hv na nq =>
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,na⟩,nq⟩)
    (fun v hv => minQ v (mem_insert_of_mem hv)) (by omega) cap lim w

theorem assemble (bound : ∀ {C : Cds} {m}, Full C m → TightBound (nb (C := C))) :
    CWBounds.UpperBound 72 14 8 89 := by
  intro C h
  by_contra! big
  obtain ⟨m,f⟩ := full h big
  obtain ⟨S,sz,cl⟩ := nineFromEight f (eightFromSeven f (bound f))
  exact noMates f (parallel f cl sz)
end Packing72.Wedge
#print axioms Packing72.Wedge.assemble

end

section
-- Exterior72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

lemma exterior (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ v, v ∉ n v)
    {S : Finset E} (h : Thin n S 2) {v : E} (hv : v ∈ S)
    (sz : S.card = 11) (deg : (linksTo n S v).card = 6)
    (e : edges n S S = 58) (no : ¬ ∃ T ⊆ S, T.card = 6 ∧ Clique n T) :
    let A := linksTo n S v
    let R := (S \ A).erase v
    edges n A A = 18 ∧ R.card = 4 ∧ Clique n R ∧ ∀ x ∈ R, (linksTo n A x).card = 2 := by
  let A := linksTo n S v
  let R := (S \ A).erase v
  have sa : A ⊆ S := inter_subset_left
  have av : v ∉ A := by simp [A,linksTo,irr]
  have vb : v ∈ S \ A := mem_sdiff.mpr ⟨hv,av⟩
  have cr : R.card = S.card - A.card - 1 := by rw [show R = _ from rfl,card_erase_of_mem vb,card_sdiff_of_subset sa]
  have l (x : E) (hx : x ∈ R) : (linksTo n A x).card ≤ 2 := by
    obtain ⟨ne,u⟩ := mem_erase.mp hx
    obtain ⟨sx,ng⟩ := mem_sdiff.mp u
    have z := h v hv x sx ne.symm (fun a => ng (mem_inter.mpr ⟨sx,a⟩))
    simpa [linksTo,A,inter_assoc] using z
  have bb : edges n (S \ A) (S \ A) = edges n R R := by
    have e : linksTo n (S \ A) v = ∅ := by ext x; simp [A,linksTo]
    unfold edges
    rw [← add_sum_erase _ _ vb,e,card_empty,zero_add]
    apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    simp only [linksTo,R,mem_inter,mem_erase]
    have z : y ∈ n x → y ≠ v := by
      rintro a rfl
      obtain ⟨sx,nx⟩ := mem_sdiff.mp (mem_erase.mp hx).2
      exact nx (mem_inter.mpr ⟨sx,(sym _ _).mp a⟩)
    tauto
  have cc := simpleEdges irr R
  change A.card = 6 at deg
  rw [sz,deg] at cr
  have cr4 : R.card = 4 := cr
  have low : edges n A A ≤ 18 := by
    by_contra! hi
    apply no
    apply extend sym irr hv
    apply denseSixToEight sym irr (thinNext h sym irr hv) (le_of_eq deg.symm)
      (show A.card ≤ 8 by omega) <;> simp only [← show A = linksTo n S v from rfl] <;> omega
  have ba : edges n (S \ A) A ≤ A.card + edges n R A := by
    unfold edges
    rw [←add_sum_erase _ _ vb]
    exact Nat.add_le_add (card_le_card inter_subset_left) le_rfl
  have ub := tailUpper l
  rw [splitEdges sym sa,bb] at e
  rw [cr4] at cc ub
  refine ⟨by change edges n A A = 18; omega,cr4,?_,?_⟩
  · intro x hx y hy ne
    change x ∈ R at hx
    change y ∈ R at hy
    have bound (z : E) (hz : z ∈ R) : linksTo n R z ⊆ R.erase z := by
      intro a ha
      exact mem_erase.mpr ⟨by rintro rfl; exact irr _ (mem_inter.mp ha).2,(mem_inter.mp ha).1⟩
    have d (z : E) (hz : z ∈ R) : (linksTo n R z).card ≤ 3 := by
      have := card_le_card (bound z hz)
      rwa [card_erase_of_mem hz,cr4] at this
    have t := tailUpper (fun z (hz : z ∈ R.erase x) => d z (mem_of_mem_erase hz))
    rw [card_erase_of_mem hx,cr4] at t
    have b : edges n R R = (linksTo n R x).card + edges n (R.erase x) R := (add_sum_erase _ _ hx).symm
    have a := eq_of_subset_of_card_le (bound x hx) (by rw [card_erase_of_mem hx,cr4]; omega)
    exact (mem_inter.mp (a.symm ▸ mem_erase.mpr ⟨ne.symm,hy⟩ : y ∈ linksTo n R x)).2
  · intro x hx
    change x ∈ R at hx
    have t := tailUpper (fun z (hz : z ∈ R.erase x) => l z (mem_of_mem_erase hz))
    rw [card_erase_of_mem hx,cr4] at t
    have b : edges n R A = (linksTo n A x).card + edges n (R.erase x) A := (add_sum_erase _ _ hx).symm
    change (linksTo n A x).card = 2
    exact le_antisymm (l x hx) (by omega)

end Packing72.Wedge
end

section
-- Attach72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

lemma joinCliques (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) {A B : Finset E}
    (ca : Clique n A) (cb : Clique n B) (adj : ∀ b ∈ B, A ⊆ n b) : Clique n (A ∪ B) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact ca x hx y hy ne
  · exact (sym _ _).mpr (adj y hy hx)
  · exact adj x hx hy
  · exact cb x hx y hy ne

lemma attachments (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (_irr : ∀ v, v ∉ n v)
    {X C A D R : Finset E} (thin : Thin n X 2) (mx : ∀ v ∈ X, (linksTo n X v).card ≤ 6)
    (cs : C.card = 2) (asiz : A.card = 3) (ds : D.card = 2) (rs : R.card = 4)
    (ca : Clique n (C ∪ A)) (cd : Clique n (C ∪ D)) (cr : Clique n R)
    (cx : C ⊆ X) (ax : A ⊆ X) (dx : D ⊆ X) (rx : R ⊆ X)
    (da : Disjoint D A) (dc : Disjoint D C) (ac : Disjoint A C)
    (rc : Disjoint R C) (ra : Disjoint R A) (rd : Disjoint R D)
    (miss : ∀ d ∈ D, ∀ a ∈ A, a ∉ n d)
    (pairs : ∀ x ∈ R, (linksTo n (A ∪ D) x).card = 2) :
    ∃ B ⊆ A, B.card = 2 ∧ ∃ F ⊆ R, F.card = 2 ∧ Clique n (D ∪ F) ∧ Clique n (B ∪ (R \ F)) := by
  have adjA (a : E) (ha : a ∈ A) : C ⊆ n a := fun _ hc =>
    ca a (mem_union_right _ ha) _ (mem_union_left _ hc) (by rintro rfl; exact disjoint_left.mp ac ha hc)
  have adjD (d : E) (hd : d ∈ D) : C ⊆ n d := fun _ hc =>
    cd d (mem_union_right _ hd) _ (mem_union_left _ hc) (by rintro rfl; exact disjoint_left.mp dc hd hc)
  have typ (x : E) (hx : x ∈ R) : D ⊆ n x ∨ (linksTo n A x).card = 2 := by
    by_cases hit : ∃ d ∈ D, d ∈ n x
    · obtain ⟨d,hd,xd⟩ := hit
      have sub : linksTo n (A ∪ D) x ⊆ D := by
        intro a ha
        obtain ⟨ad,xa⟩ := mem_inter.mp ha
        rcases mem_union.mp ad with ha|ha
        · have t := thin d (dx hd) a (ax ha) (by rintro rfl; exact disjoint_left.mp da hd ha) (miss d hd a ha)
          have s : insert x C ⊆ X ∩ (n d ∩ n a) := insert_subset_iff.mpr
            ⟨mem_inter.mpr ⟨rx hx,mem_inter.mpr ⟨(sym _ _).mp xd,(sym _ _).mp xa⟩⟩,
            subset_inter cx (subset_inter (adjD d hd) (adjA a ha))⟩
          have b := card_le_card s
          rw [card_insert_of_notMem (disjoint_left.mp rc hx)] at b
          omega
        · exact ha
      exact Or.inl ((eq_of_subset_of_card_le sub (by rw [ds,pairs x hx])).symm.subset.trans inter_subset_right)
    · right
      rw [←pairs x hx]
      congr 1
      ext a
      simp only [linksTo,mem_inter,mem_union]
      grind
  have cap (y : E) (hy : y ∈ A ∪ D) : (linksTo n R y).card ≤ 2 := by
    have yy : y ∈ X := union_subset ax dx hy
    have yr : y ∉ R := fun h => disjoint_left.mp (disjoint_union_right.mpr ⟨ra,rd⟩) h hy
    obtain ⟨x,hx,ny⟩ : ∃ x ∈ R, x ∉ n y := by
      by_contra! all
      have g (U : Finset E) (yu : y ∈ U) (us : 2 ≤ U.card) (uc : Disjoint U C)
          (ru : Disjoint R U) (ux : U ⊆ X) (cl : Clique n (C ∪ U)) : False := by
        have s : (C ∪ U).erase y ∪ R ⊆ linksTo n X y := by
          apply union_subset _ (subset_inter rx (fun _ hr => all _ hr))
          intro z hz
          obtain ⟨ne,mz⟩ := mem_erase.mp hz
          exact mem_inter.mpr ⟨union_subset cx ux mz,cl _ (mem_union_right _ yu) _ mz ne.symm⟩
        have b := (card_le_card s).trans (mx y yy)
        rw [card_union_of_disjoint (Disjoint.mono_left (erase_subset _ _)
          (disjoint_union_right.mpr ⟨rc,ru⟩).symm),card_erase_of_mem (mem_union_right _ yu),
          card_union_of_disjoint uc.symm] at b
        omega
      exact (mem_union.mp hy).elim (fun a => g A a (by omega) ac ra ax ca) (fun d => g D d ds.ge dc rd dx cd)
    refine le_trans (card_le_card ?_) (thin y yy x (rx hx) (by rintro rfl; contradiction) ny)
    intro z hz
    obtain ⟨rz,yz⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨rx rz,mem_inter.mpr ⟨yz,cr _ hx _ rz (by rintro rfl; contradiction)⟩⟩
  let F := R.filter (fun x => D ⊆ n x)
  have fr : F ⊆ R := filter_subset _ _
  have fs : F.card ≤ 2 := by
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D.card by omega)
    exact le_trans (card_le_card (fun _ hx => mem_inter.mpr ⟨fr hx,(sym _ _).mp ((mem_filter.mp hx).2 hd)⟩))
      (cap d (mem_union_right _ hd))
  let J := R \ F
  have js : J.card + F.card = R.card := card_sdiff_add_card_eq_card fr
  have jr : J ⊆ R := sdiff_subset
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < J.card by omega)
  have hit (y : E) (hy : y ∈ J) : (linksTo n A y).card = 2 :=
    (typ y (jr hy)).resolve_left (fun s => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨jr hy,s⟩))
  have acl : Clique n A := fun a ha b hb => ca a (mem_union_right _ ha) b (mem_union_right _ hb)
  have all (y : E) (hy : y ∈ J) : linksTo n A x ⊆ n y := by
    by_cases ne : y = x
    · subst y; exact inter_subset_right
    exact (tailDouble sym thin ax rx ra acl y (jr hy) (hit y hy) x (jr hx)
      (cr _ (jr hy) _ (jr hx) ne)).trans inter_subset_right
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (linksTo n A x).card by rw [hit x hx]; decide)
  have jcap : J.card ≤ 2 := le_trans (card_le_card (fun y hy => mem_inter.mpr
    ⟨jr hy,(sym y a).mp (all y hy ha)⟩)) (cap a (mem_union_left _ (mem_inter.mp ha).1))
  refine ⟨linksTo n A x,inter_subset_left,hit x hx,F,fr,by omega,?_,?_⟩
  · exact joinCliques sym (fun d hd e he => cd d (mem_union_right _ hd) e (mem_union_right _ he))
      (fun d hd e he => cr d (fr hd) e (fr he)) (fun _ hy => (mem_filter.mp hy).2)
  · exact joinCliques sym (fun d hd e he => acl d (mem_inter.mp hd).1 e (mem_inter.mp he).1)
      (fun d hd e he => cr d (jr hd) e (jr he)) all
end Packing72.Wedge
#print axioms Packing72.Wedge.attachments

end

section
-- CommonCenter72


namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

theorem commonCenter (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ x, x ∉ n x)
    {H T : Finset E} (thin : Thin n H 1) (sz : H.card = 6) (e : edges n H H = 18)
    (no5 : ¬ ∃ A ⊆ H, A.card = 5 ∧ Clique n A)
    (sub : T ⊆ H) (tc : T.card = 4) (cl : Clique n T) :
    ∃ x ∈ T, Clique n (insert x (H \ T)) ∧ ∀ y ∈ H \ T, linksTo n T y = {x} := by
  let D := H \ T
  have dc : D.card = 2 := by rw [show D = _ from rfl,card_sdiff_of_subset sub,sz,tc]
  have dh : D ⊆ H := sdiff_subset
  have lim (y : E) (hy : y ∈ D) : (linksTo n T y).card ≤ 1 := by
    obtain ⟨x,hx,nx⟩ : ∃ x ∈ T, x ∉ n y := by
      by_contra! all
      exact no5 (extend sym irr (dh hy) (r := 4) ⟨T,subset_inter sub (fun x h => all x h),tc,cl⟩)
    have ne : y ≠ x := by rintro rfl; exact (mem_sdiff.mp hy).2 hx
    apply le_trans _ (thin y (dh hy) x (sub hx) ne nx)
    apply card_le_card
    intro z hz
    obtain ⟨tz,l⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨sub tz,mem_inter.mpr ⟨l,cl x hx z tz (by rintro rfl; contradiction)⟩⟩
  have s := splitEdges sym sub
  rw [cliqueE irr cl,tc,e] at s
  change 18 = 4 * (4-1) + 2 * edges n D T + edges n D D at s
  have a := tailUpper lim
  have b := maxE irr D
  rw [dc] at a b
  have cd : Clique n D := by
    intro y hy z hz ne
    have l := eraseE sym irr hy
    have u := maxE irr (D.erase y)
    rw [card_erase_of_mem hy,dc] at u
    have incl : linksTo n D y ⊆ D.erase y := by
      intro x hx
      obtain ⟨dx,lx⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨by rintro rfl; exact irr _ lx,dx⟩
    have eq := eq_of_subset_of_card_le incl (by rw [card_erase_of_mem hy,dc]; omega)
    exact (mem_inter.mp (eq.ge (mem_erase.mpr ⟨ne.symm,hz⟩))).2
  have one (y) (hy : y ∈ D) : (linksTo n T y).card = 1 := by
    have l := tailUpper (A := D.erase y) (fun z hz => lim z (mem_of_mem_erase hz))
    rw [card_erase_of_mem hy,dc] at l
    have p : edges n D T = (linksTo n T y).card + edges n (D.erase y) T := (add_sum_erase _ _ hy).symm
    have := lim y hy
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨x,eq⟩ := card_eq_one.mp (one y hy)
  obtain ⟨tx,lx⟩ := mem_inter.mp (show x ∈ linksTo n T y by simp [eq])
  have center (z) (hz : z ∈ D) : x ∈ n z := by
    by_contra no
    have ne : z ≠ y := by rintro rfl; contradiction
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (linksTo n T z).card by rw [one z hz]; decide)
    obtain ⟨tw,lw⟩ := mem_inter.mp hw
    have zne : z ≠ x := by rintro rfl; exact (mem_sdiff.mp hz).2 tx
    have c := card_le_one.mp (thin z (dh hz) x (sub tx) zne no)
    have eq' := c y (mem_inter.mpr ⟨dh hy,mem_inter.mpr ⟨cd z hz y hy ne,(sym _ _).mp lx⟩⟩)
      w (mem_inter.mpr ⟨sub tw,mem_inter.mpr ⟨lw,cl x tx w tw (by rintro rfl; contradiction)⟩⟩)
    exact (mem_sdiff.mp hy).2 (eq'.symm ▸ tw)
  refine ⟨x,tx,?_,?_⟩
  · intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
    · contradiction
    · exact (sym _ _).mpr (center j b)
    · exact center i a
    exact cd i a j b ne
  intro z hz
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (show x ∈ linksTo n T z from
    mem_inter.mpr ⟨tx,center z hz⟩)) (by rw [one z hz,card_singleton])).symm
end Packing72.Wedge
#print axioms Packing72.Wedge.commonCenter

end

section
-- SixFour72

namespace Packing72.Wedge
open Finset
variable {E : Type} [DecidableEq E] {n : E → Finset E}

theorem sixFour (sym : ∀ x y, y ∈ n x ↔ x ∈ n y) (irr : ∀ v, v ∉ n v)
    {H : Finset E} (thin : Thin n H 1) (sz : H.card = 6) (e : edges n H H = 18) :
    ∃ T ⊆ H, T.card = 4 ∧ Clique n T := by
  by_contra no
  have one (x : E) (hx : x ∈ H) (y : E) (hy : y ∈ H) (ne : y ≠ x) :
      (linksTo n (linksTo n H x) y).card ≤ 1 := by
    by_cases adj : y ∈ n x
    · have ly : y ∈ linksTo n H x := mem_inter.mpr ⟨hy,adj⟩
      by_contra! hi
      obtain ⟨T,t,c⟩ := exists_subset_card_eq (show 2 ≤ (linksTo n (linksTo n H x) y).card by omega)
      apply no
      apply extend sym irr hx (r := 3)
      apply extend sym irr ly (r := 2)
      refine ⟨T,t,c,?_⟩
      intro a ha b hb ab
      obtain ⟨sa,aa⟩ := mem_inter.mp (t ha)
      obtain ⟨sb,ba⟩ := mem_inter.mp (t hb)
      exact close sym (thinNext thin sym irr hx) sa sb ly ((sym _ _).mp aa) ((sym _ _).mp ba) ab
    simpa [linksTo, inter_assoc] using thin x hx y hy ne.symm adj
  let d := fun x => (linksTo n H x).card
  have row (x : E) (hx : x ∈ H) : edges n H (linksTo n H x) ≤ d x + 5 := by
    have b := sum_le_sum (s := H.erase x) (fun y hy => one x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,sz] at b
    unfold edges
    rw [←add_sum_erase _ _ hx]
    exact Nat.add_le_add (card_le_card inter_subset_left) (by omega)
  have b := sum_le_sum row
  have eq (x : E) : edges n H (linksTo n H x) = ∑ z ∈ H, if x ∈ n z then d z else 0 := by
    have swap (A B : Finset E) : edges n A B = edges n B A := by
      have p (U V : Finset E) : edges n U V = ∑ a ∈ U, ∑ v ∈ V, if v ∈ n a then 1 else 0 := by
        simp [edges,linksTo]
      rw [p,p,sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro v _
      simp only [sym v a]
    rw [swap,←sum_filter]
    have f : H.filter (fun z => x ∈ n z) = linksTo n H x := by
      ext z
      simp [linksTo,sym z x]
    rw [f]; rfl
  simp_rw [eq] at b
  rw [sum_comm,sum_add_distrib,sum_const,smul_eq_mul,sz] at b
  have top (z : E) (hz : z ∈ H) : 6 * d z ≤ (∑ x ∈ H, if x ∈ n z then d z else 0) + 9 := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    have f : H.filter (fun x => x ∈ n z) = linksTo n H z := by ext; simp [linksTo]
    rw [f]
    change 6 * d z ≤ d z * d z + 9
    nlinarith [sq_nonneg ((d z : ℤ) - 3)]
  have a := sum_le_sum top
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,sz] at a
  change ∑ x ∈ H, d x = 18 at e
  omega
end Packing72.Wedge
#print axioms Packing72.Wedge.sixFour

end

section
-- Finish72




namespace Packing72.Wedge
open Finset
variable {L : Cds} {m : P → P}
set_option maxHeartbeats 1000000

theorem tightBound (h : Full L m) : TightBound (nb (C := L)) := by
  intro X thin sz e mx high no f cap cost
  obtain ⟨v,hv,deg⟩ := high
  let H := linksTo nb X v
  let R := (X \ H).erase v
  have hx : H ⊆ X := inter_subset_left
  have vh : v ∉ H := fun a => nir h _ (mem_inter.mp a).2
  change H.card = 6 at deg
  obtain ⟨he,rs,cr,pairs⟩ := exterior nsym (nir h) thin hv sz deg e no
  have next := thinNext thin nsym (nir h) hv
  obtain ⟨T,th,tc,ct⟩ := sixFour nsym (nir h) next deg he
  have no5 : ¬ ∃ U ⊆ H, U.card = 5 ∧ Clique nb U := fun a => no (extend nsym (nir h) hv a)
  obtain ⟨w,wt,cw,one⟩ := commonCenter nsym (nir h) next deg he no5 th tc ct
  let C := ({v,w} : Finset L)
  let A := T.erase w
  let D := H \ T
  have wh : w ∈ H := th wt
  have vw : v ≠ w := by rintro rfl; contradiction
  have cs : C.card = 2 := by simp [C,vw]
  have asiz : A.card = 3 := by rw [show A = _ from rfl,card_erase_of_mem wt,tc]
  have ds : D.card = 2 := by rw [show D = _ from rfl,card_sdiff_of_subset th,deg,tc]
  have ah : A ⊆ H := (erase_subset _ _).trans th
  have dh : D ⊆ H := sdiff_subset
  have cx : C ⊆ X := insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr (hx wh)⟩
  have rx : R ⊆ X := (erase_subset _ _).trans sdiff_subset
  have split : A ∪ D = H.erase w := by
    ext y
    have := @th y
    simp only [A,D,mem_erase,mem_union,mem_sdiff]
    grind
  have all : X = C ∪ A ∪ D ∪ R := by
    rw [union_assoc C A D,split]
    ext y
    have := @hx y
    simp only [C,R,mem_insert,mem_singleton,mem_union,mem_erase,mem_sdiff]
    grind
  have da : Disjoint D A := Disjoint.mono_right (erase_subset _ _) sdiff_disjoint
  have dc : Disjoint D C := by
    apply disjoint_left.mpr
    intro y hy
    simp [C,show y ≠ v by rintro rfl; exact vh (dh hy),show y ≠ w by rintro rfl; exact (mem_sdiff.mp hy).2 wt]
  have ac : Disjoint A C := by
    apply disjoint_left.mpr
    intro y hy
    simp [C,show y ≠ v by rintro rfl; exact vh (ah hy),(mem_erase.mp hy).1]
  have rh : Disjoint R H := Disjoint.mono_left (erase_subset _ _) sdiff_disjoint
  have rc : Disjoint R C := by
    apply disjoint_left.mpr
    intro y hy
    simp [C,(mem_erase.mp hy).1,show y ≠ w by rintro rfl; exact disjoint_left.mp rh hy wh]
  have add (U : Finset L) (uh : U ⊆ H) (cl : Clique nb U) : Clique nb (insert v U) := by
    rw [←singleton_union,union_comm]
    exact joinCliques nsym cl (by simp [Clique]) (by simpa using (uh.trans (show H ⊆ nb v from inter_subset_right)))
  have ca : Clique nb (C ∪ A) := by
    rw [show C ∪ A = insert v T by simp [C,A,insert_erase wt]]
    exact add _ th ct
  have cd : Clique nb (C ∪ D) := by
    rw [show C ∪ D = insert v (insert w D) by simp [C]]
    exact add _ (insert_subset_iff.mpr ⟨wh,dh⟩) cw
  have miss (d : L) (hd : d ∈ D) (a : L) (ha : a ∈ A) (da : a ∈ nb d) : False := by
    have s : a ∈ linksTo nb T d := mem_inter.mpr ⟨mem_of_mem_erase ha,da⟩
    rw [one d hd,mem_singleton] at s
    exact (mem_erase.mp ha).1 s
  have sat : insert v (H.erase w) = linksTo nb X w := by
    apply eq_of_subset_of_card_le
    · apply insert_subset_iff.mpr
      refine ⟨mem_inter.mpr ⟨hv,(nsym _ _).mp (mem_inter.mp wh).2⟩,?_⟩
      intro y hy
      obtain ⟨ne,mh⟩ := mem_erase.mp hy
      refine mem_inter.mpr ⟨hx mh,?_⟩
      by_cases yt : y ∈ T
      · exact ct _ wt _ yt ne.symm
      · exact cw _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_sdiff.mpr ⟨mh,yt⟩)) ne.symm
    · rw [card_insert_of_notMem (fun a => vh (mem_of_mem_erase a)),card_erase_of_mem wh,deg]
      exact mx _ (hx wh)
  have p (y : L) (hy : y ∈ R) : (linksTo nb (A ∪ D) y).card = 2 := by
    have wy : w ∉ nb y := by
      intro a
      have b : y ∈ linksTo nb X w := mem_inter.mpr ⟨rx hy,(nsym _ _).mp a⟩
      rw [←sat] at b
      exact (mem_insert.mp b).elim (mem_erase.mp hy).1 (fun z => disjoint_left.mp rh hy (mem_of_mem_erase z))
    rw [split,show linksTo nb (H.erase w) y = linksTo nb H y by ext; simp [linksTo]; grind]
    exact pairs y hy
  obtain ⟨B,ba,bs,F,fr,fs,df,bj⟩ := attachments nsym (nir h) thin mx cs asiz ds rs ca cd cr
    cx (ah.trans hx) (dh.trans hx) rx da dc ac rc (rh.mono_right ah) (rh.mono_right dh) miss p
  exact cover72 all sz cs asiz ds rs ba fr bs fs ca cd df cr bj f cap cost
end Packing72.Wedge
#print axioms Packing72.Wedge.tightBound

end

open Packing72.Wedge

theorem solution : CWBounds.UpperBound 72 14 8 89 := assemble tightBound

#print axioms solution
