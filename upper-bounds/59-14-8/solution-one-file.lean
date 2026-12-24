import CWBounds
import Mathlib

section
-- Regular59

/- Nonexistence of the symmetric configuration (59₈). -/
open Finset
namespace Configuration

abbrev V := Fin 59

structure Graph where
  adj : V → Finset V
  symm : ∀ {x y}, y ∈ adj x → x ∈ adj y
  loop : ∀ x, x ∉ adj x
  two : ∀ x, (adj x).card = 2

variable {G : Graph} {x : V}

theorem Graph.other (G : Graph) (a b : V) : ∃ c ∈ G.adj b, c ≠ a :=
  exists_mem_ne (by rw [G.two]; decide) a

noncomputable def Graph.walk (G : Graph) (x : V) : ℕ → V × V
| 0 => (x, (G.other x x).choose)
| n+1 => let (a,b) := G.walk x n; (b, (G.other a b).choose)

theorem Graph.walk_step (G : Graph) (x : V) (n : ℕ) :
    (G.walk x (n+1)).1 = (G.walk x n).2 := by rw [walk]

theorem Graph.walk_mem (G : Graph) (x : V) (n : ℕ) :
    (G.walk x (n+1)).1 ∈ G.adj (G.walk x n).1 := by
  rw [G.walk_step]
  cases n with
  | zero => exact (G.other x x).choose_spec.1
  | succ n => rw [walk]; exact (G.other _ _).choose_spec.1

structure Cycle (G : Graph) (x : V) where
  v : ℕ → V
  len : ℕ
  lo : 3 ≤ len
  start : v 0 = x
  period : ∀ i, v (i+len) = v i
  inj : ∀ i < len, ∀ j < len, v i = v j → i = j
  around : ∀ i, G.adj (v (i+1)) = {v i, v (i+2)}
  apart : ∀ i, v i ≠ v (i+2)

theorem Graph.hasCycle (G : Graph) (x : V) : Nonempty (Cycle G x) := by
  classical
  let v := fun n => (G.walk x n).1
  have h1 (n) : v (n+1) ∈ G.adj (v n) := G.walk_mem _ _
  have nei (n) : v n ≠ v (n+2) := by
    change _ ≠ (G.walk x ((n+1)+1)).1
    rw [G.walk_step, walk]
    exact (G.other (v n) _).choose_spec.2.symm
  have ha (n) : G.adj (v (n+1)) = {v n, v (n+2)} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, G.symm (h1 n), h1 (n+1)]
    · rw [G.two, card_pair (nei n)]
  have Hex : ∃ n, ∃ m < n, v m = v n := by
    obtain ⟨a, _, b, _, hne, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range 60) (t := (univ : Finset V)) (f := v) (by simp [V])
      (fun _ _ => mem_univ _)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨b, a, hlt, h⟩
    · exact ⟨a, b, hlt, h.symm⟩
  let n := Nat.find Hex
  obtain ⟨m, hmn, hm⟩ : ∃ m < n, v m = v n := Nat.find_spec Hex
  have hinj : ∀ i < n, ∀ j < n, v i = v j → i = j := by
    intro i hi j hj he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Nat.find_min Hex hj ⟨i, hlt, he⟩
    · exact Nat.find_min Hex hi ⟨j, hlt, he.symm⟩
  have gap : m + 3 ≤ n := by
    have h : m+1 ≠ n := by
      rintro h; rw [← h] at hm
      exact G.loop _ (hm ▸ h1 m : v (m+1) ∈ G.adj (v (m+1)))
    have h' : m+2 ≠ n := fun h => nei m (h ▸ hm)
    omega
  have m0 : m = 0 := by
    by_contra hm'
    have h : v (n-1) ∈ G.adj (v m) := by
      rw [hm, show v n = v ((n-1)+1) by congr; omega]
      exact G.symm (h1 _)
    rw [show v m = v ((m-1)+1) by congr; omega, ha] at h
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h <;> have := hinj (n-1) (by omega) _ (by omega) h <;> omega
  subst m
  have hp (i) : v (i+n) = v i ∧ v (i+n+1) = v (i+1) := by
    induction i with
    | zero =>
      simp only [zero_add]
      refine ⟨hm.symm, ?_⟩
      have e : G.adj (v n) = {v (n-1), v (n+1)} := by
        simpa only [show n-1+1=n by omega, show n-1+2=n+1 by omega] using ha (n-1)
      have h := h1 0
      rw [hm, e, mem_insert, mem_singleton] at h
      rcases h with h | h
      · have := hinj _ (by omega) _ (by omega) h; omega
      · exact h.symm
    | succ i ih =>
      have h := h1 (i+n+1)
      rw [ih.2, ha, mem_insert, mem_singleton] at h
      rw [show i.succ+n=i+n+1 by omega]
      exact ⟨ih.2, h.resolve_left (fun e => nei (i+n) (ih.1.trans e.symm))⟩
  exact ⟨⟨v,n,gap,rfl,fun i => (hp i).1,hinj,ha,nei⟩⟩

end Configuration
namespace Configuration
namespace Cycle
variable {G : Graph} {x : V} (c : Cycle G x)

def vertices := (range c.len).image c.v

theorem mod (i : ℕ) : c.v (i%c.len) = c.v i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < c.len
    · rw [Nat.mod_eq_of_lt h]
    · have hl := c.lo
      rw [Nat.mod_eq_sub_mod (by omega), ih _ (by omega),
          ← c.period (i-c.len), Nat.sub_add_cancel (by omega)]

theorem return_iff (i : ℕ) : c.v i = x ↔ c.len ∣ i := by
  rw [← c.mod i, Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => c.inj _ (Nat.mod_lt _ (by have := c.lo; omega)) _ (by have := c.lo; omega) (h.trans c.start.symm),
          fun h => (congrArg c.v h).trans c.start⟩

theorem mem (i) : c.v i ∈ c.vertices :=
  mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt _ (by have := c.lo; omega)), c.mod i⟩

theorem self_mem : x ∈ c.vertices := by simpa only [c.start] using c.mem 0

theorem card : c.vertices.card = c.len := by
  rw [vertices, card_image_iff.mpr _, card_range]
  intro i hi j hj; exact c.inj i (mem_range.mp hi) j (mem_range.mp hj)

theorem adj_start : G.adj x = {c.v (c.len-1), c.v 1} := by
  have hl := c.lo
  have e0 := c.period 0; rw [zero_add, c.start] at e0
  have e1 := c.period 1
  simpa only [show c.len-1+1=c.len by omega, show c.len-1+2=1+c.len by omega, e0,e1]
    using c.around (c.len-1)

theorem closed {y} (hy : y ∈ c.vertices) : G.adj y ⊆ c.vertices := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  cases i with
  | zero => rw [c.start, c.adj_start]; simp [insert_subset_iff, c.mem]
  | succ i => rw [c.around]; simp [insert_subset_iff, c.mem]

theorem sub {S : Finset V} (hs : x ∈ S) (hc : ∀ y ∈ S, G.adj y ⊆ S) : c.vertices ⊆ S := by
  have h (i) : c.v i ∈ S := by
    induction i with
    | zero => exact c.start.symm ▸ hs
    | succ i ih =>
      apply hc _ ih
      apply G.symm
      rw [c.around]; simp
  intro y hy; obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact h _

theorem len_eq {y} (d : Cycle G y) (hy : y ∈ c.vertices) : c.len = d.len := by
  have hdc := d.sub hy (fun _ h => c.closed h)
  have hx : x ∈ d.vertices := by
    by_contra h
    have hcd := c.sub (mem_sdiff.mpr ⟨mem_univ _, h⟩) (by
      intro y h z hz
      exact mem_sdiff.mpr ⟨mem_univ _, fun h' => (mem_sdiff.mp h).2 (d.closed h' (G.symm hz))⟩)
    exact (mem_sdiff.mp (hcd hy)).2 d.self_mem
  have hcd := c.sub hx (fun _ h => d.closed h)
  rw [← c.card, ← d.card, Subset.antisymm hcd hdc]

end Cycle

noncomputable def Graph.cyc (G : Graph) (x : V) := (G.hasCycle x).some
noncomputable def Graph.len (G : Graph) (x : V) := (G.cyc x).len

theorem Graph.neighbor_len (G : Graph) {x y} (h : y ∈ G.adj x) : G.len x = G.len y :=
  (G.cyc x).len_eq (G.cyc y) ((G.cyc x).closed (G.cyc x).self_mem h)

theorem Graph.card_dvd (G : Graph) (p : ℕ) (S : Finset V)
    (hs : ∀ x ∈ S, p ∣ G.len x) (hc : ∀ x ∈ S, G.adj x ⊆ S) : p ∣ S.card := by
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    let c := G.cyc x
    have hsub := c.sub hx hc
    have lt : (S \ c.vertices).card < S.card := by
      rw [card_sdiff_of_subset hsub, c.card]
      have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      have := c.lo
      omega
    have ih := G.card_dvd p (S \ c.vertices)
      (fun y h => hs _ (mem_sdiff.mp h).1) (by
        intro y h z hz
        exact mem_sdiff.mpr ⟨hc y (mem_sdiff.mp h).1 hz,
          fun hz' => (mem_sdiff.mp h).2 (c.closed hz' (G.symm hz))⟩)
    rw [← card_sdiff_add_card_eq_card hsub, c.card]
    exact dvd_add ih (hs x hx)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]; exact dvd_zero _
termination_by S.card

end Configuration

/- At 59 words each position occurs exactly 8 times. Thus points and words
   play interchangeable roles; on either side every vertex misses just
   two others. `gram` expresses this as BBᵀ = 7I + J − A. -/
open Finset
namespace Configuration

def Linear (R : V → Finset V) := ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1

theorem exchange {R T : V → Finset V} (h : ∀ x y, y ∈ R x ↔ x ∈ T y)
    (f : V → V → ℤ) : (∑ x, ∑ y ∈ R x, f x y) = ∑ y, ∑ x ∈ T y, f x y := by
  have hh (x) : R x = univ.filter (fun y => x ∈ T y) := by ext; simp [h]
  simp_rw [hh, sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter]
  simp

structure Plane where
  R : V → Finset V
  T : V → Finset V
  inc : ∀ x y, y ∈ R x ↔ x ∈ T y
  row : ∀ x, (R x).card = 8
  col : ∀ y, (T y).card = 8
  lin : Linear R
  dualLin : Linear T

lemma mkPlane (R : V → Finset V) (lin : Linear R) (reg : ∀ x, (R x).card = 8) :
    Nonempty Plane := by
  let T := fun y => univ.filter (fun x => y ∈ R x)
  have h (x y) : y ∈ R x ↔ x ∈ T y := by simp [T]
  have dual : Linear T := by
    intro y z hne
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    simp [T] at ha hb
    exact hne (card_le_one.mp (lin a b hab) _ (mem_inter.mpr ⟨ha.1,hb.1⟩)
      _ (mem_inter.mpr ⟨ha.2,hb.2⟩))
  have ht (y : V) : (T y).card ≤ 8 := by
    let u := fun x => (R x).erase y
    have hd : (↑(T y) : Set V).PairwiseDisjoint u := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro z hza hzb
      exact (mem_erase.mp hza).1 (card_le_one.mp (lin a b hab) _ (mem_inter.mpr
        ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
        (mem_inter.mpr ⟨(h a y).mpr ha, (h b y).mpr hb⟩))
    have hcard (x) (hx : x ∈ T y) : (u x).card = 7 := by
      rw [show u x = (R x).erase y from rfl, card_erase_of_mem ((h x y).mpr hx), reg]
    have hlt := card_le_univ ((T y).biUnion u)
    rw [card_biUnion hd, sum_congr rfl hcard, sum_const] at hlt
    simp [V] at hlt
    omega
  have sr := exchange h (fun _ _ => 1)
  simp [reg,V] at sr
  have heq : ∑ y, (T y).card = ∑ _y : V, 8 := by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast sr.symm
  exact ⟨⟨R,T,h,reg,fun y => (sum_eq_sum_iff_of_le (fun z _ => ht z)).mp heq y (mem_univ y),
    lin, dual⟩⟩

theorem plane_of_code (C : Finset (Finset V)) (hc : CWBounds.IsCode 59 14 8 C)
    (h : 59 ≤ C.card) : Nonempty Plane := by
  obtain ⟨D, hd, he⟩ := exists_subset_card_eq h
  let e : V ≃ D := (Fintype.equivFinOfCardEq (by simpa using he)).symm
  let R := fun i => (e i).val
  have hm i : R i ∈ C := hd (e i).property
  have hr i := hc.1 _ (hm i)
  apply mkPlane R _ hr
  intro a b hab
  have hne : R a ≠ R b := fun h => hab (e.injective (Subtype.ext h))
  have ht := (hc.2 _ (hm a) _ (hm b) hne).trans (card_union_le _ _)
  have h1 := card_sdiff_add_card_inter (R a) (R b)
  have h2 := card_sdiff_add_card_inter (R b) (R a)
  rw [inter_comm] at h2
  rw [hr] at h1 h2
  omega

namespace Plane
variable (P : Plane)

def dual : Plane := ⟨P.T,P.R,fun x y => (P.inc y x).symm,P.col,P.row,P.dualLin,P.lin⟩

def gap (x : V) := univ.filter (fun y => y ≠ x ∧ Disjoint (P.R x) (P.R y))

theorem mem_gap (x y) : y ∈ P.gap x ↔ y ≠ x ∧ Disjoint (P.R x) (P.R y) := by simp [gap]

def mul (f : V → ℤ) (x : V) := ∑ y ∈ P.R x, f y

theorem gram (f : V → ℤ) (x : V) :
    P.mul (P.dual.mul f) x = (∑ y, f y) + 7*f x - ∑ y ∈ P.gap x, f y := by
  calc
    _ = ∑ y, ∑ z ∈ P.R y, if z ∈ P.R x then f y else 0 := by
      rw [exchange P.inc]
      simp_rw [sum_ite_irrel, sum_const_zero]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
    _ = ∑ y, (f y + (if x = y then 7*f y else 0) - if y ∈ P.gap x then f y else 0) := by
      apply sum_congr rfl
      intro y _
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
      by_cases h : x = y
      · subst y; simp [P.row, mem_gap]; ring
      simp only [h, mem_gap, and_iff_right (Ne.symm h), ↓reduceIte, add_zero]
      by_cases hd : Disjoint (P.R x) (P.R y)
      · rw [ite_eq_left hd, disjoint_iff_inter_eq_empty.mp hd.symm]; simp
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr
        (mt disjoint_iff_inter_eq_empty.mpr (show ¬ Disjoint (P.R y) (P.R x) from fun e => hd e.symm)))
      have hu := P.lin y x (Ne.symm h)
      rw [ite_eq_right hd, show (P.R y ∩ P.R x).card = 1 by omega]; simp
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq, ← sum_filter]; simp

def G : Graph where
  adj := P.gap
  symm := by
    intro x y h; rw [P.mem_gap] at *; exact ⟨h.1.symm,h.2.symm⟩
  loop := by simp [mem_gap]
  two := by
    intro x
    have h := P.gram (fun _ => 1) x
    simp [mul,dual,P.col,P.row,V] at h
    omega

end Plane
end Configuration

/- Associativity of BBᵀB yields AB = BA' for the two leave graphs. In
   oriented cycles this gives the discrete wave equation. It holds also
   with step n: telescope first differences along the diagonals. In
   particular, moving along a cycle by the length of an incident cycle on
   the other side preserves incidence. -/
open Finset
namespace Configuration.Plane
variable (P : Plane)

def b (x y : V) : ℤ := if y ∈ P.R x then 1 else 0

theorem wave (x y : V) : ∑ z ∈ P.G.adj x, P.b z y = ∑ z ∈ P.dual.G.adj y, P.b x z := by
  let f := fun z => if y = z then (1:ℤ) else 0
  have hf (w) : P.mul f w = P.b w y := by rw [mul, show (∑ z ∈ P.R w, f z) = _ from
    sum_ite_eq (P.R w) y (fun _ => (1:ℤ))]; rfl
  have ht : (∑ w, P.mul f w) = 8 := by
    unfold mul; rw [exchange P.inc]; simp [f,P.col]
  have h := P.gram (P.mul f) x
  rw [ht] at h
  have h1 : P.dual.mul (P.mul f) = fun w => 1 + 7 * f w - if y ∈ P.dual.G.adj w then 1 else 0 := by
    ext w
    have h0 := P.dual.gram f w
    simp [f,G,dual,mul] at h0 ⊢
    exact h0
  have h2 : ∑ w ∈ P.R x, (if y ∈ P.dual.G.adj w then (1:ℤ) else 0) =
      ∑ z ∈ P.dual.G.adj y, P.b x z := by
    have he (w) : y ∈ P.dual.G.adj w ↔ w ∈ P.dual.G.adj y := ⟨P.dual.G.symm,P.dual.G.symm⟩
    simp only [he, b, sum_boole, filter_mem_eq_inter, inter_comm]
  rw [h1, mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, h2] at h
  simp only [sum_const, P.row, nsmul_eq_mul, Nat.cast_ofNat] at h
  simp_rw [← hf]
  change 8*1 + 7 * P.mul f x - _ = 8 + 7 * P.mul f x - ∑ z ∈ P.G.adj x, P.mul f z at h
  omega

lemma shift_lemma (a : ℕ → ℕ → ℤ)
    (step : ∀ i j, a i (j+1) + a (i+2) (j+1) = a (i+1) j + a (i+1) (j+2)) (n : ℕ) :
    a (n+n) n + a 0 n = a n (n+n) + a n 0 := by
  have d (m i j) : a (i+m+1) (j+1) - a (i+m) j = a (i+1) (j+m+1) - a i (j+m) := by
    induction m generalizing i j with
    | zero => simp
    | succ m ih =>
      have h := step (i+m) j
      have h' := ih i (j+1)
      rw [show j+1+m=j+m.succ by omega] at h'
      rw [show i+m.succ+1=i+m+2 by omega, show i+m.succ=i+m+1 by omega]
      simp only [Nat.succ_eq_add_one, show j+2=j+1+1 by omega] at *
      omega
  have e (l i j) : a (i+n+l) (j+l) - a (i+n) j = a (i+l) (j+n+l) - a i (j+n) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have h := d n (i+l) (j+l)
      rw [show i+l+n=i+n+l by omega, show j+l+n=j+n+l by omega] at h
      simp only [← Nat.add_assoc]
      omega
  have h := e n 0 0
  simp only [zero_add] at h
  omega

theorem shift {x y} (c : Cycle P.G x) (d : Cycle P.dual.G y) (n : ℕ) :
    P.b (c.v (n+n)) (d.v n) + P.b x (d.v n) = P.b (c.v n) (d.v (n+n)) + P.b (c.v n) y := by
  have he (i j) := P.wave (c.v (i+1)) (d.v (j+1))
  have h (i j) : P.b (c.v i) (d.v (j+1)) + P.b (c.v (i+2)) (d.v (j+1)) =
                 P.b (c.v (i+1)) (d.v j) + P.b (c.v (i+1)) (d.v (j+2)) := by
    simpa [c.around, d.around, c.apart i, d.apart j] using he i j
  simpa only [c.start,d.start] using shift_lemma (fun i j => P.b (c.v i) (d.v j)) h n

theorem moves {x y} (h : y ∈ P.R x) (n : ℕ) (hn : P.G.len x ∣ n) :
    (P.dual.G.cyc y).v n ∈ P.R x := by
  have he := P.shift (P.G.cyc x) (P.dual.G.cyc y) n
  rw [((P.G.cyc x).return_iff n).mpr hn,
      ((P.G.cyc x).return_iff (n+n)).mpr (dvd_add hn hn)] at he
  unfold b at he
  split_ifs at he <;> first | assumption | omega

theorem compare {x y} (h : y ∈ P.R x) :
    P.G.len x ∣ P.dual.G.len y ∨ P.dual.G.len y ∣ P.G.len x := by
  let m := P.G.len x
  let n := P.dual.G.len y
  let u := (P.G.cyc x).v n
  let v := (P.dual.G.cyc y).v m
  have hu : y ∈ P.R u := (P.inc _ _).mpr (P.dual.moves ((P.inc _ _).mp h) n (dvd_refl _))
  have hv : v ∈ P.R x := P.moves h m (dvd_refl _)
  have hm : P.G.len u = m := ((P.G.cyc x).len_eq (P.G.cyc u) ((P.G.cyc x).mem n)).symm
  have huv : v ∈ P.R u := P.moves hu m (dvd_of_eq hm)
  by_cases hx : u = x
  · exact Or.inl (((P.G.cyc x).return_iff _).mp hx)
  · exact Or.inr (((P.dual.G.cyc y).return_iff _).mp (card_le_one.mp (P.lin _ _ hx)
      _ (mem_inter.mpr ⟨huv,hv⟩) _ (mem_inter.mpr ⟨hu,h⟩)))

end Configuration.Plane

/- If p divides the length at x and all incident column lengths, there
   are at most 8 rows of length prime to p. Each meets x and two of them
   using the same column would meet again after shifting that column by
   the product of their lengths. This leaves few cases for a shortest
   cycle. Antipodes exclude lengths 4 and 8. -/
open Finset
namespace Configuration

theorem Graph.lo (G : Graph) (x : V) : 3 ≤ G.len x := (G.cyc x).lo

theorem Graph.hi (G : Graph) (x : V) : G.len x ≤ 59 := by
  simpa only [Graph.len,Cycle.card, card_univ, Fintype.card_fin] using card_le_card (subset_univ (G.cyc x).vertices)

namespace Plane
variable (P : Plane)

theorem meet {x y} (hne : y ≠ x) (hn : y ∉ P.G.adj x) : ∃ z ∈ P.R x, z ∈ P.R y := by
  have hd : ¬ Disjoint (P.R x) (P.R y) := fun h => hn ((P.mem_gap x y).mpr ⟨hne,h⟩)
  exact not_disjoint_iff.mp hd

theorem antipode (x : V) (k : ℕ) (hk : 2 ≤ k) (he : P.G.len x = k+k) :
    ∃ z, P.dual.G.len z ∣ k := by
  let c := P.G.cyc x
  have hel : c.len = k+k := he
  have hnx : c.v k ≠ x := by
    intro h
    have := c.inj k (by omega) 0 (by omega) (h.trans c.start.symm)
    omega
  have hn : c.v k ∉ P.G.adj x := by
    rw [c.adj_start, mem_insert, mem_singleton]
    rintro (h|h) <;> have := c.inj k (by omega) _ (by omega) h <;> omega
  obtain ⟨z,hz,hz'⟩ := P.meet hnx hn
  let d := P.dual.G.cyc z
  have hr : c.v (k+k) = x := (c.return_iff _).mpr (dvd_of_eq hel)
  have hz2 : d.v (k+k) = z := by
    have hlen := c.len_eq (P.G.cyc (c.v k)) (c.mem k)
    exact card_le_one.mp (P.lin _ _ hnx) _ (mem_inter.mpr
      ⟨P.moves hz' _ (dvd_of_eq (hlen.symm.trans hel)), P.moves hz _ (dvd_of_eq he)⟩)
      _ (mem_inter.mpr ⟨hz',hz⟩)
  have hs := P.shift c d k
  rw [hz2,hr] at hs
  have hd : d.v k ∈ P.R x := by
    unfold b at hs; split_ifs at hs <;> first | assumption | omega
  have hd' : d.v k ∈ P.R (c.v k) := by
    have ha (i j) : P.b (c.v i) (d.v (k+(j+1))) + P.b (c.v (i+2)) (d.v (k+(j+1))) =
        P.b (c.v (i+1)) (d.v (k+j)) + P.b (c.v (i+1)) (d.v (k+(j+2))) := by
      simpa [← Nat.add_assoc,c.around, d.around, c.apart i, d.apart (k+j)] using
        P.wave (c.v (i+1)) (d.v (k+j+1))
    have hha := shift_lemma (fun i j => P.b (c.v i) (d.v (k+j))) ha k
    have hdk : d.v (k+(k+k)) = d.v k := by
      have hks := (d.return_iff _).mp hz2
      rw [← d.mod, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hks, Nat.add_zero, Nat.mod_mod, d.mod]
    rw [hr,hz2,c.start,hdk,Nat.add_zero] at hha
    unfold b at hha; split_ifs at hha <;> first | assumption | omega
  exact ⟨z,(d.return_iff _).mp (card_le_one.mp (P.lin _ _ hnx) _
    (mem_inter.mpr ⟨hd',hd⟩) _ (mem_inter.mpr ⟨hz',hz⟩))⟩

theorem no4 (x : V) : P.G.len x ≠ 4 := by
  intro he
  obtain ⟨z,h⟩ := P.antipode x 2 (by decide) he
  have := Nat.le_of_dvd (by decide) h
  have := P.dual.G.lo z
  omega

theorem no8 (x : V) : P.G.len x ≠ 8 := by
  intro he
  obtain ⟨z,h⟩ := P.antipode x 4 (by decide) he
  have := Nat.le_of_dvd (by decide) h
  have := P.dual.G.lo z
  have := P.dual.no4 z
  have h3 : P.dual.G.len z ≠ 3 := by intro h'; rw [h'] at h; omega
  omega

theorem exception_set (x : V) {p : ℕ} (hp : p.Prime) (hx : p ∣ P.G.len x)
    (hcol : ∀ z ∈ P.R x, p ∣ P.dual.G.len z) :
    ∃ S : Finset V, S.card ≤ 8 ∧ p ∣ 59 - S.card ∧
      (∀ y ∈ S, ¬ p ∣ P.G.len y) ∧ (∀ y ∈ S, P.G.adj y ⊆ S) := by
  classical
  let S := univ.filter (fun y => ¬ p ∣ P.G.len y)
  have hS (y) : y ∈ S ↔ ¬ p ∣ P.G.len y := by simp [S]
  have he (y) (hy : y ∈ S) : ∃ z ∈ P.R x, z ∈ P.R y := by
    have hne : P.G.len x ≠ P.G.len y := fun h => (hS y).mp hy (h ▸ hx)
    exact P.meet (fun h => hne (congrArg _ h.symm)) (fun h => hne (P.G.neighbor_len h))
  have hc : S.card ≤ 8 := by
    choose! f hf hg using he
    have hi : Set.InjOn f ↑S := by
      intro y hy w hw h
      by_contra hne
      have ha := hg y hy
      have hb := hg w hw; rw [← h] at hb
      let k := P.G.len y * P.G.len w
      let d := P.dual.G.cyc (f y)
      have e : d.v k = f y := card_le_one.mp (P.lin _ _ hne) _ (mem_inter.mpr
        ⟨P.moves ha k (dvd_mul_right _ _), P.moves hb k (dvd_mul_left _ _)⟩) _ (mem_inter.mpr ⟨ha,hb⟩)
      have hpk : p ∣ k := dvd_trans (hcol _ (hf y hy)) ((d.return_iff _).mp e)
      exact (hp.dvd_mul.mp hpk).elim ((hS _).mp hy) ((hS _).mp hw)
    have hm : S.image f ⊆ P.R x := image_subset_iff.mpr (fun y hy => hf _ hy)
    rw [← P.row x, ← card_image_iff.mpr hi]
    exact card_le_card hm
  refine ⟨S,hc,?_,fun y => (hS y).mp,?_⟩
  · have hh := P.G.card_dvd p (univ \ S) (by simp [S]) (by
      intro y hy z hz
      simp [S, ← P.G.neighbor_len hz] at hy ⊢; exact hy)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hh
    exact hh
  · intro y hy z hz; rw [hS, ← P.G.neighbor_len hz]; exact (hS y).mp hy

lemma prime_column {p : ℕ} (hp : p.Prime) (x : V) (h : P.G.len x = p) :
    ∀ z ∈ P.R x, p ∣ P.dual.G.len z := by
  intro z hz
  have hcmp := P.compare hz
  rw [h] at hcmp
  rcases hcmp with e|e
  · exact e
  · have := P.dual.G.lo z
    exact dvd_of_eq (((Nat.dvd_prime hp).mp e).resolve_left (by omega)).symm

lemma has_small_cycle (S : Finset V) (hc : ∀ y ∈ S, P.G.adj y ⊆ S)
    (hs : 0 < S.card) : ∃ y ∈ S, P.G.len y = S.card ∨ P.G.len y + 3 ≤ S.card := by
  obtain ⟨y,hy⟩ := card_pos.mp hs
  let c := P.G.cyc y
  have sub := c.sub hy hc
  refine ⟨y,hy,?_⟩
  by_cases h : (S \ c.vertices).Nonempty
  · obtain ⟨z,hz⟩ := h
    have hsub := (P.G.cyc z).sub hz (by
      intro y h w hw
      exact mem_sdiff.mpr ⟨hc y (mem_sdiff.mp h).1 hw,
        fun h' => (mem_sdiff.mp h).2 (c.closed h' (P.G.symm hw))⟩)
    have hh := card_le_card hsub
    rw [Cycle.card,card_sdiff_of_subset sub,c.card] at hh
    have := (P.G.cyc z).lo
    change c.len = S.card ∨ c.len + 3 ≤ S.card
    omega
  · have h0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    have hh := card_sdiff_add_card_eq_card sub
    rw [h0,zero_add,c.card] at hh
    exact Or.inl hh

theorem no5 (x : V) : P.G.len x ≠ 5 := by
  intro h
  obtain ⟨S,hu,hd,_,hc⟩ := P.exception_set x (p:=5) (by decide) (dvd_of_eq h.symm)
    (P.prime_column (by decide) x h)
  obtain ⟨y,_,hy⟩ := P.has_small_cycle S hc (by omega)
  have := P.no4 y; have := P.G.lo y; omega

theorem noTriple (x : V) (hx : 3 ∣ P.G.len x) (hcol : ∀ z ∈ P.R x, 3 ∣ P.dual.G.len z) : False := by
  obtain ⟨S,hu,hd,hn,hc⟩ := P.exception_set x (p:=3) (by decide) hx hcol
  obtain ⟨y,hy,h⟩ := P.has_small_cycle S hc (by omega)
  have := hn y hy; have := P.no4 y; have := P.no5 y; have := P.no8 y; have := P.G.lo y; omega

theorem min_large (x : V) (h : ∀ y, P.G.len x ≤ P.G.len y) (h' : ∀ z, P.G.len x ≤ P.dual.G.len z) :
    P.G.len x = 59 := by
  have hc (z) (hz : z ∈ P.R x) : P.G.len x ∣ P.dual.G.len z := by
    rcases P.compare hz with e|e
    · exact e
    · exact dvd_of_eq (le_antisymm (h' z) (Nat.le_of_dvd (by have := P.G.lo x; omega) e))
  by_contra hn
  have hlo := P.G.lo x
  have hhi := P.G.hi x
  let p := (P.G.len x).minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hd : p ∣ P.G.len x := Nat.minFac_dvd _
  have hnd : ¬p ∣ 59 := by
    intro he
    have := (Nat.dvd_prime (by decide : Nat.Prime 59)).mp he
    have := hp.one_lt
    have := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨S,hu,hd',_,hc'⟩ := P.exception_set x hp hd (fun z hz => dvd_trans hd (hc z hz))
  obtain ⟨y,_,hy⟩ := P.has_small_cycle S hc' (by
    by_contra h0; rw [show S.card = 0 by omega] at hd'; exact hnd hd')
  have hxy := h y
  have := P.no4 x; have := P.no5 x; have := P.no8 x
  have h3 : ¬ 3 ∣ P.G.len x := fun e => P.noTriple x e (fun z hz => dvd_trans e (hc z hz))
  have hx : P.G.len x = 7 := by omega
  rw [hx] at hd
  have hp7 : p = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd).resolve_left hp.ne_one
  rw [hp7] at hd'; omega

theorem large (x : V) : P.G.len x = 59 := by
  obtain ⟨y,_,hy⟩ := exists_min_image univ P.G.len univ_nonempty
  obtain ⟨z,_,hz⟩ := exists_min_image univ P.dual.G.len univ_nonempty
  rcases le_total (P.G.len y) (P.dual.G.len z) with h|h
  · have hh := P.min_large y (fun w => hy _ (mem_univ w)) (fun w => h.trans (hz _ (mem_univ w)))
    have := hy x (mem_univ _); have := P.G.hi x; omega
  · have hh := P.dual.min_large z (fun w => hz _ (mem_univ w)) (fun w => h.trans (hy _ (mem_univ w)))
    have := hy x (mem_univ _); have := P.G.hi x; omega

end Plane
end Configuration

/- Arithmetic obstruction at the prime 353. The recurrence
   s(i+2) = 7s(i+1) − s(i) closes up mod 353 after 59 steps. The two
   endpoint defects over the integers are 353 D0 and 353 D1. The
   resulting quadratic form after dividing by 353 is anisotropic mod 353. -/
open Finset
namespace Configuration

def coeff (n : ℕ) : ℤ × ℤ := Nat.rec (0,1) (fun _ p => (p.2,7*p.2-p.1)) n

def seq (a b : ℤ) (n : ℕ) := ((coeff n).2-7*(coeff n).1)*a + (coeff n).1*b

lemma seq0 (a b : ℤ) : seq a b 0 = a := by simp [seq,coeff]
lemma seq1 (a b : ℤ) : seq a b 1 = b := by simp [seq,coeff]
lemma seq2 (a b : ℤ) (n : ℕ) : seq a b (n+2) = 7*seq a b (n+1)-seq a b n := by
  have h i : coeff (i+1) = ((coeff i).2,7*(coeff i).2-(coeff i).1) := rfl
  unfold seq; rw [h (n+1), h n]; ring

def D0 (a b : ℤ) := 188278623581882476486774133878383377908908023*a -
                   1290480884095364906458495319548976388549462618*b

def D1 (a b : ℤ) := -1290480884095364906458495319548976388549462618*a +
                   8845087565085671868722693102964451341937330303*b

set_option maxRecDepth 2048 in
theorem coeff58 : coeff 58 = (455539752085663811979848847800788665157960304153,
                                3122315910475242169659110665346451323703877596959) := by
  decide +kernel

lemma seq58 (a b : ℤ) : seq a b 58 = 7*a-b-353*D0 a b := by
  unfold seq D0; rw [coeff58]; ring

lemma seq59 (a b : ℤ) : seq a b 59 = a + 353*D1 a b := by
  have h : coeff 59 = ((coeff 58).2,7*(coeff 58).2-(coeff 58).1) := rfl
  unfold seq D1; rw [h,coeff58]; ring

local instance : Fact (Nat.Prime 353) := ⟨by norm_num⟩

lemma notSquare (a b : ZMod 353) (h : a^2 - 7*a*b + b^2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp [hb] at h; exact ⟨h,hb⟩
  have he : (2*a - 7*b)^2 = 45*b^2 := by linear_combination 4*h
  have hn : (45 : ZMod 353)^176 ≠ 1 := by decide +kernel
  have hc : (2*a - 7*b) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at he
    exact mul_ne_zero (by decide : (45 : ZMod 353) ≠ 0) (pow_ne_zero 2 hb) he.symm
  have hf := congrArg (fun z => z^176) he
  change ((2*a-7*b)^2)^176 = (45*b^2)^176 at hf
  rw [mul_pow, ← pow_mul, ← pow_mul,ZMod.pow_card_sub_one_eq_one hc,
      ZMod.pow_card_sub_one_eq_one hb, mul_one] at hf
  exact False.elim (hn hf.symm)

lemma obstruction (a b : ℤ) (h : 353 ∣ a*D0 a b + seq a b 58*D1 a b) :
    353 ∣ a ∧ 353 ∣ b := by
  have hp : Prime (353 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 353)
  let Q := a^2 - 7*a*b + b^2
  have he : 353 ∣ 69*Q := by
    have hid : 69*Q = a*D0 a b + seq a b 58*D1 a b +
        353*(D0 a b * D1 a b + 25056905283528815492132275079219408900672324*Q) := by
      rw [seq58]; unfold Q D0 D1; ring
    rw [hid]; exact dvd_add h (dvd_mul_right _ _)
  have hq : 353 ∣ Q := (hp.dvd_mul.mp he).resolve_left (by decide)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd Q 353).mpr hq
  unfold Q at hz; push_cast at hz
  have hn := notSquare _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 353).mp hn.1,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ 353).mp hn.2⟩

lemma seq_div {a b : ℤ} (ha : 353 ∣ a) (hb : 353 ∣ b) (i) : 353 ∣ seq a b i :=
  dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

end Configuration

/- Any mod-353 kernel vector of Bᵀ obeys the recurrence along the cycle.
   Lift it to an exact recurrence with initial values a,b. Then its Gram
   quadratic form must vanish mod 353², forcing a,b to vanish mod 353.
   Thus both Bᵀ and B have trivial kernel mod 353. But BBᵀ has a nonzero
   kernel vector by the recurrence itself. -/
open Finset
namespace Configuration.Plane
variable (P : Plane)

noncomputable def c := P.G.cyc 0
noncomputable def v := P.c.v

lemma cl : P.c.len = 59 := P.large 0
lemma vi {i j} (hi : i < 59) (hj : j < 59) : P.v i = P.v j → i = j :=
  P.c.inj i (by rw [P.cl]; exact hi) j (by rw [P.cl]; exact hj)

lemma coord (x : V) : ∃ i < 59, P.v i = x := by
  have he : P.c.vertices = univ := eq_univ_of_card _ (by rw [Cycle.card,P.cl]; rfl)
  have hm : x ∈ P.c.vertices := by rw [he]; exact mem_univ _
  obtain ⟨i,hi,h⟩ := mem_image.mp hm
  exact ⟨i,P.cl ▸ mem_range.mp hi,h⟩

noncomputable def lift (a b : ℤ) (x : V) := seq a b (P.coord x).choose

lemma lift_v (a b : ℤ) {i : ℕ} (hi : i < 59) : P.lift a b (P.v i) = seq a b i := by
  unfold lift
  have h := (P.coord (P.v i)).choose_spec
  rw [P.vi h.1 hi h.2]

def defect (f : V → ℤ) (x : V) := 7 * f x - ∑ y ∈ P.G.adj x, f y

theorem def_step (f : V → ℤ) (i) : P.defect f (P.v (i+1)) =
    7*f (P.v (i+1)) - (f (P.v i) + f (P.v (i+2))) := by
  simp [defect,v,P.c.around,P.c.apart i]

theorem def_lift (a b : ℤ) (x : V) : P.defect (P.lift a b) x =
    (if P.v 0 = x then 353*D0 a b else 0) + (if P.v 58 = x then 353*D1 a b else 0) := by
  obtain ⟨i,hi,rfl⟩ := P.coord x
  have hne : P.v 0 ≠ P.v 58 := fun h => absurd (P.vi (by decide) (by decide) h) (by decide)
  by_cases h0 : i = 0
  · subst i
    have hg : P.G.adj (P.v 0) = {P.v 58,P.v 1} := by
      change P.G.adj (P.c.v 0) = _
      rw [P.c.start, P.c.adj_start, P.cl]; rfl
    have h1 : P.v 58 ≠ P.v 1 := fun h => absurd (P.vi (by decide) (by decide) h) (by decide)
    rw [defect, hg, sum_pair h1, P.lift_v a b (by decide : 0 < 59),
        P.lift_v a b (by decide : 58 < 59), P.lift_v a b (by decide : 1 < 59),seq0,seq58,seq1]
    simp [hne.symm]; ring
  by_cases h58 : i = 58
  · subst i
    have hr : P.v 59 = P.v 0 := by
      have h := P.c.period 0; rw [P.cl,zero_add] at h; exact h
    have h := P.def_step (P.lift a b) 57
    change P.defect (P.lift a b) (P.v 58) = 7*P.lift a b (P.v 58) -
      (P.lift a b (P.v 57) + P.lift a b (P.v 59)) at h
    rw [h,hr,P.lift_v a b (by decide : 58 < 59), P.lift_v a b (by decide : 57 < 59),
      P.lift_v a b (by decide : 0 < 59),seq0]
    simp [hne]; linarith [seq2 a b 57,seq59 a b]
  have hn0 : P.v 0 ≠ P.v i := fun h => h0 (P.vi (by decide) hi h).symm
  have hn58 : P.v 58 ≠ P.v i := fun h => h58 (P.vi (by decide) hi h).symm
  simp only [hn0,hn58,↓reduceIte, add_zero]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [P.def_step, P.lift_v a b hi, P.lift_v a b (by omega : j < 59),
    P.lift_v a b (by omega : j+2 < 59),seq2]
  ring

theorem def_lift_div (a b : ℤ) (x) : 353 ∣ P.defect (P.lift a b) x := by
  rw [P.def_lift]; split_ifs <;> simp [dvd_add]

theorem def_sum (f : V → ℤ) : ∑ x, P.defect f x = 5*∑ x, f x := by
  have he (x y) : y ∈ P.G.adj x ↔ x ∈ P.G.adj y := ⟨P.G.symm,P.G.symm⟩
  simp only [defect,sum_sub_distrib,← mul_sum]
  rw [exchange he (fun _ y => f y)]
  simp [P.G.two, ← mul_sum]; ring

theorem sum_lift (a b : ℤ) : 353 ∣ ∑ x, P.lift a b x := by
  have h : 353 ∣ ∑ x, P.defect (P.lift a b) x := dvd_sum (fun x _ => P.def_lift_div a b x)
  rw [P.def_sum] at h
  omega

theorem gram_lift (a b : ℤ) (x) : 353 ∣ P.mul (P.dual.mul (P.lift a b)) x := by
  rw [P.gram,add_sub_assoc]; exact dvd_add (P.sum_lift a b) (P.def_lift_div a b x)

theorem kernel_def {f : V → ℤ} (h : ∀ z, 353 ∣ P.dual.mul f z) : ∀ x, 353 ∣ P.defect f x := by
  have ht : 353 ∣ ∑ z, P.dual.mul f z := dvd_sum (fun z _ => h z)
  have he : (∑ z, P.dual.mul f z) = 8*∑ x, f x := by
    change (∑ z, ∑ x ∈ P.T z, f x) = _
    rw [← exchange P.inc (fun x _ => f x)]; simp [P.row, ← mul_sum]
  rw [he] at ht
  have hd : 353 ∣ ∑ x, f x := by omega
  intro x
  have hg : 353 ∣ P.mul (P.dual.mul f) x := dvd_sum (fun z _ => h z)
  rw [P.gram,add_sub_assoc] at hg
  exact (dvd_add_right hd).mp hg

theorem kernel_lift {f : V → ℤ} (h : ∀ z, 353 ∣ P.dual.mul f z) :
    ∃ a b, ∀ x, 353 ∣ f x - P.lift a b x := by
  let a := f (P.v 0)
  let b := f (P.v 1)
  have he (i) : 353 ∣ f (P.v i) - seq a b i ∧ 353 ∣ f (P.v (i+1)) - seq a b (i+1) := by
    induction i with
    | zero => simp [seq0,seq1,a,b]
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      have hd := P.kernel_def h (P.v (i+1))
      rw [P.def_step] at hd
      change 353 ∣ f (P.v (i+2)) - seq a b (i+2)
      rw [seq2]
      omega
  refine ⟨a,b,?_⟩
  intro x
  obtain ⟨i,hi,rfl⟩ := P.coord x
  rw [P.lift_v _ _ hi]; exact (he i).1

theorem energy (f : V → ℤ) :
    (∑ z, P.dual.mul f z * P.dual.mul f z) = (∑ x, f x) * (∑ x, f x) + ∑ x, f x * P.defect f x := by
  calc
    _ = ∑ x, f x * P.mul (P.dual.mul f) x := by
      calc
        _ = ∑ z, ∑ x ∈ P.T z, f x * P.dual.mul f z :=
          sum_congr rfl (fun z _ => sum_mul _ _ _)
        _ = _ := by
          rw [← exchange P.inc (fun x z => f x * P.dual.mul f z)]
          exact sum_congr rfl (fun x _ => (mul_sum _ _ _).symm)
    _ = _ := by
      simp_rw [P.gram,add_sub_assoc,mul_add, sum_add_distrib,defect]
      rw [sum_mul]; rfl


theorem energy_lift (a b : ℤ) :
    (∑ x, P.lift a b x * P.defect (P.lift a b) x) =
      353 * (a*D0 a b + seq a b 58*D1 a b) := by
  simp only [P.def_lift, mul_add,mul_ite,mul_zero, sum_add_distrib, sum_ite_eq,
    mem_univ, ↓reduceIte, P.lift_v a b (by decide : 0 < 59), seq0,
    P.lift_v a b (by decide : 58 < 59)]
  ring

theorem kernel {f : V → ℤ} (h : ∀ z, 353 ∣ P.dual.mul f z) : ∀ x, 353 ∣ f x := by
  obtain ⟨a,b,he⟩ := P.kernel_lift h
  have hm (z) : 353 ∣ P.dual.mul (P.lift a b) z := by
    have he' : 353 ∣ ∑ x ∈ P.dual.R z, (f x - P.lift a b x) := dvd_sum (fun x _ => he x)
    rw [sum_sub_distrib] at he'
    exact (dvd_sub_right (h z)).mp he'
  have ht := P.energy (P.lift a b)
  rw [P.energy_lift] at ht
  have hd : 353 * 353 ∣ ∑ z, P.dual.mul (P.lift a b) z * P.dual.mul (P.lift a b) z :=
    dvd_sum (fun z _ => mul_dvd_mul (hm z) (hm z))
  rw [ht] at hd
  have hq := (dvd_add_right (mul_dvd_mul (P.sum_lift a b) (P.sum_lift a b))).mp hd
  obtain ⟨ha,hb⟩ := obstruction a b (by omega)
  intro x
  exact (dvd_sub_left (show 353 ∣ P.lift a b x from seq_div ha hb _)).mp (he x)

include P in
theorem impossible : False := by
  have h := P.dual.kernel (P.gram_lift 1 0)
  have hh := P.kernel h (P.v 0)
  rw [P.lift_v _ _ (by decide : 0 < 59),seq0] at hh
  omega

end Configuration.Plane


end

section
-- Base58

open Finset
namespace P58
abbrev Pt := Fin 59
abbrev Row := Fin 58
structure Design where
  R : Row → Finset Pt
  T : Pt → Finset Row
  inc : ∀ x y, y ∈ R x ↔ x ∈ T y
  row : ∀ x, (R x).card = 8
  col : ∀ y, (T y).card ≤ 8
  lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1
  dualLin : ∀ x y, x ≠ y → (T x ∩ T y).card ≤ 1
namespace Design
variable (P : Design)
def gap (i : Pt) := univ.filter (fun j => i ≠ j ∧ Disjoint (P.T i) (P.T j))
def d (i : Pt) := 8 - (P.T i).card
def low := univ.filter (fun i => 0 < P.d i)
def high := univ \ P.low
def iso := P.high.filter (fun i => P.gap i ⊆ P.low)
def M : Matrix Pt Pt ℚ := Matrix.of (fun i j => (if i = j then 7 - (P.d i : ℚ) else if j ∈ P.gap i then -1 else 0) + (P.d i : ℚ)*P.d j/6)
end Design
end P58

end

section
-- Stats58

open Finset
namespace P58.Design
variable (P : Design)

theorem symm_gap (i j : Pt) : i ∈ P.gap j ↔ j ∈ P.gap i := by
  simp [gap, ne_comm, disjoint_comm]

theorem sum_d : ∑ i, P.d i = 8 := by
  have h : ∑ i, (P.T i).card = ∑ x, (P.R x).card := by
    have hf i : P.T i = univ.filter fun x => i ∈ P.R x := by ext; simp [P.inc]
    simp_rw [hf, card_filter]
    rw [sum_comm]
    simp
  simp [P.row, Row] at h
  have hx (i) : P.d i + (P.T i).card = 8 := Nat.sub_add_cancel (P.col i)
  have e := sum_congr (s₁ := univ) rfl (fun i _ => hx i)
  rw [sum_add_distrib, h] at e
  simp [Pt] at e
  omega

theorem card_gap (i : Pt) : (P.gap i).card = 2 + 7 * P.d i := by
  let F (x) := (P.R x).erase i
  have hd : (↑(P.T i) : Set Row).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hza hzb
    exact (mem_erase.mp hza).1 (card_le_one.mp (P.lin a b hab) _ (mem_inter.mpr
      ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
      (mem_inter.mpr ⟨(P.inc a i).mpr ha, (P.inc b i).mpr hb⟩))
  have hc (x) (hx : x ∈ P.T i) : (F x).card = 7 := by
    rw [show F x = (P.R x).erase i from rfl, card_erase_of_mem ((P.inc x i).mpr hx), P.row]
  have he : P.gap i = (univ.erase i) \ (P.T i).biUnion F := by
    ext j
    by_cases h : i = j
    · simp [h, gap]
    · simp [gap, h, Ne.symm h, F, P.inc, disjoint_left]
  have hl : (P.T i).biUnion F ⊆ univ.erase i := by
    intro j hj
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
  rw [he, card_sdiff_of_subset hl, card_biUnion hd, sum_congr rfl hc, sum_const]
  have := P.col i
  simp [Pt, d]
  omega
end P58.Design

end

section
-- Profiles58

open Finset
namespace P58.Design
variable (P : Design)

def u (i j : Pt) := (P.iso ∩ P.gap i ∩ P.gap j).card
def p (i j : Pt) := ∑ x ∈ P.high ∩ P.gap i, (P.high ∩ P.gap j ∩ P.gap x).card

private theorem highTwo {x : Pt} (hx : x ∈ P.high) : (P.gap x).card = 2 := by
  have hz : P.d x = 0 := by simpa [high, low] using hx
  rw [P.card_gap, hz]

private theorem gapSum (S U : Finset Pt) :
    ∑ j ∈ U, (S ∩ P.gap j).card = ∑ x ∈ S, (U ∩ P.gap x).card := by
  have e (T : Finset Pt) (i) : (T ∩ P.gap i).card = ∑ x ∈ T, if x ∈ P.gap i then 1 else 0 := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro j _
  simp only [P.symm_gap x j]

theorem usymm (i j : Pt) : P.u i j = P.u j i := by
  unfold u; rw [inter_assoc, inter_comm (P.gap i), ← inter_assoc]

theorem psymm (i j : Pt) : P.p i j = P.p j i := P.gapSum _ _

theorem peven (i : Pt) : Even (P.p i i) := by
  let S := P.high ∩ P.gap i
  let f (x y : Pt) := if y ∈ P.gap x ∧ x < y then 1 else 0
  refine ⟨∑ x ∈ S, ∑ y ∈ S, f x y, ?_⟩
  change (∑ x ∈ S, (S ∩ P.gap x).card) = _
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have e : (S ∩ P.gap x) = S.filter fun y => y ∈ P.gap x := by ext; simp
  rw [e, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy x y with h|h|h
  · simp [f, h, not_lt.mpr h.le]
  · simp [f, h, gap]
  · simp [f, h, not_lt.mpr h.le, P.symm_gap x y]

theorem common {i j : Pt} (hi : i ∈ P.low) (hj : j ∈ P.low) (ne : i ≠ j) :
    (P.high ∩ P.gap i ∩ P.gap j).card = P.u i j := by
  unfold u
  congr 1
  ext x
  simp only [mem_inter, iso, mem_filter]
  constructor
  · rintro ⟨⟨hx,hxi⟩,hxj⟩
    have he : {i,j} = P.gap x := eq_of_subset_of_card_le
      (by simp [insert_subset_iff, (P.symm_gap _ _).mp hxi, (P.symm_gap _ _).mp hxj])
      (by simp [P.highTwo hx, ne])
    exact ⟨⟨⟨hx, by rw [← he]; simp [insert_subset_iff, hi, hj]⟩, hxi⟩, hxj⟩
  · rintro ⟨⟨⟨hx,_⟩,hxi⟩,hxj⟩
    exact ⟨⟨hx,hxi⟩,hxj⟩

private theorem udiag (i) : P.u i i = (P.iso ∩ P.gap i).card := by simp [u]

theorem usum (i) : ∑ j ∈ P.low, P.u i j = 2 * P.u i i := by
  rw [P.udiag]
  unfold u
  rw [P.gapSum, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  obtain ⟨h, hs⟩ := mem_filter.mp (mem_inter.mp hx).1
  rw [inter_eq_right.mpr hs, P.highTwo h]

private theorem matchedOne (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1)
    {x : Pt} (hx : x ∈ P.high) (hn : x ∉ P.iso) :
    (P.high ∩ P.gap x).card = 1 ∧ (P.low ∩ P.gap x).card = 1 := by
  have ha : ¬ P.gap x ⊆ P.low := fun e => hn (mem_filter.mpr ⟨hx,e⟩)
  obtain ⟨y,hy,yl⟩ := not_subset.mp ha
  have hu := h x hx
  have hv := card_pos.mpr (show (P.gap x ∩ P.high).Nonempty from
    ⟨y,mem_inter.mpr ⟨hy, mem_sdiff.mpr ⟨mem_univ _,yl⟩⟩⟩)
  have he : P.gap x ∩ P.high = P.gap x \ P.low := by ext; simp [high]
  have hs := card_inter_add_card_sdiff (P.gap x) P.low
  rw [← he, P.highTwo hx] at hs
  rw [inter_comm, inter_comm P.low]
  omega

theorem psum (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) (i) :
    (∑ j ∈ P.low, P.p i j) + P.u i i = (P.high ∩ P.gap i).card := by
  have hu : P.u i i = ∑ x ∈ P.high ∩ P.gap i, if x ∈ P.iso then 1 else 0 := by
    rw [P.udiag, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext x
    simp [iso, and_assoc, and_comm, and_left_comm]
  unfold p
  rw [sum_comm, hu, ← sum_add_distrib, show (P.high ∩ P.gap i).card = ∑ _x ∈ P.high ∩ P.gap i, 1 by simp]
  apply sum_congr rfl
  intro x hx
  have hx' := (mem_inter.mp hx).1
  simp_rw [inter_right_comm P.high _ (P.gap x)]
  rw [P.gapSum]
  by_cases his : x ∈ P.iso
  · have he : P.high ∩ P.gap x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (mem_sdiff.mp (mem_inter.mp hy).1).2 ((mem_filter.mp his).2 (mem_inter.mp hy).2)
    simp [he, his]
  simp only [his, ↓reduceIte, add_zero]
  have he (y) (hy : y ∈ P.high ∩ P.gap x) : (P.low ∩ P.gap y).card = 1 := by
    apply (P.matchedOne h (mem_inter.mp hy).1 _).2
    intro hyi
    exact (mem_sdiff.mp hx').2 ((mem_filter.mp hyi).2 ((P.symm_gap y x).mp (mem_inter.mp hy).2))
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_one, (P.matchedOne h hx' his).1]
end P58.Design

end

section
-- Matching58

/-! With few low columns the leave on high columns is a matching.
The isolated vertices in this matching are also sparse. -/
open Finset
namespace P58.Design
variable (P : Design)

private theorem mh_high (i : Pt) : i ∈ P.high ↔ (P.T i).card = 8 := by
  have := P.col i
  simp [high, low, d]
  omega

private theorem mh_swap (A : Finset Row) (B : Finset Pt) :
    ∑ x ∈ A, (B ∩ P.R x).card = ∑ i ∈ B, (A ∩ P.T i).card := by
  simp_rw [← filter_mem_eq_inter, card_filter, P.inc]
  rw [sum_comm]

private theorem mh_avoid {α β : Type} [DecidableEq β] (F : α → Finset β) (A : Finset α)
    (B : Finset β) (h : ∀ x ∈ A, (B ∩ F x).card ≤ 1) :
    (A.filter (fun x => Disjoint B (F x))).card + ∑ x ∈ A, (B ∩ F x).card = A.card := by
  rw [card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ A, 1 := by
      apply sum_congr rfl
      intro x hx
      split
      · rename_i h'
        rw [disjoint_iff_inter_eq_empty.mp h', card_empty, add_zero]
      · rename_i h'
        have he : 0 < (B ∩ F x).card := card_pos.mpr <| by
          obtain ⟨i, hi, hj⟩ := not_disjoint_iff.mp h'
          exact ⟨i, mem_inter.mpr ⟨hi,hj⟩⟩
        have := h x hx
        omega
    _ = A.card := by simp

theorem twoGapHigh {i : Pt} (hi : i ∈ P.high) : (P.gap i).card = 2 := by
  have hh := (P.mh_high i).mp hi
  have h := mh_avoid P.T (univ.erase i) (P.T i)
    (fun j hj => P.dualLin i j (mem_erase.mp hj).1.symm)
  have he : (univ.erase i).filter (fun j => Disjoint (P.T i) (P.T j)) = P.gap i := by
    ext j; simp [gap, ne_comm]
  have hd (x) (hx : x ∈ P.T i) : (univ.erase i ∩ P.R x).card = 7 := by
    rw [show univ.erase i ∩ P.R x = (P.R x).erase i by ext; simp, card_erase_of_mem ((P.inc x i).mpr hx), P.row]
  rw [he, ← P.mh_swap, sum_congr rfl hd, card_erase_of_mem (mem_univ i)] at h
  simp [Pt,hh] at h
  omega

def pureRows := univ.filter (fun x => Disjoint P.low (P.R x))

private theorem mh_pure {x : Row} (hx : x ∈ P.pureRows) {i : Pt} (hi : i ∈ P.R x) :
    i ∈ P.high := by
  exact mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp (mem_filter.mp hx).2 h hi⟩

theorem matePure {x : Row} (hx : x ∈ P.pureRows) :
    ∃ y, Disjoint (P.R x) (P.R y) ∧ ∀ z, Disjoint (P.R x) (P.R z) → z = y := by
  have h := mh_avoid P.R (univ.erase x) (P.R x)
    (fun y hy => P.lin x y (mem_erase.mp hy).1.symm)
  have hd (i) (hi : i ∈ P.R x) : (univ.erase x ∩ P.T i).card = 7 := by
    rw [show univ.erase x ∩ P.T i = (P.T i).erase x by ext; simp, card_erase_of_mem ((P.inc x i).mp hi), (P.mh_high i).mp (P.mh_pure hx hi)]
  rw [P.mh_swap, sum_congr rfl hd, card_erase_of_mem (mem_univ x)] at h
  simp only [sum_const, smul_eq_mul, P.row] at h
  have hu : (univ : Finset Row).card = 58 := by simp [Row]
  rw [hu] at h
  have hyc := Nat.add_right_cancel (show _ + 8 * 7 = 1 + 8 * 7 from h)
  obtain ⟨y,hy⟩ := card_eq_one.mp hyc
  refine ⟨y, (mem_filter.mp (hy.symm ▸ mem_singleton_self y : y ∈ (univ.erase x).filter (fun z => Disjoint (P.R x) (P.R z)))).2, ?_⟩
  intro z hz
  have hn : z ≠ x := by
    rintro rfl
    have : P.R z = ∅ := by simpa using hz
    have := P.row z
    simp_all
  exact mem_singleton.mp (show z ∈ ({y} : Finset Row) by rw [← hy]; exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem_univ _⟩,hz⟩)

/-- Off a row, the number of rows through a high point avoiding the row
is the number of points on it missed by that high point. -/
theorem avoidEq {i : Pt} (hi : i ∈ P.high) {x : Row} (hx : i ∉ P.R x) :
    ((P.T i).filter (fun y => Disjoint (P.R x) (P.R y))).card = (P.gap i ∩ P.R x).card := by
  have h := mh_avoid P.R (P.T i) (P.R x)
    (fun y hy => P.lin x y (by rintro rfl; exact hx ((P.inc _ _).mpr hy)))
  have h' := mh_avoid P.T (P.R x) (P.T i)
    (fun j hj => P.dualLin i j (by rintro rfl; contradiction))
  have he : (P.R x).filter (fun j => Disjoint (P.T i) (P.T j)) = P.gap i ∩ P.R x := by
    ext j
    simp [gap, and_comm, and_left_comm]
    grind
  rw [he, P.row] at h'
  rw [P.mh_swap, (P.mh_high i).mp hi] at h
  omega

/-- High points lie on many pure rows, more if isolated. -/
theorem pureThrough {i : Pt} (hi : i ∈ P.high) :
    (P.gap i ∩ P.low).card + 8 ≤ (P.pureRows ∩ P.T i).card + P.low.card := by
  have he : P.pureRows ∩ P.T i = (P.T i).filter (fun x => Disjoint P.low (P.R x)) := by
    ext; simp [pureRows,and_comm]
  have hi' := (mem_sdiff.mp hi).2
  have h := mh_avoid P.T P.low (P.T i)
    (fun j hj => P.dualLin i j (by rintro rfl; contradiction))
  have hs : P.low.filter (fun j => Disjoint (P.T i) (P.T j)) = P.gap i ∩ P.low := by
    ext j; simp [gap]; grind
  rw [hs, ← P.mh_swap] at h
  have hb : 8 ≤ ((P.T i).filter (fun x => Disjoint P.low (P.R x))).card + ∑ x ∈ P.T i, (P.low ∩ P.R x).card := by
    rw [card_filter, ← sum_add_distrib, ← (P.mh_high i).mp hi]
    calc
      _ = ∑ _x ∈ P.T i, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        split
        · omega
        · rename_i hn
          obtain ⟨j,hj,hk⟩ := not_disjoint_iff.mp hn
          exact le_add_left (card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,hk⟩⟩)
  rw [he]
  omega

/-- Every high point missed by a point on a pure row lies on its mate. -/
theorem missedOnMate {x y : Row} (hx : x ∈ P.pureRows) (hy : Disjoint (P.R x) (P.R y))
    {i j : Pt} (hi : i ∈ P.R x) (hj : j ∈ P.gap i ∩ P.high) : j ∈ P.R y := by
  obtain ⟨hg,hh⟩ := mem_inter.mp hj
  obtain ⟨hn,hd⟩ := (mem_filter.mp hg).2
  have hno : j ∉ P.R x := fun h => disjoint_left.mp hd ((P.inc _ _).mp hi) ((P.inc _ _).mp h)
  have hp : 0 < (P.gap j ∩ P.R x).card := card_pos.mpr ⟨i,mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hn.symm,hd.symm⟩, hi⟩⟩
  rw [← P.avoidEq hh hno] at hp
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨w,_,hw⟩ := P.matePure hx
  have he := (hw z (mem_filter.mp hz).2).trans (hw y hy).symm
  rw [← he]
  exact (P.inc z j).mpr (mem_filter.mp hz).1

/-- Two high neighbours would force the same mate for all the pure rows
through i, yet i misses just two points on that mate. -/
theorem highMatch (hm : P.low.card ≤ 5) : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1 := by
  intro i hi
  by_contra! hbad
  have h := P.pureThrough hi
  have h3 : 3 ≤ (P.pureRows ∩ P.T i).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P.pureRows ∩ P.T i).card by omega)
  obtain ⟨hxp,hxt⟩ := mem_inter.mp hx
  obtain ⟨y,hy,_⟩ := P.matePure hxp
  have hs : P.gap i ∩ P.high ⊆ P.R y := fun _ hj => P.missedOnMate hxp hy ((P.inc x i).mpr hxt) hj
  have hno : i ∉ P.R y := disjoint_left.mp hy ((P.inc x i).mpr hxt)
  have hsub : P.pureRows ∩ P.T i ⊆ (P.T i).filter (fun z => Disjoint (P.R y) (P.R z)) := by
    intro z hz
    obtain ⟨hzp,hzt⟩ := mem_inter.mp hz
    obtain ⟨w,hw,_⟩ := P.matePure hzp
    have he : w = y := by
      by_contra hn
      have hsub' : P.gap i ∩ P.high ⊆ P.R w ∩ P.R y := fun _ hj =>
        mem_inter.mpr ⟨P.missedOnMate hzp hw ((P.inc z i).mpr hzt) hj, hs hj⟩
      exact (not_le.mpr hbad) ((card_le_card hsub').trans (P.lin w y hn))
    rw [← he]
    exact mem_filter.mpr ⟨hzt, hw.symm⟩
  have hn := card_le_card hsub
  rw [P.avoidEq hi hno] at hn
  have h2 := (card_le_card (inter_subset_left (s₁ := P.gap i) (s₂ := P.R y))).trans_eq (P.twoGapHigh hi)
  omega

/-- Each high point of the disjoint row misses a high point of the pure row. -/
private theorem onMateMisses {x y : Row} (hx : x ∈ P.pureRows) (hy : Disjoint (P.R x) (P.R y))
    (j : Pt) (hj : j ∈ P.R y ∩ P.high) :
    ∃ i ∈ P.R x \ P.iso, i ∈ P.gap j ∩ P.high ∧ j ∈ P.gap i ∩ P.high := by
  obtain ⟨hr,hh⟩ := mem_inter.mp hj
  have hn : j ∉ P.R x := disjoint_right.mp hy hr
  have hp : 0 < (P.gap j ∩ P.R x).card := by
    rw [← P.avoidEq hh hn]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(P.inc y j).mp hr,hy⟩⟩
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨hg,hR⟩ := mem_inter.mp hi
  have he := (mem_filter.mp hg).2
  have hg' : j ∈ P.gap i := mem_filter.mpr ⟨mem_univ _,he.1.symm,he.2.symm⟩
  exact ⟨i,mem_sdiff.mpr ⟨hR,fun h => (mem_sdiff.mp hh).2 ((mem_filter.mp h).2 hg')⟩,
    mem_inter.mpr ⟨hg,P.mh_pure hx hR⟩,mem_inter.mpr ⟨hg',hh⟩⟩

theorem isoToLow (hh : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1)
    {x y : Row} (hx : x ∈ P.pureRows) (hy : Disjoint (P.R x) (P.R y)) :
    (P.iso ∩ P.R x).card ≤ (P.low ∩ P.R y).card := by
  choose! f hf hg using P.onMateMisses hx hy
  have hle : (P.R y ∩ P.high).card ≤ (P.R x \ P.iso).card := by
    apply card_le_card_of_injOn f (fun j hj => hf j hj)
    intro j hj k hk he
    have hm := (hg j hj).2
    have hh' := hh (f j) (mem_inter.mp (hg j hj).1).2
    exact card_le_one.mp hh' j hm k (he.symm ▸ (hg k hk).2)
  rw [show P.R y ∩ P.high = P.R y \ P.low by ext; simp [high]] at hle
  rw [inter_comm, inter_comm P.low]
  have h1 := card_inter_add_card_sdiff (P.R x) P.iso
  have h2 := card_inter_add_card_sdiff (P.R y) P.low
  rw [P.row] at h1 h2
  omega

/-- Two pure rows disjoint from the same row would share all partners
of its high points. -/
theorem injMate (hm : P.low.card ≤ 6) (hh : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1)
    {x y z : Row} (hx : x ∈ P.pureRows) (hy : y ∈ P.pureRows)
    (hxz : Disjoint (P.R x) (P.R z)) (hyz : Disjoint (P.R y) (P.R z)) : x = y := by
  choose! f hf hg using P.onMateMisses hx hxz
  have hle : (P.R z ∩ P.high).card ≤ (P.R x ∩ P.R y).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      obtain ⟨i,hi,hi',_⟩ := P.onMateMisses hy hyz j hj
      have he := card_le_one.mp (hh j (mem_inter.mp hj).2) (f j) (hg j hj).1 i hi'
      exact mem_inter.mpr ⟨(mem_sdiff.mp (hf j hj)).1, he.symm ▸ (mem_sdiff.mp hi).1⟩
    · intro j hj k hk he
      have hh' := hh (f j) (mem_inter.mp (hg j hj).1).2
      exact card_le_one.mp hh' j (hg j hj).2 k (he.symm ▸ (hg k hk).2)
  rw [show P.R z ∩ P.high = P.R z \ P.low by ext; simp [high]] at hle
  have h1 := card_inter_add_card_sdiff (P.R z) P.low
  have h2 : (P.R z ∩ P.low).card ≤ P.low.card := card_le_card inter_subset_right
  rw [P.row] at h1
  by_contra hn
  have := P.lin x y hn
  omega

private theorem sumLow58 : ∑ x, (P.low ∩ P.R x).card = 8*P.low.card - 8 := by
  have h := P.mh_swap univ univ
  simp only [univ_inter, P.row, sum_const, smul_eq_mul, card_univ, Row, Fintype.card_fin] at h
  have hg := sum_sdiff (f := fun i => (P.T i).card) (subset_univ P.low)
  rw [← h] at hg
  change ∑ i ∈ P.high, _ + _ = _ at hg
  rw [sum_congr rfl (fun i hi => (P.mh_high i).mp hi), sum_const, smul_eq_mul, high,
      card_sdiff_of_subset (subset_univ _), card_univ, show Fintype.card Pt = 59 by simp [Pt]] at hg
  rw [P.mh_swap]
  simp only [univ_inter]
  have hn : P.low.card ≤ 59 := by simpa [Pt] using card_le_univ P.low
  omega

theorem isoBound (hm : P.low.card ≤ 6) (hh : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) :
    (10 - P.low.card) * P.iso.card ≤ 8 * P.low.card - 8 := by
  choose! f hf _ using fun x (hx : x ∈ P.pureRows) => P.matePure hx
  calc
    _ = ∑ _i ∈ P.iso, (10 - P.low.card) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ P.iso, (P.pureRows ∩ P.T i).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hh',hs⟩ := mem_filter.mp hi
      have h := P.pureThrough hh'
      rw [inter_eq_left.mpr hs, P.twoGapHigh hh'] at h
      omega
    _ = ∑ x ∈ P.pureRows, (P.iso ∩ P.R x).card := (P.mh_swap _ _).symm
    _ ≤ ∑ x ∈ P.pureRows, (P.low ∩ P.R (f x)).card :=
      sum_le_sum (fun x hx => P.isoToLow hh hx (hf x hx))
    _ = ∑ y ∈ P.pureRows.image f, (P.low ∩ P.R y).card := by
      rw [sum_image]
      intro x hx y hy he
      exact P.injMate hm hh hx hy (hf x hx) (he.symm ▸ hf y hy)
    _ ≤ ∑ y, (P.low ∩ P.R y).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = _ := P.sumLow58

end P58.Design

#print axioms P58.Design.highMatch
#print axioms P58.Design.isoBound

end

section
-- Plan58

open Finset
namespace P58
structure Plan (m : ℕ) where
  d : Fin m → ℕ
  g : Fin m → Fin m → ℕ
  a : Fin m → Fin m → ℕ
  b : Fin m → Fin m → ℕ
  pos : ∀ i, 0 < d i
  sorted : Monotone d
  tot : ∑ i, d i = 8
  gg : ∀ i j, g i j ≤ 1
  gs : ∀ i j, g i j = g j i
  asy : ∀ i j, a i j = a j i
  bs : ∀ i j, b i j = b j i
  gd : ∀ i, g i i = 0
  ad : ∀ i, a i i = 0
  bd : ∀ i, b i i = 0
  bound : (10 - m) * (∑ i, ∑ j, a i j) ≤ 2 * (8 * m - 8)
  count : (∑ i, ∑ j, (2 * g i j + a i j)) + 6 = 6 * m
  rem : ∀ i, ∃ k : ℕ, (∑ j, (g i j + a i j + b i j)) + 2 * k = 2 + 7 * d i
namespace Plan
variable {m : ℕ} (Z : Plan m)
def X := (∑ i, ∑ j, Z.a i j) / 2
def S : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j =>
  ((Z.d i : ℚ) * Z.d j / 6) + (if i = j then
    (7 - (Z.d i : ℚ)) - (2 + 7 * (Z.d i : ℚ) - ∑ t, (Z.g i t : ℚ)) / 6 +
      (∑ t, (Z.a i t : ℚ)) / 42 + (∑ t, (Z.b i t : ℚ)) / 48
    else -(Z.g i j : ℚ) - (Z.a i j : ℚ) / 7 - (Z.b i j : ℚ) / 48)
def Valid := Z.S.det = 0 ∧ ∀ i : Fin m, IsSquare (6 * (48:ℚ)^((59-m-Z.X)/2) * 7^Z.X *
  (Z.S.submatrix (Subtype.val : {j : Fin m // j ≠ i} → Fin m) (Subtype.val : {j : Fin m // j ≠ i} → Fin m)).det)
end Plan
end P58

end

section
-- Schur58

open Matrix Finset
namespace P58
namespace Matching
variable {H : Type} [Fintype H] [LinearOrder H]
variable (R : H → H → Prop) [DecidableRel R]
variable (hs : ∀ i j, R i j ↔ R j i) (hn : ∀ i, ¬ R i i) (hu : ∀ i j k, R i j → R i k → j = k)

def mat : Matrix H H ℚ := of fun i j => if i = j then 7 else if R i j then -1 else 0
def iso : Finset H := {i | ∀ j, ¬ R i j}
def inv : Matrix H H ℚ := of fun i j =>
  ((if i = j then (if i ∈ iso R then 48 else 49) else 0) + (if R i j then 7 else 0))/336

private def t : Finset H := {i | ∃ j, R i j ∧ i < j}
private def U : Matrix H H ℚ := of fun i j =>
  if i = j then 1 else if R i j ∧ i < j then 1/7 else 0

include hs hn hu in
private lemma t_card : 2 * (t R).card + (iso R).card = Fintype.card H := by
  let s : Finset H := {i | ∃ j, R i j ∧ j < i}
  have eq : (t R).card = s.card := by
    let z := fun i : H => fun j : H => if R i j ∧ i < j then 1 else 0
    have h1 (i : H) : (∑ j, z i j) = if i ∈ t R then (1:ℕ) else 0 := by
      simp only [t, mem_filter, mem_univ, true_and]
      split
      next h =>
        obtain ⟨j,hj,hij⟩ := h
        rw [sum_eq_single_of_mem j (mem_univ _)]
        · simp [z,hj,hij]
        · intro k _ hkj
          simp [z,show ¬ R i k from fun hk => hkj (hu i k j hk hj)]
      next h => exact sum_eq_zero fun j _ => ite_eq_right fun hj => h ⟨j,hj⟩
    have h2 (i : H) : (∑ j, z j i) = if i ∈ s then (1:ℕ) else 0 := by
      simp only [s, mem_filter, mem_univ, true_and]
      split
      next h =>
        obtain ⟨j,hj,hji⟩ := h
        rw [sum_eq_single_of_mem j (mem_univ _)]
        · simp [z,(hs i j).mp hj,hji]
        · intro k _ hkj
          simp [z,show ¬ R k i from fun hk => hkj (hu i k j ((hs k i).mp hk) hj)]
      next h => exact sum_eq_zero fun j _ => ite_eq_right fun hj => h ⟨j,(hs j i).mp hj.1,hj.2⟩
    have e := sum_comm (s := univ) (t := univ) (f := z)
    simp_rw [h1,h2] at e
    simpa using e
  have q (i : H) : (if i ∈ t R then (1:ℕ) else 0) + (if i ∈ s then 1 else 0) +
      (if i ∈ iso R then 1 else 0) = 1 := by
    simp only [t,s,iso,mem_filter,mem_univ,true_and]
    by_cases h : ∃ j, R i j
    · obtain ⟨j,hj⟩ := h
      have a : ¬ ∀ k, ¬ R i k := fun hc => hc j hj
      rcases lt_or_gt_of_ne (show i ≠ j from fun h => hn i (h ▸ hj)) with hij|hji
      · have b : ¬ ∃ k, R i k ∧ k < i := by
          rintro ⟨k,hk,hki⟩; exact (lt_asymm hij) (hu i k j hk hj ▸ hki)
        simp [a,b,show ∃ k, R i k ∧ i < k from ⟨j,hj,hij⟩]
      · have b : ¬ ∃ k, R i k ∧ i < k := by
          rintro ⟨k,hk,hik⟩; exact (lt_asymm hji) (hu i k j hk hj ▸ hik)
        simp [a,b,show ∃ k, R i k ∧ k < i from ⟨j,hj,hji⟩]
    · push Not at h; simp [h]
  have e := sum_congr (s₁ := univ) rfl (fun i _ => q i)
  simp only [sum_add_distrib] at e
  simp at e
  omega

include hs hu in
private lemma product (i j : H) (hij : i ≤ j) :
    (U R * mat R) i j = if i = j then (if i ∈ t R then 48/7 else 7) else 0 := by
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ i)]
  have hii : U R i i = 1 := by simp [U]
  rw [hii,one_mul]
  by_cases h : i ∈ t R
  · have h' := h
    simp only [t,mem_filter,mem_univ,true_and] at h'
    obtain ⟨k,hk,hik⟩ := h'
    rw [sum_eq_single_of_mem k (mem_erase.mpr ⟨hik.ne',mem_univ k⟩)]
    · rcases hij.eq_or_lt with rfl | hij
      · simp [mat,U,hik.ne,hik.ne',hk,hik,h,(hs i k).mp hk]; norm_num
      · by_cases hj : j = k
        · subst j; simp [mat,U,hik.ne,hk,hik]
        · have h1 : ¬ R i j := fun h => hj (hu i j k h hk)
          have h2 : ¬ R k j := fun h => hij.ne (hu k i j ((hs i k).mp hk) h)
          simp [mat,U,hik.ne,hij.ne,Ne.symm hj,hk,hik,h1,h2]
    · intro l hl hlk
      simp [U,(mem_erase.mp hl).1.symm, show ¬ R i l from fun h => hlk (hu i l k h hk)]
  · have hn : ∀ k, ¬(R i k ∧ i < k) := fun k hk => h (mem_filter.mpr ⟨mem_univ _,k,hk⟩)
    rw [sum_eq_zero (fun k hk => by simp [U,(mem_erase.mp hk).1.symm, hn k]),add_zero]
    rcases hij.eq_or_lt with rfl|hij
    · simp [mat,h]
    · simp [mat,hij.ne,show ¬ R i j from fun hj => hn j ⟨hj,hij⟩]

include hs hn hu in
theorem determinant : (mat R).det = 48^((Fintype.card H - (iso R).card)/2) * 7^(iso R).card := by
  have ut : (U R).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [U,h.ne',h.not_gt]
  have du : (U R).det = 1 := by rw [det_of_isUpperTriangular ut]; simp [U]
  have lt : (U R * mat R).IsLowerTriangular := by
    intro i j h
    change i < j at h
    rw [product R hs hu i j h.le, ite_eq_right h.ne]
  rw [← one_mul (mat R).det,← du, ← det_mul,det_of_isLowerTriangular _ lt]
  simp_rw [fun i => product R hs hu i i le_rfl, ite_true]
  rw [prod_ite]
  have tc := t_card R hs hn hu
  have c1 : (univ.filter fun i => i ∈ t R) = t R := by ext; simp
  have c2 : (univ.filter fun i => i ∉ t R).card = (t R).card + (iso R).card := by
    have := card_filter_add_card_filter_not (s:=univ) (fun i => i ∈ t R)
    rw [c1,card_univ] at this; omega
  rw [prod_const, prod_const,c1,c2,show (Fintype.card H - (iso R).card)/2 = (t R).card by omega,
      pow_add,← mul_assoc,← mul_pow]
  norm_num

include hs hn hu in
theorem inverse : mat R * inv R = 1 := by
  ext i j
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ i),Matrix.one_apply]
  by_cases h : ∃ k, R i k
  · obtain ⟨k,hk⟩ := h
    have hik : i ≠ k := fun h => hn i (h ▸ hk)
    have hki := (hs i k).mp hk
    have hi : i ∉ iso R := fun h => (mem_filter.mp h).2 k hk
    have hkn : k ∉ iso R := fun h => (mem_filter.mp h).2 i hki
    rw [sum_eq_single_of_mem k (mem_erase.mpr ⟨hik.symm,mem_univ _⟩)]
    · rcases eq_or_ne i j with rfl | hij
      · simp [mat,inv,hik,hik.symm,hki,hi,hk,hn]; norm_num
      rcases eq_or_ne k j with rfl | hkj
      · simp [mat,inv,hik,hkn,hk,hn]; norm_num
      · have h1 : ¬ R i j := fun h => hkj (hu i k j hk h)
        have h2 : ¬ R k j := fun h => hij (hu k i j hki h)
        simp [mat,inv,hik,hk,hij,hkj,h1,h2]
    · intro l hl hlk
      simp [mat,(mem_erase.mp hl).1.symm,show ¬ R i l from fun h => hlk (hu i l k h hk)]
  · push Not at h
    have hi : i ∈ iso R := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [sum_eq_zero (fun k hk => by simp [mat,(mem_erase.mp hk).1.symm, h]),add_zero]
    rcases eq_or_ne i j with rfl|hij
    · simp [mat,inv,h,hi]; norm_num
    · simp [mat,inv,h,hij]

end Matching
end P58
open Finset Matrix
namespace P58.Design
variable (P : Design)
local instance (priority := high) : DecidableEq ↥P.high := LinearOrder.toDecidableEq
private def adj58 (x y : ↥P.high) : Prop := y.val ∈ P.gap x.val
private instance : DecidableRel P.adj58 := fun _ _ => inferInstanceAs (Decidable (_ ∈ P.gap _))
private lemma sg58 (x y : Pt) : x ∈ P.gap y ↔ y ∈ P.gap x := by
  simp [gap, ne_comm, disjoint_comm]
private lemma hsym58 (x y : ↥P.high) : P.adj58 x y ↔ P.adj58 y x := P.sg58 _ _
private lemma hn58 (x : ↥P.high) : ¬ P.adj58 x x := by simp [adj58,gap]
private lemma hu58 (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) (x y z : ↥P.high)
    (hy : P.adj58 x y) (hz : P.adj58 x z) : y = z := Subtype.ext
  (card_le_one.mp (h x x.property) _ (mem_inter.mpr ⟨hy,y.property⟩) _ (mem_inter.mpr ⟨hz,z.property⟩))
private lemma mi58 (x : ↥P.high) : x ∈ Matching.iso P.adj58 ↔ x.val ∈ P.iso := by
  simp only [Matching.iso,iso,mem_filter,true_and,x.property,adj58]
  constructor
  · intro h y hy
    by_contra hyl
    exact (mem_filter.mp h).2 ⟨y,mem_sdiff.mpr ⟨mem_univ _,hyl⟩⟩ hy
  · intro h; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩; intro y hy
    exact (mem_sdiff.mp y.property).2 (h hy)
private lemma ic58 : (Matching.iso P.adj58).card = P.iso.card := by
  apply card_bij (fun i _ => i.val)
  · exact fun i h => (P.mi58 i).mp h
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro i hi
    exact ⟨⟨i,(mem_filter.mp hi).1⟩, (P.mi58 _).mpr hi, rfl⟩
private lemma hd58 (x : ↥P.high) : P.d x.val = 0 := by
  have := x.property; simp [high,low] at this; exact this
private lemma dn58 (x : ↥P.high) (i : Pt) (hi : i ∈ P.low) : x.val ≠ i := by
  rintro rfl; exact (mem_sdiff.mp x.property).2 hi
private lemma off58 (x : ↥P.high) (i : Pt) (hi : i ∈ P.low) :
    P.M i x = if x.val ∈ P.gap i then -1 else 0 := by
  simp [M,P.hd58 x,(P.dn58 x i hi).symm]
private lemma off'58 (x : ↥P.high) (i : Pt) (hi : i ∈ P.low) :
    P.M x i = if x.val ∈ P.gap i then -1 else 0 := by
  simp [M,P.hd58 x,P.dn58 x i hi,P.sg58 i]

def s (i j : Pt) : ℚ := P.M i j - ↑(P.high ∩ P.gap i ∩ P.gap j).card * (49/336) +
    ↑(P.iso ∩ P.gap i ∩ P.gap j).card/336 -
    ↑(∑ x ∈ P.high ∩ P.gap i, (P.high ∩ P.gap j ∩ P.gap x).card)/48
private lemma prod58 (x : ↥P.high) (j : Pt) (hj : j ∈ P.low) :
    (∑ y : ↥P.high, Matching.inv P.adj58 x y * P.M y.val j) =
    - ((if x.val ∈ P.gap j then 49 - (if x.val ∈ P.iso then 1 else 0) else 0) +
        ↑(P.high ∩ P.gap j ∩ P.gap x.val).card * 7) / 336 := by
  have q (y : ↥P.high) : Matching.inv P.adj58 x y * P.M y.val j =
      - ((if x = y then if x.val ∈ P.gap j then 49 - (if x.val ∈ P.iso then 1 else 0) else 0 else 0) +
        (if y.val ∈ P.gap j then (if y.val ∈ P.gap x.val then 1 else 0) else 0) * 7) / 336 := by
    rw [P.off'58 y j hj]
    simp only [Matching.inv,of_apply,P.mi58,adj58]
    rcases eq_or_ne x y with rfl|h
    · by_cases a : x.val ∈ P.gap j <;> by_cases b : x.val ∈ P.iso <;> by_cases c : x.val ∈ P.gap x.val <;> norm_num [a,b,c]
    · by_cases a : y.val ∈ P.gap j <;> by_cases c : y.val ∈ P.gap x.val <;> norm_num [h,a,c]
  simp_rw [q]
  rw [← sum_div,sum_neg_distrib,sum_add_distrib,← sum_mul]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [sum_coe_sort P.high (fun y => if y ∈ P.gap j then (if y ∈ P.gap x.val then (1:ℚ) else 0) else 0),
    sum_ite_mem,sum_ite_mem]
  simp
private lemma sform58 (i j : Pt) (hi : i ∈ P.low) (hj : j ∈ P.low) :
    P.M i j - (∑ x : ↥P.high, P.M i x.val * (∑ y : ↥P.high, Matching.inv P.adj58 x y * P.M y.val j)) = P.s i j := by
  have q (x : ↥P.high) : P.M i x.val * (∑ y : ↥P.high, Matching.inv P.adj58 x y * P.M y.val j) =
      if x.val ∈ P.gap i then ((if x.val ∈ P.gap j then (49:ℚ) - (if x.val ∈ P.iso then 1 else 0) else 0) +
        ↑(P.high ∩ P.gap j ∩ P.gap x.val).card * 7) / 336 else 0 := by
    rw [P.off58 x i hi, P.prod58 x j hj]
    by_cases h : x.val ∈ P.gap i <;> simp [h]; ring
  simp_rw [q]
  rw [sum_coe_sort P.high (fun x => if x ∈ P.gap i then ((if x ∈ P.gap j then (49:ℚ) - (if x ∈ P.iso then 1 else 0) else 0) +
        ↑(P.high ∩ P.gap j ∩ P.gap x).card * 7) / 336 else 0),sum_ite_mem,
    ← sum_div,sum_add_distrib,sum_ite_mem,sum_sub_distrib,sum_ite_mem,sum_const,sum_const,← sum_mul]
  have eq : P.high ∩ P.gap i ∩ P.gap j ∩ P.iso = P.iso ∩ P.gap i ∩ P.gap j := by
    ext; simp only [mem_inter,iso,mem_filter]; tauto
  rw [eq]
  simp only [nsmul_eq_mul,Nat.cast_sum,s]; ring
private def idx58 {L : Type} (f : L → Pt) : ↥P.high ⊕ L → Pt := Sum.elim Subtype.val f
private lemma det58 {L : Type} [Fintype L] [DecidableEq L] (f : L → Pt) (hf : ∀ i, f i ∈ P.low)
    (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) :
    (P.M.submatrix (P.idx58 f) (P.idx58 f)).det = 48^((P.high.card-P.iso.card)/2) * 7^P.iso.card *
      (Matrix.of (fun i j => P.s (f i) (f j))).det := by
  let A := Matching.mat P.adj58
  let B := P.M.submatrix (Subtype.val : ↥P.high → Pt) f
  let C := P.M.submatrix f (Subtype.val : ↥P.high → Pt)
  let D := P.M.submatrix f f
  have e : P.M.submatrix (P.idx58 f) (P.idx58 f) = fromBlocks A B C D := by
    ext (i|i) (j|j)
    · change P.M i.val j.val = Matching.mat P.adj58 i j
      rcases eq_or_ne i j with rfl|ne
      · simp [M,P.hd58 i,Matching.mat]
      · simp [M,P.hd58 i,Matching.mat,adj58,ne,show i.val ≠ j.val from fun h => ne (Subtype.ext h)]; rfl
    all_goals rfl
  have hX : A * Matching.inv P.adj58 = 1 := Matching.inverse _ P.hsym58 P.hn58 (P.hu58 h)
  let ai : Invertible A := ⟨Matching.inv P.adj58,mul_eq_one_comm.mp hX,hX⟩
  have ea : A.det = 48^((P.high.card-P.iso.card)/2) * 7^P.iso.card := by
    unfold A; rw [Matching.determinant P.adj58 P.hsym58 P.hn58 (P.hu58 h), P.ic58,Fintype.card_coe]
  rw [e,det_fromBlocks₁₁,ea, Matrix.mul_assoc]
  congr 1; apply congrArg Matrix.det
  ext i j
  exact P.sform58 _ _ (hf i) (hf j)

def W {m : ℕ} (f : Fin m ≃ ↥P.low) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => P.s (f i) (f j)

theorem schur (hd : P.M.det = 0) (hs : ∀ f : Fin 58 → Pt, IsSquare (6 * (P.M.submatrix f f).det))
    (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) {m : ℕ} (f : Fin m ≃ ↥P.low) :
    (P.W f).det = 0 ∧ ∀ i : Fin m, IsSquare (6*48^((P.high.card-P.iso.card)/2)*7^P.iso.card *
       ((P.W f).submatrix (Subtype.val : {j : Fin m // j ≠ i} → Fin m)
         (Subtype.val : {j : Fin m // j ≠ i} → Fin m)).det) := by
  let g := fun i => (f i).val
  have hm : m = P.low.card := by simpa using Fintype.card_congr f
  have hu : P.high.card + m = 59 := by rw [hm,high,card_sdiff_add_card_eq_card (subset_univ _)]; simp [Pt]
  constructor
  · have bi : Function.Bijective (P.idx58 g) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · rintro (i|i) (j|j) e
        · exact congrArg Sum.inl (Subtype.ext e)
        · exact (P.dn58 i _ (f j).property e).elim
        · exact (P.dn58 j _ (f i).property e.symm).elim
        · exact congrArg Sum.inr (f.injective (Subtype.ext e))
      · simpa [Pt] using hu
    have e := det_submatrix_equiv_self (Equiv.ofBijective _ bi) P.M
    change (P.M.submatrix (P.idx58 g) (P.idx58 g)).det = P.M.det at e
    rw [hd,P.det58 g (fun i => (f i).property) h] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  · intro i
    let K := {j : Fin m // j ≠ i}
    have ck : Fintype.card K = m-1 := by
      change Fintype.card {j : Fin m // ¬ j = i} = _
      rw [Fintype.card_subtype_compl]; simp
    have c : Fintype.card (↥P.high ⊕ K) = 58 := by
      rw [Fintype.card_sum, Fintype.card_coe, ck]; have := i.isLt; omega
    let e := (Fintype.equivFinOfCardEq c).symm
    let k := fun j : K => g j.val
    let u := P.idx58 k
    have hs' := hs (u ∘ e)
    have rw' := det_submatrix_equiv_self e (P.M.submatrix u u)
    rw [submatrix_submatrix] at rw'
    rw [rw',P.det58 k (fun j => (f j.val).property) h,← mul_assoc,← mul_assoc] at hs'
    exact hs'
end P58.Design

end

section
-- Square58

namespace P58
open Matrix

private def P : Matrix (Fin 58) (Fin 58) ℚ :=
  1 + replicateCol Unit (fun _ : Fin 58 => (1 : ℚ)) * replicateRow Unit (fun _ : Fin 58 => (-1 : ℚ)/64)

private theorem detP : P.det = 6/64 := by
  rw [P, det_one_add_replicateCol_mul_replicateRow]
  norm_num [dotProduct, Finset.sum_const]

/-- Right multiplication by P turns each corrected entry `A i j - d i / 6` into `A i j - 1/8`. -/
private theorem factor (A : Matrix (Fin 59) (Fin 58) ℚ) (d : Fin 59 → ℚ)
    (h : ∀ i, ∑ j, A i j = 8 - d i) :
    let B := Matrix.of fun i (j : Fin 58) => A i j - d i / 6
    (Matrix.of fun i j => (A * A.transpose) i j - 1 + d i * d j / 6) = B * P * B.transpose := by
  intro B
  have hP (i j) : (B * P) i j = A i j - 1/8 := by
    rw [P, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, ← Matrix.mul_assoc]
    simp [B, Matrix.mul_apply, Finset.sum_sub_distrib, h]
    ring
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [hP, transpose_apply, B, of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

theorem square58 (A : Matrix (Fin 59) (Fin 58) ℚ) (d : Fin 59 → ℚ)
    (h : ∀ i, ∑ j, A i j = 8 - d i) :
    let M := Matrix.of fun i j => (A * A.transpose) i j - 1 + d i * d j / 6
    M.det = 0 ∧ ∀ f : Fin 58 → Fin 59, IsSquare (6 * (M.submatrix f f).det) := by
  dsimp only
  rw [factor A d h]
  let B := Matrix.of fun i (j : Fin 58) => A i j - d i / 6
  constructor
  · by_contra hn
    have hr := (rank_mul_le_left (B * P) B.transpose).trans (rank_le_card_width _)
    rw [rank_of_det_ne_zero hn] at hr
    norm_num at hr
  · intro f
    let C := B.submatrix f id
    have he : (B * P * B.transpose).submatrix f f = C * P * C.transpose := by
      ext i j
      simp [Matrix.mul_apply, C]
    rw [he, Matrix.det_mul, Matrix.det_mul, detP, det_transpose]
    exact ⟨6 / 8 * C.det, by ring⟩

end P58
#print axioms P58.square58

end

section
-- Transfer58


open Finset
namespace P58.Design

/-- The explicit gap matrix is the corrected Gram matrix. -/
theorem squareM (P : Design) : P.M.det = 0 ∧ ∀ f : Fin 58 → Fin 59,
    IsSquare (6 * (P.M.submatrix f f).det) := by
  let A : Matrix Pt Row ℚ := Matrix.of fun i x => if x ∈ P.T i then 1 else 0
  have h (i : Pt) : ∑ j, A i j = 8 - (P.d i : ℚ) := by
    have hT : univ.filter (fun x => x ∈ P.T i) = P.T i := by ext; simp
    simp only [A, Matrix.of_apply, ← sum_filter, hT, sum_const, nsmul_eq_mul, mul_one]
    rw [d, Nat.cast_sub (P.col i)]
    norm_num
  have gram (i j : Pt) : (A * A.transpose) i j = ((P.T i ∩ P.T j).card : ℚ) := by
    have hT : (univ.filter fun x => x ∈ P.T i ∧ x ∈ P.T j) = P.T i ∩ P.T j := by ext; simp
    rw [← hT, Matrix.mul_apply, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    by_cases hi : x ∈ P.T i <;> by_cases hj : x ∈ P.T j <;> simp [A, hi, hj]
  have he : P.M = Matrix.of fun i j => (A * A.transpose) i j - 1 +
      (P.d i : ℚ) * P.d j / 6 := by
    ext i j
    rw [M, Matrix.of_apply, Matrix.of_apply, gram]
    by_cases hij : i = j
    · subst j
      simp only [if_true, inter_self, d, Nat.cast_sub (P.col i)]
      norm_num
      <;> ring
    rw [if_neg hij]
    by_cases hg : Disjoint (P.T i) (P.T j)
    · simp [gap, hij, hg, disjoint_iff_inter_eq_empty.mp hg]
    · have he : (P.T i ∩ P.T j).card = 1 := by
        have h1 := P.dualLin i j hij
        have h0 : (P.T i ∩ P.T j).card ≠ 0 := fun e => hg
          (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
        omega
      simp [gap, hij, hg, he]
  rw [he]
  exact P58.square58 A (fun i => P.d i) h
end P58.Design

end

section
-- Valid58






open Finset
namespace P58.Design
variable (P : Design) {m : ℕ}
private theorem v_split (i : Pt) :
    (P.low ∩ P.gap i).card + (P.high ∩ P.gap i).card = 2 + 7 * P.d i := by
  have e := card_inter_add_card_sdiff (P.gap i) P.low
  rw [inter_comm, show P.gap i \ P.low = P.high ∩ P.gap i by ext; simp [high,and_comm],P.card_gap] at e
  exact e
private theorem v_high (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1)
    (i : Pt) (hi : i ∈ P.high) :
    (P.low ∩ P.gap i).card = 1 + if i ∈ P.iso then 1 else 0 := by
  have d : P.d i = 0 := by simpa [high,low] using hi
  have e := P.v_split i
  rw [inter_comm P.high,d] at e
  split
  · rename_i h'
    have hz : P.gap i ∩ P.high = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨ha,hb⟩ := mem_inter.mp hj
      exact (mem_sdiff.mp hb).2 ((mem_filter.mp h').2 ha)
    rw [hz,card_empty] at e; omega
  · rename_i h'
    have hz : 0 < (P.gap i ∩ P.high).card := by
      by_contra! hn
      apply h'
      apply mem_filter.mpr
      refine ⟨hi,?_⟩
      intro j hj
      by_contra hc
      exact not_lt.mpr hn (card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,mem_sdiff.mpr ⟨mem_univ _,hc⟩⟩⟩)
    have := h i hi; omega
private lemma v_swap (A B : Finset Pt) :
    ∑ i ∈ A, (B ∩ P.gap i).card = ∑ j ∈ B, (A ∩ P.gap j).card := by
  simp_rw [← filter_mem_eq_inter, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [P.symm_gap i j]
private lemma v_sum {T : Type} [AddCommMonoid T] (f : Fin m ≃ ↥P.low) (u : Pt → T) :
    ∑ i, u (f i) = ∑ j ∈ P.low, u j := by
  rw [← sum_coe_sort P.low u]; exact Equiv.sum_comp f fun x => u x.val
private lemma v_tot (f : Fin m ≃ ↥P.low) : ∑ i, P.d (f i) = 8 := by
  rw [P.v_sum f P.d, ← P.sum_d]
  exact sum_subset (subset_univ _) fun i _ h => by simpa [low] using h
private lemma v_count (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) :
    (∑ i ∈ P.low, (P.high ∩ P.gap i).card) = P.high.card + P.iso.card := by
  rw [v_swap,sum_congr rfl (P.v_high h),sum_add_distrib,sum_ite_mem]
  have e : P.high ∩ P.iso = P.iso := by ext; simp [iso]
  simp [e]
private lemma v_iso : (∑ i ∈ P.low, (P.iso ∩ P.gap i).card) = 2 * P.iso.card := by
  have q (i) (hi : i ∈ P.iso) : (P.low ∩ P.gap i).card = 2 := by
    rw [inter_eq_right.mpr (mem_filter.mp hi).2, P.twoGapHigh (mem_filter.mp hi).1]
  rw [v_swap,sum_congr rfl q,sum_const,smul_eq_mul,mul_comm]
private lemma v_sort (hm : P.low.card = m) : ∃ f : Fin m ≃ ↥P.low, Monotone (fun i => P.d (f i)) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥P.low = m by simpa)).symm
  let p := fun i => P.d (e i)
  exact ⟨(Tuple.sort p).trans e,Tuple.monotone_sort p⟩
private lemma sum_off (v : Fin m → ℕ) (i : Fin m) :
    (∑ j, if i = j then 0 else v j) + v i = ∑ j, v j := by
  have h : ∀ j, (if i = j then 0 else v j) + (if i = j then v i else 0) = v j := by
    intro j; split <;> simp_all
  have e := sum_congr (s₁:=univ) rfl (fun j _ => h j)
  simpa [sum_add_distrib] using e

set_option maxHeartbeats 1200000 in
theorem valid (hm : P.low.card = m) (hm5 : m ≤ 5) : ∃ Z : Plan m, Z.Valid := by
  obtain ⟨f,ord⟩ := P.v_sort hm
  let t := fun i => (f i).val
  have ht (i) : t i ∈ P.low := (f i).property
  have ti : Function.Injective t := fun _ _ h => f.injective (Subtype.ext h)
  let g := fun i j => if t j ∈ P.gap (t i) then 1 else 0
  let a := fun i j => if i = j then 0 else P.u (t i) (t j)
  let b := fun i j => if i = j then 0 else P.p (t i) (t j)
  have h := P.highMatch (by omega)
  have gs (i) : (∑ j, g i j) = (P.low ∩ P.gap (t i)).card := by
    rw [← filter_mem_eq_inter,card_filter]
    exact P.v_sum f (fun j => if j ∈ P.gap (t i) then 1 else 0)
  have as' (i) : (∑ j, a i j) = P.u (t i) (t i) := by
    have e := sum_off (fun j => P.u (t i) (t j)) i
    change (∑ j, a i j) + _ = ∑ j, P.u (t i) (f j) at e
    rw [P.v_sum f (P.u (t i)), P.usum] at e
    omega
  have bs (i) : (∑ j, b i j) + P.p (t i) (t i) + P.u (t i) (t i) = (P.high ∩ P.gap (t i)).card := by
    have e := sum_off (fun j => P.p (t i) (t j)) i
    change (∑ j, b i j) + _ = ∑ j, P.p (t i) (f j) at e
    rw [P.v_sum f (P.p (t i))] at e
    rw [e,P.psum h]
  have sa : ∑ i, ∑ j, a i j = 2 * P.iso.card := by
    simp_rw [as',u,inter_assoc,inter_self]
    rw [← P.v_iso]; exact P.v_sum f (fun i => (P.iso ∩ P.gap i).card)
  have tc : P.high.card + m = 59 := by rw [← hm,high,card_sdiff_add_card_eq_card (subset_univ _)]; simp [Pt]
  have sg : (∑ i, ∑ j, g i j) + P.high.card + P.iso.card = 2 * m + 7 * 8 := by
    have q (i) : (∑ j, g i j) + (P.high ∩ P.gap (f i)).card = 2 + 7 * P.d (f i) := by
      rw [gs]; exact P.v_split _
    have e := sum_congr (s₁:=univ) rfl (fun i _ => q i)
    rw [sum_add_distrib,sum_add_distrib,P.v_sum f (fun i => (P.high ∩ P.gap i).card),
      P.v_count h,← mul_sum,P.v_tot f,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
    omega
  have bound : (10 - m) * (∑ i, ∑ j, a i j) ≤ 2 * (8 * m - 8) := by
    have e := P.isoBound (by omega) h
    rw [hm] at e
    rw [sa,mul_left_comm]; omega
  have count : (∑ i, ∑ j, (2 * g i j + a i j)) + 6 = 6 * m := by
    simp_rw [sum_add_distrib,← mul_sum]; omega
  have rem (i) : ∃ k : ℕ, (∑ j, (g i j + a i j + b i j)) + 2 * k = 2 + 7 * P.d (t i) := by
    obtain ⟨k,hk⟩ := P.peven (t i)
    refine ⟨k,?_⟩
    rw [sum_add_distrib,sum_add_distrib,as',gs]
    have := P.v_split (t i); have := bs i; omega
  let Z : Plan m := {
    d := fun i => P.d (t i)
    g := g, a := a, b := b
    pos := fun i => (mem_filter.mp (ht i)).2
    sorted := ord
    tot := P.v_tot f
    gg := by intro i j; unfold g; split <;> omega
    gs := by intro i j; simp only [g,P.symm_gap (t j) (t i)]
    asy := by intro i j; simp only [a,eq_comm (a:=i),P.usymm (t i) (t j)]
    bs := by intro i j; simp only [b,eq_comm (a:=i),P.psymm (t i) (t j)]
    gd := by intro i; simp [g,gap]
    ad := by intro i; simp [a]
    bd := by intro i; simp [b]
    bound, count, rem }
  have w : Z.S = P.W f := by
    ext i j
    simp only [Z, Plan.S, W, Matrix.of_apply,s,← show ∀ i, t i = (f i).val from fun _ => rfl]
    rcases eq_or_ne i j with rfl|hne
    · simp only [M, Matrix.of_apply,ite_true,inter_assoc,inter_self,← Nat.cast_sum,gs,as']
      have e : ((∑ j, b i j : ℕ) : ℚ) + ↑(P.p (t i) (t i)) + ↑(P.u (t i) (t i)) =
          ↑(P.high ∩ P.gap (t i)).card := by exact_mod_cast bs i
      have e' : ((P.low ∩ P.gap (t i)).card : ℚ) + ↑(P.high ∩ P.gap (t i)).card =
          2 + 7 * (P.d (t i) : ℚ) := by exact_mod_cast P.v_split (t i)
      simp only [u,p,inter_assoc,inter_self] at e e' ⊢
      linarith
    · have ne := ti.ne hne
      simp only [M,Matrix.of_apply,a,b,g,ite_eq_right hne,ite_eq_right ne,P.common (ht i) (ht j) ne,u,p]
      by_cases hij : t j ∈ P.gap (t i) <;> simp [hij] <;> ring
  have x : Z.X = P.iso.card := by
    change (∑ i, ∑ j, a i j) / 2 = _; omega
  refine ⟨Z,?_⟩
  rw [Plan.Valid,w,x,show 59-m = P.high.card by omega]
  exact P.schur P.squareM.1 P.squareM.2 h f
end P58.Design

end

section
-- Max58

open Finset Matrix
namespace P58.Design
variable (P : Design)

theorem max_not_gap (i : Pt) : i ∉ P.gap i := by simp [gap]

theorem max_d_zero (i : Pt) (hi : i ∈ P.high) : P.d i = 0 := by
  simpa [high, low] using hi

theorem max_sum_split (i : Pt) (x : Pt → ℚ) :
    (∑ j ∈ P.gap i ∩ P.low, x j) + (∑ j ∈ P.gap i ∩ P.high, x j) = ∑ j ∈ P.gap i, x j := by
  rw [show P.gap i ∩ P.high = P.gap i \ P.low by ext; simp [high]]
  exact sum_inter_add_sum_sdiff ..

theorem max_card_split (i : Pt) :
    (P.gap i ∩ P.low).card + (P.gap i ∩ P.high).card = 2 + 7 * P.d i := by
  rw [show P.gap i ∩ P.high = P.gap i \ P.low by ext; simp [high], add_comm,
    card_sdiff_add_card_inter, P.card_gap]

theorem max_kernel (hd : P.M.det = 0) :
    ∃ (x : Pt → ℚ) (i : Pt), i ∈ P.low ∧ x i = 1 ∧ (∀ i, |x i| ≤ 1) ∧
    (∀ h ∈ P.high, x h ≤ 2/7) ∧ (∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j) ∧
    ∀ i, (7 - (P.d i : ℚ))*x i + P.d i/6 * (∑ j ∈ P.low, P.d j*x j) = ∑ j ∈ P.gap i, x j := by
  obtain ⟨v,hv,hk⟩ := exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => |v i|) univ_nonempty
  have hn : v a ≠ 0 := by
    intro h
    apply hv
    funext i
    simpa [h] using ha i (mem_univ i)
  let x := (v a)⁻¹ • v
  have hx : P.M *ᵥ x = 0 := by rw [show x = _ from rfl, mulVec_smul, hk, smul_zero]
  have ha' : x a = 1 := by simp [x, hn]
  have ub (i) : |x i| ≤ 1 := by
    change |(v a)⁻¹ * v i| ≤ 1
    rw [mul_comm, ← div_eq_mul_inv, abs_div]
    exact (div_le_one (abs_pos.mpr hn)).mpr (ha i (mem_univ _))
  have eq (i) : (7 - (P.d i : ℚ))*x i + P.d i/6 * (∑ j ∈ P.low, P.d j*x j) = ∑ j ∈ P.gap i, x j := by
    have hz : ∑ j, P.M i j*x j = 0 := congrFun hx i
    have e (j) : P.M i j*x j = (if i = j then (7 - (P.d i : ℚ))*x j else 0) -
        (if j ∈ P.gap i then x j else 0) + (P.d i : ℚ)/6 * (if 0 < P.d j then P.d j*x j else 0) := by
      by_cases h : i = j
      · subst j; simp [M, P.max_not_gap]; split <;> first | ring1 | (have : P.d i = 0 := (by omega); simp [this])
      simp [M, h]
      by_cases hy : 0 < P.d j
      · simp only [hy, ite_true]; split <;> ring
      · have : P.d j = 0 := by omega
        simp [this]; split <;> ring
    simp_rw [e] at hz
    rw [sum_add_distrib, sum_sub_distrib, Fintype.sum_ite_eq, ← sum_filter, ← mul_sum,
      ← sum_filter, show univ.filter (· ∈ P.gap i) = P.gap i by ext; simp] at hz
    unfold low
    linarith only [hz]
  have hi (h) (hh : h ∈ P.high) : 7*x h = ∑ j ∈ P.gap h, x j := by
    simpa [P.max_d_zero h hh] using eq h
  have hb (h) (hh : h ∈ P.high) : x h ≤ 2/7 := by
    have t := sum_le_card_nsmul (P.gap h) x 1 fun i _ => (le_abs_self _).trans (ub i)
    rw [← hi h hh, P.card_gap, P.max_d_zero h hh] at t
    norm_num at t
    linarith
  refine ⟨x,a,?_,ha',ub,hb,hi,eq⟩
  by_contra h
  have := hb a (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  linarith

theorem max_parts (i : Pt) (hi : i ∈ P.low) (x : Pt → ℚ) :
    x i + (∑ j ∈ P.gap i ∩ P.low, x j) + (∑ j ∈ P.low \ insert i (P.gap i), x j) =
      ∑ j ∈ P.low, x j := by
  have h : insert i (P.gap i ∩ P.low) ⊆ P.low := insert_subset hi inter_subset_right
  rw [← sum_insert (by simp [P.max_not_gap]), add_comm, ← sum_sdiff (f := x) h]
  congr 2
  ext j
  simp
  tauto

theorem max_counts (i : Pt) (hi : i ∈ P.low) :
    1 + (P.gap i ∩ P.low).card + (P.low \ insert i (P.gap i)).card = P.low.card := by
  have t := P.max_parts i hi (fun _ => 1)
  simp at t
  exact_mod_cast t

theorem maxEight (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1) (hd : P.M.det = 0) :
    ∃ x : Pt → ℚ, (∀ i, x i ≤ 1) ∧ (∀ h ∈ P.high, x h ≤ 2/7) ∧
    (∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j) ∧ 54/7 ≤ ∑ i ∈ P.low, x i ∧
    ∀ i ∈ P.low, 42*x i + 6*(∑ j ∈ P.low \ insert i (P.gap i), x j) =
      5*(∑ j ∈ P.low, x j)+6*(∑ h ∈ P.gap i ∩ P.high, x h) := by
  obtain ⟨x,a,ha,ha',ub,hb,hi,eq⟩ := P.max_kernel hd
  have le (i) := (le_abs_self _).trans (ub i)
  have ee (i) (hil : i ∈ P.low) : 42*x i + 6*(∑ j ∈ P.low \ insert i (P.gap i), x j) =
      5*(∑ j ∈ P.low, x j)+6*(∑ h ∈ P.gap i ∩ P.high, x h) := by
    have := eq i
    rw [hu i hil, sum_congr (s₁ := P.low) rfl (g := x) (fun j hj => by simp [hu j hj])] at this
    push_cast at this
    linarith only [this, P.max_parts i hil x, P.max_sum_split i x]
  refine ⟨x,le,hb,hi,?_,ee⟩
  have e := ee a ha
  have k := P.max_counts a ha
  rw [hm] at k
  have s := P.max_card_split a
  rw [hu a ha] at s
  have b := sum_le_card_nsmul (P.gap a ∩ P.high) x (2/7) fun j hj => hb j (mem_inter.mp hj).2
  have c := sum_le_card_nsmul (P.gap a ∩ P.low) x 1 fun j _ => le j
  let F := P.low \ insert a (P.gap a)
  have d : ∑ j ∈ F, (-1 : ℚ) ≤ ∑ j ∈ F, x j := sum_le_sum fun j _ => (abs_le.mp (ub j)).1
  rw [sum_const] at d
  simp only [nsmul_eq_mul] at b c d
  have z := P.max_parts a ha x
  have f : F.card = 0 := by
    by_contra hn
    have h : 1 ≤ F.card := by omega
    unfold F at *
    qify at h k s
    linarith only [h,k,s,z,e,d,c,b,ha']
  have hf : P.low \ insert a (P.gap a) = ∅ := card_eq_zero.mp f
  rw [hf,sum_empty] at e
  unfold F at f
  qify at k s f
  linarith only [k,s,f,e,b,ha']

#print axioms maxEight
end P58.Design

end

section
-- Cost58

/-! Eliminate high vertices from the quadratic form scaled by 126.
Use 2xy ≤ x²+y² on high-high edges, then complete a square per high vertex.
A high vertex with one low neighbor costs 21x²; with two it costs 18(x+y)².
For bookkeeping we overpay singletons with rent(d) and add the pair correction adjust. -/
open Finset
namespace P58.Design
variable (P : Design)

def rent (d : ℕ) : ℤ := if d = 1 then 37 else if d = 2 then 35 else 21

def adjust (i j : Pt) (x : Pt → ℚ) := (18-(rent (P.d i) : ℚ))*x i^2 + 18*x i*x j

def cost (i : Pt) (x : Pt → ℚ) (L : Finset Pt) := (rent (P.d i) : ℚ)*x i^2 +
    ∑ j ∈ L.erase i, P.adjust i j x

private theorem byHigh (x : Pt → ℚ) (y : ℚ) (L : Finset Pt) (k : ℕ) (hc : L.card + k = 2) :
    252*y*(∑ i ∈ L, x i) - 126*(7-(k : ℚ))*y^2 ≤ ∑ i ∈ L, P.cost i x L := by
  have : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
  rcases this with h|h|h
  · have hk : k = 2 := by omega
    rw [card_eq_zero.mp h, hk]; simp; nlinarith [sq_nonneg y]
  · have hk : k = 1 := by omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp [cost,hk,rent]
    split_ifs <;> nlinarith [sq_nonneg (6*y-x i)]
  · have hk : k = 0 := by omega
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    simp [cost,adjust,hk,hn,hn.symm]
    nlinarith [sq_nonneg (7*y-x i-x j)]

theorem swap_gap (S T : Finset Pt) (f : Pt → Pt → ℚ) :
    ∑ i ∈ S, ∑ j ∈ P.gap i ∩ T, f i j = ∑ j ∈ T, ∑ i ∈ P.gap j ∩ S, f i j := by
  have e (i : Pt) (A : Finset Pt) : P.gap i ∩ A = A.filter (· ∈ P.gap i) := by ext; simp [and_comm]
  simp_rw [e,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [P.symm_gap i j]

theorem highLump (x : Pt → ℚ) (hh : ∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j) :
    ∑ i ∈ P.low, 126*x i*(∑ h ∈ P.gap i ∩ P.high, x h) ≤
      ∑ i ∈ P.low, ∑ h ∈ P.gap i ∩ P.high, P.cost i x (P.gap h ∩ P.low) := by
  simp_rw [mul_sum]
  rw [P.swap_gap, P.swap_gap P.low]
  have loc (h) (ha : h ∈ P.high) :
      (∑ i ∈ P.gap h ∩ P.low, 126*x i*x h) +
       (∑ k ∈ P.gap h ∩ P.high, (63*x h^2 - 63*x k^2)) ≤
      ∑ i ∈ P.gap h ∩ P.low, P.cost i x (P.gap h ∩ P.low) := by
    have hc := P.max_card_split h
    rw [P.max_d_zero h ha] at hc
    apply le_trans _ (P.byHigh x (x h) _ _ (by simpa using hc))
    have b : ∑ k ∈ P.gap h ∩ P.high, 126*x h*x k ≤ ∑ k ∈ P.gap h ∩ P.high, (63*x h^2 + 63*x k^2) :=
      sum_le_sum fun k _ => by nlinarith [sq_nonneg (x h-x k)]
    rw [← mul_sum, sum_add_distrib,sum_const,nsmul_eq_mul] at b
    rw [← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have := congrArg (fun y => x h*y) ((hh h ha).trans (P.max_sum_split h x).symm)
    linarith
  have b := sum_le_sum loc
  rw [sum_add_distrib] at b
  have sw := P.swap_gap P.high P.high (fun h k => 63*x h^2 - 63*x k^2)
  simp_rw [sum_sub_distrib] at b sw
  linarith

def countH (i j : Pt) := ((P.gap i ∩ P.high) ∩ P.gap j).card

def miss (i j : Pt) : ℕ := if j ∈ P.gap i then 1 else 0

theorem count_symm (i j : Pt) : P.countH i j = P.countH j i := by
  unfold countH
  congr 1
  ext
  simp [and_comm,and_left_comm]

theorem miss_symm (i j : Pt) : P.miss i j = P.miss j i := by simp [miss,P.symm_gap i j]

theorem cost_sum (i : Pt) (x : Pt → ℚ) :
    ∑ h ∈ P.gap i ∩ P.high, P.cost i x (P.gap h ∩ P.low) =
    ((P.gap i ∩ P.high).card : ℚ)*rent (P.d i)*x i^2 +
      ∑ j ∈ P.low.erase i, (P.countH i j : ℚ)*P.adjust i j x := by
  have f (h) : (P.gap h ∩ P.low).erase i = (P.low.erase i).filter (h ∈ P.gap ·) := by
    ext l
    simp [P.symm_gap h l,and_left_comm,and_comm]
  simp_rw [cost,f,sum_filter]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  congr 1
  · ring
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  unfold countH
  rw [show (P.gap i ∩ P.high).filter (· ∈ P.gap j) = (P.gap i ∩ P.high) ∩ P.gap j by ext; simp [and_assoc]]

theorem miss_sum (i : Pt) (x : Pt → ℚ) :
    ∑ j ∈ P.low.erase i, (P.miss i j : ℚ)*x j = ∑ j ∈ P.gap i ∩ P.low, x j := by
  have f : P.gap i ∩ P.low = (P.low.erase i).filter (· ∈ P.gap i) := by
    ext j
    by_cases h : j = i <;> simp [h,P.max_not_gap,and_comm]
  rw [f,sum_filter]
  simp [miss,ite_mul]
end P58.Design

end

section
-- Rent58

/-! Redistribute diagonal mass among pairs via allot. For each pair, cert
checks the resulting 2×2 block is PSD by exact integer arithmetic. The
budget lemma shows that each low vertex retains positive diagonal mass.
The most delicate case is a vertex of deficit 1 opposite one of deficit
3 (bigPay): extra allotment if many high neighbors in common is financed
by savings from low pairs outside the gap. -/
open Finset
namespace P58.Design
variable (P : Design)

def allot (m i j g t : ℕ) : ℤ :=
  if i = 1 then
    if j = 1 then if m = 7 ∨ g = 1 then 68 else 21
    else if j = 2 then if m = 7 then 103 else 119
    else 170 + (if g = 1 then 47*((t-4 : ℕ) : ℤ) else 0)
  else if i = 2 then
    if j = 1 then if m = 7 then 25 else 17
    else 84
  else 41

def charge (m i j g t : ℕ) : ℤ :=
  allot m i j g t + rent i*g + (rent i-18)*t

def crossTerm (i j g t : ℕ) : ℤ := 21*(i : ℤ)*j - 126*g - 18*t

def diagLeft (i : ℕ) : ℤ := 126*(7-(i : ℤ)) + 21*i*i - rent i*(2+7*i)

set_option maxHeartbeats 1000000 in
private theorem cert : ∀ m : Fin 2, ∀ i j : Fin 3, ∀ g : Fin 2, ∀ t : Fin 17,
    let a := i.val+1; let b := j.val+1; let n := m.val+6
    n+a+b ≤ 10 → t.val+g.val ≤ 2+7*a → t.val+g.val ≤ 2+7*b →
    0 < charge n a b g t ∧ crossTerm a b g t ^ 2 ≤ charge n a b g t * charge n b a g t := by
  decide +kernel

variable {P}
theorem rentSum (P : Design) : ∑ i ∈ P.low, P.d i = 8 := by
  rw [← P.sum_d]
  exact sum_subset (subset_univ _) fun i _ h => by simpa [low] using h

theorem rentPos {i} (hi : i ∈ P.low) : 1 ≤ P.d i := (mem_filter.mp hi).2

theorem peerSum {i} (hi : i ∈ P.low) :
    ∑ j ∈ P.low.erase i, (P.d j - 1) = 9 - (P.low.card + P.d i) ∧ P.low.card + P.d i ≤ 9 := by
  have h := add_sum_erase P.low P.d hi
  rw [P.rentSum] at h
  have e := sum_congr (s₁ := P.low.erase i) rfl (fun j hj => Nat.sub_add_cancel (rentPos (mem_erase.mp hj).2))
  rw [sum_add_distrib,sum_const,card_erase_of_mem hi,smul_eq_mul,mul_one] at e
  have := card_pos.mpr ⟨i,hi⟩
  omega

theorem peerBound {i j} (hi : i ∈ P.low) (hj : j ∈ P.low.erase i) :
    P.low.card + P.d i + P.d j ≤ 10 := by
  have e := single_le_sum (f := fun l => P.d l - 1) (fun l _ => Nat.zero_le _) hj
  obtain ⟨h,b⟩ := peerSum hi
  omega

theorem countH_le (P : Design) (i j : Pt) : P.countH i j ≤ (P.gap i ∩ P.high).card :=
  card_le_card inter_subset_left

theorem countH_bound {i j} (hj : j ∈ P.low) : P.countH i j + P.miss i j ≤ 2 + 7*P.d i := by
  have := P.countH_le i j
  rw [← P.max_card_split]
  unfold miss
  split
  · next h => have : 0 < (P.gap i ∩ P.low).card := card_pos.mpr ⟨j,mem_inter.mpr ⟨h,hj⟩⟩; omega
  · omega

def pay (P : Design) (i j : Pt) := allot P.low.card (P.d i) (P.d j) (P.miss i j) (P.countH i j)

def item (P : Design) (x : Pt → ℚ) (i j : Pt) :=
  (charge P.low.card (P.d i) (P.d j) (P.miss i j) (P.countH i j) : ℚ) * x i ^ 2 +
    (crossTerm (P.d i) (P.d j) (P.miss i j) (P.countH i j) : ℚ) * x i * x j

private theorem square (a b c : ℤ) (x y : ℚ) (h : 0 < a ∧ c^2 ≤ a*b) :
    0 ≤ ((a : ℚ)*x^2 + c*x*y) + (b*y^2+c*y*x) := by
  obtain ⟨h,k⟩ := h
  qify at h k
  apply nonneg_of_mul_nonneg_right _ h
  nlinarith [sq_nonneg ((a : ℚ)*x + c*y), mul_le_mul_of_nonneg_right k (sq_nonneg y)]

theorem item_nonneg (hm : 6 ≤ P.low.card) (hm' : P.low.card ≤ 7) (x : Pt → ℚ)
    {i j} (hi : i ∈ P.low) (hj : j ∈ P.low.erase i) : 0 ≤ P.item x i j + P.item x j i := by
  have p := rentPos hi
  have q := rentPos (mem_erase.mp hj).2
  have b := peerBound hi hj
  have l := countH_bound (i := i) (mem_erase.mp hj).2
  have r := countH_bound (i := j) hi
  rw [P.count_symm j i,P.miss_symm j i] at r
  have g : P.miss i j ≤ 1 := by unfold miss; split <;> omega
  have k := cert ⟨P.low.card-6,by omega⟩ ⟨P.d i-1,by omega⟩ ⟨P.d j-1,by omega⟩
    ⟨P.miss i j,by omega⟩ ⟨P.countH i j,by omega⟩
  dsimp only at k
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel p,Nat.sub_add_cancel q] at k
  unfold item
  rw [P.count_symm j i,P.miss_symm j i,show crossTerm (P.d j) (P.d i) (P.miss i j) (P.countH i j) =
    crossTerm (P.d i) (P.d j) (P.miss i j) (P.countH i j) by unfold crossTerm; ring]
  exact square _ _ _ _ _ (k b l r)

theorem sumMiss (P : Design) (i : Pt) :
    ∑ j ∈ P.low.erase i, (P.miss i j : ℤ) = (P.gap i ∩ P.low).card := by
  have t := P.miss_sum i (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at t
  exact_mod_cast t

private theorem bigPay {i j} (hi : i ∈ P.low) (hj : j ∈ P.low.erase i) (di : P.d i = 1)
    (dj : P.d j = 3) (hm : P.low.card = 6) : ∑ k ∈ P.low.erase i, P.pay i k < 444 := by
  let S := P.low.erase i
  have hc : S.card = 5 := by simp [S,hi,hm]
  have u (k) (hk : k ∈ S.erase j) : P.pay i k ≤ 21 + 47*(P.miss i k : ℤ) := by
    have h := (peerSum hi).1
    rw [← add_sum_erase _ _ hj, dj, di, hm] at h
    have z := single_le_sum (f := fun l => P.d l - 1) (fun l _ => Nat.zero_le _) hk
    have p := rentPos (mem_erase.mp (mem_erase.mp hk).2).2
    unfold S at z
    have dk : P.d k = 1 := by omega
    simp [pay,allot,di,dk,hm,miss]; split <;> norm_num
  have s := sum_le_sum u
  rw [sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul, card_erase_of_mem hj,hc] at s
  have t := P.sumMiss i
  rw [← add_sum_erase _ _ hj] at t ⊢
  have r := P.max_card_split i
  rw [di] at r
  have b := P.countH_le i j
  change P.pay i j + (∑ k ∈ S.erase j, P.pay i k) < 444
  change (P.miss i j : ℤ) + (∑ k ∈ S.erase j, (P.miss i k : ℤ)) = _ at t
  have w : P.pay i j = 170 + (if P.miss i j = 1 then 47*((P.countH i j - 4 : ℕ) : ℤ) else 0) := by simp [pay,allot,di,dj]
  have n : 0 ≤ ∑ k ∈ S.erase j, (P.miss i k : ℤ) := sum_nonneg fun _ _ => by positivity
  have n2 : ∑ k ∈ S.erase j, (P.miss i k : ℤ) ≤ 4 := by
    have e := sum_le_card_nsmul (S.erase j) (fun k => (P.miss i k : ℤ)) 1 (fun k _ => by simp [miss]; split <;> norm_num)
    rw [card_erase_of_mem (show j ∈ S from hj),hc] at e; simpa using e
  rw [w]; split <;> omega

theorem budget {i} (hi : i ∈ P.low) (hm : 6 ≤ P.low.card) (hm' : P.low.card ≤ 7) :
    ∑ j ∈ P.low.erase i, P.pay i j < diagLeft (P.d i) := by
  have helper (a b : ℤ) (h : a*((P.low.card - 1 : ℕ) : ℤ)+b*((9-(P.low.card + P.d i) : ℕ) : ℤ) < diagLeft (P.d i))
      (z : ∀ j ∈ P.low.erase i, P.pay i j ≤ a+b*((P.d j - 1 : ℕ) : ℤ)) :
      ∑ j ∈ P.low.erase i, P.pay i j < diagLeft (P.d i) := by
    have t := sum_le_sum z
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hi,← mul_sum,← Nat.cast_sum,(peerSum hi).1,mul_comm _ a] at t
    exact t.trans_lt h
  have lo := rentPos hi
  have up := (peerSum hi).2
  by_cases hz : ∃ j ∈ P.low.erase i, P.d j = 3
  · obtain ⟨j,hj,dj⟩ := hz
    have := peerBound hi hj
    have di : P.d i = 1 := by omega
    rw [di]; exact bigPay hi hj di dj (by omega)
  push Not at hz
  have cases : (P.low.card = 6 ∧ P.d i = 1) ∨ (P.low.card = 6 ∧ P.d i = 2) ∨
      (P.low.card = 6 ∧ P.d i = 3) ∨ (P.low.card = 7 ∧ P.d i = 1) ∨ (P.low.card = 7 ∧ P.d i = 2) := by omega
  rcases cases with ⟨m,d⟩|⟨m,d⟩|⟨m,d⟩|⟨m,d⟩|⟨m,d⟩
  · refine helper 68 51 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,m,d]; split_ifs <;> omega
  · refine helper 17 67 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,m,d]; split_ifs <;> omega
  · refine helper 41 0 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,d]
  · refine helper 68 35 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,m,d]; split_ifs <;> omega
  · refine helper 25 0 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,m,d]; split_ifs <;> omega
end P58.Design

end

section
-- Large58

/-! Combine the high-vertex and low-pair bounds. A nonzero kernel vector
must attain its largest absolute value at a low vertex, contradicting
strict positivity of the reduced form for 6 or 7 low vertices. -/
open Finset
namespace P58.Design
variable (P : Design)

private theorem item_form (x : Pt → ℚ) (i j : Pt) :
    P.item x i j = (P.pay i j : ℚ)*x i^2 + rent (P.d i)*x i^2*(P.miss i j : ℚ)
      + 21*P.d i*x i*(P.d j*x j) - 126*x i*(P.miss i j*x j) - P.countH i j*P.adjust i j x := by
  unfold item pay charge crossTerm adjust
  push_cast
  ring

private def rest (x : Pt → ℚ) (i : Pt) : ℚ :=
    ((diagLeft (P.d i) : ℚ) - ∑ j ∈ P.low.erase i, (P.pay i j : ℚ)) * x i^2

set_option maxHeartbeats 600000 in
private theorem row_form (x : Pt → ℚ) (i) (hi : i ∈ P.low)
    (eq : (7 - (P.d i : ℚ))*x i + P.d i/6 * (∑ j ∈ P.low, P.d j*x j) = ∑ j ∈ P.gap i, x j) :
    P.rest x i + (∑ j ∈ P.low.erase i, P.item x i j) =
    126*x i*(∑ h ∈ P.gap i ∩ P.high, x h) - ∑ h ∈ P.gap i ∩ P.high, P.cost i x (P.gap h ∩ P.low) := by
  have m : ∑ j ∈ P.low.erase i, (P.miss i j : ℚ) = (P.gap i ∩ P.low).card := by
    exact_mod_cast P.sumMiss i
  have b := P.max_card_split i
  qify at b
  rw [← P.max_sum_split i, ← add_sum_erase P.low _ hi] at eq
  simp_rw [P.item_form]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, m,
    ← mul_sum, ← mul_sum, P.miss_sum, P.cost_sum]
  unfold rest diagLeft
  push_cast
  linear_combination 126*x i*eq + (rent (P.d i) : ℚ)*x i^2*b

private theorem sum_item (x : Pt → ℚ) (hm : 6 ≤ P.low.card) (hm' : P.low.card ≤ 7) :
    0 ≤ ∑ i ∈ P.low, ∑ j ∈ P.low.erase i, P.item x i j := by
  have sw : (∑ i ∈ P.low, ∑ j ∈ P.low.erase i, P.item x i j) =
      (∑ i ∈ P.low, ∑ j ∈ P.low.erase i, P.item x j i) := by
    have f (i) : P.low.erase i = P.low.filter (· ≠ i) := by ext; simp [and_comm]
    simp_rw [f,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [ne_comm]
  have h : 0 ≤ ∑ i ∈ P.low, ∑ j ∈ P.low.erase i, (P.item x i j + P.item x j i) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => item_nonneg hm hm' x hi hj
  simp_rw [sum_add_distrib] at h
  linarith

theorem large (hm : 6 ≤ P.low.card) (hd : P.M.det = 0) : P.low.card = 8 := by
  obtain ⟨x,a,ha,ha',_,_,hh,eq⟩ := P.max_kernel hd
  by_contra h
  have hm' : P.low.card ≤ 7 := by
    have := (peerSum ha).2
    have := rentPos ha
    omega
  have r (i) (hi : i ∈ P.low) : (∑ j ∈ P.low.erase i, (P.pay i j : ℚ)) < (diagLeft (P.d i) : ℚ) := by
    exact_mod_cast budget hi hm hm'
  have pos : 0 < ∑ i ∈ P.low, P.rest x i := by
    apply sum_pos' (fun i hi => mul_nonneg (sub_nonneg.mpr (r i hi).le) (sq_nonneg (x i)))
    exact ⟨a,ha,mul_pos (sub_pos.mpr (r a ha)) (by simp [ha'])⟩
  have e := sum_congr rfl (fun i hi => P.row_form x i hi (eq i))
  rw [sum_add_distrib,sum_sub_distrib] at e
  linarith only [pos,e,P.sum_item x hm hm',P.highLump x hh]

#print axioms large
end P58.Design

end

section
-- More58

open Finset
namespace P58.Design
variable (P : Design)

theorem gap_even : Even (∑ i ∈ P.low, (P.gap i ∩ P.low).card) := by
  let f (i j : Pt) : ℕ := if i < j ∧ j ∈ P.gap i then 1 else 0
  refine ⟨∑ i ∈ P.low, ∑ j ∈ P.low, f i j, ?_⟩
  have sw := sum_comm (s := P.low) (t := P.low) (f := f)
  rw [sw, ← sw, show ∀ a : ℕ, a + a = a + a from fun _ => rfl]
  conv_rhs => rhs; rw [sw]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show P.gap i ∩ P.low = P.low.filter (· ∈ P.gap i) by ext; simp [and_comm],
    card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [f,h,not_lt.mpr h.le]
  · subst j; simp [f, P.max_not_gap]
  · simp [f,h,not_lt.mpr h.le, P.symm_gap i j]

theorem more (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card ≤ 53) (hd : P.M.det = 0) : False := by
  obtain ⟨x,le,hb,_,lb,eq⟩ := P.maxEight hm hu hd
  obtain ⟨k,hk⟩ := P.gap_even
  let C (i : Pt) := P.low \ insert i (P.gap i)
  have hC (i j) : j ∈ C i ↔ j ∈ P.low ∧ j ≠ i ∧ j ∉ P.gap i := by simp [C]
  have pts (i) (hi : i ∈ P.low) (j) (hj : j ∈ C i) : 12/7 ≤ x i + x j := by
    obtain ⟨hl,hn,_⟩ := (hC i j).mp hj
    have hs : ({i,j} : Finset Pt) ⊆ P.low := by intro l hh; simp at hh; rcases hh with rfl|rfl <;> assumption
    have hv := sum_sdiff (f := x) hs
    have t := sum_le_card_nsmul (P.low \ {i,j}) x 1 (fun l _ => le l)
    rw [card_sdiff_of_subset hs,hm,card_insert_of_notMem (by simp [hn.symm]),card_singleton] at t
    simp [hn.symm] at hv
    norm_num at t
    linarith
  have sw : ∑ i ∈ P.low, ∑ j ∈ C i, x i = ∑ i ∈ P.low, ∑ j ∈ C i, x j := by
    have cc (i) : C i = P.low.filter (fun j => j ≠ i ∧ j ∉ P.gap i) := by ext; simp [hC]
    simp_rw [cc, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp [P.symm_gap i j, ne_comm]
  have pt (i) (hi : i ∈ P.low) : (C i).card*(12/7 : ℚ) ≤ (∑ j ∈ C i, x i)+(∑ j ∈ C i, x j) := by
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul] using sum_le_sum (pts i hi)
  have b := sum_le_sum pt
  rw [sum_add_distrib, sw, ← sum_mul, ← Nat.cast_sum] at b
  have c : (∑ i ∈ P.low, (P.gap i ∩ P.low).card) + (∑ i ∈ P.low, (C i).card) = 56 := by
    rw [← sum_add_distrib]
    trans ∑ _i ∈ P.low, 7
    · apply sum_congr rfl
      intro i hi
      unfold C
      have := P.max_counts i hi
      omega
    simp [hm]
  have c' : 4 ≤ ∑ i ∈ P.low, (C i).card := by omega
  have r (i) (hi : i ∈ P.low) :
      42*x i + 6*(∑ j ∈ C i, x j) ≤ 5*(∑ j ∈ P.low, x j) + (2 + (C i).card : ℚ)*(12/7) := by
    have t := sum_le_card_nsmul (P.gap i ∩ P.high) x (2/7) fun h hh => hb h (mem_inter.mp hh).2
    have u := P.max_card_split i
    rw [hu i hi] at u
    have v : (P.gap i ∩ P.high).card = 2 + (C i).card := by
      unfold C
      have := P.max_counts i hi
      omega
    rw [nsmul_eq_mul, v, Nat.cast_add] at t
    rw [show C i = _ from rfl, eq i hi]
    linarith only [t]
  have rr := sum_le_sum r
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_mul,
      sum_add_distrib, sum_const, nsmul_eq_mul, hm, ← Nat.cast_sum] at rr
  qify at c'
  push_cast at rr
  push_cast at b
  linarith only [rr,b,c',lb]

#print axioms more
end P58.Design

end

section
-- Iso58

open Finset
namespace P58.Design
variable (P : Design)

private theorem sumPairs {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β]
    (A : Finset α) (F : α → Finset β) (G : β → Finset α) (h : ∀ i x, i ∈ G x ↔ x ∈ F i) :
    ∑ x, (A ∩ G x).card * ((A ∩ G x).card - 1) =
    ∑ i ∈ A, ∑ j ∈ A.erase i, (F i ∩ F j).card := by
  have H (i) : ∑ j ∈ A.erase i, (F i ∩ F j).card = ∑ x ∈ F i, (A.erase i ∩ G x).card := by
    simp_rw [← filter_mem_eq_inter, card_filter, h]
    rw [sum_comm]
  have E (i) : F i = univ.filter (fun x => x ∈ F i) := by simp
  simp_rw [H]
  conv_rhs => enter [2,i]; rw [E i, sum_filter]
  rw [sum_comm (s := A)]
  apply sum_congr rfl; intro x _
  rw [← sum_filter, show A.filter (fun i => x ∈ F i) = A ∩ G x by ext; simp [h]]
  conv_lhs => rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl; intro i hi
  rw [show A.erase i ∩ G x = (A ∩ G x).erase i by ext; simp, card_erase_of_mem hi]

private theorem pairLow (hm : P.low.card = 8)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) :
    ∑ x, (P.low ∩ P.R x).card * ((P.low ∩ P.R x).card - 1) ≤ 2 := by
  rw [sumPairs P.low P.T P.R (fun i x => P.inc x i)]
  have h (i) (hi : i ∈ P.low) :
      (P.gap i ∩ P.low).card + ∑ j ∈ P.low.erase i, (P.T i ∩ P.T j).card ≤ 7 := by
    rw [show P.gap i ∩ P.low = (P.low.erase i).filter (fun j => Disjoint (P.T i) (P.T j)) by
          ext; simp [gap, ne_comm]; tauto, card_filter, ← sum_add_distrib]
    calc
      _ ≤ ∑ _j ∈ P.low.erase i, 1 := by
        apply sum_le_sum; intro j hj
        split
        · rename_i hd; simp [disjoint_iff_inter_eq_empty.mp hd]
        · simpa using P.dualLin i j (mem_erase.mp hj).1.symm
      _ = 7 := by simp [card_erase_of_mem hi, hm]
  have H := sum_le_sum h
  rw [sum_add_distrib, hc, sum_const, smul_eq_mul, hm] at H
  omega

theorem isoEight (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) : P.iso.card ≤ 3 := by
  have hs : ∑ x, (P.low ∩ P.R x).card = 56 := by
    have h (i) (hi : i ∈ P.low) : (P.T i).card = 7 := by
      have := hu i hi; unfold d at this; omega
    have he : ∑ x, (P.low ∩ P.R x).card = ∑ i ∈ P.low, (univ ∩ P.T i).card := by
      simp_rw [← filter_mem_eq_inter, card_filter, P.inc]; rw [sum_comm]
    simp_rw [he, univ_inter]; rw [sum_congr rfl h]; simp [hm]
  have hp : P.pureRows.card ≤ 3 := by
    have h : 2 * P.pureRows.card + 2 * ∑ x, (P.low ∩ P.R x).card ≤
        ∑ x, (2 + (P.low ∩ P.R x).card * ((P.low ∩ P.R x).card - 1)) := by
      rw [pureRows, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro x _
      split
      · rename_i hd; simp [disjoint_iff_inter_eq_empty.mp hd]
      · simp only [mul_zero, zero_add]; generalize (P.low ∩ P.R x).card = a
        by_cases ha : a = 0
        · simp [ha]
        · nlinarith [Nat.sub_add_cancel (show 1 ≤ a by omega),
                     Nat.mul_sub_left_distrib a a 1, Nat.sub_add_cancel (show a * 1 ≤ a * a by nlinarith)]
    rw [hs, sum_add_distrib, sum_const, smul_eq_mul, card_univ, show Fintype.card Row = 58 by simp [Row]] at h
    have := P.pairLow hm hc
    omega
  have h : 2 * P.iso.card ≤ 6 := by
    calc
      _ = ∑ _i ∈ P.iso, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ P.iso, (P.pureRows ∩ P.T i).card * ((P.pureRows ∩ P.T i).card - 1) := by
        apply sum_le_sum; intro i hi
        obtain ⟨hh,hs'⟩ := mem_filter.mp hi
        have hh' := P.pureThrough hh
        rw [inter_eq_left.mpr hs', P.twoGapHigh hh] at hh'
        exact Nat.mul_le_mul (by omega : 2 ≤ _) (by omega : 1 ≤ _)
      _ ≤ ∑ i, (P.pureRows ∩ P.T i).card * ((P.pureRows ∩ P.T i).card - 1) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ ≤ 6 := by
        rw [sumPairs P.pureRows P.R P.T (fun x i => (P.inc x i).symm)]
        calc
          _ ≤ ∑ _x ∈ P.pureRows, 2 := by
            apply sum_le_sum; intro x hx
            exact (sum_le_sum (s := P.pureRows.erase x) (fun y hy => P.lin x y (mem_erase.mp hy).1.symm)).trans (by simp [card_erase_of_mem hx]; omega)
          _ ≤ 6 := by simp; omega
  omega
end P58.Design
#print axioms P58.Design.isoEight

end

section
-- One58


open Finset
namespace P58.Design
variable (P : Design)

/-- Sum of the coordinates of a normalized kernel vector over the high
neighbours of low vertices. Isolated highs cost more but are rare. -/
private theorem oneHigh (x : Pt → ℚ) (hx : ∀ i, x i ≤ 1)
    (hh : ∀ h ∈ P.high, x h ≤ 2/7) (hk : ∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j)
    (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) :
    (∑ i ∈ P.low, ∑ h ∈ P.gap i ∩ P.high, x h) ≤ 192/49 := by
  have h1 (h) (hh' : h ∈ P.high) :
      49 * x h ≤ 9 + if h ∈ P.iso then 5 else 0 := by
    split
    · linarith [hh h hh']
    · rename_i hn
      have hk' : ¬ P.gap h ⊆ P.low := fun H => hn (mem_filter.mpr ⟨hh',H⟩)
      obtain ⟨k,hk1,hk2⟩ := not_subset.mp hk'
      have h2 : ∑ j ∈ (P.gap h).erase k, x j ≤ 1 := by
        exact (sum_le_sum (s := (P.gap h).erase k) (fun i _ => hx i)).trans
          (by simp [card_erase_of_mem hk1, P.twoGapHigh hh'])
      have h3 := hk h hh'
      rw [← add_sum_erase _ _ hk1] at h3
      linarith [hh k (mem_sdiff.mpr ⟨mem_univ _,hk2⟩)]
  have h2 : (∑ i ∈ P.low, (P.gap i ∩ P.high).card) = 18 := by
    have hc' (i) (hi : i ∈ P.low) : (P.gap i ∩ P.high).card + (P.gap i ∩ P.low).card = 9 := by
      rw [show P.gap i ∩ P.high = P.gap i \ P.low by ext; simp [high],
        card_sdiff_add_card_inter, P.card_gap, hu i hi]
    have := sum_congr rfl hc'
    rw [sum_add_distrib, hc, sum_const, smul_eq_mul, hm] at this
    omega
  have h3 : (∑ i ∈ P.low, (P.gap i ∩ P.iso).card) ≤ 6 := by
    have h3' : ∑ i ∈ P.low, (P.gap i ∩ P.iso).card =
        ∑ h ∈ P.iso, (P.low ∩ P.gap h).card := by
      simp_rw [inter_comm (P.gap _) P.iso, ← filter_mem_eq_inter, card_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun h _ => sum_congr rfl (fun i _ => by simp only [P.symm_gap h i]))
    rw [h3']
    have hh' (h) (hi : h ∈ P.iso) : (P.low ∩ P.gap h).card = 2 := by
      rw [inter_eq_right.mpr (mem_filter.mp hi).2,P.twoGapHigh (mem_filter.mp hi).1]
    rw [sum_congr rfl hh', sum_const, smul_eq_mul]
    have := P.isoEight hm hu hc
    omega
  have hs (i : Pt) : 49 * ∑ h ∈ P.gap i ∩ P.high, x h ≤
      ((P.gap i ∩ P.high).card : ℚ) * 9 + ((P.gap i ∩ P.iso).card : ℚ) * 5 := by
    rw [mul_sum]
    refine (sum_le_sum (fun h hh' => h1 h (mem_inter.mp hh').2)).trans ?_
    rw [sum_add_distrib, ← sum_filter,
      show (P.gap i ∩ P.high).filter (fun h => h ∈ P.iso) = P.gap i ∩ P.iso by
        ext; simp [iso]; tauto]
    simp
  have := sum_le_sum (s := P.low) (fun i _ => hs i)
  rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, ← Nat.cast_sum, ← Nat.cast_sum, h2] at this
  norm_num at this
  have hh' : ((∑ i ∈ P.low, (P.gap i ∩ P.iso).card : ℕ) : ℚ) ≤ 6 := by exact_mod_cast h3
  rw [Nat.cast_sum] at hh'
  linarith

private theorem oneLow (x : Pt → ℚ) (hx : ∀ i, x i ≤ 1)
    (hs : 54/7 ≤ ∑ i ∈ P.low, x i) (hm : P.low.card = 8)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) :
    10/7 ≤ (∑ i ∈ P.low, ∑ j ∈ P.low \ insert i (P.gap i), x j) := by
  have h (i) (hi : i ∈ P.low) : 5/7 ≤ x i := by
    have h1 := sum_le_sum (s := P.low.erase i) (fun j _ => hx j)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, hm] at h1
    rw [← add_sum_erase _ _ hi] at hs
    norm_num at h1; linarith
  have he (i) (hi : i ∈ P.low) :
      (P.low \ insert i (P.gap i)).card + (P.gap i ∩ P.low).card = 7 := by
    have hf : P.low ∩ insert i (P.gap i) = insert i (P.gap i ∩ P.low) := by
      ext; simp; grind
    have H := card_sdiff_add_card_inter P.low (insert i (P.gap i))
    rw [hf, card_insert_of_notMem (by simp [gap]), hm] at H
    omega
  have := sum_congr rfl he
  rw [sum_add_distrib, hc, sum_const, smul_eq_mul, hm] at this
  have he' : ∑ i ∈ P.low, (P.low \ insert i (P.gap i)).card = 2 := by omega
  have ht (i : Pt) : ((P.low \ insert i (P.gap i)).card : ℚ) * (5/7) ≤
      ∑ j ∈ P.low \ insert i (P.gap i), x j := by
    simpa using sum_le_sum (s := P.low \ insert i (P.gap i)) (fun j hj => h j (mem_sdiff.mp hj).1)
  have H := sum_le_sum (s := P.low) (fun i _ => ht i)
  rw [← sum_mul, ← Nat.cast_sum, he'] at H
  linarith

theorem oneCoveredAux (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54)
    (x : Pt → ℚ) (hx : ∀ i, x i ≤ 1)
    (hh : ∀ h ∈ P.high, x h ≤ 2/7) (hk : ∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j)
    (hs : 54/7 ≤ ∑ i ∈ P.low, x i)
    (he : ∀ i ∈ P.low, 42*x i + 6*(∑ j ∈ P.low \ insert i (P.gap i), x j) =
      5*(∑ j ∈ P.low, x j)+6*(∑ h ∈ P.gap i ∩ P.high, x h)) : False := by
  have h1 := P.oneHigh x hx hh hk hm hu hc
  have h2 := P.oneLow x hx hs hm hc
  have h3 := sum_congr rfl he
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, hm, ← mul_sum] at h3
  norm_num at h3
  linarith

theorem oneCovered (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) (hd : P.M.det = 0) : False := by
  obtain ⟨x,hx,hh,hk,hs,he⟩ := P.maxEight hm hu hd
  exact P.oneCoveredAux hm hu hc x hx hh hk hs he

end P58.Design
#print axioms P58.Design.oneCovered

end

section
-- FourEval
/-! Eliminate the all-ones vector in the matrix 336*S (replace last row and column
by sums, then take Schur complement, scaled by total t). The resulting 3×3
symmetric matrix has positive diagonal d,e,f and negative offdiagonal -g,-h,-i
(indexed by opposite vertex). Test positive definiteness before adding b.
Otherwise exhaust b on first three vertices, then remaining b at each vertex
using parity and a divisibility filter. If singular, check cofactor mod 101. -/
namespace P58.Four

def run (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => f 0
  | m+1 => f (m+1) && run m f

structure Raw where
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  i : Nat
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  a : Nat
  b : Nat
  c : Nat
  factor : Nat

def nonsq (n : Nat) := run 100 fun i => n % 101 != i*i % 101

def minor (W : Raw) (p q r g h i : Nat) :=
  W.x*W.x*(q*r-g*g) + W.y*W.y*(p*r-h*h) + W.z*W.z*(p*q-i*i) +
  2*W.x*W.y*(r*i+g*h) + 2*W.x*W.z*(q*h+i*g) + 2*W.y*W.z*(p*g+i*h)

def small (p q r g h i : Nat) := p*g*g + q*h*h + r*i*i + 2*g*h*i

def test (W : Raw) (p q r g h i : Nat) : Bool :=
  p*q*r != small p q r g h i ||
    (p*q ≥ i*i && q*r ≥ g*g && p*r ≥ h*h && nonsq (W.factor * W.t * minor W p q r g h i))

def inner (W : Raw) (d e f g h i a b c : Nat) : Bool :=
  run (a/2) fun s =>
  let p := d + 7*W.t*(a-2*s)
  run (b/2) fun t =>
  let q := e + 7*W.t*(b-2*t)
  (p*g*g + q*h*h + 2*g*h*i) % (p*q-i*i) != 0 ||
  run (c/2) fun u =>
  let r := f + 7*W.t*(c-2*u)
  test W p q r g h i

def outer (W : Raw) : Bool :=
  (W.d * W.e > W.i*W.i && W.d * W.e * W.f > small W.d W.e W.f W.g W.h W.i) ||
  run (min W.a W.b) fun i => run (min (W.a-i) W.c) fun h =>
  run (min (W.b-i) (W.c-h)) fun g =>
  inner W (W.d+7*W.t*(h+i)) (W.e+7*W.t*(g+i)) (W.f+7*W.t*(g+h))
    (W.g+7*W.t*g) (W.h+7*W.t*h) (W.i+7*W.t*i) (W.a-i-h) (W.b-i-g) (W.c-h-g)

structure Edges where
  u : Nat
  v : Nat
  w : Nat
  l : Nat
  m : Nat
  n : Nat

def Edges.sum (E : Edges) := E.u+E.v+E.w+E.l+E.m+E.n

def Edges.x (E : Edges) := E.v+E.w+E.l
def Edges.y (E : Edges) := E.u+E.w+E.m
def Edges.z (E : Edges) := E.u+E.v+E.n

def diag (t d g a r : Nat) := (56*(40+d*d+g)+8*a)*t - (56*13*d*t+r*r)
def off (t d e g a r s : Nat) := r*s+(336*g+48*a)*t - (56*d*e*t)
def row (d g a : Nat) := 2240-(280*d+280*g+40*a)
def remn (d g a : Nat) := 2+7*d-(g+a)

def raw (d e f : Nat) (G A : Edges) : Raw :=
  let t := 6720 - (560*G.sum+80*A.sum)
  let x := row d G.x A.x
  let y := row e G.y A.y
  let z := row f G.z A.z
  ⟨diag t d G.x A.x x, diag t e G.y A.y y, diag t f G.z A.z z,
    off t e f G.u A.u y z, off t d f G.v A.v x z, off t d e G.w A.w x y,
    x, y, z, t, remn d G.x A.x, remn e G.y A.y, remn f G.z A.z, if A.sum == 1 then 6 else 2⟩

def trial (d e f : Nat) (G A : Edges) : Bool :=
  let W := raw d e f G A
  W.d > 0 && W.e > 0 && W.f > 0 && W.g > 0 && W.h > 0 && W.i > 0 && W.x > 0 && W.y > 0 && W.z > 0 && W.t > 0 && outer W

def ass (d e f : Nat) (G : Edges) (x : Nat) :=
  run x fun u => run (x-u) fun v => run (x-u-v) fun w => run (x-u-v-w) fun l =>
  run (x-u-v-w-l) fun m => trial d e f G ⟨u,v,w,l,m,x-u-v-w-l-m⟩

def segment (d e f u v w : Nat) :=
  run 1 fun l => run 1 fun m => run 1 fun n =>
  let G : Edges := ⟨u,v,w,l,m,n⟩
  (G.sum != 4 || ass d e f G 1) && (G.sum != 3 || ass d e f G 3)

def solve (d e f : Nat) :=
  run 1 fun u => run 1 fun v => run 1 fun w => segment d e f u v w

set_option maxHeartbeats 0

end P58.Four
end

section
-- FourResults

namespace P58.Four
set_option maxHeartbeats 0
theorem seg111 : segment 1 1 1 1 1 1 = true := by decide +kernel
theorem seg110 : segment 1 1 1 1 1 0 = true := by decide +kernel
theorem seg101 : segment 1 1 1 1 0 1 = true := by decide +kernel
theorem seg100 : segment 1 1 1 1 0 0 = true := by decide +kernel
theorem seg011 : segment 1 1 1 0 1 1 = true := by decide +kernel
theorem seg010 : segment 1 1 1 0 1 0 = true := by decide +kernel
theorem seg001 : segment 1 1 1 0 0 1 = true := by decide +kernel
theorem seg000 : segment 1 1 1 0 0 0 = true := by decide +kernel
theorem solves111 : solve 1 1 1 = true := by
  simp [solve, run, seg111, seg110, seg101, seg100, seg011, seg010, seg001, seg000]
theorem solves112 : solve 1 1 2 = true := by decide +kernel
theorem solves113 : solve 1 1 3 = true := by decide +kernel
theorem solves122 : solve 1 2 2 = true := by decide +kernel
theorem solves222 : solve 2 2 2 = true := by decide +kernel

end P58.Four
end

section
-- Small58

open Finset Matrix
namespace P58.Plan
namespace Tiny

-- Symmetric entries after multiplication by 336.
def diagZ (d g a b : ℕ) : ℤ := 2240 - 728*(d:ℤ) + 56*d*d + 56*g + 8*a + 7*b
def offZ (d e g a b : ℕ) : ℤ := 56*(d:ℤ)*e - 336*g - 48*a - 7*b
def coeff (m x : ℕ) : ℤ := 6 * 48^((59-m-x)/2) * 7^x
def reject (v : ℤ) := !(v.natAbs.sqrt * v.natAbs.sqrt == v.natAbs)

theorem not_square {v : ℤ} (h : reject v) (hs : IsSquare (v:ℚ)) : False := by
  obtain ⟨w,rfl⟩ := Rat.isSquare_intCast_iff.mp hs
  simp [reject, Int.natAbs_mul, Nat.sqrt_eq] at h

-- Universal check over an inclusive interval.
def test (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec (p 0) (fun i r => r && p (i+1)) n

theorem checked {n : ℕ} {p : ℕ → Bool} (h : test n p) {i : ℕ} (hi : i ≤ n) : p i := by
  induction n with
  | zero => cases hi; exact h
  | succ n ih =>
    change (test n p && p (n+1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl|lt
    · exact h.2
    · exact ih h.1 (Nat.le_of_lt_succ lt)

def ok2 (d e x : ℕ) :=
  let A := diagZ d 1 1 x
  let B := diagZ e 1 1 x
  let R := offZ d e 1 1 x
  !(A * B == R * R) || reject (coeff 2 1 * 336 * A)

def ok3 (d e f g h i a b c x y z : ℕ) :=
  let A := diagZ d (g+h) (a+b) (x+y)
  let B := diagZ e (g+i) (a+c) (x+z)
  let C := diagZ f (h+i) (b+c) (y+z)
  let R := offZ d e g a x
  let S := offZ d f h b y
  let T := offZ e f i c z
  !(A*B*C + 2*R*S*T == A*T*T + B*S*S + C*R*R) || reject (coeff 3 (a+b+c) * (A*B-R*R))

def bound (d g h a b : ℕ) := 2 + 7*d - (g+h+a+b)
-- Determinant affine in the last matching count z. Only test the
-- candidate from exact division (or all candidates if identically zero).
def byDiv (t s : ℤ) (n : ℕ) (p : ℕ → Bool) :=
  if s.natAbs == 0 then !(t.natAbs == 0) || test n p else
  !(t.natAbs % s.natAbs == 0) || decide (n < t.natAbs / s.natAbs) || p (t.natAbs / s.natAbs)

theorem byDiv_ok {t s : ℤ} {n : ℕ} {p : ℕ → Bool} (h : byDiv t s n p)
    {z : ℕ} (hz : z ≤ n) (he : t + s*z = 0) : p z := by
  have ht : t.natAbs = z * s.natAbs := by
    rw [eq_neg_of_add_eq_zero_left he, Int.natAbs_neg, Int.natAbs_mul, mul_comm, Int.natAbs_natCast]
  unfold byDiv at h
  by_cases hs : s.natAbs = 0
  · simp [ht,hs] at h
    exact checked h hz
  · have hm := Nat.mul_div_cancel z (Nat.pos_of_ne_zero hs)
    simpa [ht,hs,hm,not_lt_of_ge hz] using h

def sweep (d e f g h i a b c x y n : ℕ) :=
  let A := diagZ d (g+h) (a+b) (x+y)
  let B := diagZ e (g+i) (a+c) x
  let C := diagZ f (h+i) (b+c) y
  let R := offZ d e g a x
  let S := offZ d f h b y
  let T := offZ e f i c 0
  byDiv (A*B*C + 2*R*S*T - (A*T*T + B*S*S + C*R*R))
    (7*(A*(B+C+2*T)-(R+S)*(R+S))) n (ok3 d e f g h i a b c x y)

theorem sweep_ok {d e f g h i a b c x y z n : ℕ}
    (hs : sweep d e f g h i a b c x y n) (hz : z ≤ n) :
    ok3 d e f g h i a b c x y z := by
  by_cases ht : diagZ d (g+h) (a+b) (x+y) * diagZ e (g+i) (a+c) (x+z) * diagZ f (h+i) (b+c) (y+z) +
      2*offZ d e g a x*offZ d f h b y*offZ e f i c z =
      diagZ d (g+h) (a+b) (x+y)*offZ e f i c z*offZ e f i c z +
      diagZ e (g+i) (a+c) (x+z)*offZ d f h b y*offZ d f h b y +
      diagZ f (h+i) (b+c) (y+z)*offZ d e g a x*offZ d e g a x
  · apply byDiv_ok hs hz
    simp only [diagZ,offZ,Nat.cast_add,Nat.cast_zero] at ht ⊢
    linear_combination ht
  · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (by simpa using ht))

def calc3 (d e f g h i a b c : ℕ) :=
  let D := bound d g h a b
  let E := bound e g i a c
  let F := bound f h i b c
  test D fun x => test (D-x) fun y => sweep d e f g h i a b c x y (min (E-x) (F-y))

def scan (d e f : ℕ) :=
  test 1 fun g => test 1 fun h => test 1 fun i =>
  test 2 fun a => test 2 fun b => test 2 fun c =>
    !(2*(g+h+i)+a+b+c == 6 && a+b+c ≤ 2) || calc3 d e f g h i a b c

set_option maxHeartbeats 4000000
theorem checked3 (d e f g h i a b c x y z : ℕ)
    (hp : 0 < d) (hle : d ≤ e) (hle' : e ≤ f) (ht : d + e + f = 8)
    (hg : g ≤ 1) (hh : h ≤ 1) (hi : i ≤ 1)
    (ha : a+b+c ≤ 2) (hc : 2*(g+h+i)+a+b+c = 6)
    (hx : x+y ≤ bound d g h a b) (hy : x+z ≤ bound e g i a c)
    (hz : y+z ≤ bound f h i b c) : ok3 d e f g h i a b c x y z := by
  have hs : scan d e f := by
    have hd : (d=1 ∧ e=1 ∧ f=6) ∨ (d=1 ∧ e=2 ∧ f=5) ∨ (d=1 ∧ e=3 ∧ f=4) ∨
        (d=2 ∧ e=2 ∧ f=4) ∨ (d=2 ∧ e=3 ∧ f=3) := by omega
    rcases hd with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      decide +kernel
  unfold scan at hs
  have hh := checked (checked (checked (checked (checked (checked hs hg) hh) hi)
    (show a ≤ 2 by omega)) (show b ≤ 2 by omega)) (show c ≤ 2 by omega)
  have hcal : calc3 d e f g h i a b c := by simpa only [beq_iff_eq.mpr hc, decide_eq_true ha, Bool.true_and, Bool.not_true, Bool.false_or] using hh
  unfold calc3 at hcal
  exact sweep_ok (checked (checked hcal (show x ≤ _ by omega)) (show y ≤ _ by omega)) (by omega)

-- Restrict an (n+1)-by-(n+1) matrix to its first n indices.
theorem remove_last {n : ℕ} (M : Matrix (Fin (n+2)) (Fin (n+2)) ℚ) :
    (M.submatrix (Subtype.val : {j // j ≠ Fin.last (n+1)} → _) Subtype.val).det =
      (M.submatrix Fin.castSucc Fin.castSucc).det := by
  let e : Fin (n+1) ≃ {j // j ≠ Fin.last (n+1)} :=
    (Fin.succAboveOrderIso (Fin.last (n+1))).toEquiv.trans
      (Equiv.subtypeEquivRight (fun x => by simp))
  rw [← Matrix.det_submatrix_equiv_self e,Matrix.submatrix_submatrix]
  change (M.submatrix (Fin.last (n+1)).succAbove (Fin.last (n+1)).succAbove).det = _
  rw [Fin.succAbove_last]

theorem diagS {m} (Z : Plan m) (i : Fin m) :
    Z.S i i = (diagZ (Z.d i) (∑ t, Z.g i t) (∑ t, Z.a i t) (∑ t, Z.b i t) : ℚ) / 336 := by
  simp [S,diagZ]; ring

theorem offS {m} (Z : Plan m) (i j : Fin m) (ne : i ≠ j) :
    Z.S i j = (offZ (Z.d i) (Z.d j) (Z.g i j) (Z.a i j) (Z.b i j) : ℚ) / 336 := by
  simp [S,offZ,ne]; ring

theorem symS {m} (Z : Plan m) (i j : Fin m) : Z.S j i = Z.S i j := by
  by_cases h : i = j
  · rw [h]
  rw [offS Z i j h,offS Z j i (Ne.symm h),Z.gs j i,Z.asy j i,Z.bs j i]
  unfold offZ; ring_nf

theorem square (m x : ℕ) (v : ℤ) (t : ℚ)
    (h : IsSquare (6 * (48:ℚ)^((59-m-x)/2) * 7^x * t))
    (e : t * (336 * 336) = (v:ℚ)) : IsSquare ((coeff m x * v : ℤ) : ℚ) := by
  rw [Int.cast_mul, ← e, ← mul_assoc]
  simp only [coeff, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
  exact h.mul (show IsSquare (336 * 336 : ℚ) from ⟨336,rfl⟩)

theorem blocked2 (Z : Plan 2) (A B R : ℤ)
    (ha : Z.S 0 0 = (A:ℚ) / 336) (hb : Z.S 1 1 = (B:ℚ) / 336)
    (hr : Z.S 0 1 = (R:ℚ) / 336)
    (ok : (!(A*B == R*R) || reject (coeff 2 Z.X * 336 * A)) = true) : ¬ Z.Valid := by
  rintro ⟨hd,hs⟩
  rw [Matrix.det_fin_two,ha,hb,hr,symS Z 0 1,hr] at hd
  have he : A*B = R*R := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 112896 * hd
  simp only [he,beq_self_eq_true,Bool.not_true,Bool.false_or] at ok
  have ht := hs (Fin.last 1)
  rw [remove_last,Matrix.det_fin_one] at ht
  change IsSquare (_ * Z.S 0 0) at ht
  rw [ha] at ht
  rw [mul_assoc] at ok
  exact not_square ok (square 2 Z.X _ _ ht (by push_cast; ring))

theorem blocked3 (Z : Plan 3) (A B C R S T : ℤ)
    (ha : Z.S 0 0 = (A:ℚ) / 336) (hb : Z.S 1 1 = (B:ℚ) / 336)
    (hc : Z.S 2 2 = (C:ℚ) / 336) (hr : Z.S 0 1 = (R:ℚ) / 336)
    (hs : Z.S 0 2 = (S:ℚ) / 336) (ht : Z.S 1 2 = (T:ℚ) / 336)
    (ok : (!(A*B*C + 2*R*S*T == A*T*T + B*S*S + C*R*R) ||
      reject (coeff 3 Z.X * (A*B-R*R))) = true) : ¬ Z.Valid := by
  rintro ⟨hd,hq⟩
  rw [Matrix.det_fin_three,symS Z 0 1,symS Z 0 2,symS Z 1 2,ha,hb,hc,hr,hs,ht] at hd
  have he : A*B*C + 2*R*S*T = A*T*T + B*S*S + C*R*R := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 37933056 * hd
  simp only [he,beq_self_eq_true,Bool.not_true,Bool.false_or] at ok
  have hh := hq (Fin.last 2)
  rw [remove_last,Matrix.det_fin_two] at hh
  change IsSquare (_ * (Z.S 0 0 * Z.S 1 1 - Z.S 0 1 * Z.S 1 0)) at hh
  rw [symS Z 0 1,ha,hb,hr] at hh
  exact not_square ok (square 3 Z.X _ _ hh (by push_cast; ring))

end Tiny
open Tiny

-- Two low vertices force one leave edge and one isolated high vertex.
theorem small2 (Z : Plan 2) : ¬ Z.Valid := by
  have hg := Z.gg 0 1
  have hc := Z.count
  have hb := Z.bound
  obtain ⟨k,hk⟩ := Z.rem 0
  have h := Z.tot
  simp only [Fin.sum_univ_two,Z.gd,Z.ad,Z.bd,Z.gs 1 0,Z.asy 1 0] at hc hb hk h
  have ha : Z.a 0 1 = 1 := by omega
  have he : Z.g 0 1 = 1 := by omega
  have hx : Z.X = 1 := by simp [X,Fin.sum_univ_two,Z.ad,Z.asy 1 0,ha]
  have hd := Z.sorted (show (0 : Fin 2) ≤ 1 by decide)
  have hp := Z.pos 0
  have ck : test 4 (fun d => d == 0 || test (7*d) (ok2 d (8-d))) := by decide +kernel
  have ok' := checked ck (show Z.d 0 ≤ 4 by omega)
  rw [beq_eq_false_iff_ne.mpr hp.ne',Bool.false_or] at ok'
  have ok := checked ok' (show Z.b 0 1 ≤ _ by omega)
  rw [show 8 - Z.d 0 = Z.d 1 by omega] at ok
  refine blocked2 Z (diagZ (Z.d 0) 1 1 (Z.b 0 1)) (diagZ (Z.d 1) 1 1 (Z.b 0 1))
    (offZ (Z.d 0) (Z.d 1) 1 1 (Z.b 0 1)) ?_ ?_ ?_ (by rw [hx]; exact ok)
  · simp [diagS,Fin.sum_univ_two,Z.gd,Z.ad,Z.bd,he,ha]
  · simp [diagS,Fin.sum_univ_two,Z.gd,Z.ad,Z.bd,Z.gs 1 0,Z.asy 1 0,Z.bs 1 0,he,ha]
  · rw [offS Z 0 1 (by decide),ha,he]

theorem small3 (Z : Plan 3) : ¬ Z.Valid := by
  have hc := Z.count
  have hb := Z.bound
  obtain ⟨k,hk⟩ := Z.rem 0
  obtain ⟨l,hl⟩ := Z.rem 1
  obtain ⟨m,hm⟩ := Z.rem 2
  have h := Z.tot
  simp only [Fin.sum_univ_three,Z.gd,Z.ad,Z.bd,Z.gs 1 0,Z.asy 1 0,Z.bs 1 0,
    Z.gs 2 0,Z.asy 2 0,Z.bs 2 0,Z.gs 2 1,Z.asy 2 1,Z.bs 2 1] at hc hb hk hl hm h
  have hx : Z.X = Z.a 0 1 + Z.a 0 2 + Z.a 1 2 := by
    simp only [X,Fin.sum_univ_three,Z.ad,Z.asy 1 0,Z.asy 2 0,Z.asy 2 1]
    omega
  have ok := checked3 (Z.d 0) (Z.d 1) (Z.d 2) (Z.g 0 1) (Z.g 0 2) (Z.g 1 2)
    (Z.a 0 1) (Z.a 0 2) (Z.a 1 2) (Z.b 0 1) (Z.b 0 2) (Z.b 1 2) (Z.pos 0)
    (Z.sorted (by decide)) (Z.sorted (by decide)) (by omega) (Z.gg _ _) (Z.gg _ _)
    (Z.gg _ _) (by omega) (by omega) (by unfold Tiny.bound; omega) (by unfold Tiny.bound; omega)
    (by unfold Tiny.bound; omega)
  refine blocked3 Z _ _ _ _ _ _ (diagS Z 0) (diagS Z 1) (diagS Z 2)
    (offS Z 0 1 (by decide)) (offS Z 0 2 (by decide)) (offS Z 1 2 (by decide)) ?_
  simp only [hx,Fin.sum_univ_three,Z.gd,Z.ad,Z.bd,Z.gs 1 0,Z.asy 1 0,Z.bs 1 0,
    Z.gs 2 0,Z.asy 2 0,Z.bs 2 0,Z.gs 2 1,Z.asy 2 1,Z.bs 2 1,add_zero,zero_add]
  exact ok

end P58.Plan

end

section
-- FourScan


namespace P58.Four
set_option maxHeartbeats 5000000

theorem ran {n : ℕ} {f : ℕ → Bool} (h : run n f) (k : ℕ) (hk : k ≤ n) : f k := by
  induction n with
  | zero => cases hk; exact h
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    rcases hk.eq_or_lt with rfl|lt
    · exact h.1
    · exact ih h.2 (Nat.le_of_lt_succ lt)

theorem passed {d e f j : ℕ} (G A : Edges) (hd : 0 < d) (he : d ≤ e) (hf : e ≤ f)
    (hj : f ≤ j) (ht : d+e+f+j = 8) (hg : G.u ≤ 1 ∧ G.v ≤ 1 ∧ G.w ≤ 1 ∧ G.l ≤ 1 ∧ G.m ≤ 1 ∧ G.n ≤ 1)
    (ha : A.sum ≤ 4) (hc : 2*G.sum+A.sum = 9) : trial d e f G A := by
  have H : solve d e f := by
    have : (d=1 ∧ e=1 ∧ f=1) ∨ (d=1 ∧ e=1 ∧ f=2) ∨ (d=1 ∧ e=1 ∧ f=3) ∨
        (d=1 ∧ e=2 ∧ f=2) ∨ (d=2 ∧ e=2 ∧ f=2) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact solves111
    · exact solves112
    · exact solves113
    · exact solves122
    · exact solves222
  obtain ⟨hu,hv,hw,hl,hm,hn⟩ := hg
  unfold solve at H
  have hs := ran (ran (ran H _ hu) _ hv) _ hw
  unfold segment at hs
  have HH : (G.sum != 4 || ass d e f G 1) && (G.sum != 3 || ass d e f G 3) :=
    ran (ran (ran hs _ hl) _ hm) _ hn
  have hh : ass d e f G A.sum := by
    rcases (show (G.sum=4 ∧ A.sum=1) ∨ (G.sum=3 ∧ A.sum=3) by omega) with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h']; simpa [h] using (Bool.and_eq_true _ _ |>.mp HH).1
    · rw [h']; simpa [h] using (Bool.and_eq_true _ _ |>.mp HH).2
  unfold ass Edges.sum at hh
  have h1 := ran hh A.u (by omega)
  have h2 := ran h1 A.v (by omega)
  have h3 := ran h2 A.w (by omega)
  have h4 := ran h3 A.l (by omega)
  have h5 := ran h4 A.m (by omega)
  rw [show A.u+A.v+A.w+A.l+A.m+A.n-A.u-A.v-A.w-A.l-A.m = A.n by omega] at h5
  exact h5

def D (p q r g h i : ℤ) := p*q*r - (p*g*g + q*h*h + r*i*i + 2*g*h*i)

theorem inc (p q r g h i s : ℤ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hs : 0 ≤ s) (hd : 0 < D p q r g h i) :
    0 < D (p+s) q r g h i ∧ 0 < D (p+s) (q+s) r g h (i+s) := by
  unfold D at hd ⊢
  have pq : 0 < p*q-i*i := pos_of_mul_pos_left (b := r) (by
    linarith only [hd, show 0 ≤ p*g*g + q*h*h + 2*g*h*i by positivity]) hr.le
  have qr : 0 < q*r-g*g := pos_of_mul_pos_left (b := p) (by
    linarith only [hd, show 0 ≤ r*i*i + q*h*h + 2*g*h*i by positivity]) hp.le
  have t : 0 < p+q-2*i := pos_of_mul_pos_left (b := p) (by
    linarith only [pq, sq_nonneg (p-i)]) hp.le
  have z : 0 < r*(p+q-2*i)-(g+h)^2 := pos_of_mul_pos_left (b := p*q-i*i) (by
    linarith only [mul_pos hd t, sq_nonneg ((p-i)*g-(q-i)*h)]) pq.le
  constructor
  · linarith only [hd, mul_nonneg hs qr.le]
  · linarith only [hd, mul_nonneg hs z.le]

theorem cycle {p q r g h i : ℤ} (hd : 0 < D p q r g h i) : 0 < D q r p h i g := by
  unfold D at *; linear_combination hd

theorem grow {p q r g h i : ℕ} (a b c u v w : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hd : p*q*r > small p q r g h i) :
    0 < D (p+w+v+a) (q+w+u+b) (r+u+v+c) (g+u) (h+v) (i+w) := by
  have A : 0 < D p q r g h i := by
    unfold D; apply sub_pos.mpr; unfold small at hd; exact_mod_cast hd
  have B := (inc _ _ _ _ _ _ w (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) A).2
  have C := (inc _ _ _ _ _ _ u (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle B)).2
  have E := (inc _ _ _ _ _ _ v (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle C)).2
  have F := (inc _ _ _ _ _ _ a (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle E)).1
  have J := (inc _ _ _ _ _ _ b (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle F)).1
  have K := (inc _ _ _ _ _ _ c (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle J)).1
  exact cycle K

theorem testOK {W : Raw} {p q r g h i : ℕ} (ho : test W p q r g h i)
    (hd : p*q*r = small p q r g h i) :
    i*i ≤ p*q ∧ g*g ≤ q*r ∧ h*h ≤ p*r ∧ ¬ IsSquare ((W.factor*W.t*minor W p q r g h i : ℕ) : ℚ) := by
  simp [test,hd,and_assoc] at ho
  refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
  intro H
  have H' : IsSquare (((W.factor*W.t*minor W p q r g h i : ℕ) : ℤ) : ℚ) := by simpa using H
  obtain ⟨k,hk⟩ := Rat.isSquare_intCast_iff.mp H'
  have he := congrArg Int.natAbs hk
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at he
  have hn := ho.2.2.2
  unfold nonsq at hn
  rw [he] at hn
  have hb := ran hn (k.natAbs%101) (by omega)
  simp [Nat.mul_mod] at hb

variable (W : Raw) (B : Edges)
def P := W.d+7*W.t*(B.v+B.w)+7*W.t*B.l
def Q := W.e+7*W.t*(B.u+B.w)+7*W.t*B.m
def R := W.f+7*W.t*(B.u+B.v)+7*W.t*B.n
def U := W.g+7*W.t*B.u
def V := W.h+7*W.t*B.v
def Y := W.i+7*W.t*B.w

theorem scanned (ho : outer W) (hp : W.d > 0) (hq : W.e > 0) (hr : W.f > 0)
    (ha : ∃ k, B.x + 2*k = W.a) (hb : ∃ k, B.y + 2*k = W.b) (hc : ∃ k, B.z + 2*k = W.c)
    (hd : P W B * Q W B * R W B = small (P W B) (Q W B) (R W B) (U W B) (V W B) (Y W B)) :
    test W (P W B) (Q W B) (R W B) (U W B) (V W B) (Y W B) := by
  unfold outer at ho
  rw [Bool.or_eq_true] at ho
  rcases ho with ht|ht
  · simp at ht
    have hh := grow (7*W.t*B.l) (7*W.t*B.m) (7*W.t*B.n) (7*W.t*B.u) (7*W.t*B.v) (7*W.t*B.w) hp hq hr ht.2
    have hn : D (P W B) (Q W B) (R W B) (U W B) (V W B) (Y W B) = 0 := by
      unfold D; apply sub_eq_zero.mpr; unfold small at hd; exact_mod_cast hd
    simp only [P,Q,R,U,V,Y,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,D] at hn hh
    exfalso; apply (ne_of_gt hh); linear_combination hn
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  unfold Edges.x at ha
  unfold Edges.y at hb
  unfold Edges.z at hc
  have h1 := ran ht B.w (by omega)
  have h2 := ran h1 B.v (by omega)
  have h3 := ran h2 B.u (by omega)
  unfold inner at h3
  have h4 := ran h3 a (by omega)
  dsimp only at h4
  have h5 := ran h4 b (by omega)
  rw [show W.a-B.w-B.v-2*a = B.l by omega, show W.b-B.w-B.u-2*b = B.m by omega, Bool.or_eq_true] at h5
  rcases h5 with h5|h5
  · have eq : (P W B * (U W B) * (U W B) + Q W B * (V W B) * (V W B) + 2*U W B*V W B*Y W B) =
        (P W B*Q W B-Y W B*Y W B)*R W B := by
      rw [Nat.sub_mul]; unfold small at hd
      rw [hd, show Y W B * Y W B * R W B = R W B * Y W B * Y W B by ring]; omega
    exfalso
    unfold P Q U V Y at eq
    simp [eq] at h5
  have h6 := ran h5 c (by omega)
  rw [show W.c-B.v-B.u-2*c = B.n by omega] at h6
  exact h6

end P58.Four
end

section
-- FourDet

open Matrix Finset
namespace P58.Four
set_option maxHeartbeats 5000000

def cubic (p q r g h i : ℚ) := p*q*r - (p*g*g + q*h*h + r*i*i + 2*g*h*i)
def adj (p q r g h i x y z : ℚ) :=
  x*x*(q*r-g*g) + y*y*(p*r-h*h) + z*z*(p*q-i*i) +
  2*x*y*(r*i+g*h) + 2*x*z*(q*h+i*g) + 2*y*z*(p*g+i*h)

theorem expand4 (M : Matrix (Fin 4) (Fin 4) ℚ) : M.det =
  M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
  M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
  M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
  M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three, Fin.succAbove]
  ring

open Plan.Tiny

theorem transform (Z : Plan 4) (x y z t : ℚ)
    (hx : 336 * (∑ j, Z.S 0 j) = x) (hy : 336 * (∑ j, Z.S 1 j) = y)
    (hz : 336 * (∑ j, Z.S 2 j) = z) (ht : 336 * (∑ i, ∑ j, Z.S i j) = t)
    (hd : Z.S.det = 0) :
    cubic (336*t*Z.S 0 0-x*x) (336*t*Z.S 1 1-y*y) (336*t*Z.S 2 2-z*z)
      (y*z-336*t*Z.S 1 2) (x*z-336*t*Z.S 0 2) (x*y-336*t*Z.S 0 1) = 0 := by
  simp only [Fin.sum_univ_four, symS Z 0 1, symS Z 0 2, symS Z 0 3, symS Z 1 2,
    symS Z 1 3, symS Z 2 3, expand4] at hx hy hz ht hd
  have ha : Z.S 0 3 = x/336-Z.S 0 0-Z.S 0 1-Z.S 0 2 := by linarith only [hx]
  have hb : Z.S 1 3 = y/336-Z.S 0 1-Z.S 1 1-Z.S 1 2 := by linarith only [hy]
  have hc : Z.S 2 3 = z/336-Z.S 0 2-Z.S 1 2-Z.S 2 2 := by linarith only [hz]
  have he : Z.S 3 3 = (t-2*(x+y+z))/336 + Z.S 0 0 + Z.S 1 1 + Z.S 2 2 +
      2*(Z.S 0 1+Z.S 0 2+Z.S 1 2) := by linarith only [hx,hy,hz,ht]
  rw [ha,hb,hc,he] at hd
  unfold cubic
  linear_combination 336^4*t^2*hd

theorem factorSquare (X : ℕ) (f t v : ℚ) (hx : X=1 ∨ X=3) (hf : f = if X=1 then 6 else 2)
    (hs : IsSquare (6 * (48:ℚ)^((59-4-X)/2) * 7^X * v)) :
    IsSquare (f*t*((336*t)^3*v)) := by
  rcases hx with rfl|rfl
  · have h := hs.mul (show IsSquare ((t^2*7/48^12)^2) from ⟨_,sq _⟩)
    convert h using 1; rw [hf]; norm_num; ring
  · have h := hs.mul (show IsSquare ((t^2/(12*48^11))^2) from ⟨_,sq _⟩)
    convert h using 1; rw [hf]; norm_num; ring

theorem minorSquare (Z : Plan 4) (x y z t f : ℚ) (hx : Z.X=1 ∨ Z.X=3)
    (hf : f = if Z.X=1 then 6 else 2) (hv : Z.Valid)
    (hd : cubic (336*t*Z.S 0 0-x*x) (336*t*Z.S 1 1-y*y) (336*t*Z.S 2 2-z*z)
      (y*z-336*t*Z.S 1 2) (x*z-336*t*Z.S 0 2) (x*y-336*t*Z.S 0 1) = 0) :
    IsSquare (f*t*adj (336*t*Z.S 0 0-x*x) (336*t*Z.S 1 1-y*y) (336*t*Z.S 2 2-z*z)
      (y*z-336*t*Z.S 1 2) (x*z-336*t*Z.S 0 2) (x*y-336*t*Z.S 0 1) x y z) := by
  have hs := hv.2 (Fin.last 3)
  rw [remove_last,det_fin_three] at hs
  have h := factorSquare _ _ t _ hx hf hs
  convert h using 1
  congr 1
  simp only [submatrix_apply, show (0 : Fin 3).castSucc = 0 by rfl,
    show (1 : Fin 3).castSucc = 1 by rfl, show (2 : Fin 3).castSucc = 2 by rfl,
    symS Z 0 1,symS Z 0 2,symS Z 1 2]
  unfold cubic at hd
  unfold adj
  linear_combination -hd

variable (Z : Plan 4) (W : Raw) (B : Edges)

theorem blocked (hp : W.d > 0) (hq : W.e > 0) (hr : W.f > 0) (ho : outer W)
    (ha : ∃ k, B.x + 2*k = W.a) (hb : ∃ k, B.y + 2*k = W.b) (hc : ∃ k, B.z + 2*k = W.c)
    (hX : Z.X=1 ∨ Z.X=3) (hf : (W.factor:ℚ) = if Z.X=1 then 6 else 2)
    (hx : 336 * (∑ j, Z.S 0 j) = W.x) (hy : 336 * (∑ j, Z.S 1 j) = W.y)
    (hz : 336 * (∑ j, Z.S 2 j) = W.z) (ht : 336 * (∑ i, ∑ j, Z.S i j) = W.t)
    (hP : 336*W.t*Z.S 0 0-(W.x:ℚ)*W.x = P W B)
    (hQ : 336*W.t*Z.S 1 1-(W.y:ℚ)*W.y = Q W B)
    (hR : 336*W.t*Z.S 2 2-(W.z:ℚ)*W.z = R W B)
    (hU : (W.y:ℚ)*W.z-336*W.t*Z.S 1 2 = U W B)
    (hV : (W.x:ℚ)*W.z-336*W.t*Z.S 0 2 = V W B)
    (hY : (W.x:ℚ)*W.y-336*W.t*Z.S 0 1 = Y W B) : ¬ Z.Valid := by
  intro hv
  have hd := transform Z _ _ _ _ hx hy hz ht hv.1
  have hs := minorSquare Z _ _ _ _ _ hX hf hv hd
  rw [hP,hQ,hR,hU,hV,hY] at hd hs
  have he : P W B * Q W B * R W B = small (P W B) (Q W B) (R W B) (U W B) (V W B) (Y W B) := by
    unfold cubic at hd
    unfold small
    exact_mod_cast sub_eq_zero.mp hd
  obtain ⟨hi,hg,hh,hn⟩ := testOK (scanned W B ho hp hq hr ha hb hc he) he
  apply hn
  rw [Nat.cast_mul,Nat.cast_mul]
  unfold minor
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hi,Nat.cast_sub hg,Nat.cast_sub hh,Nat.cast_ofNat]
  exact hs

end P58.Four
end

section
-- Four58

namespace P58.Four
open Finset Plan.Tiny
set_option maxHeartbeats 5000000

def edges (f : Fin 4 → Fin 4 → ℕ) : Edges :=
  ⟨f 1 2, f 0 2, f 0 1, f 0 3, f 1 3, f 2 3⟩

theorem rsum (Z : Plan 4) (i : Fin 4) :
    336 * (∑ j, Z.S i j) = 2240 - (280 * (Z.d i : ℚ) + 280 * ∑ j, (Z.g i j : ℚ) + 40 * ∑ j, (Z.a i j : ℚ)) := by
  have ht : (∑ j, (Z.d j : ℚ)) = 8 := by exact_mod_cast Z.tot
  have hh (j : Fin 4) : Z.S i j = (Z.d i:ℚ)*Z.d j/6 +
      (if i=j then ((7 - (Z.d i : ℚ)) - (2 + 7 * (Z.d i : ℚ) - ∑ t, (Z.g i t : ℚ)) / 6 +
      (∑ t, (Z.a i t : ℚ)) / 42 + (∑ t, (Z.b i t : ℚ)) / 48) else 0) -
      (Z.g i j : ℚ) - (Z.a i j : ℚ) / 7 - (Z.b i j : ℚ) / 48 := by
    by_cases h : i = j
    · subst j; simp [Plan.S,Z.gd,Z.ad,Z.bd]
    · simp [Plan.S,h]; ring
  simp only [hh,sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum,ht,sum_ite_eq,mem_univ,ite_true]
  ring

theorem rows (Z : Plan 4) (i : Fin 4) (g a : ℕ) (hg : ∑ j, Z.g i j = g) (ha : ∑ j, Z.a i j = a)
    (h : 0 < row (Z.d i) g a) : 336 * (∑ j, Z.S i j) = row (Z.d i) g a := by
  unfold row at *
  rw [rsum,Nat.cast_sub (by omega),← hg,← ha]
  push_cast
  rfl

theorem diags (Z : Plan 4) (i : Fin 4) (g a b c t x : ℕ)
    (hg : ∑ j, Z.g i j = g) (ha : ∑ j, Z.a i j = a) (hb : ∑ j, Z.b i j = b+c)
    (h : 0 < diag t (Z.d i) g a x) :
    336*t*Z.S i i-(x:ℚ)*x = (↑(diag t (Z.d i) g a x + 7*t*b + 7*t*c) : ℚ) := by
  unfold diag at *
  rw [diagS,hg,ha,hb]
  simp only [Nat.cast_add,Nat.cast_sub (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp h)),diagZ]
  push_cast
  ring

theorem offs (Z : Plan 4) (i j : Fin 4) (hn : i ≠ j) (t x y : ℕ)
    (h : 0 < off t (Z.d i) (Z.d j) (Z.g i j) (Z.a i j) x y) :
    (x:ℚ)*y-336*t*Z.S i j = (↑(off t (Z.d i) (Z.d j) (Z.g i j) (Z.a i j) x y + 7*t*Z.b i j) : ℚ) := by
  unfold off at *
  rw [offS Z i j hn]
  simp only [Nat.cast_add,Nat.cast_sub (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp h)),offZ]
  push_cast
  ring

theorem sums (f : Fin 4 → Fin 4 → ℕ) (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2*(edges f).sum := by
  simp only [Fin.sum_univ_four,hd,hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2,Edges.sum,edges]
  omega

theorem total (Z : Plan 4) (G A : Edges) (hg : ∑ i, ∑ j, Z.g i j = 2*G.sum)
    (ha : ∑ i, ∑ j, Z.a i j = 2*A.sum) (h : 0 < 6720 - (560*G.sum+80*A.sum)) :
    336 * (∑ i, ∑ j, Z.S i j) = (↑(6720 - (560*G.sum+80*A.sum)) : ℚ) := by
  rw [Nat.cast_sub (by omega),mul_sum]
  simp only [rsum,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin]
  have ht := Z.tot
  have he := congrArg Nat.cast (α := ℕ) (β := ℚ) hg
  have hf := congrArg Nat.cast (α := ℕ) (β := ℚ) ha
  have hh := congrArg Nat.cast (α := ℕ) (β := ℚ) ht
  push_cast at he hf hh ⊢
  rw [he,hf,hh]; norm_num; ring

theorem remains (Z : Plan 4) (i : Fin 4) (g a b : ℕ)
    (hg : ∑ j, Z.g i j = g) (ha : ∑ j, Z.a i j = a) (hb : ∑ j, Z.b i j = b) :
    ∃ k, b + 2*k = remn (Z.d i) g a := by
  obtain ⟨k,hk⟩ := Z.rem i
  simp only [sum_add_distrib,hg,ha,hb] at hk
  exact ⟨k,by unfold remn; omega⟩

end P58.Four
namespace P58.Plan
open Finset Four
set_option maxHeartbeats 5000000

theorem small4 (Z : Plan 4) : ¬ Z.Valid := by
  let G := edges Z.g
  let A := edges Z.a
  let B := edges Z.b
  let W := raw (Z.d 0) (Z.d 1) (Z.d 2) G A
  have hg : ∑ i, ∑ j, Z.g i j = 2*G.sum := sums _ Z.gs Z.gd
  have ha : ∑ i, ∑ j, Z.a i j = 2*A.sum := sums _ Z.asy Z.ad
  have hx : Z.X = A.sum := by unfold X; omega
  have hb := Z.bound
  have hc := Z.count
  simp only [sum_add_distrib,← mul_sum,hg,ha] at hc
  have hs := passed G A (Z.pos 0) (Z.sorted (show (0:Fin 4) ≤ 1 by decide))
    (Z.sorted (show (1:Fin 4) ≤ 2 by decide)) (Z.sorted (show (2:Fin 4) ≤ 3 by decide))
    (by simpa [Fin.sum_univ_four] using Z.tot)
    ⟨Z.gg _ _,Z.gg _ _,Z.gg _ _,Z.gg _ _,Z.gg _ _,Z.gg _ _⟩ (by omega) (by omega)
  have h : 0 < W.d ∧ 0 < W.e ∧ 0 < W.f ∧ 0 < W.g ∧ 0 < W.h ∧ 0 < W.i ∧
      0 < W.x ∧ 0 < W.y ∧ 0 < W.z ∧ 0 < W.t ∧ outer W := by
    simpa only [trial,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hs
  obtain ⟨hd,he,hf,hu,hv,hw,hX,hY,hZ,ht,ho⟩ := h
  have g0 : ∑ j, Z.g 0 j = G.x := by
    simp only [Fin.sum_univ_four,Z.gd,G,edges,Edges.x]; omega
  have a0 : ∑ j, Z.a 0 j = A.x := by
    simp only [Fin.sum_univ_four,Z.ad,A,edges,Edges.x]; omega
  have b0 : ∑ j, Z.b 0 j = B.x := by
    simp only [Fin.sum_univ_four,Z.bd,B,edges,Edges.x]; omega
  have g1 : ∑ j, Z.g 1 j = G.y := by
    simp only [Fin.sum_univ_four,Z.gd,Z.gs 1 0,G,edges,Edges.y]; omega
  have a1 : ∑ j, Z.a 1 j = A.y := by
    simp only [Fin.sum_univ_four,Z.ad,Z.asy 1 0,A,edges,Edges.y]; omega
  have b1 : ∑ j, Z.b 1 j = B.y := by
    simp only [Fin.sum_univ_four,Z.bd,Z.bs 1 0,B,edges,Edges.y]; omega
  have g2 : ∑ j, Z.g 2 j = G.z := by
    simp only [Fin.sum_univ_four,Z.gd,Z.gs 2 0,Z.gs 2 1,G,edges,Edges.z]; omega
  have a2 : ∑ j, Z.a 2 j = A.z := by
    simp only [Fin.sum_univ_four,Z.ad,Z.asy 2 0,Z.asy 2 1,A,edges,Edges.z]; omega
  have b2 : ∑ j, Z.b 2 j = B.z := by
    simp only [Fin.sum_univ_four,Z.bd,Z.bs 2 0,Z.bs 2 1,B,edges,Edges.z]; omega
  refine blocked Z W B hd he hf ho (remains Z 0 _ _ _ g0 a0 b0)
    (remains Z 1 _ _ _ g1 a1 b1) (remains Z 2 _ _ _ g2 a2 b2) (by omega) ?_
    (rows Z 0 _ _ g0 a0 hX) (rows Z 1 _ _ g1 a1 hY) (rows Z 2 _ _ g2 a2 hZ)
    (total Z G A hg ha ht) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [W,raw,hx]
  · exact diags Z 0 _ _ (B.v+B.w) B.l W.t W.x g0 a0 b0 hd
  · exact diags Z 1 _ _ (B.u+B.w) B.m W.t W.y g1 a1 b1 he
  · exact diags Z 2 _ _ (B.u+B.v) B.n W.t W.z g2 a2 b2 hf
  · exact offs Z 1 2 (by decide) W.t W.y W.z hu
  · exact offs Z 0 2 (by decide) W.t W.x W.z hv
  · exact offs Z 0 1 (by decide) W.t W.x W.y hw

#print axioms small4

end P58.Plan
end

section
-- Energy58

open Finset Matrix
namespace P58.Plan.Five

abbrev I := Fin 5
abbrev Cost := I → I → ℚ

def D (d : ℕ) : ℚ := 40 - 13 * (d : ℚ) + (d:ℚ)^2

def edge (p g a b : ℕ) (u v x y : ℚ) : ℚ :=
  u*x^2 + v*y^2 + 2*(p:ℚ)*x*y + ((g:ℚ) + a/7)*(x^2 + y^2 - 12*x*y) + b/8*(x-y)^2

variable (Z : Plan 5)

def Side (C : Cost) (i j : I) (x y : ℚ) : ℚ :=
  C i j*x^2 + 6*Z.S i j*x*y - (if i=j then 6*Z.S i i*x^2 else 0) +
    ((Z.g i j : ℚ) + Z.a i j/7 + Z.b i j/8)*x^2

def Margin (C : Cost) (i : I) : ℚ := D (Z.d i) - ∑ j, C i j

def Good (C : Cost) : Prop := ∀ i j, i ≠ j → ∀ x y : ℚ,
    0 ≤ edge (Z.d i * Z.d j) (Z.g i j) (Z.a i j) (Z.b i j) (C i j) (C j i) x y

theorem side_pair (C : Cost) {i j : I} (h : i ≠ j) (x y : ℚ) :
    Side Z C i j x y + Side Z C j i y x =
      edge (Z.d i * Z.d j) (Z.g i j) (Z.a i j) (Z.b i j) (C i j) (C j i) x y := by
  simp only [Side, S, of_apply, ite_eq_right h, ite_eq_right h.symm, edge, Nat.cast_mul,
    Z.gs j i, Z.asy j i, Z.bs j i]
  ring

theorem side_sum (C : Cost) {x : I → ℚ} (hx : Z.S *ᵥ x = 0) (i : I) :
    Margin Z C i*x i^2 + ∑ j, Side Z C i j (x i) (x j) = 0 := by
  have hi : ∑ j, Z.S i j * x j = 0 := congrFun hx i
  have he : (∑ j, 6*Z.S i j*x i*x j) = 0 := by
    rw [show (fun j => 6*Z.S i j*x i*x j) = fun j => (6*x i)*(Z.S i j*x j) by funext; ring,
      ← mul_sum,hi,mul_zero]
  simp only [Side, Margin, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ,
    ↓reduceIte, he, ← sum_mul]
  simp only [S, of_apply, ↓reduceIte, D, ← sum_div]
  ring

theorem cert (C : Cost) (hc : Good Z C) (h0 : ∀ i, C i i = 0) (hm : ∀ i, 0 ≤ Margin Z C i)
    (hs : Z.S.det = 0) : ∃ x : I → ℚ, x ≠ 0 ∧ (∀ i, 0 < Margin Z C i → x i = 0) ∧
      ∀ i j, i ≠ j → edge (Z.d i * Z.d j) (Z.g i j) (Z.a i j) (Z.b i j)
         (C i j) (C j i) (x i) (x j) = 0 := by
  obtain ⟨x,hx,h⟩ := exists_mulVec_eq_zero_iff.mpr hs
  let M (i : I) := Margin Z C i * x i^2
  let T (i j : I) := Side Z C i j (x i) (x j)
  have mp (i) : 0 ≤ M i := mul_nonneg (hm i) (sq_nonneg _)
  have tp (i j) : 0 ≤ T i j + T j i := by
    by_cases e : i = j
    · subst j; simp only [T, Side, h0, Z.gd, Z.ad, Z.bd, Nat.cast_zero, ↓reduceIte]; apply le_of_eq; ring
    · rw [show T i j + T j i = _ from side_pair Z C e (x i) (x j)]
      exact hc _ _ e _ _
  have ht : (∑ i, M i) + ∑ i, ∑ j, T i j = 0 := by
    rw [← sum_add_distrib]; exact sum_eq_zero fun i _ => side_sum Z C h i
  have hu : (∑ i, ∑ j, (T i j + T j i)) = 2 * ∑ i, ∑ j, T i j := by
    simp only [sum_add_distrib, two_mul]
    rw [sum_comm (f := fun i j => T j i)]
  have hp : 0 ≤ ∑ i, ∑ j, (T i j + T j i) := sum_nonneg fun i _ => sum_nonneg fun j _ => tp i j
  have hq : 0 ≤ ∑ i, M i := sum_nonneg fun i _ => mp i
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    have hv : ∑ j, M j = 0 := by linarith
    have hv' := (sum_eq_zero_iff_of_nonneg fun j _ => mp j).mp hv i (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hv').resolve_left hi.ne')
  · intro i j hij
    have hv : (∑ i, ∑ j, (T i j + T j i)) = 0 := by linarith
    have hv' := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => tp i j).mp hv i (mem_univ _)
    rw [← side_pair Z C hij]
    exact (sum_eq_zero_iff_of_nonneg fun j _ => tp i j).mp hv' j (mem_univ _)

-- Total isolated leaves between low positions is at most six.
theorem acap : (∑ i, ∑ j, Z.a i j) ≤ 12 := by
  have := Z.bound; norm_num at this; omega

theorem arow (i : I) : (∑ j, Z.a i j) ≤ 6 := by
  let F j := ∑ k, Z.a j k
  have h : ∑ j ∈ univ.erase i, Z.a i j ≤ ∑ j ∈ univ.erase i, F j := by
    apply sum_le_sum
    intro j _
    rw [Z.asy]
    exact single_le_sum (f := Z.a j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have he := sum_erase_add _ (Z.a i) (mem_univ i)
  rw [Z.ad, add_zero] at he
  rw [he] at h
  have h' := sum_erase_add _ F (mem_univ i)
  have : ∑ j, F j ≤ 12 := acap Z
  have h2 : (∑ j, Z.a i j) + (∑ j, Z.a i j) ≤ 12 :=
    le_trans (Nat.add_le_add_right h _) (h'.symm ▸ this : (∑ j ∈ univ.erase i, F j) + F i ≤ 12)
  omega

theorem amax (i j : I) : Z.a i j ≤ 6 :=
  le_trans (single_le_sum (f := Z.a i) (fun _ _ => Nat.zero_le _) (mem_univ _)) (arow Z i)

def Pay (w r s : ℚ) (a : ℕ) := w*s/r + 5/7 * a

theorem weighted {w r s : ℚ} (hw : 0 ≤ w) (hr : 0 < r) (hs : 0 < s) (x y : ℚ) :
    2*w*|x*y| ≤ w*s/r*x^2 + w*r/s*y^2 := by
  have h := mul_nonneg hw (sq_nonneg (s * |x| - r * |y|))
  rw [abs_mul]
  field_simp
  nlinarith only [h, show w*s^2*|x|^2 = w*s^2*x^2 by rw [sq_abs],
    show w*r^2*|y|^2 = w*r^2*y^2 by rw [sq_abs]]

theorem edge_bound {p g a t b : ℕ} {w r s : ℚ} (hw : 0 ≤ w) (hr : 0 < r) (hs : 0 < s)
    (ht : t ≤ a)
    (h1 : -(w+g) ≤ (p:ℚ) - 6*g - 6*(a-t:ℚ)/7)
    (h2 : (p:ℚ) - 6*g - 6*(a-t:ℚ)/7 ≤ w+g) (x y : ℚ) :
    0 ≤ edge p g a b (Pay w r s t) (Pay w s r t) x y := by
  have hx : 0 ≤ x^2+y^2-2*|x*y| := by
    rw [abs_mul]; nlinarith only [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hy : 0 ≤ (w+g)*|x*y| + ((p:ℚ) - 6*g - 6*(a-t:ℚ)/7)*(x*y) := by
    rcases le_total 0 (x*y) with h|h
    · rw [abs_of_nonneg h]; nlinarith only [mul_le_mul_of_nonneg_right h1 h]
    · rw [abs_of_nonpos h]; nlinarith only [mul_le_mul_of_nonpos_right h2 h]
  unfold edge Pay
  have hp : 0 ≤ (a:ℚ)-t := sub_nonneg.mpr (by exact_mod_cast ht)
  linarith only [weighted hw hr hs x y, hy, mul_nonneg (Nat.cast_nonneg g) hx,
    mul_nonneg (Nat.cast_nonneg b) (sq_nonneg (x-y)),
    mul_nonneg (Nat.cast_nonneg t) (sq_nonneg (x-y)), mul_nonneg hp (add_nonneg (sq_nonneg x) (sq_nonneg y))]

end P58.Plan.Five

end

section
-- Light58

open Finset Matrix
namespace P58.Plan.Five
variable (Z : Plan 5)

def W (d : I → ℕ) (i j : I) : ℚ :=
  if i = j then 0 else ↑(max (d i * d j) (5 - d i * d j))

def bill (i j : I) := if Z.d i * Z.d j = 6 then 0 else Z.a i j

def light (r : I → ℚ) : Cost := fun i j => Pay (W Z.d i j) (r i) (r j) (bill Z i j)

theorem light_good {r : I → ℚ} (hr : ∀ i, 0 < r i) : Good Z (light Z r) := by
  intro i j e x y
  have hs : W Z.d j i = W Z.d i j := by simp [W, e, e.symm, Nat.mul_comm]
  have ht : bill Z j i = bill Z i j := by simp [bill, Z.asy j i, Nat.mul_comm]
  unfold light
  rw [hs,ht]
  have hgj : (Z.g i j : ℚ) ≤ 1 := by exact_mod_cast Z.gg i j
  have ha : (Z.a i j : ℚ) ≤ 6 := by exact_mod_cast amax Z i j
  have hg0 := Nat.cast_nonneg (α := ℚ) (Z.g i j)
  have ha0 := Nat.cast_nonneg (α := ℚ) (Z.a i j)
  have hw : (↑(Z.d i * Z.d j) : ℚ) ≤ W Z.d i j := by
    unfold W; rw [ite_eq_right e]; exact_mod_cast le_max_left _ _
  have hw' : (5:ℚ) ≤ W Z.d i j + ↑(Z.d i * Z.d j) := by
    unfold W; rw [ite_eq_right e]; exact_mod_cast (show 5 ≤ max (Z.d i * Z.d j) (5 - Z.d i * Z.d j) + Z.d i * Z.d j by omega)
  refine edge_bound ((Nat.cast_nonneg _).trans hw) (hr i) (hr j) ?_ ?_ ?_ x y
  · unfold bill; split <;> omega
  · unfold bill; split
    · rename_i hp; rw [hp] at hw ⊢; norm_num at hw ⊢; linarith
    · linarith
  · unfold bill; split <;> linarith

def due (i : I) := ∑ j, bill Z i j

theorem due6 (i : I) : due Z i ≤ 6 := by
  apply le_trans _ (arow Z i)
  apply sum_le_sum; intro j _; unfold bill; split <;> omega

theorem light_pd (r : I → ℚ) (hr : ∀ i, 0 < r i)
    (hm : ∀ i, (∑ j, W Z.d i j*r j) < (D (Z.d i) - 5/7 * due Z i)*r i)
    (hs : Z.S.det = 0) : False := by
  have h0 : ∀ i, light Z r i i = 0 := by
    intro i; simp [light,W,bill,Z.ad,Pay]
  have hpos : ∀ i, 0 < Margin Z (light Z r) i := by
    intro i
    simp only [Margin, light, Pay, sum_add_distrib, ← sum_div, ← mul_sum]
    have h := hm i
    simp only [due, Nat.cast_sum] at h
    exact sub_pos.mpr (by linarith only [(div_lt_iff₀ (hr i)).mpr h])
  obtain ⟨x,hx,h,_⟩ := cert Z _ (light_good Z hr) h0 (fun i => (hpos i).le) hs
  exact hx (funext fun i => h i (hpos i))

set_option maxHeartbeats 1000000

theorem case222 (hd : Z.d = ![1,1,2,2,2]) (hs : Z.S.det = 0) : False := by
  let r : I → ℚ := ![2,2,3,3,3]
  refine light_pd Z r (by intro i; fin_cases i <;> norm_num [r]) ?_ hs
  intro i
  have h : (due Z i : ℚ) ≤ 6 := by exact_mod_cast due6 Z i
  rw [hd]
  fin_cases i <;> norm_num [Fin.sum_univ_succ,r,D,W] at h ⊢ <;> replace h := Nat.cast_le (α := ℚ) |>.mpr h <;> norm_num only [Nat.cast_ofNat] at h <;> linarith

theorem case23 (hd : Z.d = ![1,1,1,2,3]) (hs : Z.S.det = 0) : False := by
  let t : ℚ := due Z 3
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht : t ≤ 6 := by unfold t; exact_mod_cast due6 Z 3
  have ht4 : t + due Z 4 ≤ 6 := by
    suffices due Z 3 + due Z 4 ≤ 6 by unfold t; exact_mod_cast this
    have h := acap Z
    simp [due,bill,hd,Fin.sum_univ_succ,Z.ad] at *
    have := Z.asy 3 0; have := Z.asy 3 1; have := Z.asy 3 2
    have := Z.asy 4 0; have := Z.asy 4 1; have := Z.asy 4 2
    omega
  let r : I → ℚ := ![18,18,18,30+2*t,60-3*t]
  refine light_pd Z r (by intro i; fin_cases i <;> norm_num [r] <;> linarith) ?_ hs
  intro i
  have h : (due Z i : ℚ) ≤ 6 := by exact_mod_cast due6 Z i
  rw [hd]
  have h3 : (due Z 3 : ℚ) = t := rfl
  fin_cases i <;> norm_num [Fin.sum_univ_succ,r,D,W] at h ⊢ <;> replace h := Nat.cast_le (α := ℚ) |>.mpr h <;> norm_num only [Nat.cast_ofNat] at h <;>
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht), mul_nonneg (show 0 ≤ 60-3*t by linarith) (sub_nonneg.mpr ht4)]
end P58.Plan.Five

end

section
-- Heavy58

open Finset Matrix
namespace P58.Plan.Five
variable (Z : Plan 5)

def L : Finset I := univ.erase 4
lemma mL {i : I} : i ∈ L ↔ i ≠ 4 := by simp [L]
lemma splitL {M : Type} [AddCommMonoid M] (f : I → M) : (∑ i, f i) = (∑ i ∈ L, f i) + f 4 :=
  (sum_erase_add _ f (mem_univ 4)).symm

def cov (i j : I) : ℕ := if i = j then 0 else 1 - Z.g i j
def c (i : I) := ∑ j ∈ L, cov Z i j
def C := ∑ i ∈ L, c Z i
def r (i : I) := ∑ j ∈ L, Z.a i j
def R (i : I) : ℚ := 100 + 5 * (r Z i : ℚ) - 14 * c Z i

theorem cov_le (i j : I) : cov Z i j ≤ 1 := by unfold cov; split <;> omega
theorem c_le {i : I} (hi : i ∈ L) : c Z i ≤ 3 := by
  calc
    c Z i = ∑ j ∈ L.erase i, cov Z i j := by
      have h := sum_erase_add _ (cov Z i) hi; simp [cov] at h; exact h.symm
    _ ≤ ∑ _j ∈ L.erase i, 1 := sum_le_sum fun j _ => cov_le Z i j
    _ = 3 := by simp [card_erase_of_mem hi,show L.card = 4 by decide]

theorem Rpos {i : I} (hi : i ∈ L) : 0 < R Z i := by
  have : (c Z i : ℚ) ≤ 3 := by exact_mod_cast c_le Z hi
  unfold R; linarith [Nat.cast_nonneg (α := ℚ) (r Z i)]

theorem r_le (i : I) : r Z i ≤ 6 := by
  have h := arow Z i; rw [splitL] at h; exact le_trans (Nat.le_add_right ..) h

theorem balance : 2 * C Z = (∑ i, ∑ j, Z.a i j) + 4 * (∑ i ∈ L, Z.g i 4) := by
  have h := Z.count
  simp only [sum_add_distrib,← mul_sum] at h
  have ht : (∑ i, ∑ j, Z.g i j) = (∑ i ∈ L, ∑ j ∈ L, Z.g i j) + 2 * (∑ i ∈ L, Z.g i 4) := by
    rw [splitL]
    simp_rw [splitL (Z.g _), Z.gd, Z.gs 4, sum_add_distrib]; ring
  have hu : C Z + (∑ i ∈ L, ∑ j ∈ L, Z.g i j) = 12 := by
    unfold C c; rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ L, 3 := by
        apply sum_congr rfl; intro i hi; rw [← sum_add_distrib]
        calc
          _ = ∑ j ∈ L, (if i = j then 0 else 1) := by
            apply sum_congr rfl; intro j _; unfold cov; split
            · subst j; simp [Z.gd]
            · have := Z.gg i j; omega
          _ = 3 := by
            rw [← sum_erase_add _ _ hi]; simp
            have h : (∑ j ∈ L.erase i, if i = j then 0 else 1) = ∑ _j ∈ L.erase i, 1 := by
              apply sum_congr rfl; intro j hj; simp [(mem_erase.mp hj).1.symm]
            rw [h]; simp [card_erase_of_mem hi,show L.card = 4 by decide]
      _ = 12 := by decide
  omega

theorem rsum : (∑ i ∈ L, r Z i) ≤ 2 * C Z ∧ (∑ i ∈ L, r Z i) ≤ 12 := by
  have h : (∑ i ∈ L, r Z i) ≤ (∑ i, ∑ j, Z.a i j) := by
    rw [splitL (fun i => ∑ j, Z.a i j)]
    apply le_trans _ (Nat.le_add_right ..); apply sum_le_sum; intro i _
    rw [splitL]; exact Nat.le_add_right ..
  exact ⟨by have := balance Z; omega,h.trans (acap Z)⟩

lemma calc_pos (C A r c y : ℚ) (hC : 0 < C) (ha : A ≤ 2*C) (ha' : A ≤ 12)
    (hr : 0 ≤ r) (hr' : r ≤ 6) (hra : r ≤ C) (hc : c = 0 ∨ c = 1 ∨ 2 ≤ c)
    (hy : y ≤ 3*c) (hy' : y ≤ C-c) :
    4*(400+5*A-14*C) - 3*(100*c-14*y) < (16-5/7*r)*(100+5*r-14*c) := by
  have h := mul_nonneg hr (sub_nonneg.mpr hr')
  rcases hc with h0|h1|h2
  · subst c
    by_cases e : r ≤ 4
    · nlinarith [mul_nonneg hr (sub_nonneg.mpr e)]
    · nlinarith
  · subst c; nlinarith
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr h2)]

theorem ri {i : I} (hi : i ∈ L) : r Z i ≤ C Z := by
  have he := sum_erase_add _ (Z.a i) hi
  rw [Z.ad, add_zero] at he
  have h : r Z i ≤ ∑ j ∈ L.erase i, r Z j := by
    unfold r; rw [← he]; apply sum_le_sum; intro j _; rw [Z.asy]
    exact single_le_sum (f := Z.a j) (fun _ _ => Nat.zero_le _) hi
  have := sum_erase_add _ (r Z) hi
  have := (rsum Z).1
  omega

def heavy : Cost := fun i j => if i = j then 0 else if i = 4 then 1 else if j = 4 then 16 else
    (4 - 3 * (cov Z i j : ℚ))*R Z j / R Z i + 5/7 * Z.a i j

lemma d1 (hd : Z.d = ![1,1,1,1,4]) {i : I} (hi : i ≠ 4) : Z.d i = 1 := by
  rw [hd]; fin_cases i <;> first | rfl | contradiction

lemma margin4 (hd : Z.d = ![1,1,1,1,4]) : Margin Z (heavy Z) 4 = 0 := by
  norm_num [Margin,heavy,hd,D,Fin.sum_univ_succ]

lemma margin1 (hd : Z.d = ![1,1,1,1,4]) {i : I} (hi : i ∈ L) :
    0 ≤ Margin Z (heavy Z) i ∧ (0 < C Z → 0 < Margin Z (heavy Z) i) := by
  have ne := mL.mp hi
  let y := ∑ j ∈ L, cov Z i j * c Z j
  have hy : y ≤ 3*c Z i := by
    unfold y c at *
    rw [mul_sum]; apply sum_le_sum; intro j hj
    exact le_trans (Nat.mul_le_mul_left _ (c_le Z hj)) (le_of_eq (mul_comm ..))
  have hy' : y + c Z i ≤ C Z := by
    unfold C y; rw [← sum_erase_add _ (c Z) hi, ← sum_erase_add _ _ hi]
    simp only [cov,↓reduceIte,zero_mul,add_zero]; apply Nat.add_le_add_right; apply sum_le_sum
    intro j _; exact (Nat.mul_le_mul_right _ (cov_le Z i j)).trans (one_mul _).le
  let T := ∑ j ∈ L, (4 - 3 * (cov Z i j : ℚ))*R Z j
  have e : (∑ j, heavy Z i j) = T / R Z i - 4 + 5/7 * r Z i + 16 := by
    rw [splitL, show heavy Z i 4 = 16 by simp [heavy,ne]]
    congr 1
    rw [← sum_erase_add _ _ hi]
    simp only [heavy,ne,↓reduceIte, add_zero]
    have ha : (∑ j ∈ L.erase i, Z.a i j) = r Z i := by
      have h := sum_erase_add _ (Z.a i) hi; rw [Z.ad,add_zero] at h; exact h
    have he : (∑ j ∈ L.erase i, (4 - 3 * (cov Z i j : ℚ))*R Z j) + 4*R Z i = T := by
      unfold T; rw [← sum_erase_add _ _ hi]; simp [cov]
    calc
      _ = ∑ j ∈ L.erase i, ((4-3*(cov Z i j : ℚ))*R Z j/R Z i + 5/7 * Z.a i j) := by
        apply sum_congr rfl; intro j hj
        simp [(mem_erase.mp hj).1.symm, mL.mp (mem_erase.mp hj).2]
      _ = _ := by
        rw [sum_add_distrib,←sum_div,←mul_sum,←Nat.cast_sum,ha,←he]
        have hh := (Rpos Z hi).ne'; field_simp; ring
  have hu : 100 * (c Z i : ℚ) - 14*y ≤ ∑ j ∈ L, (cov Z i j : ℚ)*R Z j := by
    rw [show c Z i = ∑ j ∈ L, cov Z i j by rfl]; simp only [y,Nat.cast_sum,Nat.cast_mul,mul_sum,← sum_sub_distrib]
    apply sum_le_sum; intro j _; unfold R
    nlinarith [Nat.cast_nonneg (α := ℚ) (cov Z i j * r Z j),
      mul_nonneg (Nat.cast_nonneg (α := ℚ) (cov Z i j)) (Nat.cast_nonneg (r Z j))]
  have hu' : T ≤ 4*(400+5*(∑ j ∈ L, r Z j : ℕ)-14*(C Z : ℚ)) - 3*(100*(c Z i : ℚ)-14*y) := by
    have he : (∑ j ∈ L, R Z j) = 400+5*(∑ j ∈ L, r Z j : ℕ)-14*(C Z : ℚ) := by
      simp [R,C,sum_sub_distrib,sum_add_distrib,←mul_sum,show L.card = 4 by decide]; ring
    unfold T; simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]; linarith
  rw [Margin,d1 Z hd ne,e,show D 1 = 28 by norm_num [D]]
  suffices H : T ≤ (16-5/7*(r Z i : ℚ))*R Z i ∧
      (0 < C Z → T < (16-5/7*(r Z i : ℚ))*R Z i) from
    ⟨by linarith only [(div_le_iff₀ (Rpos Z hi)).mpr H.1],fun h => by
      linarith only [(div_lt_iff₀ (Rpos Z hi)).mpr (H.2 h)]⟩
  rcases Nat.eq_zero_or_pos (C Z) with hc|hc
  · have hr := ri Z hi; have ha := (rsum Z).1
    have hr0 : r Z i = 0 := by omega
    have ha0 : (∑ j ∈ L, r Z j) = 0 := by omega
    have hy0 : y = 0 := by omega
    have hi0 : c Z i = 0 := by omega
    rw [ha0, hc,hy0,hi0] at hu'; norm_num at hu'
    exact ⟨by norm_num [R,hr0,hi0]; linarith, by omega⟩
  have hp : T < _ := lt_of_le_of_lt hu' (calc_pos _ _ (r Z i) _ _ (by exact_mod_cast hc)
    (by exact_mod_cast (rsum Z).1) (by exact_mod_cast (rsum Z).2) (by positivity)
    (by exact_mod_cast r_le Z i) (by exact_mod_cast ri Z hi)
    (by exact_mod_cast (show c Z i = 0 ∨ c Z i = 1 ∨ 2 ≤ c Z i by omega))
    (by exact_mod_cast hy) (by rw [le_sub_iff_add_le]; exact_mod_cast hy'))
  exact ⟨hp.le, fun _ => hp⟩
end P58.Plan.Five

end

section
-- Ex58

open Finset Matrix
namespace P58.Plan
open Tiny
namespace Ex

-- Quotient by the constant eigenvalue of 48S on the first four rows.
def poly (a b c d e f : ℕ) :=
  let v := a*(b+c+d+e+f)+b*(c+d+e+f)+c*(d+e+f)+d*(e+f)+e*f
  let t := a*f*(b+c+d+e)+b*e*(a+c+d+f)+c*d*(a+b+e+f)+a*b*c+a*d*e+b*d*f+c*e*f
  288^3 + 2*(a+b+c+d+e+f)*288^2 + (3*v+a*f+b*e+c*d)*288 + 4*t

def sweep := test 6 fun a => test (6-a) fun b => test (6-(a+b)) fun c =>
  !( (a+b+c)%2 == 0 ) || test (min (6-a) (6-b)) fun d =>
    test (min (6-(a+d)) (6-c)) fun e => !( (a+d+e)%2 == 0 ) ||
    test (min (6-(b+d)) (6-(c+e))) fun f =>
      !( (b+d+f)%2 == 0 && (c+e+f)%2 == 0 ) || reject (poly a b c d e f)

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

theorem impossible {a b c d e f i j k l : ℕ}
    (hi : a+b+c+2*i = 6) (hj : a+d+e+2*j = 6) (hk : b+d+f+2*k = 6)
    (hl : c+e+f+2*l = 6) : reject (poly a b c d e f) := by
  have h : sweep := by decide +kernel
  unfold sweep at h
  have t := checked (checked (checked h (i:=a) (by omega)) (i:=b) (by omega)) (i:=c) (by omega)
  simp only [show (a+b+c)%2 = 0 by omega,beq_self_eq_true,Bool.not_true,Bool.false_or] at t
  have u := checked (checked t (i:=d) (by omega)) (i:=e) (by omega)
  simp only [show (a+d+e)%2 = 0 by omega,beq_self_eq_true,Bool.not_true,Bool.false_or] at u
  have v := checked u (i:=f) (by omega)
  simpa only [show (b+d+f)%2 = 0 by omega,show (c+e+f)%2 = 0 by omega,
    beq_self_eq_true,Bool.true_and,Bool.not_true,Bool.false_or] using v

theorem formula (a b c d e f : ℕ) (M : Matrix (Fin 4) (Fin 4) ℚ)
    (h00 : M 0 0 = (248 + (a:ℚ) + (b:ℚ) + (c:ℚ)) / 48)
    (h01 : M 0 1 = (-40 - (a:ℚ)) / 48)
    (h02 : M 0 2 = (-40 - (b:ℚ)) / 48)
    (h03 : M 0 3 = (-40 - (c:ℚ)) / 48)
    (h10 : M 1 0 = (-40 - (a:ℚ)) / 48)
    (h11 : M 1 1 = (248 + (a:ℚ) + (d:ℚ) + (e:ℚ)) / 48)
    (h12 : M 1 2 = (-40 - (d:ℚ)) / 48)
    (h13 : M 1 3 = (-40 - (e:ℚ)) / 48)
    (h20 : M 2 0 = (-40 - (b:ℚ)) / 48)
    (h21 : M 2 1 = (-40 - (d:ℚ)) / 48)
    (h22 : M 2 2 = (248 + (b:ℚ) + (d:ℚ) + (f:ℚ)) / 48)
    (h23 : M 2 3 = (-40 - (f:ℚ)) / 48)
    (h30 : M 3 0 = (-40 - (c:ℚ)) / 48)
    (h31 : M 3 1 = (-40 - (e:ℚ)) / 48)
    (h32 : M 3 2 = (-40 - (f:ℚ)) / 48)
    (h33 : M 3 3 = (248 + (c:ℚ) + (e:ℚ) + (f:ℚ)) / 48)
    : M.det = 128 * (poly a b c d e f : ℚ) / 48^4 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  erw [h00]
  erw [h01]
  erw [h02]
  erw [h03]
  erw [h10]
  erw [h11]
  erw [h12]
  erw [h13]
  erw [h20]
  erw [h21]
  erw [h22]
  erw [h23]
  erw [h30]
  erw [h31]
  erw [h32]
  erw [h33]
  norm_num [poly]
  ring

end Ex
open Ex

set_option maxHeartbeats 8000000
theorem except5 (Z : Plan 5) (hd : Z.d = ![1,1,1,1,4]) (ha : ∀ i j, Z.a i j = 0)
    (hg : ∀ i j, Z.g i j = if i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 then 1 else 0)
    (hb : ∀ i, Z.b i 4 = 0) : ¬ Z.Valid := by
  rintro ⟨_,hs⟩
  have ht := hs (Fin.last 4)
  rw [remove_last,show Z.X = 0 by simp [X,ha]] at ht

  obtain ⟨i,hi⟩ := Z.rem 0
  obtain ⟨j,hj⟩ := Z.rem 1
  obtain ⟨k,hk⟩ := Z.rem 2
  obtain ⟨l,hl⟩ := Z.rem 3
  norm_num [Fin.sum_univ_five,hg,ha,hb,hd,Z.bd,Z.bs 1 0,Z.bs 2 0,Z.bs 3 0,Z.bs 2 1,Z.bs 3 1,Z.bs 3 2] at hi hj hk hl
  have hn : reject (poly (Z.b 0 1) (Z.b 0 2) (Z.b 0 3) (Z.b 1 2) (Z.b 1 3) (Z.b 2 3)) :=
    impossible (i:=i) (j:=j) (k:=k) (l:=l) (by omega) (by omega) (by omega) (by omega)
  have hm := formula (Z.b 0 1) (Z.b 0 2) (Z.b 0 3) (Z.b 1 2) (Z.b 1 3) (Z.b 2 3) (Z.S.submatrix Fin.castSucc Fin.castSucc)
    (show Z.S 0 0 = (248 + (Z.b 0 1:ℚ) + (Z.b 0 2:ℚ) + (Z.b 0 3:ℚ)) / 48 by
      simp only [S,Fin.sum_univ_five]; norm_num [hg,ha,hb,hd,Z.bd] <;> ring)
    (show Z.S 0 1 = (-40 - (Z.b 0 1:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 0 2 = (-40 - (Z.b 0 2:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 0 3 = (-40 - (Z.b 0 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 1 0 = (-40 - (Z.b 0 1:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 1 0] <;> ring)
    (show Z.S 1 1 = (248 + (Z.b 0 1:ℚ) + (Z.b 1 2:ℚ) + (Z.b 1 3:ℚ)) / 48 by
      simp only [S,Fin.sum_univ_five]; norm_num [hg,ha,hb,hd,Z.bd,Z.bs 1 0] <;> ring)
    (show Z.S 1 2 = (-40 - (Z.b 1 2:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 1 3 = (-40 - (Z.b 1 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 2 0 = (-40 - (Z.b 0 2:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 2 0] <;> ring)
    (show Z.S 2 1 = (-40 - (Z.b 1 2:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 2 1] <;> ring)
    (show Z.S 2 2 = (248 + (Z.b 0 2:ℚ) + (Z.b 1 2:ℚ) + (Z.b 2 3:ℚ)) / 48 by
      simp only [S,Fin.sum_univ_five]; norm_num [hg,ha,hb,hd,Z.bd,Z.bs 2 0,Z.bs 2 1] <;> ring)
    (show Z.S 2 3 = (-40 - (Z.b 2 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 3 0 = (-40 - (Z.b 0 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 3 0] <;> ring)
    (show Z.S 3 1 = (-40 - (Z.b 1 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 3 1] <;> ring)
    (show Z.S 3 2 = (-40 - (Z.b 2 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 3 2] <;> ring)
    (show Z.S 3 3 = (248 + (Z.b 0 3:ℚ) + (Z.b 1 3:ℚ) + (Z.b 2 3:ℚ)) / 48 by
      simp only [S,Fin.sum_univ_five]; norm_num [hg,ha,hb,hd,Z.bd,Z.bs 3 0,Z.bs 3 1,Z.bs 3 2] <;> ring)
  rw [hm] at ht
  apply not_square hn
  have hu := ht.div (show IsSquare ((192 * 48^11 : ℚ) * (192 * 48^11)) from ⟨_,rfl⟩)
  norm_num at hu
  rw [Int.cast_natCast]
  convert hu using 1
  ring

end P58.Plan

end

section
-- Five58



open Finset Matrix
namespace P58.Plan.Five
variable (Z : Plan 5)

lemma cross (i j : I) (x y : ℚ) : 0 ≤ edge 4 (Z.g i j) (Z.a i j) (Z.b i j) 16 1 x y := by
  have h1 : (Z.g i j : ℚ) ≤ 1 := by exact_mod_cast Z.gg i j
  have h2 : (Z.a i j : ℚ) ≤ 6 := by exact_mod_cast amax Z i j
  let t : ℚ := Z.g i j + Z.a i j / 7
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht : 0 ≤ 13-7*t := by unfold t; linarith
  have hh := mul_nonneg ht (sq_nonneg (4*x+y))
  have hh' := mul_nonneg ht0 (sq_nonneg (5*x-2*y))
  unfold edge; norm_num; unfold t at hh hh'
  linarith only [hh,hh',mul_nonneg (Nat.cast_nonneg (α := ℚ) (Z.b i j)) (sq_nonneg (x-y))]

lemma heavy_good (hd : Z.d = ![1,1,1,1,4]) : Good Z (heavy Z) := by
  have h4 : Z.d 4 = 4 := by rw [hd]; rfl
  intro i j e x y
  by_cases hi : i = 4
  · subst i; rw [h4,d1 Z hd e.symm,mul_one]
    simp only [heavy,e,e.symm,↓reduceIte]
    have h := cross Z 4 j y x; unfold edge at *; linarith only [h]
  by_cases hj : j = 4
  · subst j; rw [h4,d1 Z hd hi,one_mul]
    simp only [heavy,hi,Ne.symm hi,↓reduceIte]; exact cross Z i 4 x y
  rw [d1 Z hd hi,d1 Z hd hj,one_mul]
  simp only [heavy,e,e.symm,hi,hj,↓reduceIte,Z.asy j i,cov,Z.gs j i]
  have h := Z.gg i j
  rcases (show Z.g i j = 0 ∨ Z.g i j = 1 by omega) with h0|h1
  · rw [h0]; apply edge_bound _ (Rpos Z (mL.mpr hi)) (Rpos Z (mL.mpr hj)) (le_refl _)
    all_goals norm_num
  · rw [h1]; apply edge_bound _ (Rpos Z (mL.mpr hi)) (Rpos Z (mL.mpr hj)) (le_refl _)
    all_goals norm_num

lemma case4 (hd : Z.d = ![1,1,1,1,4]) (hz : Z.Valid) : False := by
  have hm (i) : 0 ≤ Margin Z (heavy Z) i := by
    by_cases h : i = 4
    · subst i; rw [margin4 Z hd]
    · exact (margin1 Z hd (mL.mpr h)).1
  obtain ⟨x,hx,h,e⟩ := cert Z _ (heavy_good Z hd) (by intro i; simp [heavy]) hm hz.1
  have h4 : Z.d 4 = 4 := by rw [hd]; rfl
  have ex (i : I) (hi : i ≠ 4) : edge 4 (Z.g i 4) (Z.a i 4) (Z.b i 4) 16 1 (x i) (x 4) = 0 := by
    simpa only [heavy,hi,hi.symm,↓reduceIte,d1 Z hd hi,h4,one_mul] using e i 4 hi
  rcases Nat.eq_zero_or_pos (C Z) with hc|hc
  · have ht := balance Z
    have ha : ∀ i j, Z.a i j = 0 := by
      have hu : (∑ i, ∑ j, Z.a i j) = 0 := by omega
      intro i j; exact sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp
        ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hu i (mem_univ _)) j (mem_univ _)
    have hg4 (i : I) : Z.g i 4 = 0 := by
      by_cases hi : i = 4
      · subst i; exact Z.gd _
      have hu : (∑ i ∈ L, Z.g i 4) = 0 := by omega
      exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hu i (mL.mpr hi)
    have hg (i j : I) : Z.g i j = if i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 then 1 else 0 := by
      by_cases e : i = j
      · subst j; simp [Z.gd]
      by_cases hi : i = 4
      · subst i; simp [Z.gs 4 j,hg4]
      by_cases hj : j = 4
      · subst j; simp [hg4]
      have hu : c Z i = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hc i (mL.mpr hi)
      have hv : cov Z i j = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hu j (mL.mpr hj)
      simp [cov,e] at hv; simp [e,hi,hj]; have := Z.gg i j; omega
    have ht (i : I) (hi : i ≠ 4) : 4*x i + x 4 = 0 ∧ (Z.b i 4 : ℚ)*(x i-x 4)^2 = 0 := by
      have he := ex i hi
      rw [hg4,ha] at he; norm_num [edge] at he
      have hp := sq_nonneg (4*x i + x 4)
      have hq := mul_nonneg (Nat.cast_nonneg (α := ℚ) (Z.b i 4)) (sq_nonneg (x i - x 4))
      constructor
      · apply sq_eq_zero_iff.mp; linarith only [hp,hq,he]
      · linarith only [hp,hq,he]
    refine except5 Z hd ha hg ?_ hz
    intro i; by_cases hi : i = 4
    · subst i; exact Z.bd _
    obtain ⟨hp,hq⟩ := ht i hi
    rcases mul_eq_zero.mp hq with hb|hb
    · exact_mod_cast hb
    have he := sq_eq_zero_iff.mp hb
    have h4 : x 4 = 0 := by linarith
    exfalso; apply hx; funext j; change x j = 0
    by_cases hj : j = 4
    · rw [hj,h4]
    · linarith [(ht j hj).1]
  have he (i : I) (hi : i ≠ 4) : x i = 0 := h i ((margin1 Z hd (mL.mpr hi)).2 hc)
  have hz := ex 0 (by decide)
  rw [he 0 (by decide)] at hz; norm_num [edge] at hz
  have hx4 : x 4 = 0 := by
    by_contra hn
    have hh := sq_pos_of_ne_zero hn
    have ht := mul_nonneg (show (0:ℚ) ≤ Z.g 0 4 + Z.a 0 4/7 by positivity) hh.le
    have hu := mul_nonneg (Nat.cast_nonneg (α := ℚ) (Z.b 0 4)) hh.le
    linarith only [hh,ht,hu,hz]
  apply hx; funext i
  by_cases hi : i = 4
  · subst i; exact hx4
  · exact he _ hi
end P58.Plan.Five
namespace P58.Plan
open Five

theorem small5 (Z : Plan 5) : ¬ Z.Valid := by
  intro hz
  have hp := Z.pos 0
  have h1 := Z.sorted (show (0 : I) ≤ 1 by decide)
  have h2 := Z.sorted (show (1 : I) ≤ 2 by decide)
  have h3 := Z.sorted (show (2 : I) ≤ 3 by decide)
  have h4 := Z.sorted (show (3 : I) ≤ 4 by decide)
  have ht := Z.tot; simp [Fin.sum_univ_succ] at ht
  by_cases e : Z.d 4 = 4
  · refine case4 Z ?_ hz; funext i; fin_cases i <;> norm_num <;> omega
  by_cases f : Z.d 4 = 3
  · refine case23 Z ?_ hz.1; funext i; fin_cases i <;> norm_num <;> omega
  · refine case222 Z ?_ hz.1; funext i; fin_cases i <;> norm_num <;> omega
end P58.Plan
#print axioms P58.Plan.small5

end







open Finset
namespace P58

lemma mkDesign (R : Row → Finset Pt) (lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1) (reg : ∀ x, (R x).card = 8) :
    Nonempty Design := by
  let T := fun y => univ.filter (fun x => y ∈ R x)
  have h (x y) : y ∈ R x ↔ x ∈ T y := by simp [T]
  have dual : ∀ x y, x ≠ y → (T x ∩ T y).card ≤ 1 := by
    intro y z hne
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    simp [T] at ha hb
    exact hne (card_le_one.mp (lin a b hab) _ (mem_inter.mpr ⟨ha.1,hb.1⟩)
      _ (mem_inter.mpr ⟨ha.2,hb.2⟩))
  have ht (y : Pt) : (T y).card ≤ 8 := by
    let u := fun x => (R x).erase y
    have hd : (↑(T y) : Set Row).PairwiseDisjoint u := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro z hza hzb
      exact (mem_erase.mp hza).1 (card_le_one.mp (lin a b hab) _ (mem_inter.mpr
        ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
        (mem_inter.mpr ⟨(h a y).mpr ha, (h b y).mpr hb⟩))
    have hcard (x) (hx : x ∈ T y) : (u x).card = 7 := by
      rw [show u x = (R x).erase y from rfl, card_erase_of_mem ((h x y).mpr hx), reg]
    have hlt := card_le_univ ((T y).biUnion u)
    rw [card_biUnion hd, sum_congr rfl hcard, sum_const] at hlt
    simp [Pt] at hlt
    omega
  exact ⟨⟨R,T,h,reg,ht,lin,dual⟩⟩

theorem design_of_code (C : Finset (Finset Pt)) (hc : CWBounds.IsCode 59 14 8 C)
    (h : 58 ≤ C.card) : Nonempty Design := by
  obtain ⟨D, hd, he⟩ := exists_subset_card_eq h
  let e : Row ≃ D := (Fintype.equivFinOfCardEq (by simpa using he)).symm
  let R := fun i => (e i).val
  have hm i : R i ∈ C := hd (e i).property
  have hr i := hc.1 _ (hm i)
  apply mkDesign R _ hr
  intro a b hab
  have hne : R a ≠ R b := fun h => hab (e.injective (Subtype.ext h))
  have ht := (hc.2 _ (hm a) _ (hm b) hne).trans (card_union_le _ _)
  have h1 := card_sdiff_add_card_inter (R a) (R b)
  have h2 := card_sdiff_add_card_inter (R b) (R a)
  rw [inter_comm] at h2
  rw [hr] at h1 h2
  omega


namespace Design
variable (P : Design)

lemma extend (hm : P.low.card = 8) (hs : ∀ i ∈ P.low, P.low.erase i ⊆ P.gap i) : False := by
  have hl (x : Row) : (P.low ∩ P.R x).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    by_contra he
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    have h := hs i hi (mem_erase.mpr ⟨Ne.symm he,hj⟩)
    exact disjoint_left.mp (mem_filter.mp h).2.2 ((P.inc x i).mp hi') ((P.inc x j).mp hj')
  let B : Pt → Finset Pt := Fin.lastCases P.low P.R
  have hb : ∀ x, (B x).card = 8 := by
    intro x; refine Fin.lastCases ?_ (fun i => ?_) x
    · simpa only [B,Fin.lastCases_last] using hm
    · simpa [B] using P.row i
  have lin : Configuration.Linear B := by
    intro x y
    revert y
    refine Fin.lastCases ?_ (fun i => ?_) x
    · intro y; refine Fin.lastCases ?_ (fun j => ?_) y
      · simp
      · intro _; simpa only [B,Fin.lastCases_last,Fin.lastCases_castSucc] using hl j
    · intro y; refine Fin.lastCases ?_ (fun j => ?_) y
      · intro _; simpa only [B,Fin.lastCases_last,Fin.lastCases_castSucc,inter_comm] using hl i
      · intro h; simpa [B] using P.lin i j (fun e => h (congrArg Fin.castSucc e))
  obtain ⟨Q⟩ := Configuration.mkPlane B lin hb
  exact Q.impossible

lemma eight (hm : P.low.card = 8) (hd : P.M.det = 0) : False := by
  have hu : ∀ i ∈ P.low, P.d i = 1 := by
    have h : ∑ i ∈ P.low, P.d i = ∑ _i ∈ P.low, 1 := by
      rw [sum_subset (subset_univ P.low) (by intro i _ hi; simpa [low] using hi)]
      simp [hm, P.sum_d]
    have hle (i) (hi : i ∈ P.low) : 1 ≤ P.d i := (mem_filter.mp hi).2
    intro i hi; exact ((sum_eq_sum_iff_of_le hle).mp h.symm i hi).symm
  by_cases h : ∑ i ∈ P.low, (P.gap i ∩ P.low).card ≤ 53
  · exact P.more hm hu h hd
  by_cases h' : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54
  · exact P.oneCovered hm hu h' hd
  have hle (i) (hi : i ∈ P.low) : (P.gap i ∩ P.low).card ≤ 7 := by have := P.max_counts i hi; omega
  have he : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = ∑ _i ∈ P.low, 7 := by
    have he := sum_le_sum hle
    obtain ⟨k,hk⟩ := P.gap_even
    simp only [sum_const,smul_eq_mul,hm] at he ⊢
    omega
  apply P.extend hm; intro i hi j hj
  have he' := (sum_eq_sum_iff_of_le hle).mp he i hi
  have hc := P.max_counts i hi
  by_contra hn
  have hp : 0 < (P.low \ insert i (P.gap i)).card := card_pos.mpr
    ⟨j,mem_sdiff.mpr ⟨(mem_erase.mp hj).2, by simp [hn,(mem_erase.mp hj).1]⟩⟩
  omega

include P in
theorem impossible : False := by
  by_cases h : 6 ≤ P.low.card
  · exact P.eight (P.large h P.squareM.1) P.squareM.1
  generalize hm : P.low.card = m at h
  obtain ⟨Z,hz⟩ := P.valid hm (by omega)
  interval_cases m
  · have := Z.tot; simp at this
  · have hs := hz.2 0
    let : IsEmpty {j : Fin 1 // j ≠ 0} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
    rw [Matrix.det_isEmpty,show Z.X = 0 by simp [Plan.X,Z.ad]] at hs
    norm_num at hs
  · exact Z.small2 hz
  · exact Z.small3 hz
  · exact Z.small4 hz
  · exact Z.small5 hz
end Design
end P58

theorem solution : CWBounds.UpperBound 59 14 8 57 := by
  intro C hc
  by_contra hn
  obtain ⟨P⟩ := P58.design_of_code C hc (by omega)
  exact P.impossible

#print axioms solution
