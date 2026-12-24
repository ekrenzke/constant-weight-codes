import CWBounds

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

