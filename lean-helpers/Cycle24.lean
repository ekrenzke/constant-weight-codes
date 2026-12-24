import Grid23

/- Cycles of a 2-regular graph. -/
set_option linter.unusedSectionVars false
namespace CyclicLink
open Finset Function
variable {P L : Type} [fp : Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

structure RingGraph (P : Type) [DecidableEq P] where
  adj : P → Finset P
  two : ∀ a, (adj a).card = 2
  ir : ∀ a, a ∉ adj a
  sym : ∀ {a b}, a ∈ adj b → b ∈ adj a

variable {G : RingGraph P}
structure Orbit (G : RingGraph P) where
  x : ℕ → P
  m : ℕ
  lo : 3 ≤ m
  per : Periodic x m
  inj : Set.InjOn x ↑(range m)
  step : ∀ i, G.adj (x (i+1)) = {x i, x (i+2)}

lemma RingGraph.other (G : RingGraph P) {a b : P} (h : a ∈ G.adj b) :
    ∃ c, a ≠ c ∧ G.adj b = {a,c} := by
  obtain ⟨x,y,hxy,e⟩ := card_eq_two.mp (G.two b)
  rw [e] at h ⊢
  rcases mem_insert.mp h with rfl|h
  · exact ⟨_,hxy,rfl⟩
  · obtain rfl := mem_singleton.mp h
    exact ⟨_,hxy.symm,pair_comm ..⟩

lemma RingGraph.path (G : RingGraph P) (a : P) :
    ∃ f : ℕ → P, f 0 = a ∧ ∀ i, G.adj (f (i+1)) = {f i, f (i+2)} := by
  classical
  obtain ⟨b,h⟩ := card_pos.mp (show 0 < (G.adj a).card by rw [G.two]; decide)
  let D := {p : P × P // p.1 ∈ G.adj p.2}
  let d : D := ⟨(a,b),G.sym h⟩
  let nxt (e : D) : D := ⟨(e.val.2,(G.other e.property).choose), G.sym (by
    have aux (a b c : P) (e : G.adj b = {a,c}) : c ∈ G.adj b := by simp [e]
    exact aux _ _ _ (G.other e.property).choose_spec.2)⟩
  let u (i : ℕ) := nxt^[i] d
  have su (i : ℕ) : u (i+1) = nxt (u i) := iterate_succ_apply' ..
  refine ⟨fun i => (u i).val.1, rfl, fun i => ?_⟩
  dsimp only
  rw [show i+2 = i+1+1 by rfl,su (i+1), su i]
  exact (G.other (u i).property).choose_spec.2

lemma RingGraph.gaps {f : ℕ → P} (h : ∀ i, G.adj (f (i+1)) = {f i, f (i+2)}) (i : ℕ) :
    f i ≠ f (i+1) ∧ f i ≠ f (i+2) := by
  have t := G.ir (f (i+1))
  have u := G.two (f (i+1))
  rw [h] at t u
  constructor
  · intro e; exact t (mem_insert.mpr (.inl e.symm))
  · intro e; simp [e] at u

lemma RingGraph.orbit (G : RingGraph P) (p : P) : ∃ A : Orbit G, A.x 0 = p := by
  classical
  obtain ⟨f,rfl,h⟩ := G.path p
  have gaps := gaps h
  have hr : ∃ n, ∃ i < n, f i = f n := by
    obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases hij.lt_or_gt with ht|ht
    · exact ⟨j,i,ht,e⟩
    · exact ⟨i,j,ht,e.symm⟩
  let n := Nat.find hr
  have inj : ∀ i j, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj e
    rcases lt_trichotomy i j with hlt|he|hgt
    · exact (Nat.find_min hr hj ⟨_,hlt,e⟩).elim
    · exact he
    · exact (Nat.find_min hr hi ⟨_,hgt,e.symm⟩).elim
  obtain ⟨i,hi,he⟩ : ∃ i < n, f i = f n := Nat.find_spec hr
  have h3 : i+3 ≤ n := by
    by_contra ht
    rcases show n = i+1 ∨ n = i+2 by omega with hn|hn
    · rw [hn] at he; exact (gaps i).1 he
    · rw [hn] at he; exact (gaps i).2 he
  have hz : i = 0 := by
    by_contra hz
    have hh := h (i-1)
    rw [show i-1+1 = i by omega, he, show n = n-1+1 by omega,h] at hh
    have t : f (n-1) = f (i-1) ∨ f (n-1) = f (i-1+2) := by
      have hm := mem_insert_self (f (n-1)) ({f (n-1+2)} : Finset P)
      rw [hh] at hm
      simpa using hm
    rcases t with t|t <;> have := inj _ _ (by omega) (by omega) t <;> omega
  subst i
  have h1 : f 1 = f (n+1) := by
    have hn := h (n-1)
    rw [show n-1+1 = n by omega, show n-1+2 = n+1 by omega, ← he] at hn
    have hm : f 1 ∈ G.adj (f 0) := G.sym (by rw [h 0]; simp)
    rw [hn] at hm
    rcases mem_insert.mp hm with h'|h'
    · have := inj _ _ (by omega) (by omega) h'; omega
    · exact mem_singleton.mp h'
  refine ⟨⟨f,n,by omega, ?_,fun i hi j hj => inj i j (mem_range.mp hi) (mem_range.mp hj), h⟩,rfl⟩
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa using he.symm
  | one => simpa [add_comm] using h1.symm
  | more k ih jh =>
    rw [show k+2+n = k+n+2 by omega]
    have h2 := h (k+n)
    rw [show k+n+1 = k+1+n by omega,jh,h,ih] at h2
    have hn1 := (gaps k).2
    have hn2 := (gaps (k+n)).2
    rw [ih] at hn2
    have ht : f (k+n+2) ∈ ({f k, f (k+n+2)} : Finset P) := by simp
    rw [← h2] at ht
    simpa [hn2.symm] using ht

namespace Orbit
variable (A : Orbit G)

def pts := (range A.m).image A.x
lemma size : A.pts.card = A.m := by rw [pts,card_image_of_injOn A.inj,card_range]
lemma pos : 0 < A.m := by have := A.lo; omega
lemma red (i : ℕ) : A.x (i % A.m) = A.x i := by
  calc A.x (i % A.m) = A.x (i % A.m + i / A.m * A.m) := by
          simpa using ((A.per.nat_mul (i / A.m)) (i % A.m)).symm
       _ = _ := by rw [mul_comm,Nat.mod_add_div] -- check
lemma eq {i j : ℕ} : A.x i = A.x j ↔ i % A.m = j % A.m := by
  rw [← A.red i,← A.red j]
  exact ⟨A.inj (mem_range.mpr (Nat.mod_lt _ A.pos)) (mem_range.mpr (Nat.mod_lt _ A.pos)),congrArg _⟩
lemma closes {i : ℕ} : A.x i = A.x 0 ↔ A.m ∣ i := by rw [A.eq,Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]
lemma mem (i : ℕ) : A.x i ∈ A.pts :=
  mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt i A.pos),A.red i⟩
lemma neighbors {i : ℕ} {u : P} (h : u ∈ G.adj (A.x i)) : u ∈ A.pts := by
  rw [← A.per i, show i+A.m = i+A.m-1+1 by have := A.lo; omega,A.step] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> apply A.mem
lemma closed {a b : P} (ha : a ∈ A.pts) (hb : b ∈ G.adj a) : b ∈ A.pts := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact A.neighbors hb
lemma sub {s : Finset P} (hs : ∀ a ∈ s, G.adj a ⊆ s) (h : A.x 0 ∈ s) : A.pts ⊆ s := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  clear ha hi
  induction i with
  | zero => exact h
  | succ i ih => exact hs _ ih (G.sym (by rw [A.step i]; simp))
end Orbit

omit fp in
lemma RingGraph.partition [Fintype P] (G : RingGraph P) (s : Finset P) (hs : ∀ a ∈ s, G.adj a ⊆ s) :
    ∃ l : List (Orbit G), (l.map Orbit.m).sum = s.card ∧
      l.Pairwise (fun A B => Disjoint A.pts B.pts) ∧ ∀ A ∈ l, A.pts ⊆ s := by
  by_cases hh : s.Nonempty
  · obtain ⟨p,hp⟩ := hh
    obtain ⟨A,rfl⟩ := G.orbit p
    have ha := A.sub hs hp
    have hss : ∀ a ∈ s \ A.pts, G.adj a ⊆ s \ A.pts := by
      intro a h b hb
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨hs _ h1 hb, fun hm => h2 (A.closed hm (G.sym hb))⟩
    obtain ⟨l,hl,hd,he⟩ := G.partition _ hss
    refine ⟨A::l,?_, List.pairwise_cons.mpr ⟨?_,hd⟩,?_⟩
    · simp only [List.map_cons,List.sum_cons,hl,card_sdiff_of_subset ha]
      have := card_le_card ha
      rw [A.size] at *; omega
    · intro B hb; exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (he _ hb hy)).2 hx)
    · intro B hb; rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact (he _ hb).trans sdiff_subset
  · exact ⟨[],by simp [not_nonempty_iff_eq_empty.mp hh]⟩
termination_by s.card
decreasing_by
  apply card_lt_card
  refine ⟨sdiff_subset, fun h => ?_⟩
  exact (mem_sdiff.mp (h hp)).2 (mem_image.mpr ⟨0,mem_range.mpr (by have := A.lo; omega),rfl⟩)
end CyclicLink

/- Symmetric partial planes, their two deficiency graphs, and counting common incidences. -/
set_option linter.unusedSectionVars false
namespace CyclicLink
open Finset Function
variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

structure Plane (P L : Type) [Fintype P] [Fintype L] where
  np : Fintype.card P = 23
  nl : Fintype.card L = 23
  i : P → L → ℕ
  le : ∀ p l, i p l ≤ 1
  row : ∀ p, ∑ l, i p l = 5
  col : ∀ l, ∑ p, i p l = 5
  uniq : ∀ {p q l k}, p ≠ q → i p l = 1 → i p k = 1 → i q l = 1 → i q k = 1 → l = k

namespace Plane
variable (S : Plane P L)

def dual : Plane L P where
  np := S.nl
  nl := S.np
  i := fun l p => S.i p l
  le := fun l p => S.le p l
  row := S.col
  col := S.row
  uniq := fun h a b c d => by_contra fun e => h (S.uniq e a c b d)

def common (p q : P) := ∑ l, S.i p l * S.i q l
lemma common_eq (p q : P) : S.common p q = #{l | S.i p l = 1 ∧ S.i q l = 1} := by
  rw [common,card_filter]
  apply sum_congr rfl
  intro l _
  have := S.le p l; have := S.le q l
  rcases show S.i p l = 0 ∨ S.i p l = 1 by omega with e|e <;>
    rcases show S.i q l = 0 ∨ S.i q l = 1 by omega with f|f <;> simp [e,f]
lemma common_same (p : P) : S.common p p = 5 := by
  rw [common,← S.row p]
  apply sum_congr rfl; intro l _
  have := S.le p l
  rcases show S.i p l = 0 ∨ S.i p l = 1 by omega with e|e <;> simp [e]
lemma common_le {p q : P} (h : p ≠ q) : S.common p q ≤ 1 := by
  rw [common_eq]
  apply card_le_one.mpr; intro l hl k hk
  obtain ⟨a,c⟩ := (mem_filter.mp hl).2
  obtain ⟨b,d⟩ := (mem_filter.mp hk).2
  exact S.uniq h a b c d

def miss (p : P) : Finset P := {q | S.common p q = 0}
lemma miss_eq (p q : P) : S.common p q + (if q ∈ S.miss p then 1 else 0) =
    1 + (if q = p then 4 else 0) := by
  by_cases h : q = p
  · simp [h,miss,common_same]
  · simp only [miss,mem_filter,mem_univ,true_and,h,ite_false]
    have := S.common_le (Ne.symm h); split <;> omega
lemma miss_card (p : P) : (S.miss p).card = 2 := by
  have e : ∑ q, S.common p q = 25 := by
    unfold common
    rw [sum_comm]
    simp_rw [← mul_sum,S.col]
    rw [← sum_mul,S.row];decide
  have eq := sum_congr (s₁ := univ) rfl (fun q _ => S.miss_eq p q)
  simp only [sum_add_distrib,e] at eq
  simp [S.np] at eq
  omega

def graph : RingGraph P where
  adj := S.miss
  two := S.miss_card
  ir := by intro p; simp [miss,common_same]
  sym := by
    intro p q
    intro h
    have e : S.common q p = 0 := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change S.common p q = 0
    unfold common at *; simp_rw [mul_comm (S.i q _)] at e; exact e

lemma share {p q : P} (h : q ∉ S.graph.adj p) : ∃ l, S.i p l = 1 ∧ S.i q l = 1 := by
  have hn : S.common p q ≠ 0 := fun t => h (mem_filter.mpr ⟨mem_univ _, t⟩)
  rw [S.common_eq] at hn
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  exact ⟨l,(mem_filter.mp hl).2⟩
lemma avoid {p q : P} (h : q ∈ S.graph.adj p) {l : L} (a : S.i p l = 1) (b : S.i q l = 1) : False := by
  have he : S.common p q = 0 := (mem_filter.mp h).2
  rw [S.common_eq,card_eq_zero] at he
  have : l ∈ ({k | S.i p k = 1 ∧ S.i q k = 1} : Finset L) := mem_filter.mpr ⟨mem_univ _,a,b⟩
  simp [he] at this
lemma key (p : P) (l : L) : (∑ q, S.common p q * S.i q l) +
    (∑ q ∈ S.graph.adj p, S.i q l) = 5 + 4 * S.i p l := by
  have e := sum_congr (s₁ := univ) rfl (fun q _ => congrArg (· * S.i q l) (S.miss_eq p q))
  simp only [add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,S.col] at e
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at e
  simpa [graph] using e
lemma wave (p : P) (l : L) : (∑ q ∈ S.graph.adj p, S.i q l) =
    (∑ k ∈ S.dual.graph.adj l, S.i p k) := by
  have e : (∑ q, S.common p q * S.i q l) = (∑ k, S.dual.common l k * S.i p k) := by
    simp only [common,dual,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => sum_congr rfl (fun q _ => by ring))
  have h := S.key p l
  rw [e] at h
  exact Nat.add_left_cancel (h.trans (S.dual.key l p).symm)
end Plane
end CyclicLink

/- Wave equation on pairs of cycles. -/
set_option linter.unusedSectionVars false
namespace CyclicLink.Plane
open Finset Function
variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {S : Plane P L} (A : Orbit S.graph) (B : Orbit S.dual.graph)

def F (i j : ℕ) := S.i (A.x i) (B.x j)
lemma ub (i j : ℕ) : F A B i j ≤ 1 := S.le _ _
lemma flip (i j : ℕ) : F A B i j = F (S:=S.dual) B A j i := rfl
lemma d1 (i j : ℕ) : F A B i (j+1) + F A B (i+2) (j+1) =
    F A B (i+1) j + F A B (i+1) (j+2) := by
  have h := S.wave (A.x (i+1)) (B.x (j+1))
  rw [A.step,B.step,sum_pair (RingGraph.gaps A.step i).2,sum_pair (RingGraph.gaps B.step j).2] at h
  exact h
lemma slide (i j k : ℕ) : F A B i (j+k) + F A B (i+k+1) (j+1) =
    F A B (i+1) (j+k+1) + F A B (i+k) j := by
  induction k generalizing i j with
  | zero => simp [add_comm]
  | succ k ih =>
    have e := ih i (j+1)
    rw [show j+1+k = j+k.succ by omega] at e
    have f := d1 A B (i+k) j
    simp only [Nat.add_succ,Nat.add_zero] at *
    omega
lemma bigslide (i j k t : ℕ) : F A B i (j+k) + F A B (i+k+t) (j+t) =
    F A B (i+t) (j+k+t) + F A B (i+k) j := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e := slide A B (i+t) (j+t) k
    rw [show i+t+k = i+k+t by omega,show j+t+k = j+k+t by omega] at e
    simp only [Nat.add_succ,Nat.add_zero] at *
    omega

lemma push (i j : ℕ) : F A B i (j+A.m) = F A B i j := by
  have e := bigslide A B i j A.m A.m
  have h₁ := ub A B i j
  have h₂ := ub A B i (j+A.m+A.m)
  unfold F at *
  simp only [A.per _] at e
  omega
lemma pull (i j : ℕ) : F A B (i+B.m) j = F A B i j := push (S:=S.dual) B A j i
lemma comparable (h : F A B 0 0 = 1) : A.m ∣ B.m ∨ B.m ∣ A.m := by
  by_cases e : A.m ∣ B.m
  · exact .inl e
  right
  rw [← B.closes]
  have t : F A B 0 A.m = 1 := by simpa using (push A B 0 0).trans h
  have v : F A B B.m 0 = 1 := by simpa using (pull A B 0 0).trans h
  have u : F A B B.m A.m = 1 := by simpa using (pull A B 0 A.m).trans t
  exact S.uniq (mt A.closes.mp e) u v t h

lemma noFour (A : Orbit S.graph) : A.m ≠ 4 := by
  intro e
  have pp (i : ℕ) : A.x (i+4) = A.x i := by rw [← e,A.per]
  have t : A.x 2 ∉ S.graph.adj (A.x 0) := by
    rw [← pp, A.step 3]
    simp only [mem_insert,mem_singleton,A.eq,e]
    decide
  obtain ⟨l,h,g⟩ := S.share t
  obtain ⟨B,rfl⟩ := S.dual.graph.orbit l
  have aux (i : ℕ) (a : S.i (A.x i) (B.x 0) = 1)
      (b : S.i (A.x (i+2)) (B.x 0) = 1) : S.i (A.x i) (B.x 2) = 1 := by
    have e := bigslide A B i 0 2 2
    unfold F at e
    rw [show i+2+2 = i+4 by omega, pp] at e
    have := S.le (A.x (i+2)) (B.x 4)
    have := S.le (A.x i) (B.x 2)
    norm_num at e
    omega
  have g4 : S.i (A.x (2+2)) (B.x 0) = 1 := by rw [pp 0];exact h
  have hn := S.uniq (RingGraph.gaps A.step 0).2 h (aux 0 h g) g (aux 2 g g4)
  exact (RingGraph.gaps B.step 0).2 hn
end CyclicLink.Plane

/- Restrictions on the cycle partitions. -/
set_option linter.unusedSectionVars false
namespace CyclicLink.Plane
open Finset Function
variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {S : Plane P L}

lemma limit (A : Orbit S.graph) : A.m ≤ 20 ∨ A.m = 23 := by
  have hc := card_le_univ A.pts
  rw [A.size,S.np] at hc
  by_cases e : A.m = 23
  · exact Or.inr e
  left
  have t : (univ \ A.pts).card = 23 - A.m := by rw [card_sdiff_of_subset (subset_univ _),card_univ,S.np,A.size]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ \ A.pts).card by omega)
  obtain ⟨B,rfl⟩ := S.graph.orbit a
  have hs : B.pts ⊆ univ \ A.pts := by
    apply B.sub _ ha
    intro p hp q h
    exact mem_sdiff.mpr ⟨mem_univ _,fun hm => (mem_sdiff.mp hp).2 (A.closed hm (S.graph.sym h))⟩
  have h := card_le_card hs
  rw [B.size] at h
  have := B.lo; omega

lemma meet {A B : Orbit S.graph} (h : Disjoint A.pts B.pts) :
    ∃ Z : Orbit S.dual.graph, F A Z 0 0 = 1 ∧ F B Z 0 0 = 1 := by
  have ht : B.x 0 ∉ S.graph.adj (A.x 0) := fun e => disjoint_left.mp h (A.neighbors e) (B.mem 0)
  obtain ⟨l,hl,hk⟩ := S.share ht
  obtain ⟨Z,rfl⟩ := S.dual.graph.orbit l
  exact ⟨Z,hl,hk⟩

lemma divides {A B : Orbit S.graph} {Z : Orbit S.dual.graph} (ha : F A Z 0 0 = 1)
    (hb : F B Z 0 0 = 1) (h : A.m.Coprime B.m) : A.m ∣ Z.m := by
  rcases comparable A Z ha with h'|h'
  · exact h'
  exfalso
  have t := h.of_dvd_left h'
  have := B.lo; have := Z.lo
  rcases comparable B Z hb with e|e
  · have := t.symm.eq_one_of_dvd e; omega
  · have := t.eq_one_of_dvd e; omega

lemma classifies {A B : Orbit S.graph} {Z : Orbit S.dual.graph} (ha : F A Z 0 0 = 1)
    (hb : F B Z 0 0 = 1) (h : A.m.Coprime B.m) : Z.m = 15 := by
  have hv := h.mul_dvd_of_dvd_of_dvd (divides ha hb h) (divides hb ha h.symm)
  have hl := Nat.le_of_dvd Z.pos hv
  have := limit Z
  have := A.lo; have := B.lo; have := noFour A; have := noFour B
  have ht (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hz : a*b ≤ 23) : a ≤ 7 := by nlinarith
  have h1 := ht _ _ A.lo B.lo (show A.m * B.m ≤ 23 by omega)
  have h2 := ht _ _ B.lo A.lo (show B.m * A.m ≤ 23 by rw [mul_comm]; omega)
  have hx : ∀ a b : Fin 8, 3 ≤ a.val ∧ 3 ≤ b.val ∧ a.val ≠ 4 ∧ b.val ≠ 4 ∧ a.val.Coprime b.val →
      ∀ c : Fin 24, (c.val ≤ 20 ∨ c.val = 23) ∧ 3 ≤ c.val ∧ a.val*b.val ∣ c.val → c.val = 15 := by decide +kernel
  exact hx ⟨A.m,by omega⟩ ⟨B.m,by omega⟩ ⟨A.lo,B.lo,noFour A,noFour B,h⟩ ⟨Z.m,by omega⟩ ⟨limit Z,Z.lo,hv⟩

lemma sumLo (l : List (Orbit S.graph)) (h : l ≠ []) : 3 ≤ (l.map Orbit.m).sum := by
  cases l with
  | nil => contradiction
  | cons a l => simp only [List.map_cons,List.sum_cons];have := a.lo; omega

lemma either (S : Plane P L) : (∃ A : Orbit S.graph, A.m = 23) ∨
    (∃ Z : Orbit S.dual.graph, Z.m = 15) := by
  obtain ⟨l,hs,hd,_⟩ := S.graph.partition univ (fun _ _ => subset_univ _)
  rw [card_univ,S.np] at hs
  let _inst : Std.Symm (fun X Y : Orbit S.graph => Disjoint X.pts Y.pts) := ⟨fun _ _ h => h.symm⟩
  by_cases t : ∃ A ∈ l, ∃ B ∈ l, A.m.Coprime B.m
  · right
    obtain ⟨A,hA,B,hB,H⟩ := t
    have hn : A ≠ B := by
      intro e; subst B; have := H.eq_one_of_dvd dvd_rfl;have := A.lo; omega
    obtain ⟨Z,ha,hb⟩ := meet (hd.forall hA hB hn)
    exact ⟨Z,classifies ha hb H⟩
  left
  have nn : ∀ A ∈ l, ∀ B ∈ l, ¬A.m.Coprime B.m := fun A ha B hb e => t ⟨A,ha,B,hb,e⟩
  have large (A : Orbit S.graph) (ha : A ∈ l) : 6 ≤ A.m := by
    by_contra e
    have := A.lo; have := noFour A
    have ht : A.m = 3 ∨ A.m = 5 := by omega
    have p : Nat.Prime A.m := by rcases ht with h|h <;> rw [h] <;> decide
    have h : A.m ∣ (l.map Orbit.m).sum := by
      apply List.dvd_sum
      intro m hm
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
      exact by_contra fun h => nn A ha B hB (p.coprime_iff_not_dvd.mpr h)
    rw [hs] at h
    rcases ht with e|e <;> rw [e] at h <;> norm_num at h
  have small (A B : Orbit S.graph) (ha : A ∈ l) (hb : B ∈ l) (h : A.m+B.m = 23) : False := by
    have h0 := large A ha; have h1 := large B hb
    have ht : ∀ a : Fin 23, 6 ≤ a.val → a.val.Coprime (23-a.val) := by decide +kernel
    apply nn A ha B hb
    rw [show B.m = 23-A.m by omega];exact ht ⟨A.m,by omega⟩ h0
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,r⟩⟩⟩⟩ <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hs
  · contradiction
  · exact ⟨a,hs⟩
  · exact (small a b (by simp) (by simp) hs).elim
  · have ha := large a (by simp); have hb := large b (by simp);have hc := large c (by simp)
    have hn := nn a (by simp) b (by simp)
    have hm := nn a (by simp) c (by simp)
    have hk := nn b (by simp) c (by simp)
    have ht : ∀ a b : Fin 12, (6 ≤ a.val ∧ 6 ≤ b.val ∧ a.val+b.val ≤ 17) →
        a.val.Coprime b.val ∨ a.val.Coprime (23-a.val-b.val) ∨ b.val.Coprime (23-a.val-b.val) := by decide +kernel
    have hh : a.m.Coprime b.m ∨ a.m.Coprime (23-a.m-b.m) ∨ b.m.Coprime (23-a.m-b.m) :=
      ht ⟨a.m,by omega⟩ ⟨b.m,by omega⟩ ⟨ha,hb,by simp;omega⟩
    rw [show 23-a.m-b.m = c.m by omega] at hh
    tauto
  · have := large a (by simp); have := large b (by simp);have := large c (by simp);have := large d (by simp);omega

lemma rest (T : Orbit S.graph) (h : T.m = 15) : ∃ A B : Orbit S.graph, A.m = 3 ∧ B.m = 5 ∧
    Disjoint A.pts B.pts ∧ Disjoint T.pts A.pts ∧ Disjoint T.pts B.pts := by
  have hc : ∀ a ∈ univ \ T.pts, S.graph.adj a ⊆ univ \ T.pts := by
    intro a ha b hb
    exact mem_sdiff.mpr ⟨mem_univ _, fun ht => (mem_sdiff.mp ha).2 (T.closed ht (S.graph.sym hb))⟩
  obtain ⟨l,hs,hd,he⟩ := S.graph.partition _ hc
  rw [card_sdiff_of_subset (subset_univ _),card_univ,S.np,T.size,h] at hs
  have ds (A : Orbit S.graph) (ha : A ∈ l) : Disjoint T.pts A.pts := by
    exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (he _ ha hy)).2 hx)
  rcases l with _|⟨a,_|⟨b,_|⟨c,r⟩⟩⟩ <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hs
  · contradiction
  · obtain ⟨Z,hZ,hA⟩ := meet (ds a (by simp))
    have cp : a.m.Coprime T.m := by rw [hs,h]; decide
    have dv := divides hA hZ cp
    rw [classifies hA hZ cp,hs] at dv
    norm_num at dv
  · have := a.lo; have := b.lo; have := noFour a
    have dis := (List.pairwise_cons.mp hd).1 b (by simp)
    rcases show a.m = 3 ∨ a.m = 5 by omega with h'|h'
    · exact ⟨a,b,h',by omega,dis,ds a (by simp),ds b (by simp)⟩
    · exact ⟨b,a,by omega,h',dis.symm,ds b (by simp),ds a (by simp)⟩
  · have := a.lo;have := b.lo;have := c.lo; omega
end CyclicLink.Plane

/- Incidence between equal odd cycles is circulant up to reversal. -/
set_option linter.unusedSectionVars false
namespace CyclicLink.Plane
open Finset Function
variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {S : Plane P L} (A : Orbit S.graph) (B : Orbit S.dual.graph)

def delta (i j : ℕ) : ℤ := (F A B i j : ℤ) - F A B (i+1) (j+1)
lemma ds (i j : ℕ) : delta A B i j = delta A B 0 (j+i) := by
  have := slide A B 0 j i
  simp only [zero_add] at this
  simp only [delta,zero_add]; omega
lemma dbound (i j : ℕ) : delta A B i j ≠ 0 →
    F A B i j ≠ F A B (i+1) (j+1) := by unfold delta;omega

lemma circulant (h : A.m = B.m) (nm : A.m = 15 ∨ A.m = 23) :
    (∀ i j k, F A B i j = F A B (i+k) (j+k)) ∨
    (∀ i j k, F A B (i+k) j = F A B i (j+k)) := by
  by_cases hz : ∀ i j, delta A B i j = 0
  · left
    intro i j k
    induction k with
    | zero => rfl
    | succ k ih =>
      have := hz (i+k) (j+k)
      unfold delta at this
      rw [ih,show i+k.succ = i+k+1 by rfl,show j+k.succ = j+k+1 by rfl]
      omega
  right
  push Not at hz
  obtain ⟨a,b,hn⟩ := hz
  rw [ds] at hn
  have dm (i : ℕ) : delta A B 0 i = delta A B 0 (i%A.m) := by
    have hm : B.x ((i % A.m)+1) = B.x (i+1) := by
      rw [B.eq,← h,Nat.mod_add_mod]
    unfold delta F
    rw [hm,h,B.red]
  have aux (i j k : ℕ) : ∃ t : ℕ, (j+t+(i+t+k))%A.m = (b+a)%A.m := by
    have ht : ∀ n x y : ℕ, (n = 15 ∨ n = 23) → x < n → y < n →
        ∃ t : ℕ, (x + 2*t)%n = y := by
      intro n x y m hx hy
      have hh : ∀ x y : Fin 23, (x.val < 15 ∧ y.val < 15 → ∃ t : Fin 15, (x.val+2*t.val)%15=y.val) ∧
          ∃ t : Fin 23, (x.val+2*t.val)%23=y.val := by decide +kernel
      rcases m with rfl|rfl
      · obtain ⟨t,he⟩ := (hh ⟨x,by omega⟩ ⟨y,by omega⟩).1 ⟨hx,hy⟩;exact ⟨_,he⟩
      · obtain ⟨t,he⟩ := (hh ⟨x,hx⟩ ⟨y,hy⟩).2;exact ⟨_,he⟩
    obtain ⟨t,he⟩ := ht A.m ((j+i+k)%A.m) ((b+a)%A.m) nm (Nat.mod_lt _ A.pos) (Nat.mod_lt _ A.pos)
    rw [Nat.mod_add_mod] at he
    exact ⟨t,by rw [show j+t+(i+t+k) = j+i+k+2*t by omega,he]⟩
  intro i j k
  obtain ⟨t,ht⟩ := aux i j k
  have dd : delta A B (i+t+k) (j+t) = delta A B 0 (b+a) := by rw [ds,dm,ht,← dm]
  have de : delta A B (i+t) (j+t+k) = delta A B 0 (b+a) := by
    rw [ds,show j+t+k+(i+t) = j+t+(i+t+k) by omega,dm,ht,← dm]
  have hh := bigslide A B i j k t
  rw [show i+k+t = i+t+k by omega,show j+k+t = j+t+k by omega] at hh
  have := ub A B (i+t+k) (j+t)
  have := ub A B (i+t+k+1) (j+t+1)
  have := ub A B (i+t) (j+t+k)
  have := ub A B (i+t+1) (j+t+k+1)
  unfold delta at *;omega

lemma slid (h : A.m = B.m) (nm : A.m = 15 ∨ A.m = 23) {i k : ℕ}
    (a : F A B i 0 = 1) (b : F A B (i+k) 0 = 1) :
    (F A B i k = 1 ∧ ∀ t, F A B (t+k) 0 = F A B t k) ∨
    (F A B (i+k) k = 1 ∧ ∀ t, F A B t 0 = F A B (t+k) k) := by
  rcases circulant A B h nm with hc|hc
  · right;have ht (t : ℕ) : F A B t 0 = F A B (t+k) k := by simpa using hc t 0 k
    exact ⟨(ht i).symm.trans a,ht⟩
  · left;have ht (t : ℕ) : F A B (t+k) 0 = F A B t k := by simpa using hc t 0 k
    exact ⟨(ht i).symm.trans b,ht⟩

lemma sidon (h : A.m = B.m) (nm : A.m = 15 ∨ A.m = 23) {i j k : ℕ} (hk : ¬A.m ∣ k)
    (a : F A B i 0 = 1) (b : F A B (i+k) 0 = 1) (c : F A B j 0 = 1) (d : F A B (j+k) 0 = 1) :
    A.x i = A.x j := by
  have hn : B.x k ≠ B.x 0 := by rw [Ne,B.closes,← h]; exact hk
  rcases slid A B h nm a b with ⟨e,f⟩|⟨e,f⟩
  · rw [f] at d
    exact S.dual.uniq hn e d a c
  · rw [f] at c
    have he := S.dual.uniq hn e c b d
    rw [A.eq] at he ⊢
    exact Nat.ModEq.add_right_cancel (n:=A.m) (a:=i) (b:=j) (Nat.ModEq.refl k) he

lemma notadj {i : ℕ} (a : F A B i 0 = 1) (b : F A B (i+1) 0 = 1) : False := by
  exact S.avoid (p:=A.x (i+1)) (q:=A.x i) (by rw [A.step];simp) b a

variable {n : ℕ} [NeZero n]
lemma inject (ha : A.m = n) : Injective (fun x : Fin n => A.x x.val) := by
  intro i j h
  apply Fin.ext
  change A.x i.val = A.x j.val at h
  rwa [A.eq,ha,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at h

lemma fplus (ha : A.m = n) (i k : Fin n) :
    F A B (i+k).val 0 = F A B (i.val+k.val) 0 := by
  unfold F; rw [Fin.add_def];change S.i (A.x ((i.val+k.val)%n)) (B.x 0) = _; rw [show ∀ x : ℕ, A.x (x%n) = A.x x from fun x => by rw [← ha,A.red]]

lemma finSidon (ha : A.m = n) (hb : B.m = n) (hn : n = 15 ∨ n = 23)
    {i j k : Fin n} (hk : k ≠ 0)
    (a : F A B i.val 0 = 1) (b : F A B (i+k).val 0 = 1)
    (c : F A B j.val 0 = 1) (d : F A B (j+k).val 0 = 1) : i = j := by
  rw [fplus A B ha] at b d
  have hv : ¬A.m ∣ k.val := by
    rw [ha,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt k.isLt]
    exact fun e => hk (Fin.ext e)
  exact inject A ha (sidon A B (ha.trans hb.symm) (by rwa [ha]) hv a b c d)
end CyclicLink.Plane

/- Exclude the exceptional partition and force a single cycle. -/
set_option linter.unusedSectionVars false
namespace CyclicLink.Plane
open Finset Function
variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {S : Plane P L}

lemma fibre (S : Plane P L) (l : L) : #{p | S.i p l = 1} = 5 := by
  rw [card_filter,← S.col l]
  apply sum_congr rfl
  intro p _;have := S.le p l;split <;> omega

lemma pointRepeat {X : Orbit S.graph} {Z : Orbit S.dual.graph} (h : F X Z 0 0 = 1)
    {k : ℕ} (hk : X.m ∣ k) : F X Z 0 k = 1 := by
  obtain ⟨r,rfl⟩ := hk
  induction r with
  | zero => simpa
  | succ r ih => rw [Nat.mul_succ,push,ih]

lemma singleton {X : Orbit S.graph} {Z : Orbit S.dual.graph} (h : F X Z 0 0 = 1)
    (ht : X.m < Z.m) {p : P} (hp : p ∈ X.pts) (he : S.i p (Z.x 0) = 1) : p = X.x 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  have hne : Z.x X.m ≠ Z.x 0 := by
    rw [Ne,Z.closes]; exact Nat.not_dvd_of_pos_of_lt X.pos ht
  have h2 : F X Z i X.m = 1 := by rw [← zero_add X.m,push]; exact he
  exact S.dual.uniq hne h2 (pointRepeat h dvd_rfl) he h

lemma excludeGap {T X : Orbit S.graph} {Z : Orbit S.dual.graph} (t : T.m = 15) (z : Z.m = 15)
    (h : F X Z 0 0 = 1) (ds : Disjoint T.pts X.pts) {i k : Fin 15} (hk : k ≠ 0)
    (a : F T Z i.val 0 = 1) (b : F T Z (i+k).val 0 = 1) : ¬ X.m ∣ k.val := by
  intro hd
  have hn : Z.x k.val ≠ Z.x 0 := by
    rw [Ne,Z.closes,z,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt k.isLt]
    exact fun e => hk (Fin.ext e)
  have hc := pointRepeat h hd
  rw [fplus T Z t] at b
  rcases slid T Z (t.trans z.symm) (.inl t) a b with ⟨e,_⟩|⟨e,_⟩
  · exact disjoint_left.mp ds (T.mem _) ((S.dual.uniq hn e hc a h).symm ▸ X.mem 0)
  · exact disjoint_left.mp ds (T.mem _) ((S.dual.uniq hn e hc b h).symm ▸ X.mem 0)

def good (k : Fin 15) := k ≠ 1 ∧ ¬3 ∣ k.val ∧ ¬5 ∣ k.val
instance (k : Fin 15) : Decidable (good k) := by unfold good; infer_instance

lemma triangle (W : Finset (Fin 15))
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → good (j-i))
    (hs : ∀ i j k : Fin 15, k ≠ 0 → i ∈ W → i+k ∈ W → j ∈ W → j+k ∈ W → i = j) : W.card ≤ 2 := by
  have ht : ∀ x y z : Fin 15, good (y-x) → good (x-y) → good (z-x) → good (x-z) → good (z-y) → good (y-z) →
        y+(y-x) = z ∨ z+(z-x) = y ∨ x+(x-y) = z := by decide +kernel
  by_contra! he
  obtain ⟨x,hx,y,hy,z,hz,h1,h2,h3⟩ := two_lt_card.mp he
  have no (i j k : Fin 15) (a : i ∈ W) (b : j ∈ W) (c : k ∈ W) (e : i ≠ j) (f : j+(j-i) = k) : False :=
    e (hs i j (j-i) (sub_ne_zero.mpr e.symm) a (by rwa [add_sub_cancel]) b (by rwa [f]))
  rcases ht x y z (h _ hx _ hy h1) (h _ hy _ hx h1.symm) (h _ hx _ hz h2)
      (h _ hz _ hx h2.symm) (h _ hy _ hz h3) (h _ hz _ hy h3.symm) with e|e|e
  · exact no x y z hx hy hz h1 e
  · exact no x z y hx hz hy h2 e
  · exact no y x z hy hx hz h1.symm e

lemma no15 (T : Orbit S.graph) (ht : T.m = 15) : False := by
  obtain ⟨A,B,ha,hb,dab,dta,dtb⟩ := rest T ht
  obtain ⟨Z,a,b⟩ := meet dab
  have hz := classifies a b (by rw [ha,hb];decide)
  have hall : T.pts ∪ (A.pts ∪ B.pts) = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨dta,dtb⟩),card_union_of_disjoint dab,
        T.size,A.size,B.size,ht,ha,hb,S.np]
  let W := univ.filter fun i : Fin 15 => F T Z i.val 0 = 1
  have hw (i : Fin 15) : i ∈ W ↔ F T Z i.val 0 = 1 := by simp [W]
  have sizeW : W.card ≤ 2 := by
    apply triangle W
    · intro i hi j hj hn
      have hk : j-i ≠ 0 := sub_ne_zero.mpr hn.symm
      have x := (hw i).mp hi
      have y : F T Z (i+(j-i)).val 0 = 1 := by rw [add_sub_cancel];exact (hw j).mp hj
      refine ⟨?_,ha ▸ excludeGap ht hz a dta hk x y,hb ▸ excludeGap ht hz b dtb hk x y⟩
      intro e
      rw [e,fplus T Z ht] at y
      exact notadj T Z x y
    · intro i j k hk x y z w
      exact finSidon T Z ht hz (.inl rfl) hk ((hw _).mp x) ((hw _).mp y) ((hw _).mp z) ((hw _).mp w)
  let f (i : Fin 15) := T.x i.val
  have incl : univ.filter (fun p => S.i p (Z.x 0) = 1) ⊆ W.image f ∪ {A.x 0,B.x 0} := by
    intro p hp
    have hi := (mem_filter.mp hp).2
    have hh : p ∈ T.pts ∪ (A.pts ∪ B.pts) := hall.symm ▸ mem_univ p
    rcases mem_union.mp hh with h|h
    · obtain ⟨i,hr,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨⟨i,ht ▸ mem_range.mp hr⟩,(hw _).mpr hi,rfl⟩)
    · rcases mem_union.mp h with h|h
      · exact mem_union_right _ (mem_insert.mpr (.inl (singleton a (by omega) h hi)))
      · exact mem_union_right _ (mem_insert.mpr (.inr (mem_singleton.mpr (singleton b (by omega) h hi))))
  have h := (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add (card_image_le.trans sizeW) card_le_two))
  rw [fibre] at h;omega

lemma full (S : Plane P L) : ∃ A : Orbit S.graph, A.m = 23 := by
  rcases either S with h|⟨T,h⟩
  · exact h
  · exact (no15 T h).elim
end CyclicLink.Plane

/- Tiny sorting lemmas. -/
namespace CyclicLink
open Finset Function
variable {X : Type} [LinearOrder X]
lemma takeSmall {s : Finset X} {n : ℕ} (h : s.card = n+1) :
    ∃ x : X, ∃ t : Finset X, s = insert x t ∧ t.card = n ∧ ∀ y ∈ t, x < y := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  let x := s.min' hn
  have hx := s.min'_mem hn
  refine ⟨x,s.erase x,(insert_erase hx).symm,by rw [card_erase_of_mem hx,h];omega,?_⟩
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  exact (s.min'_le y hy).lt_of_ne hne.symm
lemma sorted3 {s : Finset X} (h : s.card = 3) :
    ∃ x y z : X, x < y ∧ y < z ∧ s = {x,y,z} := by
  obtain ⟨x,t,rfl,ht,hx⟩ := takeSmall h
  obtain ⟨y,u,rfl,hu,hy⟩ := takeSmall ht
  obtain ⟨z,rfl⟩ := card_eq_one.mp hu
  exact ⟨x,y,z,hx y (by simp),hy z (by simp),rfl⟩
lemma sorted5 {s : Finset X} (h : s.card = 5) :
    ∃ a b x y z : X, a < b ∧ b < x ∧ x < y ∧ y < z ∧ s = {a,b,x,y,z} := by
  obtain ⟨a,t,rfl,ht,ha⟩ := takeSmall h
  obtain ⟨b,u,rfl,hu,hb⟩ := takeSmall ht
  obtain ⟨x,y,z,hx,hy,rfl⟩ := sorted3 hu
  exact ⟨a,b,x,y,z,ha b (by simp),hb x (by simp),hx,hy,rfl⟩
end CyclicLink

/- Check cyclic difference sets with a prescribed difference two. -/
set_option linter.unusedSectionVars false
namespace CyclicLink
open Finset Function
abbrev R := Fin 23

def separate (l : List R) := ∀ a ∈ l, a+1 ∉ l
instance (l : List R) : Decidable (separate l) := by unfold separate;infer_instance

def sparse (l : List R) := ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ c ∈ l, a ≠ c → c+(b-a) ∉ l
instance (l : List R) : Decidable (sparse l) := by unfold sparse;infer_instance
set_option maxHeartbeats 1000000 in
lemma dClass : ∀ x y z : R, 2 < x → x < y → y < z → separate [0,2,x,y,z] → sparse [0,2,x,y,z] →
    (x = 6 ∧ y = 15 ∧ z = 18) ∨ (x = 7 ∧ y = 10 ∧ z = 19) := by decide +kernel
end CyclicLink

/- Identify the lines up to isomorphism. -/
namespace CyclicLink
open Finset Function

def D : Finset R := {0,2,6,15,18}
namespace Plane
variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {S : Plane P L} (A : Orbit S.graph) (B : Orbit S.dual.graph)
lemma onto (h : A.m = 23) : Bijective (fun i : R => A.x i.val) := by
  apply (Fintype.bijective_iff_injective_and_card ..).mpr
  exact ⟨inject A h,by rw [S.np];rfl⟩

lemma shifts (h : A.m = 23) (k : B.m = 23) (t : R) :
    ∃ l, ∀ i : R, F A B i.val 0 = 1 → S.i (A.x (i+t).val) l = 1 := by
  rcases circulant A B (h.trans k.symm) (.inr h) with hc|hc
  · refine ⟨B.x t.val,?_⟩
    intro i hi
    have he := hc i.val 0 t.val
    rw [zero_add] at he
    have eq : A.x (i+t).val = A.x (i.val+t.val) := by rw [A.eq,h,Fin.val_add,Nat.mod_mod]
    rw [eq]; exact he.symm.trans hi
  · refine ⟨B.x (-t).val,?_⟩
    intro i hi
    rw [← show F A B (i+t).val (-t).val = S.i (A.x (i+t).val) (B.x (-t).val) from rfl]
    have he := hc (i+t).val 0 (-t).val
    rw [zero_add,← fplus A B h,add_neg_cancel_right] at he
    exact he.symm.trans hi

lemma first (h : A.m = 23) (k : B.m = 23) (a : F A B 0 0 = 1) (b : F A B 2 0 = 1) :
    (∀ i ∈ D, F A B i.val 0 = 1) ∨ (∀ i ∈ D, F A B (2-i).val 0 = 1) := by
  let W := univ.filter fun i : R => F A B i.val 0 = 1
  have hw (i : R) : i ∈ W ↔ F A B i.val 0 = 1 := by simp [W]
  have wc : W.card = 5 := by
    rw [← card_image_of_injective W (inject A h),← S.fibre (B.x 0)]
    congr 1
    ext p
    obtain ⟨i,rfl⟩ := (onto A h).2 p
    rw [mem_image,mem_filter,and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨j,hj,he⟩
      obtain rfl := inject A h he
      exact (hw _).mp hj
    · exact fun hi => ⟨i,(hw _).mpr hi,rfl⟩
  have h0 : 0 ∈ W := (hw _).mpr a
  have h2 : 2 ∈ W := (hw _).mpr b
  let T := (W.erase 0).erase 2
  have tc : T.card = 3 := by
    unfold T;rw [card_erase_of_mem (show 2 ∈ W.erase 0 by simp [h2]),card_erase_of_mem h0,wc]
  obtain ⟨x,y,z,l,m,et⟩ := sorted3 tc
  have ew : W = {0,2,x,y,z} := by rw [← et]; exact (by unfold T;rw [insert_erase (by simp [h2]),insert_erase h0])
  have hl (i : R) : i ∈ [0,2,x,y,z] ↔ F A B i.val 0 = 1 := by rw [← hw,ew];simp
  have sep : separate [0,2,x,y,z] := by
    intro i hi hj
    rw [hl,fplus A B h] at hj
    exact notadj A B ((hl i).mp hi) hj
  have sp : sparse [0,2,x,y,z] := by
    intro i hi j hj e u hu f hv
    exact f (finSidon A B h k (.inr rfl) (sub_ne_zero.mpr e.symm) ((hl _).mp hi)
      (by rw [add_sub_cancel];exact (hl _).mp hj) ((hl _).mp hu) ((hl _).mp hv))
  have xx : x ∈ T := by simp [et]
  have ne0 := (mem_erase.mp (mem_erase.mp xx).2).1
  have ne2 := (mem_erase.mp xx).1
  have ne1 : x ≠ 1 := by intro e;apply sep 0 (by simp);rw [e];simp
  rcases dClass x y z ((by decide : ∀ i : R, i ≠ 0 → i ≠ 1 → i ≠ 2 → 2 < i) x ne0 ne1 ne2) l m sep sp with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · left;intro i hi;exact (hl _).mp ((by decide : ∀ i ∈ D, i ∈ [0,2,6,15,18]) i hi)
  · right;intro i hi;exact (hl _).mp ((by decide : ∀ i ∈ D, 2-i ∈ [0,2,7,10,19]) i hi)

lemma model (S : Plane P L) : ∃ e : R → P, Bijective e ∧ ∀ t : R, ∃ l, ∀ i ∈ D, S.i (e (i+t)) l = 1 := by
  obtain ⟨A,h⟩ := full S
  have pp (i : ℕ) : A.x (i+23) = A.x i := by rw [← h,A.per]
  have t : A.x 2 ∉ S.graph.adj (A.x 0) := by
    rw [← pp, A.step 22]
    simp only [mem_insert,mem_singleton,A.eq,h]
    decide
  obtain ⟨l,a,b⟩ := S.share t
  obtain ⟨B,rfl⟩ := S.dual.graph.orbit l
  have k : B.m = 23 := by
    have hn := B.lo
    have hh := limit (S:=S.dual) B
    have hc := comparable A B a
    rw [h] at hc
    rcases hc with c|c
    · have := Nat.le_of_dvd B.pos c;omega
    · exact ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp c).resolve_left (by omega)
  rcases first A B h k a b with H|H
  · refine ⟨_,onto A h,?_⟩
    intro t
    obtain ⟨l,hl⟩ := shifts A B h k t
    exact ⟨l,fun i hi => hl i (H i hi)⟩
  · refine ⟨fun i => A.x (2-i).val,(onto A h).comp ?_,?_⟩
    · exact (show Involutive (fun i : R => 2-i) by intro i;simp).bijective
    intro t
    obtain ⟨l,hl⟩ := shifts A B h k (-t)
    refine ⟨l,?_⟩
    intro i hi
    dsimp only
    rw [show (2 : R)-(i+t) = 2-i+ -t by abel]
    exact hl _ (H i hi)
end Plane
end CyclicLink

/- Triple obstruction table and exhaustive search with spacing constraints. -/
namespace CyclicLink
open Finset Function

def clear (i j : R) := ((1841681807329574565645201106005125853743086046059219815633049941311427000229233661300796395343667508664346562012867951079042127433953398312413580754944 : ℕ) >>> (i.val*23+j.val)) % 2 = 0
instance (i j : R) : Decidable (clear i j) := by unfold clear;infer_instance
lemma blockTable : ∀ i j : R, ¬ clear i j → i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ ∃ t ∈ D, t+i ∈ D ∧ t+j ∈ D := by decide +kernel

def ok (a b c : R) := clear (b-a) (c-a)
instance (a b c : R) : Decidable (ok a b c) := by unfold ok;infer_instance
set_option maxHeartbeats 3000000 in
lemma packed :
    ∀ a : R, 0 < a.val →
    ∀ b : R, a.val + 1 < b.val → ok 0 a b →
    ∀ x : R, b.val + 1 < x.val → ok 0 a x → ok 0 b x → ok a b x →
    ∀ y : R, x.val + 1 < y.val → ok 0 a y → ok 0 b y → ok 0 x y → ok a b y → ok a x y → ok b x y →
    ∀ z : R, y.val + 1 < z.val → z.val < 22 → ok 0 a z → ok 0 b z → ok 0 x z → ok 0 y z → ok a b z → ok a x z → ok a y z → ok b x z → ok b y z → ok x y z →
    a = 1 ∧ ((b = 5 ∧ x = 10 ∧ y = 19 ∧ z = 21) ∨ (b = 7 ∧ x = 9 ∧ y = 14 ∧ z = 21)) := by decide +kernel
end CyclicLink

/- Classify blocks with at most one adjacent pair. -/
namespace CyclicLink
open Finset Function

def U : Finset R := {0,1,5,10,19,21}
def V : Finset R := {0,1,7,9,14,21}
def slideBy (t : R) (W : Finset R) := W.image (· + t)
lemma slide_mem {t i : R} {W : Finset R} : i+t ∈ slideBy t W ↔ i ∈ W := by simp [slideBy]
lemma slide_card (t : R) (W : Finset R) : (slideBy t W).card = W.card := by
  exact card_image_of_injective _ (add_left_injective t)
def edges (W : Finset R) := W.filter fun i => i+1 ∈ W
lemma edge_iff (W : Finset R) (i : R) : i ∈ edges W ↔ i ∈ W ∧ i+1 ∈ W := mem_filter

def valid (W : Finset R) := ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ok a b c
lemma shift_valid {W : Finset R} (h : valid W) (t : R) : valid (slideBy t W) := by
  intro a ha b hb c hc
  obtain ⟨a,ma,rfl⟩ := mem_image.mp ha
  obtain ⟨b,mb,rfl⟩ := mem_image.mp hb
  obtain ⟨c,mc,rfl⟩ := mem_image.mp hc
  simpa only [ok,add_sub_add_right_eq_sub] using h a ma b mb c mc

lemma classify0 {W : Finset R} (h : valid W) (hw : W.card = 6) (h0 : 0 ∈ W)
    (he : ∀ i ∈ edges W, i = 0) : W = U ∨ W = V := by
  have gap {a b : R} (ha : a ∈ W.erase 0) (hb : b ∈ W.erase 0) (hh : a < b) : a.val+1 < b.val := by
    have hn : a+1 ≠ b := by
      intro e
      exact (mem_erase.mp ha).1 (he _ (mem_filter.mpr ⟨(mem_erase.mp ha).2,by rw [e];exact (mem_erase.mp hb).2⟩))
    exact (by decide : ∀ a b : R, a < b → a+1 ≠ b → a.val+1 < b.val) a b hh hn
  obtain ⟨a,b,x,y,z,h1,h2,h3,h4,hset⟩ := sorted5 (s:=W.erase 0) (by rw [card_erase_of_mem h0,hw])
  have ha : a ∈ W.erase 0 := by simp [hset]
  have hb : b ∈ W.erase 0 := by simp [hset]
  have hx : x ∈ W.erase 0 := by simp [hset]
  have hy : y ∈ W.erase 0 := by simp [hset]
  have hz : z ∈ W.erase 0 := by simp [hset]
  have hp : 0 < a.val := Nat.pos_of_ne_zero (fun e => (mem_erase.mp ha).1 (Fin.ext e))
  have hq : z.val < 22 := by
    have hn : z+1 ≠ 0 := by
      intro e
      exact (mem_erase.mp hz).1 (he _ (mem_filter.mpr ⟨(mem_erase.mp hz).2,by rw [e];exact h0⟩))
    exact (by decide : ∀ z : R, z+1 ≠ 0 → z.val < 22) z hn
  have hw' : W = {0,a,b,x,y,z} := by rw [← hset,insert_erase h0]
  have ia := (mem_erase.mp ha).2
  have ib := (mem_erase.mp hb).2
  have ix := (mem_erase.mp hx).2
  have iy := (mem_erase.mp hy).2
  have iz := (mem_erase.mp hz).2
  have i0 := h0
  obtain ⟨rfl,hh⟩ := packed a hp
    b (gap ha hb h1)
    (h _ i0 _ ia _ ib)
    x (gap hb hx h2)
    (h _ i0 _ ia _ ix)
    (h _ i0 _ ib _ ix)
    (h _ ia _ ib _ ix)
    y (gap hx hy h3)
    (h _ i0 _ ia _ iy)
    (h _ i0 _ ib _ iy)
    (h _ i0 _ ix _ iy)
    (h _ ia _ ib _ iy)
    (h _ ia _ ix _ iy)
    (h _ ib _ ix _ iy)
    z (gap hy hz h4) hq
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
  rcases hh with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact .inl hw'
  · exact .inr hw'

lemma classify {W : Finset R} (h : valid W) (hw : W.card = 6) (he : (edges W).card ≤ 1) :
    ∃ t, W = slideBy t U ∨ W = slideBy t V := by
  obtain ⟨t,ht,ht'⟩ : ∃ t ∈ W, ∀ i ∈ edges W, i = t := by
    by_cases ha : (edges W).Nonempty
    · obtain ⟨t,ht⟩ := ha
      exact ⟨t,(mem_filter.mp ht).1,fun i hi => card_le_one.mp he i hi t ht⟩
    · obtain ⟨t,ht⟩ := card_pos.mp (show 0 < W.card by omega)
      exact ⟨t,ht,fun i hi => (ha ⟨i,hi⟩).elim⟩
  have mem (i : R) : i ∈ slideBy (-t) W ↔ i+t ∈ W := by simpa using (slide_mem (i:=i+t) (t:=-t) (W:=W))
  have hh : ∀ i ∈ edges (slideBy (-t) W), i = 0 := by
    intro i hi
    rw [edge_iff,mem,mem,add_right_comm] at hi
    exact add_right_cancel (show i+t = 0+t by rw [zero_add];exact ht' _ (mem_filter.mpr hi))
  have hb := classify0 (shift_valid h (-t)) (by rw [slide_card,hw]) (by rw [mem,zero_add];exact ht) hh
  have eq : slideBy t (slideBy (-t) W) = W := by unfold slideBy;rw [image_image];simp
  refine ⟨t,?_⟩
  rcases hb with hb|hb
  · exact .inl (by rw [hb] at eq;exact eq.symm)
  · exact .inr (by rw [hb] at eq;exact eq.symm)
end CyclicLink

/- Contradiction by counting adjacent pairs; then counting degrees in the original code. -/
namespace CyclicLink
open Finset Function

lemma shortEdge {W : Finset R} (h : valid W) (hw : W.card = 6) (he : (edges W).card ≤ 1) :
    (edges W).card = 1 := by
  obtain ⟨t,ht⟩ := classify h hw he
  have e : t ∈ edges W := by
    have eq : ∀ t : R, t ∈ edges (slideBy t U) ∧ t ∈ edges (slideBy t V) := by decide +kernel
    rcases ht with rfl|rfl
    · exact (eq t).1
    · exact (eq t).2
  have := card_pos.mpr ⟨t,e⟩;omega

lemma sparse_shift (s : Finset R) (k : R) (h : ∀ t ∈ s, ∀ u : R, u = k ∨ u = k+k → t+u ∉ s) : s.card ≤ 7 := by
  have hd (u : R) (hu : u = k ∨ u = k+k) : Disjoint s (slideBy u s) := by
    apply disjoint_left.mpr
    intro i hi ht
    obtain ⟨t,hmem,rfl⟩ := mem_image.mp ht
    exact h t hmem u hu hi
  have hh : Disjoint (slideBy k s) (slideBy (k+k) s) := by
    apply disjoint_left.mpr
    intro i hi ht
    obtain ⟨t,hmem,rfl⟩ := mem_image.mp ht
    obtain ⟨a,ha,he⟩ := mem_image.mp hi
    rw [← add_assoc] at he
    exact h t hmem k (.inl rfl) (add_right_cancel he ▸ ha)
  have b := card_le_univ (s ∪ (slideBy k s ∪ slideBy (k+k) s))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd _ (.inl rfl), hd _ (.inr rfl)⟩),
    card_union_of_disjoint hh,slide_card,slide_card,show Fintype.card R = 23 from rfl] at b
  omega

variable {X : Type} [Fintype X]
lemma bound_shift (f : X → Finset R) (pk : ∀ x y, x ≠ y → (f x ∩ f y).card ≤ 2)
    (D : Finset R) (c : D = U ∨ D = V) : #{x | ∃ t : R, f x = slideBy t D} ≤ 7 := by
  obtain ⟨k,eq⟩ : ∃ k : R, ∀ t u : R, u = k ∨ u = k+k → t ≠ t+u ∧ 2 < (slideBy t D ∩ slideBy (t+u) D).card := by
    rcases c with rfl|rfl
    · exact ⟨9,by decide +kernel⟩
    · exact ⟨7,by decide +kernel⟩
  have hd : D.card = 6 := by rcases c with rfl|rfl <;> decide
  let s := univ.filter fun x => ∃ t : R, f x = slideBy t D
  have hh : ∀ x : X, ∃ t : R, x ∈ s → f x = slideBy t D := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨t,ht⟩ := (mem_filter.mp hx).2
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using hh
  have hinj : Set.InjOn g s := by
    intro x hx y hy hxy
    by_contra hn
    have := pk x y hn
    rw [hg _ hx,hg _ hy,hxy,inter_self,slide_card,hd] at this;omega
  change s.card ≤ 7
  rw [← card_image_of_injOn hinj]
  apply sparse_shift _ k
  intro t ht u hu ht'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,he⟩ := mem_image.mp ht'
  have hn : x ≠ y := by
    intro e
    rw [← e] at he
    exact (eq _ u hu).1 he
  have := pk x y hn
  rw [hg _ hx,hg _ hy,he] at this
  exact (eq _ u hu).2.not_ge this

lemma impossible (f : X → Finset R) (n : 65 ≤ Fintype.card X)
    (pk : ∀ x y, x ≠ y → (f x ∩ f y).card ≤ 2)
    (hw : ∀ x, (f x).card = 6) (hv : ∀ x, valid (f x))
    (cap : ∀ i, #{x | i ∈ edges (f x)} ≤ 5) : False := by
  classical
  let s := univ.filter fun x => (edges (f x)).card ≤ 1
  have sc : s.card ≤ 14 := by
    have inc : s ⊆ (univ.filter fun x => ∃ t : R, f x = slideBy t U) ∪ (univ.filter fun x => ∃ t : R, f x = slideBy t V) := by
      intro x hx
      obtain ⟨t,ht|ht⟩ := classify (hv x) (hw x) (mem_filter.mp hx).2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t,ht⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,t,ht⟩)
    exact (card_le_card inc).trans ((card_union_le ..).trans
      (Nat.add_le_add (bound_shift f pk U (.inl rfl)) (bound_shift f pk V (.inr rfl))))
  have lo : ∑ x : X, 2 ≤ (∑ x, (edges (f x)).card) + s.card := by
    unfold s
    rw [card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    · rename_i h;rw [shortEdge (hv x) (hw x) h]
    · omega
  have hi : (∑ x, (edges (f x)).card) ≤ ∑ _ : R, 5 := by
    calc
      _ = ∑ i : R, #{x | i ∈ edges (f x)} := by
        simp_rw [card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _;rw [← card_filter];simp
      _ ≤ _ := sum_le_sum (fun i _ => cap i)
  simp [R] at lo hi
  omega
end CyclicLink

open CWBounds Finset
namespace CyclicLink
open Function SmallLeave

abbrev Y := Fin 24
abbrev Word := Finset Y
abbrev Code := Finset Word
variable {C : Code}
lemma pk (hc : IsCode 24 8 6 C) {x y : Word} (hx : x ∈ C) (hy : y ∈ C) (e : x ≠ y) :
    (x ∩ y).card ≤ 2 := by
  have hdist := (hc.2 x hx y hy e).trans (card_union_le _ _)
  have h2 := card_sdiff_add_card_inter x y
  have h3 := card_sdiff_add_card_inter y x
  rw [inter_comm] at h3
  have hx' := hc.1 x hx
  have hy' := hc.1 y hy
  omega
lemma no3 (hc : IsCode 24 8 6 C) {x y : Word} (hx : x ∈ C) (hy : y ∈ C) {i j k : Y}
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (hi : i ∈ x ∩ y) (hj : j ∈ x ∩ y) (hk : k ∈ x ∩ y) : x = y := by
  by_contra e
  have := two_lt_card.mpr ⟨i,hi,j,hj,k,hk,a,b,c⟩
  exact (pk hc hx hy e).not_gt this
end CyclicLink

/- Apply the classification to the link at a saturated point. -/
open CWBounds Finset Function SmallLeave
namespace CyclicLink

def points (z : Y) : Word := univ.erase z
def lines (z : Y) (C : Code) := C.filter (z ∈ ·)
def rest (z : Y) (C : Code) := C.filter (z ∉ ·)
variable {z : Y}
lemma lk {C : Code} (l : lines z C) : l.val ∈ C ∧ z ∈ l.val := mem_filter.mp l.property
lemma extw {C : Code} (x : rest z C) : x.val ∈ C ∧ z ∉ x.val := mem_filter.mp x.property
lemma nz (p : points z) : p.val ≠ z := (mem_erase.mp p.property).1
lemma rowcnt {C : Code} (p : points z) :
    (∑ l : lines z C, if p.val ∈ l.val then 1 else 0) = deg C {z,p.val} := by
  rw [← sum_subtype (lines z C) (fun _ => Iff.rfl) (fun l => if p.val ∈ l then 1 else 0),← card_filter]
  simp [lines,deg,filter_filter,insert_subset_iff]
lemma colcnt {C : Code} (hc : IsCode 24 8 6 C) (l : lines z C) :
    (∑ p : points z, if p.val ∈ l.val then 1 else 0) = 5 := by
  rw [← sum_subtype (points z) (fun _ => Iff.rfl) (fun p => if p ∈ l.val then 1 else 0),← card_filter]
  have h : (points z).filter (· ∈ l.val) = l.val.erase z := by ext;simp [points]
  rw [h,card_erase_of_mem (lk l).2,hc.1 _ (lk l).1]

/-- Already 65 arcs are impossible around a point on 23 blocks. -/
theorem cap22 (C : Code) (hc : IsCode 24 8 6 C) (h : 88 ≤ C.card) : Cap C 1 22 := by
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
  apply impossible f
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
  · intro i
    have hn : i ≠ i+1 := (by decide : ∀ i : R, i ≠ i+1) i
    have cap := size {g i,g (i+1)} (by simp [hg.ne hn])
    refine le_trans ?_ cap
    unfold deg
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro x hx
    obtain ⟨a,b⟩ := (edge_iff _ _).mp (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨(extw x).1,insert_subset ((mem x i).mp a) (singleton_subset_iff.mpr ((mem x _).mp b))⟩
end CyclicLink
