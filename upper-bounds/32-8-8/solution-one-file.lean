import CWBounds
import Mathlib

section
-- Base29

namespace P29
open Finset
abbrev R := Fin 21
abbrev F := Fin 8
abbrev B := Fin 39
abbrev K := ZMod 3

structure Design where
  X : R → Finset B
  Y : F → Finset B
  reg : ∀ i, (X i).card = 7
  exc : ∀ i, (Y i).card = 6
  xx : ∀ i j, i ≠ j → (X i ∩ X j).card = 1
  xy : ∀ i j, (X i ∩ Y j).card = 1
  yy : ∀ i j, i ≠ j → (Y i ∩ Y j).card ≤ 1
  wt : ∀ b, (univ.filter fun i => b ∈ X i).card + (univ.filter fun i => b ∈ Y i).card = 5

namespace Design
variable (D : Design)
def x (b : B) := univ.filter fun i => b ∈ D.X i
def y (b : B) := univ.filter fun i => b ∈ D.Y i
def blocks (j : ℕ) := univ.filter fun b => (D.y b).card = j

def rel : Submodule K (R → K) where
  carrier := {v | ∀ b, ∑ i ∈ D.x b, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv b
    simp only [Pi.add_apply,sum_add_distrib,hu b,hv b,zero_add]
  smul_mem' := by
    intro a v hv b
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hv b,mul_zero]

end Design

def ct (v : R → K) (j : K) := (univ.filter fun i => v i = j).card

def cubicMat (N : F → Finset F) : Matrix F F K :=
  Matrix.of fun i j => if j ∈ N i then 0 else -1

end P29

end

section
-- Code29

namespace P29
open Finset

private abbrev V := Fin 29

private theorem renumber {n : ℕ} (A : Finset V) (e : Fin n ≃ A)
    (T : V → Finset B) (b : B) :
    (univ.filter fun i => b ∈ T (e i)).card = ∑ x ∈ A, if b ∈ T x then 1 else 0 := by
  rw [sum_subtype A (p := fun x => x ∈ A) (fun _ => Iff.rfl), ← e.sum_comp]
  simp

set_option maxHeartbeats 800000 in
private theorem ofPacking (W : B → Finset V) (wt : ∀ b, (W b).card = 5)
    (lin : ∀ a b, a ≠ b → (W a ∩ W b).card ≤ 1) : Nonempty Design := by
  let T := fun x : V => univ.filter fun b => x ∈ W b
  have dual (x y : V) (hne : x ≠ y) : (T x ∩ T y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    simp [T] at ha hb
    exact hne (card_le_one.mp (lin a b hab) _ (mem_inter.mpr ⟨ha.1,hb.1⟩)
      _ (mem_inter.mpr ⟨ha.2,hb.2⟩))
  have tot : ∑ x, (T x).card = 195 := by
    calc
      _ = ∑ x : V, ∑ b : B, if x ∈ W b then 1 else 0 := by simp [T]
      _ = 195 := by rw [sum_comm]; simp [wt,B]
  let s := fun x : V => univ.erase x
  let f := fun x y => (T x ∩ T y).card
  have off (x : V) : ∑ y ∈ s x, f x y = 4 * (T x).card := by
    have full : ∑ y, f x y = (T x).card * 5 := by
      calc
        _ = ∑ y : V, ∑ b ∈ T x, if y ∈ W b then 1 else 0 := by
          apply sum_congr rfl
          intro y _
          have he : T x ∩ T y = (T x).filter fun b => y ∈ W b := by ext; simp [T]
          simp [f,he]
        _ = _ := by rw [sum_comm]; simp [wt]
    have h := sum_erase_add univ (f x) (mem_univ x)
    rw [full, show f x x = (T x).card by simp [f]] at h
    unfold s
    omega
  have bound (x : V) (y) (hy : y ∈ s x) : f x y ≤ 1 :=
    dual x y (mem_erase.mp hy).1.symm
  have size (x : V) : ∑ _ ∈ s x, (1 : ℕ) = 28 := by simp [s,V]
  have cap (x : V) : (T x).card ≤ 7 := by
    have h := sum_le_sum (bound x)
    rw [off,size] at h
    omega
  let p := fun x => (T x).card = 7
  have regular (x y : V) (hx : p x) (hxy : x ≠ y) : f x y = 1 := by
    apply (sum_eq_sum_iff_of_le (bound x)).mp _ y (mem_erase.mpr ⟨hxy.symm,mem_univ _⟩)
    rw [off,size,show (T x).card = 7 from hx]
  let A := univ.filter p
  let E := univ.filter fun x => ¬ p x
  have part : A.card + E.card = 29 := by
    simpa [V,A,E] using card_filter_add_card_filter_not (s := univ) p
  have reg (x) (hx : x ∈ A) : (T x).card = 7 := (mem_filter.mp hx).2
  have exc (x) (hx : x ∈ E) : ¬ p x := (mem_filter.mp hx).2
  have sums : A.card * 7 + ∑ x ∈ E, (T x).card = 195 := by
    have h : ∑ x ∈ A, (T x).card = A.card * 7 := by rw [sum_congr rfl reg]; simp
    rw [← h]
    exact (sum_filter_add_sum_filter_not univ p _).trans tot
  have small (x) (hx : x ∈ E) : (T x).card ≤ 6 := by
    have h : (T x).card ≠ 7 := exc x hx
    have := cap x
    omega
  have many : 21 ≤ A.card := by
    have h := sum_le_sum small
    rw [sum_const,smul_eq_mul] at h
    omega
  -- Every exceptional point meets all regular points, hence has degree at least six.
  have six (x) (hx : x ∈ E) : (T x).card = 6 := by
    have ne (y) (hy : y ∈ A) : y ≠ x := fun h => exc x hx (h ▸ reg y hy)
    have sub : A ⊆ s x := fun y hy => mem_erase.mpr ⟨ne y hy,mem_univ _⟩
    have h := sum_le_sum_of_subset (f := f x) sub
    have hr (y) (hy : y ∈ A) : f x y = 1 := by
      rw [show f x y = f y x by simp [f,inter_comm]]
      exact regular y x (reg y hy) (ne y hy)
    rw [off,sum_congr rfl hr,sum_const,smul_eq_mul] at h
    have := small x hx
    omega
  rw [sum_congr rfl six,sum_const,smul_eq_mul] at sums
  let a : R ≃ A := (Fintype.equivFinOfCardEq (by simpa using (show A.card = 21 by omega))).symm
  let e : F ≃ E := (Fintype.equivFinOfCardEq (by simpa using (show E.card = 8 by omega))).symm
  refine ⟨⟨fun i => T (a i), fun i => T (e i), fun i => reg _ (a i).property,
    fun i => six _ (e i).property, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i j hij => regular _ _ (reg _ (a i).property)
      (fun h => hij (a.injective (Subtype.ext h)))
  · intro i j
    apply regular _ _ (reg _ (a i).property)
    intro he
    have h := reg _ (a i).property
    rw [he,six _ (e j).property] at h
    exact (by decide : (6 : ℕ) ≠ 7) h
  · exact fun i j hij => dual _ _ (fun h => hij (e.injective (Subtype.ext h)))
  · intro b
    rw [renumber A a T b,renumber E e T b]
    refine (sum_filter_add_sum_filter_not univ p _).trans ?_
    simp [T,wt]

theorem designOfCode (C : Finset (Finset (Fin 29))) (hc : CWBounds.IsCode 29 8 5 C)
    (hs : 38 < C.card) : Nonempty Design := by
  obtain ⟨D, hd, he⟩ := exists_subset_card_eq (show 39 ≤ C.card from hs)
  let e : B ≃ D := (Fintype.equivFinOfCardEq (by simpa using he)).symm
  let W := fun i => (e i).val
  have hm i : W i ∈ C := hd (e i).property
  have hr i := hc.1 _ (hm i)
  apply ofPacking W hr
  intro a b hab
  have hne : W a ≠ W b := fun h => hab (e.injective (Subtype.ext h))
  have ht := (hc.2 _ (hm a) _ (hm b) hne).trans (card_union_le _ _)
  have h1 := card_sdiff_add_card_inter (W a) (W b)
  have h2 := card_sdiff_add_card_inter (W b) (W a)
  rw [inter_comm] at h2
  rw [hr] at h1 h2
  omega
end P29

end

section
-- Cubic29

namespace P29
namespace Cube
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

-- Column for a ternary digit's equality to d in a length 3^n truth table.
def dig (i d : ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => let x := dig i d n
         let lane := fun t => if i = n then (if d = t then 2^(3^n)-1 else 0) else x
         lane 0 + 2^(3^n) * (lane 1 + 2^(3^n) * lane 2)

def digit (i d : ℕ) := dig i d 8

def cond (i j k : ℕ) :=
  (digit i 0 &&& ((digit j 0 &&& digit k 0) ||| (digit j 1 &&& digit k 2) ||| (digit j 2 &&& digit k 1))) |||
  (digit i 1 &&& ((digit j 0 &&& digit k 2) ||| (digit j 1 &&& digit k 1) ||| (digit j 2 &&& digit k 0))) |||
  (digit i 2 &&& ((digit j 0 &&& digit k 1) ||| (digit j 1 &&& digit k 0) ||| (digit j 2 &&& digit k 2)))

def row (i j k : ℕ) := 2^i ||| 2^j ||| 2^k

def triples := (List.range 8).flatMap fun i => (List.range i).flatMap fun j =>
  (List.range j).map fun k => (row i j k, cond i j k)

def opts (i p : ℕ) := triples.filter fun z => !(z.1.testBit i) && (z.1 >>> i == p)

-- Rows (in increasing order) already chosen for indices i+1,...,7.
def column (i : ℕ) : List ℕ → ℕ
| [] => 0
| x :: xs => (if x.testBit i then 1 else 0) + 2 * column i xs

def small (m : ℕ) := (List.range 8).any fun i => (m &&& digit i 0) == 1

def test : ℕ → List ℕ → ℕ → Bool
| 0, _, m => small m
| n+1, xs, m => (opts n (2 * column n xs)).all fun z => test n (z.1 :: xs) (m &&& z.2)

theorem checked : test 7 [row 2 1 0] (digit 7 0 &&& cond 2 1 0) = true := by decide +kernel

def atN (v : F → K) (n : ℕ) := v ⟨n % 8, Nat.mod_lt _ (by decide)⟩
@[simp] theorem at_val (v : F → K) (i : F) : atN v i.val = v i := by simp [atN,Nat.mod_eq_of_lt i.isLt]

def encode (v : F → K) : ℕ → ℕ
| 0 => 0
| n+1 => 3^n * (atN v n).val + encode v n

theorem enc_lt (v : F → K) (n : ℕ) : encode v n < 3^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,pow_succ]
    have hv : (atN v n).val < 3 := ZMod.val_lt _
    exact lt_of_lt_of_le (Nat.add_lt_add_left ih _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv)

theorem packed_lt (x y z m : ℕ) (hx : x < 2^m) (hy : y < 2^m) (hz : z < 2^m) :
    x + 2^m*(y+2^m*z) < 2^(m*3) := by
  rw [show m * 3 = m + (m + m) by omega, pow_add,pow_add]
  have t : y+2^m*z < 2^m*2^m := by
    rw [add_comm]; exact lt_of_lt_of_le (Nat.add_lt_add_left hy _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hz)
  rw [add_comm]; exact lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ t)

theorem packed_bit (u : ℕ → ℕ) (m j t : ℕ) (hu : ∀ a, u a < 2^m) (hj : j < m) (ht : t < 3) :
    (u 0 + 2^m*(u 1+2^m*u 2)).testBit (m*t+j) = (u t).testBit j := by
  rw [add_comm,add_comm (u 1),Nat.testBit_two_pow_mul_add _ (hu _)]
  interval_cases t
  · simp [hj]
  · rw [ite_eq_right (by omega), Nat.testBit_two_pow_mul_add _ (hu _),ite_eq_left (by omega), show m*1+j-m=j by omega]
  · rw [ite_eq_right (by omega), Nat.testBit_two_pow_mul_add _ (hu _),ite_eq_right (by omega), show m*2+j-m-m=j by omega]

theorem dig_lt (i d n : ℕ) : dig i d n < 2^(3^n) := by
  induction n with
  | zero => simp [dig]
  | succ n ih =>
    rw [dig,pow_succ]
    apply packed_lt <;> dsimp <;> split_ifs <;> first | assumption | exact Nat.sub_one_lt (by positivity) | positivity

theorem dig_bit (v : F → K) (i d n : ℕ) (hi : i < n) :
    (dig i d n).testBit (encode v n) = true ↔ (atN v i).val = d := by
  induction n with
  | zero => omega
  | succ n ih =>
    let lane := fun t => if i = n then (if d = t then 2^(3^n)-1 else 0) else dig i d n
    have hl (t) : lane t < 2^(3^n) := by
      dsimp [lane]; split_ifs <;> first | exact dig_lt _ _ _ | exact Nat.sub_one_lt (by positivity) | positivity
    rw [encode,dig]
    rw [packed_bit lane _ _ _ hl (enc_lt _ _) (ZMod.val_lt _)]
    by_cases h : i = n
    · subst i; dsimp [lane]; split_ifs with h <;> simp_all only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq,enc_lt,Nat.zero_testBit,Bool.false_eq_true] <;> grind
    · simp [lane,h,ih (by omega)]

theorem d_bit (v : F → K) (i : F) (d : ℕ) :
    (digit i.val d).testBit (encode v 8) = true ↔ (v i).val = d := by
  rw [digit,dig_bit _ _ _ _ i.isLt,at_val]

theorem zero_enc {v : F → K} (h : encode v 8 = 0) : v = 0 := by
  ext i; apply (ZMod.val_injective 3)
  change (v i).val = 0
  rw [← d_bit]; have : encode 0 8 = 0 := by decide +kernel
  rw [h,← this,d_bit]; rfl

theorem cond_bit {v : F → K} {i j k : F} (h : v i + v j + v k = 0) :
    (cond i.val j.val k.val).testBit (encode v 8) = true := by
  simp only [cond,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,d_bit]
  revert h
  generalize v i = a, v j = b, v k = c
  revert a b c; decide +kernel

theorem row_bit (a b c : F) (t : ℕ) :
    (row a.val b.val c.val).testBit t = true ↔ ∃ j ∈ ({a,b,c} : Finset F), j.val = t := by
  simp only [row,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  simp; grind

theorem sorted (s : Finset F) (h : s.card = 3) :
    ∃ a b c : F, c.val < b.val ∧ b.val < a.val ∧ s = {a,b,c} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne ab with h|h <;> rcases lt_or_gt_of_ne ac with g|g <;> rcases lt_or_gt_of_ne bc with k|k
  all_goals first | (refine ⟨a,b,c, by omega, by omega,rfl⟩) | (refine ⟨a,c,b,by omega,by omega,?_⟩) |
    (refine ⟨b,a,c,by omega,by omega,?_⟩) | (refine ⟨b,c,a,by omega,by omega,?_⟩) |
    (refine ⟨c,a,b,by omega,by omega,?_⟩) | (refine ⟨c,b,a,by omega,by omega,?_⟩)
  all_goals ext; simp; tauto

def good (N : F → Finset F) (v : F → K) := v 7 = 0 ∧ ∀ i, ∑ j ∈ N i, v j = 0

def prev (N : F → Finset F) (n : ℕ) (xs : List ℕ) := ∀ i : F, ∀ t : ℕ,
    (column i.val xs).testBit t = true ↔ ∃ j : F, j.val = n+t ∧ i ∈ N j

theorem put {N : F → Finset F} {n : ℕ} {xs : List ℕ} (hn : n < 8)
    (h : prev N (n+1) xs) (r : ℕ)
    (hr : ∀ t, r.testBit t = true ↔ ∃ i ∈ N ⟨n, hn⟩, i.val = t) : prev N n (r :: xs) := by
  intro i t
  cases t with
  | zero =>
    have b : r.testBit i.val = true ↔ i ∈ N ⟨n, hn⟩ := by simp [hr, Fin.val_inj]
    rw [column]; split <;> simp [Nat.testBit_zero] <;> grind [Fin.ext]
  | succ t =>
    rw [column,Nat.testBit_succ,show ((if r.testBit i.val then 1 else 0)+2*column i.val xs)/2=column i.val xs by split <;> omega,h]
    rw [show n+t.succ=n+1+t by omega]

theorem choose {N : F → Finset F} {n : ℕ} {xs : List ℕ} (hn : n < 8)
    (h : prev N (n+1) xs) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (r : ℕ) (hr : ∀ t, r.testBit t = true ↔ ∃ i ∈ N ⟨n, hn⟩, i.val = t) :
    r >>> n = 2 * column n xs := by
  apply Nat.eq_of_testBit_eq
  intro t; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_shiftRight,hr]
  cases t with
  | zero => simp [Nat.testBit_zero]; grind [Fin.ext]
  | succ t =>
    rw [Nat.testBit_succ,show 2*column n xs/2=column n xs by omega,show n+t.succ=n+1+t by omega]
    rw [show column n xs = column (⟨n, hn⟩ : F).val xs from rfl, h ⟨n,hn⟩]
    exact exists_congr fun j => by rw [sym j,and_comm]


theorem valid (N : F → Finset F) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) (n : ℕ) (hn : n ≤ 8) (xs : List ℕ) (m : ℕ)
    (hp : prev N n xs) (hm : ∀ v, good N v → m.testBit (encode v 8) = true) (hc : test n xs m = true) :
    ∃ i : F, ∀ v, good N v → v i = 0 → v = 0 := by
  induction n generalizing xs m with
  | zero =>
    rw [test,small,List.any_eq_true] at hc
    obtain ⟨i,hi,h⟩ := hc
    refine ⟨⟨i, List.mem_range.mp hi⟩, ?_⟩
    intro v hv vi
    have hd := (d_bit v ⟨i, List.mem_range.mp hi⟩ 0).mpr (by simp [vi])
    have hh : (m &&& digit i 0).testBit (encode v 8) = true := by
      rw [Nat.testBit_and, hm v hv]; exact hd
    rw [beq_iff_eq.mp h,show (1:ℕ) = 2^0 from rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hh
    apply zero_enc; omega
  | succ n ih =>
    let i : F := ⟨n,hn⟩
    obtain ⟨a,b,c,cb,ba,eq⟩ := sorted _ (deg i)
    let r := row a.val b.val c.val
    have hr : ∀ t, r.testBit t = true ↔ ∃ j ∈ N i, j.val = t := by intro t; rw [eq]; exact row_bit a b c t
    have hx : (r,cond a.val b.val c.val) ∈ opts n (2 * column n xs) := by
      rw [opts,List.mem_filter]
      constructor
      · refine List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt, List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr ba, List.mem_map.mpr ⟨c.val,List.mem_range.mpr cb,rfl⟩⟩⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
        refine ⟨?_, choose hn hp ir sym r hr⟩
        have : r.testBit n ≠ true := by
          rw [ne_eq,hr]; rintro ⟨j,hj,h⟩; have : j = i := Fin.ext h
          exact ir i (this ▸ hj)
        exact Bool.eq_false_iff.mpr this
    rw [test,List.all_eq_true] at hc
    refine ih (by omega) _ _ (put hn hp r hr) ?_ (hc _ hx)
    intro v hv
    rw [Nat.testBit_and, Bool.and_eq_true]; refine ⟨hm v hv, cond_bit ?_⟩
    have h := hv.2 i
    rw [eq] at h
    have ab : a ≠ b := by intro he; subst_vars; omega
    have ac : a ≠ c := by intro he; subst_vars; omega
    have bc : b ≠ c := by intro he; subst_vars; omega
    simpa [ab,ac,bc,add_assoc] using h

theorem canon (N : F → Finset F) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) (h7 : N 7 = {2,1,0}) :
    ∃ i : F, ∀ v, good N v → v i = 0 → v = 0 := by
  refine valid N ir sym deg 7 (by decide) _ _ ?_ ?_ checked
  · apply put (n:=7) (xs:=[]) (by decide)
    · intro i t; simp [column]; omega
    · intro t; rw [show (⟨7,_⟩ : F) = 7 by rfl,h7]; exact row_bit 2 1 0 t
  · intro v hv
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨(d_bit v 7 0).mpr (by simp [hv.1]), cond_bit (i:=2) (j:=1) (k:=0) ?_⟩
    have h := hv.2 7; rw [h7] at h
    rw [sum_insert (by decide),sum_insert (by decide),sum_singleton,← add_assoc] at h
    exact h


theorem perm (s : Finset F) (h : 7 ∉ s) (d : s.card = 3) :
    ∃ p : Equiv.Perm F, p 7 = 7 ∧ ({2,1,0} : Finset F).image p = s := by
  let t : Finset F := {2,1,0}
  have ht : t.card = 3 := by decide
  let f := equivOfCardEq (ht.trans d.symm)
  let g : {i // i ∉ t} ≃ {i // i ∉ s} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]; simp [ht,d])
  let e := (Equiv.sumCompl (· ∈ t)).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl (· ∈ s)))
  have he (i) (hi : i ∈ t) : e i ∈ s := by
    simp only [e,Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,Equiv.sumCongr_apply,Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact (f ⟨i,hi⟩).property
  let p := (Equiv.swap 7 (e.symm 7)).trans e
  refine ⟨p, by simp [p], eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h1 : i ≠ 7 := by intro hi7; subst i; exact (show 7 ∉ t by decide) hi
    have h2 : i ≠ e.symm 7 := by
      intro eq; have := he i hi; rw [eq,e.apply_symm_apply] at this; contradiction
    rw [show p i = e i by simp [p,Equiv.swap_apply_of_ne_of_ne h1 h2]]
    exact he i hi
  · rw [card_image_of_injective _ p.injective,d]; decide

theorem unique (N : F → Finset F) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) : ∃ i : F, ∀ v, good N v → v i = 0 → v = 0 := by
  obtain ⟨p,p7,hp⟩ := perm (N 7) (ir 7) (deg 7)
  let L := fun i => (N (p i)).image p.symm
  have mem (i j) : j ∈ L i ↔ p j ∈ N (p i) := by
    simp only [L,mem_image,Equiv.symm_apply_eq]; simp
  have irr (i) : i ∉ L i := by rw [mem]; exact ir _
  have sy (i j) : i ∈ L j ↔ j ∈ L i := by rw [mem,mem,sym]
  have de (i) : (L i).card = 3 := by rw [show L i = _ from rfl,card_image_of_injective _ p.symm.injective,deg]
  have h7 : L 7 = {2,1,0} := by ext; rw [mem,p7,← hp]; simp [mem_image,p.injective.eq_iff]
  obtain ⟨i,hi⟩ := canon L irr sy de h7
  refine ⟨p i, fun v hv h => ?_⟩
  have vg : good L (fun j => v (p j)) := by
    refine ⟨by simp [p7,hv.1],fun j => ?_⟩
    simp only [L,sum_image p.symm.injective.injOn, Equiv.apply_symm_apply,hv.2]
  funext j; simpa using congrFun (hi _ vg h) (p.symm j)

theorem kernel (N : F → Finset F) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) (v : F → K) (hv : (cubicMat N).mulVecLin v = 0) :
    (∑ i, v i) = 0 ∧ ∀ i, ∑ j ∈ N i, v j = 0 := by
  have he (i) : ∑ j ∈ N i, v j = ∑ j, v j := by
    have h := congrFun hv i
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,cubicMat,Matrix.of_apply,Pi.zero_apply] at h
    have t (j) : (if j ∈ N i then (0:K) else -1) * v j = (if j ∈ N i then v j else 0) - v j := by split <;> simp
    simp_rw [t] at h
    rw [sum_sub_distrib,sum_ite_mem,univ_inter] at h
    exact sub_eq_zero.mp h
  have hsum : (8 : K) * (∑ i, v i) = 0 := calc
    _ = ∑ i, ∑ j ∈ N i, v j := by simp [he,F]
    _ = ∑ i, ∑ j, if j ∈ N i then v j else 0 := by simp [sum_ite_mem]
    _ = ∑ j, ∑ i, if i ∈ N j then v j else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => if_congr (sym j i) rfl rfl
    _ = 0 := by simp [sum_ite_mem,deg,show (3 : K) = 0 by decide]
  have h := (mul_eq_zero.mp hsum).resolve_left (by decide)
  exact ⟨h,fun i => (he i).trans h⟩

end Cube

open Finset in
theorem cubic (N : F → Finset F) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) : 7 ≤ (cubicMat N).rank := by
  obtain ⟨i,hi⟩ := Cube.unique N ir sym deg
  let A := (cubicMat N).mulVecLin
  let f : A.ker →ₗ[K] K := {
    toFun := fun v => v.val i - v.val 7
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v h
    obtain ⟨hs,hv⟩ := Cube.kernel N sym deg v.val v.property
    have ht : Cube.good N (fun j => v.val j - v.val 7) := by
      refine ⟨sub_self _, fun j => ?_⟩
      simp [sum_sub_distrib, hv,deg,show (3:K) = 0 by decide]
    have eq (j) : v.val j = v.val 7 := sub_eq_zero.mp (congrFun (hi _ ht h) j)
    have hc : (8:K) * v.val 7 = 0 := by
      calc
        _ = ∑ _j : F, v.val 7 := by simp [F]
        _ = ∑ j, v.val j := sum_congr rfl fun j _ => (eq j).symm
        _ = 0 := hs
    have hz := (mul_eq_zero.mp hc).resolve_left (by decide)
    exact Subtype.ext (funext fun j => (eq j).trans hz)
  have hl := LinearMap.finrank_le_finrank_of_injective hinj
  have ha := LinearMap.finrank_range_add_finrank_ker A
  rw [Module.finrank_self] at hl
  rw [Module.finrank_pi,Fintype.card_fin] at ha
  change 7 ≤ Module.finrank K A.range
  omega

#print axioms cubic

end P29
end

section
-- Relation29

namespace P29
open Finset
namespace Design
open Matrix Module
open scoped Classical

private lemma restrictRank {ι : Type} [Fintype ι] (f : (B → K) →ₗ[K] (ι → K))
    (S : Submodule K (B → K)) :
    finrank K (S.map f) + finrank K ↥(S ⊓ f.ker) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp S.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.equivMapOfInjective S.subtype S.subtype_injective _).finrank_eq,
    Submodule.map_comap_subtype] at h
  exact h

-- The exceptional differences give rank at least seven on ker X, while
-- the regular rows in ker X are annihilated by all these differences.
private lemma rankBound (X : Matrix R B K) (T : Matrix F B K)
    (xx : (X * Xᵀ).rank ≤ 1) (tx : T * Xᵀ = 0) (xt : X * Tᵀ = 0)
    (tt : 7 ≤ (T * Tᵀ).rank) : 5 ≤ finrank K Xᵀ.mulVecLin.ker := by
  have h1 := restrictRank X.mulVecLin Xᵀ.mulVecLin.range
  have h2 := restrictRank T.mulVecLin X.mulVecLin.ker
  have h3 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have h4 := LinearMap.finrank_range_add_finrank_ker Xᵀ.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at h3 h4
  have h5 := Matrix.rank_transpose X
  have h6 : Tᵀ.mulVecLin.range ≤ X.mulVecLin.ker := by
    rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, xt]; simp
  have h7 : Xᵀ.mulVecLin.range ≤ T.mulVecLin.ker := by
    rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, tx]; simp
  have h8 := Submodule.finrank_mono (Submodule.map_mono (f := T.mulVecLin) h6)
  have h9 : Xᵀ.mulVecLin.range ⊓ X.mulVecLin.ker ≤ X.mulVecLin.ker ⊓ T.mulVecLin.ker :=
    le_inf inf_le_right (inf_le_left.trans h7)
  have h10 := Submodule.finrank_mono h9
  unfold Matrix.rank at xx tt h5
  rw [mulVecLin_mul, LinearMap.range_comp] at xx tt
  omega

variable (D : Design)
private def neighbors (i : F) := univ.filter fun j => i ≠ j ∧ (D.Y i ∩ D.Y j).card = 1

private lemma countInter {ι : Type} [Fintype ι] (Z : ι → Finset B) (S : Finset B) :
    ∑ j, (Z j ∩ S).card = ∑ b ∈ S, (univ.filter fun j => b ∈ Z j).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  congr 1
  ext b; simp [and_comm]

private lemma degThree (i : F) : (D.neighbors i).card = 3 := by
  have h := sum_congr (s₁ := D.Y i) rfl (fun b _ => D.wt b)
  rw [sum_add_distrib, ← countInter, ← countInter, sum_const, smul_eq_mul, D.exc] at h
  have hx : ∑ j, (D.X j ∩ D.Y i).card = 21 := by simp [D.xy, R]
  have hy : ∑ j, (D.Y j ∩ D.Y i).card = 6 + (D.neighbors i).card := by
    have he (j : F) : (D.Y j ∩ D.Y i).card =
        (if j = i then 6 else 0) + (if j ∈ D.neighbors i then 1 else 0) := by
      by_cases hji : j = i
      · subst j; simp [neighbors, D.exc]
      have hh := D.yy i j (Ne.symm hji)
      simp only [inter_comm (D.Y j), ite_eq_right hji, neighbors, mem_filter, mem_univ, true_and,
        Ne, Ne.symm hji, not_false_eq_true, zero_add]
      split <;> omega
    simp_rw [he, sum_add_distrib]
    simp
  omega

private def row (S : Finset B) (b : B) : K := if b ∈ S then 1 else 0
private def regMat : Matrix R B K := Matrix.of fun i => row (D.X i)
private def diffMat : Matrix F B K := Matrix.of fun i => row (D.Y i) - row (D.X 0)

private lemma dotRow (S T : Finset B) : row S ⬝ᵥ row T = ((S ∩ T).card : K) := by
  unfold dotProduct
  rw [← sum_boole (fun b => b ∈ S ∩ T) univ |>.trans (by simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] :
    ((univ.filter fun b => b ∈ S ∩ T).card : K) = ((S ∩ T).card : K))]
  apply sum_congr rfl
  intro b _
  by_cases hs : b ∈ S <;> simp [row, hs]

private lemma dotXX (i j : R) : row (D.X i) ⬝ᵥ row (D.X j) = 1 := by
  rw [dotRow]
  by_cases hij : i = j
  · subst j; rw [inter_self, D.reg]; decide
  rw [D.xx i j hij, Nat.cast_one]

private lemma dotXY (i : R) (j : F) : row (D.X i) ⬝ᵥ row (D.Y j) = 1 := by
  rw [dotRow, D.xy, Nat.cast_one]

private lemma dotYX (i : F) (j : R) : row (D.Y i) ⬝ᵥ row (D.X j) = 1 := by
  rw [dotProduct_comm, D.dotXY]

private lemma dotYY (i j : F) : row (D.Y i) ⬝ᵥ row (D.Y j) - 1 = cubicMat D.neighbors i j := by
  rw [dotRow, cubicMat, of_apply]
  simp only [neighbors, mem_filter, mem_univ, true_and]
  by_cases hij : i = j
  · subst j; rw [inter_self, D.exc, ite_eq_right (by simp)]; decide
  have h := D.yy i j hij
  rcases Nat.eq_zero_or_pos (D.Y i ∩ D.Y j).card with he|he
  · simp [he]
  · have he' : (D.Y i ∩ D.Y j).card = 1 := by omega
    simp [he', hij]

private lemma dimRel : 5 ≤ finrank K D.rel := by
  have hk : D.rel = D.regMatᵀ.mulVecLin.ker := by
    ext v
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ b, ∑ i ∈ D.x b, v i = 0) ↔ ∀ b, ∑ i, row (D.X i) b * v i = 0
    simp [x, row, sum_filter, ite_mul]
  rw [hk]
  apply rankBound D.regMat D.diffMat
  · have h : D.regMat * D.regMatᵀ = vecMulVec (fun _ => 1) (fun _ => 1) := by
      ext i j
      change row (D.X i) ⬝ᵥ row (D.X j) = 1 * 1
      rw [D.dotXX, one_mul]
    rw [h]; apply rank_vecMulVec_le
  · ext i j
    change (row (D.Y i) - row (D.X 0)) ⬝ᵥ row (D.X j) = 0
    rw [sub_dotProduct, D.dotXX, D.dotYX, sub_self]
  · ext i j
    change row (D.X i) ⬝ᵥ (row (D.Y j) - row (D.X 0)) = 0
    rw [dotProduct_sub, D.dotXX, D.dotXY, sub_self]
  · have h : D.diffMat * D.diffMatᵀ = cubicMat D.neighbors := by
      ext i j
      change (row (D.Y i) - row (D.X 0)) ⬝ᵥ (row (D.Y j) - row (D.X 0)) = _
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, D.dotXX, D.dotXY, D.dotYX,
          sub_self, sub_zero, D.dotYY]
    rw [h]
    refine cubic _ ?_ ?_ D.degThree
    · simp [neighbors]
    · intro i j; simp [neighbors, inter_comm (D.Y j), ne_comm]

theorem relBig : 243 ≤ Fintype.card D.rel := by
  rw [Module.card_eq_pow_finrank (K := K), ZMod.card]
  exact (by decide : 243 ≤ 3 ^ 5).trans (Nat.pow_le_pow_right (by decide) D.dimRel)
end Design
end P29

end

section
-- Block29

namespace P29.Design
open Finset
variable (D : Design)

def hit (S : Finset R) (b : B) := (D.x b ∩ S).card

theorem hit_sum (S : Finset R) : ∑ b, D.hit S b = 7*S.card := by
  have h b : D.hit S b = ∑ i ∈ S, if b ∈ D.X i then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    unfold hit
    congr 1
    ext i; simp [x,and_comm]
  simp_rw [h]
  rw [sum_comm]
  simp [D.reg,mul_comm]

theorem hit_dot (S T : Finset R) : ∑ b, D.hit S b * D.hit T b = S.card*T.card + 6*(S ∩ T).card := by
  have h U b : D.hit U b = ∑ i ∈ U, if b ∈ D.X i then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    unfold hit
    congr 1
    ext i; simp [x,and_comm]
  simp_rw [h, sum_mul,mul_sum]
  rw [sum_comm]
  have h1 i j : (∑ b, (if b ∈ D.X i then 1 else 0 : ℕ)*(if b ∈ D.X j then 1 else 0)) = 1 + if i=j then 6 else 0 := by
    have hh b : (if b ∈ D.X i then 1 else 0 : ℕ)*(if b ∈ D.X j then 1 else 0) = if b ∈ D.X i ∩ D.X j then 1 else 0 := by by_cases h : b ∈ D.X i <;> simp [h]
    simp_rw [hh]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,smul_eq_mul,mul_one]
    by_cases e : i = j
    · simp [e,D.reg]
    · simp [D.xx _ _ e,e]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  simp_rw [h1,sum_add_distrib]
  have h2 i : (∑ j ∈ T, if i=j then 6 else 0 : ℕ) = if i ∈ T then 6 else 0 := by simp
  simp_rw [h2]
  have e : S.filter (· ∈ T) = S ∩ T := by ext; simp
  rw [← sum_filter,e]; simp [mul_comm]

lemma hit_all (b : B) : D.hit univ b = 5 - (D.y b).card := by
  have h : (D.x b).card + (D.y b).card = 5 := D.wt b
  simp only [hit,inter_univ]; omega

lemma block_stats : (D.blocks 0).card ≤ 3 ∧ 3 ≤ (D.blocks 2).card := by
  let t b := D.hit univ b
  have hm : ∑ b, t b = 147 := by simp [t, D.hit_sum, R]
  have hn : ∑ b, t b*t b = 567 := by rw [D.hit_dot]; simp [R]
  have hh : ∑ b : B, 1 = 39 := by simp [B]
  have h b : (D.y b).card ≤ 5 := by
    have : (D.x b).card + (D.y b).card = 5 := D.wt b
    omega
  have e : ∀ m : Fin 6, let u := 5-m.val; (if m.val=0 then 2 else 0)+7*u ≤ u*u+12 ∧ 6*u ≤ (if m.val=2 then 1 else 0) + u*u+8 := by decide
  have he b := e ⟨_,Nat.lt_succ_of_le (h b)⟩
  change ∀ b, (if (D.y b).card=0 then 2 else 0)+7*(5-(D.y b).card) ≤ _ ∧ _ at he
  simp only [← D.hit_all] at he
  have ha := sum_le_sum (s := (univ : Finset B)) (fun i _ => (he i).1)
  have hb := sum_le_sum (s := (univ : Finset B)) (fun i _ => (he i).2)
  simp only [t] at hm hn
  simp only [sum_add_distrib, ← mul_sum,hm,hn,← sum_filter,sum_const,smul_eq_mul, card_univ,Fintype.card_fin,B] at ha hb
  unfold blocks B
  omega
end P29.Design

end

section
-- Class29

namespace P29
open Finset

def Valid (p q : ℕ) :=
  (p=0 ∧ q=0) ∨ (p=6 ∧ q=6) ∨ (p=9 ∧ q=6) ∨ (p=6 ∧ q=9) ∨ (p=9 ∧ q=9) ∨
  (p=12 ∧ q=9) ∨ (p=9 ∧ q=12) ∨ (p=15 ∧ q=0) ∨ (p=0 ∧ q=15)

set_option maxHeartbeats 4000000 in
lemma check_valid (p q a b c k h j : ℕ) (s : p+q ≤ 21) (u : h+j ≤ 3)
    (e : a+b+c+k+h+j ≤ 39)
    (e1 : a+3*b+2*k+4*h+j = 7*p)
    (e2 : a+3*c+2*k+h+4*j = 7*q)
    (e3 : a+9*b+4*k+16*h+j = p*p+6*p)
    (e4 : a+9*c+4*k+h+16*j = q*q+6*q)
    (e5 : a+4*k+4*h+4*j = p*q) : Valid p q := by
  have hr : p%3 = q%3 := by omega
  have hv : p*p + q*q + 18*((p/3)*(q/3)) = 2*(p*q) + 9*((p/3)*(p/3)+(q/3)*(q/3)) := by
    have he : p + 3*(q/3) = q + 3*(p/3) := by omega
    have hf := congrArg (fun t : ℕ => t*t) he
    nlinarith [congrArg (fun t : ℕ => t * (p+q)) he, congrArg (fun t : ℕ => t * (3*(p/3)+3*(q/3))) he,
      congrArg (fun t : ℕ => t * p) he, congrArg (fun t : ℕ => t * q) he,
      congrArg (fun t : ℕ => t * (p/3)) he, congrArg (fun t : ℕ => t * (q/3)) he]
  have hq : q%3 = 0 := by omega
  clear hv hr
  obtain ⟨m,rfl⟩ : ∃ m, p=3*m := ⟨p/3, by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, q=3*n := ⟨q/3, by omega⟩
  have hm : m ≤ 7 := by omega
  have hn : n ≤ 7 := by omega
  unfold Valid
  interval_cases m <;> interval_cases n <;> omega
end P29
namespace P29
open Finset

def color (v : R → K) (j : K) : Finset R := univ.filter (fun i => v i = j)
@[simp] lemma mem_color {v : R → K} {j : K} {i} : i ∈ color v j ↔ v i = j := by simp [color]

lemma label_sum (v : R → K) (S : Finset R) (f : K → ℕ) :
    (∑ i ∈ S, f (v i)) = (S ∩ color v 0).card * f 0 + (S ∩ color v 1).card * f 1 + (S ∩ color v 2).card * f 2 := by
  have m (j : K) : (S ∩ color v j).card * f j = ∑ i ∈ S, if v i = j then f j else 0 := by
    rw [← sum_filter, sum_const,smul_eq_mul, show S.filter (fun i => v i = j) = S ∩ color v j by ext; simp]
  simp_rw [m,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ a : K, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases h (v i) with e|e|e <;> rw [e] <;> simp [show (0:K)≠2 by decide,show (1:K)≠2 by decide,show (2:K)≠0 by decide,show (2:K)≠1 by decide]

lemma ct_sum (v : R → K) : ct v 0 + ct v 1 + ct v 2 = 21 := by
  have h := label_sum v univ (fun _ => 1)
  simp only [univ_inter,mul_one,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,R] at h
  exact h.symm

lemma label_sum_mod (v : R → K) (S : Finset R) :
    (∑ i ∈ S, v i) = ((S ∩ color v 1).card : K) + 2*((S ∩ color v 2).card : K) := by
  have m (j : K) : ((S ∩ color v j).card : K) * j = ∑ i ∈ S, if v i = j then j else 0 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul, show S.filter (fun i => v i = j) = S ∩ color v j by ext; simp]
  rw [mul_comm (2 : K),m 2, ← mul_one ((S ∩ color v 1).card : K), m 1, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => (show ∀ a : K, a = (if a = 1 then 1 else 0)+(if a = 2 then 2 else 0) by decide) (v i))

namespace Design
variable (D : Design)
def unit2 (a b p q : ℕ) : ℕ := if (p,q) = (a,b) then 1 else 0

lemma pattern (p q m : ℕ) (h : p+q+m ≤ 5) (e : (p : K)+2*(q : K)=0) :
    let a := unit2 1 1 p q
    let b := unit2 3 0 p q
    let c := unit2 0 3 p q
    let k := unit2 2 2 p q
    let u := unit2 4 1 p q
    let j := unit2 1 4 p q
    a+b+c+k+u+j ≤ 1 ∧ u+j ≤ (if m=0 then 1 else 0) ∧
    a+3*b+2*k+4*u+j = p ∧ a+3*c+2*k+u+4*j = q ∧
    a+9*b+4*k+16*u+j = p*p ∧ a+9*c+4*k+u+16*j = q*q ∧ a+4*k+4*u+4*j = p*q := by
  have h1 : p≤5 := by omega
  have h2 : q≤5 := by omega
  interval_cases p <;> interval_cases q <;> first | (exfalso; clear h h1 h2; revert e; decide) | (simp [unit2]; split <;> omega) | (simp [unit2] <;> omega)
end Design
end P29

end

section
-- Valid29

namespace P29.Design
open Finset
variable (D : Design)
set_option maxHeartbeats 1000000 in
lemma valid (v : R → K) (hv : v ∈ D.rel) : Valid (ct v 1) (ct v 2) := by
  let S := color v 1
  let T := color v 2
  let p := D.hit S
  let q := D.hit T
  let m b := (D.y b).card
  have he : S ∩ T = ∅ := by
    ext i
    simp only [S,T,mem_inter,mem_color,notMem_empty,iff_false]
    intro ⟨e,f⟩
    exact (by decide : (1:K) ≠ 2) (e.symm.trans f)
  have hh b : p b + q b + m b ≤ 5 := by
    have h := label_sum v (D.x b) (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at h
    have hh : (D.x b).card + (D.y b).card = 5 := D.wt b
    unfold p q hit S T m; omega
  have hr b : (p b : K) + 2*(q b : K) = 0 := by
    unfold p q hit S T
    rw [← label_sum_mod v (D.x b)]; exact hv b
  have h b := pattern (p b) (q b) (m b) (hh b) (hr b)
  have s0 := sum_le_sum (s := (univ : Finset B)) (fun b _ => (h b).1)
  have s1 := sum_le_sum (s := (univ : Finset B)) (fun b _ => (h b).2.1)
  have s2 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.1)
  have s3 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.2.1)
  have s4 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.2.2.1)
  have s5 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.2.2.2.1)
  have s6 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.2.2.2.2)
  simp only [sum_add_distrib,← mul_sum,p,q,m,D.hit_sum,D.hit_dot,inter_self,he,card_empty,mul_zero,add_zero] at s0 s1 s2 s3 s4 s5 s6
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at s0
  rw [← sum_filter, sum_const,smul_eq_mul,mul_one] at s1
  exact check_valid _ _ _ _ _ _ _ _ (by have := ct_sum v; omega) (s1.trans D.block_stats.1) s0 s2 s3 s4 s5 s6
end P29.Design

end

section
-- Upper29

namespace P29
open Finset
open scoped Classical

def score (v : R → K) :=
  let z := ct v 0
  let p := ct v 1
  let q := ct v 2
  z^3+p^3+q^3+6*z*p*q+9*(z^2+p^2+q^2)

lemma all_zero (v : R → K) (hz : ct v 0 = 21) : v = 0 := by
  have h : color v 0 = univ := eq_univ_of_card _ (by change ct v 0 = _; simpa [R] using hz)
  funext i
  change v i = 0
  exact mem_color.mp (by rw [h]; exact mem_univ i)

namespace Design
variable (D : Design)

lemma min_support (v : D.rel) (h : v ≠ 0) : ct v.val 0 ≤ 9 := by
  have he : ct v.val 0 ≠ 21 := fun e => h (Subtype.ext (all_zero v.val e))
  have h0 := D.valid _ v.property
  have h1 := ct_sum v.val
  unfold Valid at h0
  omega

noncomputable def big (a : K) : Finset D.rel := univ.filter (fun v => ct v.val a = 15)

lemma big_color (a : K) (ha : a ≠ 0) (v : D.rel) (hv : v ∈ D.big a) :
    (color v.val 0).card = 6 ∧ ∀ i, v.val i ≠ 0 → v.val i = a := by
  have h0 := D.valid _ v.property
  have h1 := ct_sum v.val
  have h2 : ct v.val a = 15 := (mem_filter.mp hv).2
  have hs : ct v.val 0 = 6 := by
    unfold Valid at h0
    rcases (show ∀ j : K, j ≠ 0 → j=1 ∨ j=2 by decide) a ha with rfl | rfl <;> omega
  have ht : color v.val 0 ∪ color v.val a = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint]
    · change ct v.val 0 + ct v.val a = _
      simp [hs,h2,R]
    · exact disjoint_left.mpr fun _ e f => ha ((mem_color.mp f).symm.trans (mem_color.mp e))
  refine ⟨hs,fun i hi => ?_⟩
  have h : i ∈ color v.val 0 ∪ color v.val a := by rw [ht];exact mem_univ i
  simpa [hi] using h

lemma few_big (a : K) (ha : a ≠ 0) : (D.big a).card ≤ 3 := by
  have hd : (D.big a : Set D.rel).PairwiseDisjoint (fun v => color v.val 0) := by
    intro u hu v hv huv
    obtain ⟨su,eu⟩ := D.big_color a ha u hu
    obtain ⟨sv,ev⟩ := D.big_color a ha v hv
    have he := D.min_support (u-v) (sub_ne_zero.mpr huv)
    have h : (univ \ (color u.val 0 ∪ color v.val 0)) ⊆ color (u-v).val 0 := by
      intro i hi
      simp only [mem_sdiff,mem_univ,mem_union,mem_color,not_or,true_and] at hi
      apply mem_color.mpr
      change u.val i - v.val i = 0
      rw [eu i hi.1, ev i hi.2,sub_self]
    have hh := (card_le_card h).trans he
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hh
    have hm := card_union_add_card_inter (color u.val 0) (color v.val 0)
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    change (color u.val 0 ∩ color v.val 0).card = 0
    unfold R at hh
    omega
  have h := card_le_card (subset_univ ((D.big a).biUnion fun v => color v.val 0))
  rw [card_biUnion hd,sum_congr rfl (fun v hv => (D.big_color a ha v hv).1),sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
  unfold R at h
  omega
end Design
end P29
namespace P29.Design
open Finset
open scoped Classical
variable (D : Design)

lemma score_cap (v : D.rel) : score v.val ≤ 4482 + (if v=0 then 8748 else 0) + (if v ∈ D.big 1 then 1458 else 0) + (if v ∈ D.big 2 then 1458 else 0) := by
  have h1 := ct_sum v.val
  by_cases hv : v = 0
  · subst v
    have h0 : ct ((0 : D.rel).val) 0 = 21 := by simp [ct,R]
    have hp : ct ((0 : D.rel).val) 1 = 0 := by omega
    have hq : ct ((0 : D.rel).val) 2 = 0 := by omega
    simp only [score,h0,hp,hq,ite_true]
    omega
  have hh := D.min_support v hv
  have h := D.valid _ v.property
  unfold Valid at h
  simp only [score,hv,ite_false,big,mem_filter,mem_univ,true_and]
  rcases h with e|e|e|e|e|e|e|e|e <;>
    obtain ⟨e1,e2⟩ := e <;> first | omega | (have ez : ct v.val 0 = 21-(ct v.val 1 + ct v.val 2) := (by omega); simp only [ez,e1,e2]; decide)

theorem score_upper (hn : 243 ≤ Fintype.card D.rel) :
    3 * ∑ v : D.rel, score v.val ≤ 13662 * Fintype.card D.rel := by
  have h := sum_le_sum (s := (univ : Finset D.rel)) (fun i _ => D.score_cap i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ,filter_mem_eq_inter,univ_inter,filter_eq',mem_univ,ite_true,card_singleton] at h
  have hp := D.few_big 1 (by decide)
  have hq := D.few_big 2 (by decide)
  omega
end P29.Design

end

section
-- Lower29

namespace P29
open Finset
open scoped Classical

def pc (v : R → K) (i j : R) : ℕ := if v i = v j then 1 else 0
def tc (v : R → K) (i j k : R) : ℕ := if v i + v j + v k = 0 then 1 else 0

lemma sum_v (v : R → K) (f : K → ℕ) :
    (∑ i, f (v i)) = ct v 0*f 0 + ct v 1*f 1 + ct v 2*f 2 := by
  simpa only [univ_inter,color,ct] using label_sum v univ f

set_option maxHeartbeats 500000 in
lemma score_eq (v : R → K) : score v =
    (∑ i, ∑ j, ∑ k, tc v i j k) + 9*(∑ i, ∑ j, pc v i j) := by
  let f (a b c : K) : ℕ := if a+b+c=0 then 1 else 0
  let g (a b : K) : ℕ := if a=b then 1 else 0
  unfold score tc pc
  rw [sum_v v (fun a => ∑ j, ∑ k, f a (v j) (v k)),sum_v v (fun a => ∑ j, g a (v j))]
  have ht (a : K) := sum_v v (fun b => ∑ k, f a b (v k))
  have hu (a b : K) := sum_v v (f a b)
  have hp (a : K) := sum_v v (g a)
  simp only [ht,hp]
  simp only [hu]
  have f1 : ∀ a b c : K, f a b c = if (a.val+b.val+c.val)%3=0 then 1 else 0 := by unfold f; decide
  have g1 : ∀ a b : K, g a b = if a.val=b.val then 1 else 0 := by unfold g; decide
  simp only [f1,g1,show (0:K).val=0 by decide,show (1:K).val=1 by decide,show (2:K).val=2 by decide]
  norm_num
  ring

namespace Design
variable (D : Design)
lemma zero_bound (f : D.rel → K) (h : ∀ v t (a : K), f (v + a • t) = f v + a * f t) :
    Fintype.card D.rel ≤ 3 * ∑ v, if f v = 0 then 1 else 0 := by
  by_cases hz : ∀ v, f v = 0
  · simp [hz]; omega
  push Not at hz
  obtain ⟨t,ht⟩ := hz
  have hh (v : D.rel) : 1 ≤ ∑ a : K, if f (v+a • t) = 0 then 1 else (0:ℕ) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_pos.mpr
    refine ⟨-(f v) / f t, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [h,div_mul_cancel₀ _ ht,add_neg_cancel]
  have hh' := sum_le_sum (s := (univ : Finset D.rel)) (fun v _ => hh v)
  rw [sum_comm] at hh'
  have hs (a : K) : (∑ v, if f (v + a • t) = 0 then 1 else (0:ℕ)) = (∑ v, if f v = 0 then 1 else 0) := Equiv.sum_comp (Equiv.addRight (a • t)) (fun v => if f v = 0 then 1 else (0:ℕ))
  have ht2 := le_trans hh' (le_of_eq (sum_congr rfl (fun a _ => hs a)))
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,show Fintype.card K = 3 by decide] using ht2
end Design
end P29
namespace P29.Design
open Finset
open scoped Classical
variable (D : Design)

def g (i j : R) : ℕ := ∑ b ∈ D.blocks 2, if i ∈ D.x b ∧ j ∈ D.x b ∧ i ≠ j then 1 else 0

lemma xt (b : B) (hb : b ∈ D.blocks 2) : (D.x b).card = 3 := by
  have h : (D.x b).card + (D.y b).card = 5 := D.wt b
  have ht : (D.y b).card = 2 := (mem_filter.mp hb).2
  omega

lemma g_sum : ∑ i, ∑ j, D.g i j = (D.blocks 2).card * 6 := by
  have h (S : Finset R) (hs : S.card = 3) : (∑ i, ∑ j, if i ∈ S ∧ j ∈ S ∧ i ≠ j then 1 else (0:ℕ)) = 6 := by
    have hh i : (∑ j, if i ∈ S ∧ j ∈ S ∧ i ≠ j then 1 else (0:ℕ)) = if i ∈ S then 2 else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      by_cases hi : i ∈ S
      · rw [if_pos hi,show (univ.filter fun j => i ∈ S ∧ j ∈ S ∧ i ≠ j) = S.erase i by ext; simp [hi,and_comm,ne_comm],card_erase_of_mem hi,hs]
      · simp [hi]
    simp_rw [hh]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,hs]
  unfold g
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm,sum_congr rfl (fun b hb => h _ (D.xt b hb)),sum_const,smul_eq_mul]

lemma g_wit (i j : R) (h : D.g i j ≠ 0) : D.g i j = 1 ∧ i ≠ j ∧ ∃ k, ∀ v : D.rel, tc v.val i j k = 1 := by
  let S := (D.blocks 2).filter fun b => i ∈ D.x b ∧ j ∈ D.x b ∧ i ≠ j
  have he : D.g i j = S.card := by unfold g; rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [he] at h ⊢
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨h0,hi,hj,hij⟩ := mem_filter.mp hb
  have hs : S ⊆ D.X i ∩ D.X j := by
    intro z hz
    obtain ⟨_,hu,hv,_⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
  have hc := card_le_card hs
  rw [D.xx _ _ hij] at hc
  refine ⟨by omega,hij,?_⟩
  have hj' : j ∈ (D.x b).erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
  have hh : (((D.x b).erase i).erase j).card = 1 := by rw [card_erase_of_mem hj',card_erase_of_mem hi,D.xt b h0]
  obtain ⟨k,hk⟩ := card_eq_one.mp hh
  refine ⟨k, fun v => ?_⟩
  have heq : ∑ r ∈ D.x b, v.val r = 0 := v.property b
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj',hk,sum_singleton] at heq
  unfold tc
  rw [if_pos (by rw [← heq]; ac_rfl)]
end P29.Design
namespace P29.Design
open Finset
open scoped Classical
variable (D : Design)

lemma pc_bound (i j : R) :
    Fintype.card D.rel * (1 + (if i=j then 2 else 0)) ≤ 3 * ∑ v : D.rel, pc v.val i j := by
  by_cases h : i=j
  · simp [h,pc,mul_comm]
  · have he := D.zero_bound (fun v => v.val i - v.val j) (by
      intro v t a; change (v.val i + a * t.val i) - (v.val j + a * t.val j) = _; ring)
    simpa only [h,ite_false,add_zero,mul_one,pc,sub_eq_zero] using he

lemma tc_bound (i j : R) :
    Fintype.card D.rel * (21 + (if i=j then 2 else 0) + 2*D.g i j) ≤ 3 * ∑ k, ∑ v : D.rel, tc v.val i j k := by
  have base k : Fintype.card D.rel ≤ 3 * ∑ v : D.rel, tc v.val i j k := by
    exact D.zero_bound (fun v => v.val i + v.val j + v.val k) (by
      intro v t a
      change (v.val i + a * t.val i) + (v.val j + a * t.val j) + (v.val k + a * t.val k) = _
      ring)
  have ex r (hr : ∀ v : D.rel, tc v.val i j r = 1) :
      Fintype.card D.rel * 23 ≤ 3 * ∑ k, ∑ v : D.rel, tc v.val i j k := by
    have h := sum_le_sum (s := (univ.erase r)) (fun k _ => base k)
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at h
    rw [← sum_erase_add _ _ (mem_univ r),sum_congr rfl (fun v _ => hr v),sum_const,smul_eq_mul,card_univ,mul_one]
    change 20 * Fintype.card D.rel ≤ 3 * ∑ k ∈ univ.erase r, ∑ v : D.rel, tc v.val i j k at h
    omega
  by_cases h : D.g i j = 0
  · rw [h,mul_zero,add_zero]
    by_cases e : i=j
    · subst j
      rw [if_pos rfl]
      exact ex i (fun v => if_pos ((show ∀ a : K, a+a+a=0 by decide) _))
    · have ht := sum_le_sum (s := (univ : Finset R)) (fun k _ => base k)
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at ht
      rw [if_neg e,add_zero,mul_comm]
      exact ht
  · obtain ⟨hg,he,k,hk⟩ := D.g_wit i j h
    rw [hg,if_neg he]; exact ex k hk

lemma score_lower : 13686 * Fintype.card D.rel ≤ 3 * ∑ v : D.rel, score v.val := by
  have hp := sum_le_sum (s := (univ : Finset R)) fun i _ => sum_le_sum (s := (univ : Finset R)) fun j _ => D.pc_bound i j
  have ht := sum_le_sum (s := (univ : Finset R)) fun i _ => sum_le_sum (s := (univ : Finset R)) fun j _ => D.tc_bound i j
  simp only [← mul_sum,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,D.g_sum,R] at hp ht
  have hs := D.block_stats.2
  simp only [score_eq,sum_add_distrib,← mul_sum]
  conv_rhs => arg 2; arg 1; rw [sum_comm]; arg 2; ext i; rw [sum_comm]; arg 2; ext j; rw [sum_comm]
  conv_rhs => arg 2; arg 2; arg 2; rw [sum_comm]; arg 2; ext i; rw [sum_comm]
  nlinarith [Nat.mul_le_mul_left (Fintype.card D.rel) hs]

lemma impossible (hn : 243 ≤ Fintype.card D.rel) : False := by
  have ht := D.score_lower
  have hu := D.score_upper hn
  omega
end P29.Design

end



theorem s29_8_5 : CWBounds.UpperBound 29 8 5 38 := by
  intro C hc
  by_contra! hs
  obtain ⟨D⟩ := P29.designOfCode C hc hs
  exact D.impossible D.relBig


namespace CWJohnson
open CWBounds Finset

/-- After fixing one coordinate to a given bit, the remaining code inherits
the corresponding upper bound on its cardinality. -/
theorem slice {n d w u k : ℕ} (h : UpperBound n d w u)
    {C : Finset (Finset (Fin (n+1)))} (hc : IsCode (n+1) d (w+k) C) (p : Fin (n+1)) :
    (C.filter (fun A => (if p ∈ A then 1 else 0) = k)).card ≤ u := by
  let S := C.filter (fun A => (if p ∈ A then 1 else 0) = k)
  let f (A : Finset (Fin (n+1))) := univ.filter (fun i : Fin n => p.succAbove i ∈ A)
  have fe (A : Finset (Fin (n+1))) : (f A).map p.succAboveEmb = A.erase p := by
    ext x
    rw [mem_map, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succAbove_ne p i, (mem_filter.mp hi).2⟩
    · rintro ⟨hxp,hx⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have heq {A B} (ha : A ∈ S) (hb : B ∈ S) : p ∈ A ↔ p ∈ B := by
    have hea := (mem_filter.mp ha).2
    have heb := (mem_filter.mp hb).2
    by_cases hpa : p ∈ A <;> by_cases hpb : p ∈ B <;> simp_all only [ite_true,ite_false] <;> omega
  have inj : Set.InjOn f ↑S := by
    intro A ha B hb he
    change f A = f B at he
    have hm : A.erase p = B.erase p := by rw [← fe, ← fe, he]
    ext x
    by_cases hxp : x = p
    · simpa [hxp] using heq ha hb
    · simpa [hxp] using (show x ∈ A.erase p ↔ x ∈ B.erase p by rw [hm])
  rw [← card_image_iff.mpr inj]
  apply h
  constructor
  · intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hA,hk⟩ := mem_filter.mp ha
    have hw := hc.1 A hA
    rw [← card_map (f:=p.succAboveEmb), fe]
    by_cases hp : p ∈ A
    · rw [card_erase_of_mem hp]; simp [hp] at hk; omega
    · rw [erase_eq_of_notMem hp]; simp [hp] at hk; omega
  · intro X hx Y hy hne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    have hd := hc.2 A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 (fun h => hne (congrArg f h))
    rw [← card_map (f:=p.succAboveEmb), map_union, Finset.map_sdiff, Finset.map_sdiff, fe, fe]
    have hm : (A.erase p \ B.erase p) ∪ (B.erase p \ A.erase p) = (A \ B) ∪ (B \ A) := by
      ext x
      by_cases hx : x = p
      · simp [hx,heq ha hb]
      · simp [hx]
    rwa [hm]

theorem j1 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(w+1)) :
    UpperBound (n+1) d (w+1) v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∈ A)).card = C.card * (w+1) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∈ A)).card) u
    (fun p _ => by simpa using slice (k:=1) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

theorem j2 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(n+1-w)) :
    UpperBound (n+1) d w v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∉ A)).card = C.card * (n+1-w) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter]
    have hf : univ.filter (· ∉ A) = univ \ A := by ext; simp
    rw [hf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∉ A)).card) u
    (fun p _ => by simpa using slice (k:=0) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

end CWJohnson

theorem s30_8_6 : CWBounds.UpperBound 30 8 6 190 := by
  apply CWJohnson.j1 (u:=38) _ (by decide)
  exact s29_8_5

theorem s31_8_7 : CWBounds.UpperBound 31 8 7 841 := by
  apply CWJohnson.j1 (u:=190) _ (by decide)
  exact s30_8_6

theorem solution : CWBounds.UpperBound 32 8 8 3364 := by
  apply CWJohnson.j1 (u:=841) _ (by decide)
  exact s31_8_7
