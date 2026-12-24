import CWBounds
import Mathlib

section
-- Check23

-- Checker
open Finset
namespace Rook
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

def rows : ℕ := 129136956285878706198836046226511712803196890172985538000303993464400496189815936083354317465296962659531937524501540954577790578631228739333591743876724700964760108812424455509021536932489777796025249981740493382103117681465534553712849924126127444575167220103773118311840393343553501276254954111171406805736322148420006139939221594919472537834868343002127210321562381248253642471197793150607250878915798598080696262945014849643740516939395392021410232546382014630606878678321481712024236894718538741806747514067470992190570909133045264580490308161418099326978587593467944213938176
def adj (i : ℕ) : ℕ := rows >>> (44*i)

def lut : ℕ := 162970789468255673442914413284779304274416198649804188223511013490947288818685475307432304519533085737968127306923222175832251815658509048418572793543905585556487677213338728548040394561312008480961
def lookupN (i a : ℕ) := (lut >>> (3*(5*i+a))) % 8
def score (t : ℕ) : List ℕ → ℕ
| [] => 0
| i :: l => score t l + if lookupN i (t/5) = t%5 then 1 else 0
def total (l : List ℕ) : ℕ → ℕ
| 0 => 0
| t+1 => total l t + if 3 ≤ score t l then 1 else 0

def check : ℕ → ℕ → ℕ → List ℕ → Bool
| 0, k, _, l => k != 0 && (k > 3 || total l 25 ≤ 4)
| n+1, k, mask, l => if k == 0 then false else
   if mask == 0 || n+4 < k then (k > 3 || total l 25 ≤ 4) else
   check n k mask l && ((mask >>> n) % 2 == 0 || check n (k-1) (mask &&& adj n &&& (2^n-1)) (n::l))
lemma checked : check 44 9 (2^44-1) [] = true := by decide +kernel
end Rook

end

section
-- Grid23

-- Bit
open Finset
namespace Rook
set_option maxHeartbeats 800000
def cnt (l : List ℕ) (S : Finset ℕ) (t : ℕ) : ℕ :=
  score t l + ∑ i ∈ S, if lookupN i (t/5) = t%5 then 1 else 0

def freq (l : List ℕ) (S : Finset ℕ) := ((range 25).filter fun t => 3 ≤ cnt l S t).card
lemma f_empty (l : List ℕ) : freq l ∅ = total l 25 := by
  unfold freq
  generalize (25 : ℕ) = u
  induction u with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ← ih, range_add_one]
    by_cases h : 3 ≤ score n l <;> simp [filter_insert, cnt, h]
lemma f_cons (l : List ℕ) (S : Finset ℕ) (n : ℕ) (h : n ∈ S) :
    freq (n::l) (S.erase n) = freq l S := by
  have e : cnt (n::l) (S.erase n) = cnt l S := by
    ext t
    unfold cnt
    rw [score, add_assoc, add_sum_erase _ (fun i => if lookupN i (t/5) = t%5 then 1 else 0) h]
  rw [freq,freq,e]
lemma sound (S : Finset ℕ) (n k m : ℕ) (l₀ : List ℕ) (L : ∀ i ∈ S, i < n ∧ m.testBit i)
    (G : ∀ i ∈ S, ∀ j ∈ S, j < i → (adj i).testBit j) (C : check n k m l₀) : S.card < k ∧ (k ≤ S.card+3 → freq l₀ S ≤ 4) := by
  induction n generalizing S k m l₀ with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem (fun i hi => (Nat.not_lt_zero i) (L i hi).1)
    simp [check] at C
    rw [he,card_empty,f_empty]; omega
  | succ n ih =>
    rw [check] at C
    split at C
    · contradiction
    next ne =>
      have hk : k ≠ 0 := by simpa using ne
      split at C
      next h =>
        simp at h
        rcases h with rfl|h
        · have he : S = ∅ := eq_empty_of_forall_notMem (by intro i hi; simpa using (L i hi).2)
          simp at C
          rw [he,card_empty,f_empty]; omega
        · have ss : S ⊆ range (n+1) := fun i hi => mem_range.mpr (L i hi).1
          have : S.card ≤ n+1 := (card_le_card ss).trans_eq (card_range _)
          omega
      next =>
        obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp C
        by_cases h : n ∈ S
        · have hm : (m >>> n) % 2 = 1 := by
            simpa [Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq] using (L n h).2
          simp [hm,-Nat.and_two_pow_sub_one_eq_mod] at r
          have t := ih (S.erase n) (k-1) (m &&& adj n &&& (2^n-1)) (n::l₀) (by
            intro i hi
            obtain ⟨e,s⟩ := mem_erase.mp hi
            have le : i < n := by have := (L i s).1; omega
            simp [le,Nat.testBit_and,(L i s).2,G n h i s le])
            (fun i hi j hj => G i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) r
          rw [card_erase_of_mem h,f_cons _ _ _ h] at t
          have := card_pos.mpr ⟨n,h⟩
          omega
        · exact ih S k m l₀ (by
            intro i hi
            have e : i ≠ n := ne_of_mem_of_not_mem hi h
            obtain ⟨a,b⟩ := L i hi
            exact ⟨by omega,b⟩) G l
end Rook
open Finset Function
namespace Rook
set_option maxHeartbeats 12000000
abbrev R := Fin 5
abbrev J := Fin 44

def val (i : J) (a : R) := (lut >>> (3*(5*i.val+a.val))) % 8
lemma lookup :
    ∀ a : R, a ≠ 0 → 
    ∀ b : R, b ≠ 1 → b ≠ a →
    ∀ c : R, c ≠ 2 → c ≠ a → c ≠ b →
    ∀ d : R, d ≠ 3 → d ≠ a → d ≠ b → d ≠ c →
    ∀ e : R, e ≠ 4 → e ≠ a → e ≠ b → e ≠ c → e ≠ d →
    ∃ i : J, val i 0 = a.val ∧ val i 1 = b.val ∧ val i 2 = c.val ∧ val i 3 = d.val ∧ val i 4 = e.val := by decide +kernel
lemma hits : ∀ i j : J, j.val < i.val → (adj i.val).testBit j.val = false →
    ∃ a b : R, a ≠ b ∧ val i a = val j a ∧ val i b = val j b := by decide +kernel
end Rook

-- Rooks
open Finset Function
namespace Rook
lemma label (p : R → R) (h : Injective p) (e : ∀ i, p i ≠ i) :
    ∃ i : J, ∀ a, val i a = (p a).val := by
  obtain ⟨i,A,B,C,D,E⟩ := lookup (p 0) (e _) (p 1) (e _) (h.ne (by decide))
    (p 2) (e _) (h.ne (by decide)) (h.ne (by decide))
    (p 3) (e _) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide))
    (p 4) (e _) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide))
  use i
  intro a
  fin_cases a <;> assumption

lemma rooks {X : Type} [Fintype X] (p : X → R → R) (h : ∀ x, Injective (p x))
    (e : ∀ x i, p x i ≠ i) (sep : ∀ x y i j, i ≠ j → p x i = p y i → p x j = p y j → x = y) :
    Fintype.card X < 9 ∧ (6 ≤ Fintype.card X → ∃ S : Finset ℕ, S.card ≤ 4 ∧
      ∀ i j : R, 3 ≤ #{x | p x i = j} → i.val*5+j.val ∈ S) := by
  classical
  choose f hf using fun x => label (p x) (h x) (e x)
  have eq (x y : X) (a : R) (t : val (f x) a = val (f y) a) : p x a = p y a := by
    rw [hf,hf] at t
    exact Fin.ext t
  let g := fun x => (f x).val
  have ig : Injective g := by
    intro x y d
    have u : f x = f y := Fin.ext d
    exact sep x y 0 1 (by decide) (eq x y 0 (by rw [u])) (eq x y 1 (by rw [u]))
  have aux := sound (univ.image g) _ _ _ _ ?_ ?_ checked
  · rw [card_image_of_injective _ ig, card_univ] at aux
    refine ⟨aux.1,fun le => ⟨_,aux.2 (by omega),?_⟩⟩
    intro i j h
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),h.trans ?_⟩
    rw [cnt,score,zero_add,sum_image ig.injOn,card_filter]
    apply sum_le_sum
    intro x _
    rw [show (i.val*5+j.val)/5 = i.val by omega,show (i.val*5+j.val)%5 = j.val by omega]
    change _ ≤ if val (f x) i = j.val then 1 else 0
    simp only [hf,Fin.val_inj,le_refl]
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact ⟨(f x).isLt, by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (f x).isLt⟩
  · intro i hi j hj l
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    by_contra hh
    obtain ⟨a,b,d,u,v⟩ := hits (f x) (f y) l (by simpa [g] using hh)
    exact l.ne (congrArg g (sep y x a b d (eq x y a u).symm (eq x y b v).symm)
      )
end Rook

-- Grid
/- Counting and support of the deficits from nested Johnson bounds. -/
open CWBounds Finset
namespace SmallLeave
variable {n d w h r s e q : ℕ} {C : Finset (Finset (Fin n))} {D : Finset (Fin n)}

def deg (C : Finset (Finset (Fin n))) (A : Finset (Fin n)) :=
  (C.filter (A ⊆ ·)).card

def Cap (C : Finset (Finset (Fin n))) (h r : ℕ) :=
  ∀ A : Finset (Fin n), A.card = h → deg C A ≤ r

def Near (C : Finset (Finset (Fin n))) (h r e : ℕ) :=
  ∀ A : Finset (Fin n), A.card = h → r ≤ deg C A + e

def Off (C : Finset (Finset (Fin n))) (D : Finset (Fin n)) (h r e : ℕ) :=
  ∀ A : Finset (Fin n), A.card = h → ¬ A ⊆ D → r ≤ deg C A + e

lemma pack (hc : IsCode n d w C) (ht : 2*w < d+2*h) : Cap C h 1 := by
  intro A hA
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hax⟩ := mem_filter.mp hx
  obtain ⟨hy,hay⟩ := mem_filter.mp hy
  by_contra hxy
  have hdist := (hc.2 x hx y hy hxy).trans (card_union_le _ _)
  have h1 := card_le_card (subset_inter hax hay)
  have h2 := card_sdiff_add_card_inter x y
  have h3 := card_sdiff_add_card_inter y x
  rw [inter_comm] at h3
  have hx' := hc.1 x hx
  have hy' := hc.1 y hy
  omega

lemma count (hc : IsCode n d w C) {A : Finset (Fin n)} (ha : A.card = h) :
    ∑ x ∈ univ \ A, deg C (insert x A) = deg C A * (w-h) := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro B hb
  by_cases hab : A ⊆ B
  · simp only [insert_subset_iff, hab, and_true, ite_true, one_mul]
    rw [← card_filter]
    have eq : (univ \ A).filter (· ∈ B) = B \ A := by ext; simp [and_comm]
    rw [eq, card_sdiff_of_subset hab, ha, hc.1 B hb]
  · simp [insert_subset_iff, hab]

lemma deficit (hc : IsCode n d w C) (hu : Cap C (h+1) s)
    {A : Finset (Fin n)} (ha : A.card = h) :
    ∑ x ∈ univ \ A, (s - deg C (insert x A)) + deg C A * (w-h) = (n-h) * s := by
  rw [← count hc ha, ← sum_add_distrib]
  have t : (univ \ A).card = n-h := by simp [card_sdiff_of_subset, ha]
  rw [← t]
  apply sum_const_nat
  intro x hx
  exact Nat.sub_add_cancel (hu _ (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,ha]))

lemma step (hc : IsCode n d w C) (hu : Cap C (h+1) s)
    (hr : (n-h)*s < (r+1)*(w-h)) : Cap C h r := by
  intro A ha
  have t := deficit hc hu ha
  by_contra! hh
  have := Nat.mul_le_mul_right (w-h) hh
  rw [Nat.succ_eq_add_one] at this
  omega

end SmallLeave
namespace Rook
open Function SmallLeave

abbrev Y := Fin 23
abbrev Word := Finset Y
abbrev Code := Finset Word
variable {C : Code}
lemma pk (hc : IsCode 23 8 6 C) {x y : Word} (hx : x ∈ C) (hy : y ∈ C) (e : x ≠ y) :
    (x ∩ y).card ≤ 2 := by
  have hdist := (hc.2 x hx y hy e).trans (card_union_le _ _)
  have h2 := card_sdiff_add_card_inter x y
  have h3 := card_sdiff_add_card_inter y x
  rw [inter_comm] at h3
  have hx' := hc.1 x hx
  have hy' := hc.1 y hy
  omega
lemma no3 (hc : IsCode 23 8 6 C) {x y : Word} (hx : x ∈ C) (hy : y ∈ C) {i j k : Y}
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (hi : i ∈ x ∩ y) (hj : j ∈ x ∩ y) (hk : k ∈ x ∩ y) : x = y := by
  by_contra e
  have := two_lt_card.mpr ⟨i,hi,j,hj,k,hk,a,b,c⟩
  exact (pk hc hx hy e).not_gt this

lemma missing (T : Word) (f g : Y → R) (hf : ∀ i, #{t ∈ T | f t = i} = 4)
    (hg : ∀ i, #{t ∈ T | g t = i} = 4)
    (cell : ∀ t ∈ T, ∀ u ∈ T, f t = f u → g t = g u → t = u) :
    ∃ m : R ≃ R, ∀ t ∈ T, m (f t) ≠ g t := by
  have ex (i : R) : ∃ j, j ∉ (T.filter (fun t => f t = i)).image g := by
    have h : ((T.filter (fun t => f t = i)).image g).card < (univ : Finset R).card :=
      card_image_le.trans_lt (by rw [hf];decide)
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card h
    exact ⟨j,hj⟩
  choose m hm using ex
  have h (t) (ht : t ∈ T) : m (f t) ≠ g t := by
    intro he
    exact hm _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,rfl⟩,he.symm⟩)
  have inj : Injective m := by
    intro i j e
    let S := T.filter (fun t => g t = m i)
    have ic : Set.InjOn f S := by
      intro a ha b hb eq
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      exact cell a ha b hb eq (ea.trans eb.symm)
    have r : (univ \ S.image f).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_image_of_injOn ic,show S.card = 4 from hg _];decide
    have mem (k) (hk : m k = m i) : k ∈ univ \ S.image f := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hmem
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hmem
      obtain ⟨a,b⟩ := mem_filter.mp ht
      exact h t a (hk.trans b.symm)
    exact card_le_one.mp r i (mem i rfl) j (mem j e.symm)
  exact ⟨Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp inj), h⟩

lemma grid {X : Type} [Fintype X] (T : Word) (f g : Y → R) (hf : ∀ i, #{t ∈ T | f t = i} = 4)
    (hg : ∀ i, #{t ∈ T | g t = i} = 4)
    (cell : ∀ t ∈ T, ∀ u ∈ T, f t = f u → g t = g u → t = u)
    (P : X → Word) (size : ∀ x, (P x).card = 5) (sub : ∀ x, P x ⊆ T)
    (fi : ∀ x, Set.InjOn f (P x)) (gi : ∀ x, Set.InjOn g (P x))
    (sep : ∀ x y, ∀ t ∈ P x, ∀ u ∈ P x, t ≠ u → t ∈ P y → u ∈ P y → x = y) :
    Fintype.card X < 9 ∧ (6 ≤ Fintype.card X → #{u ∈ T | 3 ≤ #{x | u ∈ P x}} ≤ 4) := by
  obtain ⟨m,hm⟩ := missing T f g hf hg cell
  have ex (x : X) (i : R) : ∃ t ∈ P x, f t = i := by
    have he : (P x).image f = univ := eq_univ_of_card _ (by rw [card_image_of_injOn (fi x),size]; rfl)
    exact mem_image.mp (he.symm ▸ mem_univ i : i ∈ (P x).image f)
  choose t ht ft using ex
  let p := fun x i => m.symm (g (t x i))
  have eq (x y i) (e : p x i = p y i) : t x i = t y i :=
    cell _ (sub x (ht x i)) _ (sub y (ht y i)) ((ft x i).trans (ft y i).symm) (m.symm.injective e)
  have aux := rooks p ?_ ?_ ?_
  · refine ⟨aux.1, fun le => ?_⟩
    obtain ⟨S,b,d⟩ := aux.2 le
    let index := fun u => (f u).val*5+(m.symm (g u)).val
    refine le_trans (card_le_card_of_injOn index ?_ ?_) b
    · intro u hu
      obtain ⟨hU,n⟩ := mem_filter.mp hu
      apply d
      refine n.trans (card_le_card ?_)
      intro x hx
      obtain ⟨a,r⟩ := mem_filter.mp hx
      have e := fi x r (ht x (f u)) (ft x _).symm
      exact mem_filter.mpr ⟨a,show p x (f u) = m.symm (g u) by unfold p; rw [← e]⟩
    · intro u hu v hv e
      unfold index at e
      exact cell u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 (Fin.ext (by omega))
        (m.symm.injective (Fin.ext (by omega)))
  · intro x i j e
    have u := gi x (ht x i) (ht x j) (m.symm.injective e)
    rw [← ft x i,u,ft]
  · intro x i e
    exact hm _ (sub x (ht x i)) (by rw [ft]; exact (congrArg m e.symm).trans (m.apply_symm_apply _))
  · intro x y i j d a b
    exact sep x y _ (ht x i) _ (ht x j) (fun h => d (by rw [← ft x i,h,ft]))
      ((eq x y i a).symm ▸ ht y i) ((eq x y j b).symm ▸ ht y j)
end Rook

-- Cross
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
def T (x y z : Y) : Word := univ \ {x,y,z}
lemma tm {t : Y} : t ∈ T x y z ↔ t ≠ x ∧ t ≠ y ∧ t ≠ z := by simp [T]

def Hole (C : Code) (x y z : Y) := ∀ W ∈ C, x ∈ W → y ∈ W → z ∉ W
lemma lines (hc : IsCode 23 8 6 C) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (h : Hole C x y z) (d : deg C {x,y} = 5) :
    ∃ f : Y → R, (∀ i, #{t ∈ T x y z | f t = i} = 4) ∧
      (∀ t ∈ T x y z, ∀ u ∈ T x y z, f t = f u →
        ∃ W ∈ C, x ∈ W ∧ y ∈ W ∧ t ∈ W ∧ u ∈ W) := by
  let L := C.filter ({x,y} ⊆ ·)
  let l : R ≃ L := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact d.symm)
  let W := fun i => (l i).val
  have mem (i) : W i ∈ C ∧ x ∈ W i ∧ y ∈ W i := by
    have s := (l i).property
    simpa [W,L,insert_subset_iff] using s
  have inj (t) (ht : t ∈ T x y z) (i j) (hi : t ∈ W i) (hj : t ∈ W j) : i = j := by
    obtain ⟨e,f,_⟩ := tm.mp ht
    obtain ⟨a1,a2,a3⟩ := mem i
    obtain ⟨b1,b2,b3⟩ := mem j
    exact l.injective (Subtype.ext (no3 hc a1 b1 e f a (mem_inter.mpr ⟨hi,hj⟩)
      (mem_inter.mpr ⟨a2,b2⟩) (mem_inter.mpr ⟨a3,b3⟩)))
  have size (i) : #{t ∈ T x y z | t ∈ W i} = 4 := by
    obtain ⟨w,u,v⟩ := mem i
    have e : (T x y z).filter (· ∈ W i) = W i \ {x,y} := by
      ext t
      have k : t ∈ W i → t ≠ z := by rintro ht rfl;exact h _ w u v ht
      simp only [mem_filter,tm,mem_sdiff,mem_insert,mem_singleton];tauto
    rw [e,card_sdiff_of_subset (by simp [insert_subset_iff,u,v]),hc.1 _ w]
    simp [a]
  have ex (t) : ∃ i, t ∈ T x y z → t ∈ W i := by
    by_cases ht : t ∈ T x y z
    · by_contra! n
      have le : (∑ i, #{s ∈ T x y z | s ∈ W i}) ≤ ∑ s ∈ (T x y z).erase t, 1 := by
        simp_rw [card_filter]
        rw [sum_comm,← add_sum_erase _ _ ht]
        have none (i : R) : (if t ∈ W i then 1 else 0) = (0:ℕ) := by simp [(n i).2]
        simp only [none,sum_const_zero,zero_add]
        apply sum_le_sum
        intro s hs
        rw [← card_filter]
        exact card_le_one.mpr (fun i hi j hj => inj s (mem_of_mem_erase hs) i j
          (mem_filter.mp hi).2 (mem_filter.mp hj).2)
      simp only [size,sum_const,card_erase_of_mem ht,nsmul_eq_mul,card_univ] at le
      simp [R,T,Y,card_sdiff_of_subset,a,b,c] at le
    · exact ⟨0,fun k => (ht k).elim⟩
  choose f hf using ex
  refine ⟨f,fun i => ?_,fun t ht u hu he => ⟨W (f u),(mem _).1,(mem _).2.1,(mem _).2.2,
    he ▸ hf t ht,hf u hu⟩⟩
  rw [← size i]
  congr 1
  exact filter_congr (fun t ht => ⟨fun he => he ▸ hf t ht, inj t ht _ _ (hf t ht)⟩)
end Rook

-- Link
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
lemma low (hc : IsCode 23 8 6 C) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (h : Hole C x y z) (d : deg C {x,y} = 5) (e : deg C {x,z} = 5) :
    deg C {x} ≤ 18 ∧ (16 ≤ deg C {x} → #{u | x ≠ u ∧ deg C {x,u} = 5} ≤ 6) := by
  obtain ⟨f,hf,ff⟩ := lines hc a b c h d
  obtain ⟨g,hg,gg⟩ := lines hc b a c.symm (fun W w i j k => h W w i k j) e
  rw [show T x z y = T x y z by ext; simp [T];tauto] at hg gg
  let L := C.filter (fun W => x ∈ W ∧ y ∉ W ∧ z ∉ W)
  let P := fun W : L => W.val.erase x
  have mem (W : L) : W.val ∈ C ∧ x ∈ W.val ∧ y ∉ W.val ∧ z ∉ W.val := mem_filter.mp W.property
  have sub (W : L) : P W ⊆ T x y z := by
    intro t ht
    obtain ⟨e,m⟩ := mem_erase.mp ht
    exact tm.mpr ⟨e,fun eq => (mem W).2.2.1 (eq ▸ m),fun eq => (mem W).2.2.2 (eq ▸ m)⟩
  have test (W : L) (t) (ht : t ∈ P W) (u) (hu : u ∈ P W) (k : t ≠ u)
      (V) (v : V ∈ C) (r : x ∈ V) (s : t ∈ V) (l : u ∈ V) : V = W.val :=
    no3 hc v (mem W).1 k (mem_erase.mp ht).1 (mem_erase.mp hu).1
      (mem_inter.mpr ⟨s,mem_of_mem_erase ht⟩) (mem_inter.mpr ⟨l,mem_of_mem_erase hu⟩)
      (mem_inter.mpr ⟨r,(mem W).2.1⟩)
  have sz : Fintype.card L < 9 ∧ (6 ≤ Fintype.card L → #{u ∈ T x y z | 3 ≤ #{W | u ∈ P W}} ≤ 4) := by
    refine grid _ f g hf hg ?_ P ?_ sub ?_ ?_ ?_
    · intro t ht u hu ef eg
      by_contra k
      obtain ⟨W,w,i,j,r,s⟩ := ff t ht u hu ef
      obtain ⟨V,v,i',j',r',s'⟩ := gg t ht u hu eg
      have eq := no3 hc w v k (tm.mp ht).1 (tm.mp hu).1
        (mem_inter.mpr ⟨r,r'⟩) (mem_inter.mpr ⟨s,s'⟩) (mem_inter.mpr ⟨i,i'⟩)
      exact h W w i j (eq.symm ▸ j')
    · intro W
      rw [show P W = W.val.erase x from rfl,card_erase_of_mem (mem W).2.1,hc.1 _ (mem W).1]
    · intro W t ht u hu he
      by_contra k
      obtain ⟨V,v,i,j,r,s⟩ := ff t (sub W ht) u (sub W hu) he
      exact (mem W).2.2.1 (test W t ht u hu k V v i r s ▸ j)
    · intro W t ht u hu he
      by_contra k
      obtain ⟨V,v,i,j,r,s⟩ := gg t (sub W ht) u (sub W hu) he
      exact (mem W).2.2.2 (test W t ht u hu k V v i r s ▸ j)
    · intro W V t ht u hu k ht' hu'
      exact Subtype.ext (test W t ht u hu k V.val (mem V).1 (mem V).2.1
        (mem_of_mem_erase ht') (mem_of_mem_erase hu')).symm
  have le : deg C {x} ≤ deg C {x,y} + deg C {x,z} + L.card := by
    unfold deg L
    simp_rw [card_filter]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro W _
    by_cases i : x ∈ W <;> by_cases j : y ∈ W <;> by_cases k : z ∈ W <;>
      simp [insert_subset_iff,i,j,k]
  have coe := Fintype.card_coe L
  refine ⟨by omega,fun hx => ?_⟩
  let A := (T x y z).filter fun u => 3 ≤ #{W | u ∈ P W}
  have ca : A.card ≤ 4 := sz.2 (by omega)
  refine le_trans (card_le_card (t:=A ∪ {y,z}) ?_) ((card_union_le _ _).trans ?_)
  · intro u hu
    obtain ⟨_,ne,full⟩ := mem_filter.mp hu
    by_cases hy : u = y
    · simp [hy]
    by_cases hz : u = z
    · simp [hz]
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨tm.mpr ⟨ne.symm,hy,hz⟩,?_⟩))
    have h3 : Cap C 3 1 := pack hc (by decide)
    have cy := h3 {x,u,y} (by simp [ne,a,hy])
    have cz := h3 {x,u,z} (by simp [ne,b,hz])
    let D : Finset L := univ.filter (fun W => u ∈ P W)
    have r : deg C {x,u} ≤ deg C {x,u,y} + deg C {x,u,z} + D.card := by
      unfold deg
      rw [← card_image_of_injective D Subtype.val_injective]
      refine le_trans (card_le_card (t:=((C.filter ({x,u,y} ⊆ ·)) ∪
        (C.filter ({x,u,z} ⊆ ·))) ∪ D.image Subtype.val) ?_)
        ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))
      intro W hw
      obtain ⟨w,i,j⟩ : W ∈ C ∧ x ∈ W ∧ u ∈ W := by simpa [insert_subset_iff] using hw
      by_cases p : y ∈ W
      · simp [insert_subset_iff,w,i,j,p]
      by_cases q : z ∈ W
      · simp [insert_subset_iff,w,i,j,q]
      let V : L := ⟨W,mem_filter.mpr ⟨w,i,p,q⟩⟩
      exact mem_union.mpr (.inr (mem_image.mpr ⟨V,mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨ne.symm,j⟩⟩,rfl⟩))
    change 3 ≤ D.card
    omega
  · simp [c]; omega
end Rook

end

section
-- Link23

-- Split
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}

def U (C : Code) (x y z : Y) : ℕ :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 - deg C {x,y,z} else 0

lemma rot : U C x y z = U C y z x := by
  unfold U
  rw [show ({x,y,z} : Word) = {y,z,x} by ext; simp;tauto]
  have e : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (y ≠ z ∧ y ≠ x ∧ z ≠ x) := by grind
  simp [e]

lemma Urow (hc : IsCode 23 8 6 C) (e : x ≠ y) :
    (∑ z, U C x y z) + deg C {x,y} * 4 = 21 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have q := deficit hc h3 (A:={x,y}) (h:=2) (by simp [e])
  have eq : (∑ z, U C x y z) = ∑ z ∈ univ \ ({x,y}:Word), (1 - deg C (insert z {x,y})) := by
    rw [sdiff_eq_filter,sum_filter]
    apply sum_congr rfl
    intro z _
    rw [show (insert z {x,y} : Word) = {x,y,z} by ext;simp;tauto]
    unfold U
    simp [e,ne_comm (a:=z)]
  rw [eq]; exact q

lemma cap1 (hc : IsCode 23 8 6 C) (x : Y) : deg C {x} ≤ 21 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  have t := deficit hc h2 (A:={x}) (h:=1) (by simp)
  by_contra! h
  have full (y) (e : x ≠ y) : deg C {x,y} = 5 := by
    have b := single_le_sum (f:=fun y => 5 - deg C {y,x}) (fun _ _ => Nat.zero_le _)
      (show y ∈ univ \ ({x}:Word) by simp [e.symm])
    have u := h2 {x,y} (by simp [e])
    rw [Finset.pair_comm y x] at b
    omega
  obtain ⟨y,e⟩ := exists_ne x
  obtain ⟨z,_,k⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ z, U C x y z) ≠ 0 by
    have u := Urow hc e.symm;rw [full _ e.symm] at u;omega)
  unfold U at k
  split at k
  next p =>
    have hole : Hole C x y z := by
      intro W w i j l
      have : 0 < deg C {x,y,z} := card_pos.mpr ⟨W,mem_filter.mpr ⟨w,by simp [insert_subset_iff,i,j,l]⟩⟩
      omega
    have := low hc p.1 p.2.1 p.2.2 hole (full _ p.1) (full _ p.2.1)
    omega
  contradiction
set_option maxHeartbeats 1500000
lemma flipU : U C x y z = U C x z y := by
  unfold U
  rw [show ({x,y,z} : Word) = {x,z,y} by ext; simp;tauto]
  have e : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (x ≠ z ∧ x ≠ y ∧ z ≠ y) := by grind
  simp [e]
lemma swapU : U C x y z = U C y x z := rot.trans flipU
lemma leU : U C x y z ≤ 1 := by unfold U; split <;> omega
lemma two (hc : IsCode 23 8 6 C) (h : x ≠ y) : deg C {x,y} ≤ 5 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  exact h2 _ (by simp [h])

def V (x : Y) : Word := univ \ {x}
def D (C : Code) (x y : Y) := if x = y then 0 else 5 - deg C {x,y}
def L (C : Code) (x : Y) := univ.filter fun y => 0 < D C x y
def F (C : Code) (x : Y) := univ.filter fun y => x ≠ y ∧ deg C {x,y} = 5
def h (C : Code) (x y : Y) := ∑ z ∈ F C x, U C x y z
def iScore (C : Code) (x : Y) := ∑ y ∈ F C x, h C x y

lemma swapD : D C x y = D C y x := by simp [D,eq_comm (a:=y), Finset.pair_comm y x]
lemma inV : y ∈ V x ↔ x ≠ y := by simp [V,ne_comm]
lemma cardV : (V x).card = 22 := by simp [V,card_sdiff_of_subset]
lemma inF : y ∈ F C x ↔ x ≠ y ∧ deg C {x,y} = 5 := by simp [F]
lemma inL : y ∈ L C x ↔ 0 < D C x y := by simp [L]
lemma neqL (a : y ∈ L C x) : x ≠ y := by
  have t := inL.mp a; intro e; simp [D,e] at t
lemma swapF : y ∈ F C x ↔ x ∈ F C y := by rw [inF,inF,Finset.pair_comm,ne_comm]
lemma swapL : y ∈ L C x ↔ x ∈ L C y := by rw [inL,inL,swapD]
lemma disj : Disjoint (L C x) (F C x) := by
  refine disjoint_left.mpr fun y m n => ?_
  have t := inL.mp m; simp [D,(inF.mp n).2] at t
lemma partition (hc : IsCode 23 8 6 C) : L C x ∪ F C x = V x := by
  ext y; rw [mem_union,inV]
  constructor
  · rintro (a|a); exact neqL a; exact (inF.mp a).1
  · intro a; rw [inL,inF,D,ite_eq_right a]; by_cases t : deg C {x,y} = 5
    · exact .inr ⟨a,t⟩
    left;have := two hc a; omega
lemma sizes (hc : IsCode 23 8 6 C) (x : Y) : (L C x).card + (F C x).card = 22 := by
  rw [← card_union_of_disjoint disj,partition hc,cardV]
lemma both {M : Type} [AddCommMonoid M] (hc : IsCode 23 8 6 C) (x : Y) (f : Y → M) :
    (∑ y ∈ L C x, f y) + (∑ y ∈ F C x, f y) = ∑ y ∈ V x, f y := by
  rw [← sum_union disj,partition hc]
lemma overV {M : Type} [AddCommMonoid M] (x : Y) (f : Y → M) (e : f x = 0) :
    (∑ y ∈ V x, f y) = ∑ y, f y := by
  exact (sum_subset (subset_univ _) (by intro y _ n; rw [inV,not_not] at n; exact n ▸ e))
lemma totalD (hc : IsCode 23 8 6 C) (x : Y) : (∑ y, D C x y) + 5 * deg C {x} = 110 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  have t := deficit hc h2 (A:={x}) (h:=1) (by simp)
  simp_rw [Finset.pair_comm _ x] at t
  rw [← overV x _ (by simp [D])]
  have e : (∑ y ∈ V x, D C x y) = ∑ y ∈ V x, (5 - deg C {x,y}) :=
    sum_congr rfl (fun y a => ite_eq_right (inV.mp a))
  rw [e,Nat.mul_comm 5]; exact t
lemma LsumD (C : Code) (x : Y) : (∑ y ∈ L C x, D C x y) = ∑ y, D C x y := by
  apply sum_subset (subset_univ _)
  intro y _ n; rw [inL] at n;omega
lemma totalU (hc : IsCode 23 8 6 C) (e : x ≠ y) :
    (∑ z, U C x y z) = 1 + 4 * D C x y := by
  have := Urow hc e; rw [D,ite_eq_right e];omega
lemma splitU (hc : IsCode 23 8 6 C) (e : x ≠ y) :
    (∑ z ∈ L C x, U C x y z) + h C x y = 1 + 4 * D C x y := by
  rw [h,both hc,overV x _ (by simp [U]),totalU hc e]
end Rook

-- Local
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
lemma fullLimit (hc : IsCode 23 8 6 C) (x : Y) : (F C x).card ≤ deg C {x} := by
  have b : ∑ y ∈ L C x, D C x y ≤ ∑ _y ∈ L C x, 5 := by
    apply sum_le_sum
    intro y _; unfold D; split <;> omega
  have t := totalD hc x
  have s := sizes hc x
  rw [sum_const,smul_eq_mul,LsumD] at b
  omega
lemma fullD (m : y ∈ F C x) : D C x y = 0 := by simp [D,(inF.mp m).2]
lemma fullU (hc : IsCode 23 8 6 C) (m : y ∈ F C x) : (∑ z, U C x y z) = 1 := by
  rw [totalU hc (inF.mp m).1,fullD m]
lemma iScore_le (hc : IsCode 23 8 6 C) (x : Y) : iScore C x ≤ (F C x).card := by
  unfold iScore
  suffices (∑ y ∈ F C x, h C x y) ≤ ∑ _y ∈ F C x, 1 by simpa using this
  apply sum_le_sum
  intro y m
  have t := splitU hc (inF.mp m).1
  rw [fullD m] at t
  omega
lemma iScore_pos (hc : IsCode 23 8 6 C) (u : iScore C x ≠ 0) :
    deg C {x} ≤ 18 ∧ (16 ≤ deg C {x} → (F C x).card ≤ 6) := by
  obtain ⟨y,m,r⟩ := exists_ne_zero_of_sum_ne_zero u
  obtain ⟨z,n,p⟩ := exists_ne_zero_of_sum_ne_zero r
  unfold U at p
  split at p
  next d =>
    have hole : Hole C x y z := by
      intro W w i j k
      have : 0 < deg C {x,y,z} := card_pos.mpr ⟨W,mem_filter.mpr ⟨w,by simp [insert_subset_iff,i,j,k]⟩⟩
      omega
    exact low hc d.1 d.2.1 d.2.2 hole (inF.mp m).2 (inF.mp n).2
  contradiction
lemma iScore_lim (hc : IsCode 23 8 6 C) (x : Y) : iScore C x ≤ 3*(20-deg C {x}) := by
  by_cases e : iScore C x = 0
  · omega
  have r := iScore_pos hc e
  have s := iScore_le hc x
  have t := fullLimit hc x
  omega
lemma fullUlow (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (m : y ∈ F C x) :
    ∑ z ∈ L C x, U C x y z = 1 := by
  have t := splitU hc (inF.mp m).1
  rw [fullD m] at t
  have p := single_le_sum (f:=h C x) (fun _ _ => Nat.zero_le _) m
  change h C x y ≤ iScore C x at p
  have := iScore_lim hc x
  omega
lemma h_total (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    ∑ y ∈ L C x, h C x y = (F C x).card := by
  unfold h
  rw [sum_comm]
  suffices (∑ z ∈ F C x, ∑ y ∈ L C x, U C x y z) = ∑ _z ∈ F C x, 1 by simpa using this
  apply sum_congr rfl
  intro z m
  simp_rw [flipU (y:=_) (z:=z)]
  exact fullUlow hc a m
lemma sumLL (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    (∑ y ∈ L C x, ∑ z ∈ L C x, U C x y z) + 2 = 2*(L C x).card := by
  have t := sum_congr (s₁:=L C x) rfl fun y m => splitU hc (neqL m)
  rw [sum_add_distrib,h_total hc a,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,LsumD] at t
  have := totalD hc x
  have := sizes hc x
  omega
end Rook

-- Kernel
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1500000
lemma nullInc (a : deg C {x} = 21) :
    ∃ v : Y → ℚ, (∃ i ∈ V x, v i ≠ 0) ∧
      ∀ W ∈ C, x ∈ W → ∑ j ∈ V x, (if j ∈ W then v j else 0) = 0 := by
  let B := C.filter ({x} ⊆ ·)
  let A : (V x → ℚ) →ₗ[ℚ] (B → ℚ) := {
    toFun := fun v W => ∑ j, (if j.val ∈ W.val then v j else 0)
    map_add' := by
      intro v w; funext W; simp only [Pi.add_apply,← sum_add_distrib];
      apply sum_congr rfl; intro j _; split <;> simp
    map_smul' := by
      intro r v; funext W; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum];
      apply sum_congr rfl; intro j _; split <;> simp }
  have k : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe,Fintype.card_coe,cardV]
    change deg C {x} < 22;omega)
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  let v := fun j => if m : j ∈ V x then u ⟨j,m⟩ else 0
  refine ⟨v,?_,?_⟩
  · by_contra! eq
    apply nu; funext i; simpa [v,i.property] using eq _ i.property
  intro W w m
  let l : B := ⟨W,mem_filter.mpr ⟨w,by simp [m]⟩⟩
  rw [← sum_coe_sort]
  have h := congrFun (LinearMap.mem_ker.mp hu) l
  change (∑ j : V x, (if j.val ∈ W then u j else 0)) = 0 at h
  simpa [v] using h
lemma gramInc {v : Y → ℚ} (t : ∀ W ∈ C, x ∈ W → ∑ j ∈ V x, (if j ∈ W then v j else 0) = 0)
    (y : Y) : ∑ z ∈ V x, (deg C {x,y,z} : ℚ) * v z = 0 := by
  let B := C.filter ({x,y} ⊆ ·)
  have aux : (∑ W ∈ B, ∑ j ∈ V x, (if j ∈ W then v j else 0)) = 0 := by
    apply sum_eq_zero;intro W m
    obtain ⟨w,p⟩ := mem_filter.mp m
    exact t W w (p (by simp))
  rw [sum_comm] at aux
  refine Eq.trans (sum_congr rfl ?_) aux
  intro z _
  have e : B.filter (z ∈ ·) = C.filter ({x,y,z} ⊆ ·) := by
    ext; simp [B,insert_subset_iff]; tauto
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]; rfl

lemma gramEntry (hc : IsCode 23 8 6 C) (p : y ∈ V x) (q : z ∈ V x) :
    (deg C {x,y,z} : ℚ) = 1 + (if z = y then 4 - (D C x y : ℚ) else 0) - U C x y z := by
  have e := inV.mp p
  have f := inV.mp q
  by_cases t : z = y
  · subst z
    have d : deg C {x,y} + D C x y = 5 := by
      rw [D,ite_eq_right e];have := two hc e;omega
    have d' : (deg C {x,y} : ℚ) + D C x y = 5 := by exact_mod_cast d
    simp [U]; linarith
  have h3 : Cap C 3 1 := pack hc (by decide)
  have u := h3 {x,y,z} (by simp [e,f,Ne.symm t])
  have d : deg C {x,y,z} + U C x y z = 1 := by simp [U,e,f,Ne.symm t]; omega
  have d' : (deg C {x,y,z} : ℚ) + U C x y z = 1 := by exact_mod_cast d
  rw [ite_eq_right t];linarith

lemma kernel (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    ∃ v : Y → ℚ, (∃ i ∈ V x, v i ≠ 0) ∧
      ∀ y ∈ V x, (∑ z ∈ V x, (U C x y z : ℚ)*v z) =
        (4-(D C x y : ℚ))*v y + ∑ z ∈ V x, v z := by
  obtain ⟨v,hn,t⟩ := nullInc a
  refine ⟨v,hn,?_⟩
  intro y m
  have aux := gramInc t y
  have e : (∑ z ∈ V x, (deg C {x,y,z} : ℚ) * v z) =
      ∑ z ∈ V x, (v z + (if z = y then (4 - (D C x y : ℚ))*v y else 0) - (U C x y z : ℚ)*v z) := by
    apply sum_congr rfl
    intro z n; rw [gramEntry hc m n]; by_cases b : z = y
    · subst z; simp; ring
    simp [b]; ring
  rw [e,sum_sub_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left m] at aux
  linarith
end Rook

-- Reduce
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y} {v : Y → ℚ}
set_option maxHeartbeats 1500000

def Ker (C : Code) (x : Y) (v : Y → ℚ) := ∀ y ∈ V x,
    (∑ z ∈ V x, (U C x y z : ℚ)*v z) = (4-(D C x y : ℚ))*v y + ∑ z ∈ V x, v z

lemma fullEq (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v)
    (m : y ∈ F C x) : (∑ z ∈ L C x, (U C x y z : ℚ)*v z) = 4*v y + ∑ z ∈ V x, v z := by
  have aux := kv y (inV.mpr (inF.mp m).1)
  rw [← both hc,fullD m,Nat.cast_zero,sub_zero] at aux
  have hz : (∑ z ∈ F C x, (U C x y z : ℚ)*v z) = 0 := by
    apply sum_eq_zero
    intro z n
    have t := splitU hc (inF.mp m).1
    rw [fullD m,fullUlow hc a m] at t
    have u := single_le_sum (f:=U C x y) (fun _ _ => Nat.zero_le _) n
    unfold h at t
    rw [show U C x y z = 0 by omega,Nat.cast_zero,zero_mul]
  rw [hz,add_zero] at aux
  exact aux
lemma totalEq (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v) :
    (∑ z ∈ L C x, (4 + (h C x z : ℚ))*v z) = (26-(L C x).card : ℚ)*(∑ z ∈ V x, v z) := by
  have t := sum_congr (s₁:=F C x) rfl fun y m => fullEq hc a kv m
  rw [sum_comm,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at t
  have e : (∑ z ∈ L C x, (4 + (h C x z : ℚ))*v z) = 4*(∑ z ∈ L C x, v z) +
      ∑ z ∈ L C x, ∑ y ∈ F C x, (U C x y z : ℚ)*v z := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro z _
    simp_rw [← sum_mul,flipU (z:=z)]
    simp [h,add_mul]
  have s : ((L C x).card : ℚ) + (F C x).card = 22 := by exact_mod_cast sizes hc x
  rw [e,t]
  linear_combination 4*(both hc x v) + (∑ z ∈ V x, v z)*s

lemma fullVal (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v)
    (m : y ∈ L C x) (n : z ∈ F C x) (u : U C x y z ≠ 0) :
    v y = 4*v z + ∑ j ∈ V x, v j := by
  rw [flipU] at u
  have t := fullEq hc a kv n
  rw [sum_eq_single_of_mem y m] at t
  · have := leU (C:=C) (x:=x) (y:=z) (z:=y)
    rw [show U C x z y = 1 by omega,Nat.cast_one,one_mul] at t; exact t
  intro j p e
  have r := add_sum_erase _ (U C x z) m
  rw [fullUlow hc a n] at r
  have b := single_le_sum (f:=U C x z) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨e,p⟩)
  rw [show U C x z j = 0 by omega,Nat.cast_zero,zero_mul]
lemma lowEq (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v)
    (m : y ∈ L C x) : (16-4*(D C x y : ℚ)-h C x y)*v y -
      4*(∑ z ∈ L C x, (U C x y z : ℚ)*v z) + (4+(h C x y : ℚ))*(∑ z ∈ V x, v z) = 0 := by
  have e : 4*(∑ z ∈ F C x, (U C x y z : ℚ)*v z) =
      (h C x y : ℚ)*(v y - ∑ j ∈ V x, v j) := by
    rw [mul_sum,h,Nat.cast_sum,sum_mul]
    apply sum_congr rfl; intro z n
    by_cases u : U C x y z = 0
    · simp [u]
    rw [fullVal hc a kv m n u]; ring
  have t := kv y (inV.mpr (neqL m))
  rw [← both hc] at t
  linear_combination e - 4*t
lemma lowNZ (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v)
    (hn : ∃ i ∈ V x, v i ≠ 0) : ∃ i ∈ L C x, v i ≠ 0 := by
  by_contra! hz
  have t := totalEq hc a kv
  rw [sum_eq_zero (fun i m => by rw [hz i m,mul_zero])] at t
  have pos : 0 < 26-((L C x).card : ℚ) := by
    have s := sizes hc x
    have : (L C x).card < 26 := by omega
    exact sub_pos.mpr (by exact_mod_cast this)
  have r := (mul_eq_zero.mp t.symm).resolve_left pos.ne'
  obtain ⟨i,m,u⟩ := hn
  rw [← partition hc] at m
  rcases mem_union.mp m with m|m
  · exact u (hz i m)
  have b := fullEq hc a kv m
  rw [sum_eq_zero (fun j p => by rw [hz j p,mul_zero]),r] at b
  apply u;linarith
end Rook

end

section
-- Gauss23

-- Gauss
namespace Rook
open Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

def piv : (k : ℕ) → (Fin k → Fin k → ℤ) → Bool
| 0, _ => true
| n+1, M => (M 0 0 != 0) && piv n (fun i j => M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ)

variable {k : ℕ}
def H (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) (i : Fin k) := 1+4*d i-∑ j, G i j
def N (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) (i j : Fin k) : ℤ :=
  ((if i = j then 16-4*(d i : ℤ)-H d G i else 0)-4*G i j) * (26-k) + (4+H d G i : ℤ)*(4+H d G j : ℤ)

def nice (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) :=
 k ≤ 4 ∧ ∀ i, H d G i + 1 ≥ 4*d i ∧ (2 ≤ d i → H d G i ≥ 8) ∧ (k = 4 → 2 ≤ d i → H d G i ≥ 9)

def test (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) : Prop :=
 (∑ i, d i) = 5 → (∑ i, ∑ j, G i j) + 2 = 2*k → piv k (N d G) = true ∨ nice d G
instance (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) : Decidable (test d G) := by unfold test nice; infer_instance
lemma check5 : ∀ (b0 b1 b2 b3 b4 : Fin 1) (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Fin 2), test (k:=5)
  ![b0.val + 1, b1.val + 1, b2.val + 1, b3.val + 1, b4.val + 1]
  ![![0, a01.val, a02.val, a03.val, a04.val],
    ![a01.val, 0, a12.val, a13.val, a14.val],
    ![a02.val, a12.val, 0, a23.val, a24.val],
    ![a03.val, a13.val, a23.val, 0, a34.val],
    ![a04.val, a14.val, a24.val, a34.val, 0]] := by decide +kernel
lemma check4 : ∀ (b0 b1 b2 b3 : Fin 2) (a01 a02 a03 a12 a13 a23 : Fin 2), test (k:=4)
  ![b0.val + 1, b1.val + 1, b2.val + 1, b3.val + 1]
  ![![0, a01.val, a02.val, a03.val],
    ![a01.val, 0, a12.val, a13.val],
    ![a02.val, a12.val, 0, a23.val],
    ![a03.val, a13.val, a23.val, 0]] := by decide +kernel
lemma check3 : ∀ (b0 b1 b2 : Fin 3) (a01 a02 a12 : Fin 2), test (k:=3)
  ![b0.val + 1, b1.val + 1, b2.val + 1]
  ![![0, a01.val, a02.val],
    ![a01.val, 0, a12.val],
    ![a02.val, a12.val, 0]] := by decide +kernel
end Rook

end

section
-- Bound23


-- Pivot
namespace Rook
open Finset
set_option maxHeartbeats 2000000
lemma nonsing {k : ℕ} (M : Fin k → Fin k → ℤ) (hv : piv k M = true)
    (v : Fin k → ℚ) (h : ∀ i, (∑ j, (M i j : ℚ)*v j) = 0) : ∀ i, v i = 0 := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    simp only [piv,Bool.and_eq_true,bne_iff_ne] at hv
    simp_rw [Fin.sum_univ_succ] at h
    have tail := ih _ hv.2 (fun j => v j.succ) (by
      intro i
      simp only [Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      linear_combination (M 0 0 : ℚ)*(h i.succ) - (M i.succ 0 : ℚ)*(h 0))
    intro i
    refine Fin.cases ?_ tail i
    have hz : (M 0 0 : ℚ) ≠ 0 := by exact_mod_cast hv.1
    simpa [tail,hz] using h 0

lemma classify {k : ℕ} (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ)
    (hd : (∑ i, d i) = 5) (hp : ∀ i, 1 ≤ d i)
    (hg : (∑ i, ∑ j, G i j) + 2 = 2*k) (hb : ∀ i j, G i j ≤ 1)
    (hs : ∀ i j, G i j = G j i) (hz : ∀ i, G i i = 0)
    (v : Fin k → ℚ) (hn : ∃ i, v i ≠ 0) (hv : ∀ i, (∑ j, (N d G i j : ℚ)*v j) = 0) : nice d G := by
  have hk : k ≤ 5 := by
    have := sum_le_sum (s:=univ) (fun i _ => hp i)
    simpa [hd] using this
  have bd (i) : d i - 1 < 6-k := by
    have q := sum_le_sum (s:=univ.erase i) (fun j _ => hp j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id,mul_one] at q
    have t := add_sum_erase univ d (mem_univ i)
    have := hp i
    omega
  by_cases small : k ≤ 2
  · refine ⟨by omega, fun i => ?_⟩
    have t := sum_le_sum (s:=univ.erase i) (fun j _ => hb i j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id,mul_one] at t
    have q := add_sum_erase univ (G i) (mem_univ i)
    rw [hz] at q
    have := hp i
    unfold H
    omega
  suffices test d G by
    rcases this hd hg with he|he
    · obtain ⟨i,u⟩ := hn; exact (u (nonsing _ he v hv i)).elim
    exact he
  let b : Fin k → Fin (6-k) := fun i => ⟨d i-1, bd i⟩
  let a : Fin k → Fin k → Fin 2 := fun i j => ⟨G i j, Nat.lt_succ_of_le (hb i j)⟩
  have u (i) : (b i).val+1=d i := Nat.sub_add_cancel (hp i)
  have l (i j) : (a i j).val = G i j := rfl
  have : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl|rfl|rfl
  · have chk := check3 (b 0) (b 1) (b 2) (a 0 1) (a 0 2) (a 1 2)
    simp only [u,l] at chk
    convert chk using 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _
  · have chk := check4 (b 0) (b 1) (b 2) (b 3) (a 0 1) (a 0 2) (a 0 3) (a 1 2) (a 1 3) (a 2 3)
    simp only [u,l] at chk
    convert chk using 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _
  · have chk := check5 (b 0) (b 1) (b 2) (b 3) (b 4) (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)
    simp only [u,l] at chk
    convert chk using 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _
end Rook

-- Sat
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y} {v : Y → ℚ}
set_option maxHeartbeats 2500000
lemma mulN {k : ℕ} (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) (w : Fin k → ℚ) (i : Fin k) :
    (∑ j, (N d G i j : ℚ)*w j) =
      ((16-4*(d i : ℚ)-H d G i)*w i - 4*∑ j, (G i j : ℚ)*w j) * (26-k) +
      (4+(H d G i : ℚ))*(∑ j, (4+(H d G j : ℚ))*w j) := by
  let diag := (16-4*(d i : ℚ)-H d G i)*w i
  have e : (16-4*(d i : ℚ)-H d G i)*w i = ∑ j, if i = j then diag else 0 := by simp [diag]
  rw [e,mul_sum,← sum_sub_distrib,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro j _
  unfold N
  by_cases b : i = j
  · subst j; simp [diag];push_cast;ring
  simp [b]; push_cast;ring

lemma overL {M : Type} [AddCommMonoid M] {k : ℕ} (e : Fin k ≃ L C x) (f : Y → M) :
    (∑ i, f (e i).val) = ∑ y ∈ L C x, f y := by
  conv_rhs => rw [← sum_coe_sort]
  exact e.sum_comp (fun j => f j.val)
lemma saturated (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    (L C x).card ≤ 4 ∧ ∀ y ∈ L C x, h C x y + 1 ≥ 4*D C x y ∧
      (2 ≤ D C x y → h C x y ≥ 8) ∧ ((L C x).card = 4 → 2 ≤ D C x y → h C x y ≥ 9) := by
  obtain ⟨v,hn,kv⟩ := kernel hc a
  let k := (L C x).card
  let e : Fin k ≃ L C x := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let f := fun i => (e i).val
  let d := fun i => D C x (f i)
  let G := fun i j => U C x (f i) (f j)
  let w := fun i => v (f i)
  have mem (i) : f i ∈ L C x := (e i).property
  have onto (y) (m : y ∈ L C x) : ∃ i, f i = y := by
    obtain ⟨i,q⟩ := e.surjective ⟨y,m⟩;exact ⟨i,congrArg Subtype.val q⟩
  have hEq (i) : H d G i = h C x (f i) := by
    have b := splitU hc (neqL (mem i))
    rw [H,show (∑ j, G i j) = ∑ y ∈ L C x, U C x (f i) y from overL e (U C x (f i))]
    unfold d;omega
  have t : nice d G := by
    refine classify d G ?_ ?_ ?_ ?_ ?_ ?_ w ?_ ?_
    rotate_left 6
    · obtain ⟨i,m,r⟩ := lowNZ hc a kv hn
      obtain ⟨j,rfl⟩ := onto i m
      exact ⟨j,r⟩
    · intro i
      rw [mulN]
      simp_rw [hEq]
      rw [show (∑ j, (4 + (h C x (f j) : ℚ)) * w j) =
          ∑ y ∈ L C x, (4 + (h C x y : ℚ))*v y from overL e (fun y => (4+(h C x y : ℚ))*v y),
        totalEq hc a kv,
        show (∑ j, (G i j : ℚ)*w j) = (∑ y ∈ L C x, (U C x (f i) y : ℚ)*v y) from
          overL e (fun y => (U C x (f i) y : ℚ)*v y)]
      unfold d w k
      linear_combination (26-((L C x).card : ℚ))*(lowEq hc a kv (mem i))
    · rw [show (∑ i, d i) = ∑ y ∈ L C x, D C x y from overL e (D C x),LsumD]
      have := totalD hc x;omega
    · exact fun i => inL.mp (mem i)
    · have r (i) : (∑ j, G i j) = ∑ y ∈ L C x, U C x (f i) y := overL e (U C x (f i))
      simp_rw [r]
      rw [show (∑ i, ∑ y ∈ L C x, U C x (f i) y) = ∑ z ∈ L C x, ∑ y ∈ L C x, U C x z y from
        overL e (fun z => ∑ y ∈ L C x, U C x z y)]
      exact sumLL hc a
    · exact fun i j => leU
    · exact fun i j => flipU
    · intro i;simp [G,U]
  refine ⟨t.1,?_⟩
  intro y m;obtain ⟨i,rfl⟩ := onto y m
  rw [← hEq];exact t.2 i
end Rook

-- Income
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
def I (C : Code) (x y : Y) := ∑ z ∈ F C x ∩ F C y, U C x y z
def income (C : Code) (y : Y) := ∑ x, I C x y
lemma cyc (f : Y → Y → Y → ℕ) :
    ∑ x, ∑ y, ∑ z, f y z x = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
lemma I_sum (C : Code) : ∑ y, income C y = ∑ z, iScore C z := by
  unfold income I iScore h
  rw [sum_comm]
  have u (x y) : (∑ z ∈ F C x ∩ F C y, U C x y z) =
      ∑ z, if x ∈ F C z then (if y ∈ F C z then U C z x y else 0) else 0 := by
    rw [show F C x ∩ F C y = univ.filter (fun z => x ∈ F C z ∧ y ∈ F C z) by
      ext z; simp only [mem_inter,mem_filter,mem_univ,true_and];rw [swapF,swapF (x:=y)],sum_filter]
    apply sum_congr rfl;intro z _
    rw [rot (x:=z)]
    split_ifs <;> tauto
  simp_rw [u]
  rw [←cyc (fun x y z => if x ∈ F C z then (if y ∈ F C z then U C z x y else 0) else 0)]
  apply sum_congr rfl;intro z _
  conv_rhs => rw [show F C z = univ.filter (fun x => x ∈ F C z) by ext;simp,sum_filter]
  apply sum_congr rfl;intro x _
  by_cases n : x ∈ F C z
  · simp [n,← sum_filter]
  simp [n]
lemma h_add (hc : IsCode 23 8 6 C) (e : x ≠ y) :
    h C x y + h C y x ≤ 1 + 4*D C x y + I C x y := by
  unfold h I
  simp_rw [swapU (x:=y) (y:=x)]
  rw [← sum_union_inter, ← totalU hc e]
  exact Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ _)) _
lemma h_bnd (hc : IsCode 23 8 6 C) (m : y ∈ L C x) :
    h C x y + 1 ≤ (L C y).card + I C x y := by
  let S := F C x \ F C y
  have t : S ⊆ (L C y).erase x := by
    intro z n
    obtain ⟨p,q⟩ := mem_sdiff.mp n
    refine mem_erase.mpr ⟨(inF.mp p).1.symm,?_⟩
    have r : z ∈ L C y ∪ F C y := by
      rw [partition hc,inV]; rintro rfl;exact disjoint_left.mp disj m p
    exact (mem_union.mp r).resolve_right q
  have u := card_le_card t
  rw [card_erase_of_mem (swapL.mp m)] at u
  have v : 0 < (L C y).card := card_pos.mpr ⟨x,swapL.mp m⟩
  have w : ∑ z ∈ S, U C x y z ≤ ∑ _z ∈ S, 1 := sum_le_sum fun z _ => leU
  rw [sum_const,smul_eq_mul,mul_one] at w
  have r : (∑ z ∈ S, U C x y z) + I C x y = h C x y := by
    unfold I h
    rw [← sum_union (by unfold S; exact disjoint_left.mpr fun z a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2)]
    congr 1;ext z;simp [S]
  omega

def A (C : Code) (x : Y) := 20-deg C {x}
def ns (C : Code) (x : Y) : ℕ := if deg C {x} = 21 then 0 else 1
lemma T1 (hc : IsCode 23 8 6 C) (x : Y) : ns C x + A C x + deg C {x} = 21 := by
  have := cap1 hc x; unfold ns A;split <;> omega
lemma eqD (hc : IsCode 23 8 6 C) (x : Y) :
    (∑ y, D C x y) = 5 + 5*ns C x + 5*A C x := by
  have := totalD hc x; have := T1 hc x; omega
lemma satI (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (b : deg C {y} = 21) :
    D C x y ≤ I C x y := by
  by_cases m : y ∈ L C x
  · have t := h_add hc (neqL m)
    have u := ((saturated hc a).2 y m).1
    have v := ((saturated hc b).2 x (swapL.mp m)).1
    rw [swapD] at v
    have := inL.mp m;omega
  rw [inL] at m;omega
end Rook

-- Boot
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
lemma D_transfer (hc : IsCode 23 8 6 C) (x y : Y) :
    D C x y ≤ ns C x * D C x y + ns C y * D C y x + I C x y := by
  unfold ns;rw [swapD (x:=y)]
  split_ifs with a b
  · simpa using satI hc a b
  all_goals omega
lemma D_used (hc : IsCode 23 8 6 C) (x : Y) :
    (∑ y, ns C x * D C x y) ≤ 10*ns C x + 5*A C x := by
  rw [←mul_sum,eqD hc];unfold ns; split <;> omega
lemma budget (hc : IsCode 23 8 6 C) (q : 79 ≤ C.card) :
    (∑ x, ns C x) + (∑ x, A C x) ≤ 9 := by
  have s := SmallLeave.count hc (A:=∅) (h:=0) (by simp)
  simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg]] at s
  have b := sum_congr (s₁:=univ) rfl fun x _ => T1 hc x
  rw [sum_add_distrib,sum_add_distrib,s,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
  omega
lemma A_total (hc : IsCode 23 8 6 C) (q : 79 ≤ C.card) : (∑ x, A C x) ≤ 2 := by
  have t := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => D_transfer hc x y))
  simp only [sum_add_distrib] at t
  rw [sum_comm (f:=fun _x y => ns C y * D C y _x),sum_comm (f:=I C),show (∑ y, ∑ x, I C x y) = _ from I_sum C] at t
  simp_rw [eqD hc] at t
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←mul_sum,←mul_sum] at t
  have u := sum_le_sum (s:=univ) fun x _ => D_used hc x
  rw [sum_add_distrib,← mul_sum,← mul_sum] at u
  have v : (∑ x, iScore C x) ≤ ∑ x, 3*A C x := sum_le_sum fun x _ => iScore_lim hc x
  rw [← mul_sum] at v
  have := budget hc q
  omega
lemma A_lim (hc : IsCode 23 8 6 C) (q : 79 ≤ C.card) (x : Y) : A C x ≤ 2 :=
  (single_le_sum (f:=A C) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans (A_total hc q)
end Rook

-- Pay
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
def pay (C : Code) (x y : Y) : ℕ :=
  if deg C {x} = 21 ∧ 2 ≤ D C x y then if h C x y = 8 then 1 else 2 else 0
lemma paid (hc : IsCode 23 8 6 C) (x : Y) : 2 ≤ 2*ns C x + ∑ y, pay C x y := by
  unfold ns
  split
  next a =>
    simp only [mul_zero,zero_add]
    by_contra! t
    obtain ⟨k,b⟩ := saturated hc a
    have s : (∑ y ∈ L C x, pay C x y) ≤ ∑ y, pay C x y := sum_le_sum_of_subset (subset_univ _)
    have l : ∑ y ∈ L C x, D C x y ≤ ∑ y ∈ L C x,
        (1 + (if (L C x).card = 4 then 0 else pay C x y)) := by
      apply sum_le_sum
      intro y m
      have := single_le_sum (f:=pay C x) (fun _ _ => Nat.zero_le _) (mem_univ y)
      obtain ⟨r,_,v⟩ := b y m
      unfold pay at *
      split_ifs at * <;> omega
    rw [LsumD,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at l
    have := totalD hc x
    by_cases e : (L C x).card = 4
    · simp [e] at l; omega
    simp only [e,ite_false] at l; omega
  omega
lemma p_hi (hc : IsCode 23 8 6 C) (p : pay C x y ≠ 0) :
    deg C {x} = 21 ∧ 2 ≤ D C x y ∧ y ∈ L C x ∧ pay C x y + 7 ≤ h C x y ∧ pay C x y ≤ 2 := by
  unfold pay at p ⊢
  split at p
  next u =>
    have m : y ∈ L C x := inL.mpr (by omega)
    have := ((saturated hc u.1).2 y m).2.1 u.2
    refine ⟨u.1,u.2,m,?_⟩
    split_ifs at * <;> omega
  contradiction
lemma rec_card (hc : IsCode 23 8 6 C) (y : Y) :
    (∑ x, pay C x y) ≤ 2*(L C y).card ∧
    (∑ x, pay C x y) + 2*(L C y).card ≤ 2*(5 + 5*ns C y + 5*A C y) := by
  have e : (∑ x ∈ L C y, pay C x y) = ∑ x, pay C x y := by
    apply sum_subset (subset_univ _)
    intro x _ m;by_contra t;exact m (swapL.mp (p_hi hc t).2.2.1)
  have u : (∑ x ∈ L C y, pay C x y) ≤ ∑ _x ∈ L C y, 2 := by
    apply sum_le_sum
    intro x _; unfold pay;split_ifs <;> omega
  have v : (∑ x ∈ L C y, (pay C x y+2)) ≤ ∑ x ∈ L C y, 2*D C y x := by
    apply sum_le_sum
    intro x m
    have := inL.mp m
    rw [swapD] at this ⊢
    unfold pay;split_ifs <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,LsumD,eqD hc,e] at v
  rw [sum_const,smul_eq_mul,e] at u
  omega
end Rook

-- Rec
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
lemma rec_low (hc : IsCode 23 8 6 C) (b : (L C y).card ≤ 8) :
    (∑ x, pay C x y) ≤ 2*income C y := by
  rw [income,mul_sum]
  apply sum_le_sum;intro x _
  by_cases p : pay C x y = 0
  · omega
  obtain ⟨_,_,m,w,_⟩ := p_hi hc p
  have := h_bnd hc m; omega
lemma rec_nine (hc : IsCode 23 8 6 C) (b : (L C y).card = 9) :
    (∑ x, pay C x y) + (L C y).card ≤ 5 + 5*ns C y + 5*A C y + income C y := by
  have e : (∑ x ∈ L C y, pay C x y) = ∑ x, pay C x y := by
    apply sum_subset (subset_univ _)
    intro x _ m;by_contra t;exact m (swapL.mp (p_hi hc t).2.2.1)
  have v : (∑ x ∈ L C y, (pay C x y+1)) ≤ ∑ x ∈ L C y, (D C y x+I C x y) := by
    apply sum_le_sum
    intro x m
    have := inL.mp m
    by_cases p : pay C x y = 0
    · omega
    obtain ⟨_,d,n,w,_⟩ := p_hi hc p
    have := h_bnd hc n
    rw [swapD];omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_add_distrib,LsumD,eqD hc,e] at v
  exact v.trans (Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _)
lemma receive (hc : IsCode 23 8 6 C) (q : 79 ≤ C.card) (y : Y) :
    (∑ x, pay C x y) + 2*iScore C y ≤ ns C y + 11*A C y + 2*income C y := by
  obtain ⟨u,v⟩ := rec_card hc y
  have b := A_lim hc q y
  have l := iScore_lim hc y
  change _ ≤ 3*A C y at l
  have a := T1 hc y
  by_cases r : iScore C y ≠ 0
  · obtain ⟨d,f⟩ := iScore_pos hc r
    have := sizes hc y
    have t : ns C y ≤ 1 := by unfold ns; split <;> omega
    omega
  by_cases e : (L C y).card ≤ 8
  · have := rec_low hc e;omega
  have t : ns C y ≤ 1 := by unfold ns; split <;> omega
  by_cases g : (L C y).card = 9
  · have := rec_nine hc g;omega
  omega

theorem bound : UpperBound 23 8 6 78 := by
  intro C hc
  by_contra! q
  have t := budget hc q
  have u := sum_le_sum (s:=univ) fun x _ => paid hc x
  have v := sum_le_sum (s:=univ) fun y _ => receive hc q y
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,←mul_sum,sum_comm (f:=pay C)] at u
  simp only [sum_add_distrib,← mul_sum,I_sum] at v
  have g : (∑ x, A C x) ≤ 2 := A_total hc q
  omega
end Rook

end

section
-- ArcMask23

open Finset
namespace Rook

def mask (w : Word) : ℕ := ∑ x ∈ w, 2 ^ x.val

lemma mask_aux (w : Word) (n : ℕ) (hw : ∀ x ∈ w, x.val < n) :
    mask w < 2^n ∧ ∀ i : ℕ, (mask w).testBit i = true ↔ ∃ x ∈ w, x.val = i := by
  induction n generalizing w with
  | zero =>
    have : w = ∅ := eq_empty_of_forall_notMem fun x h => Nat.not_lt_zero _ (hw x h)
    simp [this,mask]
  | succ n ih =>
    by_cases h : ∃ x ∈ w, x.val = n
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨lt,b⟩ := ih (w.erase x) (by
        intro y hy
        obtain ⟨ne,e⟩ := mem_erase.mp hy
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (hw y e)) (fun eq => ne (Fin.ext eq)))
      have em : mask w = 2^x.val + mask (w.erase x) := by
        unfold mask; exact (add_sum_erase _ _ hx).symm
      rw [em]
      constructor
      · rw [pow_succ]; omega
      · intro i
        rw [show 2^x.val + mask (w.erase x) = 2^x.val ||| mask (w.erase x) by
          simpa using Nat.two_pow_add_eq_or_of_lt lt 1]
        simp only [Nat.testBit_or, Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,b,mem_erase]
        grind
    · obtain ⟨lt,b⟩ := ih w (by intro y hy; have := hw y hy; have ne : y.val ≠ n := fun e => h ⟨y,hy,e⟩; omega)
      exact ⟨lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),b⟩

lemma mask_iff (w : Word) (i : ℕ) : (mask w).testBit i = true ↔ ∃ x ∈ w, x.val = i :=
  (mask_aux w 23 (fun x _ => x.isLt)).2 i

lemma bit_mask (w : Word) (x : Y) : (mask w).testBit x.val = true ↔ x ∈ w := by
  rw [mask_iff]; simp [Fin.val_inj]

lemma mask_sub (a b : Word) : mask a &&& mask b = mask a ↔ a ⊆ b := by
  constructor
  · intro h x hx
    have t := (bit_mask a x).mpr hx
    apply (bit_mask b x).mp
    rw [← h,Nat.testBit_and] at t
    exact (Bool.and_eq_true _ _ |>.mp t).2
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases p : (mask a).testBit i = true
    · obtain ⟨x,hx,rfl⟩ := (mask_iff _ _).mp p
      simp [p,(bit_mask b x).mpr (h hx)]
    · simp [p]
end Rook

end

section
-- ArcCheck23

open Finset
namespace Rook
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def allowPair (i j : ℕ) : List ℕ → ℕ
| [] => 4194303
| v :: vs => if (v >>> i)%2 == 1 && (v >>> j)%2 == 1 then
             allowPair i j vs &&& (4194303 ^^^ v) else allowPair i j vs

def allowNext (ms : List ℕ) (i : ℕ) : List ℕ → ℕ
| [] => 4194303
| j :: l => allowPair i j ms &&& allowNext ms i l

def arcScan (ms arcs : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
| 0, k, _, t, _ => k != 0 || arcs.contains t
| n+1, k, m, t, l =>
    if k == 0 then arcs.contains t else if m == 0 || n+1 < k then true else
    arcScan ms arcs n k m t l && ((m >>> n)%2 == 0 ||
      arcScan ms arcs n (k-1) (m &&& allowNext ms n l &&& (2^n-1)) (t+2^n) (n::l))

lemma fullBit {x : ℕ} (h : x < 22) : (4194303 : ℕ).testBit x = true := by
  change (2^22 - 1 : ℕ).testBit x = true
  generalize 22 = n at *; simp [h]

lemma shiftEq (n k : ℕ) : ((n >>> k)%2 == 1) = n.testBit k := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

lemma allowPair_bit {w : Word} (x y z : Y) (h : x.val < 22) (e : x < y) (f : y < z)
    (hx : x ∈ w) (hy : y ∈ w) (hz : z ∈ w) {ms : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 2) :
    (allowPair y.val z.val ms).testBit x.val = true := by
  induction ms with
  | nil => exact fullBit h
  | cons v vs ih =>
    obtain ⟨a,rfl,ha⟩ := hs v (by simp)
    have p := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    rw [allowPair]
    split
    · next hh =>
        simp only [Bool.and_eq_true,shiftEq,bit_mask] at hh
        have ne : x ∉ a := by
          intro nh
          have sb : ({x,y,z} : Word) ⊆ w ∩ a := by
            simp [insert_subset_iff, hx,hy,hz,nh,hh.1,hh.2]
          have ht := (card_le_card sb).trans ha
          simp [e.ne, f.ne, (e.trans f).ne] at ht
        have q : (mask a).testBit x.val = false := Bool.eq_false_iff.mpr (fun g => ne ((bit_mask _ _).mp g))
        simp [Nat.testBit_and,Nat.testBit_xor,p,fullBit h,q]
    · exact p

lemma allowNext_bit {w : Word} (x y : Y) (h : x.val < 22) (e : x < y)
    (hx : x ∈ w) (hy : y ∈ w) {ms l : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 2)
    (hl : ∀ j ∈ l, ∃ z ∈ w, z.val = j ∧ y < z) :
    (allowNext ms y.val l).testBit x.val = true := by
  induction l with
  | nil => exact fullBit h
  | cons j l ih =>
    obtain ⟨z,hz,rfl,f⟩ := hl j (by simp)
    rw [allowNext, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨allowPair_bit x y z h e f hx hy hz hs, ih fun i hi => hl i (List.mem_cons_of_mem _ hi)⟩

lemma arcScan_aux {w : Word} {ms arcs : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 2)
    (n m t : ℕ) (l : List ℕ) (S : Word) (sb : S ⊆ w) (hn : n ≤ 22)
    (hb : ∀ x ∈ S, x.val < n ∧ m.testBit x.val = true)
    (hl : ∀ j ∈ l, ∃ z ∈ w, z.val = j ∧ n ≤ z.val)
    (ht : t + mask S = mask w)
    (chk : arcScan ms arcs n S.card m t l = true) : mask w ∈ arcs := by
  induction n generalizing S m t l with
  | zero =>
    have h : S = ∅ := eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ (hb _ hx).1
    subst S
    simp [mask] at ht
    rw [show mask w = t from ht.symm]; simpa [arcScan] using chk
  | succ n ih =>
    rw [arcScan] at chk
    split at chk
    · next hh =>
        have h : S = ∅ := by simpa using hh
        subst S; simp [mask] at ht
        rw [show mask w = t from ht.symm]; simpa using chk
    next hnz =>
      split at chk
      · next h =>
          simp at h
          rcases h with hm|hc
          · subst m
            have he : S = ∅ := eq_empty_of_forall_notMem fun x hx => by simpa using (hb _ hx).2
            simp [he] at hnz
          · let p : S → Fin (n+1) := fun i => ⟨i.val.val,(hb _ i.property).1⟩
            have hpi : Function.Injective p := by
              intro i j e; exact Subtype.ext (Fin.ext (congrArg (fun z : Fin (n+1) => z.val) e))
            have := Fintype.card_le_of_injective p hpi
            simp at this; omega
      next =>
        obtain ⟨lo,hi⟩ := Bool.and_eq_true _ _ |>.mp chk
        let y : Y := ⟨n,by omega⟩
        have val : y.val = n := rfl
        by_cases hy : y ∈ S
        · have h1 : (m >>> n)%2 = 1 := by simpa [← shiftEq,val] using (hb _ hy).2
          simp only [h1, Bool.false_or, Nat.reduceBEq] at hi
          have he : (S.erase y).card = S.card-1 := card_erase_of_mem hy
          rw [← he] at hi
          apply ih _ _ _ (S.erase y) ((erase_subset _ _).trans sb) (by omega) _ _ _ hi
          · intro x hx
            obtain ⟨ne,mem⟩ := mem_erase.mp hx
            obtain ⟨lt,bit⟩ := hb x mem
            have xy : x.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => ne (Fin.ext e))
            have ok := allowNext_bit x y (lt_of_lt_of_le lt hn) xy (sb mem) (sb hy) (l:=l) hs (by
              intro j hj
              obtain ⟨z,hz,e,le⟩ := hl j hj
              exact ⟨z,hz,e,le⟩)
            rw [val] at ok
            simp [Nat.testBit_and,bit,ok,xy]
          · intro j hj
            rcases List.mem_cons.mp hj with rfl|hj
            · exact ⟨y,sb hy,rfl,le_rfl⟩
            obtain ⟨z,hz,e,le⟩ := hl j hj
            exact ⟨z,hz,e,by omega⟩
          · have e : mask S = 2^n + mask (S.erase y) := (add_sum_erase S (fun x => 2^x.val) hy).symm
            omega
        · apply ih _ _ _ S sb (by omega) _ _ ht lo
          · intro x hx
            exact ⟨lt_of_le_of_ne (Nat.le_of_lt_succ (hb x hx).1) (fun e => hy ((show x = y from Fin.ext e) ▸ hx)),(hb x hx).2⟩
          · intro j hj
            obtain ⟨z,hz,e,le⟩ := hl j hj
            exact ⟨z,hz,e,by omega⟩

lemma arcScan_sound {w : Word} {ms arcs : List ℕ} {model : Code}
    (hm : ∀ v ∈ ms, ∃ a ∈ model, mask a = v)
    (chk : arcScan ms arcs 22 6 4194303 0 [] = true)
    (h : w.card = 6) (hn : 22 ∉ w) (hw : ∀ a ∈ model, (w ∩ a).card ≤ 2) : mask w ∈ arcs := by
  rw [← h] at chk
  apply arcScan_aux _ _ _ _ _ w (Subset.refl _) le_rfl _ (by simp) (zero_add _) chk
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := hm _ hv
    exact ⟨a,rfl,hw a ha⟩
  · intro x hx
    have ne : x ≠ 22 := fun e => hn (e ▸ hx)
    have lt : x.val < 22 := lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) (fun e => ne (Fin.ext e))
    exact ⟨lt,fullBit lt⟩
end Rook

end

section
-- Model23

namespace Rook
open Finset

def model4 : Code := {{0,2,4,5,6},
  {1,4,13,16,19},
  {1,5,14,17,20},
  {1,6,15,18,21},
  {0,3,7,8,9},
  {2,7,13,17,21},
  {2,8,14,18,19},
  {2,9,15,16,20},
  {0,1,10,11,12},
  {3,10,13,18,20},
  {3,11,14,16,21},
  {3,12,15,17,19},
  {14,15,4,7,10},
  {15,13,5,8,11},
  {13,14,6,9,12},
  {17,18,4,9,11},
  {18,16,5,7,12},
  {16,17,6,8,10},
  {20,21,4,8,12},
  {21,19,5,9,10},
  {19,20,6,7,11}}

end Rook

end

section
-- Arc4


open Finset
namespace Rook
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000

def ms4 : List ℕ := [117, 598034, 1196066, 2392130, 905, 2236548, 803076, 1147396, 7171, 1319944, 2181128, 692232, 50320, 43296, 29248, 395792, 331936, 197952, 3150096, 2623008, 1575104]

def arcs4 : List ℕ := [1198, 1230, 1258, 1310, 1326, 1338, 1446, 1566, 1614, 1626, 1734, 1814, 2206, 2222, 2234, 2334, 2382, 2394, 2454, 2606, 2638, 2666, 2726, 2886, 3244, 3356, 3660, 4254, 4302, 4314, 4398, 4430, 4458, 4550, 4638, 4654, 4666, 4758, 4902, 5324, 5420, 5660, 6300, 6476, 6700, 8426, 8526, 8750, 9442, 9990, 10004, 10318, 10766, 12334, 12558, 14364, 14488, 16590, 16730, 16926, 17486, 17934, 18770, 19078, 19108, 20510, 20622, 21548, 21800, 24591, 32942, 33054, 33338, 33838, 34062, 34846, 34958, 35916, 36424, 37254, 37316, 37426, 40975, 49167, 57351, 57355, 57357, 57358, 65742, 65838, 66154, 66606, 66702, 67974, 67988, 68194, 69710, 69902, 70684, 71192, 77440, 77837, 78085, 78092, 82055, 82115, 82118, 82736, 91141, 91169, 91172, 98347, 99369, 99370, 104528, 106569, 106689, 106696, 114947, 119041, 119042, 131290, 131358, 131662, 132126, 132622, 133198, 133390, 134188, 134312, 135378, 135942, 135972, 139339, 141385, 141386, 144432, 148493, 148997, 149004, 153984, 155673, 155921, 155928, 164103, 164115, 164118, 164576, 172547, 173569, 173570, 182277, 182337, 182340, 196623, 204841, 205345, 205352, 217093, 217105, 217108, 229507, 231553, 231554, 253953, 262302, 262458, 262702, 263474, 263814, 263876, 264238, 264334, 266270, 266766, 268364, 268616, 270800, 270855, 270883, 270886, 278555, 281696, 282649, 282650, 286851, 288897, 288898, 296973, 297093, 297100, 300800, 307205, 307217, 307220, 311337, 311841, 311848, 327695, 337925, 337985, 337988, 344579, 345601, 345602, 360473, 360721, 360728, 385025, 393231, 401667, 405761, 405762, 409673, 409793, 409800, 427013, 427041, 427044, 450561, 458759, 458763, 458765, 458766, 483329, 499713, 507905, 516096, 524462, 524650, 524878, 525390, 525454, 526382, 526862, 527388, 527640, 528738, 529030, 529044, 534541, 535045, 535052, 537984, 540747, 541769, 541770, 546864, 548905, 549025, 549032, 557191, 557219, 557222, 557904, 566277, 566337, 566340, 573955, 576001, 576002, 590861, 590981, 590988, 596736, 639009, 639041, 639072, 655792, 655879, 655939, 655942, 680961, 681985, 683008, 722949, 722977, 722980, 737409, 737793, 737920, 786475, 788521, 788522, 791632, 827521, 827905, 828032, 852041, 852545, 852552, 885761, 886785, 887808, 917635, 918657, 918658, 925729, 925761, 925792, 1048734, 1048910, 1049178, 1049990, 1050020, 1050194, 1050654, 1050894, 1052750, 1052814, 1054764, 1055272, 1057031, 1057091, 1057094, 1057456, 1068800, 1069069, 1069189, 1069196, 1075205, 1075217, 1075220, 1081371, 1083417, 1083418, 1086560, 1089667, 1093761, 1093762, 1097801, 1098049, 1098056, 1114187, 1117232, 1118281, 1118282, 1138817, 1138945, 1139072, 1181709, 1181957, 1181964, 1185408, 1220625, 1220673, 1220688, 1245209, 1245329, 1245336, 1255425, 1257473, 1259520, 1310855, 1310867, 1310870, 1311584, 1361921, 1363969, 1366016, 1376515, 1378561, 1378562, 1392657, 1392705, 1392720, 1445893, 1445953, 1445956, 1474689, 1474817, 1474944, 1572879, 1585157, 1585185, 1585188, 1589273, 1589777, 1589784, 1605891, 1606913, 1606914, 1630209, 1638441, 1638689, 1638696, 1655809, 1658881, 1659904, 1704965, 1704977, 1704980, 1712385, 1712641, 1712896, 1835523, 1839617, 1839618, 1867793, 1867809, 1867824, 2031617, 2097338, 2097454, 2097694, 2098206, 2098446, 2099378, 2099974, 2100036, 2101294, 2101774, 2102348, 2102472, 2105387, 2108496, 2109481, 2109482, 2114016, 2114055, 2114067, 2114070, 2121987, 2123009, 2123010, 2130957, 2131205, 2131212, 2136704, 2138137, 2138641, 2138648, 2150405, 2150433, 2150436, 2162951, 2162979, 2162982, 2163408, 2204673, 2207745, 2208768, 2228251, 2229273, 2229274, 2234464, 2277633, 2277889, 2278144, 2294275, 2298369, 2298370, 2326545, 2326561, 2326576, 2362752, 2363405, 2363909, 2363916, 2383889, 2383905, 2383920, 2425861, 2425873, 2425876, 2433281, 2433537, 2433792, 2490409, 2490657, 2490664, 2507777, 2510849, 2511872, 2621455, 2629705, 2629953, 2629960, 2637955, 2642049, 2642050, 2656261, 2656273, 2656276, 2678785, 2691077, 2691137, 2691140, 2719873, 2720001, 2720128, 2752771, 2754817, 2754818, 2768913, 2768961, 2768976, 2883609, 2883729, 2883736, 2893825, 2895873, 2897920, 3080193, 3145743, 3154435, 3156481, 3156482, 3163141, 3163201, 3163204, 3178537, 3178657, 3178664, 3203073, 3211395, 3212417, 3212418, 3219489, 3219521, 3219552, 3276873, 3277377, 3277384, 3310593, 3311617, 3312640, 3409925, 3409953, 3409956, 3424385, 3424769, 3424896, 3604481, 3670023, 3670027, 3670029, 3670030, 3694593, 3710977, 3719169, 3727360, 3866625, 3997697, 4063233, 4128768]

lemma ms4_ok : ∀ t ∈ ms4, ∃ a ∈ model4, mask a = t := by decide +kernel
lemma arcs4_ok : arcScan ms4 arcs4 22 6 4194303 0 [] := by decide +kernel

theorem arc4 {w : Word} (h : w.card = 6) (hn : 22 ∉ w)
    (hw : ∀ a ∈ model4, (w ∩ a).card ≤ 2) : mask w ∈ arcs4 :=
  arcScan_sound ms4_ok arcs4_ok h hn hw
#print axioms arc4
end Rook

end

section
-- ArcLP23

namespace Rook
open Finset

/-- Score of an arc mask in a dual covering certificate. -/
def lpScore (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (t,c)::cs => (if t &&& a == t then c else 0) + lpScore a cs

def lpCost (cap : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (t,c)::cs => c * cap t + lpCost cap cs

def lpCheck (arcs : List ℕ) (cap : ℕ → ℕ) (U scale : ℕ) (coeff : List (ℕ × ℕ)) : Bool :=
  decide (lpCost cap coeff < scale * (U+1)) &&
  arcs.all fun a => decide (scale ≤ lpScore a coeff)

lemma lpCost_bound {cap : ℕ → ℕ} {C : Code}
    (hcap : ∀ t : ℕ, (C.filter fun w => t &&& mask w = t).card ≤ cap t)
    (coeff : List (ℕ × ℕ)) :
    (∑ w ∈ C, lpScore (mask w) coeff) ≤ lpCost cap coeff := by
  induction coeff with
  | nil => simp [lpScore, lpCost]
  | cons tc cs ih =>
    obtain ⟨t,c⟩ := tc
    simp only [lpScore,lpCost,beq_iff_eq,sum_add_distrib]
    refine Nat.add_le_add ?_ ih
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (hcap _)

theorem lpSound {arcs : List ℕ} {cap : ℕ → ℕ} {U scale : ℕ} {coeff : List (ℕ × ℕ)} {C : Code}
    (hc : ∀ w ∈ C, mask w ∈ arcs)
    (hcap : ∀ t : ℕ, (C.filter fun w => t &&& mask w = t).card ≤ cap t)
    (chk : lpCheck arcs cap U scale coeff = true) : C.card ≤ U := by
  simp only [lpCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
  have lo : (∑ _w ∈ C, scale) ≤ ∑ w ∈ C, lpScore (mask w) coeff :=
    sum_le_sum fun w hw => chk.2 _ (hc w hw)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at lo
  have lt := lt_of_le_of_lt (le_trans lo (lpCost_bound hcap coeff)) chk.1
  by_contra! hn
  exact lt.not_ge (Nat.mul_le_mul_left scale hn)

end Rook

end

section
-- Cap4


open CWBounds Finset Function SmallLeave
namespace Rook
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000

def bits4 (t : ℕ) : Word := univ.filter (fun i => t.testBit i.val)
def degMax (r : ℕ) : ℕ := if r = 1 then 21 else if r = 2 then 5 else if r = 3 then 1 else 78
def lpCap4 (s t : ℕ) := degMax (bits4 t).card - deg model4 (bits4 t) - if t &&& s = t then 1 else 0

def reps4 : List ℕ := [3145743,2363405,3670029,2363909,3409925,3409953,3424769,4063233]
lemma bits4_mask (w : Word) : bits4 (mask w) = w := by ext; simp [bits4, bit_mask]
lemma bits4_sub {t : ℕ} {w : Word} (h : t &&& mask w = t) : bits4 t ⊆ w := by
  intro x hx
  have a : t.testBit x.val = true := (mem_filter.mp hx).2
  rw [← h,Nat.testBit_and] at a
  exact (bit_mask _ _).mp (Bool.and_eq_true _ _ |>.mp a).2

lemma degMax_le {C : Code} (hc : IsCode 23 8 6 C) (q : C.card = 78) (v : Word) :
    deg C v ≤ degMax v.card := by
  have t : Cap C 3 1 := pack hc (by decide)
  unfold degMax
  split
  · next h => obtain ⟨x,rfl⟩ := card_eq_one.mp h; exact cap1 hc x
  split
  · exact step (h:=2) hc t (by decide) v (by assumption)
  split
  · exact t v (by assumption)
  · exact (card_filter_le ..).trans_eq q

end Rook

end

section
-- Seed4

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

end

section
-- Relabel4

open CWBounds Finset Function SmallLeave
namespace Rook
set_option maxHeartbeats 4000000

def act4 (e : Equiv.Perm Y) : Word ↪ Word := ⟨map e.toEmbedding,map_injective _⟩

lemma act4_mem (e : Equiv.Perm Y) (w : Word) (x : Y) :
    x ∈ act4 e w ↔ e.symm x ∈ w := by
  change x ∈ w.map e.toEmbedding ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨y,m,rfl⟩;simpa
  · intro h; exact ⟨_,h,e.apply_symm_apply _⟩

lemma act4_ins (e : Equiv.Perm Y) (w : Word) (x : Y) :
    act4 e (insert x w) = insert (e x) (act4 e w) := map_insert _ _ _

lemma act4_inv (e : Equiv.Perm Y) (w : Word) : act4 e.symm (act4 e w) = w := by
  ext; simp [act4_mem]

lemma act4_card (e : Equiv.Perm Y) (w : Word) : (act4 e w).card = w.card := card_map _

lemma act4_code {C : Code} (e : Equiv.Perm Y) (hc : IsCode 23 8 6 C) : IsCode 23 8 6 (C.map (act4 e)) := by
  constructor
  · intro w hw
    obtain ⟨u,m,rfl⟩ := mem_map.mp hw
    exact (act4_card _ _).trans (hc.1 u m)
  intro u hu v hv ne
  obtain ⟨w,p,rfl⟩ := mem_map.mp hu
  obtain ⟨z,q,rfl⟩ := mem_map.mp hv
  have h : act4 e ((w \ z) ∪ (z \ w)) =
      (act4 e w \ act4 e z) ∪ (act4 e z \ act4 e w) := by ext;simp [act4_mem]
  rw [← h,act4_card]
  exact hc.2 w p z q (fun f => ne (congrArg _ f))

lemma seed4_init {C : Code} {x : Y} (hc : IsCode 23 8 6 C) (q : C.card = 78)
    (e : Equiv.Perm Y) (he : e 22 = x) (hs : ∀ w ∈ model4, insert x (w.map e.toEmbedding) ∈ C) :
    Seed4 (C.map (act4 e.symm)) := by
  refine ⟨act4_code _ hc, (card_map _).trans q, ?_⟩
  intro w m
  refine mem_map.mpr ⟨_,hs w m,?_⟩
  change act4 e.symm (insert x (act4 e w)) = _
  rw [act4_ins,act4_inv,← he,e.symm_apply_apply]

def good4 (e : Equiv.Perm Y) : Prop :=
  e 22 = 22 ∧ e 0 = 0 ∧ ∀ a ∈ model4, act4 e.symm a ∈ model4
def good4b (e : Equiv.Perm Y) : Prop :=
  e 22 = 22 ∧ e 0 = 0 ∧ (model4.filter fun w => act4 e.symm w ∉ model4) = ∅
instance (e : Equiv.Perm Y) : Decidable (good4b e) := by unfold good4b;infer_instance
lemma good4_ok {e : Equiv.Perm Y} (h : good4b e) : good4 e := by
  refine ⟨h.1,h.2.1,?_⟩
  intro w m
  by_contra a
  have v : w ∈ model4.filter fun w => act4 e.symm w ∉ model4 := mem_filter.mpr ⟨m,a⟩
  rw [h.2.2] at v
  exact notMem_empty _ v

lemma Seed4.move {C : Code} (hc : Seed4 C) (e : Equiv.Perm Y) (he : good4 e) :
    Seed4 (C.map (act4 e)) := by
  refine ⟨act4_code _ hc.hc, (card_map _).trans hc.q, ?_⟩
  intro w m
  refine mem_map.mpr ⟨_,hc.line _ (he.2.2 _ m),?_⟩
  rw [act4_ins,he.1]
  exact congrArg _ (act4_inv e.symm w)

lemma maximal4 {C : Code} (hc : Seed4 C) : ∃ (D : Code) (w : Word), Seed4 D ∧
    w ∈ outer4 D ∧ 0 ∈ w ∧ ∀ e, good4 e → mask (act4 e w) ≤ mask w := by
  classical
  let s := univ.filter (fun w : Word => ∃ D, Seed4 D ∧ w ∈ outer4 D ∧ 0 ∈ w)
  have sn : s.Nonempty := by
    obtain ⟨w,m,h⟩ := hc.exists
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,C,hc,m,h⟩⟩
  obtain ⟨w,hw,mx⟩ := exists_max_image s mask sn
  obtain ⟨D,hs,m,h⟩ := (mem_filter.mp hw).2
  refine ⟨D,w,hs,m,h,?_⟩
  intro e he
  apply mx
  refine mem_filter.mpr ⟨mem_univ _,_,hs.move e he, mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_map.mpr ⟨_,(mem_filter.mp m).1,rfl⟩
  · rw [act4_mem,show e.symm 22 = 22 from (e.symm_apply_eq.mpr he.1.symm)]
    exact (mem_filter.mp m).2
  · rw [act4_mem,show e.symm 0 = 0 from (e.symm_apply_eq.mpr he.2.1.symm)]
    exact h
end Rook

end

section
-- Sym4

open Finset
namespace Rook
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def g4_0 : Equiv.Perm Y where
  toFun := ![0, 3, 1, 2, 10, 11, 12, 4, 5, 6, 7, 8, 9, 13, 14, 15, 18, 16, 17, 20, 21, 19, 22]
  invFun := ![0, 2, 3, 1, 7, 8, 9, 10, 11, 12, 4, 5, 6, 13, 14, 15, 17, 18, 16, 21, 19, 20, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_1 : Equiv.Perm Y where
  toFun := ![0, 3, 1, 2, 10, 12, 11, 6, 5, 4, 8, 7, 9, 18, 17, 16, 13, 15, 14, 20, 19, 21, 22]
  invFun := ![0, 2, 3, 1, 9, 8, 7, 11, 10, 12, 4, 6, 5, 16, 18, 17, 15, 14, 13, 20, 19, 21, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_2 : Equiv.Perm Y where
  toFun := ![0, 2, 3, 1, 7, 9, 8, 10, 12, 11, 4, 6, 5, 13, 15, 14, 21, 20, 19, 17, 16, 18, 22]
  invFun := ![0, 3, 1, 2, 10, 12, 11, 4, 6, 5, 7, 9, 8, 13, 15, 14, 20, 19, 21, 18, 17, 16, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_3 : Equiv.Perm Y where
  toFun := ![0, 3, 1, 2, 12, 10, 11, 6, 4, 5, 9, 7, 8, 15, 13, 14, 17, 18, 16, 19, 20, 21, 22]
  invFun := ![0, 2, 3, 1, 8, 9, 7, 11, 12, 10, 5, 6, 4, 14, 15, 13, 18, 16, 17, 19, 20, 21, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_4 : Equiv.Perm Y where
  toFun := ![0, 1, 2, 3, 4, 6, 5, 9, 8, 7, 11, 10, 12, 16, 18, 17, 13, 15, 14, 19, 21, 20, 22]
  invFun := ![0, 1, 2, 3, 4, 6, 5, 9, 8, 7, 11, 10, 12, 16, 18, 17, 13, 15, 14, 19, 21, 20, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_5 : Equiv.Perm Y where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 11, 12, 10, 16, 17, 18, 19, 20, 21, 13, 14, 15, 22]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 12, 10, 11, 19, 20, 21, 13, 14, 15, 16, 17, 18, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def gens4 := [g4_0, g4_1, g4_2, g4_3, g4_4, g4_5]
lemma gens4_ok : ∀ e ∈ gens4, good4b e := by
  intro e he
  simp only [gens4,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def improves4b (m : ℕ) (e : Equiv.Perm Y) := decide (m < mask (act4 e (bits4 m)))
lemma reps4b : ∀ m ∈ arcs4, m.testBit 0 = true → m ∈ reps4 ∨
    gens4.any (improves4b m) = true := by decide +kernel

lemma reps4_ok : ∀ m ∈ arcs4, 0 ∈ bits4 m → m ∈ reps4 ∨
    ∃ e ∈ gens4, m < mask (act4 e (bits4 m)) := by
  intro m a b
  simpa only [List.any_eq_true, improves4b, decide_eq_true_eq] using reps4b m a (mem_filter.mp b).2

lemma seed4_rep {C : Code} (hc : Seed4 C) : ∃ (D : Code) (w : Word), Seed4 D ∧
    w ∈ outer4 D ∧ mask w ∈ reps4 := by
  obtain ⟨D,w,hd,m,z,h⟩ := maximal4 hc
  refine ⟨D,w,hd,m,?_⟩
  have t := reps4_ok _ (hd.arc m)
  rw [bits4_mask] at t
  rcases t z with a|⟨e,g,r⟩
  · exact a
  · exact (r.not_ge (h e (good4_ok (gens4_ok e g)))).elim
end Rook

end

section
-- Dual4_0

namespace Rook
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
def dual4_0 : List (ℕ × ℕ) := [
  (8192,20),
  (16384,20),
  (32768,20),
  (65536,20),
  (131072,20),
  (262144,20),
  (2064,1),
  (532480,12),
  (540672,23),
  (557056,27),
  (589824,20),
  (655360,23),
  (7,57),
  (11,80),
  (1048579,80),
  (2097155,63),
  (13,68),
  (1048581,68),
  (2097157,63),
  (1048585,70),
  (2097161,80),
  (3145729,80),
  (14,80),
  (1048582,80),
  (2097158,63),
  (1048586,70),
  (2097162,80),
  (274,35),
  (530,17),
  (162,53),
  (290,31),
  (546,23),
  (194,27),
  (578,57),
  (16514,19),
  (65666,4),
  (270338,20),
  (163842,7),
  (3145730,64),
  (1048588,59),
  (2097164,63),
  (644,1),
  (1156,48),
  (2180,31),
  (4228,21),
  (1284,17),
  (2308,30),
  (4356,31),
  (1540,31),
  (2564,39),
  (4612,5),
  (73732,21),
  (147460,29),
  (3145732,80),
  (1048,29),
  (2072,8),
  (4120,33),
  (1064,23),
  (2088,57),
  (32808,13),
  (1096,57),
  (2120,23),
  (4168,16),
  (5128,4),
  (139272,27),
  (278536,11),
  (98312,3),
  (3145736,77),
  (560,19),
  (4144,9),
  (208,24),
  (336,32),
  (400,3),
  (131216,29),
  (2097296,41),
  (16656,12),
  (33040,3),
  (131344,15),
  (33296,13),
  (1049104,23),
  (3088,15),
  (66576,15),
  (132112,1),
  (525328,47),
  (1049616,3),
  (6160,7),
  (10256,32),
  (34832,1),
  (2099216,5),
  (20496,16),
  (24592,5),
  (139280,9),
  (81936,13),
  (98320,27),
  (2129936,47),
  (327696,10),
  (1179664,6),
  (352,53),
  (262432,13),
  (524576,11),
  (1048864,1),
  (8736,17),
  (5152,29),
  (66592,21),
  (264224,23),
  (20512,25),
  (1052704,43),
  (139296,13),
  (532512,25),
  (49184,11),
  (278560,5),
  (1114144,25),
  (2228256,27),
  (16576,10),
  (524608,5),
  (2097472,17),
  (133184,10),
  (264256,8),
  (266304,32),
  (73792,13),
  (2105408,18),
  (49216,12),
  (278592,24),
  (98368,24),
  (163904,7),
  (1081408,8),
  (589888,40),
  (2162752,4),
  (393280,5),
  (4480,28),
  (4736,56),
  (66688,12),
  (18560,9),
  (264320,29),
  (2101376,24),
  (73856,3),
  (1056896,20),
  (278656,1),
  (163968,21),
  (196736,8),
  (1179776,2),
  (786560,37),
  (2359424,1),
  (4864,11),
  (9472,32),
  (1049856,33),
  (67840,15),
  (2099456,14),
  (12544,8),
  (135424,12),
  (2105600,10),
  (49408,40),
  (1114368,23),
  (393472,20),
  (1310976,3),
  (10752,29),
  (135680,22),
  (266752,15),
  (528896,17),
  (41472,1),
  (82432,16),
  (279040,24),
  (541184,10),
  (1065472,23),
  (164352,32),
  (197120,9),
  (2163200,10),
  (2228736,3),
  (1311232,10),
  (25600,3),
  (41984,1),
  (74752,16),
  (2106368,10),
  (164864,6),
  (295936,34),
  (558080,20),
  (2360320,35),
  (1067008,23),
  (165888,11),
  (329728,19),
  (591872,17),
  (2230272,43),
  (45056,40),
  (151552,11),
  (2117632,24),
  (2166784,16),
  (1314816,23),
  (2121728,5),
  (1187840,25),
  (2367488,30),
  (2629632,18),
  (1130496,17),
  (2244608,5),
  (2637824,9),
  (2195456,13),
  (1343488,17),
  (1245184,15),
  (1835008,16)]
lemma check4_0 : lpCheck arcs4 (lpCap4 3145743) 55 99 dual4_0 = true := by decide +kernel

def dual4_1 : List (ℕ × ℕ) := [
  (8192,29),
  (16384,29),
  (32768,34),
  (131072,12),
  (524288,12),
  (1056768,8),
  (81920,8),
  (98304,7),
  (163840,6),
  (557056,6),
  (1081344,7),
  (196608,17),
  (1114112,25),
  (655360,18),
  (1572864,17),
  (13,79),
  (4101,71),
  (262149,71),
  (2097157,71),
  (4105,60),
  (262153,70),
  (2097161,70),
  (266241,88),
  (2101249,88),
  (24577,4),
  (40961,2),
  (49153,2),
  (196609,2),
  (2359297,100),
  (1572865,2),
  (14,7),
  (26,30),
  (42,30),
  (74,56),
  (1034,17),
  (2058,17),
  (146,30),
  (274,14),
  (530,33),
  (1048594,29),
  (162,14),
  (290,30),
  (546,33),
  (65570,29),
  (194,30),
  (322,31),
  (65602,2),
  (1048642,2),
  (1154,1),
  (16514,30),
  (32898,2),
  (524418,29),
  (2306,1),
  (8450,31),
  (33026,2),
  (131330,29),
  (131586,30),
  (524802,30),
  (2162690,36),
  (2228226,2),
  (786434,2),
  (1310722,37),
  (4108,93),
  (262156,70),
  (2097164,70),
  (388,13),
  (1156,22),
  (32900,13),
  (65668,31),
  (524420,4),
  (2308,22),
  (33028,13),
  (131332,4),
  (1048836,31),
  (1540,47),
  (2564,47),
  (9220,3),
  (525316,9),
  (18436,3),
  (133124,9),
  (266244,88),
  (2101252,88),
  (1056772,2),
  (81924,2),
  (2359300,100),
  (1048,37),
  (2072,17),
  (131096,2),
  (1064,18),
  (2088,37),
  (524328,2),
  (32840,9),
  (2184,6),
  (1288,6),
  (3080,17),
  (33800,20),
  (34824,20),
  (266248,100),
  (2101256,100),
  (139272,2),
  (540680,2),
  (1114120,5),
  (2359304,88),
  (176,21),
  (304,21),
  (336,26),
  (1104,17),
  (400,1),
  (656,19),
  (4240,12),
  (8336,3),
  (131216,1),
  (1048720,4),
  (131344,4),
  (262416,35),
  (524560,3),
  (1552,13),
  (16912,2),
  (66064,11),
  (2097680,37),
  (525328,8),
  (34832,22),
  (69648,32),
  (528400,27),
  (24592,21),
  (139280,2),
  (540688,30),
  (1114128,37),
  (1572880,2),
  (224,26),
  (2144,18),
  (416,1),
  (131232,3),
  (524448,4),
  (2097312,35),
  (800,19),
  (4384,12),
  (16672,3),
  (65824,5),
  (2592,14),
  (8736,2),
  (262688,36),
  (1049120,11),
  (33824,22),
  (133152,7),
  (135200,28),
  (1052704,32),
  (24608,21),
  (139296,30),
  (540704,2),
  (196640,2),
  (1114144,37),
  (448,4),
  (131264,15),
  (262336,1),
  (524608,16),
  (2097472,1),
  (66112,1),
  (1049152,2),
  (17472,46),
  (525376,10),
  (1049664,5),
  (10304,47),
  (67648,5),
  (133184,10),
  (73792,20),
  (139328,2),
  (532544,2),
  (2105408,8),
  (147520,3),
  (278592,7),
  (540736,2),
  (1065024,20),
  (1114176,10),
  (2228288,26),
  (786496,27),
  (1408,20),
  (2432,20),
  (4480,22),
  (4736,27),
  (66688,23),
  (263296,30),
  (1049728,14),
  (6272,8),
  (10368,23),
  (18560,7),
  (12416,2),
  (270464,2),
  (278656,6),
  (98432,9),
  (163968,3),
  (1081472,18),
  (196736,2),
  (2162816,33),
  (393344,27),
  (655488,1),
  (3145856,6),
  (4864,26),
  (5376,8),
  (9472,8),
  (17664,23),
  (67840,14),
  (1050880,23),
  (2099456,31),
  (20736,2),
  (2105600,6),
  (2113792,2),
  (98560,18),
  (557312,3),
  (1081600,9),
  (327936,6),
  (655616,1),
  (1310976,32),
  (1573120,2),
  (2621696,27),
  (5632,5),
  (132608,12),
  (6656,5),
  (526848,12),
  (70144,2),
  (1053184,2),
  (1057280,4),
  (82432,3),
  (328192,59),
  (2228736,2),
  (786944,2),
  (3146240,59),
  (41984,5),
  (74752,25),
  (295936,26),
  (656384,1),
  (1180672,29),
  (1573888,2),
  (51200,5),
  (1067008,25),
  (2131968,26),
  (198656,2),
  (591872,29),
  (2363392,59),
  (1089536,1),
  (204800,7),
  (114688,1),
  (1589248,7),
  (229376,7),
  (2260992,15),
  (819200,15),
  (1605632,8)]
lemma check4_1 : lpCheck arcs4 (lpCap4 2363405) 55 99 dual4_1 = true := by decide +kernel

def dual4_2 : List (ℕ × ℕ) := [
  (8192,89),
  (16384,84),
  (32768,76),
  (65536,54),
  (131072,115),
  (262144,81),
  (32896,5),
  (131200,30),
  (262272,39),
  (8448,9),
  (16640,5),
  (65792,51),
  (262400,5),
  (263168,18),
  (13,357),
  (524293,418),
  (1048581,402),
  (2097157,416),
  (524297,391),
  (1048585,423),
  (2097161,411),
  (24577,15),
  (40961,40),
  (49153,28),
  (196609,15),
  (327681,40),
  (393217,28),
  (1572865,416),
  (2621441,402),
  (3145729,418),
  (14,162),
  (50,31),
  (146,162),
  (530,162),
  (1048594,88),
  (162,162),
  (290,162),
  (322,162),
  (578,162),
  (524354,14),
  (16514,166),
  (65666,196),
  (2097282,57),
  (33026,174),
  (131330,135),
  (524546,74),
  (8706,161),
  (262658,169),
  (1049602,88),
  (2099202,88),
  (528386,88),
  (24578,15),
  (40962,40),
  (49154,28),
  (196610,15),
  (327682,40),
  (393218,28),
  (524300,359),
  (1048588,328),
  (2097164,336),
  (4116,88),
  (1060,88),
  (2116,88),
  (1156,88),
  (2180,218),
  (4228,88),
  (1284,88),
  (2308,88),
  (4356,250),
  (1540,274),
  (2564,88),
  (4612,88),
  (24580,15),
  (40964,40),
  (49156,28),
  (196612,15),
  (327684,40),
  (393220,28),
  (1572868,324),
  (2621444,324),
  (3145732,324),
  (280,88),
  (1048,162),
  (2072,162),
  (16408,166),
  (262168,169),
  (552,88),
  (2088,162),
  (4136,162),
  (32808,174),
  (65576,196),
  (200,88),
  (1096,162),
  (4168,162),
  (8264,161),
  (131144,135),
  (2097288,88),
  (524552,88),
  (1049096,88),
  (24584,15),
  (40968,40),
  (49160,28),
  (196616,15),
  (327688,40),
  (393224,28),
  (1572872,162),
  (2621448,153),
  (3145736,162),
  (304,57),
  (560,37),
  (4144,65),
  (524336,39),
  (1048624,61),
  (336,88),
  (4176,115),
  (262224,4),
  (400,32),
  (65680,58),
  (1048720,127),
  (16656,109),
  (262416,87),
  (2097680,254),
  (66576,196),
  (132112,60),
  (2098192,109),
  (10256,226),
  (18448,52),
  (34832,99),
  (1050640,34),
  (2105360,8),
  (147472,15),
  (294928,40),
  (1081360,40),
  (1114128,37),
  (2228240,53),
  (224,88),
  (608,66),
  (2144,22),
  (2097248,49),
  (672,32),
  (524448,228),
  (2097440,169),
  (16928,52),
  (33312,40),
  (66080,51),
  (131616,47),
  (3104,40),
  (5152,83),
  (18464,26),
  (67616,47),
  (133152,95),
  (264224,95),
  (526368,134),
  (12320,86),
  (20512,83),
  (36896,66),
  (2101280,162),
  (73760,15),
  (294944,28),
  (557088,28),
  (2162720,53),
  (786464,28),
  (8384,67),
  (1048896,204),
  (524864,207),
  (3136,43),
  (9280,24),
  (17472,92),
  (33856,130),
  (525376,120),
  (6208,33),
  (69696,122),
  (266304,136),
  (1052736,139),
  (73792,40),
  (1056832,36),
  (147520,28),
  (540736,28),
  (1081408,4),
  (1114176,23),
  (655424,2),
  (786496,26),
  (1408,127),
  (4480,80),
  (4736,112),
  (3200,48),
  (9344,70),
  (132224,10),
  (1049728,41),
  (6272,22),
  (34944,80),
  (12416,1),
  (135296,77),
  (528512,22),
  (41088,128),
  (1056896,120),
  (278656,11),
  (540800,84),
  (1114240,65),
  (393344,83),
  (1310848,4),
  (1792,39),
  (2816,50),
  (525056,17),
  (1049344,35),
  (5376,83),
  (263424,59),
  (1049856,68),
  (6400,43),
  (264448,40),
  (2099456,58),
  (12544,19),
  (69888,28),
  (24832,58),
  (1065216,98),
  (2113792,105),
  (327936,66),
  (2162944,12),
  (393472,47),
  (2228480,30),
  (1310976,109),
  (2359552,25),
  (3584,88),
  (5632,88),
  (132608,26),
  (68096,98),
  (2099712,127),
  (37376,21),
  (528896,102),
  (1057280,34),
  (2105856,1),
  (49664,110),
  (557568,113),
  (2130432,31),
  (197120,114),
  (328192,32),
  (2163200,135),
  (786944,60),
  (1051648,32),
  (37888,1),
  (25600,15),
  (74752,39),
  (82944,189),
  (164864,153),
  (558080,20),
  (328704,2),
  (530432,18),
  (2103296,25),
  (75776,15),
  (272384,181),
  (51200,28),
  (149504,15),
  (165888,124),
  (591872,40),
  (45056,39),
  (274432,106),
  (86016,174),
  (151552,28),
  (299008,28),
  (200704,15),
  (2121728,119),
  (1122304,73),
  (2170880,68),
  (663552,63),
  (1187840,139),
  (573440,61),
  (671744,118),
  (2244608,55),
  (1327104,164),
  (2375680,118),
  (622592,169),
  (2195456,133),
  (819200,40),
  (1343488,38),
  (2293760,53),
  (1376256,54),
  (917504,95),
  (3670016,70)]
lemma check4_2 : lpCheck arcs4 (lpCap4 3670029) 55 498 dual4_2 = true := by decide +kernel

def dual4_3 : List (ℕ × ℕ) := [
  (8192,60),
  (16384,62),
  (32768,135),
  (65536,140),
  (131072,109),
  (524288,109),
  (1048576,143),
  (24576,23),
  (98304,19),
  (1081344,19),
  (11,84),
  (517,282),
  (4101,300),
  (32773,1),
  (262149,358),
  (2097157,360),
  (131081,40),
  (524297,40),
  (65665,7),
  (1048833,7),
  (262657,298),
  (2097665,297),
  (266241,331),
  (2101249,330),
  (24577,75),
  (40961,61),
  (49153,58),
  (2359297,360),
  (14,196),
  (26,40),
  (42,40),
  (146,85),
  (274,61),
  (530,84),
  (16402,119),
  (32786,1),
  (262162,83),
  (1048594,44),
  (162,60),
  (290,90),
  (546,84),
  (8226,120),
  (32802,3),
  (65570,43),
  (2097186,83),
  (194,128),
  (322,129),
  (578,108),
  (8258,48),
  (16450,43),
  (131138,87),
  (524354,87),
  (16514,75),
  (32898,6),
  (65666,2),
  (524418,180),
  (2306,2),
  (8450,77),
  (33026,6),
  (131330,182),
  (1538,73),
  (2562,79),
  (139266,72),
  (1056770,77),
  (2105346,17),
  (81922,80),
  (278530,18),
  (540674,75),
  (327682,127),
  (3145730,124),
  (1036,7),
  (2060,7),
  (1044,17),
  (2084,17),
  (4164,12),
  (388,1),
  (1156,40),
  (2180,203),
  (4228,89),
  (16516,134),
  (32900,61),
  (1284,203),
  (2308,40),
  (4356,89),
  (8452,136),
  (33028,61),
  (1540,63),
  (2564,57),
  (4612,303),
  (262660,314),
  (2097668,317),
  (66564,115),
  (525316,89),
  (133124,89),
  (1050628,113),
  (266244,294),
  (2101252,290),
  (40964,11),
  (49156,14),
  (2359300,229),
  (1048,20),
  (2072,156),
  (4120,84),
  (8216,30),
  (131096,7),
  (2097176,220),
  (1064,156),
  (2088,20),
  (4136,77),
  (16424,36),
  (262184,220),
  (524328,7),
  (1096,128),
  (2120,127),
  (4168,84),
  (65608,68),
  (1048648,65),
  (4232,7),
  (4360,7),
  (3080,96),
  (17416,161),
  (132104,104),
  (10248,163),
  (526344,105),
  (176,100),
  (304,24),
  (560,90),
  (1072,69),
  (8240,28),
  (16432,101),
  (208,72),
  (592,47),
  (400,3),
  (131216,13),
  (262288,143),
  (1048720,2),
  (2097296,8),
  (33296,55),
  (66064,80),
  (5136,176),
  (1049616,1),
  (34832,3),
  (526352,15),
  (1050640,11),
  (2099216,164),
  (24592,17),
  (147472,171),
  (278544,94),
  (540688,30),
  (98320,203),
  (1081360,34),
  (1114128,61),
  (1572880,88),
  (2621456,20),
  (352,72),
  (608,41),
  (65824,2),
  (262432,8),
  (524576,13),
  (2097440,142),
  (33312,48),
  (1049120,76),
  (33824,5),
  (66592,9),
  (132128,15),
  (263200,165),
  (6176,184),
  (67616,5),
  (12320,7),
  (24608,19),
  (139296,36),
  (532512,165),
  (2105376,96),
  (98336,36),
  (1081376,199),
  (196640,84),
  (1114144,62),
  (393248,21),
  (704,77),
  (8384,44),
  (131264,6),
  (2097344,12),
  (832,76),
  (16704,47),
  (262464,12),
  (2098240,86),
  (264256,87),
  (73792,17),
  (532544,101),
  (2105408,190),
  (147520,104),
  (278592,186),
  (1065024,18),
  (327744,22),
  (2228288,117),
  (786496,121),
  (3145792,26),
  (1408,106),
  (2432,106),
  (4480,52),
  (1664,10),
  (5248,133),
  (9344,40),
  (2098304,51),
  (67712,7),
  (264320,94),
  (1052800,66),
  (24704,20),
  (270464,166),
  (98432,17),
  (163968,61),
  (557184,9),
  (196736,4),
  (1114240,20),
  (2162816,64),
  (393344,34),
  (655488,69),
  (2816,10),
  (1049856,7),
  (2098432,94),
  (6400,133),
  (18688,38),
  (264448,49),
  (69888,68),
  (24832,21),
  (2113792,165),
  (164096,5),
  (557312,58),
  (1081600,11),
  (1114368,12),
  (655616,60),
  (1310976,71),
  (1573120,13),
  (2621696,40),
  (3584,14),
  (9728,21),
  (18944,26),
  (266752,365),
  (2101760,365),
  (139776,40),
  (541184,40),
  (164352,24),
  (557568,21),
  (590336,40),
  (1180160,40),
  (2359808,300),
  (41984,35),
  (74752,112),
  (148480,17),
  (1065984,90),
  (164864,15),
  (394240,34),
  (656384,51),
  (787456,95),
  (3146752,75),
  (75776,95),
  (534528,16),
  (51200,32),
  (1067008,110),
  (559104,16),
  (329728,79),
  (657408,54),
  (2230272,90),
  (2623488,38),
  (1060864,17),
  (86016,18),
  (2363392,278),
  (204800,31),
  (1589248,29),
  (360448,3),
  (3178496,5)]
lemma check4_3 : lpCheck arcs4 (lpCap4 2363909) 55 499 dual4_3 = true := by decide +kernel

end Rook

end

section
-- Dual4_1

namespace Rook
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
def dual4_4 : List (ℕ × ℕ) := [
  (8192,115),
  (16384,125),
  (32768,137),
  (65536,122),
  (131072,127),
  (524288,118),
  (524416,9),
  (33024,15),
  (40960,5),
  (139264,75),
  (98304,27),
  (11,51),
  (32771,9),
  (2053,242),
  (262149,304),
  (1048581,385),
  (2097157,375),
  (65545,65),
  (264193,264),
  (1050625,334),
  (2099201,255),
  (40961,14),
  (196609,9),
  (1310721,423),
  (2359297,378),
  (3145729,385),
  (14,125),
  (134,9),
  (26,183),
  (2058,14),
  (32778,27),
  (65546,48),
  (262154,79),
  (1048586,17),
  (146,77),
  (274,29),
  (530,103),
  (2066,46),
  (162,9),
  (290,134),
  (546,117),
  (2082,62),
  (65570,14),
  (262178,134),
  (194,24),
  (322,248),
  (578,186),
  (8258,41),
  (16514,147),
  (32898,77),
  (65666,83),
  (524418,97),
  (131330,184),
  (2097410,56),
  (4610,92),
  (131586,14),
  (262658,82),
  (524802,40),
  (24578,81),
  (557058,41),
  (1081346,46),
  (2162690,78),
  (655362,15),
  (140,60),
  (1036,177),
  (2060,51),
  (4108,125),
  (8204,63),
  (16396,26),
  (524300,18),
  (388,247),
  (644,187),
  (1156,54),
  (65668,16),
  (1284,78),
  (4356,72),
  (33028,29),
  (1540,63),
  (2564,23),
  (4612,41),
  (131588,186),
  (264196,264),
  (526340,3),
  (1050628,322),
  (2099204,434),
  (40964,14),
  (1310724,414),
  (2359300,378),
  (3145732,375),
  (1048,111),
  (4120,162),
  (262168,62),
  (1048600,29),
  (2097176,139),
  (168,56),
  (1064,87),
  (2088,22),
  (4136,44),
  (8232,27),
  (2097192,307),
  (1096,51),
  (2120,92),
  (4168,112),
  (16456,28),
  (65608,14),
  (131144,92),
  (524360,62),
  (1048648,183),
  (4232,45),
  (1288,63),
  (2568,110),
  (4616,54),
  (132104,45),
  (540680,115),
  (786440,118),
  (176,152),
  (208,106),
  (592,63),
  (1104,75),
  (4176,31),
  (2192,40),
  (4240,17),
  (131216,94),
  (2097296,21),
  (2320,52),
  (262416,106),
  (16912,137),
  (2097680,135),
  (3088,57),
  (5136,26),
  (132112,78),
  (525328,99),
  (1049616,73),
  (266256,151),
  (139280,50),
  (2105360,89),
  (147472,9),
  (540688,109),
  (98320,9),
  (294928,78),
  (1114128,149),
  (1572880,4),
  (224,190),
  (1120,83),
  (2208,93),
  (8352,38),
  (16544,62),
  (65824,58),
  (262432,28),
  (2097440,39),
  (8736,53),
  (1049120,116),
  (33824,62),
  (263200,70),
  (133152,34),
  (526368,88),
  (20512,61),
  (36896,52),
  (135200,30),
  (1052704,124),
  (2101280,7),
  (278560,171),
  (163872,9),
  (294944,67),
  (1114144,100),
  (1572896,96),
  (704,2),
  (131264,22),
  (832,44),
  (8512,23),
  (262464,151),
  (1048896,74),
  (33344,13),
  (262720,88),
  (33856,14),
  (6208,135),
  (34880,35),
  (69696,4),
  (2101312,168),
  (2105408,164),
  (147520,77),
  (278592,51),
  (1081408,27),
  (2621504,40),
  (1664,106),
  (2688,10),
  (66688,97),
  (525440,84),
  (1049728,120),
  (6272,122),
  (67712,24),
  (133248,36),
  (135296,3),
  (1052800,119),
  (2101376,124),
  (24704,33),
  (41088,70),
  (1056896,26),
  (98432,9),
  (557184,3),
  (393344,99),
  (786560,28),
  (2621568,4),
  (1792,244),
  (4864,45),
  (17664,120),
  (12544,174),
  (69888,9),
  (266496,10),
  (2105600,40),
  (82176,59),
  (2113792,84),
  (98560,7),
  (557312,4),
  (1081600,123),
  (1573120,7),
  (3584,12),
  (5632,26),
  (34304,23),
  (6656,30),
  (35328,14),
  (528896,128),
  (2101760,63),
  (41472,4),
  (557568,106),
  (328192,172),
  (2163200,52),
  (2228736,99),
  (1573376,7),
  (25600,17),
  (74752,14),
  (82944,82),
  (558080,96),
  (394240,28),
  (198656,9),
  (1312768,378),
  (2361344,500),
  (3147776,385),
  (77824,10),
  (1060864,14),
  (151552,88),
  (2117632,119),
  (200704,30),
  (593920,48),
  (1576960,34),
  (90112,26),
  (663552,58),
  (1130496,54),
  (2244608,13),
  (2195456,70),
  (917504,7),
  (3407872,375)]
lemma check4_4 : lpCheck arcs4 (lpCap4 3409925) 55 499 dual4_4 = true := by decide +kernel

def dual4_5 : List (ℕ × ℕ) := [
  (8192,143),
  (16384,134),
  (32768,136),
  (65536,117),
  (131072,162),
  (524288,87),
  (8448,1),
  (7,101),
  (11,4),
  (131075,1),
  (13,4),
  (8197,15),
  (16389,9),
  (524293,13),
  (16393,12),
  (65545,92),
  (131081,6),
  (2081,94),
  (262177,297),
  (1048609,256),
  (2097185,233),
  (33025,6),
  (264193,331),
  (1050625,360),
  (2099201,250),
  (540673,21),
  (196609,39),
  (393217,40),
  (1310721,277),
  (2359297,409),
  (3145729,336),
  (14,181),
  (26,160),
  (42,113),
  (74,33),
  (8202,25),
  (1048586,123),
  (2097162,49),
  (146,66),
  (274,108),
  (530,82),
  (1048594,78),
  (162,109),
  (290,100),
  (546,117),
  (4130,46),
  (194,123),
  (322,62),
  (578,115),
  (8258,5),
  (16514,93),
  (32898,36),
  (65666,46),
  (524418,56),
  (1282,10),
  (33026,6),
  (131330,80),
  (1048834,122),
  (2097410,86),
  (16898,40),
  (262658,103),
  (524802,51),
  (2097666,95),
  (270338,90),
  (1056770,57),
  (2113538,53),
  (2162690,86),
  (655362,85),
  (1036,6),
  (2060,29),
  (4108,9),
  (4132,9),
  (131108,14),
  (1092,52),
  (262212,50),
  (1156,145),
  (2180,112),
  (4228,25),
  (262276,129),
  (1284,4),
  (2308,214),
  (4356,105),
  (65796,57),
  (131332,7),
  (1540,75),
  (2564,33),
  (4612,203),
  (262660,47),
  (33796,157),
  (2098180,179),
  (10244,89),
  (526340,119),
  (20484,58),
  (1052676,246),
  (1064964,28),
  (2129924,18),
  (1048,31),
  (2072,4),
  (4120,76),
  (262168,133),
  (2097176,118),
  (1064,4),
  (4136,93),
  (65576,39),
  (1096,37),
  (2120,67),
  (4168,129),
  (16456,57),
  (131144,122),
  (524360,104),
  (1048648,48),
  (2184,49),
  (2312,88),
  (3080,156),
  (5128,76),
  (66568,112),
  (132104,114),
  (6152,97),
  (12296,31),
  (69640,30),
  (266248,78),
  (49160,47),
  (278536,58),
  (540680,44),
  (1114120,84),
  (2621448,59),
  (560,22),
  (208,6),
  (336,21),
  (592,81),
  (1104,132),
  (2128,132),
  (656,79),
  (262288,46),
  (1048720,181),
  (784,10),
  (16656,17),
  (262416,163),
  (524560,24),
  (16912,29),
  (33296,65),
  (5136,24),
  (263184,37),
  (525328,13),
  (2098192,68),
  (6160,97),
  (526352,55),
  (20496,10),
  (69648,18),
  (40976,15),
  (139280,43),
  (2105360,2),
  (540688,96),
  (1064976,107),
  (2129936,85),
  (327696,22),
  (224,83),
  (416,50),
  (8352,9),
  (524448,6),
  (1312,82),
  (65824,1),
  (524576,172),
  (2592,28),
  (16928,92),
  (33312,33),
  (66080,34),
  (5152,112),
  (132128,15),
  (264224,366),
  (1050656,383),
  (2099232,338),
  (24608,24),
  (532512,14),
  (540704,21),
  (1310752,500),
  (2359328,338),
  (3145760,364),
  (448,41),
  (8384,28),
  (131264,86),
  (2097344,37),
  (8512,50),
  (16704,26),
  (524608,33),
  (2624,42),
  (66112,40),
  (2097728,139),
  (5184,165),
  (33856,28),
  (1049664,13),
  (266304,41),
  (41024,12),
  (532544,93),
  (147520,9),
  (540736,5),
  (1065024,20),
  (2113600,68),
  (1081408,47),
  (327744,100),
  (2621504,13),
  (4480,144),
  (2688,102),
  (4736,45),
  (66688,45),
  (525440,24),
  (1049728,205),
  (6272,3),
  (34944,46),
  (36992,43),
  (135296,57),
  (2101376,56),
  (24704,41),
  (41088,63),
  (1056896,65),
  (557184,70),
  (393344,69),
  (2621568,56),
  (1792,212),
  (2816,72),
  (9472,55),
  (525568,42),
  (1049856,13),
  (133376,1),
  (12544,4),
  (37120,6),
  (1057024,60),
  (2105600,79),
  (82176,45),
  (2113792,61),
  (98560,56),
  (164096,2),
  (557312,12),
  (1081600,131),
  (2162944,53),
  (3584,3),
  (17920,66),
  (132608,1),
  (35328,31),
  (68096,7),
  (70144,15),
  (266752,124),
  (528896,60),
  (2101760,39),
  (41472,53),
  (139776,4),
  (2114048,68),
  (557568,32),
  (328192,107),
  (1180160,30),
  (786944,48),
  (1573376,27),
  (74752,82),
  (2106368,22),
  (148480,53),
  (2114560,6),
  (295936,16),
  (328704,76),
  (590848,68),
  (656384,118),
  (1573888,73),
  (51200,59),
  (1312768,260),
  (2361344,500),
  (3147776,205),
  (45056,50),
  (77824,57),
  (274432,149),
  (2117632,146),
  (299008,7),
  (200704,20),
  (593920,141),
  (2166784,108),
  (458752,39),
  (2686976,33),
  (1703936,47),
  (3407872,298)]
lemma check4_5 : lpCheck arcs4 (lpCap4 3409953) 55 498 dual4_5 = true := by decide +kernel

def dual4_6 : List (ℕ × ℕ) := [
  (8192,25),
  (32768,28),
  (65536,22),
  (131072,25),
  (524288,33),
  (33792,1),
  (12288,1),
  (532480,5),
  (11,4),
  (32771,2),
  (131075,3),
  (8201,2),
  (16897,75),
  (262657,55),
  (1049089,2),
  (2097665,52),
  (139265,5),
  (278529,75),
  (1064961,72),
  (2113537,68),
  (98305,9),
  (196609,2),
  (1310721,61),
  (2359297,100),
  (3145729,78),
  (14,49),
  (262,5),
  (518,24),
  (262150,30),
  (524294,9),
  (1048582,4),
  (26,30),
  (42,9),
  (74,7),
  (16394,11),
  (262154,16),
  (524298,2),
  (2097162,4),
  (50,6),
  (146,28),
  (274,5),
  (262162,13),
  (1048594,11),
  (98,12),
  (162,9),
  (290,6),
  (546,10),
  (8226,1),
  (322,23),
  (578,31),
  (524354,2),
  (16514,67),
  (65666,11),
  (8450,30),
  (65794,6),
  (131330,9),
  (1048834,18),
  (2097410,31),
  (4610,12),
  (131586,6),
  (24578,7),
  (49154,20),
  (557058,19),
  (327682,5),
  (1114114,32),
  (2162690,35),
  (1036,26),
  (16396,28),
  (131084,15),
  (388,17),
  (644,3),
  (1156,26),
  (4228,47),
  (1048708,12),
  (772,8),
  (1284,34),
  (2308,16),
  (4356,2),
  (1048836,9),
  (2097412,1),
  (2564,4),
  (4612,11),
  (66564,20),
  (2098180,4),
  (10244,33),
  (34820,32),
  (133124,2),
  (264196,4),
  (12292,3),
  (69636,30),
  (24580,17),
  (73732,2),
  (1056772,5),
  (294916,35),
  (2129924,7),
  (327684,13),
  (1179652,34),
  (2072,5),
  (4120,18),
  (32792,9),
  (131096,2),
  (2097176,33),
  (1064,9),
  (2088,29),
  (4136,12),
  (32808,5),
  (65576,7),
  (2097192,51),
  (1096,19),
  (2120,3),
  (4168,14),
  (16456,32),
  (65608,11),
  (1048648,23),
  (17416,7),
  (2098184,25),
  (6152,45),
  (526344,2),
  (1050632,10),
  (20488,7),
  (1052680,4),
  (139272,13),
  (2105352,4),
  (1081352,16),
  (393224,24),
  (786440,34),
  (304,15),
  (560,4),
  (208,28),
  (336,23),
  (592,9),
  (8336,4),
  (1048720,2),
  (784,7),
  (1296,19),
  (8464,6),
  (16656,8),
  (66064,11),
  (132112,3),
  (263184,29),
  (525328,28),
  (2098192,12),
  (18448,2),
  (34832,16),
  (526352,8),
  (1050640,17),
  (2099216,16),
  (266256,6),
  (139280,13),
  (147472,15),
  (294928,33),
  (196624,15),
  (1114128,26),
  (1179664,4),
  (224,35),
  (4192,1),
  (672,12),
  (2208,10),
  (16544,2),
  (4384,17),
  (16672,21),
  (524576,7),
  (8736,9),
  (66080,7),
  (9248,8),
  (33824,4),
  (132128,25),
  (263200,6),
  (18464,37),
  (133152,2),
  (20512,20),
  (36896,40),
  (2101280,5),
  (24608,31),
  (532512,4),
  (98336,15),
  (1114144,35),
  (786464,3),
  (1572896,4),
  (448,5),
  (8384,10),
  (2097344,30),
  (2368,4),
  (2097472,6),
  (1600,48),
  (263232,5),
  (6208,16),
  (10304,11),
  (18496,34),
  (67648,18),
  (264256,18),
  (2099264,25),
  (135232,16),
  (1052736,25),
  (2101312,11),
  (73792,6),
  (139328,17),
  (2105408,12),
  (540736,9),
  (2621504,19),
  (1408,2),
  (2432,28),
  (1664,14),
  (2688,31),
  (4736,6),
  (263296,3),
  (6272,3),
  (2099328,31),
  (135296,4),
  (1052800,2),
  (1056896,44),
  (557184,9),
  (393344,19),
  (655488,21),
  (4864,5),
  (34048,16),
  (525568,6),
  (67840,17),
  (2099456,36),
  (20736,7),
  (135424,33),
  (139520,3),
  (1057024,4),
  (82176,4),
  (98560,9),
  (164096,28),
  (393472,1),
  (5632,50),
  (139776,5),
  (279040,73),
  (1065472,100),
  (2114048,76),
  (1311232,100),
  (2359808,89),
  (3146240,75),
  (25600,7),
  (74752,7),
  (164864,10),
  (558080,7),
  (2130944,8),
  (1573888,9),
  (165888,13),
  (198656,1),
  (591872,9),
  (657408,7),
  (1181696,15),
  (77824,15),
  (274432,8),
  (536576,28),
  (86016,21),
  (593920,15),
  (1327104,72),
  (2375680,75),
  (3162112,96),
  (1245184,5),
  (3407872,96)]
lemma check4_6 : lpCheck arcs4 (lpCap4 3424769) 55 99 dual4_6 = true := by decide +kernel

def dual4_7 : List (ℕ × ℕ) := [
  (8192,30),
  (16384,30),
  (32768,30),
  (18,18),
  (2056,18),
  (8208,9),
  (32784,11),
  (8224,8),
  (32896,1),
  (18432,11),
  (20480,11),
  (139264,4),
  (81920,23),
  (147456,5),
  (98304,14),
  (7,10),
  (11,10),
  (13,10),
  (393217,52),
  (655361,80),
  (1179649,57),
  (2228225,86),
  (786433,61),
  (1310721,63),
  (2359297,100),
  (1572865,70),
  (2621441,64),
  (3145729,85),
  (14,10),
  (70,17),
  (134,11),
  (518,2),
  (131078,5),
  (262150,38),
  (524294,10),
  (1048582,11),
  (26,2),
  (42,33),
  (131082,38),
  (50,14),
  (82,15),
  (146,7),
  (274,6),
  (530,15),
  (1042,24),
  (32786,2),
  (162,2),
  (290,7),
  (546,10),
  (2082,28),
  (65570,3),
  (194,14),
  (322,16),
  (524354,9),
  (1154,30),
  (16514,21),
  (524418,38),
  (1048706,15),
  (2097282,1),
  (1282,5),
  (4354,7),
  (8450,10),
  (33026,23),
  (65794,47),
  (1048834,16),
  (2097410,8),
  (524802,11),
  (2097666,37),
  (2098178,4),
  (270338,11),
  (1056770,22),
  (1081346,2),
  (2162690,35),
  (4108,28),
  (131084,17),
  (262156,22),
  (2097164,22),
  (580,31),
  (524356,15),
  (2180,26),
  (4228,14),
  (65668,6),
  (1284,32),
  (2308,27),
  (131332,21),
  (1540,21),
  (2564,21),
  (8708,6),
  (16900,12),
  (17412,24),
  (66564,40),
  (525316,1),
  (2098180,18),
  (34820,11),
  (526340,28),
  (12292,32),
  (532484,8),
  (1064964,20),
  (2113540,9),
  (163844,12),
  (294916,6),
  (2129924,20),
  (589828,49),
  (1048,8),
  (2072,9),
  (16408,12),
  (1048600,26),
  (1064,15),
  (2088,21),
  (32808,10),
  (2097192,19),
  (1096,19),
  (2120,1),
  (4168,10),
  (8264,17),
  (65608,35),
  (524360,19),
  (1048648,24),
  (2312,11),
  (4360,9),
  (4616,26),
  (3080,13),
  (17416,1),
  (132104,6),
  (6152,16),
  (10248,6),
  (1050632,6),
  (2101256,2),
  (278536,29),
  (540680,32),
  (1114120,31),
  (176,8),
  (304,21),
  (208,6),
  (336,5),
  (1104,6),
  (4240,11),
  (784,1),
  (131344,12),
  (66064,26),
  (3088,41),
  (5136,17),
  (66576,7),
  (67600,35),
  (266256,18),
  (528400,48),
  (24592,11),
  (2105360,12),
  (98320,5),
  (327696,35),
  (224,2),
  (608,19),
  (2144,40),
  (4192,1),
  (8352,14),
  (32928,12),
  (524448,18),
  (1048736,29),
  (1312,3),
  (4384,13),
  (524576,43),
  (1048864,26),
  (262688,38),
  (1049120,2),
  (3104,8),
  (33824,31),
  (132128,20),
  (12320,12),
  (1052704,11),
  (2101280,29),
  (73760,36),
  (294944,1),
  (196640,22),
  (448,1),
  (4288,17),
  (65728,13),
  (262336,36),
  (2097344,35),
  (832,3),
  (4416,4),
  (33088,18),
  (262464,6),
  (1048896,6),
  (2097472,12),
  (33344,1),
  (33856,9),
  (263232,11),
  (6208,5),
  (133184,23),
  (2099264,1),
  (2101312,1),
  (1081408,16),
  (2162752,21),
  (1408,10),
  (2432,5),
  (2097536,20),
  (1664,1),
  (4736,27),
  (5248,12),
  (66688,4),
  (2098304,3),
  (264320,21),
  (2099328,23),
  (36992,15),
  (135296,12),
  (1052800,24),
  (270464,8),
  (98432,12),
  (196736,43),
  (4864,66),
  (17664,18),
  (263424,2),
  (6400,5),
  (264448,16),
  (12544,38),
  (2105600,22),
  (557312,2),
  (3584,10),
  (1050112,22),
  (10752,6),
  (2099712,4),
  (70144,16),
  (270848,2),
  (279040,1),
  (164352,35),
  (557568,29),
  (328192,46),
  (1053696,2),
  (533504,10),
  (148480,8),
  (558080,21),
  (1115136,8),
  (75776,48),
  (149504,2),
  (1067008,9),
  (296960,6),
  (329728,21),
  (151552,20),
  (1069056,2),
  (299008,2),
  (200704,12),
  (593920,13),
  (2138112,8),
  (1122304,5),
  (1130496,12),
  (360448,5),
  (622592,3),
  (2195456,18),
  (917504,58),
  (1441792,100),
  (2490368,81),
  (1703936,99),
  (2752512,92),
  (3276800,76),
  (1835008,89),
  (2883584,100),
  (3407872,100),
  (3670016,46)]
lemma check4_7 : lpCheck arcs4 (lpCap4 4063233) 55 99 dual4_7 = true := by decide +kernel

end Rook

end

section
-- NoSeed4



open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
lemma lp4_ok {s : ℕ} (h : s ∈ reps4) : ∃ d c, lpCheck arcs4 (lpCap4 s) 55 d c = true := by
  simp only [reps4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,check4_0⟩
  · exact ⟨_,_,check4_1⟩
  · exact ⟨_,_,check4_2⟩
  · exact ⟨_,_,check4_3⟩
  · exact ⟨_,_,check4_4⟩
  · exact ⟨_,_,check4_5⟩
  · exact ⟨_,_,check4_6⟩
  · exact ⟨_,_,check4_7⟩
theorem noSeed4 {C : Code} (hc : Seed4 C) : False := by
  obtain ⟨D,w,hd,m,s⟩ := seed4_rep hc
  obtain ⟨d,c,chk⟩ := lp4_ok s
  have t := lpSound (fun u hu => hd.arc (mem_of_mem_erase hu)) (hd.residual m) chk
  have := hd.large m
  omega

theorem noCanon4 {C : Code} {x : Y} (hc : IsCode 23 8 6 C) (q : C.card = 78)
    (h : ∃ e : Equiv.Perm Y, e 22 = x ∧ ∀ w ∈ model4, insert x (w.map e.toEmbedding) ∈ C) : False := by
  obtain ⟨e,h,r⟩ := h
  exact noSeed4 (seed4_init hc q e h r)
#print axioms noCanon4
end Rook

end

section
-- Base4

namespace Rook
open Finset

/-- Link at a saturated vertex with four low neighbours. `b` has deficit two,
`A` consists of three points with deficit one, `H` is the set of full points.
`miss z` for a full point `z` is the unique low point missing it. -/
structure Base4 where
  b : Y
  A : Word
  H : Word
  line : Code
  miss : Y → Y
  a3 : A.card = 3
  h18 : H.card = 18
  ba : b ∉ A
  bh : b ∉ H
  ah : Disjoint A H
  l21 : line.card = 21
  size : ∀ W ∈ line, W.card = 5
  sub : ∀ W ∈ line, W ⊆ insert b (A ∪ H)
  uniq : ∀ {W T : Word} {i j : Y}, W ∈ line → T ∈ line → i ∈ W → i ∈ T → j ∈ W → j ∈ T → i ≠ j → W = T
  db : (line.filter (b ∈ ·)).card = 3
  da : ∀ i ∈ A, (line.filter (i ∈ ·)).card = 4
  dh : ∀ z ∈ H, (line.filter (z ∈ ·)).card = 5
  aa : ∀ {W : Word} {i j : Y}, W ∈ line → i ∈ W → j ∈ W → i ∈ A → j ∈ A → i = j
  both : ∀ i ∈ A, ∃ W ∈ line, b ∈ W ∧ i ∈ W
  hh : ∀ i ∈ H, ∀ j ∈ H, ∃ W ∈ line, i ∈ W ∧ j ∈ W
  ml : ∀ z ∈ H, miss z ∈ insert b A
  mb : (H.filter (miss · = b)).card = 9
  ma : ∀ i ∈ A, (H.filter (miss · = i)).card = 3
  hit : ∀ z ∈ H, ∀ i ∈ insert b A, (∃ W ∈ line, i ∈ W ∧ z ∈ W) ↔ miss z ≠ i

end Rook

end

section
-- Frame4

namespace Rook
open Finset

structure Frame4 (P : Base4) where
  a : Fin 3 → Y
  u : Fin 3 → Fin 3 → Y
  d : Fin 3 → Fin 3 → Y
  am : ∀ i, a i ∈ P.A
  um : ∀ i j, u i j ∈ P.H
  dm : ∀ i j, d i j ∈ P.H
  ai : Function.Injective a
  ui : ∀ {i j k l}, u i j = u k l → i = k ∧ j = l
  di : ∀ {i j k l}, d i j = d k l → i = k ∧ j = l
  ud : ∀ i j k l, u i j ≠ d k l
  rowB : ∀ i, ({P.b, a (i+1), u i 0, u i 1, u i 2} : Word) ∈ P.line
  rowA : ∀ i t, ({a i, u i t, d 0 t, d 1 (t-i), d 2 (t-2*i)} : Word) ∈ P.line

namespace Frame4
variable {P : Base4}
def Last (F : Frame4 P) : Prop := ∀ i j,
   ({F.d i (j+1), F.d i (j+2), F.u 0 j, F.u 1 (j+i), F.u 2 (j+2*i)} : Word) ∈ P.line
end Frame4
end Rook

end

section
-- Assemble4


namespace Rook
open Finset
variable {P : Base4}

namespace Frame4

/-- Number the frame in model order, reversing the row index of d. -/
def labels (F : Frame4 P) (x n : Y) : Y :=
  if n.val = 0 then P.b else
  if n.val < 4 then F.a ⟨(n.val-1)%3, by omega⟩ else
  if n.val < 13 then F.u ⟨((n.val-4)/3)%3, by omega⟩ ⟨(n.val-4)%3, by omega⟩ else
  if n.val < 22 then F.d (-⟨((n.val-13)/3)%3, by omega⟩) ⟨(n.val-13)%3, by omega⟩ else x

set_option maxHeartbeats 1000000 in
lemma labels_inj (F : Frame4 P) (x : Y) (hx : x ∉ insert P.b (P.A ∪ P.H)) :
    Function.Injective (F.labels x) := by
  simp only [mem_insert, mem_union, not_or] at hx
  have ba (i) : P.b ≠ F.a i := fun e => P.ba (e ▸ F.am i)
  have bu (i j) : P.b ≠ F.u i j := fun e => P.bh (e ▸ F.um i j)
  have bd (i j) : P.b ≠ F.d i j := fun e => P.bh (e ▸ F.dm i j)
  have xa (i) : x ≠ F.a i := fun e => hx.2.1 (e ▸ F.am i)
  have xu (i j) : x ≠ F.u i j := fun e => hx.2.2 (e ▸ F.um i j)
  have xd (i j) : x ≠ F.d i j := fun e => hx.2.2 (e ▸ F.dm i j)
  have au (i j k) : F.a i ≠ F.u j k := fun e => disjoint_left.mp P.ah (F.am i) (e ▸ F.um j k)
  have ad (i j k) : F.a i ≠ F.d j k := fun e => disjoint_left.mp P.ah (F.am i) (e ▸ F.dm j k)
  intro m n e
  unfold labels at e
  split_ifs at e
  all_goals try solve
    | exact (ba _ e).elim | exact (ba _ e.symm).elim
    | exact (bu _ _ e).elim | exact (bu _ _ e.symm).elim
    | exact (bd _ _ e).elim | exact (bd _ _ e.symm).elim
    | exact (hx.1 e).elim | exact (hx.1 e.symm).elim
    | exact (xa _ e).elim | exact (xa _ e.symm).elim
    | exact (xu _ _ e).elim | exact (xu _ _ e.symm).elim
    | exact (xd _ _ e).elim | exact (xd _ _ e.symm).elim
    | exact (au _ _ _ e).elim | exact (au _ _ _ e.symm).elim
    | exact (ad _ _ _ e).elim | exact (ad _ _ _ e.symm).elim
    | exact (F.ud _ _ _ _ e).elim | exact (F.ud _ _ _ _ e.symm).elim
  all_goals apply Fin.ext
  · omega
  · have := congrArg Fin.val (F.ai e); dsimp at this; omega
  · have h1 := congrArg Fin.val (F.ui e).1
    have h2 := congrArg Fin.val (F.ui e).2
    dsimp at h1 h2
    omega
  · have h1 := congrArg Fin.val (neg_inj.mp (F.di e).1)
    have h2 := congrArg Fin.val (F.di e).2
    dsimp at h1 h2
    omega
  · omega

end Frame4

set_option maxHeartbeats 2000000 in
theorem assemble4 (F : Frame4 P) (h : F.Last) (x : Y) (hx : x ∉ insert P.b (P.A ∪ P.H)) :
    ∃ e : Equiv.Perm Y, e 22 = x ∧ ∀ w ∈ model4, w.map e.toEmbedding ∈ P.line := by
  have hi := F.labels_inj x hx
  let e := Equiv.ofBijective (F.labels x) ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  refine ⟨e, rfl, ?_⟩
  intro w hw
  simp only [model4, mem_insert, mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [map_insert, map_singleton]
  · exact F.rowB 0
  · rw [Finset.pair_comm]; exact F.rowA 0 0
  · rw [Finset.pair_comm]; exact F.rowA 0 1
  · rw [Finset.pair_comm]; exact F.rowA 0 2
  · exact F.rowB 1
  · rw [Finset.pair_comm]; exact F.rowA 1 0
  · rw [Finset.pair_comm]; exact F.rowA 1 1
  · rw [Finset.pair_comm]; exact F.rowA 1 2
  · exact F.rowB 2
  · rw [Finset.pair_comm]; exact F.rowA 2 0
  · rw [Finset.pair_comm]; exact F.rowA 2 1
  · rw [Finset.pair_comm]; exact F.rowA 2 2
  · exact h 0 0
  · exact h 0 1
  · exact h 0 2
  · exact h 2 0
  · exact h 2 1
  · exact h 2 2
  · exact h 1 0
  · exact h 1 1
  · exact h 1 2

end Rook
#print axioms Rook.assemble4

end

section
-- Extract4

open CWBounds Finset SmallLeave
namespace Rook
variable {C : Code} {x : Y}
set_option maxHeartbeats 1600000

private def cut4 (C : Code) (x : Y) : Code :=
  (C.filter (x ∈ ·)).image (·.erase x)

private lemma mem4 {W : Word} : W ∈ cut4 C x ↔ x ∉ W ∧ insert x W ∈ C := by
  constructor
  · intro h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨t,p⟩ := mem_filter.mp ht
    exact ⟨notMem_erase _ _, by rwa [insert_erase p]⟩
  · rintro ⟨h,t⟩
    exact mem_image.mpr ⟨insert x W,mem_filter.mpr ⟨t,mem_insert_self ..⟩,erase_insert h⟩

private lemma erase4 (S : Code) (m : ∀ W ∈ S, x ∈ W) :
    (S.image (·.erase x)).card = S.card := by
  apply card_image_of_injOn
  intro W hw T ht e
  simpa [insert_erase (m W hw),insert_erase (m T ht)] using congrArg (insert x) e

private lemma count4 {y : Y} (hy : x ≠ y) :
    ((cut4 C x).filter (y ∈ ·)).card = deg C {x,y} := by
  unfold cut4 deg
  rw [filter_image]
  have e : ((C.filter (x ∈ ·)).filter (fun W => y ∈ W.erase x)) = C.filter ({x,y} ⊆ ·) := by
    ext; simp [insert_subset_iff,hy.symm,and_assoc]
  rw [e]
  exact erase4 _ fun _ m => (mem_filter.mp m).2 (mem_insert_self ..)

private lemma cover4 {y z : Y} (hy : x ≠ y) (hz : x ≠ z) (e : y ≠ z) :
    (∃ W ∈ cut4 C x, y ∈ W ∧ z ∈ W) ↔ U C x y z = 0 := by
  rw [U, ite_eq_left ⟨hy,hz,e⟩,Nat.sub_eq_zero_iff_le,deg,Nat.one_le_iff_ne_zero,← Nat.pos_iff_ne_zero]
  simp only [card_pos,Finset.Nonempty,mem_filter,insert_subset_iff,singleton_subset_iff]
  constructor
  · rintro ⟨W,m,p,q⟩
    exact ⟨insert x W,(mem4.mp m).2,mem_insert_self ..,mem_insert_of_mem p,mem_insert_of_mem q⟩
  · rintro ⟨W,m,r,p,q⟩
    exact ⟨W.erase x,mem_image.mpr ⟨W,mem_filter.mpr ⟨m,r⟩,rfl⟩,
      mem_erase.mpr ⟨hy.symm,p⟩,mem_erase.mpr ⟨hz.symm,q⟩⟩

private lemma find4 (hc : IsCode 23 8 6 C) (a : deg C {x}=21) :
    ∃ miss : Y → Y, ∀ z ∈ F C x, miss z ∈ L C x ∧
      ∀ y, U C x z y = if miss z = y then 1 else 0 := by
  classical
  suffices ∀ z, ∃ i, z ∈ F C x → i ∈ L C x ∧
      ∀ y, U C x z y = if i = y then 1 else 0 by
    choose m hm using this
    exact ⟨m,hm⟩
  intro z
  by_cases hz : z ∈ F C x
  · have t := fullUlow hc a hz
    obtain ⟨i,hi,p⟩ : ∃ i ∈ L C x, U C x z i ≠ 0 := by
      by_contra! e
      rw [sum_eq_zero e] at t
      contradiction
    refine ⟨i,fun _ => ⟨hi,?_⟩⟩
    have r := leU (C:=C) (x:=x) (y:=z) (z:=i)
    intro y; symm
    exact (sum_eq_sum_iff_of_le (s:=univ) (f:=fun y => if i = y then 1 else 0)
      (g:=U C x z) (by
        intro y _; split
        · subst y; omega
        · omega)).mp (by simp [fullU hc hz]) y (mem_univ y)
  · exact ⟨x,fun h => (hz h).elim⟩

private lemma deficits4 (hc : IsCode 23 8 6 C) (a : deg C {x}=21) (hk : (L C x).card=4) :
    ∃ b ∈ L C x, D C x b = 2 ∧ h C x b = 9 ∧
      ∀ i ∈ (L C x).erase b, D C x i = 1 ∧ h C x i = 3 := by
  have t := totalD hc x
  rw [← LsumD] at t
  obtain ⟨b,hb,p⟩ : ∃ b ∈ L C x, 2 ≤ D C x b := by
    by_contra! n
    have := sum_le_sum (s:=L C x) (f:=D C x) (g:=fun _ => 1) fun y m => Nat.le_of_lt_succ (n y m)
    simp [hk] at this; omega
  let A := (L C x).erase b
  have ca : A.card = 3 := by simp [A, card_erase_of_mem hb,hk]
  rw [← add_sum_erase _ _ hb] at t
  have d : ∀ i ∈ A, 1 ≤ D C x i := fun _ m => inL.mp (mem_of_mem_erase m)
  have d1 := sum_le_sum d
  rw [sum_const,smul_eq_mul,ca] at d1
  have db : D C x b = 2 := by unfold A at d1; omega
  have da : ∀ i ∈ A, 1 = D C x i := (sum_eq_sum_iff_of_le d).mp (by
    rw [sum_const,smul_eq_mul,ca]; unfold A; omega)
  have r := h_total hc a
  rw [← add_sum_erase _ _ hb] at r
  have := sizes hc x
  have := ((saturated hc a).2 b hb).2.2 hk p
  have m : ∀ i ∈ A, 3 ≤ h C x i := by
    intro i hi
    have := ((saturated hc a).2 i (mem_of_mem_erase hi)).1
    have := da i hi
    omega
  have m1 := sum_le_sum m
  rw [sum_const,smul_eq_mul,ca] at m1
  unfold A at m1
  have ma := (sum_eq_sum_iff_of_le m).mp (by rw [sum_const,smul_eq_mul,ca]; unfold A; omega)
  exact ⟨b,hb,db,by omega,fun i hi => ⟨(da i hi).symm,(ma i hi).symm⟩⟩

/-- Delete the common point and identify the exceptional low point, the
three ordinary low points and the missing neighbour of each full point. -/
theorem extract4 (hc : IsCode 23 8 6 C) (a : deg C {x}=21) (hk : (L C x).card=4) :
    ∃ P : Base4, x ∉ insert P.b (P.A ∪ P.H) ∧ ∀ W ∈ P.line, insert x W ∈ C := by
  obtain ⟨b,hb,db,ub,da⟩ := deficits4 hc a hk
  obtain ⟨miss,hm⟩ := find4 hc a
  let A := (L C x).erase b
  have ba : b ∉ A := notMem_erase _ _
  have al : ∀ {i}, i ∈ A → i ∈ L C x := fun h => mem_of_mem_erase h
  have ca : A.card = 3 := by simp [A,card_erase_of_mem hb,hk]
  have eq : insert b A = L C x := insert_erase hb
  have eq' : insert b (A ∪ F C x) = V x := by rw [← insert_union,eq,partition hc]
  have ne : ∀ {W}, W ∈ cut4 C x → ∀ {i}, i ∈ W → x ≠ i := by
    rintro W m i p rfl; exact (mem4.mp m).1 p
  have bx := neqL hb
  have bz : ∀ i ∈ L C x, U C x b i = 0 := by
    have t := splitU hc bx
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (by omega)
  have low : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → U C x i j = 1 := by
    intro i hi j hj e
    have t := splitU hc (neqL (al hi))
    have z : U C x i b = 0 := flipU.trans (bz i (al hi))
    rw [← add_sum_erase _ _ hb,z,zero_add,← add_sum_erase _ _ hi,
      show U C x i i = 0 by simp [U],zero_add,(da i hi).1,(da i hi).2] at t
    have s := (sum_eq_sum_iff_of_le (s:=A.erase i) (f:=U C x i) (g:=fun _ => 1)
      (fun _ _ => leU)).mp (by
        rw [sum_const,smul_eq_mul,card_erase_of_mem hi,ca]; unfold A at *; omega)
    exact s j (mem_erase.mpr ⟨e.symm,hj⟩)
  have counts (i : Y) : ((F C x).filter (miss · = i)).card = h C x i := by
    rw [card_filter,h]
    exact sum_congr rfl fun z hz => ((hm z hz).2 i).symm.trans flipU
  have degrees (i : Y) (hi : i ∈ F C x) : ((cut4 C x).filter (i ∈ ·)).card = 5 :=
    (count4 (inF.mp hi).1).trans (inF.mp hi).2
  have lh {i j} (p : i ∈ L C x) (q : j ∈ F C x) : i ≠ j :=
    fun e => disjoint_left.mp disj p (e.symm ▸ q)
  refine ⟨{ b := b, A := A, H := F C x, line := cut4 C x, miss := miss,
            a3 := ca, h18 := by have := sizes hc x; omega
            ba := ba, bh := disjoint_left.mp disj hb
            ah := disjoint_left.mpr fun _ hi => disjoint_left.mp disj (al hi)
            l21 := ?_, size := ?_, sub := ?_, uniq := ?_, db := ?_, da := ?_, dh := degrees
            aa := ?_, both := ?_, hh := ?_, ml := ?_, mb := (counts b).trans ub
            ma := fun i hi => (counts i).trans (da i hi).2, hit := ?_ }, ?_, ?_⟩
  · unfold cut4
    rw [erase4 _ (fun _ m => (mem_filter.mp m).2)]
    simpa [deg] using a
  · intro W m
    obtain ⟨p,q⟩ := mem4.mp m
    have t := hc.1 _ q
    rw [card_insert_of_notMem p] at t
    omega
  · intro W m; rw [eq']; exact fun _ hi => inV.mpr (ne m hi)
  · intro W T i j p q u v w z e
    have t := no3 hc (mem4.mp p).2 (mem4.mp q).2 (ne p u) (ne p w) e
      (by simp) (by simp [u,v]) (by simp [w,z])
    simpa [erase_insert (mem4.mp p).1,erase_insert (mem4.mp q).1] using congrArg (·.erase x) t
  · rw [count4 bx]; simp [D,bx] at db; omega
  · intro i hi
    have e := neqL (al hi)
    have d := (da i hi).1
    rw [count4 e]; simp [D,e] at d; omega
  · intro W i j m p q hi hj
    by_contra e
    have := (cover4 (ne m p) (ne m q) e).mp ⟨W,m,p,q⟩
    rw [low i hi j hj e] at this; contradiction
  · intro i hi
    exact (cover4 bx (neqL (al hi)) (mem_erase.mp hi).1.symm).mpr (bz i (al hi))
  · intro i hi j hj
    by_cases e : i = j
    · subst j
      obtain ⟨W,m⟩ := card_pos.mp (show 0 < _ by rw [degrees i hi]; decide)
      exact ⟨W,(mem_filter.mp m).1,(mem_filter.mp m).2,(mem_filter.mp m).2⟩
    · rw [cover4 (inF.mp hi).1 (inF.mp hj).1 e,(hm i hi).2 j,ite_eq_right (lh (hm i hi).1 hj)]
  · intro z hz; rw [eq]; exact (hm z hz).1
  · intro z hz i hi
    rw [eq] at hi
    rw [cover4 (neqL hi) (inF.mp hz).1 (lh hi hz),flipU,(hm z hz).2 i]
    simp
  · change x ∉ insert b (A ∪ F C x)
    rw [eq',inV]; simp
  · exact fun _ m => (mem4.mp m).2

#print axioms extract4
end Rook

end

section
-- Dis4

open Finset
namespace Rook.Base4
variable (P : Base4)

theorem away4 (W : Word) (hw : W ∈ P.line) :
    (P.line.filter (Disjoint W ·)).card = (if P.b ∈ W then 2 else 0) + (W ∩ P.A).card := by
  let F (i : Y) := (P.line.filter (i ∈ ·)).erase W
  have hd : (↑W : Set Y).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro T hta htb
    obtain ⟨ne,h⟩ := mem_erase.mp hta
    exact ne (P.uniq (mem_filter.mp h).1 hw (mem_filter.mp h).2 ha
      (mem_filter.mp (mem_erase.mp htb).2).2 hb hab)
  have hc (i) (hi : i ∈ W) : (F i).card + (if i = P.b then 2 else 0) +
      (if i ∈ P.A then 1 else 0) = 4 := by
    unfold F
    rw [card_erase_of_mem (mem_filter.mpr ⟨hw,hi⟩)]
    by_cases e : i = P.b
    · subst i; simp [P.db, P.ba]
    rcases mem_union.mp ((mem_insert.mp (P.sub W hw hi)).resolve_left e) with h|h
    · simp [e,h,P.da i h]
    · simp [e,P.dh i h, disjoint_left.mp P.ah.symm h]
  have he : P.line.filter (Disjoint W ·) = (P.line.erase W) \ W.biUnion F := by
    ext T
    by_cases h : T = W
    · subst T; simp [disjoint_self, ← card_eq_zero, P.size W hw]
    · by_cases ht : T ∈ P.line <;> simp [ht,h,F,disjoint_left]
  have hl : W.biUnion F ⊆ P.line.erase W := by
    intro T ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1, (mem_filter.mp (mem_erase.mp hi).2).1⟩
  rw [he,card_sdiff_of_subset hl,card_erase_of_mem hw,P.l21,card_biUnion hd]
  have h := sum_congr rfl hc
  rw [sum_add_distrib,sum_add_distrib,← card_filter,show W.filter (· ∈ P.A) = W ∩ P.A by ext; simp,
    sum_const,P.size W hw] at h
  simp at h
  omega

theorem miss4 {W T : Word} {z : Y} (hw : W ∈ P.line) (ht : T ∈ P.line)
    (hd : Disjoint W T) (hz : z ∈ P.H) (hm : z ∈ W) : P.miss z ∈ T := by
  by_contra hn
  have hh (i) (hi : i ∈ T) : ∃ U ∈ P.line, i ∈ U ∧ z ∈ U := by
    have h := P.sub T ht hi
    by_cases e : i ∈ P.H
    · exact P.hh i e z hz
    apply (P.hit z hz i (by simpa [e] using h)).mpr
    exact fun he => hn (he.symm ▸ hi)
  choose! f hf hi hz' using hh
  have hle : T.card ≤ ((P.line.filter (z ∈ ·)).erase W).card := by
    apply card_le_card_of_injOn f
    · intro i h
      exact mem_erase.mpr ⟨fun he => disjoint_left.mp hd (he ▸ hi i h) h,
        mem_filter.mpr ⟨hf i h,hz' i h⟩⟩
    · intro i h j g e
      by_contra ne
      have eq := P.uniq (hf i h) ht (hi i h) h (show j ∈ f i by rw [e]; exact hi j g) g ne
      exact disjoint_left.mp hd hm (eq ▸ hz' i h)
  rw [P.size T ht,card_erase_of_mem (mem_filter.mpr ⟨hw,hm⟩),P.dh z hz] at hle
  omega
end Rook.Base4
#print axioms Rook.Base4.away4
#print axioms Rook.Base4.miss4

end

section
-- Proto4

namespace Rook
open Finset

structure Proto4 (P : Base4) where
  a : Fin 3 → Y
  u : Fin 3 → Fin 3 → Y
  d : Word
  part : Fin 3 → Fin 3 → Word
  am : ∀ i, a i ∈ P.A
  um : ∀ i j, u i j ∈ P.H
  dm : ∀ z ∈ d, z ∈ P.H
  ai : Function.Injective a
  ui : ∀ {i j k l}, u i j = u k l → i = k ∧ j = l
  dc : d.card = 9
  ud : ∀ i j, u i j ∉ d
  rowB : ∀ i, ({P.b, a (i+1), u i 0, u i 1, u i 2} : Word) ∈ P.line
  rowA : ∀ i t, insert (a i) (insert (u i t) (part i t)) ∈ P.line
  pc : ∀ i t, (part i t).card = 3
  ps : ∀ i t, part i t ⊆ d

end Rook

end

section
-- Parts4


namespace Rook.Base4
open Finset
variable (P : Base4)

def fiber4 (i : Y) : Word := P.H.filter (P.miss · = i)

theorem fcard4 (i : Y) (hi : i ∈ P.A) : (P.fiber4 i).card = 3 := P.ma i hi

private theorem single4 (i : Y) (hi : i ∈ P.A) :
    ∃ W ∈ P.line, i ∈ W ∧ P.b ∉ W := by
  obtain ⟨W,hw,h⟩ := exists_mem_notMem_of_card_lt_card (lt_of_eq_of_lt
    P.db (show 3 < (P.line.filter (i ∈ ·)).card by rw [P.da i hi]; decide))
  obtain ⟨hw,hiw⟩ := mem_filter.mp hw
  exact ⟨W,hw,hiw,fun hb => h (mem_filter.mpr ⟨hw,hb⟩)⟩

/-- Take a line with only one low point i. A disjoint line must be
formed by b, another low point j, and exactly those highs missing i. -/
theorem paired4 (i : Y) (hi : i ∈ P.A) :
    ∃ j ∈ P.A, i ≠ j ∧ insert P.b (insert j (P.fiber4 i)) ∈ P.line := by
  obtain ⟨W,hw,hiw,hbw⟩ := P.single4 i hi
  have hp : 0 < (W ∩ P.A).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨hiw,hi⟩⟩
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (P.line.filter (Disjoint W ·)).card by
    rw [P.away4 W hw]; omega)
  obtain ⟨ht,hd⟩ := mem_filter.mp ht
  have sub : T ⊆ insert P.b ((T ∩ P.A) ∪ P.fiber4 i) := by
    intro z hz
    rcases mem_insert.mp (P.sub T ht hz) with e|g
    · exact mem_insert.mpr (.inl e)
    apply mem_insert_of_mem
    rcases mem_union.mp g with ha|hu
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hz,ha⟩))
    have hm := P.miss4 ht hw hd.symm hu hz
    have ha := (mem_insert.mp (P.ml z hu)).resolve_left (fun e => hbw (e ▸ hm))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hu,P.aa hw hm hiw ha hi⟩))
  have ht5 := P.size T ht
  have hc := card_le_card sub
  have hc' := P.fcard4 i hi
  obtain ⟨j,hj⟩ : (T ∩ P.A).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, empty_union] at hc
    have := card_insert_le P.b (P.fiber4 i)
    omega
  obtain ⟨hjt,hja⟩ := mem_inter.mp hj
  have eq : T ∩ P.A = {j} := by
    ext y
    exact ⟨fun hy => mem_singleton.mpr (P.aa ht (mem_inter.mp hy).1 hjt (mem_inter.mp hy).2 hja),
      fun hy => (mem_singleton.mp hy).symm ▸ mem_inter.mpr ⟨hjt,hja⟩⟩
  rw [eq,singleton_union] at sub
  have e := eq_of_subset_of_card_le sub (by
    have := card_insert_le P.b (insert j (P.fiber4 i))
    have := card_insert_le j (P.fiber4 i)
    omega)
  exact ⟨j,hja,fun h => disjoint_left.mp hd hiw (h.symm ▸ hjt),e ▸ ht⟩

theorem pair_inj4 {i j k : Y} (hi : i ∈ P.A) (hj : j ∈ P.A)
    (h : insert P.b (insert j (P.fiber4 i)) ∈ P.line)
    (g : insert P.b (insert j (P.fiber4 k)) ∈ P.line) : i = k := by
  have ne : P.b ≠ j := fun e => P.ba (e.symm ▸ hj)
  have e := P.uniq h g (mem_insert_self ..) (mem_insert_self ..)
    (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_of_mem (mem_insert_self ..)) ne
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (P.fiber4 i).card by rw [P.fcard4 i hi]; decide)
  have hm : z ∈ insert P.b (insert j (P.fiber4 k)) := by
    rw [← e]; exact mem_insert_of_mem (mem_insert_of_mem hz)
  obtain ⟨hu,he⟩ := mem_filter.mp hz
  have hn : z ≠ P.b := fun t => P.bh (t ▸ hu)
  have hn' : z ≠ j := fun t => disjoint_left.mp P.ah hj (t ▸ hu)
  simp only [mem_insert,hn,hn',false_or] at hm
  exact he.symm.trans (mem_filter.mp hm).2

/-- Orient the induced derangement of the three low points. -/
theorem orient4 : ∃ a : Fin 3 → Y, (∀ i, a i ∈ P.A) ∧ Function.Injective a ∧
    (∀ x ∈ P.A, ∀ i, x = a i ∨ x = a (i+1) ∨ x = a (i+2)) ∧
    ∀ i, insert P.b (insert (a (i+1)) (P.fiber4 (a (i+2)))) ∈ P.line := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.A.card by rw [P.a3]; decide)
  obtain ⟨y,hy,hxy,h1⟩ := P.paired4 x hx
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Word).card < P.A.card by simp [hxy,P.a3])
  simp only [mem_insert,mem_singleton,not_or] at hzn
  have hxz := Ne.symm hzn.1
  have hyz := Ne.symm hzn.2
  have all : P.A = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hx,hy,hz]
    · rw [P.a3,(card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩)]
  obtain ⟨v,hv,hzv,h2⟩ := P.paired4 z hz
  have ev : v = x := by
    rw [all,mem_insert,mem_insert,mem_singleton] at hv
    rcases hv with e|e|e
    · exact e
    · subst v; exact False.elim (hxz (P.pair_inj4 hx hy h1 h2))
    · exact False.elim (hzv e.symm)
  subst v
  obtain ⟨u,hu,hyu,h3⟩ := P.paired4 y hy
  have eu : u = z := by
    rw [all,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with e|e|e
    · subst u; exact False.elim (hyz (P.pair_inj4 hy hx h3 h2))
    · exact False.elim (hyu e.symm)
    · exact e
  subst u
  refine ⟨![x,z,y],?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact hx
    · exact hz
    · exact hy
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm]
  · intro t ht i
    rw [all,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  · intro i; fin_cases i
    · exact h3
    · exact h1
    · exact h2

/-- Every u missing z already meets b and y in their joint line.
The line through u and x can meet neither the remaining highs missing z,
nor those missing y (which already met x). -/
theorem apart4 {x y z u : Y} (hx : x ∈ P.A) (hy : y ∈ P.A)
    (hall : ∀ t ∈ P.A, t = x ∨ t = y ∨ t = z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (lx : insert P.b (insert x (P.fiber4 y)) ∈ P.line)
    (ly : insert P.b (insert y (P.fiber4 z)) ∈ P.line)
    (hu : u ∈ P.fiber4 z) :
    ∃ V : Word, insert x (insert u V) ∈ P.line ∧ V.card = 3 ∧ V ⊆ P.fiber4 P.b := by
  have hu' := mem_filter.mp hu
  have nub : u ≠ P.b := fun e => P.bh (e ▸ hu'.1)
  have nux : u ≠ x := fun e => disjoint_left.mp P.ah hx (e ▸ hu'.1)
  obtain ⟨T,ht,tx,tu⟩ := (P.hit u hu'.1 x (mem_insert_of_mem hx)).mpr
    (fun e => hxz (e.symm.trans hu'.2))
  have n1 : T ≠ insert P.b (insert x (P.fiber4 y)) := by
    intro e
    rw [e,mem_insert,mem_insert] at tu
    exact hyz ((mem_filter.mp ((tu.resolve_left nub).resolve_left nux)).2.symm.trans hu'.2)
  have n2 : T ≠ insert P.b (insert y (P.fiber4 z)) := by
    intro e
    exact hxy (P.aa ht tx (by rw [e]; simp) hx hy)
  have nb : P.b ∉ T := fun tb => n1 (P.uniq ht lx tx (by simp) tb (by simp)
    (fun e => P.ba (e ▸ hx)))
  refine ⟨(T.erase x).erase u, ?_, ?_, ?_⟩
  · rw [insert_erase (mem_erase.mpr ⟨nux,tu⟩),insert_erase tx]; exact ht
  · rw [card_erase_of_mem (mem_erase.mpr ⟨nux,tu⟩),card_erase_of_mem tx,P.size T ht]
  · intro v hv
    obtain ⟨nvu,hv⟩ := mem_erase.mp hv
    obtain ⟨nvx,tv⟩ := mem_erase.mp hv
    have vh : v ∈ P.H := by
      rcases mem_insert.mp (P.sub T ht tv) with e|h
      · exact False.elim (nb (e ▸ tv))
      exact (mem_union.mp h).resolve_left (fun ha => nvx (P.aa ht tv tx ha hx))
    refine mem_filter.mpr ⟨vh,?_⟩
    rcases mem_insert.mp (P.ml v vh) with e|ha
    · exact e
    rcases hall _ ha with e|e|e
    · exact False.elim (((P.hit v vh x (mem_insert_of_mem hx)).mp ⟨T,ht,tx,tv⟩) e)
    · exact False.elim (n1 (P.uniq ht lx tv
        (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨vh,e⟩))) tx (by simp) nvx))
    · exact False.elim (n2 (P.uniq ht ly tv
        (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨vh,e⟩))) tu
        (mem_insert_of_mem (mem_insert_of_mem hu)) nvu))

private theorem triples4 (x : Y) (hx : x ∈ P.A) :
    ∃ u : Fin 3 → Y, (∀ t, u t ∈ P.fiber4 x) ∧ Function.Injective u ∧
      P.fiber4 x = {u 0,u 1,u 2} := by
  obtain ⟨i,j,k,hij,hik,hjk,h⟩ := card_eq_three.mp (P.fcard4 x hx)
  refine ⟨![i,j,k], ?_, ?_, h⟩
  · intro t; fin_cases t <;> simp [h]
  · intro s t; fin_cases s <;> fin_cases t <;> simp [hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
end Rook.Base4

namespace Rook
open Finset

theorem proto4 (P : Base4) : Nonempty (Proto4 P) := by
  obtain ⟨a,am,ai,ha,hl⟩ := P.orient4
  choose u um ui ue using fun i : Fin 3 => P.triples4 _ (am (i+2))
  have aux (i t : Fin 3) : ∃ V : Word, insert (a i) (insert (u i t) V) ∈ P.line ∧
      V.card = 3 ∧ V ⊆ P.fiber4 P.b := by
    refine P.apart4 (am i) (am (i+1)) (fun z hz => ha z hz i)
      (ai.ne ?_) (ai.ne ?_) (ai.ne ?_) ?_ (hl i) (um i t)
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · have h := hl (i+2)
      rw [show i + 2 + 1 = i by fin_cases i <;> decide,
        show i + 2 + 2 = i + 1 by fin_cases i <;> decide] at h
      exact h
  choose part rowA pc ps using aux
  refine ⟨⟨a,u,P.fiber4 P.b,part,am,fun i t => (mem_filter.mp (um i t)).1,
    fun z hz => (mem_filter.mp hz).1,ai,?_,P.mb,?_,?_,rowA,pc,ps⟩⟩
  · intro i j k l h
    have hh := (mem_filter.mp (um i j)).2
    rw [h,(mem_filter.mp (um k l)).2] at hh
    have e : k = i := add_right_cancel (ai hh)
    subst k
    exact ⟨rfl,ui i h⟩
  · intro i j h
    have hh := (mem_filter.mp (um i j)).2
    rw [(mem_filter.mp h).2] at hh
    exact P.ba (hh.symm ▸ am (i+2))
  · intro i
    have h := hl i
    rw [ue i] at h
    exact h
end Rook
#print axioms Rook.proto4

end

section
-- OA4

open Finset
namespace Rook
namespace Proto4
variable {P : Base4} (Q : Proto4 P)
private lemma same {i t s : Fin 3} {x : Y} (h : x ∈ Q.part i t) (k : x ∈ Q.part i s) : t = s := by
  have ne : Q.a i ≠ x := fun e => disjoint_left.mp P.ah (Q.am i) (e.symm ▸ Q.dm x (Q.ps _ _ h))
  have eq := P.uniq (Q.rowA i t) (Q.rowA i s) (mem_insert_self ..) (mem_insert_self ..)
    (mem_insert_of_mem (mem_insert_of_mem h)) (mem_insert_of_mem (mem_insert_of_mem k)) ne
  have hu : Q.u i t ∈ insert (Q.a i) (insert (Q.u i s) (Q.part i s)) := by
    rw [← eq]; simp
  rcases mem_insert.mp hu with e|hu
  · exact False.elim (disjoint_left.mp P.ah (Q.am i) (e ▸ Q.um i t))
  rcases mem_insert.mp hu with e|hu
  · exact (Q.ui e).2
  exact False.elim (Q.ud _ _ (Q.ps _ _ hu))

private lemma coverage (i : Fin 3) : (univ.biUnion (Q.part i)) = Q.d := by
  apply eq_of_subset_of_card_le
  · exact biUnion_subset.mpr (fun t _ => Q.ps i t)
  have pw : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (Q.part i) := by
    intro t _ s _ ne
    exact disjoint_left.mpr fun _ ht hs => ne (Q.same ht hs)
  rw [card_biUnion pw]; simp [Q.pc,Q.dc]

private lemma labels : ∃ l : Fin 3 → Q.d → Fin 3, (∀ i x, x.val ∈ Q.part i (l i x)) ∧
    (∀ i j, i ≠ j → Function.Bijective (fun x => (l i x, l j x))) := by
  have h : ∀ i (x : Q.d), ∃ t, x.val ∈ Q.part i t := by
    intro i x
    have : x.val ∈ univ.biUnion (Q.part i) := by simpa only [Q.coverage i] using x.property
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp this
    exact ⟨t,ht⟩
  choose l m using h
  refine ⟨l, m, ?_⟩
  intro i j ne
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by simp [Q.dc]⟩
  intro x y he
  obtain ⟨hi,hj⟩ := Prod.mk.inj he
  have hyi := m i y
  have hyj := m j y
  rw [← hi] at hyi
  rw [← hj] at hyj
  apply Subtype.ext
  by_contra n
  have eq := P.uniq (Q.rowA i (l i x)) (Q.rowA j (l j x))
    (mem_insert_of_mem (mem_insert_of_mem (m i x))) (mem_insert_of_mem (mem_insert_of_mem (m j x)))
    (mem_insert_of_mem (mem_insert_of_mem hyi)) (mem_insert_of_mem (mem_insert_of_mem hyj)) n
  have ha : Q.a j ∈ insert (Q.a i) (insert (Q.u i (l i x)) (Q.part i (l i x))) := by rw [eq]; simp
  exact ne (Q.ai (P.aa (Q.rowA _ _) (mem_insert_self ..) ha (Q.am _) (Q.am _)))

/-- Normalize the order-three Latin square by relabeling second and third symbols. -/
private lemma lat (L : Fin 3 → Fin 3 → Fin 3) (r : ∀ t, Function.Injective (L t))
    (c : ∀ s, Function.Injective (fun t => L t s)) :
    ∃ p : Equiv.Perm (Fin 3), ∀ t s, L t (p s) = L (t+s) 0 := by
  let e := Equiv.ofBijective _ (r 0).bijective_of_finite
  let f := Equiv.ofBijective _ (c 0).bijective_of_finite
  let p := f.trans e.symm
  have p0 : p 0 = 0 := e.symm_apply_apply 0
  have p1 (s) : L 0 (p s) = L s 0 := e.apply_symm_apply (f s)
  have neq (t s v : Fin 3) (hv : L t (p s) = L v 0) :
      (v = s ↔ t = 0) ∧ (v = t ↔ s = 0) := by
    constructor
    · rw [← (c 0).eq_iff,← hv,← p1, (c _).eq_iff]
    · rw [← (c 0).eq_iff,← hv,(r t).eq_iff, ← p0,p.injective.eq_iff,p0]
  have off (t s : Fin 3) (h : t ≠ s) : L t (p s) = L (t+s) 0 := by
    obtain ⟨v,hv⟩ := (c 0).bijective_of_finite.2 (L t (p s))
    have hv' : L t (p s) = L v 0 := hv.symm
    have small : ∀ a b z : Fin 3, a ≠ b → ((z=b ↔ a=0) ∧ (z=a ↔ b=0)) → z=a+b := by decide
    rw [hv',small t s v h (neq t s v hv')]
  refine ⟨p,fun t s => ?_⟩
  by_cases h : t = s
  · subst s
    obtain ⟨v,hv⟩ := (c 0).bijective_of_finite.2 (L t (p t))
    have hv' : L t (p t) = L v 0 := hv.symm
    have excl : ∀ s, t ≠ s → v ≠ t+s := by
      intro s h ne
      exact h (p.injective (r t (by rw [hv',ne,off t s h])))
    have small : ∀ a z : Fin 3, (∀ b, a ≠ b → z ≠ a+b) → z=a+a := by decide
    rw [hv', small _ _ excl]
  exact off t s h

private lemma normalize : ∃ (q : Fin 3 → Fin 3 → Fin 3) (d : Fin 3 → Fin 3 → Y),
    (∀ i, Function.Injective (q i)) ∧ (∀ i j, d i j ∈ Q.d) ∧
    (∀ i j k l, d i j = d k l → i=k ∧ j=l) ∧
    (∀ i t, Q.part i (q i t) = {d 0 t, d 1 (t-i), d 2 (t-2*i)}) := by
  obtain ⟨l, hl, bij⟩ := Q.labels
  let e := Equiv.ofBijective _ (bij 0 1 (by decide))
  let z (t s) := e.symm (t,s)
  have l0 (t s) : l 0 (z t s) = t := congrArg Prod.fst (e.apply_symm_apply (t,s))
  have l1 (t s) : l 1 (z t s) = s := congrArg Prod.snd (e.apply_symm_apply (t,s))
  let L (t s) := l 2 (z t s)
  have r (t) : Function.Injective (L t) := by
    intro a b h
    have eq : z t a = z t b := (bij 0 2 (by decide)).1 (Prod.ext ((l0 _ _).trans (l0 _ _).symm) h)
    rw [← l1 t a,eq,l1]
  have c (s) : Function.Injective (fun t => L t s) := by
    intro a b h
    have eq : z a s = z b s := (bij 1 2 (by decide)).1 (Prod.ext ((l1 _ _).trans (l1 _ _).symm) h)
    rw [← l0 a s,eq,l0]
  obtain ⟨p, hp⟩ := lat L r c
  let q (i t : Fin 3) := if i = 0 then t else if i = 1 then p t else L (-t) 0
  let d (i j : Fin 3) := z j (p (j+i))
  have qi (i) : Function.Injective (q i) := by
    by_cases h : i = 0
    · intro a b he; simpa [q,h] using he
    by_cases g : i = 1
    · simpa [q,h,g] using p.injective
    intro a b he
    simp only [q, ite_eq_right h, ite_eq_right g] at he
    exact neg_injective ((c 0) he)
  have di (i j k m) (h : (d i j).val = (d k m).val) : i=k ∧ j=m := by
    have eq : d i j = d k m := Subtype.ext h
    have h0 : j = m := (l0 _ _).symm.trans ((congrArg (l 0) eq).trans (l0 _ _))
    subst m
    exact ⟨add_left_cancel (p.injective ((l1 _ _).symm.trans ((congrArg (l 1) eq).trans (l1 _ _)))),rfl⟩
  have pos (i x y) : l i (d x y) = q i (y+x*i) := by
    fin_cases i
    · simp [q,d,l0]
    · simp [q,d,l1]
    · change L y (p (y+x)) = L (-(y+x*2)) 0
      rw [hp,show y+(y+x) = -(y+x*2) from (by decide : ∀ a b : Fin 3, a+(a+b) = -(a+b*2)) y x]
  have part (i t x) : (d x (t-x*i)).val ∈ Q.part i (q i t) := by
    have h := hl i (d x (t-x*i))
    rwa [pos,sub_add_cancel] at h
  refine ⟨q,fun i j => (d i j).val,qi,fun _ _ => Subtype.property _,di,?_⟩
  intro i t
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨by simpa using part i t 0,by simpa using part i t 1,part i t 2⟩
  have ne (a b j k : Fin 3) (h : a ≠ b) : (d a j).val ≠ (d b k).val := fun e => h (di _ _ _ _ e).1
  simp [Q.pc,card_insert_of_notMem,ne 0 1 _ _ (by decide),ne 0 2 _ _ (by decide),ne 1 2 _ _ (by decide)]

private lemma perm_image (u q : Fin 3 → Y) (p : Fin 3 → Fin 3) (h : Function.Injective p)
    (hu : ∀ i, q i = u (p i)) : ({q 0,q 1,q 2} : Word) = {u 0,u 1,u 2} := by
  have E (f : Fin 3 → Y) : ({f 0,f 1,f 2} : Word) = univ.image f := by
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]; simp
  rw [E,E,show q = u ∘ p from funext hu, ← Finset.image_image]
  congr 1
  exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injective _ h])
end Proto4

theorem frame4 (P : Base4) (Q : Proto4 P) : Nonempty (Frame4 P) := by
  obtain ⟨q,d,qi,dm,di,hh⟩ := Q.normalize
  refine ⟨⟨Q.a,fun i j => Q.u i (q i j),d,Q.am,fun _ _ => Q.um _ _,
    fun i j => Q.dm _ (dm i j),Q.ai,?_,di _ _ _ _,?_,?_,?_⟩⟩
  · intro i j k l he
    obtain ⟨rfl,h⟩ := Q.ui he
    exact ⟨rfl, qi _ h⟩
  · intro i j k l he
    exact Q.ud _ _ (he.symm ▸ dm k l)
  · intro i
    rw [Proto4.perm_image (Q.u i) (fun j => Q.u i (q i j)) _ (qi i) (fun _ => rfl)]
    exact Q.rowB i
  · intro i t
    simpa only [hh] using Q.rowA i (q i t)
end Rook
#print axioms Rook.frame4

end

section
-- Last4


namespace Rook.Frame4
open Finset
variable {P : Base4} (F : Frame4 P)

private def stripe (k t : Fin 3) : Word :=
  {F.a k, F.u k t, F.d 0 t, F.d 1 (t-k), F.d 2 (t-2*k)}

private lemma stripe_iff (k t i j : Fin 3) : F.d i j ∈ F.stripe k t ↔ t = j + i*k := by
  have ha : F.d i j ≠ F.a k := fun e => disjoint_left.mp P.ah (F.am k) (e ▸ F.dm i j)
  have hd (a b : Fin 3) : F.d i j = F.d a b ↔ i = a ∧ j = b :=
    ⟨fun e => F.di e, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [stripe, mem_insert, mem_singleton, ha, Ne.symm (F.ud k t i j), hd, false_or]
  clear hd ha
  revert k t i j
  decide +kernel

private lemma aAll (y : Y) (hy : y ∈ P.A) : ∃ k, F.a k = y := by
  have e : univ.image F.a = P.A := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => F.am i) (by rw [card_image_of_injective _ F.ai, P.a3]; decide)
  rw [← e, mem_image] at hy
  exact ⟨hy.choose, hy.choose_spec.2⟩

private lemma no_b {i j : Fin 3} {W : Word} (hw : W ∈ P.line) (hm : F.d i j ∈ W) : P.b ∉ W := by
  have hn (y) (hy : y ∈ P.A) : P.miss (F.d i j) ≠ y := by
    obtain ⟨k,rfl⟩ := F.aAll y hy
    apply (P.hit _ (F.dm i j) _ (mem_insert_of_mem hy)).mp
    exact ⟨_, F.rowA k (j+i*k), mem_insert_self .., (F.stripe_iff _ _ _ _).mpr rfl⟩
  intro hb
  have nb := (P.hit _ (F.dm i j) _ (mem_insert_self ..)).mp ⟨_, hw, hb, hm⟩
  exact hn _ ((mem_insert.mp (P.ml _ (F.dm i j))).resolve_left nb) rfl

private lemma no_a {i j : Fin 3} {W : Word} (hw : W ∈ P.line)
    (h1 : F.d i (j+1) ∈ W) (h2 : F.d i (j+2) ∈ W) : Disjoint W P.A := by
  apply disjoint_left.mpr
  intro y hy ha
  obtain ⟨k,rfl⟩ := F.aAll y ha
  let t := j+1+i*k
  have neq : F.a k ≠ F.d i (j+1) := fun e => disjoint_left.mp P.ah ha (e ▸ F.dm i _)
  have e : W = F.stripe k t := P.uniq hw (F.rowA k t) hy (mem_insert_self ..) h1
    ((F.stripe_iff k t _ _).mpr rfl) neq
  rw [e, F.stripe_iff] at h2
  have hh := add_right_cancel h2
  exact (show (1 : Fin 3) ≠ 2 by decide) (add_left_cancel hh)

private lemma get_u {i j : Fin 3} {W : Word} (hw : W ∈ P.line)
    (h1 : F.d i (j+1) ∈ W) (h2 : F.d i (j+2) ∈ W) (k : Fin 3) : F.u k (j+k*i) ∈ W := by
  have nb := F.no_b hw h1
  have na := F.no_a hw h1 h2
  have zero := P.away4 W hw
  rw [ite_eq_right nb, disjoint_iff_inter_eq_empty.mp na, card_empty, add_zero, card_eq_zero] at zero
  have hit : ¬ Disjoint W {P.b, F.a (k+1), F.u k 0, F.u k 1, F.u k 2} := by
    intro e
    have hm := mem_filter.mpr ⟨F.rowB k, e⟩
    rw [zero] at hm
    exact notMem_empty _ hm
  obtain ⟨y, hy, m⟩ := not_disjoint_iff.mp hit
  simp only [mem_insert, mem_singleton] at m
  obtain ⟨t,ht⟩ : ∃ t, F.u k t ∈ W := by
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact (nb hy).elim
    · exact (disjoint_left.mp na hy (F.am _)).elim
    · exact ⟨_,hy⟩
    · exact ⟨_,hy⟩
    · exact ⟨_,hy⟩
  have avoid (s) (hs : F.d i s ∈ W) : t ≠ s+i*k := by
    intro e
    have eq : W = F.stripe k t := P.uniq hw (F.rowA k t) ht
      (mem_insert_of_mem (mem_insert_self ..)) hs ((F.stripe_iff _ _ _ _).mpr e) (F.ud _ _ _ _)
    exact disjoint_left.mp na (eq.symm ▸ (show F.a k ∈ F.stripe k t from mem_insert_self ..)) (F.am k)
  have tri : ∀ t j i k : Fin 3, t ≠ j+1+i*k → t ≠ j+2+i*k → t = j+k*i := by decide +kernel
  rwa [← tri _ _ _ _ (avoid _ h1) (avoid _ h2)]

/-- Every two d-points in one row determine a line with no low points.
Thus this line must intersect each of the three lines through b, and the
stripes force the label of each intersection. -/
theorem last : F.Last := by
  intro i j
  obtain ⟨W, hw, h1, h2⟩ := P.hh _ (F.dm i (j+1)) _ (F.dm i (j+2))
  have h0 := F.get_u hw h1 h2 0
  have h3 := F.get_u hw h1 h2 1
  have h4 := F.get_u hw h1 h2 2
  rw [zero_mul, add_zero] at h0
  rw [one_mul] at h3
  have hd : F.d i (j+1) ≠ F.d i (j+2) := fun e =>
    (show (1 : Fin 3) ≠ 2 by decide) (add_left_cancel (F.di e).2)
  have du (a b c) : F.d i a ≠ F.u b c := Ne.symm (F.ud b c i a)
  have uu (a b c d) : F.u a b = F.u c d ↔ a = c ∧ b = d :=
    ⟨fun e => F.ui e, by rintro ⟨rfl,rfl⟩; rfl⟩
  suffices ({F.d i (j+1), F.d i (j+2), F.u 0 j, F.u 1 (j+i), F.u 2 (j+2*i)} : Word) = W by
    rwa [this]
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,h1,h2,h0,h3,h4]
  rw [P.size _ hw]
  simp [card_insert_of_notMem, hd, du, uu]

end Rook.Frame4
#print axioms Rook.Frame4.last

end

section
-- Canon4





namespace Rook
open CWBounds Finset SmallLeave

/-- Every saturated link with four low neighbours is a relabeling of model4. -/
theorem canon4 {C : Code} {x : Y} (hc : IsCode 23 8 6 C) (a : deg C {x} = 21)
    (hk : (L C x).card = 4) :
    ∃ e : Equiv.Perm Y, e 22 = x ∧ ∀ w ∈ model4, insert x (w.map e.toEmbedding) ∈ C := by
  obtain ⟨P, hx, hp⟩ := extract4 hc a hk
  obtain ⟨Q⟩ := proto4 P
  obtain ⟨F⟩ := frame4 P Q
  obtain ⟨e, he, hm⟩ := assemble4 F F.last x hx
  exact ⟨e, he, fun w hw => hp _ (hm w hw)⟩

end Rook
#print axioms Rook.canon4

end

section
-- Strong23

open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y} {v : Y → ℚ} {k : ℕ}
set_option maxHeartbeats 5000000
def niceS (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) :=
 k ≤ 4 ∧ ∀ i, H d G i + 1 ≥ 4*d i ∧ (2 ≤ d i → H d G i ≥ 4*d i) ∧ (2 ≤ d i → H d G i ≥ 8) ∧ (k = 4 → 2 ≤ d i → H d G i ≥ 9)

def testS (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) : Prop :=
 (∑ i, d i) = 5 → (∑ i, ∑ j, G i j) + 2 = 2*k → piv k (N d G) = true ∨ niceS d G
instance (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) : Decidable (testS d G) := by unfold testS niceS; infer_instance
lemma check3S : ∀ (b0 b1 b2 : Fin 3) (a01 a02 a12 : Fin 2), testS (k:=3)
  ![b0.val + 1, b1.val + 1, b2.val + 1]
  ![![0, a01.val, a02.val],
    ![a01.val, 0, a12.val],
    ![a02.val, a12.val, 0]] := by decide +kernel
lemma classifyS {k : ℕ} (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ)
    (hd : (∑ i, d i) = 5) (hp : ∀ i, 1 ≤ d i)
    (hg : (∑ i, ∑ j, G i j) + 2 = 2*k) (hb : ∀ i j, G i j ≤ 1)
    (hs : ∀ i j, G i j = G j i) (hz : ∀ i, G i i = 0)
    (v : Fin k → ℚ) (hn : ∃ i, v i ≠ 0) (hv : ∀ i, (∑ j, (N d G i j : ℚ)*v j) = 0) : niceS d G := by
  by_cases hk : k ≤ 3
  swap
  · have hh := Rook.classify d G hd hp hg hb hs hz v hn hv
    refine ⟨hh.1, fun i => ?_⟩
    have := hh.2 i
    have q := sum_le_sum (s:=univ.erase i) (fun j _ => hp j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id,mul_one] at q
    have z := add_sum_erase univ d (mem_univ i)
    have lk := hh.1
    have tt := this.2.2 (by omega)
    omega
  have hk5 : k ≤ 5 := by
    have := sum_le_sum (s:=univ) (fun i _ => hp i)
    simpa [hd] using this
  have bd (i) : d i - 1 < 6-k := by
    have q := sum_le_sum (s:=univ.erase i) (fun j _ => hp j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id,mul_one] at q
    have t := add_sum_erase univ d (mem_univ i)
    have := hp i
    omega
  by_cases small : k ≤ 2
  · refine ⟨by omega, fun i => ?_⟩
    have t := sum_le_sum (s:=univ.erase i) (fun j _ => hb i j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id,mul_one] at t
    have q := add_sum_erase univ (G i) (mem_univ i)
    rw [hz] at q
    have := hp i
    unfold H
    omega
  suffices testS d G by
    rcases this hd hg with he|he
    · obtain ⟨i,u⟩ := hn; exact (u (nonsing _ he v hv i)).elim
    exact he
  let b : Fin k → Fin (6-k) := fun i => ⟨d i-1, bd i⟩
  let a : Fin k → Fin k → Fin 2 := fun i j => ⟨G i j, Nat.lt_succ_of_le (hb i j)⟩
  have u (i) : (b i).val+1=d i := Nat.sub_add_cancel (hp i)
  have l (i j) : (a i j).val = G i j := rfl
  have : k = 3 := by omega
  subst k
  · have chk := check3S (b 0) (b 1) (b 2) (a 0 1) (a 0 2) (a 1 2)
    simp only [u,l] at chk
    convert chk using 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _
lemma satStrong (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    (L C x).card ≤ 4 ∧ ∀ y ∈ L C x, h C x y + 1 ≥ 4*D C x y ∧
      (2 ≤ D C x y → h C x y ≥ 4*D C x y) ∧ (2 ≤ D C x y → h C x y ≥ 8) ∧ ((L C x).card = 4 → 2 ≤ D C x y → h C x y ≥ 9) := by
  obtain ⟨v,hn,kv⟩ := kernel hc a
  let k := (L C x).card
  let e : Fin k ≃ L C x := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let f := fun i => (e i).val
  let d := fun i => D C x (f i)
  let G := fun i j => U C x (f i) (f j)
  let w := fun i => v (f i)
  have mem (i) : f i ∈ L C x := (e i).property
  have onto (y) (m : y ∈ L C x) : ∃ i, f i = y := by
    obtain ⟨i,q⟩ := e.surjective ⟨y,m⟩;exact ⟨i,congrArg Subtype.val q⟩
  have hEq (i) : H d G i = h C x (f i) := by
    have b := splitU hc (neqL (mem i))
    rw [H,show (∑ j, G i j) = ∑ y ∈ L C x, U C x (f i) y from overL e (U C x (f i))]
    unfold d;omega
  have t : niceS d G := by
    refine classifyS d G ?_ ?_ ?_ ?_ ?_ ?_ w ?_ ?_
    rotate_left 6
    · obtain ⟨i,m,r⟩ := lowNZ hc a kv hn
      obtain ⟨j,rfl⟩ := onto i m
      exact ⟨j,r⟩
    · intro i
      rw [mulN]
      simp_rw [hEq]
      rw [show (∑ j, (4 + (h C x (f j) : ℚ)) * w j) =
          ∑ y ∈ L C x, (4 + (h C x y : ℚ))*v y from overL e (fun y => (4+(h C x y : ℚ))*v y),
        totalEq hc a kv,
        show (∑ j, (G i j : ℚ)*w j) = (∑ y ∈ L C x, (U C x (f i) y : ℚ)*v y) from
          overL e (fun y => (U C x (f i) y : ℚ)*v y)]
      unfold d w k
      linear_combination (26-((L C x).card : ℚ))*(lowEq hc a kv (mem i))
    · rw [show (∑ i, d i) = ∑ y ∈ L C x, D C x y from overL e (D C x),LsumD]
      have := totalD hc x;omega
    · exact fun i => inL.mp (mem i)
    · have r (i) : (∑ j, G i j) = ∑ y ∈ L C x, U C x (f i) y := overL e (U C x (f i))
      simp_rw [r]
      rw [show (∑ i, ∑ y ∈ L C x, U C x (f i) y) = ∑ z ∈ L C x, ∑ y ∈ L C x, U C x z y from
        overL e (fun z => ∑ y ∈ L C x, U C x z y)]
      exact sumLL hc a
    · exact fun i j => leU
    · exact fun i j => flipU
    · intro i;simp [G,U]
  refine ⟨t.1,?_⟩
  intro y m;obtain ⟨i,rfl⟩ := onto y m
  rw [← hEq];exact t.2 i
end Rook


end

section
-- Pay23

namespace Rook
open Finset CWBounds SmallLeave
def RP (C : Code) (x y : Y) := if deg C {x} = 21 then min 3 (D C x y) - 1 else 0
def r (C : Code) (y : Y) := ∑ x, RP C x y
def jPay (C : Code) (y : Y) := ∑ x, if deg C {x} = 21 then I C x y else 0
end Rook

end

section
-- Singleton23

open CWBounds Finset SmallLeave
namespace Rook
namespace Single
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000

def B (C : Code) (y : Y) := C.filter ({y} ⊆ ·)
def l (C : Code) (y : Y) (W : Word) := (L C y ∩ W).card
def s (C : Code) (y x : Y) := ∑ W ∈ B C y, if x ∈ W then (if l C y W = 1 then 1 else 0) else 0
def q (C : Code) (y x : Y) := ∑ W ∈ B C y, if x ∈ W then l C y W else 0
lemma incid (C : Code) (y x : Y) : (∑ W ∈ B C y, if x ∈ W then 1 else 0) = deg C {y,x} := by
  rw [← card_filter,B,filter_filter,deg]
  congr 1;ext;simp [insert_subset_iff]
lemma incid3 (C : Code) (y x z : Y) :
    (∑ W ∈ B C y, if x ∈ W then (if z ∈ W then 1 else 0) else 0) = deg C {y,x,z} := by
  simp_rw [← ite_and]
  rw [← card_filter,B,filter_filter,deg]
  congr 1;ext;simp [insert_subset_iff]
lemma cross (C : Code) (y : Y) (f : Word → ℕ) :
    (∑ x ∈ L C y, ∑ W ∈ B C y, if x ∈ W then f W else 0) =
      ∑ W ∈ B C y, l C y W * f W := by
  rw [sum_comm]
  apply sum_congr rfl;intro W _
  rw [← sum_filter,sum_const,smul_eq_mul,l,show (L C y).filter (· ∈ W) = L C y ∩ W by ext;simp]
lemma lin (hc : IsCode 23 8 6 C) (y : Y) :
    (∑ W ∈ B C y, l C y W) + (∑ x, D C y x) = 5 * (L C y).card := by
  have t := cross C y (fun _ => 1)
  simp_rw [incid,mul_one] at t
  rw [← t,← LsumD,← sum_add_distrib,mul_comm]
  suffices (∑ x ∈ L C y, (deg C {y,x} + D C y x)) = ∑ _x ∈ L C y, 5 by simpa using this
  apply sum_congr rfl;intro x m
  rw [D,ite_eq_right (neqL m)];have := two hc (neqL m);omega
lemma wall (hc : IsCode 23 8 6 C) (m : x ∈ L C y) :
    q C y x + (∑ z ∈ L C y, U C y x z) + 1 = (L C y).card + deg C {y,x} := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have p : (∑ z ∈ L C y, deg C {y,x,z}) = q C y x := by
    simp_rw [← incid3];rw [sum_comm,q]
    apply sum_congr rfl;intro W _
    by_cases k : x ∈ W
    · simp only [k,ite_true];rw [← card_filter,l,show (L C y).filter (· ∈ W) = L C y ∩ W by ext;simp]
    simp [k]
  have eq := sum_congr (s₁:=L C y) rfl (fun z n => show
      deg C {y,x,z} + U C y x z + (if z=x then 1 else 0) = 1 + (if z=x then deg C {y,x} else 0) by
    by_cases a : z=x
    · subst z;simp [U,add_comm]
    have t := neqL m; have w := neqL n
    have v := h3 {y,x,z} (by simp [t,w,(Ne.symm a)])
    simp [U,t,w,(Ne.symm a),a];omega)
  simp only [sum_add_distrib,p,sum_ite_eq',m,ite_true,sum_const,smul_eq_mul,mul_one] at eq
  exact eq
lemma holes (hc : IsCode 23 8 6 C) (y : Y) :
    (∑ x ∈ L C y, ∑ z ∈ L C y, U C y x z) + 22 =
      2 * (L C y).card + 4 * (∑ x, D C y x) + iScore C y := by
  have c := sum_congr (s₁:=F C y) rfl fun z n => splitU hc (inF.mp n).1
  have t : (∑ z ∈ F C y, ∑ x ∈ L C y, U C y z x) = ∑ x ∈ L C y, h C y x := by
    rw [sum_comm];exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => flipU
  have v : (∑ z ∈ F C y, (1 + 4*D C y z)) = (F C y).card := by
    rw [sum_congr rfl (show ∀ z ∈ F C y, 1 + 4*D C y z = 1 by intro z n;rw [fullD n])];simp
  rw [sum_add_distrib,t,v] at c
  have b := sum_congr (s₁:=L C y) rfl fun x n => splitU hc (neqL n)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,LsumD] at b
  have := sizes hc y;unfold iScore;omega
lemma upper (hc : IsCode 23 8 6 C) (hy : deg C {y} ≠ 21) :
    2 * (∑ x ∈ L C y, s C y x) + 23 * (L C y).card + 6 * A C y + iScore C y ≤
      (L C y).card^2 + 142 := by
  have e := sum_congr (s₁:=L C y) rfl fun x m => wall hc m
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_add_distrib,sum_const,smul_eq_mul] at e
  have n := cross C y (fun _ => 1)
  simp_rw [incid,mul_one] at n
  rw [n] at e
  have b : 2 * (∑ x ∈ L C y, s C y x) + 5 * (∑ W ∈ B C y, l C y W) ≤
      (∑ x ∈ L C y, q C y x) + 6 * deg C {y} := by
    unfold s q
    rw [cross,cross,show 6 * deg C {y} = ∑ _W ∈ B C y, 6 by simp [deg,B,Nat.mul_comm],
      mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum;intro W _
    generalize l C y W = t
    split
    · subst t;decide
    have : t ≤ 2 ∨ 3 ≤ t := by omega
    rcases this with g|g
    · interval_cases t <;> first | contradiction | decide
    nlinarith
  have t := T1 hc y;rw [ns,ite_eq_right hy] at t
  have h1 := lin hc y;have h2 := holes hc y;rw [pow_two];omega
lemma lower (hc : IsCode 23 8 6 C) (m : x ∈ L C y) :
    6 + h C x y ≤ D C x y + (L C y).card + I C x y + s C y x := by
  have a := wall hc m
  have n := splitU hc (neqL m)
  have r := h_add hc (neqL m).symm
  rw [swapD] at n
  have d := two hc (neqL m)
  have t : 2 * deg C {y,x} ≤ q C y x + s C y x := by
    rw [← incid,q,s,mul_sum,← sum_add_distrib]
    apply sum_le_sum;intro W _
    by_cases i : x ∈ W
    · have : 0 < l C y W := card_pos.mpr ⟨x,mem_inter.mpr ⟨m,i⟩⟩
      simp only [i,ite_true];split <;> omega
    simp [i]
  rw [swapD (x:=x) (y:=y),D,ite_eq_right (neqL m)] at r n ⊢
  omega
lemma nod (hc : IsCode 23 8 6 C) (hy : deg C {y} ≠ 21) (m : x ∈ L C y) (d : D C x y ≤ A C y) :
    s C y x = 0 := by
  unfold s;apply sum_eq_zero;intro W n
  split_ifs with p e
  · obtain ⟨c,a⟩ := mem_filter.mp n
    have wy : y ∈ W := singleton_subset_iff.mp a
    let Z := W.erase y
    have sz : Z.card = 5 := by rw [show Z = W.erase y by rfl, card_erase_of_mem wy,hc.1 W c]
    have mx : x ∈ Z := mem_erase.mpr ⟨(neqL m).symm,p⟩
    have r : (∑ z ∈ Z, deg C {y,z}) = ∑ T ∈ B C y, (Z ∩ T).card := by
      simp_rw [← incid];rw [sum_comm]
      apply sum_congr rfl;intro T _
      rw [← card_filter,show Z.filter (· ∈ T) = Z ∩ T by ext;simp]
    have k : (∑ z ∈ Z, deg C {y,z}) + D C y x = 25 := by
      have g := sum_congr (s₁:=Z) rfl fun z b => show deg C {y,z} + (if z=x then D C y x else 0) = 5 by
        have u := (mem_erase.mp b).1.symm
        have w := two hc u
        by_cases f : z=x
        · subst z;rw [ite_eq_left rfl,D,ite_eq_right u];omega
        have lz : z ∉ L C y := by
          intro j
          have h1 : (L C y ∩ W).card ≤ 1 := e.le
          exact f (card_le_one.mp h1 z (mem_inter.mpr ⟨j,(mem_erase.mp b).2⟩) x (mem_inter.mpr ⟨m,p⟩))
        rw [inL,D,ite_eq_right u] at lz
        rw [ite_eq_right f];omega
      simpa only [sum_add_distrib,sum_ite_eq',mx,ite_true,sum_const,smul_eq_mul,sz] using g
    have h : (∑ T ∈ B C y, (Z ∩ T).card) ≤ ∑ T ∈ B C y, (1 + if T=W then 4 else 0) := by
      apply sum_le_sum;intro T b
      by_cases a : T=W
      · rw [ite_eq_left a];exact (card_le_card inter_subset_left).trans sz.le
      rw [ite_eq_right a]
      obtain ⟨b,t⟩ := mem_filter.mp b
      have l1 := pk hc c b (Ne.symm a)
      have l2 : y ∈ W ∩ T := mem_inter.mpr ⟨wy,singleton_subset_iff.mp t⟩
      rw [show Z ∩ T = (W ∩ T).erase y by ext;simp [Z],card_erase_of_mem l2];omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq',ite_eq_left n,← r] at h
    change _ ≤ deg C {y} + 4 at h
    rw [swapD] at d;unfold A at d;have := cap1 hc y;omega
  all_goals rfl
end Single
open Single

theorem singles {C : Code} (hc : IsCode 23 8 6 C) (y : Y) (hy : deg C {y} ≠ 21) :
    ∃ s : Y → ℕ, (2 * (∑ x, s x) + 23 * (L C y).card + 6 * A C y + iScore C y ≤ (L C y).card^2 + 142) ∧
    (∀ x, D C x y ≤ A C y → s x = 0) ∧
    ∀ x, 2 ≤ D C x y → 6 + h C x y ≤ D C x y + (L C y).card + I C x y + s x := by
  refine ⟨fun x => if x ∈ L C y then s C y x else 0, ?_, ?_, ?_⟩
  · rw [← sum_filter,show (univ.filter fun x => x ∈ L C y) = L C y by ext;simp]
    exact upper hc hy
  · intro x d;dsimp only;split;next m => exact nod hc hy m d
    rfl
  · intro x d
    have m := swapL.mp (show y ∈ L C x from inL.mpr (by omega))
    dsimp only;rw [ite_eq_left m];exact lower hc m
end Rook
#print axioms Rook.singles

end

section
-- OA23

open CWBounds Finset SmallLeave
namespace Rook.OA
set_option maxHeartbeats 1500000
structure Array4 where
  G : Code
  f : Word → Word
  p : Y → Word
  w : Word → Y
  count : G.card = 16
  size : ∀ R ∈ G, (f R).card = 4
  reg : ∀ R ∈ G, ∀ z ∈ f R, (G.filter (fun T => z ∈ f T)).card = 4
  linear : ∀ R ∈ G, ∀ T ∈ G, R ≠ T → (f R ∩ f T).card ≤ 1
  own : ∀ T ∈ G, ∀ z ∈ f T, z ∈ p z ∧ ∀ x ∈ p z, p x = p z
  grp : ∀ R ∈ G, ∀ z ∈ f R, (p z).card = 4 ∧ ∀ T ∈ G, (f T ∩ p z).card = 1
  unq : ∀ R ∈ G, ∀ T ∈ G, R ≠ T → w R = w T → Disjoint (f R) (f T)
  small : ∃ R ∈ G, (G.filter fun T => w T = w R).card = 3
  big : ∀ R ∈ G, 3 ≤ (G.filter fun T => w T = w R).card
namespace Array4
variable (D : Array4) {R T : Word} {x : Y}
lemma other (a : R ∈ D.G) (b : T ∈ D.G) (_e : Disjoint (D.f R) (D.f T))
    (m : x ∈ D.f R) (Z : Word) (z : Z.card = 4)
    (g : ∀ U ∈ D.G, (D.f U ∩ Z).card = 1) (l : x ∉ Z) :
    ∃ U ∈ D.G, x ∈ D.f U ∧ (D.f T ∩ Z) ⊆ D.f U := by
  let S := D.G.filter (fun U => x ∈ D.f U)
  have h : Z ⊆ S.biUnion D.f := by
    have t : S.biUnion (fun U => D.f U ∩ Z) = Z := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro y c;obtain ⟨U,_,u⟩ := mem_biUnion.mp c; exact (mem_inter.mp u).2
      rw [card_biUnion]
      · rw [sum_congr rfl (show ∀ U ∈ S, (D.f U ∩ Z).card = 1 from fun U u => g U (mem_filter.mp u).1),sum_const,smul_eq_mul,mul_one,z]
        exact (D.reg R a x m).ge
      intro U u V v n
      obtain ⟨u,i⟩ := mem_filter.mp u;obtain ⟨v,j⟩ := mem_filter.mp v
      apply disjoint_left.mpr;intro y c d
      obtain ⟨c,k⟩ := mem_inter.mp c
      have := card_le_one.mp (D.linear U u V v n) x (mem_inter.mpr ⟨i,j⟩) y (mem_inter.mpr ⟨c,(mem_inter.mp d).1⟩)
      exact l (this.symm ▸ k)
    conv => lhs;rw [← t]
    intro y c;obtain ⟨U,u,i⟩ := mem_biUnion.mp c;exact mem_biUnion.mpr ⟨U,u,(mem_inter.mp i).1⟩
  obtain ⟨y,c⟩ := card_eq_one.mp (g T b)
  obtain ⟨U,u,i⟩ := mem_biUnion.mp (h (mem_inter.mp (show y ∈ D.f T ∩ Z by rw [c];simp)).2)
  exact ⟨U,(mem_filter.mp u).1,(mem_filter.mp u).2,by rw [c];exact singleton_subset_iff.mpr i⟩
lemma close (a : R ∈ D.G) (b : T ∈ D.G) {U : Word} (c : U ∈ D.G) (r : R ≠ U)
    (e : Disjoint (D.f R) (D.f T)) (f : Disjoint (D.f U) (D.f T)) : Disjoint (D.f R) (D.f U) := by
  apply disjoint_left.mpr;intro x m n
  let S := (D.G.filter fun V => x ∈ D.f V) \ {R,U}
  have sz : S.card = 2 := by
    have h : {R,U} ⊆ D.G.filter fun V => x ∈ D.f V := by
      simp [insert_subset_iff,a,c,m,n]
    rw [show S = _ from rfl,card_sdiff_of_subset h,D.reg R a x m];simp [r]
  have t : (D.f T \ D.p x) ⊆ S.biUnion (fun V => D.f V ∩ D.f T) := by
    intro z l
    obtain ⟨k,g⟩ := mem_sdiff.mp l
    obtain ⟨i,j⟩ := D.grp T b z k
    obtain ⟨V,v,u,h⟩ := D.other a b e m (D.p z) i j (by
      intro h;apply g;rw [(D.own T b z k).2 x h];exact (D.own T b z k).1)
    have w := h (mem_inter.mpr ⟨k,(D.own T b z k).1⟩)
    refine mem_biUnion.mpr ⟨V,mem_sdiff.mpr ⟨mem_filter.mpr ⟨v,u⟩,?_⟩,mem_inter.mpr ⟨w,k⟩⟩
    simp only [mem_insert,mem_singleton];rintro (rfl|rfl)
    · exact disjoint_left.mp e w k
    · exact disjoint_left.mp f w k
  have z := (card_le_card t).trans card_biUnion_le
  have p : (∑ V ∈ S, (D.f V ∩ D.f T).card) ≤ ∑ _V ∈ S, 1 := by
    apply sum_le_sum;intro V v
    obtain ⟨u,i⟩ := mem_filter.mp (mem_sdiff.mp v).1
    apply D.linear V u T b;intro h;subst V;exact disjoint_left.mp e m i
  have w := z.trans p
  rw [sum_const,smul_eq_mul,sz,card_sdiff,D.size T b,inter_comm,(D.grp R a x m).2 T b] at w
  omega
def cl (R : Word) := D.G.filter (fun T => R = T ∨ Disjoint (D.f R) (D.f T))
lemma cl_card (a : R ∈ D.G) : (D.cl R).card = 4 := by
  have s := sum_congr (s₁:=D.f R) rfl (fun x m => D.reg R a x m)
  simp_rw [card_filter] at s
  rw [sum_comm,sum_const,smul_eq_mul,D.size R a] at s
  have p : (∑ T ∈ D.G, ∑ x ∈ D.f R, if x ∈ D.f T then 1 else 0) + (D.cl R).card = D.G.card + 4 := by
    rw [cl,card_filter,← sum_add_distrib,show D.G.card + 4 = ∑ T ∈ D.G, (1 + if T = R then 4 else 0) by simp [sum_add_distrib,a]]
    apply sum_congr rfl;intro T b
    rw [← card_filter,show (D.f R).filter (· ∈ D.f T) = D.f R ∩ D.f T by ext;simp]
    by_cases r : R=T
    · subst T;simp [D.size R a]
    have h := D.linear R a T b r
    simp only [r,Ne.symm r,ite_false,false_or,disjoint_iff_inter_eq_empty,← card_eq_zero];split <;> omega
  rw [D.count,s] at p
  omega
lemma bad (D : Array4) : False := by
  obtain ⟨R,a,r⟩ := D.small
  have k := D.cl_card a
  let A := D.G.filter fun T => D.w T = D.w R
  have sm : A ⊆ D.cl R := by
    intro T b;obtain ⟨b,j⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨b,or_iff_not_imp_left.mpr fun n => D.unq R a T b n j.symm⟩
  obtain ⟨T,c⟩ := card_pos.mp (show 0 < (D.cl R \ A).card by rw [card_sdiff_of_subset sm,k];change A.card = 3 at r;omega)
  obtain ⟨u,v⟩ := mem_sdiff.mp c
  obtain ⟨b,l⟩ := mem_filter.mp u
  have w : D.w T ≠ D.w R := fun e => v (mem_filter.mpr ⟨b,e⟩)
  let B := D.G.filter fun U => D.w U = D.w T
  have n : B ⊆ D.cl R := by
    intro U m;obtain ⟨d,j⟩ := mem_filter.mp m
    by_cases p : T=U
    · exact p ▸ u
    exact mem_filter.mpr ⟨d,or_iff_not_imp_left.mpr fun h => D.close a b d h (l.resolve_left (fun e => w (congrArg D.w e.symm))) (D.unq U d T b (Ne.symm p) j)⟩
  have t := card_le_card (union_subset sm n)
  have d : Disjoint A B := disjoint_left.mpr fun U m y => w ((mem_filter.mp y).2.symm.trans (mem_filter.mp m).2)
  rw [card_union_of_disjoint d,k] at t
  have : 3 ≤ B.card := D.big T b
  change A.card = 3 at r
  omega
end Array4
end Rook.OA
open CWBounds Finset SmallLeave
namespace Rook.OA
open Single
set_option maxHeartbeats 1500000
def row (y : Y) (R : Word) := R.erase y
def foot (y x : Y) (R : Word) := (row y R).erase x
def hits (T : Code) (y : Y) (z : Y) := T.filter (fun R => z ∈ row y R)
variable {C : Code} {y x z u : Y} {R T : Word}
lemma hit (e : y ≠ z) : (hits (B C y) y z).card = deg C {y,z} := by
  rw [← incid];simp [hits,row,e.symm]
lemma len (hc : IsCode 23 8 6 C) (m : R ∈ B C y) : (row y R).card = 5 := by
  obtain ⟨r,g⟩ := mem_filter.mp m
  rw [row,card_erase_of_mem (singleton_subset_iff.mp g),hc.1 R r]
lemma straight (hc : IsCode 23 8 6 C) (m : R ∈ B C y) (n : T ∈ B C y) (e : R ≠ T) :
    (row y R ∩ row y T).card ≤ 1 := by
  obtain ⟨r,g⟩ := mem_filter.mp m;obtain ⟨t,f⟩ := mem_filter.mp n
  have h := pk hc r t e
  rw [show row y R ∩ row y T = (R ∩ T).erase y by ext;simp [row];tauto,card_erase_of_mem (mem_inter.mpr ⟨singleton_subset_iff.mp g,singleton_subset_iff.mp f⟩)]
  omega
lemma split (S T : Code) (k : T ⊆ S) (y z : Y) :
    (hits (S \ T) y z).card + (hits T y z).card = (hits S y z).card := by
  rw [show hits (S \ T) y z = hits S y z \ hits T y z by ext;simp [hits];tauto,
      hits,hits,card_sdiff_add_card_eq_card (filter_subset_filter _ k)]
lemma onecount {S : Code} {P : Word} (y : Y) (e : ∀ R ∈ S, (row y R ∩ P).card ≤ 1) :
    (S.filter (fun R => ¬Disjoint (row y R) P)).card = ∑ z ∈ P, (hits S y z).card := by
  simp only [hits,card_filter];rw [sum_comm (s:=P)];apply sum_congr rfl;intro R m
  rw [← card_filter,show P.filter (· ∈ row y R) = row y R ∩ P by ext;simp [and_comm]]
  have := e R m
  simp only [disjoint_iff_inter_eq_empty,← card_eq_zero];split <;> omega
lemma lower4 (hc : IsCode 23 8 6 C) (d : D C x y = 2) (a : deg C {y} = 20)
    (k : (L C y).card = 9) (e : y ≠ z) (g : x ≠ z) : 4 ≤ deg C {y,z} := by
  rw [swapD] at d
  have m : x ∈ L C y := inL.mpr (by omega)
  have l : D C y z ≤ 1 := by
    by_contra! p
    have n : z ∈ L C y := inL.mpr (by omega)
    have t : (∑ u ∈ L C y, (1 + (if u=x then 1 else 0) + (if u=z then 1 else 0))) ≤ ∑ u ∈ L C y, D C y u := by
      apply sum_le_sum;intro u b
      have := inL.mp b
      by_cases r : u=x
      · subst u;simp [d,g]
      by_cases s : u=z
      · subst u;simp [r];omega
      simp [r,s];omega
    simp only [sum_add_distrib,sum_ite_eq',m,n,ite_true,sum_const,smul_eq_mul,mul_one,LsumD] at t
    have := totalD hc y;omega
  rw [D,ite_eq_right e] at l;omega
lemma fourHigh (hc : IsCode 23 8 6 C) (d : D C x y = 2) (h8 : 8 ≤ h C x y)
    (i : I C x y = 0) (k : (L C y).card = 9) (m : R ∈ hits (B C y) y x) :
    foot y x R ⊆ F C y := by
  have b : x ∈ L C y := swapL.mp (inL.mpr (by omega))
  have p := neqL b
  have t := wall hc b;have n := splitU hc p;have u := h_add hc p.symm
  rw [swapD (x:=y)] at n
  have r : deg C {y,x} = 3 := by rw [swapD,D,ite_eq_right p] at d;omega
  have l : (∑ W ∈ B C y, if x ∈ W then (l C y W - 1) else 0) + deg C {y,x} = q C y x := by
    rw [← incid,← sum_add_distrib];apply sum_congr rfl;intro W _
    by_cases a : x ∈ W
    · have : 0 < Single.l C y W := card_pos.mpr ⟨x,mem_inter.mpr ⟨b,a⟩⟩
      simp only [a,ite_true];omega
    simp [a]
  obtain ⟨j,v⟩ := mem_filter.mp m
  have w := (mem_erase.mp v).2
  have hm := single_le_sum (f:=fun W => if x ∈ W then (Single.l C y W - 1) else 0) (fun _ _ => Nat.zero_le _) j
  rw [ite_eq_left w] at hm
  have le : (L C y ∩ R).card ≤ 1 := by unfold Single.l at hm l;omega
  intro z zf
  obtain ⟨f,c⟩ := mem_erase.mp zf
  obtain ⟨e,a⟩ := mem_erase.mp c
  have h : z ∈ L C y ∪ F C y := by rw [partition hc];exact inV.mpr e.symm
  exact (mem_union.mp h).resolve_left fun g => f (card_le_one.mp le z (mem_inter.mpr ⟨g,a⟩) x (mem_inter.mpr ⟨b,w⟩))
structure Setup (C : Code) (x y : Y) : Prop where
  hc : IsCode 23 8 6 C
  e : y ≠ x
  three : deg C {y,x} = 3
  twenty : deg C {y} = 20
  lows : ∀ z, y ≠ z → x ≠ z → 4 ≤ deg C {y,z}
  high : ∀ R ∈ hits (B C y) y x, foot y x R ⊆ F C y
  full : (F C y).card = 13
namespace Setup
variable (P : Setup C x y)
section
local notation "X" => hits (B C y) y x
local notation "S" => (B C y \ X)
include P
lemma fl (m : R ∈ X) : (foot y x R).card = 4 := by
  obtain ⟨r,w⟩ := mem_filter.mp m
  rw [foot,card_erase_of_mem w,len P.hc r]
lemma fd (m : R ∈ X) (n : T ∈ X) (e : R ≠ T) : Disjoint (foot y x R) (foot y x T) := by
  obtain ⟨r,a⟩ := mem_filter.mp m;obtain ⟨t,b⟩ := mem_filter.mp n
  apply disjoint_left.mpr;intro z u v
  exact (mem_erase.mp u).1 (card_le_one.mp (straight P.hc r t e) z (mem_inter.mpr ⟨(mem_erase.mp u).2,(mem_erase.mp v).2⟩) x (mem_inter.mpr ⟨a,b⟩))
lemma col (m : R ∈ X) (l : z ∈ foot y x R) : (hits S y z).card = 4 := by
  have w : hits X y z = {R} := by
    ext T;simp only [mem_singleton,hits,mem_filter]
    constructor
    · rintro ⟨n,b⟩;by_contra e
      exact disjoint_left.mp (P.fd (R:=T) (mem_filter.mpr n) m e) (mem_erase.mpr ⟨(mem_erase.mp l).1,b⟩) l
    rintro rfl;exact ⟨mem_filter.mp m,(mem_erase.mp l).2⟩
  have h := split (B C y) X (filter_subset _ _) y z
  obtain ⟨e,r⟩ := inF.mp (P.high R m l)
  rw [w,card_singleton,hit e,r] at h;omega
omit P in
lemma neq (n : T ∈ S) : x ∉ row y T := fun i => (mem_sdiff.mp n).2 (mem_filter.mpr ⟨(mem_sdiff.mp n).1,i⟩)
lemma st (m : R ∈ X) (n : T ∈ S) : (row y T ∩ foot y x R).card ≤ 1 := by
  exact (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _))).trans (straight P.hc (mem_sdiff.mp n).1 (mem_filter.mp m).1 (fun e => (mem_sdiff.mp n).2 (e.symm ▸ m)))
def draw (C : Code) (y x : Y) (R : Word) := (B C y \ hits (B C y) y x).filter fun T => ¬Disjoint (row y T) (foot y x R)
lemma draw16 (m : R ∈ X) : (draw C y x R).card = 16 := by
  rw [draw,onecount y (fun _ n => P.st m n),sum_congr rfl (fun z l => P.col m l),sum_const,smul_eq_mul,P.fl m]
lemma sat (m : R ∈ X) (u : z ∈ F C y) (g : z ∉ foot y x R) :
    (hits (draw C y x R) y z).card = 4 := by
  obtain ⟨e,f⟩ := inF.mp u
  have l : z ≠ x := by intro v;subst z;have := P.three;omega
  have k : z ∉ row y R := fun i => g (mem_erase.mpr ⟨l,i⟩)
  let J := hits (B C y) y z
  have s : hits (draw C y x R) y z = J.filter fun T => ¬Disjoint (row y T) (foot y x R) := by
    ext T
    simp only [draw,J,hits,mem_filter,mem_sdiff]
    constructor
    · tauto
    rintro ⟨⟨n,b⟩,j⟩
    refine ⟨⟨⟨n,?_⟩,j⟩,b⟩
    intro ni;have i := ni.2
    obtain ⟨v,h,d⟩ := not_disjoint_iff.mp j
    have r := (mem_erase.mp d).1
    exact disjoint_left.mp (P.fd (T:=R) (R:=T) (mem_filter.mpr ⟨n,i⟩) m (fun w => k (w ▸ b))) (mem_erase.mpr ⟨r,h⟩) d
  have t : ∀ T ∈ J, (row y T ∩ foot y x R).card ≤ 1 := by
    intro T j
    obtain ⟨n,b⟩ := mem_filter.mp j
    exact (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _))).trans (straight P.hc n (mem_filter.mp m).1 (fun w => k (w ▸ b)))
  have v : ∀ p ∈ foot y x R, (hits J y p).card = 1 := by
    intro p b
    have a := P.high R m b
    have o : U C y z p = 0 := by
      have h := (single_le_sum (f:=U C y z) (fun _ _ => Nat.zero_le _) a).trans (single_le_sum (f:=h C y) (fun _ _ => Nat.zero_le _) u)
      have j := h.trans (iScore_lim P.hc y);rw [P.twenty] at j;omega
    have n := (inF.mp a).1
    have i : z ≠ p := fun w => g (w.symm ▸ b)
    have w := gramEntry P.hc (inV.mpr e) (inV.mpr n)
    rw [ite_eq_right i.symm,o] at w
    have ww : deg C {y,z,p} = 1 := by exact_mod_cast (show (deg C {y,z,p} : ℚ) = 1 by simpa using w)
    rw [← ww,← incid3]
    simp [hits,J,row,e.symm,n.symm,filter_filter,← ite_and]
  rw [s,onecount y t,sum_congr rfl v,sum_const,smul_eq_mul,P.fl m]
lemma equal (m : R ∈ X) (n : T ∈ X) : draw C y x R = draw C y x T := by
  apply eq_of_subset_of_card_le _ (by rw [P.draw16 m,P.draw16 n])
  by_cases e : R=T
  · rw [e]
  intro V a
  obtain ⟨l,d⟩ := mem_filter.mp a
  obtain ⟨z,b,r⟩ := not_disjoint_iff.mp d
  have h : hits (draw C y x T) y z = hits S y z := by
    refine eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) ?_
    rw [P.col m r,P.sat n (P.high R m r) (disjoint_left.mp (P.fd m n e) r)]
  exact (mem_filter.mp (show V ∈ hits (draw C y x T) y z from h.symm ▸ mem_filter.mpr ⟨l,b⟩)).1
end
end Setup
end Rook.OA
open CWBounds Finset SmallLeave
namespace Rook.OA
open Single
set_option maxHeartbeats 2000000
variable {C : Code} {y x z u : Y} {R T W : Word} {G : Code}
local notation "X" => hits (B C y) y x
local notation "S" => (B C y \ X)
local notation "M" => (Finset.biUnion X (foot y x))
structure Grid (C : Code) (x y : Y) (G : Code) (W : Word) extends Setup C x y where
  draws : ∀ R ∈ hits (B C y) y x, G = Setup.draw C y x R
  size : G.card = 16
  rest : W ∈ B C y \ hits (B C y) y x
  tail : G = (B C y \ hits (B C y) y x) \ {W}
lemma grid (P : Setup C x y) : ∃ G W, Grid C x y G W := by
  have s : (X).card = 3 := (hit P.e).trans P.three
  obtain ⟨R,m⟩ := card_pos.mp (by omega : 0 < (X).card)
  let G := Setup.draw C y x R
  have k : G ⊆ S := filter_subset _ _
  have c : (S).card = 17 := by
    have v : (B C y).card = 20 := P.twenty
    rw [card_sdiff_of_subset (show X ⊆ B C y from filter_subset _ _),s,v]
  obtain ⟨W,w⟩ := card_eq_one.mp (show (S \ G).card = 1 by rw [card_sdiff_of_subset k,c,show G.card = 16 from P.draw16 m])
  exact ⟨G,W,P,fun _ n => P.equal m n,P.draw16 m,(mem_sdiff.mp (show W ∈ S \ G by rw [w];simp)).1,
    by rw [← w,Finset.sdiff_sdiff_eq_self k]⟩
namespace Grid
variable (P : Grid C x y G W)
include P
lemma sub : G ⊆ S := by rw [P.tail];apply sdiff_subset
lemma wb : W ∈ B C y := (mem_sdiff.mp P.rest).1
lemma gb (n : T ∈ G) : T ∈ B C y := (mem_sdiff.mp (P.sub n)).1
lemma nw (n : T ∈ G) : T ≠ W := by rw [P.tail] at n;simpa using (mem_sdiff.mp n).2
lemma highM : M ⊆ F C y := by
  intro z m;obtain ⟨R,r,t⟩ := mem_biUnion.mp m;exact P.high R r t
lemma twelve : (M).card = 12 := by
  rw [card_biUnion (fun _ m _ n e => P.fd m n e),sum_congr rfl (fun _ n => P.fl n),sum_const,smul_eq_mul,hit P.e,P.three]
lemma miss : Disjoint (row y W) M := by
  apply disjoint_left.mpr;intro z l u
  obtain ⟨R,r,v⟩ := mem_biUnion.mp u
  apply P.nw (T:=W) _ rfl
  rw [P.draws R r]
  exact mem_filter.mpr ⟨P.rest,fun d => disjoint_left.mp d l v⟩
lemma outs (e : y ≠ z) (g : x ≠ z) (h : z ∉ M) :
    (hits G y z).card + (if z ∈ row y W then 1 else 0) = deg C {y,z} := by
  have n : hits X y z = ∅ := by
    apply eq_empty_of_forall_notMem;intro R m
    obtain ⟨m,u⟩ := mem_filter.mp m
    exact h (mem_biUnion.mpr ⟨R,m,mem_erase.mpr ⟨g.symm,u⟩⟩)
  have a := OA.split (B C y) X (filter_subset _ _) y z
  rw [n,card_empty,add_zero,hit e] at a
  have b := OA.split S {W} (singleton_subset_iff.mpr P.rest) y z
  rw [← P.tail,a,show (hits {W} y z).card = _ from show (hits {W} y z).card = (if z ∈ row y W then 1 else 0) by rw [hits,card_filter,sum_singleton]] at b
  exact b
lemma wide : ∃ p ∈ row y W, p ∈ F C y := by
  obtain ⟨p,b⟩ := card_pos.mp (show 0 < (F C y \ M).card by rw [card_sdiff_of_subset P.highM,P.full,P.twelve];decide)
  obtain ⟨h,u⟩ := mem_sdiff.mp b
  obtain ⟨e,k⟩ := inF.mp h
  have g : x ≠ p := by intro z;subst p;have := P.three;omega
  have t := P.outs e g u
  obtain ⟨R,m⟩ := card_pos.mp (show 0 < (X).card by rw [hit P.e,P.three];decide)
  rw [P.draws R m,P.sat m h (fun v => u (mem_biUnion.mpr ⟨R,m,v⟩)),k] at t
  exact ⟨p,by split at t <;> first | assumption | omega,h⟩
lemma bound (m : z ∈ row y W) : 3 ≤ (hits G y z).card ∧ (z ∈ F C y → 4 ≤ (hits G y z).card) := by
  have e := (mem_erase.mp m).1.symm
  have g : x ≠ z := by intro a;exact Setup.neq P.rest (a.symm ▸ m)
  have t := P.outs e g (disjoint_left.mp P.miss m)
  rw [ite_eq_left m] at t
  have := P.lows z e g
  refine ⟨by omega,fun h => ?_⟩
  have := (inF.mp h).2;omega
lemma incl : (G.filter fun R => ¬Disjoint (row y R) (row y W)) = G := by
  obtain ⟨p,m,h⟩ := P.wide
  apply eq_of_subset_of_card_le (filter_subset _ _)
  rw [onecount y (fun R n => straight P.hc (P.gb n) P.wb (P.nw n)),P.size]
  have v : (∑ z ∈ row y W, (3 + if z=p then 1 else 0)) ≤ ∑ z ∈ row y W, (hits G y z).card := by
    apply sum_le_sum;intro z n
    by_cases a : z=p
    · subst z;rw [ite_eq_left rfl];exact (P.bound m).2 h
    rw [ite_eq_right a];exact (P.bound n).1
  rw [sum_add_distrib,sum_const,smul_eq_mul,len P.hc P.wb,sum_ite_eq',ite_eq_left m] at v;exact v
lemma touch (n : T ∈ G) : (row y T ∩ row y W).card = 1 := by
  have h := mem_filter.mp (show T ∈ G.filter fun R => ¬Disjoint (row y R) (row y W) by rw [P.incl];exact n)
  have := straight P.hc (P.gb n) P.wb (P.nw n)
  have v := h.2;rw [disjoint_iff_inter_eq_empty,← card_eq_zero] at v;omega
def v (y : Y) (W T : Word) := row y T \ row y W
lemma vs (n : T ∈ G) : (v y W T).card = 4 := by
  rw [v,card_sdiff,inter_comm,P.touch n,len P.hc (P.gb n)]
lemma touchF (n : T ∈ G) (m : R ∈ X) : (v y W T ∩ foot y x R).card = 1 := by
  rw [show v y W T ∩ foot y x R = row y T ∩ foot y x R by
    ext z;simp only [v,mem_inter,mem_sdiff];constructor
    · tauto
    rintro ⟨s,t⟩;exact ⟨⟨s,fun w => disjoint_left.mp P.miss w (mem_biUnion.mpr ⟨R,m,t⟩)⟩,t⟩]
  have h := (mem_filter.mp (show T ∈ Setup.draw C y x R from (P.draws R m) ▸ n)).2
  have := P.st m (P.sub n); rw [disjoint_iff_inter_eq_empty,← card_eq_zero] at h;omega
lemma mm (n : T ∈ G) : (v y W T ∩ M).card = 3 := by
  rw [show v y W T ∩ M = (X).biUnion (fun R => v y W T ∩ foot y x R) by ext;simp;grind]
  rw [card_biUnion (fun _ m _ l e => (P.fd m l e).mono inter_subset_right inter_subset_right),sum_congr rfl (fun _ m => P.touchF n m),sum_const,smul_eq_mul,hit P.e,P.three]
lemma reg (n : T ∈ G) (b : z ∈ v y W T) : (G.filter (fun R => z ∈ v y W R)).card = 4 := by
  obtain ⟨l,w⟩ := mem_sdiff.mp b
  rw [show G.filter (fun R => z ∈ v y W R) = hits G y z by ext;simp [v,w,hits]]
  by_cases m : z ∈ M
  · obtain ⟨R,r,m⟩ := mem_biUnion.mp m
    have t := P.col r m
    rw [P.tail,show hits (S \ {W}) y z = hits S y z by ext;simp [hits];grind]
    exact t
  have e := (mem_erase.mp l).1.symm
  have g : x ≠ z := by intro a;exact Setup.neq (P.sub n) (a.symm ▸ l)
  have f := P.outs e g m
  rw [ite_eq_right w] at f
  have t := two P.hc e;have := P.lows z e g
  by_contra k
  have h : z ∈ F C y := inF.mpr ⟨e,by omega⟩
  obtain ⟨R,r⟩ := card_pos.mp (show 0 < (X).card by rw [hit P.e,P.three];decide)
  rw [P.draws R r,P.sat r h (fun t => m (mem_biUnion.mpr ⟨R,r,t⟩))] at k;contradiction
lemma groups : ∃ p : Y → Word,
    (∀ T ∈ G, ∀ z ∈ v y W T, z ∈ p z ∧ ∀ x ∈ p z, p x = p z) ∧
    (∀ R ∈ G, ∀ z ∈ v y W R, (p z).card = 4 ∧ ∀ T ∈ G, (v y W T ∩ p z).card = 1) := by
  classical
  let U := (V y \ {x}) \ row y W
  let D := U \ M
  have su : M ⊆ U := by
    intro z h;refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inV.mpr (inF.mp (P.highM h)).1,?_⟩,disjoint_right.mp P.miss h⟩
    obtain ⟨R,_,b⟩ := mem_biUnion.mp h;exact fun k => (mem_erase.mp b).1 (mem_singleton.mp k)
  have sw : row y W ⊆ V y \ {x} := by
    intro z b
    exact mem_sdiff.mpr ⟨inV.mpr (mem_erase.mp b).1.symm,fun h => Setup.neq P.rest ((mem_singleton.mp h) ▸ b)⟩
  have c : D.card = 4 := by
    rw [show D = U \ M from rfl,card_sdiff_of_subset su,P.twelve,show U = _ from rfl,card_sdiff_of_subset sw,len P.hc P.wb,card_sdiff_of_subset (singleton_subset_iff.mpr (inV.mpr P.e)),cardV];simp
  have sv : ∀ T ∈ G, v y W T ⊆ U := by
    intro T n z b;obtain ⟨b,g⟩ := mem_sdiff.mp b
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inV.mpr (mem_erase.mp b).1.symm,fun h => Setup.neq (P.sub n) ((mem_singleton.mp h) ▸ b)⟩,g⟩
  let p := fun z => if z ∈ M then (X).biUnion (fun R => if z ∈ foot y x R then foot y x R else ∅) else D
  have j : ∀ R ∈ X, ∀ z ∈ foot y x R, p z = foot y x R := by
    intro R m z b
    dsimp only [p];rw [ite_eq_left (mem_biUnion.mpr ⟨R,m,b⟩)]
    ext u;constructor
    · intro t;obtain ⟨T,n,h⟩ := mem_biUnion.mp t
      split at h
      next e => have r : R=T := by by_contra r;exact disjoint_left.mp (P.fd m n r) b e
                exact r.symm ▸ h
      simp at h
    intro h;exact mem_biUnion.mpr ⟨R,m,by rw [ite_eq_left b];exact h⟩
  refine ⟨p,?_,?_⟩
  · intro T n z b
    by_cases h : z ∈ M
    · obtain ⟨R,m,t⟩ := mem_biUnion.mp h;rw [j R m z t];exact ⟨t,j R m⟩
    rw [show p z = D by simp only [p,h,ite_false]]
    exact ⟨mem_sdiff.mpr ⟨sv T n b,h⟩,fun q a => ite_eq_right (mem_sdiff.mp a).2⟩
  intro R n z b
  by_cases h : z ∈ M
  · obtain ⟨R,m,t⟩ := mem_biUnion.mp h;rw [j R m z t];exact ⟨P.fl m,fun _ g => P.touchF g m⟩
  rw [show p z = D by simp only [p,h,ite_false]]
  refine ⟨c,fun T g => ?_⟩
  rw [show v y W T ∩ D = v y W T \ M by ext u;have s : u ∈ v y W T → u ∈ U := fun b => sv T g b;simp [D];tauto,card_sdiff,inter_comm,P.mm g,P.vs g]
lemma bad : False := by
  classical
  obtain ⟨p,o,j⟩ := P.groups
  have someW : ∀ T, ∃ z : Y, T ∈ G → row y T ∩ row y W = {z} := by
    intro T;by_cases b : T ∈ G
    · obtain ⟨z,c⟩ := card_eq_one.mp (P.touch b);exact ⟨z,fun _ => c⟩
    exact ⟨y,fun n => False.elim (b n)⟩
  choose w e using someW
  have i : ∀ T ∈ G, w T ∈ row y T ∩ row y W := fun T n => by rw [e T n];simp
  have rep : ∀ z ∈ row y W, G.filter (fun T => w T = z) = hits G y z := by
    intro z b;ext T
    simp only [hits,mem_filter]
    constructor
    · rintro ⟨n,rfl⟩;exact ⟨n,(mem_inter.mp (i T n)).1⟩
    rintro ⟨n,l⟩;have g := mem_inter.mpr ⟨l,b⟩;rw [e T n,mem_singleton] at g;exact ⟨n,g.symm⟩
  refine Array4.bad ⟨G,v y W,p,w,P.size,fun _ m => P.vs m,fun _ m _ b => P.reg m b,?_,o,j,?_,?_,?_⟩
  · intro R m T n a;exact (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans (straight P.hc (P.gb m) (P.gb n) a)
  · intro R m T n a h;apply disjoint_left.mpr;intro z b c
    obtain ⟨b,d⟩ := mem_sdiff.mp b
    have r := mem_inter.mp (i R m);have t := mem_inter.mp (i T n)
    have q := card_le_one.mp (straight P.hc (P.gb m) (P.gb n) a) z (mem_inter.mpr ⟨b,(mem_sdiff.mp c).1⟩) (w R) (mem_inter.mpr ⟨r.1,by rw [h];exact t.1⟩)
    exact d (q.symm ▸ r.2)
  · have low : ∃ z ∈ row y W, (hits G y z).card = 3 := by
      by_contra! h
      have l : (∑ _z ∈ row y W, 4) ≤ ∑ z ∈ row y W, (hits G y z).card := by
        apply sum_le_sum;intro z n;have := (P.bound n).1;have := h z n;omega
      rw [sum_const,smul_eq_mul,len P.hc P.wb,← onecount y (fun R n => straight P.hc (P.gb n) P.wb (P.nw n)),P.incl,P.size] at l;omega
    obtain ⟨z,m,b⟩ := low
    rw [← rep z m] at b
    obtain ⟨R,n⟩ := card_pos.mp (by omega : 0 < (G.filter fun T => w T = z).card)
    obtain ⟨mn,rfl⟩ := mem_filter.mp n;exact ⟨R,mn,b⟩
  intro R m
  have a := (mem_inter.mp (i R m)).2
  rw [rep _ a];exact (P.bound a).1
end Grid
end Rook.OA
namespace Rook
open OA
theorem no9 {C : Code} {x y : Y} (hc : IsCode 23 8 6 C) (d : D C x y = 2) (h8 : 8 ≤ h C x y)
    (i : I C x y = 0) (a : deg C {y} = 20) (k : (L C y).card = 9) : False := by
  have e := (neqL (show y ∈ L C x from inL.mpr (by omega))).symm
  have r : deg C {y,x} = 3 := by rw [swapD,D,ite_eq_right e] at d;omega
  have p : Setup C x y := ⟨hc,e,r,a,fun _ => lower4 hc d a k,fun _ m => fourHigh hc d h8 i k m,by have := sizes hc y;omega⟩
  obtain ⟨_,_,q⟩ := OA.grid p;exact q.bad
end Rook
#print axioms Rook.no9

end

section
-- TTT23

open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 1000000
namespace Mono
variable {C : Code} {x y z : Y}
lemma twice (hc : IsCode 23 8 6 C) (x y : Y) : (∑ z, U C x y z) + (if x = y then 1 else 0) = 1 + 4 * D C x y := by
  by_cases e : x = y
  · subst y; simp [D,U]
  · simp [e,totalU hc e]
lemma row (hc : IsCode 23 8 6 C) (x : Y) : (∑ y, ∑ z, U C x y z) + 20 * deg C {x} = 462 := by
  have b := sum_congr (s₁:=univ) rfl fun y _ => twice hc x y
  simp [sum_add_distrib, ←mul_sum] at b
  have := totalD hc x; omega
lemma gross (hc : IsCode 23 8 6 C) (q : C.card = 78) : (∑ x, ∑ y, ∑ z, U C x y z) = 1266 := by
  have s := SmallLeave.count hc (A:=∅) (h:=0) (by simp)
  simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg]] at s
  have b := sum_congr (s₁:=univ) rfl fun x _ => row hc x
  rw [sum_add_distrib,←mul_sum,s,q,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b;omega

def pair (C : Code) (s : Y → ℕ) (x y z : Y) := s x * s y * U C x y z
def pt (C : Code) (s : Y → ℕ) (x y z : Y) := s x * U C x y z
lemma diagonal (hc : IsCode 23 8 6 C) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1) :
    (∑ x, ∑ y, ∑ z, pair C s x y z) + (∑ x, s x) =
      (∑ x, s x)^2 + 4*(∑ x, ∑ y, s x * s y * D C x y) := by
    have b := sum_congr (s₁:=univ) rfl fun x _ => sum_congr (s₁:=univ) rfl fun y _ => congrArg (s x * s y * ·) (twice hc x y)
    have e : ∀ x, s x * s x = s x := fun x => by have := hs x; interval_cases s x <;> rfl
    simp only [mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,e] at b
    simp only [pair,← mul_sum,pow_two]
    simp_rw [show ∀ a b : ℕ, a * (4*b) = 4*(a*b) by intros;ring,← mul_sum,← sum_mul] at b
    exact b
lemma rotate (f : Y → Y → Y → ℕ) : ∑ x, ∑ y, ∑ z, f z x y = ∑ x, ∑ y, ∑ z, f x y z := by
  exact (cyc (fun x y z => f y z x)).trans (cyc f)
lemma indicator (C : Code) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1) :
    3*(∑ x, ∑ y, ∑ z, pt C s x y z) ≤ (∑ x, ∑ y, ∑ z, U C x y z) + 3*(∑ x, ∑ y, ∑ z, pair C s x y z) := by
  have t (x y z : Y) : pt C s x y z + pt C s y z x + pt C s z x y ≤
      U C x y z + pair C s x y z + pair C s y z x + pair C s z x y := by
    have a := hs x;have b := hs y;have c := hs z
    unfold pt pair
    rw [rot (x:=z),←rot (x:=x) (y:=y) (z:=z)]
    interval_cases s x <;> interval_cases s y <;> interval_cases s z <;> simp
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun z _ => t x y z
  simp only [sum_add_distrib] at b
  rw [cyc (pt C s),rotate (pt C s),cyc (pair C s),rotate (pair C s)] at b;omega
end Mono
open Mono
theorem ttt {C : Code} (hc : IsCode 23 8 6 C) (q : C.card = 78) (s : Y → ℕ)
    (hs : ∀ x, s x ≤ 1) (he : ∀ x, s x ≠ 0 → deg C {x} = 21) :
    129 * (∑ x, s x) ≤ 1266 + 3*(∑ x, s x)^2 + 12*(∑ x, ∑ y, s x * s y * D C x y) := by
  have b := indicator C s hs
  have e (x : Y) : (∑ y, ∑ z, pt C s x y z) = 42 * s x := by
    simp only [pt,← mul_sum];by_cases p : s x = 0
    · simp [p]
    have t := row hc x;rw [he x p] at t
    rw [show (∑ y, ∑ z, U C x y z) = 42 by omega,mul_comm]
  simp_rw [e] at b
  rw [←mul_sum,gross hc q] at b
  have := diagonal hc s hs; omega
end Rook
#print axioms Rook.ttt

end

section
-- Extra23

open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 1000000

theorem evenSS (C : Code) (s : Y → ℕ) : Even (∑ x, ∑ y, s x*s y*D C x y) := by
  let f (x y : Y) := if x < y then s x*s y*D C x y else 0
  refine ⟨∑ x, ∑ y, f x y, ?_⟩
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro x _
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro y _
  rcases lt_trichotomy x y with h|h|h
  · simp [f,h,not_lt_of_ge h.le]
  · subst y; simp [f,D]
  · simp [f,h,not_lt_of_ge h.le,swapD (x:=x) (y:=y),mul_comm (s x)]
end Rook
#print axioms Rook.evenSS

end

section
-- Z23



open CWBounds Finset SmallLeave
namespace Rook
namespace Mono
set_option maxHeartbeats 1200000
variable {C : Code} {x y z : Y}
def allS (C : Code) (s : Y → ℕ) (x y z : Y) := s x * s y * s z * U C x y z
def twoL (C : Code) (s : Y → ℕ) (x y z : Y) := if y ∈ L C x then allS C s x y z else 0
def allL (C : Code) (s : Y → ℕ) (x y z : Y) := if y ∈ L C x ∧ z ∈ L C y ∧ x ∈ L C z then allS C s x y z else 0
lemma indicatorPlus (C : Code) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1) :
    (∑ x, ∑ y, ∑ z, allS C s x y z) + 3*(∑ x, ∑ y, ∑ z, pt C s x y z) ≤ (∑ x, ∑ y, ∑ z, U C x y z) + 3*(∑ x, ∑ y, ∑ z, pair C s x y z) := by
  have t (x y z : Y) : allS C s x y z + pt C s x y z + pt C s y z x + pt C s z x y ≤
      U C x y z + pair C s x y z + pair C s y z x + pair C s z x y := by
    have a := hs x;have b := hs y;have c := hs z
    unfold pt pair allS
    rw [rot (x:=z),←rot (x:=x) (y:=y) (z:=z)]
    interval_cases s x <;> interval_cases s y <;> interval_cases s z <;> simp
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun z _ => t x y z
  simp only [sum_add_distrib] at b
  rw [cyc (pt C s),rotate (pt C s),cyc (pair C s),rotate (pair C s)] at b;omega
lemma compareS (C : Code) (s : Y → ℕ) :
    3*(∑ x, ∑ y, ∑ z, twoL C s x y z) ≤ 2*(∑ x, ∑ y, ∑ z, allS C s x y z) + (∑ x, ∑ y, ∑ z, allL C s x y z) := by
  have t (x y z : Y) : twoL C s x y z + twoL C s y z x + twoL C s z x y ≤
      2*allS C s x y z + allL C s x y z := by
    have eq (x y z : Y) : allS C s x y z = allS C s y z x := by unfold allS;rw [rot];ring
    unfold twoL allL
    rw [eq z, ←eq x y z]
    split_ifs <;> first | omega | tauto
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun z _ => t x y z
  simp only [sum_add_distrib,←mul_sum] at b
  rw [cyc (twoL C s),rotate (twoL C s)] at b;omega
lemma lowerS (hc : IsCode 23 8 6 C) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1) (h22 : (∑ x, s x) ≤ 22) :
    ((∑ x, s x) - 18)*(∑ x, ∑ y, s x*s y*D C x y) ≤ (∑ x, ∑ y, ∑ z, twoL C s x y z) := by
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases e : y ∈ L C x
  · have b : (∑ z, (U C x y z + s z)) ≤ ∑ z, (s z * U C x y z + 1) := by
      refine sum_le_sum fun z _ => ?_
      have := hs z; interval_cases s z <;> simp [leU]
    rw [sum_add_distrib,sum_add_distrib,totalU hc (neqL e),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
    have de := inL.mp e
    have d : ((∑ x, s x) - 18)*D C x y ≤ (∑ z, s z * U C x y z) := by
      by_cases t : (∑ x, s x) ≤ 18
      · simp [Nat.sub_eq_zero_of_le t]
      have sub : (∑ x, s x) - 18 + 18 = (∑ x, s x) := by omega
      rw [show D C x y = D C x y - 1 + 1 by omega, mul_add,mul_one]
      have r := Nat.mul_le_mul_right (D C x y - 1) (show (∑ x, s x) - 18 ≤ 4 by omega)
      omega
    simp only [twoL,e,ite_true,allS,mul_assoc,←mul_sum]
    convert Nat.mul_le_mul_left (s x * s y) d using 1 <;> ring
  · have : D C x y = 0 := by rw [inL] at e;omega
    simp [this]
lemma upperL (hc : IsCode 23 8 6 C) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1)
    (he : ∀ x, s x ≠ 0 → deg C {x} = 21) (x y : Y) :
    (∑ z, allL C s x y z) + s x*s y*D C x y + 4*(s x*s y*RP C x y) ≤ s x*s y*I C x y := by
  by_cases ex : s x = 0
  · simp [ex,allL,allS]
  by_cases ey : s y = 0
  · simp [ey,allL,allS]
  by_cases m : y ∈ L C x
  swap
  · have : D C x y = 0 := by rw [inL] at m;omega
    simp [RP,this,allL,m]
  have a := he x ex
  have b := he y ey
  have hx : s x = 1 := by have := hs x;omega
  have hy : s y = 1 := by have := hs y;omega
  simp only [hx,hy,one_mul,RP,a,ite_true]
  have t : (∑ z, allL C s x y z) + h C x y + h C y x ≤ 1 + 4*D C x y + I C x y := by
    unfold h I
    simp_rw [swapU (x:=y) (y:=x)]
    rw [add_assoc,← sum_union_inter, ←totalU hc (neqL m),← add_assoc]
    apply Nat.add_le_add_right
    rw [show F C x ∪ F C y = univ.filter (fun z => z ∈ F C x ∪ F C y) by ext;simp,
      sum_filter,←sum_add_distrib]
    apply sum_le_sum;intro z _
    unfold allL
    by_cases q : z ∈ F C x ∪ F C y
    · have r : ¬ (y ∈ L C x ∧ z ∈ L C y ∧ x ∈ L C z) := by
        rintro ⟨_,p,t⟩
        rcases mem_union.mp q with l|l
        · exact disjoint_left.mp disj (swapL.mp t) l
        · exact disjoint_left.mp disj p l
      simp [r,q]
    · simp only [q,ite_false,add_zero,allS,hx,hy,one_mul]
      split
      · simpa using Nat.mul_le_mul_right (U C x y z) (hs z)
      · omega
  have u := (satStrong hc a).2 y m
  have v := (satStrong hc b).2 x (swapL.mp m)
  rw [swapD] at v
  have de := inL.mp m
  by_cases d : 2 ≤ D C x y
  · have := u.2.1 d;have := v.2.1 d;omega
  omega
end Mono
open Mono
set_option maxHeartbeats 2000000
theorem tttPlus {C : Code} (hc : IsCode 23 8 6 C) (q : C.card = 78) (s : Y → ℕ)
    (hs : ∀ x, s x ≤ 1) (he : ∀ x, s x ≠ 0 → deg C {x} = 21) :
    ∃ N Z : ℕ, N+129 * (∑ x, s x) ≤ 1266 + 3*(∑ x, s x)^2 + 12*(∑ x, ∑ y, s x * s y * D C x y) ∧
     3*((∑ x, s x)-18)*(∑ x, ∑ y, s x * s y * D C x y) ≤ 2*N+Z ∧
     Z+(∑ x, ∑ y, s x * s y * D C x y)+4*(∑ x, ∑ y, s x * s y * RP C x y) ≤ (∑ x, ∑ y, s x * s y * I C x y) := by
  refine ⟨∑ x, ∑ y, ∑ z, allS C s x y z, ∑ x, ∑ y, ∑ z, allL C s x y z, ?_, ?_, ?_⟩
  · have b := indicatorPlus C s hs
    have e (x : Y) : (∑ y, ∑ z, pt C s x y z) = 42 * s x := by
      simp only [pt,← mul_sum];by_cases p : s x = 0
      · simp [p]
      have t := row hc x;rw [he x p] at t
      rw [show (∑ y, ∑ z, U C x y z) = 42 by omega,mul_comm]
    simp_rw [e] at b
    rw [←mul_sum,gross hc q] at b
    have := diagonal hc s hs; omega
  · have a : (∑ x, s x) ≤ 22 := by
      have e (x : Y) : 21 * s x ≤ deg C {x} := by
        by_cases u : s x = 0
        · simp [u]
        rw [he x u];have := hs x;omega
      have t := sum_le_sum (s:=univ) fun x _ => e x
      have z := SmallLeave.count hc (A:=∅) (h:=0) (by simp)
      simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg]] at z
      rw [←mul_sum,z,q] at t; omega
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 3 (lowerS hc s hs a)).trans (compareS C s)
  · simp only [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => upperL hc s hs he x y
end Rook
#print axioms Rook.tttPlus

end

section
-- Agg23

open CWBounds Finset SmallLeave
namespace Rook
variable {C : Code}

theorem ss23 (C : Code) :
    (∑ x, ∑ y, (1-ns C x)*(1-ns C y)*I C x y) ≤ ∑ x, iScore C x := by
  rw [← I_sum, sum_comm]
  unfold income
  refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
  unfold ns; split_ifs <;> simp

private lemma sent23 (hc : IsCode 23 8 6 C)
    (hk : ∀ x, deg C {x} = 21 → (L C x).card ≤ 3) (x : Y) :
    2*(1-ns C x) ≤ ∑ y, RP C x y := by
  by_cases e : deg C {x} = 21
  · by_contra! t
    have b := hk x e
    have u : (∑ y ∈ L C x, D C x y) ≤ ∑ y ∈ L C x, (1 + RP C x y) := by
      apply sum_le_sum
      intro y _
      have := single_le_sum (f:=RP C x) (fun _ _ => Nat.zero_le _) (mem_univ y)
      simp only [RP,e,ite_true] at this ⊢
      simp only [RP,e,ite_true] at t
      omega
    rw [LsumD,eqD hc,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at u
    have : (∑ y ∈ L C x, RP C x y) ≤ ∑ y, RP C x y := sum_le_sum_of_subset (subset_univ _)
    omega
  simp [ns,e]

private lemma twoJ23 (C : Code) :
    2*(∑ y, jPay C y) ≤ (∑ y, iScore C y) + ∑ x, ∑ y, (1-ns C x)*(1-ns C y)*I C x y := by
  have es (x y : Y) : I C x y = I C y x := by
    unfold I; rw [inter_comm]; simp_rw [swapU (x:=x) (y:=y)]
  have h (x y : Y) : (if deg C {x} = 21 then I C x y else 0) +
      (if deg C {y} = 21 then I C y x else 0) ≤ I C x y + (1-ns C x)*(1-ns C y)*I C x y := by
    rw [es y x]; unfold ns; split_ifs <;> simp
  have u := sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun x _ => h x y
  simp only [sum_add_distrib] at u
  rw [sum_comm (f:=fun y x => if deg C {y} = 21 then I C y x else 0),← two_mul] at u
  rw [← I_sum, sum_comm (f:=fun x y => (1-ns C x)*(1-ns C y)*I C x y)]
  exact u

theorem agg23 (hc : IsCode 23 8 6 C) (hk : ∀ x, deg C {x} = 21 → (L C x).card ≤ 3)
    (hr : ∀ y, deg C {y} ≠ 21 → 3*r C y + 2*iScore C y ≤ 12*A C y + 4*jPay C y) :
    6*(∑ x, (1-ns C x))+2*(∑ x, ∑ y, (1-ns C x)*(1-ns C y)*I C x y) ≤
      12*(∑ x, A C x)+3*(∑ x, ∑ y, (1-ns C x)*(1-ns C y)*RP C x y) := by
  have recv (y : Y) : 3*r C y + 2*iScore C y + 4*(∑ x, (1-ns C x)*(1-ns C y)*I C x y) ≤
      12*A C y + 4*jPay C y + 3*(∑ x, (1-ns C x)*(1-ns C y)*RP C x y) := by
    by_cases h : deg C {y} = 21
    · have e : iScore C y = 0 := by have := iScore_lim hc y;omega
      have b (x : Y) : (1-ns C x)*(1-ns C y)*I C x y = (if deg C {x} = 21 then I C x y else 0) := by
        by_cases g : deg C {x} = 21 <;> simp [ns,g,h]
      have c (x : Y) : (1-ns C x)*(1-ns C y)*RP C x y = RP C x y := by
        by_cases g : deg C {x} = 21 <;> simp [ns,g,h,RP]
      simp only [b,c,e]
      change 3*r C y + 2*0 + 4*jPay C y ≤ 12*A C y + 4*jPay C y + 3*r C y
      omega
    simpa [ns,h] using hr y h
  have u := sum_le_sum (s:=univ) fun y _ => recv y
  simp only [sum_add_distrib,← mul_sum] at u
  rw [sum_comm (f:=fun y x => (1-ns C x)*(1-ns C y)*I C x y),
      sum_comm (f:=fun y x => (1-ns C x)*(1-ns C y)*RP C x y)] at u
  have v : 2*(∑ x, (1-ns C x)) ≤ ∑ y, r C y := by
    unfold r; rw [mul_sum,sum_comm]; exact sum_le_sum fun x _ => sent23 hc hk x
  have := twoJ23 C
  omega
end Rook
#print axioms Rook.agg23
#print axioms Rook.ss23

end

section
-- High23


open CWBounds Finset SmallLeave
namespace Rook
variable {C : Code} {y : Y}
open Single
set_option maxHeartbeats 3000000
lemma highN_aux (hc : IsCode 23 8 6 C) (y : Y) :
    33 * (L C y).card + 2 * A C y + iScore C y ≤ (L C y).card^2 + 282 + 2*(1-ns C y) ∧
    13 * (L C y).card + 12 * A C y + iScore C y ≤ (L C y).card^2 + 42 + 12*(1-ns C y) := by
  have e := sum_congr (s₁:=L C y) rfl fun x m => wall hc m
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_add_distrib,sum_const,smul_eq_mul] at e
  have n := cross C y (fun _ => 1)
  simp_rw [incid,mul_one] at n
  rw [n] at e
  have b : 7 * (∑ W ∈ B C y, l C y W) ≤ (∑ x ∈ L C y, q C y x) + 12 * deg C {y} := by
    unfold q
    rw [cross,show 12 * deg C {y} = ∑ _W ∈ B C y, 12 by simp [deg,B,Nat.mul_comm],
      mul_sum,← sum_add_distrib]
    apply sum_le_sum;intro W _
    generalize l C y W = t
    have : t ≤ 3 ∨ 4 ≤ t := by omega
    rcases this with g|g <;> nlinarith
  have c : 3 * (∑ W ∈ B C y, l C y W) ≤ (∑ x ∈ L C y, q C y x) + 2 * deg C {y} := by
    unfold q
    rw [cross,show 2 * deg C {y} = ∑ _W ∈ B C y, 2 by simp [deg,B,Nat.mul_comm],
      mul_sum,← sum_add_distrib]
    apply sum_le_sum;intro W _
    generalize l C y W = t
    have : t ≤ 1 ∨ 2 ≤ t := by omega
    rcases this with g|g <;> nlinarith
  have t := T1 hc y; have d := eqD hc y; have u : ns C y ≤ 1 := by unfold ns;split <;> decide
  have h1 := lin hc y;have h2 := holes hc y;simp only [pow_two]; omega
lemma highN_num (hc : IsCode 23 8 6 C) (ha : 5 ≤ A C y) :
    iScore C y ≤ 6 ∧ (7 ≤ A C y → iScore C y ≤ 2) ∧
    (A C y ≤ 8 → 2*iScore C y + 30 + 3*A C y ≤ 3*(L C y).card) := by
  have hy : deg C {y} ≠ 21 := by unfold A at ha; omega
  have b := highN_aux hc y
  rw [ns,ite_eq_right hy] at b
  have q := Single.upper hc hy
  have g := sizes hc y
  have h := iScore_le hc y
  have t := fullLimit hc y
  have u : A C y + deg C {y} = 20 := by unfold A at *;omega
  have lo : 7 ≤ (L C y).card := by omega
  have hi : (L C y).card ≤ 22 := by omega
  interval_cases (L C y).card <;> norm_num at b q <;> omega
lemma highN (hc : IsCode 23 8 6 C) (y : Y) :
    iScore C y ≤ 6 ∧ (7 ≤ A C y → iScore C y ≤ 2) := by
  by_cases h : 5 ≤ A C y
  · exact ⟨(highN_num hc h).1,(highN_num hc h).2.1⟩
  unfold A at *
  by_cases q : iScore C y = 0
  · omega
  have t := (iScore_pos hc q).2 (by omega)
  have := iScore_le hc y
  omega
lemma high2 (hc : IsCode 23 8 6 C) (y : Y) : iScore C y + 11*(F C y).card + 2*A C y ≤ (F C y).card^2 + 40 + 2* (1-ns C y) := by
  have t := (highN_aux hc y).1
  have u := sizes hc y
  have v : (L C y).card^2 + 44*(F C y).card = (F C y).card^2 + 484 := by nlinarith
  omega
lemma largea (hc : IsCode 23 8 6 C) (y : Y) (ha : 5 ≤ A C y) (hu : A C y ≤ 8) : 3*r C y + 2*iScore C y ≤ 12*A C y + 4*jPay C y := by
  have t := (highN_num hc ha).2.2 hu
  have e : r C y + (L C y).card ≤ ∑ x, D C y x := by
    have u : (L C y).card = ∑ x, if x ∈ L C y then 1 else 0 := by simp
    rw [r,u,← sum_add_distrib]
    apply sum_le_sum;intro x _
    rw [RP,swapD (x:=y) (y:=x)]
    by_cases m : x ∈ L C y
    · have h : 0 < D C y x := inL.mp m
      rw [swapD] at h
      split_ifs <;> omega
    split_ifs <;> omega
  have d := eqD hc y
  have u : ns C y ≤ 1 := by unfold ns;split <;> decide
  omega
#print axioms largea
#print axioms high2
#print axioms highN
end Rook

end

section
-- Close23






namespace Rook
open Finset CWBounds SmallLeave
variable {C : Code}

private lemma rMax (hc : IsCode 23 8 6 C) (y : Y) (hy : deg C {y} ≠ 21) :
    r C y + (L C y).card ≤ 10 + 5*A C y := by
  have e : (∑ x ∈ L C y, RP C x y) = r C y := by
    apply sum_subset (subset_univ _)
    intro x _ m
    have d : D C x y = 0 := by rw [swapL, inL] at m; omega
    simp [RP,d]
  have v : (∑ x ∈ L C y, (RP C x y+1)) ≤ ∑ x ∈ L C y, D C y x := by
    apply sum_le_sum
    intro x m
    have := inL.mp m
    rw [swapD] at this ⊢
    unfold RP; split <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,LsumD,eqD hc,e] at v
  simp [ns,hy] at v
  omega

private lemma smalla (hc : IsCode 23 8 6 C) (y : Y) (hy : deg C {y} ≠ 21)
    (ha : A C y ≤ 4)
    (hi : iScore C y + 11*(F C y).card + 2*A C y ≤ (F C y).card^2 + 40 + 2*(1-ns C y)) :
    3*r C y + 2*iScore C y ≤ 12*A C y + 4*jPay C y := by
  have mr := rMax hc y hy
  by_cases iz : iScore C y = 0
  swap
  · have h16 : 16 ≤ deg C {y} := by unfold A at ha; omega
    have fg := (iScore_pos hc iz).2 h16
    have := sizes hc y
    have := iScore_le hc y
    simp [ns,hy] at hi
    interval_cases (F C y).card <;> norm_num at hi <;> omega
  by_cases large : 10 + A C y ≤ (L C y).card
  · omega
  obtain ⟨s, sb, sd, sl⟩ := singles hc y hy
  have lk : (L C y).card ≤ 11 := by
    by_contra! z
    have b : (L C y).card ≤ 13 := by omega
    interval_cases (L C y).card <;> norm_num at sb <;> omega
  have pay (x : Y) (xs : deg C {x} = 21) (d : 2 ≤ D C x y) :
      4*D C x y ≤ h C x y ∧ h C x y + 1 ≤ (L C y).card + I C x y := by
    have m : y ∈ L C x := inL.mpr (by omega)
    exact ⟨((satStrong hc xs).2 y m).2.1 d,h_bnd hc m⟩
  by_cases hard : A C y = 1 ∧ 9 ≤ (L C y).card
  · have rp : 2*r C y ≤ 2*jPay C y + ∑ x, s x := by
      unfold r jPay
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      unfold RP
      split
      · rename_i xs
        by_cases d : 2 ≤ D C x y
        · have := (pay x xs d).1; have := sl x d; omega
        · omega
      · omega
    obtain ⟨a1,nine⟩ := hard
    have b : (L C y).card ≤ 10 := by omega
    interval_cases (L C y).card <;> norm_num at sb <;> omega
  have rp : r C y ≤ jPay C y := by
    apply sum_le_sum
    intro x _
    unfold RP; split
    · rename_i xs
      by_cases d : 2 ≤ D C x y
      · obtain ⟨hh,hb⟩ := pay x xs d
        by_cases a0 : A C y = 0
        · have := T1 hc y
          simp [ns,hy] at this
          by_contra! z
          exact no9 hc (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases short : (L C y).card < 9
          · omega
          by_cases d2 : D C x y = 2
          · have := sd x (by omega); have := sl x d; omega
          · omega
      · omega
    · omega
  omega

private lemma total78 (hc : IsCode 23 8 6 C) (q : C.card = 78) :
    (∑ x, (1 - ns C x)) = 8 + ∑ x, A C x := by
  have s := SmallLeave.count hc (A:=∅) (h:=0) (by simp)
  simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg]] at s
  have b := sum_congr (s₁:=univ) rfl fun x _ => T1 hc x
  rw [sum_add_distrib,sum_add_distrib,s,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
  have c := sum_congr (s₁:=univ) rfl fun x _ => show 1 - ns C x + ns C x = 1 by
    unfold ns; split <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at c
  omega

private lemma finish23 {S N Z E F M : ℕ} (start : 8 ≤ S) (stop : S ≤ 23)
    (a : N+129*S ≤ 1266+3*S^2+12*E) (b : 3*(S-18)*E ≤ 2*N+Z) (c : Z+E+4*F ≤ M)
    (d : 96 + 2*M ≤ 6*S + 3*F) : False := by
  interval_cases S <;> norm_num at a b <;> omega


theorem close3 (hc : IsCode 23 8 6 C) (q : C.card = 78)
    (h3 : ∀ x, deg C {x}=21 → (L C x).card ≤ 3) : False := by
  let s := fun x => 1 - ns C x
  have hs (x : Y) : s x ≤ 1 := Nat.sub_le _ _
  have he (x : Y) (hx : s x ≠ 0) : deg C {x} = 21 := by
    unfold s ns at hx; split at hx <;> simp_all only [tsub_self, ne_eq, not_true_eq_false]
  obtain ⟨N,Z,tn,tz,tm⟩ := tttPlus hc q s hs he
  have total : (∑ x, s x) = 8 + ∑ x, A C x := total78 hc q
  have stop : (∑ x, s x) ≤ 23 := by
    calc
      _ ≤ ∑ _ : Y, 1 := sum_le_sum fun x _ => hs x
      _ = 23 := by simp
  apply finish23 (by omega : 8 ≤ ∑ x, s x) stop tn tz tm
  by_cases big : ∃ y, 9 ≤ A C y
  · obtain ⟨y,hy⟩ := big
    have b := (highN hc y).2 (by omega)
    have small : (∑ x ∈ univ.erase y, iScore C x) ≤ 3 * ∑ x ∈ univ.erase y, A C x := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => iScore_lim hc x
    have i := sum_erase_add _ (iScore C) (mem_univ y)
    have a := sum_erase_add _ (A C) (mem_univ y)
    have g : (∑ x, ∑ y, s x*s y*I C x y) ≤ ∑ x, iScore C x := ss23 C
    omega
  push Not at big
  have hr (y : Y) (hy : deg C {y} ≠ 21) :
      3*r C y + 2*iScore C y ≤ 12*A C y + 4*jPay C y := by
    have := big y
    by_cases z : A C y ≤ 4
    · exact smalla hc y hy z (high2 hc y)
    · exact largea hc y (by omega) (by omega)
  have agg : 6*(∑ x, s x) + 2*(∑ x, ∑ y, s x*s y*I C x y) ≤
      12*(∑ x, A C x)+3*(∑ x, ∑ y, s x*s y*RP C x y) := agg23 hc h3 hr
  omega
end Rook
#print axioms Rook.close3

end



open Finset CWBounds Rook SmallLeave

theorem source : CWBounds.UpperBound 23 8 6 77 := by
  intro C hc
  have u : C.card ≤ 78 := Rook.bound C hc
  by_contra! h
  have q : C.card = 78 := by omega
  apply close3 hc q
  intro x a
  have := (saturated hc a).1
  by_contra! h
  exact noCanon4 hc q (canon4 hc a (by omega))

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

theorem solution : CWBounds.UpperBound 25 8 8 825 := by
  apply CWJohnson.j1 (u:=264) _ (by decide)
  apply CWJohnson.j1 (u:=77) _ (by decide)
  exact source

#print axioms solution
