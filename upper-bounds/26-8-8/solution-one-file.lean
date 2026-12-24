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
-- Cycle24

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

end

section
-- Cycle86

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
-- Rook24

namespace Rook
open Finset SmallLeave
structure Pack24 (L : Code) : Prop where
  card : #L = 22
  size : ∀ A ∈ L, #A = 5
  sep : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → #(A ∩ B) ≤ 1
  high : ∀ x, deg L {x} ≤ 5
structure Arc24 (L C : Code) : Prop where
  card : #C = 66
  size : ∀ A ∈ C, #A = 6
  arc : ∀ A ∈ C, ∀ B ∈ L, #(A ∩ B) ≤ 2
  one : ∀ x, deg L {x} + deg C {x} = 22
  two : ∀ x y, x ≠ y → deg L {x,y} + deg C {x,y} ≤ 5
  three : ∀ T : Word, T.card = 3 → deg C T ≤ 1
end Rook

end

section
-- Reduce24


/- A code of size ≥88 would have every degree exactly 22. Split it at
   coordinate zero into the link and the arcs, on the same 23 points. -/
namespace Rook
open Finset SmallLeave CWBounds
namespace Split24
abbrev W := Finset (Fin 24)
abbrev Family := Finset W

def down (A : W) : Word := univ.filter fun i => i.succ ∈ A
lemma mem (i : Y) (A : W) : i ∈ down A ↔ i.succ ∈ A := by simp [down]
lemma up (A : W) : (down A).image Fin.succ = A.erase 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [mem]
lemma size (A : W) : #(down A) = #(A.erase 0) := by
  rw [← up, card_image_of_injective _ (Fin.succ_injective 23)]
lemma meet (A B : W) : #(down A ∩ down B) = #((A ∩ B).erase 0) := by
  rw [← size, show down (A ∩ B) = down A ∩ down B by ext; simp [mem]]
lemma inj (T : Family) (h : ∀ A ∈ T, ∀ B ∈ T, 0 ∈ A ↔ 0 ∈ B) :
    Set.InjOn down (T : Set W) := by
  intro A hA B hB e
  ext i
  refine Fin.cases (h A hA B hB) (fun j => ?_) i
  rw [← mem, ← mem, e]
lemma degree (T : Family) (h : Set.InjOn down (T : Set W)) (S : Word) :
    deg (T.image down) S = deg T (S.image Fin.succ) := by
  have eq : (T.image down).filter (S ⊆ ·) =
      (T.filter (S.image Fin.succ ⊆ ·)).image down := by
    rw [filter_image]
    apply congrArg (image down)
    apply filter_congr
    intro A _
    simp [Finset.subset_iff, mem]
  unfold deg
  rw [eq, card_image_iff.mpr (h.mono (filter_subset _ _))]
end Split24
open Split24

set_option maxHeartbeats 800000 in
theorem reduce24 (C : Finset (Finset (Fin 24))) (hc : IsCode 24 8 6 C) (h : 88 ≤ C.card) :
    ∃ L E : Code, Pack24 L ∧ Arc24 L E := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  have h1 := CyclicLink.cap22 C hc h
  have t := deficit hc h1 (h:=0) (A:=∅) rfl
  rw [show deg C ∅ = #C by simp [deg]] at t
  have ds (i : Fin 24) : deg C {i} = 22 := by
    have b := single_le_sum (f:=fun x => 22 - deg C (insert x ∅))
      (fun _ _ => Nat.zero_le _) (show i ∈ univ \ (∅ : W) by simp)
    have := h1 {i} (by simp)
    change 22 - deg C {i} ≤ _ at b
    omega
  let P := C.filter (0 ∈ ·)
  let Q := C.filter (0 ∉ ·)
  have p (A) (ha : A ∈ P) : A ∈ C ∧ 0 ∈ A := mem_filter.mp ha
  have q (A) (ha : A ∈ Q) : A ∈ C ∧ 0 ∉ A := mem_filter.mp ha
  have pi := inj P (fun A ha B hb => iff_of_true (p A ha).2 (p B hb).2)
  have qi := inj Q (fun A ha B hb => iff_of_false (q A ha).2 (q B hb).2)
  have pc : #P = 22 := by simpa [deg,P] using ds 0
  have qc : #Q = 66 := by
    have b : #P + #Q = #C := card_filter_add_card_filter_not (s:=C) (0 ∈ ·)
    omega
  have split (S : Word) : deg (P.image down) S + deg (Q.image down) S = deg C (S.image Fin.succ) := by
    rw [degree P pi, degree Q qi]
    unfold deg P Q
    simp only [filter_filter]
    simpa only [filter_filter, and_comm] using
      card_filter_add_card_filter_not (s:=C.filter (S.image Fin.succ ⊆ ·)) (0 ∈ ·)
  refine ⟨P.image down, Q.image down, ⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [card_image_iff.mpr pi, pc]
  · intro A hA
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    rw [Split24.size,card_erase_of_mem (p A ha).2,hc.1 A (p A ha).1]
  · intro A hA B hB e
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
    have := CyclicLink.pk hc (p A ha).1 (p B hb).1 (fun f => e (congrArg down f))
    rw [meet,card_erase_of_mem (mem_inter.mpr ⟨(p A ha).2,(p B hb).2⟩)]
    omega
  · intro x
    rw [degree P pi,image_singleton]
    have u := h2 {0,x.succ} (by simp [(Fin.succ_ne_zero x).symm])
    simpa [deg,P,filter_filter,insert_subset_iff] using u
  · rw [card_image_iff.mpr qi, qc]
  · intro A hA
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    rw [Split24.size,erase_eq_of_notMem (q A ha).2,hc.1 A (q A ha).1]
  · intro A hA B hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
    have e : A ≠ B := fun f => (q A ha).2 (f.symm ▸ (p B hb).2)
    rw [meet]
    exact (card_le_card (erase_subset _ _)).trans (CyclicLink.pk hc (q A ha).1 (p B hb).1 e)
  · intro x; rw [split,image_singleton,ds]
  · intro x y e
    rw [split]
    exact h2 _ (by rw [card_image_of_injective _ (Fin.succ_injective 23)]; simp [e])
  · intro S hs
    exact (Nat.le_add_left _ _).trans ((split S).le.trans (h3 _ (by
      rw [card_image_of_injective _ (Fin.succ_injective 23),hs])))
end Rook
#print axioms Rook.reduce24

end

section
-- Arc85

namespace Rook
open Finset SmallLeave
structure Arc85 (L C : Code) : Prop where
  card : #C = 63
  size : ∀ A ∈ C, #A = 6
  arc : ∀ A ∈ C, ∀ B ∈ L, #(A ∩ B) ≤ 2
  one : ∀ x, deg L {x} + deg C {x} ≤ 22
  two : ∀ x y, x ≠ y → deg L {x,y} + deg C {x,y} ≤ 5
  three : ∀ T : Word, T.card = 3 → deg C T ≤ 1
end Rook

end

section
-- Reduce85


namespace Rook
open Finset SmallLeave CWBounds Split24

private theorem norm85 (C : Family) (hc : IsCode 24 8 6 C) (h : #C = 85) (h1 : Cap C 1 22) :
    ∃ D : Family, IsCode 24 8 6 D ∧ #D = 85 ∧ deg D {0} = 22 := by
  have ex : ∃ i : Fin 24, deg C {i} = 22 := by
    by_contra! neg
    have t := deficit hc h1 (h:=0) (A:=∅) rfl
    rw [show deg C ∅ = #C by simp [deg]] at t
    have b : ∑ _ : Fin 24, 1 ≤ ∑ i : Fin 24, (22 - deg C {i}) := by
      apply sum_le_sum
      intro i _
      have := h1 {i} (by simp)
      specialize neg i
      omega
    simp at b t
    omega
  obtain ⟨i,hi⟩ := ex
  let e := Equiv.swap i (0 : Fin 24)
  let f : W ↪ W := ⟨map e.toEmbedding, map_injective _⟩
  refine ⟨C.map f, ⟨?_,?_⟩, (card_map _).trans h, ?_⟩
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hA
    exact (card_map _).trans (hc.1 a ha)
  · intro A hA B hB ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hB
    have d := hc.2 a ha b hb (fun e => ne (congrArg f e))
    rw [← card_map (f:=e.toEmbedding), map_union, Finset.map_sdiff, Finset.map_sdiff] at d
    exact d
  · unfold deg at *
    rw [filter_map, card_map, ← hi]
    congr 1
    apply filter_congr
    intro A _
    have eq : ({i} : W).map e.toEmbedding = {0} := by simp [e]
    exact eq ▸ (map_subset_map (f := e.toEmbedding) (s₁:={i}) (s₂:=A))

theorem reduce85 (C : Family) (hc : IsCode 24 8 6 C) (h : 85 ≤ #C)
    (cap : ∀ D : Family, IsCode 24 8 6 D → 85 ≤ #D → Cap D 1 22) :
    ∃ L E : Code, Pack24 L ∧ Arc85 L E := by
  obtain ⟨D,hd,q⟩ := exists_subset_card_eq h
  have hd' : IsCode 24 8 6 D := ⟨fun A hA => hc.1 A (hd hA),
    fun A hA B hB => hc.2 A (hd hA) B (hd hB)⟩
  obtain ⟨C,hc,h,ds⟩ := norm85 D hd' q (cap D hd' q.ge)
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  have h1 := cap C hc h.ge
  let P := C.filter (0 ∈ ·)
  let Q := C.filter (0 ∉ ·)
  have p (A) (ha : A ∈ P) : A ∈ C ∧ 0 ∈ A := mem_filter.mp ha
  have q (A) (ha : A ∈ Q) : A ∈ C ∧ 0 ∉ A := mem_filter.mp ha
  have pi := inj P (fun A ha B hb => iff_of_true (p A ha).2 (p B hb).2)
  have qi := inj Q (fun A ha B hb => iff_of_false (q A ha).2 (q B hb).2)
  have pc : #P = 22 := by simpa [deg,P] using ds
  have qc : #Q = 63 := by
    have b : #P + #Q = #C := card_filter_add_card_filter_not (s:=C) (0 ∈ ·)
    omega
  have split (S : Word) : deg (P.image down) S + deg (Q.image down) S = deg C (S.image Fin.succ) := by
    rw [degree P pi, degree Q qi]
    unfold deg P Q
    simp only [filter_filter]
    simpa only [filter_filter, and_comm] using
      card_filter_add_card_filter_not (s:=C.filter (S.image Fin.succ ⊆ ·)) (0 ∈ ·)
  refine ⟨P.image down, Q.image down, ⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [card_image_iff.mpr pi, pc]
  · intro A hA
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    rw [Split24.size,card_erase_of_mem (p A ha).2,hc.1 A (p A ha).1]
  · intro A hA B hB e
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
    have := CyclicLink.pk hc (p A ha).1 (p B hb).1 (fun f => e (congrArg down f))
    rw [meet,card_erase_of_mem (mem_inter.mpr ⟨(p A ha).2,(p B hb).2⟩)]
    omega
  · intro x
    rw [degree P pi,image_singleton]
    have u := h2 {0,x.succ} (by simp [(Fin.succ_ne_zero x).symm])
    simpa [deg,P,filter_filter,insert_subset_iff] using u
  · rw [card_image_iff.mpr qi, qc]
  · intro A hA
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    rw [Split24.size,erase_eq_of_notMem (q A ha).2,hc.1 A (q A ha).1]
  · intro A hA B hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
    have e : A ≠ B := fun f => (q A ha).2 (f.symm ▸ (p B hb).2)
    rw [meet]
    exact (card_le_card (erase_subset _ _)).trans (CyclicLink.pk hc (q A ha).1 (p B hb).1 e)
  · intro x; rw [split,image_singleton]; exact h1 _ (by simp)
  · intro x y e
    rw [split]
    exact h2 _ (by rw [card_image_of_injective _ (Fin.succ_injective 23)]; simp [e])
  · intro S hs
    exact (Nat.le_add_left _ _).trans ((split S).le.trans (h3 _ (by
      rw [card_image_of_injective _ (Fin.succ_injective 23),hs])))
end Rook
#print axioms Rook.reduce85

end

section
-- Lay24

namespace Rook
open Finset
def row0 : Fin 5 → Word := ![{21, 0, 1, 2, 3}, {21, 4, 5, 6, 7}, {21, 8, 9, 10, 11}, {21, 12, 13, 14, 15}, {21, 16, 17, 18, 19}]
def col0 : Fin 5 → Word := ![{22, 4, 8, 12, 16}, {22, 0, 9, 13, 17}, {22, 1, 5, 14, 18}, {22, 2, 6, 10, 19}, {22, 3, 7, 11, 15}]
def row1 : Fin 5 → Word := ![{21, 0, 1, 2, 19}, {21, 3, 4, 5, 6}, {21, 7, 8, 9, 10}, {21, 11, 12, 13, 14}, {21, 15, 16, 17, 18}]
def col1 : Fin 5 → Word := ![{22, 7, 11, 15, 20}, {22, 3, 8, 12, 16}, {22, 0, 4, 13, 17}, {22, 1, 5, 9, 18}, {22, 2, 6, 10, 14}]
def row2 : Fin 5 → Word := ![{21, 0, 1, 2, 19}, {21, 3, 4, 5, 6}, {21, 7, 8, 9, 10}, {21, 11, 12, 13, 14}, {21, 15, 16, 17, 18}]
def col2 : Fin 5 → Word := ![{22, 0, 11, 15, 20}, {22, 3, 7, 12, 16}, {22, 4, 8, 13, 17}, {22, 1, 5, 9, 18}, {22, 2, 6, 10, 14}]
def grow (k : Fin 3) := ![row0,row1,row2] k
def gcol (k : Fin 3) := ![col0,col1,col2] k
def grid24 (k : Fin 3) : Code := univ.image (grow k) ∪ univ.image (gcol k)
def Rel24 (L M : Code) : Prop := ∃ e : Equiv.Perm Y, ∀ A ∈ M, A.map e.toEmbedding ∈ L
end Rook

end

section
-- Hole24

namespace Rook
open Finset
def holes24 (k : Fin 3) (i j : R) : Prop :=
  if k = 0 then i = j else if k = 1 then
    (i = 0 ∧ j ≤ 1) ∨ (j = 0 ∧ i ≤ 1) ∨ (i = j ∧ i > 1)
  else (i = 0 ∧ 1 ≤ j ∧ j ≤ 2) ∨ (j = 0 ∧ 1 ≤ i ∧ i ≤ 2) ∨ (i = j ∧ i ≥ 3)
instance (k : Fin 3) (i j : R) : Decidable (holes24 k i j) := by unfold holes24; infer_instance

-- The two-star classification follows the proof for order six (NormDual33).
private structure DH where
  miss : Finset (R × R)
  j : R
  rows : ∀ i, ∃ j, (i,j) ∈ miss
  cols : ∀ j, ∃ i, (i,j) ∈ miss
  twice : miss.card = 6 → ∃ x z, x ≠ z ∧ (x,j) ∈ miss ∧ (z,j) ∈ miss
private def resultH (D : DH) := ∃ (k : Fin 3) (p q : Equiv.Perm R), ∀ i j, (i,j) ∈ D.miss ↔ holes24 k (p i) (q j)
private theorem labels (a b d : R) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ r : Equiv.Perm R, r a = 0 ∧ r b = 1 ∧ r d = 2 := by
  let u := Equiv.swap a (0:R)
  have ua : u a = 0 := Equiv.swap_apply_left _ _
  have ub : u b ≠ 0 := ua ▸ u.injective.ne hab.symm
  let v := u.trans (Equiv.swap (u b) 1)
  have va : v a = 0 := by
    change Equiv.swap _ _ (u a) = 0
    rw [ua,Equiv.swap_apply_of_ne_of_ne ub.symm (by decide)]
  have vb : v b = 1 := Equiv.swap_apply_left _ _
  have vd : v d ≠ 0 := va ▸ v.injective.ne had.symm
  have vd' : v d ≠ 1 := vb ▸ v.injective.ne hbd.symm
  refine ⟨v.trans (Equiv.swap (v d) 2), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap _ _ (v a) = 0
    rw [va,Equiv.swap_apply_of_ne_of_ne vd.symm (by decide)]
  · change Equiv.swap _ _ (v b) = 1
    rw [vb,Equiv.swap_apply_of_ne_of_ne vd'.symm (by decide)]

private def graphF (f : R → R) : Finset (R × R) :=
  univ.map ⟨fun i => (i,f i), fun _ _ e => congrArg Prod.fst e⟩

private theorem graphCard (f : R → R) : (graphF f).card = 5 := by
  simp [graphF, R]

private theorem graphMem (f : R → R) (x y : R) : (x,y) ∈ graphF f ↔ f x = y := by
  rw [graphF, mem_map]
  change (∃ i ∈ univ, (i,f i) = (x,y)) ↔ _
  simp

private theorem graphSub (D : DH) (f : R → R) (hf : ∀ i, (i, f i) ∈ D.miss) :
    graphF f ⊆ D.miss := by
  rintro ⟨i,j⟩ he
  obtain rfl := (graphMem f i j).mp he
  exact hf i

private theorem normSix (D : DH) (h6 : D.miss.card = 5) : resultH D := by
  choose f hf using D.rows
  have eq : graphF f = D.miss := eq_of_subset_of_card_le (graphSub D f hf) (by rw [h6,graphCard])
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := D.cols j
    rw [←eq,graphMem] at hi
    exact ⟨i,hi⟩
  let r := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  refine ⟨0,r,Equiv.refl _,?_⟩
  intro x y
  rw [←eq,graphMem]
  exact Iff.rfl

private theorem doubleRow (D : DH) (h7 : D.miss.card = 6) :
    ∃ x d c : R, d ≠ c ∧ d ≠ D.j ∧ (x,d) ∈ D.miss ∧ (x,c) ∈ D.miss := by
  have hlt : (univ : Finset R).card < D.miss.card := by rw [h7]; decide
  obtain ⟨⟨x,d⟩,hd,⟨x',c⟩,hc,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := Prod.fst) (fun _ _ => mem_univ _)
  change x = x' at he
  subst x'
  have hdc : d ≠ c := fun e => hn (by rw [e])
  by_cases hj : d = D.j
  · exact ⟨x,c,d,hdc.symm, hj ▸ hdc.symm,hc,hd⟩
  · exact ⟨x,d,c,hdc,hj,hd,hc⟩

private theorem extraEdge (D : DH) (h7 : D.miss.card = 6) :
    ∃ x c : R, ∃ f : R → R, f x ≠ c ∧ f x ≠ D.j ∧
      ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = c) := by
  obtain ⟨x,d,c,hdc,hdj,hd,hc⟩ := doubleRow D h7
  choose g hg using D.rows
  let f : R → R := fun i => if i = x then d else g i
  have fx : f x = d := by simp [f]
  have hf : ∀ i, (i, f i) ∈ D.miss := by
    intro i
    by_cases hi : i = x
    · rw [hi,fx]; exact hd
    · simpa [f,hi] using hg i
  have hn : (x,c) ∉ graphF f := by rw [graphMem,fx]; exact hdc
  have eq : insert (x,c) (graphF f) = D.miss := eq_of_subset_of_card_le
    (insert_subset hc (graphSub D f hf)) (by rw [h7,card_insert_of_notMem hn,graphCard])
  refine ⟨x,c,f,fx ▸ hdc,fx ▸ hdj,?_⟩
  intro i y
  rw [←eq,mem_insert,Prod.mk.injEq,graphMem,or_comm]

private theorem normOne (D : DH) (x : R) (f : R → R) (hn : f x ≠ D.j)
    (hm : ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = D.j))
    (h7 : D.miss.card = 6) : resultH D := by
  have hs : Function.Surjective f := by
    intro y
    by_cases he : y = D.j
    · subst y
      obtain ⟨z,w,hzw,hz,hw⟩ := D.twice h7
      rw [hm] at hz hw
      by_cases hz' : f z = D.j
      · exact ⟨z,hz'⟩
      · exact ⟨w, hw.resolve_right (fun e => hzw ((hz.resolve_left hz').1.trans e.1.symm))⟩
    · obtain ⟨i,hi⟩ := D.cols y
      exact ⟨i,((hm i y).mp hi).resolve_right (fun h => he h.2)⟩
  let p : Equiv.Perm R := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  obtain ⟨d,hd,hd'⟩ : ∃ d : R, p x ≠ d ∧ D.j ≠ d := by
    exact (by decide : ∀ a b : R, ∃ d : R, a ≠ d ∧ b ≠ d) (p x) D.j
  obtain ⟨c,hc,hj,-⟩ := labels (p x) D.j d hn hd hd'
  let r := p.trans c
  have hx : r x = 0 := hc
  have h : ∀ a b : R, holes24 1 a (Equiv.swap 0 1 b) ↔ a = b ∨ (a = 0 ∧ b = 1) := by decide
  refine ⟨1,r,c.trans (Equiv.swap 0 1),?_⟩
  intro i y
  rw [hm,Equiv.trans_apply c,h]
  change p i = y ∨ (i = x ∧ y = D.j) ↔ r i = c y ∨ (r i = 0 ∧ c y = 1)
  have e : r i = c y ↔ p i = y := c.injective.eq_iff
  rw [e,←hx,←hj,r.injective.eq_iff,c.injective.eq_iff]

private theorem star (a b : R) :
    holes24 2 (Equiv.swap 0 2 a) (Equiv.swap 0 2 (Equiv.swap (1:R) 2 b)) ↔
      (if a = 0 then 1 else a) = b ∨ (a = 2 ∧ b = 0) := by
  decide +revert

private theorem normTwo (D : DH) (x a : R) (f : R → R) (hn : f x ≠ D.j)
    (ha : a ≠ D.j) (hm : ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = a))
    (h7 : D.miss.card = 6) : resultH D := by
  obtain ⟨z,w,hzw,hz,hw⟩ := D.twice h7
  have ez := ((hm z _).mp hz).resolve_right (fun h => ha h.2.symm)
  have ew := ((hm w _).mp hw).resolve_right (fun h => ha h.2.symm)
  have hzx : z ≠ x := fun e => hn (e ▸ ez)
  have hwx : w ≠ x := fun e => hn (e ▸ ew)
  let g : R → R := fun i => if i = z then a else f i
  have hs : Function.Surjective g := by
    intro y
    by_cases hy : y = a
    · exact ⟨z,by simp [g,hy]⟩
    by_cases hj : y = D.j
    · exact ⟨w,by simp [g,hzw.symm,ew,hj]⟩
    obtain ⟨i,hi⟩ := D.cols y
    have e := ((hm i y).mp hi).resolve_right (fun h => hy h.2)
    have hi' : i ≠ z := by rintro rfl; exact hj (e.symm.trans ez)
    exact ⟨i,by simp [g,hi',e]⟩
  let p : Equiv.Perm R := Equiv.ofBijective g
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  obtain ⟨r,rz,rw',rx⟩ := labels z w x hzw hzx hwx
  let q := p.symm.trans r
  have qg (i) : q (g i) = r i := r.injective.eq_iff.mpr (p.symm_apply_apply i)
  have qa : q a = 0 := by simpa [g,rz] using qg z
  have qj : q D.j = 1 := by simpa [g,hzw.symm,ew,rw'] using qg w
  have qf (i) : q (f i) = if r i = 0 then 1 else r i := by
    simp only [←rz,r.injective.eq_iff]
    by_cases h : i = z
    · simp [h,ez,qj]
    · simpa [g,h] using qg i
  refine ⟨2,r.trans (Equiv.swap 0 2), (q.trans (Equiv.swap 1 2)).trans (Equiv.swap 0 2),?_⟩
  intro i y
  simp only [Equiv.trans_apply]
  rw [hm,star (r i) (q y),←qf,←rx,←qa,r.injective.eq_iff,q.injective.eq_iff,q.injective.eq_iff]

theorem hole24 (H : Finset (R × R)) (lo : 5 ≤ #H) (hi : #H ≤ 6) (hr : ∀ i, ∃ j, (i,j) ∈ H) (hc : ∀ j, ∃ i, (i,j) ∈ H) :
    ∃ (k : Fin 3) (p q : Equiv.Perm R), ∀ i j, (i,j) ∈ H ↔ holes24 k (p i) (q j) := by
  by_cases h : #H = 5
  · exact normSix ⟨H,0,hr,hc,fun e => by omega⟩ h
  have h7 : #H = 6 := by omega
  have hlt : (univ : Finset R).card < H.card := by rw [h7]; decide
  obtain ⟨⟨x,j⟩,hx,⟨z,j'⟩,hz,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := Prod.snd) (fun _ _ => mem_univ _)
  change j = j' at he
  subst j'
  let D : DH := ⟨H,j,hr,hc,fun _ => ⟨x,z,fun e => hn (by rw [e]),hx,hz⟩⟩
  obtain ⟨x,a,f,_,hn,hm⟩ := extraEdge D h7
  by_cases ha : a = D.j
  · subst a; exact normOne D x f hn hm h7
  exact normTwo D x a f hn ha hm h7

end Rook
#print axioms Rook.hole24

end

section
-- Pencil24


namespace Rook
open Finset SmallLeave
set_option maxHeartbeats 1600000

-- Rows through one of the two distinguished points, omitting the other.
structure Pencil24 (x y : Y) (f : R → Word) : Prop where
  sz : ∀ i, #(f i) = 5
  near : ∀ i, x ∈ f i
  far : ∀ i, y ∉ f i
  apart : ∀ i j, i ≠ j → #(f i ∩ f j) ≤ 1

namespace Pencil24
variable {x y : Y} {f g : R → Word}

theorem exists_lines {L : Code} (p : Pack24 L) (h : deg L {x} = 5) (z : deg L {x,y} = 0) :
    ∃ f : R → Word, Pencil24 x y f ∧ ∀ i, f i ∈ L := by
  let T := L.filter ({x} ⊆ ·)
  let e := Fintype.equivFinOfCardEq (α := ↥T) (n := 5) (by rw [Fintype.card_coe]; exact h)
  let f := fun i : R => (e.symm i).val
  have E (i : R) : f i ∈ L ∧ x ∈ f i := by
    simpa [f,T] using (show f i ∈ T from (e.symm i).property)
  refine ⟨f, ⟨fun i => p.size _ (E i).1, fun i => (E i).2, ?_, ?_⟩, fun i => (E i).1⟩
  · intro i hy
    have h' : f i ∈ L.filter ({x,y} ⊆ ·) := mem_filter.mpr ⟨(E i).1, insert_subset_iff.mpr ⟨(E i).2, singleton_subset_iff.mpr hy⟩⟩
    exact (card_pos.mpr ⟨_,h'⟩).ne' z
  · intro i j ne
    exact p.sep _ (E i).1 _ (E j).1 (fun q => ne (e.symm.injective (Subtype.ext q)))

def strip (x : Y) (f : R → Word) (i : R) := (f i).erase x

theorem only (P : Pencil24 x y f) (i j : R) (ne : i ≠ j) {t : Y}
    (a : t ∈ f i) (b : t ∈ f j) : t = x :=
  card_le_one.mp (P.apart i j ne) _ (mem_inter.mpr ⟨a,b⟩) _ (mem_inter.mpr ⟨P.near i,P.near j⟩)

theorem disj (P : Pencil24 x y f) (i j : R) (ne : i ≠ j) :
    Disjoint (strip x f i) (strip x f j) := by
  rw [disjoint_left]
  intro t a b
  exact (mem_erase.mp a).1 (P.only i j ne (mem_of_mem_erase a) (mem_of_mem_erase b))

theorem size (P : Pencil24 x y f) (i : R) : #(strip x f i) = 4 := by
  rw [strip,card_erase_of_mem (P.near i),P.sz]

theorem total (P : Pencil24 x y f) : #(univ.biUnion (strip x f)) = 20 := by
  rw [card_biUnion (fun i _ j _ => P.disj i j)]
  simp [P.size,R]

theorem avoids (P : Pencil24 x y f) : univ.biUnion (strip x f) ⊆ univ \ {x,y} := by
  intro t h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨ne,a⟩ := mem_erase.mp hi
  have ne' : t ≠ y := by rintro rfl; exact P.far i a
  simp [ne,ne']

theorem cross (P : Pencil24 x y f) (Q : Pencil24 y x g) (i j : R) :
    strip x f i ∩ strip y g j = f i ∩ g j := by
  ext t
  simp only [strip,mem_inter,mem_erase]
  constructor
  · exact fun h => ⟨h.1.2,h.2.2⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨by rintro rfl; exact Q.far j b,a⟩,⟨by rintro rfl; exact P.far i a,b⟩⟩

theorem meet (P : Pencil24 x y f) (Q : Pencil24 y x g) (i : R) :
    #(strip x f i ∩ univ.biUnion (strip y g)) = ∑ j, #(f i ∩ g j) := by
  rw [inter_biUnion, card_biUnion]
  · simp_rw [P.cross Q]
  · exact fun j _ k _ ne => (Q.disj j k ne).mono inter_subset_right inter_subset_right

theorem miss (P : Pencil24 x y f) (Q : Pencil24 y x g) (i : R) :
    ∃ j, #(f i ∩ g j) = 0 := by
  by_contra! h
  have t := sum_le_sum (s:=univ) fun j _ => Nat.one_le_iff_ne_zero.mpr (h j)
  rw [← P.meet Q] at t
  have := t.trans (card_le_card inter_subset_left)
  simp [P.size,R] at this

theorem count (P : Pencil24 x y f) (Q : Pencil24 y x g) :
    #(univ.biUnion (strip x f) ∩ univ.biUnion (strip y g)) = ∑ i, ∑ j, #(f i ∩ g j) := by
  rw [biUnion_inter, card_biUnion]
  · simp_rw [P.meet Q]
  · exact fun i _ j _ ne => (P.disj i j ne).mono inter_subset_left inter_subset_left

theorem bound (P : Pencil24 x y f) (Q : Pencil24 y x g) (ne : x ≠ y)
    (sep : ∀ i j, #(f i ∩ g j) ≤ 1) :
    let H := univ.filter (fun t : R × R => #(f t.1 ∩ g t.2) = 0)
    5 ≤ #H ∧ #H ≤ 6 := by
  have z := card_union_add_card_inter (univ.biUnion (strip x f)) (univ.biUnion (strip y g))
  rw [P.total,Q.total] at z
  have a := card_le_card (union_subset P.avoids (show univ.biUnion (strip y g) ⊆ univ \ {x,y} by
    rw [pair_comm]; exact Q.avoids))
  rw [card_sdiff_of_subset (subset_univ _),card_pair ne,card_univ,Fintype.card_fin] at a
  have b := card_le_card (inter_subset_left (s₁:=univ.biUnion (strip x f)) (s₂:=univ.biUnion (strip y g)))
  rw [P.total] at b
  let d := fun t : R × R => #(f t.1 ∩ g t.2)
  have eq : ∑ t, d t = #(univ.biUnion (strip x f) ∩ univ.biUnion (strip y g)) := by
    rw [P.count Q,← univ_product_univ,sum_product]
  have t := card_filter_add_card_filter_not (s:=(univ : Finset (R × R))) (fun i => d i = 0)
  have e : #{i | ¬ d i = 0} = ∑ t, d t := by
    rw [card_filter]; refine sum_congr rfl ?_
    intro i _; have u : d i ≤ 1 := sep _ _; split <;> omega
  rw [e,eq,card_univ,Fintype.card_prod,Fintype.card_fin] at t
  change 5 ≤ #{i | d i = 0} ∧ #{i | d i = 0} ≤ 6
  omega
end Pencil24
end Rook

end

section
-- Match24

namespace Rook
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

private def atoms (A : I → Word) (S T : Finset I) : Word :=
  univ.filter fun x => (∀ i ∈ S, x ∈ A i) ∧ (∀ i ∈ T, x ∉ A i)

private lemma peel (A : I → Word) (S T : Finset I) (i : I) :
    #(atoms A (insert i S) T) + #(atoms A S (insert i T)) = #(atoms A S T) := by
  have a : atoms A (insert i S) T = (atoms A S T).filter (· ∈ A i) := by
    ext x; simp [atoms]; tauto
  have b : atoms A S (insert i T) = (atoms A S T).filter (· ∉ A i) := by
    ext x; simp [atoms]; tauto
  rw [a,b,card_filter_add_card_filter_not]

private def sig (A : I → Word) (x : Y) := univ.filter fun i => x ∈ A i

private lemma sizeSig (A : I → Word) (S : Finset I) :
    Fintype.card {x // sig A x = S} = #(atoms A S Sᶜ) := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp only [atoms, mem_filter, mem_univ, true_and, mem_compl, Finset.ext_iff, sig]
  grind

theorem match24 (A B : I → Word)
    (h : ∀ S : Finset I, #{x | ∀ i ∈ S, x ∈ A i} = #{x | ∀ i ∈ S, x ∈ B i}) :
    ∃ e : Equiv.Perm Y, ∀ i, (A i).map e.toEmbedding = B i := by
  have n (S T : Finset I) : #(atoms A S T) = #(atoms B S T) := by
    induction T using Finset.induction_on generalizing S with
    | empty => simpa [atoms] using h S
    | @insert i T _ ih =>
      have := peel A S T i
      have := peel B S T i
      have := ih S
      have := ih (insert i S)
      omega
  let e (s : Finset I) : {x // sig A x = s} ≃ {x // sig B x = s} :=
    Fintype.equivOfCardEq (by rw [sizeSig,sizeSig,n])
  let f := Equiv.ofFiberEquiv e
  have hf (x : Y) : sig B (f x) = sig A x := (e _ ⟨x,rfl⟩).property
  refine ⟨f,?_⟩
  intro i
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  have hx : i ∈ sig B (f x) ↔ i ∈ sig A x := by rw [hf]
  simpa [sig] using hx.symm

#print axioms match24
end Rook

end

section
-- HH24

open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 800000
theorem hh24 {L : Code} (p : Pack24 L) : ∃ x y : Y, x ≠ y ∧ deg L {x}=5 ∧ deg L {y}=5 ∧ deg L {x,y}=0 := by
  have hc : IsCode 23 8 5 L := by
    refine ⟨p.size, ?_⟩
    intro A ha B hb ne
    have := p.sep A ha B hb ne
    have := card_sdiff_add_card_inter A B
    have u := card_sdiff_add_card_inter B A
    rw [inter_comm] at u
    have := p.size A ha
    have := p.size B hb
    rw [card_union_of_disjoint (by exact disjoint_left.mpr (by simp; grind))]
    omega
  let g := fun (x y : Y) => if x ≠ y then 1 - deg L {x,y} else 0
  have tot (x : Y) : (∑ y, g x y) + deg L {x} * 4 = 22 := by
    have t := deficit hc (pack hc (h:=2) (by decide)) (A:={x}) (h:=1) (by simp)
    simp_rw [Finset.pair_comm _ x] at t
    rw [← overV x _ (by simp [g])]
    rw [show (∑ y ∈ V x, g x y) = ∑ y ∈ V x, (1 - deg L {x,y}) from sum_congr rfl (fun y a => ite_eq_left (inV.mp a))]
    exact t
  have degs : (∑ x : Y, deg L {x}) = 110 := by
    have t := count hc (A:=∅) (h:=0) rfl
    rw [sdiff_empty,show deg L ∅ = 22 by simp [deg,p.card]] at t
    exact t
  let low := fun x => if deg L {x} = 5 then 0 else 1
  have lo : ∑ x, low x ≤ 5 := by
    have t : (∑ x : Y, (low x + deg L {x})) ≤ ∑ _ : Y, 5 := by
      apply sum_le_sum; intro x _; have := p.high x; unfold low; split <;> omega
    rw [sum_add_distrib,degs] at t
    simp at t; exact t
  by_contra! hn
  have each (x y : Y) : g x y ≤ low x * g x y + low y * g y x := by
    by_cases a : deg L {x} = 5 <;> by_cases b : deg L {y} = 5
    · by_cases c : x ≠ y
      · have := hn x y c a b; simp [g,c]; omega
      · simp only [g,ite_eq_right c,zero_le]
    all_goals simp [low,a,b,show g y x = g x y by simp only [g,ne_comm,Finset.pair_comm y x]]
  have t := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => each x y
  simp_rw [sum_add_distrib] at t
  rw [sum_comm (f:=fun x y => low y * g y x)] at t
  simp_rw [← mul_sum] at t
  have u := sum_le_sum (s:=univ) (fun x _ => show low x * (∑ y, g x y) + deg L {x} * 4 ≤ 20 + 2 * low x by
    have := tot x; unfold low; split <;> omega)
  have q := sum_congr (s₁:=univ) rfl (fun x _ => tot x)
  rw [sum_add_distrib,← sum_mul,degs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at q
  rw [sum_add_distrib,← sum_mul,degs,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
  have h : (∑ x, low x * ∑ y, g x y) ≤ 30 := by omega
  have b : (∑ x, ∑ y, g x y) ≤ 30 + 30 := t.trans (Nat.add_le_add h h)
  omega
end Rook
#print axioms Rook.hh24

end

section
-- Norm24



namespace Rook
open Finset SmallLeave
set_option maxHeartbeats 4000000
namespace Pencil24
variable {x y : Y} {f g : R → Word}

-- Common intersection of any subfamily. With at least two lines on
-- one side, the intersection collapses to their distinguished point.
def common (f : R → Word) (I : Finset R) : Word := univ.filter fun t => ∀ i ∈ I, t ∈ f i

theorem common_empty : common f ∅ = univ := by simp [common]
theorem common_one (i) : common f {i} = f i := by ext; simp [common]

theorem common_many (P : Pencil24 x y f) {I : Finset R} {i : R} (hi : i ∈ I) (ne : I ≠ {i}) :
    common f I = {x} := by
  have : ∃ j ∈ I, j ≠ i := by
    by_contra! h
    exact ne (Subset.antisymm (fun j hj => mem_singleton.mpr (h j hj)) (singleton_subset_iff.mpr hi))
  obtain ⟨j,hj,n⟩ := this
  ext t
  simp only [common,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun h => P.only j i n (h j hj) (h i hi), by rintro rfl k _; exact P.near k⟩

theorem eq_len {x' y' : Y} {f' : R → Word} (P : Pencil24 x y f) (P' : Pencil24 x' y' f') (I) :
    #(common f I) = #(common f' I) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · rw [common_empty,common_empty]
  by_cases e : I = {i}
  · rw [e,common_one,common_one,P.sz,P'.sz]
  rw [P.common_many hi e,P'.common_many hi e,card_singleton,card_singleton]

theorem eq_both {x' y' : Y} {f' g' : R → Word} (P : Pencil24 x y f) (Q : Pencil24 y x g)
    (P' : Pencil24 x' y' f') (Q' : Pencil24 y' x' g')
    (eq : ∀ i j, #(f i ∩ g j) = #(f' i ∩ g' j)) (I J : Finset R) :
    #(common f I ∩ common g J) = #(common f' I ∩ common g' J) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simpa [common_empty] using Q.eq_len Q' J
  rcases J.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · simpa [common_empty] using P.eq_len P' I
  have a : x ∉ common g J := fun h => Q.far j ((mem_filter.mp h).2 j hj)
  have a' : x' ∉ common g' J := fun h => Q'.far j ((mem_filter.mp h).2 j hj)
  by_cases e : I = {i}
  · rw [e,common_one,common_one]
    by_cases d : J = {j}
    · rw [d,common_one,common_one,eq]
    rw [Q.common_many hj d,Q'.common_many hj d]
    simp [P.far,P'.far]
  rw [P.common_many hi e,P'.common_many hi e]
  simp [a,a']

theorem eq_union (S : Finset (R ⊕ R)) :
    univ.filter (fun t => ∀ i ∈ S, t ∈ Sum.elim f g i) =
      common f (univ.filter fun i => Sum.inl i ∈ S) ∩ common g (univ.filter fun j => Sum.inr j ∈ S) := by
  ext t
  simp only [common,mem_inter,mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,
         fun ⟨a,b⟩ s => by cases s with | inl i => exact a i | inr j => exact b j⟩

theorem relabel (P : Pencil24 x y f) (p : Equiv.Perm R) : Pencil24 x y (f ∘ p) :=
  ⟨fun _ => P.sz _,fun _ => P.near _,fun _ => P.far _,fun _ _ h => P.apart _ _ (p.injective.ne h)⟩

theorem standard : ∀ k : Fin 3,
    (∀ i, #(grow k i) = 5 ∧ (21 : Y) ∈ grow k i ∧ (22 : Y) ∉ grow k i) ∧
    (∀ i, #(gcol k i) = 5 ∧ (22 : Y) ∈ gcol k i ∧ (21 : Y) ∉ gcol k i) ∧
    (∀ i j, i ≠ j → #(grow k i ∩ grow k j) ≤ 1 ∧ #(gcol k i ∩ gcol k j) ≤ 1) ∧
    (∀ i j, #(grow k i ∩ gcol k j) = if holes24 k i j then 0 else 1) := by decide +kernel
end Pencil24

open Pencil24

/-- The five lines at each of two nonadjacent full points give a 5x5
    grid with either five or six holes. Their intersections determine
    the ten lines up to a single permutation of the point set. -/
theorem lay24 {L : Code} (p : Pack24 L) : ∃ k, Rel24 L (grid24 k) := by
  obtain ⟨x,y,ne,hx,hy,h⟩ := hh24 p
  obtain ⟨f,P,hf⟩ := exists_lines p hx h
  obtain ⟨g,Q,hg⟩ := exists_lines p hy (by rw [pair_comm]; exact h)
  have sep (i j) : #(f i ∩ g j) ≤ 1 := p.sep _ (hf i) _ (hg j) (by
    intro e; exact Q.far j (e ▸ P.near i))
  let H := univ.filter (fun t : R × R => #(f t.1 ∩ g t.2) = 0)
  obtain ⟨lo,hi⟩ := P.bound Q ne sep
  obtain ⟨k,u,v,r⟩ := hole24 H lo hi (by
    intro i; obtain ⟨j,hj⟩ := P.miss Q i; exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩) (by
    intro j; obtain ⟨i,hi⟩ := Q.miss P j
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [inter_comm]; exact hi⟩⟩)
  obtain ⟨a,b,c,d⟩ := standard k
  have A : Pencil24 21 22 (grow k) :=
    ⟨fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2,fun i j n => (c i j n).1⟩
  have B : Pencil24 22 21 (gcol k) :=
    ⟨fun i => (b i).1,fun i => (b i).2.1,fun i => (b i).2.2,fun i j n => (c i j n).2⟩
  have eq (i j) : #(grow k i ∩ gcol k j) = #((f ∘ u.symm) i ∩ (g ∘ v.symm) j) := by
    have z := r (u.symm i) (v.symm j)
    simp only [H,mem_filter,mem_univ,true_and,Equiv.apply_symm_apply] at z
    rw [d,Function.comp_apply,Function.comp_apply]
    have := sep (u.symm i) (v.symm j)
    split
    · next h => exact (z.mpr h).symm
    · next h => have hn := mt z.mp h; omega
  obtain ⟨e,t⟩ := match24 (Sum.elim (grow k) (gcol k)) (Sum.elim (f ∘ u.symm) (g ∘ v.symm)) (by
    intro S; rw [eq_union,eq_union]
    exact A.eq_both B (P.relabel _) (Q.relabel _) eq _ _)
  refine ⟨k,e,?_⟩
  intro W hW
  rcases mem_union.mp hW with w|w
  · obtain ⟨i,_,rfl⟩ := mem_image.mp w
    have q : (grow k i).map e.toEmbedding = f (u.symm i) := t (.inl i)
    rw [q]; exact hf _
  · obtain ⟨j,_,rfl⟩ := mem_image.mp w
    have q : (gcol k j).map e.toEmbedding = g (v.symm j) := t (.inr j)
    rw [q]; exact hg _
end Rook
#print axioms Rook.lay24

end

section
-- Reindex85


namespace Rook
open Finset SmallLeave

private def back85 (e : Equiv.Perm Y) : Word ↪ Word :=
  ⟨map e.symm.toEmbedding, map_injective _⟩

private lemma back85_deg (e : Equiv.Perm Y) (L : Code) (T : Word) :
    deg (L.map (back85 e)) T = deg L (T.map e.toEmbedding) := by
  unfold deg
  rw [filter_map,card_map]
  congr 1
  apply filter_congr
  intro A _
  change T ⊆ A.map e.symm.toEmbedding ↔ _
  rw [← map_subset_map (f := e.toEmbedding),map_map]
  have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl Y := by
    ext; simp
  simp [he]

theorem reindex85 {L C M : Code} (p : Pack24 L) (a : Arc85 L C) (h : Rel24 L M) :
    ∃ L1 C1 : Code, Pack24 L1 ∧ Arc85 L1 C1 ∧ M ⊆ L1 := by
  obtain ⟨e,h⟩ := h
  refine ⟨L.map (back85 e), C.map (back85 e), ?_, ?_, ?_⟩
  · refine ⟨(card_map _).trans p.card, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨B,hB,rfl⟩ := mem_map.mp hA
      exact (card_map _).trans (p.size B hB)
    · intro A hA B hB ne
      obtain ⟨X,hX,rfl⟩ := mem_map.mp hA
      obtain ⟨Y,hY,rfl⟩ := mem_map.mp hB
      change #((X.map e.symm.toEmbedding) ∩ (Y.map e.symm.toEmbedding)) ≤ 1
      rw [← map_inter,card_map]
      exact p.sep X hX Y hY (fun he => ne (congrArg _ he))
    · intro x
      rw [back85_deg,map_singleton]
      exact p.high _
  · refine ⟨(card_map _).trans a.card, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨B,hB,rfl⟩ := mem_map.mp hA
      exact (card_map _).trans (a.size B hB)
    · intro A hA B hB
      obtain ⟨X,hX,rfl⟩ := mem_map.mp hA
      obtain ⟨Y,hY,rfl⟩ := mem_map.mp hB
      change #((X.map e.symm.toEmbedding) ∩ (Y.map e.symm.toEmbedding)) ≤ 2
      rw [← map_inter,card_map]
      exact a.arc X hX Y hY
    · intro x
      rw [back85_deg,back85_deg,map_singleton]
      exact a.one _
    · intro x y ne
      rw [back85_deg,back85_deg,map_insert,map_singleton]
      exact a.two _ _ (e.injective.ne ne)
    · intro T hT
      rw [back85_deg]
      exact a.three _ ((card_map _).trans hT)
  · intro A hA
    refine mem_map.mpr ⟨_, h A hA, ?_⟩
    change (A.map e.toEmbedding).map e.symm.toEmbedding = A
    have he : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl Y := by
      ext; simp
    simp [map_map,he]

#print axioms reindex85
end Rook

end

section
-- Model24

namespace Rook
open Finset
-- ('22233', (('+0', 3), ('+2', 6), ('T2', 3))) 
def model24_0 : Code := {{0, 1, 2, 3, 21},
  {4, 5, 6, 7, 21},
  {8, 9, 10, 11, 21},
  {12, 13, 14, 15, 21},
  {16, 17, 18, 19, 21},
  {4, 8, 12, 16, 22},
  {0, 9, 13, 17, 22},
  {1, 5, 14, 18, 22},
  {2, 6, 10, 19, 22},
  {3, 7, 11, 15, 22},
  {3, 5, 10, 13, 16},
  {2, 7, 9, 14, 16},
  {1, 7, 10, 12, 17},
  {3, 6, 8, 14, 17},
  {0, 6, 11, 12, 18},
  {1, 4, 11, 13, 19},
  {0, 5, 8, 15, 19},
  {0, 4, 10, 14, 20},
  {1, 6, 15, 16, 20},
  {2, 5, 11, 17, 20},
  {7, 8, 13, 18, 20},
  {3, 9, 12, 19, 20}}
-- ('33336', (('-0', 6), ('T0', 3))) 
def model24_1 : Code := {{0, 1, 2, 3, 21},
  {4, 5, 6, 7, 21},
  {8, 9, 10, 11, 21},
  {12, 13, 14, 15, 21},
  {16, 17, 18, 19, 21},
  {4, 8, 12, 16, 22},
  {0, 9, 13, 17, 22},
  {1, 5, 14, 18, 22},
  {2, 6, 10, 19, 22},
  {3, 7, 11, 15, 22},
  {3, 5, 10, 13, 16},
  {2, 7, 9, 14, 16},
  {1, 7, 10, 12, 17},
  {2, 5, 8, 15, 17},
  {3, 6, 9, 12, 18},
  {2, 4, 11, 13, 18},
  {0, 5, 11, 12, 19},
  {1, 4, 9, 15, 19},
  {1, 6, 11, 16, 20},
  {3, 4, 14, 17, 20},
  {0, 10, 15, 18, 20},
  {7, 8, 13, 19, 20}}
-- ('33336', (('+0', 3), ('+1', 6))) 
def model24_2 : Code := {{0, 1, 2, 19, 21},
  {3, 4, 5, 6, 21},
  {7, 8, 9, 10, 21},
  {11, 12, 13, 14, 21},
  {15, 16, 17, 18, 21},
  {7, 11, 15, 20, 22},
  {3, 8, 12, 16, 22},
  {0, 4, 13, 17, 22},
  {1, 5, 9, 18, 22},
  {2, 6, 10, 14, 22},
  {2, 4, 9, 12, 15},
  {1, 6, 8, 13, 15},
  {0, 6, 9, 11, 16},
  {1, 4, 7, 14, 16},
  {1, 3, 10, 11, 17},
  {2, 3, 7, 13, 18},
  {5, 10, 13, 16, 19},
  {6, 7, 12, 17, 19},
  {4, 8, 11, 18, 19},
  {2, 5, 8, 17, 20},
  {0, 10, 12, 18, 20},
  {3, 9, 14, 19, 20}}
-- ('22222', (('+1', 6), ('+2', 6), ('-0', 1))) 
def model24_3 : Code := {{0, 1, 2, 19, 21},
  {3, 4, 5, 6, 21},
  {7, 8, 9, 10, 21},
  {11, 12, 13, 14, 21},
  {15, 16, 17, 18, 21},
  {7, 11, 15, 20, 22},
  {3, 8, 12, 16, 22},
  {0, 4, 13, 17, 22},
  {1, 5, 9, 18, 22},
  {2, 6, 10, 14, 22},
  {0, 6, 9, 12, 15},
  {1, 3, 10, 13, 15},
  {0, 5, 10, 11, 16},
  {1, 4, 7, 14, 16},
  {2, 5, 7, 12, 17},
  {2, 4, 8, 11, 18},
  {5, 8, 14, 15, 19},
  {3, 9, 11, 17, 19},
  {6, 7, 13, 18, 19},
  {2, 9, 13, 16, 20},
  {1, 6, 8, 17, 20},
  {0, 3, 14, 18, 20}}
-- ('44455', (('+1', 6), ('-0', 1))) 
def model24_4 : Code := {{0, 1, 2, 19, 21},
  {3, 4, 5, 6, 21},
  {7, 8, 9, 10, 21},
  {11, 12, 13, 14, 21},
  {15, 16, 17, 18, 21},
  {7, 11, 15, 20, 22},
  {3, 8, 12, 16, 22},
  {0, 4, 13, 17, 22},
  {1, 5, 9, 18, 22},
  {2, 6, 10, 14, 22},
  {0, 6, 9, 12, 15},
  {1, 3, 10, 13, 15},
  {0, 5, 10, 11, 16},
  {2, 5, 7, 12, 17},
  {2, 4, 8, 11, 18},
  {0, 3, 7, 14, 18},
  {5, 8, 14, 15, 19},
  {6, 7, 13, 16, 19},
  {3, 9, 11, 17, 19},
  {4, 9, 14, 16, 20},
  {1, 6, 8, 17, 20},
  {10, 12, 18, 19, 20}}
def model24 (j : Fin 5) : Code := ![model24_0,model24_1,model24_2,model24_3,model24_4] j
end Rook

end

section
-- CandDefs24

open Finset SmallLeave
namespace Rook
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def unmask (t : ℕ) : Word := univ.filter (fun x => t.testBit x.val)
lemma unmask_mask (w : Word) : unmask (mask w) = w := by
  ext; simp [unmask, bit_mask]

def cand24 : Fin 3 → List ℕ
| 0 => [
   74792,74882,75812,75842,82504,82564,83073,84033,98852,98882,99361,136232,136322,137252,
   137282,147784,147844,148504,149524,164132,164162,164882,266824,266884,267393,268353,270664,270724,
   271384,272404,295233,295444,295953,528936,529026,530465,532776,532866,534546,541057,541208,542737,
   557345,557586,1053220,1053224,1053250,1053256,1053314,1053316,1053729,1053736,1053825,1053826,1054753,1054756,
   1054785,1054786,1057060,1057064,1057090,1057096,1057154,1057156,1057810,1057816,1057832,1057922,1058834,1058836,
   1058852,1058882,1065281,1065288,1065345,1065348,1065492,1065496,1065544,1065604,1066001,1066008,1066113,1067025,
   1067028,1067073,1081633,1081636,1081665,1081666,1081874,1081876,1081892,1081922,1082385,1082386,1082401,1114660,
   1114664,1114690,1114696,1114754,1114756,1115169,1115176,1115265,1115266,1116193,1116196,1116225,1116226,1122340,
   1122344,1122370,1122376,1122434,1122436,1123330,1123336,1123360,1123456,1124354,1124356,1124384,1124416,1130561,
   1130568,1130625,1130628,1131012,1131016,1131072,1131136,1131521,1131528,1131648,1132545,1132548,1132608,1146913,
   1146916,1146945,1146946,1147394,1147396,1147424,1147456,1147905,1147906,1147936,1179940,1179944,1179970,1179976,
   1180034,1180036,1180690,1180696,1180712,1180802,1181714,1181716,1181732,1181762,1183780,1183784,1183810,1183816,
   1183874,1183876,1184770,1184776,1184800,1184896,1185794,1185796,1185824,1185856,1196052,1196056,1196104,1196164,
   1196292,1196296,1196352,1196416,1197064,1197072,1197184,1198084,1198096,1198144,1212434,1212436,1212452,1212482,
   1212674,1212676,1212704,1212736,1213442,1213456,1213472,1311041,1311048,1311105,1311108,1311252,1311256,1311304,
   1311364,1311761,1311768,1311873,1312785,1312788,1312833,1314881,1314888,1314945,1314948,1315332,1315336,1315392,
   1315456,1315841,1315848,1315968,1316865,1316868,1316928,1318932,1318936,1318984,1319044,1319172,1319176,1319232,
   1319296,1319944,1319952,1320064,1320964,1320976,1321024,1343505,1343508,1343553,1343745,1343748,1343808,1344004,
   1344016,1344064,1344513,1344528,1573153,1573160,1573249,1573250,1573394,1573400,1573416,1573506,1574929,1574930,
   1574945,1576993,1577000,1577089,1577090,1577474,1577480,1577504,1577600,1579009,1579010,1579040,1581074,1581080,
   1581096,1581186,1581314,1581320,1581344,1581440,1583106,1583120,1583136,1589265,1589272,1589377,1589505,1589512,
   1589632,1589768,1589776,1589888,1591297,1591312,1605649,1605650,1605665,1605889,1605890,1605920,1606146,1606160,
   1606176]
| 1 => [
   37396,37441,37906,37921,41252,41282,41484,41994,49426,49441,49673,68116,68161,68626,
   68641,73892,73922,82066,82081,133412,133442,133644,134154,135332,135362,147594,264468,264513,
   265225,266388,266433,270476,278665,561680,561728,562192,562208,565536,565568,565768,565824,566280,
   566304,573712,573728,573960,573968,592400,592448,592912,592928,598176,598208,598592,599072,606352,
   606368,606736,657696,657728,657928,657984,658440,658464,659616,659648,660032,660512,671880,671904,
   672032,672264,788752,788800,789512,789520,790672,790720,791568,794760,794816,794944,795656,802952,
   802960,803088,1053204,1053249,1053714,1053729,1057060,1057090,1057292,1057802,1065234,1065249,1065481,1114644,
   1114689,1115154,1115169,1122340,1122370,1122820,1122880,1123330,1123360,1130514,1130529,1131009,1131024,1179940,
   1179970,1180172,1180682,1183780,1183810,1184260,1184320,1184770,1184800,1196042,1196290,1196320,1196552,1310996,
   1311041,1311753,1314836,1314881,1315841,1315856,1318924,1319172,1319232,1319944,1327113,1327361,1327376,1577488,
   1577536,1578000,1578016,1581344,1581376,1581576,1581632,1582088,1582112,1589520,1589536,1589768,1589776,1638928,
   1638976,1639440,1639456,1646624,1646656,1647104,1647616,1654800,1654816,1655296,1704224,1704256,1704456,1704512,
   1704968,1704992,1708064,1708096,1708544,1709056,1720328,1720352,1720576,1720832,1835280,1835328,1836040,1836048,
   1839120,1839168,1840128,1843208,1843264,1843456,1844224,1851400,1851408,1851648]
| 2 => [
   37156,37186,37396,37906,41124,41154,41484,41994,49298,49418,67876,67906,68116,68626,
   74305,74785,82209,82449,133284,133314,133644,134154,135745,136225,147617,147977,264340,264460,
   266561,267281,270529,271369,278673,278793,561440,561472,561680,561728,562192,562208,565408,565440,
   565768,565824,566280,566304,573584,573600,573704,573728,573960,573968,592160,592192,592400,592448,
   592912,592928,598592,599072,606496,606736,657568,657600,657928,657984,658440,658464,660032,660512,
   671904,672264,788624,788672,788744,788800,789512,789520,790848,791568,794816,795656,802960,803080,
   1052964,1052994,1053204,1053714,1056932,1056962,1057292,1057802,1065106,1065226,1114404,1114434,1114644,1115154,
   1122340,1122370,1122820,1122880,1123330,1123360,1130514,1130754,1130784,1131024,1179812,1179842,1180172,1180682,
   1183780,1183810,1184260,1184320,1184770,1184800,1196042,1196162,1196192,1196552,1310868,1310988,1314836,1315076,
   1315136,1315856,1318924,1319044,1319104,1319944,1327248,1327368,1577248,1577280,1577488,1577536,1578000,1578016,
   1581216,1581248,1581576,1581632,1582088,1582112,1589392,1589408,1589512,1589536,1589768,1589776,1638688,1638720,
   1638928,1638976,1639440,1639456,1646624,1646656,1647104,1647616,1654800,1654816,1655040,1655296,1704096,1704128,
   1704456,1704512,1704968,1704992,1708064,1708096,1708544,1709056,1720328,1720352,1720448,1720832,1835152,1835200,
   1835272,1835328,1836040,1836048,1839120,1839168,1839360,1840128,1843208,1843264,1843328,1844224,1851400,1851408,
   1851520,1851648]

end Rook

end

section
-- Sol24


namespace Rook
open Finset
set_option linter.style.longLine false

def sols24 (k : Fin 3) : List ℕ := ![
[
7588550360698465949473744155925200950269755853915596449634720685592856430645383201,
62165404551223330276162767710248671902770495676766531339372164724322228780782959235105,
62165404551223330276162767710248671902770495676766531339372164724322228780784032944161,
521481209941628438084777310203575133740241634595810840795651386457181447277127440328305942561,
521481209941628438084725547105974204523329590483337929542446254880624805108553329582708629537,
521481209941628438084725547105974204523329590483337929542446254880624805108553329583778177057,
242833640476238443193981594246452363272710762628192785150795116587638943478079557761,
115792089237737444590637532613941269812489601764489765108079598221771844624513,
115792089237737444590637532613941269812489601764489765108079598222854176383105,
1989292945639146568621542156623742025831133169361650174493208107889606458434500130046081,
1989292945639146568621542156623742025831133169361650174493208107889606458434517305720961,
237142198758023568253184778324795141370866434408794738843083835778081834582671489,
124330809160342705157503659748490702529469409607683710555445211762505949543887255376385,
124330809160342705157503659748490702529469409607683710555445211762505949544986766742017,
7588550388526307219733297346862130832302450641750961663645932316085928848688980481,
3705375125147154707703544854534602614627907478466881951841683044056542102979073,
3885337784451458141838952738531834475109773520534227115190716865755596186304412451329,
3705375125147154707703544854534602614627907478466881951841683044056542103208449,
7588550360698465949473744155925200950269755853915596449634720685592856432792866817,
242833640476238443193981594246452363272710762628192785150795116587638944027835371521,
7588550388526307219733297346862130832302450641750961663645932316085928850836463617,
521481209941628438084777310203575133740241634595810840795651386457181447277127440878061756417,
3885337784451458141838952738531834475109773520534227115190716865755596186304412467201,
237142198758023568253184778324795141370866434408794738843083835778081834582687745,
30354201441137444674665291531530322103530149953744607943000491258442937741611173906,
15541351137805832594315641921738791059498284291880545097445069917090282583942211110930,
3794275208397930128093723310097445559111048675413771209888664302380259598064951314,
15541351137805832594315641921738791059498284291880545097445069917090282583976570847250,
1852701697350095580926409095892173766996058745781909518302470772053220443553810,
1852701697350095580926409095892173766996058745781909518302470772053254803292178,
248661618204893321131611017457928513522655551683399435453484521308315726241917783122050,
31828687130255293120253792930252426512774901732782749199121457404116561671231623049904258,
32592575621351777380295157974496717727463289331045476405069946242853040039074260708078207234,
32592575621351777380295157974496717727463289331045476405069946242853040039074260742437929218,
1881621450106388175633028507139467341277508688663986786578418820663343672590594,
1881621450106388175633028507139467341277508688663986786578418820663859068666114,
32592575621351777380295131857048383925280988064686908868163505883799176977730137171798605826,
31828687130255293120253792930252426512774901732782749199121457404116561671231657409642498,
59285549799933833605517364924152591455622783941081445713149426061913355636047874,
521481209941628438084832524174349458250157988757492584784680840664702330826955235888179709972,
521481209941628438084728997979147599799093325697805512621737834817114227163929281216030705684,
474284397516047138100452881192225559570559960283415042337243902652970901167935508,
1018517988167246661637011510335796067119062486382483128898514108678671108481571404589891604,
1018517988167246661637011510335796067119062486382483128898514108678671108481571404856229908,
521481209941628438084728997979147599799093325697805512621737834817114227163929281216032800788,
3885337784451458141865251886570307092122845943439424161184515972935513655456200409156,
1018517988167243044017646376593881245318131236042740805525933093652022232418572452797382724,
1018517988167243044017646376593881245318131236042740805525933093652022232418572454942769220,
3885337784451458141865251886570307092122845943439424161184515972935513655456202489924,
485667223056432267731511382997711997450325586214186799048648130507155030652770849284,
3885337784451458141839129501716894525982691307137464987635280483017395324391652393476,
474284397516047162783220538990414718830946245628549842862415244178734231433920516,
3885337784451458141839129501716894525982691307137464987635280483017395324391654490116,
59285549799933833605517364924152591455622783941081445713149426061913355636047876,
62165404551223331132141074367174610937442367523155004593616211683991995855460790439976,
62165404551223331132141074367174610937442367523155004593616211683991995855461863657512,
509258994083621521570562295275739822156584499897209505033598704286399014135234791290839080,
509258994083621521570562295275739822156584499897209505033598704286399014135234792347803688,
60708402883820880531011568917818263356155489116077110196873980487501240273142548552,
1018517988167243043134223054830879355684366582944565454751276341982553720254400481074389064,
1018517988167243043134223054830879355684366582944565454751276341982553720254400482953437256,
1897137590064188572147859960041568010624004828611546138492729636482381539067306056,
1897137590064188572147859960041568010624004828611546138492729636482382638574739528,
62165404551449486693714414212539268589229789046538970859748277032628486041278751998024,
60708402883820880531011568917818263356155489116077110196873980487501240341862023240,
62165404551449486693714414212539268589229789046538970859748277032628486041278752489544,
31082702275611665997429683864273877671009672973298203360190106002757939156831971641608,
32592575621351777380295144494523384152143394555165798351940603876081209304539947212115841288,
1852673455404044514742859932007525112553180682108206276235625054558208081006856,
1852673455404044514742859932007525112553180682108206276235625054558689117344008,
32592575621351777380295144494523384152143394555165798351940603876081209304539948311627436296,
14821387425827346187612368070610401440496902482307176251176753802988307481690376,
14821387425827346187612368070610401440496902482307176251176753802988307494273288,
31082702275611665997429683864273877671009672973298203360190106002757939156832240075016,
32592575621351777380295131225174633913937873540497590145648655377215037913330897694744417288,
32592575621351777380295131225174633913937873540497590145648655377215037913330897696757683208,
1942668892225729070945790783209680332812024117634668033754714371617296685274226631688,
1942668892225729070945790783209680332812024117634668033754714371617296685823848227848,
3978585891278293137243064567996265027757312964026495673552304617181585814951625824146448,
3978585891278293137243064567996265027757312964026495673552304617181585814951694409405456,
231584178474843015430871403249233319309649705490863443132547041830500580729872,
231584178474843015430871403249233319309649705490863443132547041830500714947600,
509258994083623330818505755167898033559508041852748936406948663301291152029232185349325840,
474284397516047136467802651268516054438877298982943985982550425344500653449298960,
30354201441137444674665291531530322103530149953744607943000491258442938016489080848,
521481209941628438084832524174349458250157988757492584784680840664702330826955236163057616912,
474284397516047138100452881192225559570559960283415042337243902652970901168459792,
3794275208397930128093723310097445559111048675413771209888664302380259598081728528,
509258994083623330818505755167898033559508041852748936406948663301291152029232185366102032,
474284397516047136467802651268516054438877298982943985982550425344500653449822224,
509258994083621521567327101675681745381224435964427912431153279224340968769680548592501792,
7957171782563823280063448232563106628176187413547716485531028339013193706409120383501344,
463168357811983075043105179711866547142137964006472248811971199742546301947936,
7588550473334966329095745166860410799454649811966361499793224619196890265673670688,
509258994083621521567327101675681745381224435964427912431153279224340968769680549666242592,
173688133855974293136141115229955196875384471445549238500509684846163039095104,
173688133855974293136141115229955196875384471445549238500509684846987672815936,
118571099379038744060403845418673248120390917382446910370284408717832657746004288,
118571099379038744060403845418673248120390917382446910370284408717832657746018624,
127314748520905832704626438791974508390625253629574489796054739092086627966569003767333184,
2037035976334486086268445688512222195890030082007129205557393140560742163876463942676250944,
2037035976334486086268445688512222195890030082007129205557393140560742163876464011127292224,
127314748520905832704626438791974508390625253629574489796054739092086627966569003771494720,
63657374260510586240507585860504853025362754091950226122666454686187069487857651081808448,
63657374260510586240507585860504853025362754091950226122666454686187069487857925959453248,
2037035976334486086268445690054882718374171013497532288415555493885155067172466612320338496,
2037035976334486086268445690054882718374171013497532288415555493885155067172466612320600640,
115792090100034488822608272321125836748585810835686301956563378217851402914176,
115792090100034488822608272321125836748585810835686301956563378218109100951936,
2037035976334486086268445689232130439807852386047538895728365890515795819601136741965234560,
2037035976334486086268445689232130439807852386047538895728365890515795819601136759128326528,
463168357811983075043105179711866547142137964006472248811971199742546301948032,
248661618204893321131611017457928513522655551683399435453484521308315726241934962991232,
2037035976334486086268445688435089169783557480900637158190062221187022528019615181643055232,
485667223056432267731511382997711997450325586214186799048648130507155030652771111424,
7588550473334966329095745166860410799454649811966361499793224619196890265673671168,
2037035976334486086268445688435089169783557480900637158190062221187022528019615181643055616,
32592575621351777380295131857048383925280988064686908868163505883799176977730137171798606848,
474284397516047162783220538990414718830946245628549842862415244178734231433921536,
7957171782563823280063448232563106628176187413547716485531028339013193706409120517719040,
62165404580171352578751829874246117512499428757415141318055927909808049639561122811937,
7588550360260205056452543355423088107003040227774943633667982378182647353939370017,
115792089237316195423571751256458363098444362369777280729767675033314294505601,
3885337784451458141838949524655841738100548768296602428417603604767957920150538223745,
7588608256301372841376859859021880919032377843792609100380474551153985833354170881,
25711008709640422085298408206882635378289043695767710492787201,
1852673538225000675426156359095100323478523568776156525703488690825668347562002,
509258994083621521567138382049011690902661948120669545227481688889967937440742126164983826,
115792089264276142140938438686448369050975930724939039791407295856191595415938,
1881621450106388175633028602172149806733690898213348362573288648162809916555650,
474313345538356465503802647341837842543959896945565527954336425785093316063936514,
1018517988167243043244650785753388317938573384075511218872714194382452956948676764858648596,
474284397516047136454946760725567834030549290623892424964002341197599174954074132,
3885337842347502760497021525438660299792231160172704763432508075941147593947387791940,
1018517988167243043134222845850193637848436816664564152463661303005999241782712304876421700,
3885337784451458141838923813647037813467501385492900842646670502526796145798580092932,
62165404551223330269633405601689719391798861454359417217511764573350452810181804856360,
509258994083621521570562295276543291178713971485393556431431248125941619724322899146974248,
1018517988167243043134223054829272417640107592691324237857465485608917243039519933420576840,
62165404551223330269422781018352606509134696870309627828795212461332596207253287338056,
1852673427797059127580604782268501663423470942004290795124228315298056007586056,
3450873173395281989498349235256566373662808502489052049506295043129608,
474284397516047138101254780938921207859734023452440828159446977034506905483219984,
210624583337114373578523760036362185404820664415373079330407064592,
509258994083621521567111422128055548971010942825155456801107713109348548578642813533175840,
173688133855974293135356477513031861779907635454452416193163638529664897780032,
26959946667156769776830478642453065359819960293055741547784188199232,
7588550360256754183279198290343253822518012402027419664113716759769921738816757888,
1645504558087453812587913612401138016450348393966911386204770816,
110427941548649020598961939802984453109825925801764757020546500117267456
],
[
46768052397311152642408937444618478854868549304578,
12259964326927110872183689472944497350691865163202625540,
12259964326927110877500600822258860728050599499007004712,
784010576022555470712188573608807457886536,
11150712903050457060358966823076188202795336,
5846006571101703924942312540899901764168025903368,
45672013279208954954295976688823455585172259080,
45672013279042801456060944505286156425128611848,
784010578659268717977979837067319157329984,
11151053186066415106139212169553730735259712,
5846006560212668183472359345740575675923648547072,
46768052395950023012465906761551634902835097768448,
2854496746543983594299697965489670665728561185,
93536104810955858410235786792510026095881967669377,
93536104810955858410235786792510028330089595801729,
2854496746541387448346310630246165967362200065,
178406307187523889210422164494847570310414354,
93536104800066822507773511027129789522146380220546,
93536104800066822668765137256114923512227687317634,
2854498107673456348655957417360691101377497346,
178405966905156968426701206030912672904593428,
23945242826029555947226167210897551327992418063614532,
1532495540865888858401183478709101592432971076899701316,
1532495540865888858401183478709101592430736869272076356,
178406312504436189262726286737159700694999080,
1532495540865888858358996066733506189432302875338874952,
1532495540865888858361592212686893524675807573838929992,
178406312504436189262735694576637292583100424,
49039857307708443467799413155213764291116899963238419472,
49039857307708443467799413155213764291117040666903905296,
49039857307708443467633420627559838753867921598313432096,
49039857307708443467633259635933609768733931517006447648,
23945242826029853694256658059312199348868189898146112,
23945242826029513411889737275591240884933293012418880,
23945242826029555947226167210897551327851714935128640,
2854498107673456348655948009521213509640390912,
87112291134198311192204335798728660238466,
2787593155018765957237545220377241186353282,
2874705435758229345349341491349277519265922,
2874705440940384999082343284667800222843010,
2874705440950526202675243300265144673779842,
2874705440950526203884167966958269241639042,
2874705440950526203884169119862181662441602,
2874705440950526203884169119879773781377154,
2874705440950526203884169119879773840097410,
2874705440950526203884169119879773848354946,
2874705440950526203884169119879773848469634,
87112950545759377054634665564635259814146,
11417981542312293047596695766362023193659654402,
11418068653933610809950884453809622196181614850,
11418068654598224806605402350976145451422662914,
11418068654598224807843332945528559987031359746,
11418068654598224807843341799965715367616135426,
11418068654598224807843342390261523527298531586,
11418068654598224807843342390261525725784916226,
11418068654598224807843342390261525726319689986,
11418068654598224807843342390261525726321721602,
664938521397876815468258101450834178,
766247770432944429179498037080573470825724132402462978,
766247770432944429843787516419372980550844506522059010,
766247770432944429844112030021271250136106562946138370,
766247770432944429844112034973031112129722483189809410,
766247770432944429844112034973031407277486925054279938,
766247770432944429844112034973031407277623264496124162,
766247770432944429844112034973031407277627662005764354,
766247770432944429844112034973031407277627662274199810,
11418068654598224807843342390261525726321770754,
766247770432944429844112034973031407277627662542110978,
766247770432944429844112034973031407277627662542569730,
11418068654598224807843342390261525726321786882,
2874705440950526203884169119879773848485890,
766247770432944429844112034973031407277627662542635010,
10891694197461774747892396019840637274628,
91343852335839888379474219109176270752550291972,
91343863222217173857935218191356094448572369412,
91343863224875629849350307432253036034770668036,
91343863224875629849485707124049874502337759748,
91343863224875629849505049936587247816829635076,
91343863224875629849505049937163708019377244676,
91343863224875629849505049937163708568864623108,
91343863224875629849505049937163708569124669956,
91343863224875629849505049937163708569132993028,
170307336962418377419321864563575525892,
2923003274661971989909318811120200600159556506116,
2923003274831947019870314928367774927992905568772,
2923003274832113173367312162773317143325642363396,
2923003274832113173369787891736160452046793773572,
2923003274832113173369788042842664531838585836036,
2923003274832113173369788042851887903325684797956,
2923003274832113173369788042851887903875373502980,
2923003274832113173369788042851887903875407057412,
2923003274832113173369788042851887903875440579076,
2923003274832113173369788042851887903875440607748,
91343863224875629849505049937163708569133056516,
5449834783985825021951563868868920282116,
1393801891821414755952519962190483223022596,
1399241092780166631704442340681150393027588,
1399246409690882120767705726507894811200516,
1399246409692149752025120842075324719107076,
1399246409692149771367929344223373087017988,
1399246409692149771367933955909254075452420,
1399246409692149771367933955909391380188164,
1399246409692149771367933955909391506017284,
1399246409692149771367933955909391514340356,
1399246409692149771367933955909391514403844,
1399246409692149771367933955909391514404868,
91343863224875629849505049937163708569133058052,
2923003274832113173369788042851887903875440611332,
174224592632708004841626593849608923385896,
182687704666383633962972152468330222000590688296,
182687878890934728296031306405615105080598073384,
182687878890955497483388074463673890798733758504,
182687878890955497483465407937197364108753244200,
182687878890955497483465445679235738918495850536,
182687878890955497483465445716129191881542864936,
182687878890955497483465445716129227063767470120,
182687878890955497483465445716129227065914429480,
174224571864159270372408523480560982036520,
2993155353253689176481785314482108348730845505785896,
2993155353427913748344671982475242033035162478448680,
2993155353427913748345300856015199006214811233554472,
2993155353427913748345305807756466681804432249196584,
2993155353427913748345305807775356145484111016366120,
2993155353427913748345305807775356147665542085873704,
2993155353427913748345305807775356147735910293180456,
2993155353427913748345305807775356147735910796496936,
182687878890955497483465445716129227065914822696,
2993155353427913748345305807775356147735910829527080,
182687878890955497483465445716129227065914949672,
2993155353427913748345305807775356147735910830047272,
2636792476637236103195450486556936,
6129982163463555433433428752648606556763886691056355592,
6129982163463555433435984336258666667237304044718393608,
6129982163463555433436024821849711456313814345677015304,
6129982163463555433436024901077873965966465920793577736,
6129982163463555433436024901077873970506094345183037704,
6129982163463555433436024901077873970578150839709337864,
6129982163463555433436024901077873970578151937073481992,
6129982163463555433436024901077873970578151939086747912,
6129982163463555433436024901077873970578151939204188424,
340283015967958972037668697026018181384,
23384026197294447340305977832034822404089170657544,
23384026197634729058189808978644743445208897716488,
23384026197634729707217012775183913969321745875208,
23384026197634729707226906624091640094487541219592,
23384026197634729707226916295498196448570985447688,
23384026197634729707226916295498197010421427241224,
23384026197634729707226916295498197011520804651272,
23384026197634729707226916295498197011520922091784,
23384026197634729707226916295498197011520936771848,
23384026197634729707226916295498197011520938836232,
6129982163463555433436024901077873970578151939220963592,
6129982163463555433436024901077873970578151939220965384,
182687878890955497483465445716129227065914953736,
2993155353427913748345305807775356147735910830051336,
23384026197634729707226916295498197011520938868744,
680585513170516472528314199180715377696,
1427247692726739209697831571014479453561701408,
1427248373270703864140619187249572331781243936,
1427248373291462910369956671928482343472481312,
1427248373291473051574154034853887002510771232,
1427248373291473051574758495457851307884430368,
1427248373291473051574758497763694282738385952,
1427248373291473051574758497763694317031015456,
1427248373291473051574758497763694317089735712,
1427248373291473051574758497763694317097993248,
1427248373291473051574758497763694317098107936,
182687878890955497483465445716129227065914953760,
2993155353427913748345305807775356147735910830051360,
1427248373291473051574758497763694317098123296,
1361140014536757424137899171376667857536,
22300745209077476145106002673390011100992128,
22302106328160566181890200914758745515397760,
22302106338382900622130642808428160163549824,
22302106338545159889288449614902704776188544,
22302106338545159898959846948447701319062144,
22302106338545159898959856171819729583903360,
22302106338545159898959856171819738106729088,
22302106338545159898959856171819738157060736,
22302106338545159898959856171819738173805184,
22302106338545159898959856171819738173833856,
22302106338545159898959856171819738173837440,
2874705440950526203884169119879773848486016,
6129982163463555433436024901077873970578151939220965632,
11418068654598224807843342390261525726321787136,
23384026197634729707226916295498197011520938868992,
766247770432944429844112034973031407277627662542635264,
91343863224875629849505049937163708569133058560,
22302106338545159898959856171819738173837824,
2923003274832113173369788042851887903875440611840,
1399246409692149771367933955909391514405888,
1427248373291473051574758497763694317098124288,
24519928653854221733740042805478115473592931776139903106,
11692013101369482280998224318939726108992825540866,
5708990941006561362046685424829755009104089668,
356811968370241827106453676723062308645962308,
1461501637341536742170041535711228818608944713768,
5986310706529156424445866961786554806279156271681608,
3064991081731777716719295352560449282092720964050618632,
47890485652059367106065592355498848342877815321952520,
95780971304118734212211660712840320317170671681668128,
196159429230833773870201050992739463193299388546958295360,
98079714615416886934944756591232657820454067258248958080,
187072209583800091402094131946186470624557625576448
],
[
348789426134526744295041246454318289162273,
93536104789518069172521587002387761702167323381793,
22300767130792553592657065920682403835174930,
5708990792756101454684265225446014587860181010,
44236707720004410005006096982651852833924,
374144419157391711814267603857062600263304252769412,
2787636017419191956304423796147607805659208,
22835963126162960960996187970203988744741357640,
340323945860625987167253148906832269345,
21932264465752322394402647387990466578,
680730907623759796178548437635912172676,
42867613005268414579995183712370559048,
784637716923335095480802905897981157924994876900915576865,
784637716923335095479473698184605846884350862705484136481,
191561942608236277435976878477111081504785048862232833,
191561942608236787859527259885401294743537771811475713,
12554203470773361527671578927545048618073072418925454581778,
12554203470773361527671911153414356432435768470506219528210,
196159429230833773872526875467118892258900187377216012420,
196159429230833773869868460040368270177616099636027080836,
766247770432944514249765402266171044045423624260699652,
766247770432944769461540592970245315167556941057115652,
3138550867693340381917894873863129380151442064917810677832,
3138550867693340381918559325601745008876836279141665900616,
11692013101369482930034093724069646446043832803856,
11692013098689759290531705704368278778819845841424,
46768052395950025446350097919304096775819499964736,
46768052394610163626598903777227151421857440500032,
11417981542976907045643886246485049063916994593,
1361132063911411888249098530308436822273,
11417982222215009038773086563680938942418424065,
191561942608237468424261141376409478633928631374610689,
191561942608236277435976879716250601894824214108602625,
1329227997177598493192681381278287873,
784637716923335095480802905937595239184421631906856075265,
784637716923335095479473840160854102426401144596840087553,
187072209578355573611203850253622007492063732449298,
87112618238759502360612323110504542265346,
91343852335839888379648304435848251042617639044,
91343852673464448345776384611497511307123377668,
2722259584424422367438918158999391068676,
766247770432947151438108900890205158899275768770609668,
766247770432944514249765402577998347646774537127215620,
2658455991918002392232938460961333252,
196159429230833773869868500607353872549706364111114747908,
196159429230833773872526875625575217288509181117105455108,
1496577676626844588402833183843519941191402583523400,
21778736096939192059707804980949941258248,
11692013098732295235433930329163877543097711747600,
11692013101369482930034171359793071567016134992400,
85071889962907992452923192600112415248,
187072209578398108826095234638497320750006425109008,
12554203470773361527671579576582155937278484728769916461072,
12554203470773361527674237302406941349587122464796839010320,
81132191668298963091673642975248,
5575186299652938214331574953048304630399008,
46768052394759034890496938746079077306811533003072,
46768052395950025446350117715469004651373483034944,
1496577676626865855888545442645623242838489639977280,
170141508018638180341383884722136973632,
3138550867693340381919223939599772866505085021156553033792,
3138550867693340381917897470011558648672060834125937936448,
162259915143226720543982462468160,
1393796574948728842926899443523751936278656,
23139203546851473096553279364437234714880,
5575356441140674422364789847383524119712000,
1393881646798126851996141535226179053176320,
89834545516184668749591847876758212731392
]] k
end Rook

end

section
-- Map24

namespace Rook
open Finset
set_option linter.style.longLine false
set_option maxRecDepth 8192

def source24 (j : Fin 5) : List (List Y) := ![
[[0, 1, 2, 3, 21], [4, 5, 6, 7, 21], [8, 9, 10, 11, 21], [12, 13, 14, 15, 21], [16, 17, 18, 19, 21], [4, 8, 12, 16, 22], [0, 9, 13, 17, 22], [1, 5, 14, 18, 22], [2, 6, 10, 19, 22], [3, 7, 11, 15, 22], [3, 5, 10, 13, 16], [2, 7, 9, 14, 16], [1, 7, 10, 12, 17], [3, 6, 8, 14, 17], [0, 6, 11, 12, 18], [1, 4, 11, 13, 19], [0, 5, 8, 15, 19], [0, 4, 10, 14, 20], [1, 6, 15, 16, 20], [2, 5, 11, 17, 20], [7, 8, 13, 18, 20], [3, 9, 12, 19, 20]],
[[0, 1, 2, 3, 21], [4, 5, 6, 7, 21], [8, 9, 10, 11, 21], [12, 13, 14, 15, 21], [16, 17, 18, 19, 21], [4, 8, 12, 16, 22], [0, 9, 13, 17, 22], [1, 5, 14, 18, 22], [2, 6, 10, 19, 22], [3, 7, 11, 15, 22], [3, 5, 10, 13, 16], [2, 7, 9, 14, 16], [1, 7, 10, 12, 17], [2, 5, 8, 15, 17], [3, 6, 9, 12, 18], [2, 4, 11, 13, 18], [0, 5, 11, 12, 19], [1, 4, 9, 15, 19], [1, 6, 11, 16, 20], [3, 4, 14, 17, 20], [0, 10, 15, 18, 20], [7, 8, 13, 19, 20]],
[[0, 1, 2, 19, 21], [3, 4, 5, 6, 21], [7, 8, 9, 10, 21], [11, 12, 13, 14, 21], [15, 16, 17, 18, 21], [7, 11, 15, 20, 22], [3, 8, 12, 16, 22], [0, 4, 13, 17, 22], [1, 5, 9, 18, 22], [2, 6, 10, 14, 22], [2, 4, 9, 12, 15], [1, 6, 8, 13, 15], [0, 6, 9, 11, 16], [1, 4, 7, 14, 16], [1, 3, 10, 11, 17], [2, 3, 7, 13, 18], [5, 10, 13, 16, 19], [6, 7, 12, 17, 19], [4, 8, 11, 18, 19], [2, 5, 8, 17, 20], [0, 10, 12, 18, 20], [3, 9, 14, 19, 20]],
[[0, 1, 2, 19, 21], [3, 4, 5, 6, 21], [7, 8, 9, 10, 21], [11, 12, 13, 14, 21], [15, 16, 17, 18, 21], [7, 11, 15, 20, 22], [3, 8, 12, 16, 22], [0, 4, 13, 17, 22], [1, 5, 9, 18, 22], [2, 6, 10, 14, 22], [0, 6, 9, 12, 15], [1, 3, 10, 13, 15], [0, 5, 10, 11, 16], [1, 4, 7, 14, 16], [2, 5, 7, 12, 17], [2, 4, 8, 11, 18], [5, 8, 14, 15, 19], [3, 9, 11, 17, 19], [6, 7, 13, 18, 19], [2, 9, 13, 16, 20], [1, 6, 8, 17, 20], [0, 3, 14, 18, 20]],
[[0, 1, 2, 19, 21], [3, 4, 5, 6, 21], [7, 8, 9, 10, 21], [11, 12, 13, 14, 21], [15, 16, 17, 18, 21], [7, 11, 15, 20, 22], [3, 8, 12, 16, 22], [0, 4, 13, 17, 22], [1, 5, 9, 18, 22], [2, 6, 10, 14, 22], [0, 6, 9, 12, 15], [1, 3, 10, 13, 15], [0, 5, 10, 11, 16], [2, 5, 7, 12, 17], [2, 4, 8, 11, 18], [0, 3, 7, 14, 18], [5, 8, 14, 15, 19], [6, 7, 13, 16, 19], [3, 9, 11, 17, 19], [4, 9, 14, 16, 20], [1, 6, 8, 17, 20], [10, 12, 18, 19, 20]]] j
def gridMs24 (k : Fin 3) : List ℕ := ![
[2097167, 2097392, 2100992, 2158592, 3080192, 4264208, 4334081, 4472866, 4719684, 4229256],
[2621447, 2097272, 2099072, 2127872, 2588672, 5277824, 4264200, 4333585, 4456994, 4211780],
[2621447, 2097272, 2099072, 2127872, 2588672, 5277697, 4264072, 4333840, 4456994, 4211780]] k
def certs24 (k : Fin 3) : List (ℕ × Fin 5 × ℕ × ℕ) := ![
[
(7588550360698465949473744155925200950269755853915596449634720685592856430645383201, 0, 29435622565346244453937714881988640, 29435622565346244453937714881988640),
(62165404551223330276162767710248671902770495676766531339372164724322228780782959235105, 0, 29435622527869508305283340921182372, 29435622527869508305283340921182372),
(62165404551223330276162767710248671902770495676766531339372164724322228780784032944161, 0, 26841889436847982135974852727806119, 26841927775512499574709871224952007),
(521481209941628438084777310203575133740241634595810840795651386457181447277127440328305942561, 0, 29396167705385750367852583838948673, 29396279234051912667419564104300548),
(521481209941628438084725547105974204523329590483337929542446254880624805108553329582708629537, 0, 29396321209951659383371118548621665, 29396314046246614588120234475333636),
(521481209941628438084725547105974204523329590483337929542446254880624805108553329583778177057, 0, 26881179823174611249288439899199810, 28098873675834561024983997980213582),
(242833640476238443193981594246452363272710762628192785150795116587638943478079557761, 0, 29435544613497415291175265571536961, 29435581790539066364164678975849474),
(115792089237737444590637532613941269812489601764489765108079598221771844624513, 0, 26881170079422286592625123073238432, 28099114725941625781679667422570944),
(115792089237737444590637532613941269812489601764489765108079598222854176383105, 0, 29396232277892412946762798558881250, 29395921889414780241841215065489546),
(1989292945639146568621542156623742025831133169361650174493208107889606458434500130046081, 0, 29435544538543978734433159389488456, 29435580553806773310935897176511622),
(1989292945639146568621542156623742025831133169361650174493208107889606458434517305720961, 0, 26841890598313714339223137925997899, 26841890598466237299331654322624741),
(237142198758023568253184778324795141370866434408794738843083835778081834582671489, 0, 26880862920498183054450895405521506, 28098790846318628579144474983465102),
(124330809160342705157503659748490702529469409607683710555445211762505949543887255376385, 0, 29435505000469093697922990110642373, 29435581678108893658802283660949932),
(124330809160342705157503659748490702529469409607683710555445211762505949544986766742017, 0, 26841968549694537034413129730265287, 26841891872675123540072400909974925),
(7588550388526307219733297346862130832302450641750961663645932316085928848688980481, 0, 26881011628084072495189291753186848, 28098999516629814803018890967585216),
(3705375125147154707703544854534602614627907478466881951841683044056542102979073, 0, 29396276949817179870198697652926688, 29396049010517553479396893019017536),
(3885337784451458141838952738531834475109773520534227115190716865755596186304412451329, 0, 29435581790539066364164678975849474, 29435544613497415291175265571536961),
(3705375125147154707703544854534602614627907478466881951841683044056542103208449, 0, 26881175175952676950748675471653025, 28099222658786044515164652826671114),
(7588550360698465949473744155925200950269755853915596449634720685592856432792866817, 0, 26841927812989164242230958521059363, 26841927812989164242230958521059363),
(242833640476238443193981594246452363272710762628192785150795116587638944027835371521, 0, 26841967350596114292301957998608451, 26841891835198530353651151591703650),
(7588550388526307219733297346862130832302450641750961663645932316085928850836463617, 0, 29396072627298642056326493861455459, 29395609440416824489245001634560138),
(521481209941628438084777310203575133740241634595810840795651386457181447277127440878061756417, 0, 26881026318609882824264720545455459, 28099030931546279625420075118367054),
(3885337784451458141838952738531834475109773520534227115190716865755596186304412467201, 0, 26842007001063358216013778208752643, 26842008162645015741107670702099521),
(237142198758023568253184778324795141370866434408794738843083835778081834582687745, 0, 29395963532622862862257025307646531, 29395789328736580934434118180022724),
(30354201441137444674665291531530322103530149953744607943000491258442937741611173906, 0, 29435584189049036476339808811189312, 29435584189049036476339808811189312),
(15541351137805832594315641921738791059498284291880545097445069917090282583942211110930, 0, 29435584151572300327685434850383044, 29435584151572300327685434850383044),
(3794275208397930128093723310097445559111048675413771209888664302380259598064951314, 0, 29396008054791979477416279141522882, 29396087352845414472531058661589444),
(15541351137805832594315641921738791059498284291880545097445069917090282583976570847250, 0, 26841889399215291597111966194341063, 26841889399215255856579407202359463),
(1852701697350095580926409095892173766996058745781909518302470772053220443553810, 0, 26881174876401125576910446079317441, 28099103932635896557482371808634894),
(1852701697350095580926409095892173766996058745781909518302470772053254803292178, 0, 29396276687782542768211864714745314, 29395930284184235128577531529593156),
(248661618204893321131611017457928513522655551683399435453484521308315726241917783122050, 0, 26841843433398784916896653996295170, 26841398696572473666175327222726721),
(31828687130255293120253792930252426512774901732782749199121457404116561671231623049904258, 0, 26841843395766094378033767462830114, 26841399895825742913018780321939490),
(32592575621351777380295157974496717727463289331045476405069946242853040039074260708078207234, 0, 29396167811473640956042714732211268, 29396273012922861441750656977405455),
(32592575621351777380295157974496717727463289331045476405069946242853040039074260742437929218, 0, 26881067354091613484238523119152231, 28099037302589137529547662517377520),
(1881621450106388175633028507139467341277508688663986786578418820663343672590594, 0, 26841640215304745622863660101730401, 26841603150809120545902803295439874),
(1881621450106388175633028507139467341277508688663986786578418820663859068666114, 0, 29435217478096287306673958724599906, 29435217478096287306673958724599906),
(32592575621351777380295131857048383925280988064686908868163505883799176977730137171798605826, 0, 29396321316039549971561249441884260, 29396317419143718518311108061731343),
(31828687130255293120253792930252426512774901732782749199121457404116561671231657409642498, 0, 29435379846540722452871154642255907, 29435130663182155950170953620655138),
(59285549799933833605517364924152591455622783941081445713149426061913355636047874, 0, 26881250763897729759936723522466825, 28099242221641027327231635233127937),
(521481209941628438084832524174349458250157988757492584784680840664702330826955235888179709972, 0, 29396167855141400676129229099117760, 29396273237783278333675898529986688),
(521481209941628438084728997979147599799093325697805512621737834817114227163929281216030705684, 0, 29396321359707309691647763808790752, 29396317644004135410236050040629376),
(474284397516047138100452881192225559570559960283415042337243902652970901167935508, 0, 29435621366090687549329222215501825, 29435621366090687549329222215501825),
(1018517988167246661637011510335796067119062486382483128898514108678671108481571404589891604, 0, 29435503801213536793314497444155558, 29435543301811685681204377590150604),
(1018517988167246661637011510335796067119062486382483128898514108678671108481571404856229908, 0, 26842008162529090419262063406944423, 26842007000868518122973161620713965),
(521481209941628438084728997979147599799093325697805512621737834817114227163929281216032800788, 0, 26881179972931515935033998477732034, 28098877273603518653740770197111242),
(3885337784451458141865251886570307092122845943439424161184515972935513655456200409156, 0, 29435420621349044425534120227046496, 29435295430138848788475064549936192),
(1018517988167243044017646376593881245318131236042740805525933093652022232418572452797382724, 0, 26841681027237721749823765510066373, 26841476722676366809804329923788237),
(1018517988167243044017646376593881245318131236042740805525933093652022232418572454942769220, 0, 29435176665812408808813190597218503, 29435053835635411394673986891069932),
(3885337784451458141865251886570307092122845943439424161184515972935513655456202489924, 0, 26841764207729678333046898303173730, 26841643925852830666945086184521795),
(485667223056432267731511382997711997450325586214186799048648130507155030652770849284, 0, 26841516298264586001724346106742816, 26841439470955624258877019981449248),
(3885337784451458141839129501716894525982691307137464987635280483017395324391652393476, 0, 26841516260631895462861459573277760, 26841477846978629717769912703878208),
(474284397516047162783220538990414718830946245628549842862415244178734231433920516, 0, 29435420583872308276879746266240228, 29435295392662112639820690589129924),
(3885337784451458141839129501716894525982691307137464987635280483017395324391654490116, 0, 29435052711333326787408504310203459, 29435052711333326787408504310203459),
(59285549799933833605517364924152591455622783941081445713149426061913355636047876, 0, 29396232340350359641343384139412584, 29396029597596820798743416799281638),
(62165404551223331132141074367174610937442367523155004593616211683991995855460790439976, 0, 26881046330304299330149095808836100, 28099000078780892773399080621841842),
(62165404551223331132141074367174610937442367523155004593616211683991995855461863657512, 0, 29396028061499581547557694714847847, 29395609777706556312966569023424775),
(509258994083621521570562295275739822156584499897209505033598704286399014135234791290839080, 0, 29435381045797423240369576987394145, 29435294230882148000976642204797954),
(509258994083621521570562295275739822156584499897209505033598704286399014135234792347803688, 0, 26841803782969318921980784314187874, 26841641527346291612015203854614626),
(60708402883820880531011568917818263356155489116077110196873980487501240273142548552, 0, 29435457798583283934672260467592193, 29435457798583283934672260467592193),
(1018517988167243043134223054830879355684366582944565454751276341982553720254400481074389064, 0, 29435341432769101647117301526499557, 29435294155928639963101075207568812),
(1018517988167243043134223054830879355684366582944565454751276341982553720254400482953437256, 0, 26841804982067741664091956045844710, 26841641414916226128489006758345101),
(1897137590064188572147859960041568010624004828611546138492729636482381539067306056, 0, 29435458997838840839280753134079008, 29435458997838840839280753134079008),
(1897137590064188572147859960041568010624004828611546138492729636482382638574739528, 0, 26841764245481760697379824315927586, 26841807456076122309731286560866339),
(62165404551449486693714414212539268589229789046538970859748277032628486041278751998024, 0, 29435341395292365498462927565693289, 29435292956673083058492582541081997),
(60708402883820880531011568917818263356155489116077110196873980487501240341862023240, 0, 26841803858316314082228757992606722, 26841803858316314007957951131746401),
(62165404551449486693714414212539268589229789046538970859748277032628486041278752489544, 0, 26841766605926559557835850252591466, 26841640215660669187852850943211948),
(31082702275611665997429683864273877671009672973298203360190106002757939156831971641608, 0, 26841476723024945412790460095728672, 26841728304819141316618251418012704),
(32592575621351777380295144494523384152143394555165798351940603876081209304539947212115841288, 0, 26841437110190392027941526419049536, 26841843433473232517111410663162976),
(1852673455404044514742859932007525112553180682108206276235625054558208081006856, 0, 26881204781642513427584927128887684, 28099115325569368419546552250638770),
(1852673455404044514742859932007525112553180682108206276235625054558689117344008, 0, 29396187712093352437993999412273638, 29395921289787895378391541937157383),
(32592575621351777380295144494523384152143394555165798351940603876081209304539948311627436296, 0, 29435131862437712854779446287141953, 29435418222837930430469060713055235),
(14821387425827346187612368070610401440496902482307176251176753802988307481690376, 0, 26881204931399418113330485707419908, 28099230453950558748472060011590930),
(14821387425827346187612368070610401440496902482307176251176753802988307494273288, 0, 29396187861849002746270644672442725, 29396036418363692907095097222963623),
(31082702275611665997429683864273877671009672973298203360190106002757939156832240075016, 0, 29435130663182155950170953620655138, 29435379846540722452871154642255907),
(32592575621351777380295131225174633913937873540497590145648655377215037913330897694744417288, 0, 26841437072557701489078639885584480, 26841681102695762999326676059457632),
(32592575621351777380295131225174633913937873540497590145648655377215037913330897696757683208, 0, 29435093486140504877181540216342625, 29435254655330526815812098965145603),
(1942668892225729070945790783209680332812024117634668033754714371617296685274226631688, 0, 29435458960362104690626379173272740, 29435458960362104690626379173272740),
(1942668892225729070945790783209680332812024117634668033754714371617296685823848227848, 0, 26841725869340578591123718522674342, 26841807493552786977183955757994183),
(3978585891278293137243064567996265027757312964026495673552304617181585814951625824146448, 0, 29435504962992357549268616149836105, 29435580478853336754193790994463117),
(3978585891278293137243064567996265027757312964026495673552304617181585814951694409405456, 0, 26841930173553354928157023937012043, 26841890673419566634339108920966572),
(231584178474843015430871403249233319309649705490863443132547041830500580729872, 0, 26881170229179191278370681651770656, 28099229854322816110605176223709504),
(231584178474843015430871403249233319309649705490863443132547041830500714947600, 0, 29396232427648063255039443819050337, 29396037017990577770544760989618186),
(509258994083623330818505755167898033559508041852748936406948663301291152029232185349325840, 0, 29435543414241858386566772905050146, 29435543414241858386566772905050146),
(474284397516047136467802651268516054438877298982943985982550425344500653449298960, 0, 26881016425062911479474614759265857, 28098982727057738606409419641393166),
(30354201441137444674665291531530322103530149953744607943000491258442938016489080848, 0, 26841927775356473703368071987594307, 26841889436691992005165612482430019),
(521481209941628438084832524174349458250157988757492584784680840664702330826955236163057616912, 0, 26881026468366787510010279123987683, 28099036927821776043141717620167114),
(474284397516047138100452881192225559570559960283415042337243902652970901168459792, 0, 26841967425823717627079892197738499, 26841931410748972097935050989897825),
(3794275208397930128093723310097445559111048675413771209888664302380259598081728528, 0, 26880867867271668726828889225403875, 28099069307608505130653504288860302),
(509258994083623330818505755167898033559508041852748936406948663301291152029232185366102032, 0, 26842006963430667677150891675287587, 26842006963391746233889117342534690),
(474284397516047136467802651268516054438877298982943985982550425344500653449822224, 0, 29396117037188771877775560017319523, 29395597447880699669779920676993348),
(509258994083621521567327101675681745381224435964427912431153279224340968769680548592501792, 0, 26841679828139299007712593778409537, 26841476647723073215363489419330562),
(7957171782563823280063448232563106628176187413547716485531028339013193706409120383501344, 0, 26841679865891381372045519791163393, 26841437072445654812585288100055041),
(463168357811983075043105179711866547142137964006472248811971199742546301947936, 0, 29396276906149420150112183286020196, 29396048785657136587471934397137103),
(7588550473334966329095745166860410799454649811966361499793224619196890265673670688, 0, 29435380970843986683627470805345640, 29435292994149854947747860405460102),
(509258994083621521567327101675681745381224435964427912431153279224340968769680549666242592, 0, 29435216278840730402065466058113091, 29435053910588883692016996976690274),
(173688133855974293136141115229955196875384471445549238500509684846163039095104, 0, 26841641414403168364974831833387237, 26841603038379090802909169351897549),
(173688133855974293136141115229955196875384471445549238500509684846987672815936, 0, 29435177865067965713421683263705318, 29435217403142815009330948638979564),
(118571099379038744060403845418673248120390917382446910370284408717832657746004288, 0, 26881245817124244087558729702584456, 28099242446501551440993263356720712),
(118571099379038744060403845418673248120390917382446910370284408717832657746018624, 0, 29396187818181243026184130305536233, 29396029222830352826366590955626733),
(127314748520905832704626438791974508390625253629574489796054739092086627966569003767333184, 0, 29435294230882148000976642204797954, 29435381045797423240369576987394145),
(2037035976334486086268445688512222195890030082007129205557393140560742163876463942676250944, 0, 26841600677854965327058650631507009, 26841845831983202774812263208518659),
(2037035976334486086268445688512222195890030082007129205557393140560742163876464011127292224, 0, 29435295430138848788475064549936192, 29435420621349044425534120227046496),
(127314748520905832704626438791974508390625253629574489796054739092086627966569003771494720, 0, 26841640290651740783111633780149249, 26841727105562441090294635548445697),
(63657374260510586240507585860504853025362754091950226122666454686187069487857651081808448, 0, 26841844594864517120144939194486950, 26841399970779179469589852633577965),
(63657374260510586240507585860504853025362754091950226122666454686187069487857925959453248, 0, 29435340233512400859618879181361319, 29435130588228647912295386623425996),
(2037035976334486086268445690054882718374171013497532288415555493885155067172466612320338496, 0, 26841600640222274788195764098041953, 26841682301952463827642229636237315),
(2037035976334486086268445690054882718374171013497532288415555493885155067172466612320600640, 0, 29435257053841640810877158479136864, 29435257053841640810877158479136864),
(115792090100034488822608272321125836748585810835686301956563378217851402914176, 0, 26841476647797342078012525896598624, 26841604350064677257726409536736320),
(115792090100034488822608272321125836748585810835686301956563378218109100951936, 0, 29435053910588883692016996976690274, 29435216278840730402065466058113091),
(2037035976334486086268445689232130439807852386047538895728365890515795819601136741965234560, 0, 26841562301713783220802544838253765, 26841845869459867442264931365460103),
(2037035976334486086268445689232130439807852386047538895728365890515795819601136759128326528, 0, 29435295392662112639820690589129924, 29435420583872308276879746266240228),
(463168357811983075043105179711866547142137964006472248811971199742546301948032, 0, 26881216061677502924976919466817573, 28099223033553263039440332630735920),
(248661618204893321131611017457928513522655551683399435453484521308315726241934962991232, 0, 29435418222837930430469060713055235, 29435131862437712854779446287141953),
(2037035976334486086268445688435089169783557480900637158190062221187022528019615181643055232, 0, 26841562264081092681939658304788709, 26841682264475799160121108013978759),
(485667223056432267731511382997711997450325586214186799048648130507155030652771111424, 0, 29435091087630534765006410381002787, 29435091087630534765006410381002787),
(7588550473334966329095745166860410799454649811966361499793224619196890265673671168, 0, 26841727030686918968901964241577322, 26841640290613998522792809473446117),
(2037035976334486086268445688435089169783557480900637158190062221187022528019615181643055616, 0, 29435257016364904662222784518330596, 29435257016364904662222784518330596),
(32592575621351777380295131857048383925280988064686908868163505883799176977730137171798606848, 0, 26881220858656341909262242472896582, 28098877648370880140146681808356848),
(474284397516047162783220538990414718830946245628549842862415244178734231433921536, 0, 26841725831588496226790792509920486, 26841643888376094518358847618486439),
(7957171782563823280063448232563106628176187413547716485531028339013193706409120517719040, 0, 29435254655330526815812098965145603, 29435093486140504877181540216342625),
(62165404580171352578751829874246117512499428757415141318055927909808049639561122811937, 1, 29435622565346244453937714881988640, 29435622565346244453937714881988640),
(7588550360260205056452543355423088107003040227774943633667982378182647353939370017, 1, 9801567494458504722271360715602022, 6881253941471924498128413052161508),
(115792089237316195423571751256458363098444362369777280729767675033314294505601, 1, 8341272383977228947775523135965255, 6881364821624504048709412998186468),
(3885337784451458141838949524655841738100548768296602428417603604767957920150538223745, 1, 29435544613497415291175265571536961, 29435581790539066364164678975849474),
(7588608256301372841376859859021880919032377843792609100380474551153985833354170881, 1, 29435581790539066364164678975849474, 29435544613497415291175265571536961),
(25711008709640422085298408206882635378289043695767710492787201, 1, 6880909254558578949345825962605606, 6881305345767519887990094164380708),
(1852673538225000675426156359095100323478523568776156525703488690825668347562002, 1, 9801532866020388821871555724585061, 6881138813211140564629451447516772),
(509258994083621521567138382049011690902661948120669545227481688889967937440742126164983826, 1, 29435584189049036476339808811189312, 29435584189049036476339808811189312),
(115792089264276142140938438686448369050975930724939039791407295856191595415938, 1, 20916955898033151036730397973107713, 15683634845397797542277487579008001),
(1881621450106388175633028602172149806733690898213348362573288648162809916555650, 1, 29435295430138848788475064549936192, 29435420621349044425534120227046496),
(474313345538356465503802647341837842543959896945565527954336425785093316063936514, 1, 29435420621349044425534120227046496, 29435295430138848788475064549936192),
(1018517988167243043244650785753388317938573384075511218872714194382452956948676764858648596, 1, 29435621366090687549329222215501825, 29435621366090687549329222215501825),
(474284397516047136454946760725567834030549290623892424964002341197599174954074132, 1, 8341204365039854723841663542242373, 6881535602838468163060808715568740),
(3885337842347502760497021525438660299792231160172704763432508075941147593947387791940, 1, 29435457798583283934672260467592193, 29435457798583283934672260467592193),
(1018517988167243043134222845850193637848436816664564152463661303005999241782712304876421700, 1, 20916998920987858149052080856257570, 15684138532215578074819064037539875),
(3885337784451458141838923813647037813467501385492900842646670502526796145798580092932, 1, 15683937156798433972608571761873921, 15683974294519259463438079361143809),
(62165404551223330269633405601689719391798861454359417217511764573350452810181804856360, 1, 20916994124121173926501215872537602, 15684133735200213305506984811462753),
(509258994083621521570562295276543291178713971485393556431431248125941619724322899146974248, 1, 29435458997838840839280753134079008, 29435458997838840839280753134079008),
(1018517988167243043134223054829272417640107592691324237857465485608917243039519933420576840, 1, 10450963648063120563471041645532227, 15683668223698038570746062737245859),
(62165404551223330269422781018352606509134696870309627828795212461332596207253287338056, 1, 5217944906828403499349215434298435, 15683662227431691276628086656861301),
(1852673427797059127580604782268501663423470942004290795124228315298056007586056, 1, 15683973994856624279703987773559811, 15683939255489082033528715608085601),
(3450873173395281989498349235256566373662808502489052049506295043129608, 1, 10450955253621907215582161562326019, 15683747374264955685646296982490785),
(474284397516047138101254780938921207859734023452440828159446977034506905483219984, 1, 29435543414241858386566772905050146, 29435543414241858386566772905050146),
(210624583337114373578523760036362185404820664415373079330407064592, 1, 6880943882996694849745630953622567, 6880904307978913215792199138655268),
(509258994083621521567111422128055548971010942825155456801107713109348548578642813533175840, 1, 29435257053841640810877158479136864, 29435257053841640810877158479136864),
(173688133855974293135356477513031861779907635454452416193163638529664897780032, 1, 15683978791723308502254852757279779, 15683936856984830924586277545202723),
(26959946667156769776830478642453065359819960293055741547784188199232, 1, 5217940109961719276798350450578467, 15683738979486351403292894355786805),
(7588550360256754183279198290343253822518012402027419664113716759769921738816757888, 1, 29435381045797423240369576987394145, 29435294230882148000976642204797954),
(1645504558087453812587913612401138016450348393966911386204770816, 1, 10450917027533884325811343662896130, 15683590533214397132699931745813153),
(110427941548649020598961939802984453109825925801764757020546500117267456, 1, 5217901883873696387027532551148578, 15683592931715217784619947488542773)
],
[
(46768052397311152642408937444618478854868549304578, 0, 22450986117714658100878153121726956, 25245562142224861557146036289676802),
(12259964326927110872183689472944497350691865163202625540, 0, 13728148933827675373415479403359300, 18640313486914935369056249348031908),
(12259964326927110877500600822258860728050599499007004712, 0, 23906247729093342029720168929887720, 25245566939233492510083595009008720),
(784010576022555470712188573608807457886536, 0, 12390871782538832446812369191312422, 18953102995405204346101263733362733),
(11150712903050457060358966823076188202795336, 0, 23906114210679778446951144902630438, 18640314912168848555889462866022445),
(5846006571101703924942312540899901764168025903368, 0, 22647390278657150183868247626089960, 14871450079185250485937696014541895),
(45672013279208954954295976688823455585172259080, 0, 23788275780025662508960344127472108, 14871470466497456279562195414754530),
(45672013279042801456060944505286156425128611848, 0, 13531752211405878188208107459976261, 18953105105923220134546229834286221),
(784010578659268717977979837067319157329984, 0, 18560479752962066251997147647115632, 14871456169867684647629237930630434),
(11151053186066415106139212169553730735259712, 0, 17304319768922440488110111795085680, 25245564147944220298358629171740962),
(5846006560212668183472359345740575675923648547072, 0, 18560517031210715876069591526943812, 18953095511892219020318643077776804),
(46768052395950023012465906761551634902835097768448, 0, 18874810216162859514987773888437317, 18640300295136261344627918867989645),
(2854496746543983594299697965489670665728561185, 2, 29435622565346244453937714881988640, 29435622565346244453937714881988640),
(93536104810955858410235786792510026095881967669377, 2, 28176875101246824678186004135394539, 28176875101246824678186004135394539),
(93536104810955858410235786792510028330089595801729, 2, 28074273505919725076363709216140527, 25583056599573354456669990534271335),
(2854496746541387448346310630246165967362200065, 2, 29348222629051921012361104672161826, 29348222629051921012361104672161826),
(178406307187523889210422164494847570310414354, 2, 29435621366086956704637780317276161, 29435621366086956704637780317276161),
(93536104800066822507773511027129789522146380220546, 2, 29343161736739608249735240531445761, 29348216599795407207342778856507393),
(93536104800066822668765137256114923512227687317634, 2, 29435616254596331953050102549021698, 29435612342371013339392007059112001),
(2854498107673456348655957417360691101377497346, 2, 17199846162534434860809209973527879, 14380432026299624701945613525632276),
(178405966905156968426701206030912672904593428, 2, 29348227426070749368354528784024578, 29348228625309076878358170639532097),
(23945242826029555947226167210897551327992418063614532, 2, 22497359261137552285683383009432839, 20865066758435531847321655086138536),
(1532495540865888858401183478709101592432971076899701316, 2, 9272955301535146574760184036509963, 17262393463344840946100774624316526),
(1532495540865888858401183478709101592430736869272076356, 2, 22392183834258534710929632895620391, 14380439727036414869279525588869684),
(178406312504436189262726286737159700694999080, 2, 28073006938521606054698549095087339, 25583068549869242519691109121666695),
(1532495540865888858358996066733506189432302875338874952, 2, 29435617453861638090979684827366464, 29435617453861638090979684827366464),
(1532495540865888858361592212686893524675807573838929992, 2, 29343153419328797642382332761866305, 29348232233467272258661723622867970),
(178406312504436189262735694576637292583100424, 2, 28176874016798010755003111618751727, 28176883725639839065451902823144939),
(49039857307708443467799413155213764291116899963238419472, 2, 17264535920997447797205638911776007, 20865072549298021992709379289486888),
(49039857307708443467799413155213764291117040666903905296, 2, 9210760035681751172635346296944943, 22449392945379138289216365094686835),
(49039857307708443467633420627559838753867921598313432096, 2, 29338092527016484879756468621150240, 29348233389348050346887652543301664),
(49039857307708443467633259635933609768733931517006447648, 2, 29435611143111725590092072494399522, 29435611143111725590092072494399522),
(23945242826029853694256658059312199348868189898146112, 2, 29338087729997656523763044509287488, 29348219041678990444095057744626752),
(23945242826029513411889737275591240884933293012418880, 2, 29435612342371013339392007059112001, 29435616254596331953050102549021698),
(23945242826029555947226167210897551327851714935128640, 2, 9209492380396939860922787964209483, 22449382034985136962740920677731987),
(2854498107673456348655948009521213509640390912, 2, 9272916930078511810281658574256399, 17262410744771835755159130431819374),
(87112291134198311192204335798728660238466, 3, 29435622565346244453937714881988640, 29435622565346244453937714881988640),
(2787593155018765957237545220377241186353282, 3, 22496291135542122157926919711610950, 3209835780807213771887165156230570),
(2874705435758229345349341491349277519265922, 3, 7028661316796257081610595457967618, 8462020998812196853470670714306885),
(2874705440940384999082343284667800222843010, 3, 19644867585877798773417579215105298, 18875674472715984549116084080888939),
(2874705440950526202675243300265144673779842, 3, 10394002493333808116107185580623556, 1752373549689058180798075222799829),
(2874705440950526203884167966958269241639042, 3, 8462020998812196853470670714306885, 7028661316796257081610595457967618),
(2874705440950526203884169119862181662441602, 3, 5575738421003130543570811631278092, 12272294032958925824239799690805473),
(2874705440950526203884169119879773781377154, 3, 15632131302623636958485436059751734, 288097368285991361301170566507177),
(2874705440950526203884169119879773840097410, 3, 13726797870163150193920137792017904, 3994671071712698078966865884426417),
(2874705440950526203884169119879773848354946, 3, 14542539036154550990761150979154484, 17199688905463819386575127427988079),
(2874705440950526203884169119879773848469634, 3, 17199688905463819386575127427988079, 14542539036154550990761150979154484),
(87112950545759377054634665564635259814146, 3, 29435617453861638090979684827366464, 29435617453861638090979684827366464),
(11417981542312293047596695766362023193659654402, 3, 17258517312937791735127632431929381, 3209834230852454378345420420428842),
(11418068653933610809950884453809622196181614850, 3, 14453800001764059633369567362891022, 18875680626595884780218645734755947),
(11418068654598224806605402350976145451422662914, 3, 8488999914908231613466463995832705, 8462022914164436741920749432088581),
(11418068654598224807843332945528559987031359746, 3, 5621220336686396975437536300602384, 12272309372399559168676611571785217),
(11418068654598224807843341799965715367616135426, 3, 10394156153813474998828523330287300, 1752372958864906221641884787456437),
(11418068654598224807843342390261523527298531586, 3, 7001850916638660951564165601034534, 7028669770995345755617916139749666),
(11418068654598224807843342390261525725784916226, 3, 19689241175194481130209354062537140, 17199696405821346037525741320850895),
(11418068654598224807843342390261525726319689986, 3, 18824969464802850440508748383047827, 9210756869243965305698868870337102),
(11418068654598224807843342390261525726321721602, 3, 12271376529611964011955976277808492, 3994664519794351334790177083692433),
(664938521397876815468258101450834178, 3, 29435616254596331953050102549021698, 29435612342371013339392007059112001),
(766247770432944429179498037080573470825724132402462978, 3, 14543800718500214245220121715940877, 18875684642813441334085713132007011),
(766247770432944429843787516419372980550844506522059010, 3, 5619028742645300311673367110567297, 8462014754923748543748020954731530),
(766247770432944429844112030021271250136106562946138370, 3, 18920060944565153206511631665322021, 3209836798990971952376789584980013),
(766247770432944429844112034973031112129722483189809410, 3, 7001522937783883721575741286517316, 7028648838294807096218386262264112),
(766247770432944429844112034973031407277486925054279938, 3, 8489904979422946664105423127417928, 12272300837682073046755720202225159),
(766247770432944429844112034973031407277623264496124162, 3, 20869743103965550590285319314389702, 1752387365744947981575663785268654),
(766247770432944429844112034973031407277627662005764354, 3, 13632479225596595427107887785748075, 14542532393310932297504529608790289),
(766247770432944429844112034973031407277627662274199810, 3, 17200198232662313750267408390213843, 9210773219203234759177964203883092),
(11418068654598224807843342390261525726321770754, 3, 3211597803355450248772033106363989, 10393983593421136896517728765434404),
(766247770432944429844112034973031407277627662542110978, 3, 290616382752944963183646571899189, 10393990164682826637193492091572790),
(766247770432944429844112034973031407277627662542569730, 3, 10393996009881519314120776195117622, 288093450000528429580002605442389),
(11418068654598224807843342390261525726321786882, 3, 20869900173623537652147420656179542, 288087823901305594390291461756233),
(2874705440950526203884169119879773848485890, 3, 23853780252727498709540563647647891, 9210777125041208028565846548105870),
(766247770432944429844112034973031407277627662542635010, 3, 23903378117887523876942196343788908, 3994671824008529257698940334720389),
(10891694197461774747892396019840637274628, 3, 28176878928621152628971204388167023, 28176878928621152628971204388167023),
(91343852335839888379474219109176270752550291972, 3, 8400170935918827539042024914470576, 14334854270902147995271452124434984),
(91343863222217173857935218191356094448572369412, 3, 10572257393789637172060335648226636, 17103467961376626992019300066410094),
(91343863224875629849350307432253036034770668036, 3, 21348526785031162232287922992751077, 18543888922527995539233752856341619),
(91343863224875629849485707124049874502337759748, 3, 667077224607546865838190900905165, 22646989497910145128363437542873174),
(91343863224875629849505049936587247816829635076, 3, 16315417350801178185212770792257671, 21027299328831432042960586471126599),
(91343863224875629849505049937163708019377244676, 3, 22489748551151925867450414080349416, 19556222455941232950579745256786187),
(91343863224875629849505049937163708568864623108, 3, 17092137947664406441083424482217492, 4178261178996582222161764986209452),
(91343863224875629849505049937163708569124669956, 3, 13515100794124297342334928849393668, 2727322542745319306846940967807393),
(91343863224875629849505049937163708569132993028, 3, 6938366846934127421898837092577749, 9096798365544897099252359891565202),
(170307336962418377419321864563575525892, 3, 28176874016798010755003111618751727, 28176883725639839065451902823144939),
(2923003274661971989909318811120200600159556506116, 3, 15805084404376146468396648975515080, 17103473957638350332344964365827539),
(2923003274831947019870314928367774927992905568772, 3, 8400132516402821125517778754128560, 14334833883586526891119433930166545),
(2923003274832113173367312162773317143325642363396, 3, 21191376491617709413056782125773284, 18543873332211614887348556032847459),
(2923003274832113173369787891736160452046793773572, 3, 11082554396579779671078121121523883, 21027278941514699199279191739872498),
(2923003274832113173369788042842664531838585836036, 3, 1960234341556363710541750942793929, 22646990697150572685101571197377218),
(2923003274832113173369788042851887903325684797956, 3, 23945169891701930340898987006645612, 19556232049982392662669202497620328),
(2923003274832113173369788042851887903875373502980, 3, 18543910344146611506866744185247781, 2727334535308159728503577234712621),
(2923003274832113173369788042851887903875407057412, 3, 11854369076664506899218144029265428, 4178275570058390965520256040519045),
(2923003274832113173369788042851887903875440579076, 3, 493405805559764281843683233929811, 10918275986432053943492501922157110),
(2923003274832113173369788042851887903875440607748, 3, 5476608491283951067380721975402837, 9096787572272596352086472047245908),
(91343863224875629849505049937163708569133056516, 3, 1628116463367787736042080456743475, 10918278384948906870920870621385425),
(5449834783985825021951563868868920282116, 3, 28176883725639839065451902823144939, 28176874016798010755003111618751727),
(1393801891821414755952519962190483223022596, 3, 10572298095866348562465065404640560, 17103471616484798965555277914590702),
(1399241092780166631704442340681150393027588, 3, 6938411381018923451223023618963116, 14334839512085364721679006760617608),
(1399246409690882120767705726507894811200516, 3, 16319751902165580977099087714263398, 18543892738120917005374846137470323),
(1399246409692149752025120842075324719107076, 3, 509893501939251231818836928334001, 22646998894579348164075282007328982),
(1399246409692149771367929344223373087017988, 3, 17261995818097427916364868184855784, 19556224858187882355139298469487179),
(1399246409692149771367933955909254075452420, 3, 21344188558574694143324695402268807, 21027276218007473356213313508493735),
(1399246409692149771367933955909391380188164, 3, 19562636894034368393559101746461014, 341290788741386570939500716315946),
(1399246409692149771367933955909391506017284, 3, 8400126443961077736014584550638165, 9096781525677636808583492375466450),
(1399246409692149771367933955909391514340356, 3, 12380394897060280564747896175122436, 2727318897384102470522160191976769),
(1399246409692149771367933955909391514403844, 3, 18390451590083662028511591479716480, 8236563860612042067144168259889312),
(1399246409692149771367933955909391514404868, 3, 22330030570351257194821318873927060, 4178270093833747778087999766861356),
(91343863224875629849505049937163708569133058052, 3, 14329740549173208619401809300441398, 341278233378702843279554442110634),
(2923003274832113173369788042851887903875440611332, 3, 22329997385404623897655118064334465, 8236579204390163398181919444603914),
(174224592632708004841626593849608923385896, 3, 29435612342371013339392007059112001, 29435616254596331953050102549021698),
(182687704666383633962972152468330222000590688296, 3, 9307098950718265814263312668507530, 18875689021400199491613752110353779),
(182687878890934728296031306405615105080598073384, 3, 12223374626089553199497374062991364, 3209828234575641615757870574744897),
(182687878890955497483388074463673890798733758504, 3, 8534635336474092994746203652667648, 8462030109676954591180874936756384),
(182687878890955497483465407937197364108753244200, 3, 15632123096428697709294118859482821, 1752392146939541575435889814977197),
(182687878890955497483465445679235738918495850536, 3, 7080128957804210555948269678596144, 12272306973906372130317344979491888),
(182687878890955497483465445716129191881542864936, 3, 5541516226067716232964024313447846, 7028656579195194985768421507088457),
(182687878890955497483465445716129227063767470120, 3, 13632829974560952918185259915989171, 9210754470722264708254700846535122),
(182687878890955497483465445716129227065914429480, 3, 19643610550640514435165856816771380, 17199685612546143317642703426342382),
(174224571864159270372408523480560982036520, 3, 29435611143111725590092072494399522, 29435611143111725590092072494399522),
(2993155353253689176481785314482108348730845505785896, 3, 9352733134386475105172109863726601, 18875699033865404641587368763599987),
(2993155353427913748344671982475242033035162478448680, 3, 7079367340757274843529235648432384, 8462006360162982914670763517941056),
(2993155353427913748345300856015199006214811233554472, 3, 13682287121960822783712344385640452, 3209830802709422632477482084084129),
(2993155353427913748345305807756466681804432249196584, 3, 5541352855610347819669236173244965, 7028659631578862803662047998511625),
(2993155353427913748345305807775356145484111016366120, 3, 8535386895106213095972147796742220, 12272310431733150036054756076750064),
(2993155353427913748345305807775356147665542085873704, 3, 20869896764445217473006657064053446, 1752377771729666612812686116967885),
(2993155353427913748345305807775356147735910293180456, 3, 1749840636419337031157604455463349, 10393997360198142804420596729320145),
(2993155353427913748345305807775356147735910796496936, 3, 12171387444737665481235593125613779, 9210763625153187652059542618192530),
(182687878890955497483465445716129227065914822696, 3, 3210331347325051989283962034014773, 10393984792670654618161073049000081),
(2993155353427913748345305807775356147735910829527080, 3, 18824814498811869161801824775779943, 14542531194064527785213806317589032),
(182687878890955497483465445716129227065914949672, 3, 17301255692473971410601062764860648, 3994656124995878218886349861754412),
(2993155353427913748345305807775356147735910830047272, 3, 15631764880881420007782760791545430, 288075461194673179068707219482282),
(2636792476637236103195450486556936, 3, 28176875101246824678186004135394539, 28176875101246824678186004135394539),
(6129982163463555433433428752648606556763886691056355592, 3, 15963620083471219947256936570831204, 18543883289481853195255600231173475),
(6129982163463555433435984336258666667237304044718393608, 3, 6938374156105946688206250873240236, 14334849369609276060099716299530897),
(6129982163463555433436024821849711456313814345677015304, 3, 21037950879099326751738844025105992, 17103460772161462982365157982878195),
(6129982163463555433436024901077873965966465920793577736, 3, 18916557139082259166216072625542640, 19556230997877922581506238912540232),
(6129982163463555433436024901077873970506094345183037704, 3, 10919027469302602115696235184006351, 21027284909786884197152949200494002),
(6129982163463555433436024901077873970578150839709337864, 3, 3094940085236620951258916974723242, 22646984229705837021744106718124226),
(6129982163463555433436024901077873970578151937073481992, 3, 13152606655857496294748751555939732, 4178279375904357310810906074362405),
(6129982163463555433436024901077873970578151939086747912, 3, 17092070056870622577700960926484098, 8236564826195755673385796029022378),
(6129982163463555433436024901077873970578151939204188424, 3, 656931533588404207253265585706451, 10918288727251337313409594753860758),
(340283015967958972037668697026018181384, 3, 28176879898265511114666702570372455, 28176879898265511114666702570372455),
(23384026197294447340305977832034822404089170657544, 3, 10934845200605638692068101292343525, 18543891684266383432211645467937899),
(23384026197634729058189808978644743445208897716488, 3, 5476614601206042600387249577732776, 14334834978558256021633241528312372),
(23384026197634729707217012775183913969321745875208, 3, 21037991581176038142143573781519916, 17103481159485395958091422572362351),
(23384026197634729707226906624091640094487541219592, 3, 13688804406027761215130526730049008, 19556228599366812638845750253858066),
(23384026197634729707226916295498196448570985447688, 3, 15947798677076118073808159794017487, 21027292105324489558399184210763341),
(23384026197634729707226916295498197010421427241224, 3, 2937756362568325317239563002152078, 22646980631927541572807443246241862),
(23384026197634729707226916295498197011520804651272, 3, 1955169157365107989134226573529427, 10918289926512203410744105096234692),
(23384026197634729707226916295498197011520922091784, 3, 11854296387645176995499693418400386, 8236562427679158766344883429343557),
(23384026197634729707226916295498197011520936771848, 3, 18390499278544347048486645947649300, 4178263785604345714750963097874609),
(23384026197634729707226916295498197011520938836232, 3, 14339872161073096545863722213975638, 341276804924084971198620489951913),
(6129982163463555433436024901077873970578151939220963592, 3, 9106975816211936771706429767956022, 341282801189895018043957472340277),
(6129982163463555433436024901077873970578151939220965384, 3, 23776613415655736190043802783373382, 2727338516108192686152696940004685),
(182687878890955497483465445716129227065914953736, 3, 23853624082651081996534838738765415, 14542554629258086104060074255632008),
(2993155353427913748345305807775356147735910830051336, 3, 14451279024986658002947137900855636, 17199704125338468925683878499499630),
(23384026197634729707226916295498197011520938868744, 3, 6938408945015637188711686790033845, 9096793792236886984248819295242894),
(680585513170516472528314199180715377696, 3, 29435621366086956704637780317276161, 29435621366086956704637780317276161),
(1427247692726739209697831571014479453561701408, 3, 5573393321079438930393627453732354, 8462009006260285036391456080920746),
(1427248373270703864140619187249572331781243936, 3, 23955203631413391742141890034260038, 3209838179318489050539496513602893),
(1427248373291462910369956671928482343472481312, 3, 19690501769546008064326376410324369, 18875690063027184445074698144337251),
(1427248373291473051574154034853887002510771232, 3, 8461857628354828440175882574104004, 7028662516030707178393462961742928),
(1427248373291473051574758495457851307884430368, 3, 15631776161350327879819723785194181, 1752371151193971525927599790536366),
(1427248373291473051574758497763694282738385952, 3, 7030996358305133083594689749424168, 12272290435187547321273505181548583),
(1427248373291473051574758497763694317031015456, 3, 18873498955025516478297109856736752, 3994668673210837800543880831644197),
(1427248373291473051574758497763694317089735712, 3, 10394159413088646865663321321378230, 288081777983987086436071075522869),
(1427248373291473051574758497763694317097993248, 3, 12170879321624606551842113465002607, 14542546231682697432716357926298257),
(1427248373291473051574758497763694317098107936, 3, 9350207510500694558542432063238740, 17199682909191110119910649984498163),
(182687878890955497483465445716129227065914953760, 3, 20869736770416410100604875529918934, 288092620898065610463075819377962),
(2993155353427913748345305807775356147735910830051360, 3, 22447956777336337694978034829579496, 3994652635925953452844942803682476),
(1427248373291473051574758497763694317098123296, 3, 22392337722904211272590896857272499, 9210769929530322210196657897032148),
(1361140014536757424137899171376667857536, 3, 28176884810088652988634795339787751, 28176884810088652988634795339787751),
(22300745209077476145106002673390011100992128, 3, 5476653020722049013911495738074792, 14334835914303726956487971923215636),
(22302106328160566181890200914758745515397760, 3, 15805164570589528845807260454231472, 17103472815751798707531182930808271),
(22302106338382900622130642808428160163549824, 3, 11091995494019091511299242159321318, 18543877147816181065753686593179243),
(22302106338545159889288449614902704776188544, 3, 12233383065477756741681953803752812, 19556229655211393403227693349478770),
(22302106338545159898959846948447701319062144, 3, 1644599245619508472536002960263314, 22646974909482631779811588870507206),
(22302106338545159898959856171819729583903360, 3, 21180661631297516587942809464751275, 21027290609053541169194751362353389),
(22302106338545159898959856171819738106729088, 3, 8400167300665813543229801907208757, 9096803112252710385538323666489934),
(22302106338545159898959856171819738157060736, 3, 19567702700588774672122222514547158, 341295585757676518243157646202185),
(22302106338545159898959856171819738173805184, 3, 13152524261549660708557434341866113, 8236571056114515025317376348825605),
(22302106338545159898959856171819738173833856, 3, 17613097968569405247924954773248037, 2727336886208669511121862455276586),
(22302106338545159898959856171819738173837440, 3, 3089879815173131443332623796343091, 10918282752942125735095147042232868),
(2874705440950526203884169119879773848486016, 3, 1752373549689058180798075222799829, 10394002493333808116107185580623556),
(6129982163463555433436024901077873970578151939220965632, 3, 5476649347988686874595939331973429, 9096799788494132201577279394466260),
(11418068654598224807843342390261525726321787136, 3, 22392024178679093121269064418019947, 14542530644177303764341287833486612),
(23384026197634729707226916295498197011520938868992, 3, 22641907518591719412456770109102150, 2727331320583956337722607574517162),
(766247770432944429844112034973031407277627662542635264, 3, 9304576885946727863498934817472980, 17199695730554999411529283588636115),
(91343863224875629849505049937163708569133058560, 3, 23628225259309107610712858987800192, 8236587599170133943022101522191680),
(22302106338545159898959856171819738173837824, 3, 23628268149544246590351926400601364, 4178283285634777253429990057645457),
(2923003274832113173369788042851887903875440611840, 3, 9101910009657530493143308999869878, 341289026660802837428548354385237),
(1399246409692149771367933955909391514405888, 3, 2926354087144491517923041444566451, 10918297143984075532562160760969361),
(1427248373291473051574758497763694317098124288, 3, 291882838783343222671717644248405, 10393996497068009670523425226441878),
(24519928653854221733740042805478115473592931776139903106, 4, 29435622565346244453937714881988640, 29435622565346244453937714881988640),
(11692013101369482280998224318939726108992825540866, 4, 29435617453861638090979684827366464, 29435617453861638090979684827366464),
(5708990941006561362046685424829755009104089668, 4, 15963551941111284314355490511728134, 23623205738530669952455474218835475),
(356811968370241827106453676723062308645962308, 4, 10934821584150103213576181213765126, 23623209336281308930542137714712176),
(1461501637341536742170041535711228818608944713768, 4, 29435612342371013339392007059112001, 29435616254596331953050102549021698),
(5986310706529156424445866961786554806279156271681608, 4, 29435611143111725590092072494399522, 29435611143111725590092072494399522),
(3064991081731777716719295352560449282092720964050618632, 4, 21191342862961424577914983371029893, 23623201663018945174560490337386739),
(47890485652059367106065592355498848342877815321952520, 4, 21348570996727297807619091812760836, 23623196866005392584557393455923815),
(95780971304118734212211660712840320317170671681668128, 4, 29435621366086956704637780317276161, 29435621366086956704637780317276161),
(196159429230833773870201050992739463193299388546958295360, 4, 29435616254596331953050102549021698, 29435612342371013339392007059112001),
(98079714615416886934944756591232657820454067258248958080, 4, 16319840639766116706839782514797828, 23623210037315194001090024051101191),
(187072209583800091402094131946186470624557625576448, 4, 11092049717915976443280289655496069, 23623188450747651552422613151436016)
],
[
(348789426134526744295041246454318289162273, 0, 10389118934549020200635164477443745, 10436670311596903391352219239058453),
(93536104789518069172521587002387761702167323381793, 0, 3904924102788647136579794463936162, 10436667950529393407271164747382901),
(22300767130792553592657065920682403835174930, 0, 9092313607246690729236359993708193, 10436670648887028360996284317305877),
(5708990792756101454684265225446014587860181010, 0, 5201729430090976607978598947671714, 10436668137912573782434640913039477),
(44236707720004410005006096982651852833924, 0, 5201887731637044987617035225747105, 10436670311596903382690343615532053),
(374144419157391711814267603857062600263304252769412, 0, 9092155305700622349597923715632802, 10436667950529393396291658261725301),
(2787636017419191956304423796147607805659208, 0, 3905082404334715516218230742011553, 10436670648887028352342929900768277),
(22835963126162960960996187970203988744741357640, 0, 10388960633002951820996728199368354, 10436668137912573771463655634370677),
(340323945860625987167253148906832269345, 1, 21013460333570261943074745260608676, 24795819359124151234812708007265428),
(21932264465752322394402647387990466578, 1, 22311534548203967662382968664133795, 24795819771368034426228079734047892),
(680730907623759796178548437635912172676, 1, 17078671598520906165338905690935491, 24795820538052946474857555996709428),
(42867613005268414579995183712370559048, 1, 15780597383887200446030682287410372, 24795820350669051288363353891738164),
(784637716923335095480802905897981157924994876900915576865, 2, 23917004387445691944634798773124321, 5617779575041796008026326984837132),
(784637716923335095479473698184605846884350862705484136481, 2, 1648448907591309567880523941218479, 23634644161530179710815764365970122),
(191561942608236277435976878477111081504785048862232833, 2, 18846519480820899377422748302290050, 5617762291310074126200241856283212),
(191561942608236787859527259885401294743537771811475713, 2, 18564128291408139783744982997010571, 13168958999128133339314162316609836),
(12554203470773361527671578927545048618073072418925454581778, 2, 23876439569448495015022284108971265, 5617779874854898904519232647776268),
(12554203470773361527671911153414356432435768470506219528210, 2, 1607923662532932416085602815248559, 23634643974146749151663420321794762),
(196159429230833773872526875467118892258900187377216012420, 2, 23917162693864066270933369932102753, 5617779575041796016895494712248332),
(196159429230833773869868460040368270177616099636027080836, 2, 23796866292411150413421768097367151, 13168976404545607240536235091993676),
(766247770432944514249765402266171044045423624260699652, 2, 18846361174402525051124177143311618, 5617762291310074130405801102312012),
(766247770432944769461540592970245315167556941057115652, 2, 2906156483398437058049514565567691, 23634641809416017856468659586193482),
(3138550867693340381917894873863129380151442064917810677832, 2, 23876597875866869341320855267949697, 5617779874854898913402247336544268),
(3138550867693340381918559325601745008876836279141665900616, 2, 23796826715806556831847125307622543, 13168976554452122948214979938493516),
(11692013101369482930034093724069646446043832803856, 2, 18887084298818096307035262966443106, 5617762815983593914404444511961676),
(11692013098689759290531705704368278778819845841424, 2, 18564167868012733365319625786755179, 13168959298941593641477756713732396),
(46768052395950025446350097919304096775819499964736, 2, 18886925992399721980736691807464674, 5617762815983593918623850719347276),
(46768052394610163626598903777227151421857440500032, 2, 2946681728456814209844435691537611, 23634641734462795743212972404922442),
(11417981542976907045643886246485049063916994593, 4, 182823518686046119490242636721730, 13688251209425863828369544935178678),
(1361132063911411888249098530308436822273, 4, 1810727479350508698116515663362421, 10410477158805519790430332024754897),
(11417982222215009038773086563680938942418424065, 4, 2732470014673850074191627362240138, 22636839852256350821380036983707718),
(191561942608237468424261141376409478633928631374610689, 4, 29338081474369931438230321788127264, 29334278056452968631302282895919136),
(191561942608236277435976879716250601894824214108602625, 4, 28080619808740632821829149027118560, 25582626576225466140086111868171808),
(1329227997177598493192681381278287873, 4, 3271218190256223656242873241913845, 10410464948477491716154958004082833),
(784637716923335095480802905937595239184421631906856075265, 4, 28076813185246849848068099227860320, 25582623051039238619537423603320224),
(784637716923335095479473840160854102426401144596840087553, 4, 29334274657825979571725211544192064, 29334274503272221890538548245169216),
(187072209578355573611203850253622007492063732449298, 4, 143567202100268578478102871846466, 13688251659146447427855463503004086),
(87112618238759502360612323110504542265346, 4, 1601562275869787918190359070509701, 22636838229123870216254461495020230),
(91343852335839888379648304435848251042617639044, 4, 344929295937206957382152936926786, 13688251209425863834434410930340278),
(91343852673464448345776384611497511307123377668, 4, 2894724339743058625815764516603526, 22636839852256350836201542670440518),
(2722259584424422367438918158999391068676, 4, 1810732426279684779043317807888757, 10410477158805519797864019971609297),
(766247770432947151438108900890205158899275768770609668, 4, 29333005920364694856852713796831264, 29334278056452968635343911986530336),
(766247770432944514249765402577998347646774537127215620, 4, 28075549211024311922804941225504224, 25582626576225466149929755206104608),
(2658455991918002392232938460961333252, 4, 3271223137185399737169675386440181, 10410464948477491701774356059609233),
(196159429230833773869868500607353872549706364111114747908, 4, 29339350211831216153102819535488064, 29334274503272221905040130713060416),
(196159429230833773872526875625575217288509181117105455108, 4, 28081883782963170747092307029474656, 25582623051039238628236991823889824),
(1496577676626844588402833183843519941191402583523400, 4, 305672979351429416370013172051522, 13688251659146447433906482536808886),
(21778736096939192059707804980949941258248, 4, 1439307950800579366566221916146313, 22636838229123870210158671764818630),
(11692013098732295235433930329163877543097711747600, 4, 29339349123799011662986373738530848, 29334278356266250230639054134970400),
(11692013101369482930034171359793071567016134992400, 4, 28081888697241941967173551024942560, 25582627063422428482520423789245984),
(85071889962907992452923192600112415248, 4, 1851252684437595384473057426061685, 10410476933945388823247916906255057),
(187072209578398108826095234638497320750006425109008, 4, 2772996458986640283664604937291402, 22636839702349799373148496294434886),
(12554203470773361527671579576582155937278484728769916461072, 4, 28075544296745540702723697230036320, 25582623200945575624380824094918048),
(12554203470773361527674237302406941349587122464796839010320, 4, 29333007008396899346969159593788480, 29334274840562239638479489418789952),
(81132191668298963091673642975248, 4, 3311743395343310342599415004613109, 10410465023430678088867435714664593),
(5575186299652938214331574953048304630399008, 4, 1642088720182578127663336645560965, 22636838491460630110373072691366598),
(46768052394759034890496938746079077306811533003072, 4, 29334273569793775081608765747234848, 29334278356266250234679618074708000),
(46768052395950025446350117715469004651373483034944, 4, 28076818099525621068149343223328224, 25582627063422428492363001976305184),
(1496577676626865855888545442645623242838489639977280, 4, 2935250784055848835288742091654790, 22636839702349799387964676226799686),
(170141508018638180341383884722136973632, 4, 1851257631366771465399859570588021, 10410476933945388830668823042626257),
(3138550867693340381919223939599772866505085021156553033792, 4, 29338082562402135928346767585084480, 29334274840562239652980006735807552),
(3138550867693340381917897470011558648672060834125937936448, 4, 28080614894461861601747905031650656, 25582623200945575633079327164614048),
(162259915143226720543982462468160, 4, 3311748342272486423526217149139445, 10410465023430678074474051959707793),
(1393796574948728842926899443523751936278656, 4, 1479834395113369576039199491197577, 22636838491460630104282608715532998),
(23139203546851473096553279364437234714880, 4, 177752915114027783273687870160321, 13688256112673196343620426282906646),
(5575356441140674422364789847383524119712000, 4, 300602375779411080153458405490113, 13688256300057127284384334121055254),
(1393881646798126851996141535226179053176320, 4, 138496598528250242261548105285057, 13688256300057127270698313625285654),
(89834545516184668749591847876758212731392, 4, 339858692365188621165598170365377, 13688256112673196357320293740033046)
]] k
end Rook

end

section
-- Iso24

namespace Rook
open Finset
namespace Iso
set_option linter.style.longLine false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

def perm (c : ℕ) (x : Y) : Y := ⟨(c >>> (5*x.val)) % 32 % 23, by omega⟩

def place (c : ℕ) (w : List Y) : ℕ := w.foldr (fun x t => 2^(perm c x).val ||| t) 0

def target (k : Fin 3) (s : ℕ) : List ℕ :=
  gridMs24 k ++ (((cand24 k).zipIdx.filter fun t => s.testBit t.2).map Prod.fst)

def valid (k : Fin 3) (p : ℕ × Fin 5 × ℕ × ℕ) : Bool :=
  let (s,j,c,d) := p
  (List.finRange 23).all (fun x => perm c (perm d x) == x) &&
    (source24 j).all fun w => (target k s).contains (place c w)

lemma src (j : Fin 5) : model24 j = ((source24 j).map List.toFinset).toFinset := by
  fin_cases j <;> decide +kernel

lemma grid (k : Fin 3) : ((gridMs24 k).map unmask).toFinset = grid24 k := by
  fin_cases k <;> decide +kernel

lemma cert (k : Fin 3) : (certs24 k).map Prod.fst = sols24 k := by
  fin_cases k <;> decide +kernel

lemma bits (s : Finset ℕ) (i : ℕ) : (∑ j ∈ s, 2^j : ℕ).testBit i = true ↔ i ∈ s := by
  suffices ∀ n (w : Finset ℕ), (∀ j ∈ w, j < n) → (∑ j ∈ w, 2^j : ℕ) < 2^n ∧
      ((∑ j ∈ w, 2^j : ℕ).testBit i = true ↔ i ∈ w) from
    (this (s.sup id + 1) s (fun j h => Nat.lt_succ_of_le (le_sup (f := id) h))).2
  intro n
  induction n with
  | zero =>
    intro w hw
    have : w = ∅ := eq_empty_of_forall_notMem fun x h => Nat.not_lt_zero _ (hw x h)
    simp [this]
  | succ n ih =>
    intro w hw
    by_cases hn : n ∈ w
    · obtain ⟨lt,b⟩ := ih (w.erase n) (by
        intro j hj
        obtain ⟨ne,e⟩ := mem_erase.mp hj
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (hw j e)) ne)
      rw [← add_sum_erase _ _ hn]
      constructor
      · rw [pow_succ]; omega
      · rw [show 2^n + (∑ j ∈ w.erase n, 2^j : ℕ) = 2^n ||| (∑ j ∈ w.erase n, 2^j : ℕ) by
              simpa using Nat.two_pow_add_eq_or_of_lt lt 1]
        simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, b, mem_erase]
        grind
    · obtain ⟨lt,b⟩ := ih w (fun j hj => lt_of_le_of_ne (Nat.le_of_lt_succ (hw j hj)) (by grind))
      exact ⟨lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),b⟩

lemma placed (c : ℕ) (w : List Y) (y : Y) :
    y ∈ unmask (place c w) ↔ ∃ x ∈ w, perm c x = y := by
  induction w with
  | nil => simp [unmask, place]
  | cons x w ih =>
    rw [show place c (x::w) = 2^(perm c x).val ||| place c w from rfl]
    simp only [unmask, mem_filter, mem_univ, true_and, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj, List.mem_cons] at ih ⊢
    grind

lemma mem {L : Code} (k : Fin 3) (h : grid24 k ⊆ L) (s : Finset ℕ)
    (eq : L \ grid24 k = s.image (fun i => unmask ((cand24 k)[i]?.getD 0)))
    (a : ℕ) (ha : a ∈ target k (∑ j ∈ s, 2^j)) : unmask a ∈ L := by
  rcases List.mem_append.mp ha with hg|hg
  · apply h
    rw [← grid k]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,hg,rfl⟩)
  obtain ⟨⟨b,i⟩,ht,rfl⟩ := List.mem_map.mp hg
  obtain ⟨hi,hb⟩ := List.mem_filter.mp ht
  have e : (cand24 k)[i]? = some b := List.mem_zipIdx_iff_getElem?.mp hi
  apply (sdiff_subset : L \ grid24 k ⊆ L)
  rw [eq]
  exact mem_image.mpr ⟨i,(bits s i).mp hb,by simp [e]⟩

lemma checked (k : Fin 3) : (certs24 k).all (valid k) = true := by
  fin_cases k <;> decide +kernel

end Iso

/-- Each completed clique has one of five forms, up to permutation of the 23 points.
`certs24` gives the model index and two point permutations packed in 5-bit fields. -/
theorem iso24 {L : Code} (_p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L) (s : Finset ℕ)
    (_hs : s.card = 12) (eq : L \ grid24 k = s.image (fun i => unmask ((cand24 k)[i]?.getD 0)))
    (hm : (∑ i ∈ s, 2^i) ∈ sols24 k) : ∃ j : Fin 5, Rel24 L (model24 j) := by
  rw [← Iso.cert k] at hm
  obtain ⟨⟨a,j,c,d⟩,hm,ha⟩ := List.mem_map.mp hm
  change a = _ at ha
  subst a
  have hv := List.all_eq_true.mp (Iso.checked k) _ hm
  unfold Iso.valid at hv
  obtain ⟨hp,ht⟩ := Bool.and_eq_true _ _ |>.mp hv
  have bij : Function.Bijective (Iso.perm c) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
    exact fun y => ⟨Iso.perm d y, eq_of_beq (List.all_eq_true.mp hp y (List.mem_finRange y))⟩
  let e : Equiv.Perm Y := Equiv.ofBijective (Iso.perm c) bij
  refine ⟨j,e,?_⟩
  intro A hA
  rw [Iso.src j, List.mem_toFinset] at hA
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hA
  have hw' := List.all_eq_true.mp ht w hw
  rw [show w.toFinset.map e.toEmbedding = unmask (Iso.place c w) by
    ext y
    simp only [Iso.placed, mem_map, List.mem_toFinset]
    rfl]
  exact Iso.mem k h s eq _ (List.contains_iff_mem.mp hw')

#print axioms iso24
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
-- LP24


namespace Rook
open Finset SmallLeave

def bits24 (t : ℕ) : Word := univ.filter (fun x => t.testBit x.val)
def lpCap24 (L : Code) (t : ℕ) :=
  let T := bits24 t
  if T.card = 1 then 22 - deg L T else
  if T.card = 2 then 5 - deg L T else
  if T.card = 3 then 1 else 66

theorem lpSound24 {L C : Code} {arcs : List ℕ} (h : Arc24 L C)
    (ha : ∀ w ∈ C, mask w ∈ arcs) (scale : ℕ) (coeff : List (ℕ × ℕ))
    (chk : lpCheck arcs (lpCap24 L) 65 scale coeff = true) : False := by
  have hcap : ∀ t : ℕ, (C.filter fun w => t &&& mask w = t).card ≤ lpCap24 L t := by
    intro t
    have le : (C.filter fun w => t &&& mask w = t).card ≤ deg C (bits24 t) := by
      apply card_le_card
      intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hw,?_⟩
      intro x hx
      have b : t.testBit x.val = true := (mem_filter.mp hx).2
      rw [← he,Nat.testBit_and] at b
      exact (bit_mask _ _).mp (Bool.and_eq_true _ _ |>.mp b).2
    refine le.trans ?_
    unfold lpCap24
    generalize bits24 t = T
    dsimp only
    split
    · next hc => obtain ⟨x,rfl⟩ := card_eq_one.mp hc; have := h.one x; omega
    split
    · next hc => obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc; have := h.two x y hxy; omega
    split
    · exact h.three T (by assumption)
    · exact (card_filter_le ..).trans_eq h.card
  have := lpSound ha hcap chk
  rw [h.card] at this
  omega
#print axioms lpSound24
end Rook

end

section
-- DualSplit24

namespace Rook

/-- A decision tree for evaluating dual covers. `node t w l r` counts weight `w`
for mask `t`, skips subtree `l` when `t` is absent, and always visits `r`.
Skipping arbitrary terms is sound because weights are nonnegative. -/
inductive Cover24 where
  | leaf (cs : List (ℕ × ℕ))
  | node (t w : ℕ) (l r : Cover24)

namespace Cover24

def coeff : Cover24 → List (ℕ × ℕ)
  | leaf cs => cs
  | node t w l r => (t,w) :: (coeff l ++ coeff r)

def score (a : ℕ) : Cover24 → ℕ
  | leaf cs => lpScore a cs
  | node t w l r => (if t &&& a == t then w + score a l else 0) + score a r

private theorem score_append (a : ℕ) (l r : List (ℕ × ℕ)) :
    lpScore a (l ++ r) = lpScore a l + lpScore a r := by
  induction l with
  | nil => simp [lpScore]
  | cons x l ih => cases x; simp [lpScore, ih, Nat.add_assoc]

theorem lower (a : ℕ) (d : Cover24) : d.score a ≤ lpScore a d.coeff := by
  induction d with
  | leaf cs => exact Nat.le_refl _
  | node t w l r hl hr =>
    simp only [score, coeff, lpScore, score_append]
    split <;> omega

theorem sound {L C : Code} {arcs : List ℕ} (h : Arc24 L C)
    (ha : ∀ w ∈ C, mask w ∈ arcs) (scale : ℕ) (d : Cover24)
    (cost : lpCost (lpCap24 L) d.coeff < scale * (65 + 1))
    (ok : arcs.all (fun a => decide (scale ≤ d.score a)) = true) : False := by
  apply lpSound24 h ha scale d.coeff
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true cost, ?_⟩
  simp only [List.all_eq_true, decide_eq_true_eq] at ok ⊢
  exact fun a ha => (ok a ha).trans (lower a d)

end Cover24
-- Split kernel computations to bound peak memory.
theorem splitDual24 (ls : List ℕ) (n : ℕ) (f : ℕ → Bool)
    (h : ((ls.drop n).take 100).all f = true)
    (t : (ls.drop (n + 100)).all f = true) : (ls.drop n).all f = true := by
  rw [← List.take_append_drop 100 (ls.drop n), List.all_append, h, List.drop_drop, t]
  rfl

end Rook

end

section
-- Arc86

namespace Rook
open Finset SmallLeave
structure Arc86 (L C : Code) : Prop where
  card : #C = 64
  size : ∀ A ∈ C, #A = 6
  arc : ∀ A ∈ C, ∀ B ∈ L, #(A ∩ B) ≤ 2
  one : ∀ x, deg L {x} + deg C {x} ≤ 22
  two : ∀ x y, x ≠ y → deg L {x,y} + deg C {x,y} ≤ 5
  three : ∀ T : Word, T.card = 3 → deg C T ≤ 1
end Rook

end

section
-- Cut86


namespace Rook
open Finset SmallLeave

def clash86 (x y : ℕ) : Bool :=
  let z := x &&& y
  let t := z &&& (z-1)
  t &&& (t-1) != 0

def cutAll86 : List ℕ → Bool
  | [] => true
  | x::xs => xs.all (clash86 x) && cutAll86 xs

lemma clash_sound86 (a b : Word) (h : clash86 (mask a) (mask b)) : 3 ≤ #(a ∩ b) := by
  let z := mask a &&& mask b
  let t := z &&& (z-1)
  let u := t &&& (t-1)
  have hu : u ≠ 0 := bne_iff_ne.mp h
  have f : u ≤ t-1 := Nat.and_le_right
  have g : t ≤ z-1 := Nat.and_le_right
  have aux (x : ℕ) (hx : x ≠ 0) (s : Word) (e : x = mask s) :
      ∃ s' : Word, x &&& (x-1) = mask s' ∧ #s' < #s := by
    let s' := bits24 (x &&& (x-1))
    have sub : s' ⊆ s := by
      intro i hi
      apply (bit_mask _ _).mp
      rw [← e]
      have p : (x &&& (x-1)).testBit i.val = true := (mem_filter.mp hi).2
      rw [Nat.testBit_and] at p
      exact (Bool.and_eq_true _ _ |>.mp p).1
    have eq : x &&& (x-1) = mask s' := by
      apply Nat.eq_of_testBit_eq; intro i
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hp
        have p := hp
        rw [Nat.testBit_and,e] at p
        obtain ⟨j,hj,rfl⟩ := (mask_iff _ _).mp (Bool.and_eq_true _ _ |>.mp p).1
        exact (bit_mask _ _).mpr (mem_filter.mpr ⟨mem_univ _,hp⟩)
      · intro hp
        obtain ⟨j,hj,rfl⟩ := (mask_iff _ _).mp hp
        exact (mem_filter.mp hj).2
    refine ⟨s',eq,card_lt_card ⟨sub,fun rev => ?_⟩⟩
    rw [Subset.antisymm sub rev,← e] at eq
    have : x &&& (x-1) ≤ x-1 := Nat.and_le_right
    omega
  have ez : z = mask (a ∩ b) := by
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    simp only [z,Nat.testBit_and,Bool.and_eq_true,mask_iff,mem_inter]
    grind [Fin.ext]
  obtain ⟨s,p,q⟩ := aux z (by omega) _ ez
  obtain ⟨v,r,m⟩ := aux t (by omega) s p
  obtain ⟨_,_,l⟩ := aux u hu v r
  omega

def cutStep86 (p : List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x::xs => p (xs.filter fun y => !clash86 x y) && cutStep86 p xs

def cutOK86 : ℕ → List ℕ → Bool
  | 0 => List.isEmpty
  | 1 => cutAll86
  | k+2 => cutStep86 (cutOK86 (k+1))

theorem cut86 {L C : Code} (h : Arc86 L C) (k : ℕ) (q : List ℕ) (hq : cutOK86 k q = true) :
    (C.filter fun w => q.contains (mask w)).card ≤ k := by
  have aux (a b : Word) (ha : a ∈ C) (hb : b ∈ C) (hc : clash86 (mask a) (mask b)) : a = b := by
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (clash_sound86 _ _ hc)
    have le := h.three s hc
    exact card_le_one.mp le a (mem_filter.mpr ⟨ha,hs.trans inter_subset_left⟩) b (mem_filter.mpr ⟨hb,hs.trans inter_subset_right⟩)
  induction k generalizing q with
  | zero =>
    cases q <;> simp_all [cutOK86]
  | succ k prev =>
    induction q with
    | nil => simp
    | cons x xs ih =>
      have hh : (∀ u ∈ xs, clash86 x u = true) ∨ cutOK86 k (xs.filter fun y => !clash86 x y) = true := by
        cases k with
        | zero => exact Or.inl (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hq).1)
        | succ k => exact Or.inr (Bool.and_eq_true _ _ |>.mp hq).1
      have ht : cutOK86 (k+1) xs := by
        cases k <;> exact (Bool.and_eq_true _ _ |>.mp hq).2
      by_cases hx : ∃ w ∈ C, mask w = x
      · obtain ⟨a,ha,rfl⟩ := hx
        let ys := xs.filter fun y => !clash86 (mask a) y
        have hy : cutOK86 k ys := by
          rcases hh with h|h
          · have hnil : ys = [] := by
              rw [List.eq_nil_iff_forall_not_mem]
              intro z hz
              obtain ⟨hz1,hz2⟩ := List.mem_filter.mp hz
              simp [h _ hz1] at hz2
            rw [hnil]
            match k with
            | 0 | 1 | _+2 => rfl
          · exact h
        refine le_trans (b := #(insert a (C.filter fun w => ys.contains (mask w)))) (card_le_card ?_)
          (le_trans (card_insert_le ..) (Nat.add_le_add_right (prev ys hy) 1))
        intro b hb
        simp only [mem_filter,List.contains_iff,List.mem_cons] at hb
        obtain ⟨hb,hb'⟩ := hb
        rcases hb' with he|he
        · apply mem_insert.mpr; left; ext i; simp [← bit_mask,he]
        by_cases hc : clash86 (mask a) (mask b)
        · exact mem_insert.mpr (Or.inl (aux _ _ ha hb hc).symm)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hb,List.contains_iff.mpr
            (List.mem_filter.mpr ⟨he,by simp [hc]⟩)⟩))
      · refine le_trans (card_le_card ?_) (ih ht)
        intro b hb
        simp only [mem_filter,List.contains_iff,List.mem_cons] at hb ⊢
        exact ⟨hb.1,hb.2.resolve_left (fun h => hx ⟨b,hb.1,h⟩)⟩
#print axioms cut86
end Rook

end

section
-- Cut85


namespace Rook
open Finset SmallLeave
abbrev cutOK85 := cutOK86
theorem cut85 {L C : Code} (h : Arc85 L C) (k : ℕ) (q : List ℕ) (hq : cutOK85 k q = true) :
    (C.filter fun w => q.contains (mask w)).card ≤ k := by
  have aux (a b : Word) (ha : a ∈ C) (hb : b ∈ C) (hc : clash86 (mask a) (mask b)) : a = b := by
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (clash_sound86 _ _ hc)
    have le := h.three s hc
    exact card_le_one.mp le a (mem_filter.mpr ⟨ha,hs.trans inter_subset_left⟩) b (mem_filter.mpr ⟨hb,hs.trans inter_subset_right⟩)
  induction k generalizing q with
  | zero =>
    cases q <;> simp_all [cutOK86]
  | succ k prev =>
    induction q with
    | nil => simp
    | cons x xs ih =>
      have hh : (∀ u ∈ xs, clash86 x u = true) ∨ cutOK86 k (xs.filter fun y => !clash86 x y) = true := by
        cases k with
        | zero => exact Or.inl (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hq).1)
        | succ k => exact Or.inr (Bool.and_eq_true _ _ |>.mp hq).1
      have ht : cutOK86 (k+1) xs := by
        cases k <;> exact (Bool.and_eq_true _ _ |>.mp hq).2
      by_cases hx : ∃ w ∈ C, mask w = x
      · obtain ⟨a,ha,rfl⟩ := hx
        let ys := xs.filter fun y => !clash86 (mask a) y
        have hy : cutOK86 k ys := by
          rcases hh with h|h
          · have hnil : ys = [] := by
              rw [List.eq_nil_iff_forall_not_mem]
              intro z hz
              obtain ⟨hz1,hz2⟩ := List.mem_filter.mp hz
              simp [h _ hz1] at hz2
            rw [hnil]
            match k with
            | 0 | 1 | _+2 => rfl
          · exact h
        refine le_trans (b := #(insert a (C.filter fun w => ys.contains (mask w)))) (card_le_card ?_)
          (le_trans (card_insert_le ..) (Nat.add_le_add_right (prev ys hy) 1))
        intro b hb
        simp only [mem_filter,List.contains_iff,List.mem_cons] at hb
        obtain ⟨hb,hb'⟩ := hb
        rcases hb' with he|he
        · apply mem_insert.mpr; left; ext i; simp [← bit_mask,he]
        by_cases hc : clash86 (mask a) (mask b)
        · exact mem_insert.mpr (Or.inl (aux _ _ ha hb hc).symm)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hb,List.contains_iff.mpr
            (List.mem_filter.mpr ⟨he,by simp [hc]⟩)⟩))
      · refine le_trans (card_le_card ?_) (ih ht)
        intro b hb
        simp only [mem_filter,List.contains_iff,List.mem_cons] at hb ⊢
        exact ⟨hb.1,hb.2.resolve_left (fun h => hx ⟨b,hb.1,h⟩)⟩
#print axioms cut85
end Rook

end

section
-- DualSplit85


namespace Rook
open Finset SmallLeave

namespace Cover24

/-- Each extra covering row has a guard mask, a weight and an explicit list
of arcs with bounded packing number. The guard may only lower the score. -/
abbrev Cuts85 := List (ℕ × ℕ × ℕ × List ℕ)

def valid85 (cs : Cuts85) := cs.all fun c => cutOK85 c.2.2.1 c.2.2.2

def bonus85 (a : ℕ) : Cuts85 → ℕ
  | [] => 0
  | (t,c,_k,q)::cs => (if t &&& a == t && q.contains a then c else 0) + bonus85 a cs

def extraCost85 : Cuts85 → ℕ
  | [] => 0
  | (_,c,k,_)::cs => k*c + extraCost85 cs

def GoodCuts85 (cs : Cuts85) : Prop := ∀ {L C : Code}, Arc85 L C →
  ∀ c ∈ cs, (C.filter fun w => c.2.2.2.contains (mask w)).card ≤ c.2.2.1

theorem goodOfValid85 {cs : Cuts85} (ok : valid85 cs = true) : GoodCuts85 cs := by
  intro L C h c hc
  exact cut85 h _ _ (List.all_eq_true.mp ok c hc)

private theorem bonus85_le {L C : Code} (h : Arc85 L C) (cs : Cuts85) (ok : GoodCuts85 cs) :
    (∑ w ∈ C, bonus85 (mask w) cs) ≤ extraCost85 cs := by
  induction cs with
  | nil => simp [bonus85, extraCost85]
  | cons x cs ih =>
    obtain ⟨t,c,k,q⟩ := x

    simp only [bonus85, extraCost85, sum_add_distrib]
    refine Nat.add_le_add ?_ (ih (fun h c hc => ok h c (List.mem_cons_of_mem _ hc)))
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right c ?_
    refine le_trans (card_le_card ?_) (ok h (t,c,k,q) (List.mem_cons_self ..))
    intro w hw
    obtain ⟨hw,ht⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw, (Bool.and_eq_true _ _ |>.mp ht).2⟩

theorem sound85 {L C : Code} {arcs : List ℕ} (h : Arc85 L C)
    (ha : ∀ w ∈ C, mask w ∈ arcs) (scale : ℕ) (d : Cover24) (cs : Cuts85)
    (cv : GoodCuts85 cs)
    (cost : lpCost (lpCap24 L) d.coeff + extraCost85 cs < scale * 63)
    (ok : arcs.all (fun a => decide (scale ≤ d.score a + bonus85 a cs)) = true) : False := by
  have hcap : ∀ t : ℕ, (C.filter fun w => t &&& mask w = t).card ≤ lpCap24 L t := by
    intro t
    have le : (C.filter fun w => t &&& mask w = t).card ≤ deg C (bits24 t) := by
      apply card_le_card
      intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hw,?_⟩
      intro x hx
      have b : t.testBit x.val = true := (mem_filter.mp hx).2
      rw [← he,Nat.testBit_and] at b
      exact (bit_mask _ _).mp (Bool.and_eq_true _ _ |>.mp b).2
    refine le.trans ?_
    unfold lpCap24
    generalize bits24 t = T
    dsimp only
    split
    · next hc => obtain ⟨x,rfl⟩ := card_eq_one.mp hc; have := h.one x; omega
    split
    · next hc => obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc; have := h.two x y hxy; omega
    split
    · exact h.three T (by assumption)
    · exact (card_filter_le ..).trans (by rw [h.card]; decide)
  simp only [List.all_eq_true, decide_eq_true_eq] at ok
  have lo : (∑ _w ∈ C, scale) ≤ ∑ w ∈ C, (lpScore (mask w) d.coeff + bonus85 (mask w) cs) :=
    sum_le_sum fun w hw => (ok _ (ha w hw)).trans (Nat.add_le_add_right (lower _ d) _)
  rw [sum_const, smul_eq_mul, h.card, Nat.mul_comm, sum_add_distrib] at lo
  exact cost.not_ge (lo.trans (Nat.add_le_add (lpCost_bound hcap d.coeff) (bonus85_le h cs cv)))

end Cover24
end Rook

end

section
-- Table85

namespace Rook
open Cover24
set_option maxRecDepth 32000
set_option maxHeartbeats 0
def cuts85_4 : Cuts85 := [
  (516, 5939, 4, [4358916, 2236996, 394757, 819844, 66404, 2363916, 1052166, 4260485, 525876, 2132516, 813, 4194972, 10885, 718, 271877, 1573476, 17166, 21254, 1442309, 5767940, 2138644, 1055238, 10886, 8790, 1565, 6296084, 19078, 156420, 7686, 329228, 198150, 537348, 1311428, 6332932, 7344644, 328268, 66126, 2165316, 4817412, 3148324, 320004, 6324748, 5243653, 811524, 1049133, 3148356, 1049230, 726, 164374, 2138660, 6300172, 2146828, 25125, 41620, 4638, 25222, 51718, 79364, 418308, 1082916, 1311308, 4227612, 4236036, 5255684]),
  (4112, 8560, 4, [20944, 2756880, 4202000, 4509712, 202832, 1054745, 1216536, 2232850, 1060948, 12374, 12952, 2166929, 397338, 3182864, 5246998, 5149, 544796, 2167828, 4460752, 4232240, 275088, 21777, 6296084, 274968, 536850, 4724784, 20510, 1061016, 13616, 21778, 628752, 340016, 7320, 103444, 6328340, 45456, 20531, 6557840, 529170, 675920, 102450, 1061264, 12946, 307248, 1054739, 6171, 110640, 21523, 307344, 7344148, 537136, 2135060, 1085490, 536626, 3182612, 1093904, 13648, 4638, 38962, 78868, 561304, 1054770]),
  (8224, 14792, 4, [24675, 2138273, 13664, 536617, 221224, 2761760, 2368548, 10664, 2171170, 174176, 43568, 5255264, 4204588, 1126434, 10928, 1583138, 4300836, 287792, 10418, 340016, 1253416, 401704, 205600, 1073249, 1159200, 1319088, 140896, 24630, 533556, 6365220, 534578, 5252384, 110640, 534052, 271536, 4204896, 4726828, 1583152, 352292, 274721, 537136, 1221152, 25776, 25125, 303141, 303204, 1452064, 1189408, 4728868, 13616, 74034, 534064, 1057200, 1058400, 1059616, 1581108, 2138660, 2171428, 3285536]),
  (1048584, 12193, 4, [1068296, 1344264, 1671177, 5636108, 5244425, 1386504, 1573260, 1054745, 1053322, 1232904, 1246344, 5251656, 1216536, 1212457, 1061512, 1638442, 5513288, 5267496, 3678472, 1376270, 5767241, 5242910, 1581336, 1573034, 3148812, 5767194, 3277833, 3294216, 1378376, 3213322, 1573272, 5783562, 1573020, 3285128, 1605657, 3280905, 7356426, 3211402, 1061016, 1180824, 3409930, 1378314, 1054733, 1060940, 1180685, 1597452, 1049292, 1115276, 1049629, 1067052, 1049230, 1054762, 1057176, 1059081, 1060905, 1069098, 1114189, 1180700, 1343532, 1605708, 3154441, 3212300]),
  (5120, 2899, 3, [4199555, 2233353, 22056, 4202000, 2167874, 171264, 7368, 13664, 6329376, 210432, 13573, 7686, 2135060, 13648, 4332546, 5149, 5426, 6427650, 4232240, 201808, 7320, 13616, 79364]),
  (12, 16157, 4, [196685, 5636108, 2164876, 4227117, 2363916, 2244876, 718, 852012, 813, 6299788, 18478, 544796, 4194972, 197660, 33228, 548892, 10317, 5149, 266318, 5242910, 4204588, 1049900, 2236684, 1573260, 17166, 147486, 1565, 819276, 116748, 5013516, 1101836, 1376332, 3162380, 3148812, 327758, 1049133, 329228, 328268, 4194462, 536604, 401484, 1115276, 670, 8860, 66126, 81966, 90156, 98333, 155916, 180252, 196638, 274956, 335916, 1311308, 1343532, 1344012, 1376270, 1597452, 1605708, 3212300, 6300172]),
  (4112, 15084, 4, [2756880, 20944, 1054745, 4202000, 202832, 397338, 275088, 544796, 4509712, 3182612, 6296084, 2232850, 5149, 4232240, 12952, 5246998, 2166929, 1060948, 530577, 12374, 1093904, 13648, 340016, 103568, 21523, 4460752, 21778, 184344, 675920, 2167828, 536626, 628752, 1085490, 6820368, 7320, 4724784, 6557840, 1054770, 274968, 3182864, 21777, 201808, 537136, 6328340, 307248, 110640, 45456, 78868, 4638, 6171, 12946, 13844, 38962, 54416, 138320, 307344, 529170, 536850, 561304, 593970, 1052723, 1061016, 2135060, 4722770, 4723344, 6852624]),
  (524304, 10811, 4, [4719440, 543888, 548892, 2756880, 720946, 524977, 688212, 525906, 542801, 3801232, 622617, 2769040, 5013528, 851994, 591122, 544796, 2657296, 1573041, 1574962, 6820368, 525876, 7078032, 3678480, 533556, 4784180, 4724784, 534578, 1583152, 675920, 1581336, 2662928, 5767194, 811026, 530577, 933968, 525593, 1736724, 1573272, 3710992, 4817936, 628752, 1605657, 819282, 4719252, 1574993, 590876, 689232, 536626, 524698, 1605716, 721940, 7094288, 560208, 4752912, 7864592, 4718748, 536604, 558225, 569364, 917650, 1581084, 2658448, 4719768, 4722770, 4735002, 4816916, 6819984]),
  (4112, 19415, 4, [20944, 202832, 2756880, 4202000, 4509712, 1054745, 2166929, 2232850, 12374, 110640, 7320, 340016, 397338, 5149, 530577, 12952, 5426, 20531, 6296084, 2167828, 1093904, 6557840, 184344, 1216536, 4724784, 21777, 1060948, 544796, 3182612, 13648, 536850, 529170, 78868, 4232240, 675920, 4723220, 5246998, 569364, 593970, 3182864, 274968, 3149969, 537360, 54416, 6328340, 6171, 201808, 7344148, 38962, 4638, 102450, 1054739, 1052723, 103568, 2135060, 103444, 1061016, 628752, 21523, 12946, 45456, 69718, 138320, 202770, 536626, 561304, 1061264, 4722770, 4723344, 6852624]),
  (1052672, 6435, 3, [5263393, 1055520, 1054745, 3182852, 7475712, 1159200, 3215489, 1061512, 1216536, 1060948, 1053322, 5255264, 3182864, 5246998, 1151010, 1069317, 5263363, 1060940, 3150346, 7344644, 3182626, 3280905, 1060899, 1061264, 1126403, 3149962, 1060995, 3215394, 1054731, 1069091, 1061506, 1054739, 7344148, 1061125, 1126434, 7344161, 1085490, 1118339, 1101836, 3182612, 1054762, 1093904, 1052723, 1054770, 1060905, 1061382, 1069098, 1101830, 3149969, 3150113, 5255684]),
  (24576, 5762, 3, [550401, 24675, 221224, 25416, 548892, 1205376, 5529856, 353536, 24978, 942082, 1073540, 4219266, 5791746, 5791752, 287792, 942084, 1073249, 24630, 155916, 1597452, 811524, 352262, 222464, 352292, 1105925, 811026, 156420, 25125, 352514, 1204264, 90150, 24966, 25222, 90374, 156256, 157216, 287552, 417798, 418308, 1073413, 1074433, 1335392, 5267496]),
  (270336, 15694, 4, [829441, 2892040, 404608, 339973, 405576, 319568, 353536, 3416082, 403586, 2368577, 5529856, 1386504, 1368128, 2367634, 2368548, 307584, 401704, 287792, 340016, 942082, 1320963, 352262, 6561924, 942084, 303141, 274502, 5513288, 275088, 6561804, 339971, 274968, 4501508, 307344, 4466760, 1384488, 286802, 811524, 274818, 7086088, 401484, 811026, 419328, 271536, 403008, 1319088, 1351760, 1384451, 3416208, 287552, 1319046, 274784, 274691, 303760, 271681, 274956, 403552, 404544, 417798, 418308]),
  (144, 17558, 4, [164248, 20944, 543888, 1048789, 393936, 4523152, 3801232, 524977, 4194972, 12952, 2146452, 2166929, 303280, 1235, 1049750, 4460752, 98453, 6357140, 3154068, 819856, 275088, 196762, 3408018, 4718746, 25776, 1049749, 65970, 3416208, 1049809, 1061016, 10418, 10928, 98705, 4211090, 530577, 7320, 98706, 1049009, 45456, 197784, 6557840, 1573272, 57492, 149712, 24978, 917650, 1061264, 2707, 12946, 24726, 4718748, 524698, 4719252, 271536, 394448, 307344, 525468, 164498, 17586, 2367634, 1573042, 303760, 726, 394386, 4762, 32982, 1573018, 4194462, 4261010]),
  (65540, 16568, 4, [196685, 2164876, 66404, 98693, 722180, 852012, 1120324, 339973, 328838, 197660, 4260485, 98406, 2171924, 628740, 4292660, 339974, 5963780, 5570565, 6357140, 1148164, 4784180, 624132, 1255428, 122885, 4392966, 3211556, 4270086, 1115270, 352292, 3215428, 116748, 331846, 2167828, 1123588, 1376332, 6359556, 206854, 327758, 213253, 4259990, 4270596, 1376390, 98694, 1114501, 1376356, 90150, 1115276, 78868, 79364, 81966, 90156, 103444, 118790, 196638, 206084, 221196, 348166, 1124358, 1246220, 1376270, 3212300]),
  (8196, 17777, 4, [2236996, 339973, 4202886, 548892, 1255428, 1060948, 12374, 2171924, 10885, 942084, 10317, 2368548, 122885, 271877, 2138436, 1057925, 1744900, 4763652, 1073540, 4204588, 174148, 13573, 2138644, 664836, 10886, 6561924, 3154068, 8790, 2236684, 4270086, 6299788, 24966, 156420, 537348, 533556, 1060940, 5255174, 6332932, 206854, 4501508, 1123588, 352262, 5021700, 4731396, 57492, 1105925, 4728868, 4988940, 1057157, 24726, 811524, 303141, 1093892, 4203148, 303204, 6365220, 24630, 1073413, 25125, 25222, 274956, 335916, 418308, 1089797, 4236036, 4760068, 5255684]),
  (3145728, 19062, 4, [3410433, 3737856, 7406594, 7618816, 3817600, 3424292, 7475712, 3195905, 3215489, 3149962, 3182852, 3711488, 3279888, 3801232, 3182612, 3285128, 3155009, 3186960, 7864592, 3408018, 3148324, 3215394, 3211556, 3416082, 3409930, 3277345, 3186721, 3215428, 3182864, 3293217, 3179540, 3150346, 3179556, 3148818, 3710992, 7864896, 3416194, 3162274, 3277833, 3162380, 3182626, 3154082, 7413762, 7341074, 3154964, 7472160, 3211426, 3279876, 3678480, 3408068, 8011776, 7471620, 3149969, 3150097, 3150113, 3154068, 3154441, 3178761, 3178764, 3179537, 3277836, 3408161, 3416584, 3678472, 7340553, 7341065, 7344148, 7344161, 7344644, 7356449]),
  (532480, 5168, 3, [550401, 829441, 548892, 1583122, 536617, 1581336, 942082, 537346, 2892040, 4728868, 664836, 7086088, 5791746, 4730112, 537348, 1583361, 1744900, 536604, 942084, 5791752, 1581108, 1583138, 534052, 4729090, 811524, 534064, 794668, 1597452, 3678472, 3678480, 4726828, 4988940, 5021700, 5776128]),
  (4718592, 14839, 4, [5112192, 5064704, 4818432, 4719784, 4719440, 4886530, 4724832, 4721922, 4739712, 5791746, 5013576, 5963808, 4763652, 4784180, 4730112, 5767940, 5963780, 5013528, 5767241, 4718746, 5767194, 4724784, 4802562, 5791752, 7864592, 6950976, 6947872, 5767220, 5021700, 4817412, 4731396, 4916226, 7094288, 7086088, 4850818, 4988940, 6963328, 4718748, 4726828, 4752912, 4719252, 6852624, 6883344, 4931586, 7078032, 4719768, 5013516, 5776128, 4723220, 4729090, 6819984, 4735002, 7864896, 5783562, 4722770, 4724802, 4817936, 6820368, 6882320, 8011776]),
  (327680, 3291, 3, [5064704, 329288, 1376672, 852737, 348256, 334464, 4523152, 5570625, 353536, 328838, 345346, 5570565, 1384451, 340016, 327763, 352292, 331846, 1376332, 327758, 352262, 328268, 1376356, 333954, 348166, 352514, 1376325, 1384705]),
  (2050, 19371, 4, [4196427, 399363, 4721922, 165938, 1052166, 2474, 101122, 403586, 543874, 4212762, 4392966, 18478, 534578, 1386498, 1583122, 2132498, 530530, 1059331, 34918, 1055238, 870402, 10886, 2164874, 1378314, 4270086, 1067046, 19078, 182275, 7686, 10883, 4802562, 51219, 396418, 10418, 4212995, 3409930, 2362434, 206854, 1574962, 530818, 1583138, 149554, 4332546, 2707, 1120262, 2770, 2165314, 412674, 333954, 2230418, 3213322, 76546, 84042, 3148818, 628738, 4409346, 2254, 6346, 116802, 182278, 313410, 1054770, 4200530]),
  (516, 26781, 4, [2236996, 4358916, 819844, 66404, 394757, 813, 2363916, 1052166, 4260485, 2132516, 525876, 4194972, 10885, 8790, 718, 1055238, 329228, 1311308, 21254, 5767940, 6296084, 132630, 271877, 4203148, 7686, 198150, 1573476, 2138644, 2146828, 726, 1442309, 10886, 3148356, 21006, 6359556, 17166, 34356, 197381, 3148324, 811524, 57988, 624132, 5654, 328268, 2138660, 25125, 5243653, 164374, 6324748, 4731396, 4270596, 51718, 1060356, 1565, 13844, 6365700, 1311428, 66126, 670, 5660, 25222, 25350, 66190, 71174, 79364, 418308, 827908, 1049133, 1049230, 1061382, 1090084, 2171404, 2171428, 2368068, 4227612, 4236036, 4727556, 4760068, 5255684]),
  (69632, 6359, 3, [202832, 2691616, 2167874, 741377, 334464, 348256, 210432, 340016, 628740, 339973, 1120324, 348166, 209410, 3215428, 78868, 339971, 2167828, 1126403, 628738, 628752, 202242, 86114, 201808, 69718, 71174, 72198, 79364, 103444, 118790, 202770, 331795, 331846, 333890, 333954, 1120262]),
  (32772, 24505, 4, [4358916, 182277, 4227117, 819844, 628740, 3182852, 98406, 33228, 2132516, 1359878, 4292660, 2146452, 1148164, 122885, 315398, 2138436, 1744900, 688212, 4763652, 180252, 174148, 34918, 1605716, 2138644, 98453, 98693, 1343525, 6332932, 4501508, 3179556, 34356, 103444, 6328340, 5021700, 819276, 4817412, 57492, 1213445, 1105925, 320004, 1213956, 6324748, 569364, 1605708, 180742, 303141, 1093892, 1228812, 4231190, 303204, 98333, 1101836, 6332452, 4300836, 1343532, 3182612, 164374, 1089620, 164109, 2146828, 110612, 41620, 57988, 1082916, 1089797, 1090084, 1101830, 1146980, 1344012, 2138260, 4760068, 6324756]),
  (2050, 18139, 4, [4196427, 399363, 1052166, 18478, 403586, 1583122, 2474, 396418, 101122, 4721922, 543874, 4392966, 4212762, 165938, 1320963, 2165314, 34918, 2132498, 3409930, 4332546, 51219, 1583138, 870402, 1574962, 2362434, 10418, 4270086, 10883, 182278, 530818, 116802, 7686, 1059331, 4802562, 1055238, 530530, 534578, 19078, 1378314, 2164874, 1386498, 149554, 2254, 206854, 10834, 84042, 4729090, 4724802, 6425602, 4409346, 333954, 76546, 10658, 2707, 1120262, 6359058, 72198, 628738, 6346, 333890, 346178, 1054770, 4200530]),
  (130, 26945, 4, [4199555, 6422666, 197251, 4202886, 2146498, 299394, 1115270, 543874, 403586, 2474, 3211402, 396418, 545410, 718, 10883, 328838, 24978, 726, 4219266, 4194462, 3408018, 1057411, 1573034, 98691, 3149962, 19078, 164498, 65970, 180866, 2367634, 10418, 1053322, 1066146, 1118339, 24726, 4211090, 118914, 4850818, 274818, 6346, 2254, 917650, 2230418, 1049747, 1573042, 1376390, 530818, 2363586, 98694, 1235, 3215490, 3211426, 4392066, 196762, 4866178, 2164874, 156290, 670, 2770, 4762, 6531, 10898, 17586, 24966, 32982, 72322, 98706, 524698, 526514, 1049750, 1060995, 1573018, 4261010, 4407426]),
  (524304, 19216, 4, [4719440, 2756880, 542801, 524977, 548892, 525906, 3801232, 4784180, 543888, 851994, 1573272, 720946, 622617, 1583122, 5013528, 525876, 1736724, 2657296, 3678480, 525468, 530577, 689232, 2892304, 1605657, 5767220, 591122, 4724784, 534578, 933968, 7094288, 544796, 1583152, 688212, 529170, 675920, 811026, 4723220, 569364, 2769040, 1574962, 560208, 593970, 917650, 1573042, 4817936, 3710992, 534064, 1581336, 819856, 1574993, 536604, 4735002, 558225, 4752912, 6883344, 721940, 628752, 4718748, 819282, 933906, 1573018, 1573020, 2658448, 4722770, 4723344, 4751442, 5767194]),
  (4194308, 9299, 3, [4358916, 5636108, 4227117, 4202886, 4260485, 4292660, 4194972, 6365220, 4270086, 5963780, 5570565, 6561924, 5767940, 5246998, 6359556, 6299788, 5013516, 4726828, 4784180, 4763652, 5242910, 4728868, 4501508, 4227612, 4259990, 5255174, 5255684, 7471620, 4719252, 7344148, 5767220, 4204588, 5832740, 6357140, 6324756, 7344644, 4988940, 4718748, 4203148, 6324748, 4817412, 4236036, 4270596, 4300836, 4723220, 4727556, 4731396, 4816916, 5021700, 5243653, 6300172, 6332452, 6332676, 6332932, 6365700, 6561804, 7340324]),
  (1048584, 25132, 4, [1068296, 1344264, 1054745, 5636108, 5244425, 1232904, 1671177, 5251656, 5791752, 1573034, 1212457, 1638442, 1246344, 3149962, 1386504, 1061512, 1378314, 3285128, 5242910, 1573272, 1049900, 1053322, 1573260, 3409930, 1067050, 3150346, 1605657, 1216536, 1253416, 1180824, 3277833, 1376332, 5513288, 3148812, 5267496, 1378376, 1049133, 5390376, 1054733, 1581336, 3219465, 1054762, 1058889, 1057576, 1057176, 1049230, 1049292, 1049629, 1052715, 1054734, 1054796, 1059081, 1060892, 1060905, 1061016, 1065006, 1069098, 1197096, 1204264, 1246220, 1319208, 1319496, 1343532, 1376270, 1384488, 1581084, 1597452, 3212300, 3280905, 3416584, 5375016]),
  (4098, 28766, 4, [4199555, 399363, 4886530, 537346, 544842, 2167874, 530818, 2232850, 299394, 397338, 3149962, 21254, 86114, 1126403, 339974, 266318, 5246998, 7686, 12374, 209410, 5263363, 5255174, 1053322, 21523, 3215394, 21778, 545410, 315398, 530530, 202242, 2363586, 4403, 3150346, 4200530, 4378626, 536626, 1085490, 331846, 21763, 12594, 1054770, 4332546, 1151010, 339971, 6295746, 331795, 1060995, 1069070, 628738, 118914, 1054762, 5426, 4638, 4762, 6171, 6346, 69718, 72198, 72322, 77874, 118790, 202770, 274818, 333890, 348166, 530482, 593970, 1054739, 1061506, 1069098, 1101830, 1118339, 1120262, 3215490, 4870146]),
  (2050, 20686, 4, [4196427, 399363, 1052166, 4721922, 18478, 2474, 7686, 2132498, 101122, 165938, 403586, 543874, 4212762, 4270086, 870402, 116802, 1574962, 10658, 530818, 4802562, 2165314, 206854, 1054770, 4332546, 534578, 1320963, 6425602, 396418, 1059331, 51219, 10883, 1583138, 34918, 4409346, 1583122, 2362434, 182275, 1050651, 2230418, 10342, 76546, 19078, 6171, 272451, 2164874, 4392966, 2254, 530530, 3409930, 149554, 412674, 6346, 3148818, 1386498, 628738, 10886, 2707, 84354, 2758, 6531, 10418, 10834, 19138, 84042, 333954, 346178, 4200530]),
  (32772, 21840, 4, [4358916, 819844, 182277, 4227117, 3182852, 628740, 33228, 34918, 2138436, 1359878, 315398, 174148, 4292660, 98453, 1736724, 2132516, 2146452, 122885, 98406, 819276, 1744900, 2138260, 4501508, 4300836, 98693, 1605708, 3179556, 3182612, 1148164, 688212, 182278, 4817412, 1082420, 57492, 1343588, 3194892, 569364, 4231190, 295110, 2138644, 1146980, 6328340, 164109, 1101830, 4763652, 98694, 5021700, 165125, 2135060, 1213445, 41620, 1105925, 6324756, 32982, 98333, 164374, 180742, 303204, 1081397, 1089620, 1089797, 1093892, 1605716]),
  (144, 29966, 4, [164248, 20944, 393936, 4523152, 524977, 1048789, 543888, 2166929, 3801232, 2146452, 4194972, 1049809, 2367634, 12952, 4211090, 3408018, 10928, 4460752, 1057176, 98705, 2769040, 32947, 25776, 275088, 66716, 530577, 1049747, 1573042, 819856, 1573272, 726, 196762, 4259990, 2138260, 6557840, 4718746, 1049749, 307344, 24978, 1180824, 45456, 164498, 2770, 197784, 57492, 558225, 4719768, 180432, 98451, 525468, 134352, 4719792, 1061264, 2230418, 4194462, 296112, 1061016, 32982, 10418, 3154068, 4719252, 2707, 103568, 1573018, 7320, 54416, 4762, 917650, 303760, 1235, 6802, 8854, 10898, 12946, 17586, 24726, 41620, 394386, 394448, 526514, 561304, 1049778, 1057968, 3149969, 4199570, 4723344, 6819984]),
  (8704, 31864, 4, [550401, 2171401, 109312, 2236996, 25416, 3711488, 189056, 210432, 5251656, 537346, 10885, 209410, 12952, 1061512, 41648, 205600, 8790, 11856, 10928, 13844, 1060416, 10898, 43568, 537348, 1057411, 337412, 811524, 827920, 1450624, 1059331, 1221152, 10883, 406272, 2662928, 274968, 4205376, 76546, 534052, 1058400, 5255684, 13872, 537360, 827908, 275088, 403008, 156420, 1057576, 156256, 2892304, 418368, 156166, 5776128, 57988, 303760, 1189408, 1352448, 140896, 533266, 3416640, 274956, 8854, 8860, 10834, 12822, 13104, 25350, 41620, 271176, 534064, 537108, 537136, 1059616, 1319496, 4270596, 4727556]),
  (65540, 27962, 4, [196685, 2164876, 66404, 722180, 628740, 339973, 852012, 4260485, 4292660, 5963780, 98406, 4392966, 4300836, 328838, 2171924, 2167828, 90150, 1115270, 122885, 1255428, 329228, 5570565, 352262, 98693, 1120324, 1148164, 1376332, 6357140, 206854, 66716, 110612, 3215428, 4259990, 1114501, 6359556, 98694, 1376356, 1120262, 4270086, 1376390, 197660, 116748, 1123588, 2165316, 624132, 221444, 1376325, 1115276, 3213324, 339974, 1150982, 331846, 3213380, 4270596, 71750, 98333, 3212300, 6365700, 6365220, 4816916, 66126, 221196, 335916, 74022, 78868, 79364, 90156, 196638, 205318, 206084, 206340, 327758, 336396, 337412, 590876, 626708, 1122348, 1124358, 1126405, 1146980, 1376270, 1638444, 2171404, 4817412, 5316614]),
  (65540, 27836, 4, [2164876, 196685, 722180, 66404, 339973, 628740, 98406, 852012, 4260485, 4292660, 2167828, 1255428, 122885, 328838, 1148164, 6365220, 4270086, 5963780, 5570565, 66126, 1115270, 6359556, 206854, 3211556, 4784180, 1150982, 1376270, 2171924, 337412, 3215428, 98453, 98693, 110612, 197381, 3213380, 331846, 4392966, 5832740, 590876, 221444, 71750, 196638, 197660, 721940, 6357140, 1123588, 1246220, 100428, 1376390, 1376332, 1120324, 1120262, 2165316, 1115276, 624132, 66716, 4817412, 78868, 74022, 79364, 90374, 98950, 205318, 206084, 206340, 327758, 336396, 626708, 1114501, 1124358, 1124364, 1126405, 1159172, 2171404, 3212300, 4300836, 4816916, 5316614]),
  (1048608, 35700, 4, [5244208, 1213984, 1376672, 5263393, 1460256, 1055520, 1573537, 1159200, 5963808, 1638442, 5255264, 3424292, 1151010, 1343537, 1573034, 1573476, 1212457, 3163170, 3211556, 1067046, 1049654, 1058400, 3277345, 1583152, 5267496, 1343525, 1376356, 3179556, 5767220, 1067050, 3182626, 1574962, 1060899, 3162274, 1583138, 3148324, 1253416, 3215394, 5767212, 1310821, 7872544, 1581108, 3179044, 1351728, 1049133, 1081395, 7349280, 1069091, 5767265, 3154082, 5390376, 1221152, 1067052, 1126434, 1085490, 1384736, 1376300, 1051236, 1058854, 1638444, 1343532, 1054762, 7929888, 5252384, 3186721, 1321000, 1049900, 1050670, 1052715, 1056931, 1057576, 1059616, 1060905, 1065006, 1069098, 1081397, 1082916, 1090084, 1146980, 1319208, 1343588, 1384488, 1583140, 3187232, 5832740, 7340324, 7405604]),
  (129, 5922, 3, [197251, 4199555, 689281, 4194785, 1048789, 530817, 524977, 98693, 1573537, 1049809, 3215489, 4260485, 2166929, 32947, 530577, 1057157, 1573265, 1060995, 41349, 1114501, 8611, 1235, 6531, 33171, 98451, 98453, 98691, 98705, 558225, 1049009, 1049749, 1056931, 1118339, 1573041]),
  (524320, 4161, 3, [917601, 2691616, 536617, 4724832, 4719784, 2885792, 524977, 852012, 525876, 1573034, 1573537, 1638442, 720946, 5767265, 4784180, 1575012, 530530, 1573042, 536626, 5832740, 4724784, 537136, 534064, 1573041, 4719792, 5767209, 5767220]),
  (1048584, 32095, 4, [1068296, 1344264, 5636108, 1671177, 1054745, 5244425, 1573260, 1246344, 1386504, 1061512, 1216536, 1232904, 1053322, 1638442, 5251656, 1573034, 5513288, 5242910, 1581336, 1212457, 3211402, 1378314, 5767241, 5767194, 5791752, 1061016, 5267496, 1060940, 3409930, 3150346, 3219465, 1180824, 1605657, 1067050, 3280905, 1573272, 3294216, 1253416, 3149962, 1054733, 5767212, 1605708, 3148812, 3416584, 3213322, 3285128, 1054731, 3213324, 5390376, 1059081, 7341065, 1228812, 7487496, 3678472, 1638444, 1049230, 1376270, 1050651, 1069070, 1054762, 5375016, 3277833, 1343564, 1049629, 5783562, 1049756, 1321000, 1052701, 1054734, 1057192, 1065006, 1124364, 1180685, 1180700, 1450024, 1573018, 1581084, 3154441, 3178761, 3178764, 3182604, 3194892]),
  (4098, 8305, 3, [4886530, 4199555, 544842, 399363, 2167874, 209410, 315398, 537346, 299394, 6295746, 2363586, 397338, 1055238, 21254, 2232850, 1053322, 530818, 333890, 12374, 7686, 529170, 3150346, 274502, 339971, 21006, 202242, 545410, 266318, 5654, 331795, 331846, 1061506, 4638, 6802, 12946, 69718, 71174, 72198, 282706, 348166, 4200530, 4722770]),
  (8256, 10175, 3, [24675, 405576, 25416, 13664, 2236996, 6332736, 2368577, 174176, 5255264, 3155009, 2138436, 5251656, 4466760, 10317, 1368128, 8790, 1351760, 4497728, 319568, 140896, 4205376, 272451, 10342, 5513288, 403008, 10834, 156256, 271681, 274784, 287552, 303204, 401484, 403552, 418368, 1058400, 1335392, 2367809, 6562112]),
  (4112, 32813, 4, [20944, 202832, 4202000, 4509712, 1054745, 2232850, 2756880, 12374, 2166929, 5149, 530577, 397338, 2167828, 7320, 6296084, 1093904, 12952, 21777, 102450, 1216536, 4723220, 4724784, 1093680, 5246998, 340016, 13648, 5426, 184344, 6328340, 3182864, 6557840, 537360, 536604, 152600, 675920, 536850, 20531, 4232240, 110640, 1060948, 274968, 4739216, 21523, 54416, 593970, 7344148, 626708, 628752, 38962, 537136, 103444, 1061016, 1052723, 4722770, 544796, 6171, 201808, 1061264, 4762, 6298, 12822, 12946, 13616, 20510, 45456, 77874, 78868, 103568, 138320, 185360, 202770, 339986, 530482, 536626, 537108, 561180, 569364, 1052699, 1054739, 1060892, 2134290, 4198610, 4199570, 4200530, 4231190, 6819984, 6852624]),
  (544, 6398, 3, [2691616, 19168, 1213984, 22056, 2245153, 98984, 66404, 1055520, 1573537, 524977, 2132516, 10928, 1573476, 1061416, 3148324, 165424, 2138660, 25125, 537136, 1058400, 1082916, 1090084, 1189408]),
  (2112, 19888, 4, [19168, 4196427, 2657344, 116808, 2230465, 7368, 4724832, 202832, 1120324, 174148, 542801, 6359616, 10317, 2165314, 34918, 149712, 1059920, 4204896, 1060416, 4593728, 1591361, 560208, 174176, 411744, 1575012, 4466760, 2361538, 272451, 530530, 11856, 4200530, 10569, 2362434, 3410496, 1378376, 19138, 1574993, 2165316, 3148356, 1058889, 2254, 4724802, 10834, 166992, 2758, 7362, 10342, 43108, 71750, 84042, 138320, 265410, 333890, 403552, 1116236, 4724816]),
  (8704, 36130, 4, [550401, 2171401, 109312, 25416, 2236996, 189056, 210432, 537346, 3711488, 1061512, 43568, 12952, 10885, 205600, 271877, 5251656, 1450624, 1059331, 1060416, 11856, 2138644, 10886, 2892304, 8790, 275088, 209410, 1058400, 274968, 156420, 4205376, 10883, 537348, 6332932, 2662928, 9001, 140896, 4731396, 320004, 12946, 271952, 811524, 418368, 3416584, 534052, 76546, 1061506, 4203148, 406272, 303760, 13844, 3285536, 533266, 6300172, 25125, 10898, 8749, 8854, 8860, 12822, 13104, 25222, 25350, 76294, 107268, 156166, 156290, 205318, 206340, 274956, 337412, 418308, 537108, 537360, 827920, 1057576, 1060356, 1061382, 1061664, 1321473, 2171404, 2368068, 3678752, 4236036, 5255684]),
  (4112, 33125, 4, [20944, 202832, 2756880, 4509712, 1054745, 2167828, 4202000, 5149, 2166929, 1216536, 12952, 2232850, 3182864, 1060948, 12374, 5246998, 544796, 4460752, 13844, 6820368, 397338, 340016, 1054770, 4724784, 21777, 675920, 7320, 529170, 6557840, 184344, 4232240, 3149969, 13648, 530577, 274968, 1093904, 6296084, 5426, 21523, 12594, 20531, 628752, 1085490, 6171, 20510, 7344148, 6328340, 1061264, 1061016, 4724816, 536626, 110640, 202770, 4403, 78868, 4499, 4638, 4762, 5267, 6298, 12822, 12946, 13104, 21554, 38962, 45456, 69718, 77874, 339986, 530482, 536850, 569364, 725010, 1052723, 1052826, 1060886, 1060914, 2134290, 4198610, 4199570, 4200530, 4231190, 4722770, 4723344, 6852624]),
  (1048608, 38959, 4, [5244208, 1055520, 1376672, 1213984, 1460256, 5263393, 1573537, 3424292, 5255264, 3182626, 1253416, 1638442, 3163170, 1573476, 1343537, 3277345, 1212457, 1151010, 1583138, 5767220, 1573034, 5390376, 1319088, 3809312, 5767265, 1081395, 5963808, 3179556, 1049654, 1583152, 1067052, 1066146, 1082420, 1343588, 3148324, 1574962, 3211556, 1376300, 1159200, 3150113, 1057576, 1575012, 1573042, 1146980, 1221152, 1073249, 1061416, 7405604, 5252384, 3186721, 1049900, 1067046, 1052715, 3154082, 1093680, 1310821, 1052723, 1126434, 3285536, 1060905, 1581108, 1058854, 1049133, 1050156, 1050670, 1051236, 1056931, 1059364, 1059616, 1060899, 1061664, 1065006, 1069091, 1073187, 1081397, 1081398, 1082916, 1090084, 1204264, 1319208, 1319328, 1343525, 1343532, 1351713, 1384488, 1384736, 1450024, 1452064, 1581097, 1583140, 3179044, 3219490, 5767212, 7340324]),
  (130, 32279, 4, [197251, 4199555, 6422666, 543874, 4202886, 2474, 299394, 180866, 2146498, 403586, 2367634, 6295746, 328838, 718, 2363586, 1115270, 4211090, 3408018, 295110, 1053322, 1573034, 530818, 1114282, 8611, 156290, 32947, 396418, 2254, 10883, 24966, 118914, 1049747, 1573042, 98691, 1066146, 726, 196762, 1057411, 10886, 98694, 3211402, 24978, 4219266, 1376390, 3149962, 2770, 10658, 274818, 333954, 1049750, 2230418, 1060995, 49798, 3211426, 4194462, 2179234, 24754, 32982, 10418, 3416194, 2707, 6346, 1319046, 3162274, 4762, 1061506, 84354, 2758, 4499, 5267, 6298, 6531, 6802, 7362, 10898, 12946, 18642, 19078, 72322, 268482, 528538, 1049778, 1052819, 1052826, 1057414, 1061010, 1073314, 1114254, 1118339, 2244754]),
  (4098, 30625, 4, [4199555, 4886530, 544842, 399363, 2167874, 537346, 2232850, 12374, 1053322, 397338, 299394, 266318, 315398, 5246998, 1151010, 202242, 530530, 21254, 6295746, 339971, 2363586, 1055238, 209410, 21763, 536850, 4378626, 5263363, 7686, 86114, 5255174, 545410, 3150346, 21778, 4403, 3182626, 530818, 1060899, 20531, 331846, 6427650, 529170, 4332546, 102450, 1126403, 1060995, 12946, 1120262, 1069091, 1061506, 1054739, 6171, 339974, 5426, 4231190, 348166, 1085490, 536626, 1118339, 170002, 333890, 69718, 5654, 6802, 12594, 12690, 12822, 21554, 218114, 274578, 282706, 339986, 530482, 537106, 593970, 692242, 725010, 741378, 1052699, 1052702, 1052723, 1052819, 1054770, 1060886, 1060914, 1061010, 1101830, 4198610, 4200530, 4201490]),
  (12, 36477, 4, [196685, 2164876, 2244876, 2363916, 548892, 5636108, 4227117, 1573260, 18478, 33228, 852012, 5149, 813, 4194462, 17166, 10317, 4194972, 266318, 4204588, 196638, 5242910, 1376270, 718, 819276, 1054796, 3194892, 536604, 1605708, 2146828, 155916, 2236684, 4638, 164109, 6324748, 3277836, 1597452, 1180685, 525468, 6561804, 794668, 116748, 4227612, 4726828, 1376300, 1565, 329228, 4988940, 328268, 21006, 1060940, 1054733, 1067052, 6299788, 1049756, 544796, 1049900, 670, 8525, 8749, 8860, 12828, 53276, 66716, 90156, 98333, 98956, 100428, 180252, 221196, 274956, 335916, 1049292, 1050701, 1052701, 1052702, 1060877, 1060892, 1065006, 1101836, 1114189, 1122348, 1204236, 1246220, 1311308, 1343532, 1344012, 1573020, 1581084, 1638444, 2368012, 3162380, 3293196]),
  (1048608, 34383, 4, [1213984, 5244208, 1376672, 1460256, 1055520, 1573537, 5255264, 3424292, 5263393, 1343537, 5963808, 1638442, 1159200, 1212457, 1067046, 1573034, 1583152, 1114282, 1151010, 1073249, 5767209, 1081395, 1573476, 1573042, 3277345, 1066146, 1085490, 1054762, 1221152, 1253416, 1376356, 1575012, 1049654, 3163170, 3148324, 1384488, 1583138, 3187232, 1067052, 1067050, 7344161, 3182626, 5767265, 1049900, 1060899, 3211556, 3179556, 1452064, 5252384, 3215394, 3211426, 3678752, 7405604, 1574962, 5832740, 1343588, 1310821, 1054770, 3293217, 3162274, 3809312, 1057576, 3154082, 1074336, 1069098, 3179044, 1052715, 7472160, 1049388, 1050670, 1052723, 1056822, 1056931, 1058854, 1058866, 1069091, 1073187, 1073314, 1081397, 1114158, 1126434, 1343525, 1351713, 1450024, 1581097, 1583140, 3150113, 3219490, 7340324]),
  (524304, 27166, 4, [2756880, 4719440, 543888, 542801, 548892, 622617, 3801232, 524977, 525876, 720946, 525906, 722192, 534578, 2657296, 688212, 1583122, 544796, 4784180, 1581336, 851994, 1605716, 689232, 819856, 2892304, 5013528, 4718746, 5767194, 4724784, 933968, 1583152, 7864592, 1605657, 2662928, 628752, 530577, 5767220, 1574962, 1573272, 7094288, 529170, 675920, 917650, 569364, 1574993, 4718748, 2658448, 1581108, 524698, 4719252, 3710992, 6883344, 1736724, 525468, 4719768, 6849552, 536626, 1573042, 4723220, 2769040, 811026, 560208, 533266, 933906, 526514, 530482, 530514, 656434, 819282, 1573018, 1573020, 4722770, 4723344, 4739216, 4751442, 4817936]),
  (257, 24649, 4, [2179393, 4490497, 530817, 2363681, 4194785, 852737, 2132233, 525641, 795, 4213505, 813, 98691, 13573, 21777, 21763, 98693, 1583361, 1069317, 17683, 132365, 1155329, 1082641, 4212995, 98705, 4403, 9001, 1049009, 1074433, 197381, 1057157, 5767937, 19203, 5243653, 274721, 213253, 7356673, 1059081, 2367809, 274691, 3408161, 1073413, 148229, 3150097, 8611, 8525, 6293825, 6531, 8549, 10627, 41349, 795393, 1049385, 1114501, 1384705, 1573265, 3178761]),
  (1040, 34572, 4, [5244208, 3279888, 4202000, 2147345, 99664, 2376722, 4523152, 2171924, 525906, 543888, 1049809, 7320, 525876, 2657296, 525468, 5149, 263251, 689232, 5426, 197784, 2167828, 3666, 17683, 591122, 25776, 165424, 1082641, 21777, 6358034, 152600, 1565, 1049654, 132630, 13648, 78868, 1180700, 722192, 4232240, 1082420, 34356, 560208, 1049747, 148760, 287792, 4817936, 54416, 534064, 201808, 1180824, 134352, 1235, 103568, 2135060, 197660, 590876, 525593, 4752912, 103444, 136722, 721940, 21523, 3179537, 5267, 5654, 21554, 21778, 152848, 165072, 166992, 169232, 185360, 296112, 394386, 525490, 541842, 656434, 689172, 1049749, 1049750, 1049778, 2769936, 3148818, 4201490, 4261010]),
  (520, 10451, 3, [6341128, 22056, 2171401, 329288, 1344264, 98984, 25416, 5244425, 795, 813, 329228, 1311308, 5251656, 3150346, 4203148, 2146828, 274968, 21006, 328268, 6324748, 1057576, 66126, 8749, 8860, 9004, 66190, 274956, 336396, 1049133, 1049230, 1049292, 1049388, 1057321, 1344012, 3154441, 3416584, 4227612, 6300172]),
  (262656, 9002, 3, [414464, 329288, 2900544, 394757, 393936, 334464, 2363916, 819844, 314880, 3410496, 2892304, 1442309, 1344012, 271877, 274968, 394832, 303760, 811524, 274956, 275088, 287552, 320004, 328268, 403008, 406272, 418308, 418368, 418560, 419328, 827908, 1311308, 1311428, 1319496, 2368012, 2368068, 3416580, 3416584]),
  (270336, 30966, 4, [829441, 405576, 2892040, 353536, 2368548, 2368577, 339973, 1386504, 403586, 307584, 942084, 404608, 942082, 5529856, 4466760, 340016, 4988940, 3416082, 401704, 303760, 1368128, 2892304, 1320963, 1351760, 4501508, 1384451, 3416208, 1319088, 4497728, 2367634, 319568, 339971, 1386498, 352262, 811026, 418560, 352292, 6561804, 274968, 274818, 271952, 287792, 272451, 419072, 286802, 303141, 339974, 274721, 271536, 274502, 3416194, 336131, 5021700, 406272, 404544, 270689, 271176, 271681, 274508, 274514, 274691, 274784, 287552, 339986, 352514, 401484, 402720, 417798, 418308, 1319046, 1319208, 1319328, 1319496, 1335302, 1351776, 2368068, 3416640, 6562112]),
  (9216, 10327, 3, [550401, 13664, 2761760, 404608, 210432, 1057925, 1059920, 353536, 2368577, 1205376, 2368548, 664836, 3155009, 533556, 1060416, 287792, 13573, 13648, 271877, 25776, 1074433, 1190916, 1058053, 1123588, 419328, 5252384, 534052, 271536, 403008, 13616, 222464, 419072, 1058400, 13872, 79364, 140896, 157216, 271681, 337412, 402720, 404544, 534064, 1058096, 1189408]),
  (65540, 32232, 4, [196685, 2164876, 66404, 722180, 628740, 1115270, 339973, 852012, 2171924, 4784180, 4260485, 5963780, 4292660, 98453, 331846, 122885, 4392966, 98406, 196638, 1120324, 328838, 2167828, 206854, 4300836, 6357140, 98693, 1376325, 329228, 1255428, 6359556, 1148164, 5570565, 78868, 1123588, 4817412, 352262, 352292, 3211556, 1376300, 1120262, 1124364, 1376270, 1146980, 116748, 1376390, 3213380, 98694, 339974, 4270596, 7405604, 221444, 213253, 2165316, 79364, 6365220, 337412, 118790, 90374, 74022, 76294, 90150, 98333, 99078, 107268, 205318, 221196, 327758, 336396, 340484, 1114501, 1124358, 1126405, 1146918, 2171172, 2171428, 4270086, 5578756]),
  (8224, 44957, 4, [24675, 221224, 536617, 2138273, 13664, 1159200, 2368548, 43568, 5255264, 205600, 2171170, 10664, 1319088, 4728868, 4204896, 2761760, 10928, 533556, 401704, 1058400, 174176, 25776, 4204588, 303141, 340016, 794668, 10418, 25125, 6332452, 3809312, 3186721, 536626, 352292, 1452064, 534064, 1253416, 534578, 5267496, 2171172, 74022, 534052, 9004, 307248, 110640, 1221152, 3187232, 3154465, 1057576, 1061664, 8549, 8749, 10342, 11104, 13104, 13616, 13872, 24630, 25132, 43108, 74034, 107044, 156256, 270437, 271712, 287792, 417888, 533044, 1056822, 1057061, 1057200, 1057321, 1057448, 1058096, 1058854, 1058866, 1059424, 1059616, 1060905, 1073187, 1073249, 1074336, 1093680, 1122348, 1319208, 1321000, 1351713, 1351728, 1351776, 1450024, 1581097, 1581106, 1581108, 1583138, 1583140, 1583152, 2138660, 3219490, 6299940]),
  (12288, 12138, 3, [536617, 405576, 13664, 210432, 537346, 339973, 5255264, 1061512, 12374, 5255174, 110640, 209410, 340016, 12952, 4501508, 1093904, 13573, 1060948, 339971, 537348, 536850, 78868, 4731396, 274968, 1159200, 537360, 275088, 1061416, 339974, 274721, 1061125, 536604, 406272, 1126434, 79364, 12594, 12822, 12828, 13062, 13616, 13844, 13872, 77846, 78342, 110612, 274508, 274514, 274784, 274956, 307248, 339986, 536626, 537136, 1060899, 1060914, 1060940, 1061382, 1061664, 5255684]),
  (32784, 34231, 4, [4292690, 4509712, 164248, 2147345, 99664, 43568, 110640, 622617, 165938, 5013528, 4292660, 98453, 1736724, 2657296, 2146452, 1343537, 2132498, 689232, 303760, 51219, 2138260, 1351760, 1093904, 184344, 1216536, 6324498, 1343507, 165424, 164498, 3186960, 1081395, 182352, 5013584, 1082641, 3182612, 319568, 688212, 4232240, 311378, 57492, 569364, 4231190, 34356, 2138644, 54416, 6328340, 3710992, 38962, 819856, 2662928, 1093680, 626708, 32947, 2135060, 4752912, 628752, 4227612, 33941, 45456, 53270, 53276, 110612, 164374, 165072, 166992, 169232, 171024, 185360, 307248, 558612, 561180, 689172, 692242, 819282, 827920, 1081398, 1085490, 1089620, 1093652, 1213488, 1351728, 1605716, 1613844, 4292630, 4751442]),
  (262208, 23687, 4, [917601, 2900544, 329288, 296160, 319568, 5570625, 348256, 405576, 2368577, 393936, 6557888, 5013576, 266318, 5513288, 2363586, 4460752, 327763, 394832, 1329248, 4593728, 3408068, 933968, 1378376, 2362434, 1343588, 2361538, 1368128, 295110, 263251, 819282, 401484, 4466760, 413776, 819276, 6553921, 4497728, 1343564, 411744, 1376332, 418368, 1351760, 802898, 2368068, 3416640, 7078208, 265410, 270437, 271176, 274508, 274514, 286802, 303204, 313410, 327758, 346178, 402528, 404544, 417888, 1319496, 1335392, 1351776, 3409985, 3410496, 5013584, 6562112, 7602241]),
  (1040, 32454, 4, [5244208, 543888, 99664, 2147345, 4523152, 2376722, 1059920, 2167828, 525906, 4202000, 3279888, 5149, 1235, 3179537, 591122, 1049750, 271536, 2657296, 11856, 13844, 1082420, 6358034, 525876, 410672, 148760, 533556, 394832, 21777, 2171924, 17683, 7320, 4232240, 13648, 197784, 525593, 5426, 21523, 1565, 132630, 4817936, 34356, 1049809, 287792, 1057968, 590876, 689232, 13872, 165424, 197660, 721940, 136722, 171024, 4752912, 103568, 134352, 1049756, 2231314, 169232, 296112, 78868, 5267, 5654, 21554, 25776, 54416, 70678, 103444, 152600, 165072, 166992, 185360, 201808, 394448, 525490, 534036, 541842, 543762, 558228, 558612, 656434, 689172, 1049747, 1049749, 1049778, 1057940, 2135060, 4721682]),
  (4718592, 25256, 4, [5064704, 4818432, 4719440, 4886530, 4724832, 4719784, 5112192, 5791752, 4739712, 4721922, 5767940, 5013576, 6950976, 4763652, 5013528, 4850818, 5963780, 5767265, 4728868, 4784180, 4719768, 7864592, 4730112, 5791746, 5963808, 4981057, 5013516, 7078032, 6883344, 6947872, 6820368, 4751442, 4724784, 7864896, 7086088, 5832740, 6824992, 6849040, 5776128, 4719252, 6963328, 4802562, 7094288, 4988940, 5013584, 8011776, 4729090, 4724802, 4718748, 4723220, 4723344, 4724816, 4726828, 4735002, 4739202, 4739216, 4752912, 4755476, 4817936, 4870146, 5021700, 5767212, 5767220, 5783562, 6818832, 6849552, 6852624, 7078208, 7080000]),
  (2176, 9821, 3, [215424, 404608, 19168, 530817, 2230465, 334464, 7368, 2885792, 2474, 543874, 530818, 149712, 403586, 10928, 530577, 2361538, 10418, 7320, 396418, 2230418, 2770, 6298, 6346, 6531, 6802, 10627, 10658, 18610, 19078, 134352, 150672, 268482, 333954]),
  (1048584, 51292, 4, [1068296, 1344264, 5244425, 1232904, 5636108, 1054745, 1671177, 1061512, 1386504, 1573260, 1246344, 1573272, 3211402, 5251656, 5242910, 1253416, 1638442, 1212457, 5791752, 7356426, 1605657, 1573034, 5390376, 3149962, 1216536, 1605708, 1054731, 3409930, 5783562, 1053322, 3150346, 1054796, 3219465, 1180700, 1067052, 3194892, 1054733, 1067050, 1124364, 1376270, 1597452, 1581336, 1057176, 1180685, 1378314, 1049900, 3280905, 1052715, 1049292, 3277836, 1059081, 1115276, 1061016, 1581084, 1060905, 1054762, 1048734, 1049133, 1049230, 1049388, 1049629, 1049756, 1050156, 1050651, 1050670, 1050701, 1052699, 1052701, 1052702, 1052826, 1053198, 1054734, 1054746, 1056924, 1057192, 1057321, 1057324, 1057448, 1057545, 1058829, 1058889, 1059112, 1060877, 1060892, 1060940, 1061388, 1065006, 1069070, 1069098, 1081900, 1114158, 1114254, 1116236, 1204236, 1228812, 1246220, 1319496, 1321000, 1343532, 1343564, 1344012, 1384460, 1384488, 1450024, 1573020, 1581324, 1605660, 3154441, 3182604, 3213324, 3285128, 3293196, 3678472, 5267496]),
  (1048577, 39343, 4, [3410433, 5263393, 5570625, 1048789, 1573537, 1671177, 1054745, 5244425, 3195905, 3215489, 1343507, 3155009, 1057925, 1343537, 1059331, 1198085, 1212457, 1442309, 5570565, 1591361, 1583361, 5767241, 1069317, 5263363, 3277345, 1155329, 1082641, 1049749, 1049809, 1343525, 3219465, 1605657, 3280905, 1060899, 1074433, 1213445, 1105925, 1126403, 1057157, 1054733, 5767937, 5243653, 1310821, 1574993, 1384451, 1054731, 1049133, 1054739, 5767265, 1059081, 7341065, 1573041, 1061125, 1114189, 7344161, 3179537, 3408161, 3150097, 3294209, 1049629, 5767209, 3186721, 1049385, 1049881, 1050125, 1052699, 1052701, 1052715, 1056845, 1057321, 1058053, 1058889, 1060877, 1060905, 1061249, 1073249, 1081397, 1126405, 1384705, 3150113, 3154081, 3154441, 3154465, 3178761, 3178769]),
  (65538, 38924, 4, [197251, 345346, 2167874, 4308995, 4292690, 209410, 101122, 98406, 720946, 1638442, 2165314, 4392966, 851994, 328838, 90150, 1115270, 1126403, 7406594, 7413762, 870402, 352262, 333890, 2171170, 1114282, 6358034, 4409346, 1151010, 591122, 74034, 86114, 327763, 2171154, 206854, 118914, 339971, 4916226, 213034, 196762, 4259990, 98694, 1120262, 4270086, 1376390, 116802, 336131, 6359058, 98451, 333954, 3213322, 3215394, 3211426, 1386498, 593970, 2179234, 2164874, 1378314, 331795, 1150982, 331846, 102450, 71750, 65970, 4392066, 67738, 69718, 70678, 71174, 72198, 72322, 73782, 76294, 77846, 77874, 78342, 83982, 98706, 99078, 104454, 116742, 196638, 198802, 202770, 221218, 339986, 348166, 348226, 628738, 725010, 1118339, 1124358, 1146918, 1384454, 5316614]),
  (6291456, 24941, 4, [6424864, 6556680, 6341128, 6373536, 6557888, 6422666, 6329376, 6332736, 7475712, 7618816, 7414784, 7406594, 7356426, 6359616, 6308114, 6296084, 7864896, 6358034, 6359556, 7348800, 6328340, 6557840, 6357140, 6963328, 6324498, 7094288, 7405633, 6561924, 6553921, 6359106, 6950976, 6365220, 6324748, 6561804, 6427650, 7344148, 7471620, 7078032, 7405604, 6299788, 6359058, 7078208, 7356673, 6818832, 6324756, 6332676, 6332932, 6340626, 6365700, 6438922, 6555713, 6562112, 6819984, 6832272, 6849040, 6852624, 6883344, 7086088, 7341074, 7344644, 7413762, 7472160, 7487496, 7487520, 7602188, 7602241, 7995424]),
  (1025, 5951, 3, [4490497, 550401, 2233353, 525641, 4199555, 2147345, 689281, 5244425, 1057925, 2368577, 3195905, 5149, 3155009, 13573, 1074433, 1058053, 132365, 558225, 525593, 3277833, 525649, 1565, 1082641, 3294209, 33941, 1049629, 1180685]),
  (1048577, 45029, 4, [3410433, 5570625, 1671177, 5244425, 5263393, 1054745, 3155009, 1069317, 3195905, 1573537, 1057925, 1198085, 1057157, 1048789, 1049809, 1320963, 5767937, 5263363, 1212457, 1343537, 1376325, 1082641, 1343507, 1049009, 1073249, 1591361, 1384451, 3280905, 1059331, 3149969, 3215489, 7405633, 3179537, 1081395, 1057411, 1343525, 1155329, 5767265, 1126403, 1573041, 1054731, 1049133, 1058053, 1105925, 1605657, 3186721, 1049747, 1054733, 3219465, 5767241, 1052723, 1049749, 1583361, 7344161, 1574993, 1058889, 3154441, 1581601, 1050651, 1060905, 7356673, 3150097, 3178769, 1048755, 1048877, 1049385, 1049629, 1049881, 1050125, 1050701, 1052699, 1052701, 1052715, 1053073, 1054739, 1056845, 1057321, 1058829, 1059585, 1060877, 1060899, 1061249, 1073187, 1081397, 1082389, 1089797, 1114189, 1122317, 1126405, 1146893, 1310821, 1319009, 1351713, 3154081, 3154465, 5243173, 5243405, 7340553, 7341065, 7356449]),
  (132096, 30924, 4, [394536, 171264, 394757, 2233353, 689281, 3279888, 1213984, 722180, 210432, 1205376, 2761760, 1246344, 396418, 404608, 689232, 197784, 4916226, 4332546, 664836, 165424, 6947872, 148995, 152600, 132630, 1180700, 722192, 140896, 1190916, 3279876, 4850818, 148760, 419072, 201808, 1180824, 2245666, 410672, 402528, 1180685, 6427650, 165125, 3277836, 4392066, 1189408, 222464, 197660, 136722, 6425602, 1213956, 721940, 403008, 132365, 138320, 152848, 157216, 165072, 165396, 166992, 169232, 171024, 183312, 185360, 198150, 206084, 206340, 394386, 402720, 418848, 656434, 689172, 1181189, 1197096, 1213488, 2231314]),
  (6, 21079, 3, [4202886, 1052166, 98406, 328838, 12374, 1359878, 718, 4392966, 266318, 315398, 5246998, 18478, 17166, 295110, 5242910, 21254, 1049750, 1055238, 10886, 8790, 1115270, 4270086, 1067046, 24966, 19078, 5255174, 352262, 66126, 331846, 24726, 1120262, 118790, 72198, 90150, 81966, 339974, 4231190, 348166, 1319046, 24630, 1049230, 2254, 1376270, 1069070, 726, 1114254, 69718, 5654, 670, 2758, 4638, 8854, 12822, 13062, 21006, 25222, 32982, 51718, 53270, 66190, 68230, 70678, 71174, 71750, 73782, 76294, 77846, 78342, 83982, 84102, 90374, 98950, 99078, 104454, 156166, 1052702, 1054734, 1061382, 1101830, 1114158, 1116174, 1124358, 1126406, 1146918, 1335302, 1376390, 4194462, 4259990]),
  (262208, 28943, 4, [917601, 2900544, 296160, 329288, 393936, 5570625, 405576, 348256, 5013576, 6557888, 319568, 2368577, 1368128, 2363586, 2362434, 295110, 4460752, 1311308, 333890, 1376332, 274502, 327763, 311378, 6553921, 5513288, 4497728, 7602241, 263251, 4593728, 1376356, 271952, 4466760, 1329248, 272451, 286802, 411744, 413776, 2361538, 3408068, 401484, 266318, 1343564, 403008, 5013584, 1378376, 1351760, 303204, 1343588, 3408452, 4982849, 418368, 1311428, 265410, 268362, 268482, 270437, 271176, 274508, 274514, 295122, 327758, 402528, 403552, 417888, 821314, 1319009, 1319496, 1335392, 1351776, 2368068, 3410496, 6555713, 6562112]),
  (144, 46341, 4, [20944, 393936, 164248, 524977, 4523152, 2166929, 3801232, 1048789, 543888, 1573272, 1049809, 7320, 98453, 525468, 2146452, 530577, 12952, 303760, 2138260, 197784, 24978, 726, 4194462, 3408018, 6557840, 4194972, 10928, 6357140, 25776, 3416208, 164498, 65970, 2367634, 10418, 1049009, 57492, 24726, 4211090, 3149969, 4739216, 917650, 2230418, 1049747, 1573042, 275088, 1057176, 1180824, 271536, 134352, 1235, 98705, 4719252, 41648, 103568, 558225, 41620, 1061016, 2707, 4499, 4762, 5267, 6298, 6802, 7314, 7376, 8626, 8854, 10898, 12690, 12946, 19602, 32982, 33430, 33941, 45456, 65939, 98706, 274578, 296112, 307344, 394386, 524698, 525490, 528786, 557716, 558228, 1048734, 1049749, 1049750, 1049778, 1052819, 1052826, 1053073, 1056918, 1057940, 1061010, 1061264, 1573018, 3149970, 3154068, 4198610, 4199570, 4723344]),
  (16386, 40378, 4, [24675, 345346, 544842, 4308995, 543874, 2376722, 5791746, 180866, 2146498, 315398, 5783562, 18478, 4212762, 90150, 4211090, 1359878, 942082, 870402, 352262, 1067046, 148995, 21254, 20531, 21763, 4409346, 21523, 6308114, 86114, 311378, 51219, 21778, 24966, 118914, 1066146, 213034, 147486, 21006, 17166, 19203, 24978, 182278, 3163170, 4219266, 286802, 1067050, 545410, 811026, 5263363, 49798, 24630, 24754, 6439042, 84042, 20510, 1101830, 51718, 4870146, 4866178, 4378626, 3162274, 1335302, 1069098, 84354, 17586, 18610, 19602, 24726, 25222, 53270, 81966, 83982, 84102, 87170, 90374, 116742, 151578, 282706, 348166, 417798, 541842, 543762, 741378, 933906, 4407426]),
  (1048608, 48581, 4, [1376672, 5244208, 1213984, 1460256, 5263393, 1055520, 1573537, 5963808, 3424292, 1159200, 1212457, 5255264, 1638442, 5267496, 1114282, 1573041, 1574962, 1082420, 1573476, 1073249, 3163170, 3182626, 3211556, 1054770, 1066146, 1343537, 1583152, 1051236, 1329248, 5252384, 1573034, 1221152, 3148324, 1060899, 1575012, 1583138, 1343588, 1126434, 7344161, 1058400, 1085490, 1452064, 3809312, 3162274, 5767220, 5832740, 1057968, 1067046, 1081395, 1310821, 1213488, 1093680, 1057576, 3179556, 3215394, 1151010, 1376300, 1056931, 1189408, 1052715, 1061416, 1067052, 1049654, 1049778, 1050156, 1050670, 1056813, 1056822, 1057061, 1057321, 1057324, 1057441, 1058854, 1058866, 1059112, 1059364, 1059616, 1060905, 1060914, 1069091, 1069098, 1073187, 1073189, 1073314, 1074336, 1081397, 1081398, 1090084, 1114158, 1146918, 1146924, 1319208, 1335332, 1343525, 1351713, 1351728, 1450024, 1581097, 1581601, 1583140, 3187232, 3219490, 3285536, 3416097, 5243173]),
  (8200, 21094, 3, [2892040, 2171401, 221224, 25416, 405576, 548892, 536617, 1061512, 1386504, 12952, 401704, 536604, 4204588, 5251656, 5513288, 4203148, 6561804, 2236684, 274968, 1253416, 4726828, 5791752, 3285128, 1384488, 4466760, 1061416, 7086088, 401484, 1061016, 1060905, 3219465, 5267496, 1597452, 1057576, 1321000, 221196, 335916, 8749, 8860, 9004, 12828, 25132, 90156, 271176, 274508, 274956, 336396, 794668, 1057321, 1057324, 1060877, 1060892, 1060940, 1061388, 1122317, 1122348, 1124364, 1204236, 1319436, 1319496, 1319688, 1581084, 2171404, 2368012, 3285004, 3416584, 4988940, 5775400, 6300172, 7348744]),
  (8194, 18555, 3, [24675, 4202886, 5791746, 537346, 2171170, 403586, 534578, 942082, 1386498, 3416082, 1583122, 4219266, 1059331, 339971, 10886, 2171154, 286802, 3416194, 24966, 536850, 10883, 10418, 352262, 74034, 1583138, 24978, 1126403, 1060995, 12946, 274818, 24726, 1384451, 76546, 1061506, 3154082, 90150, 339974, 1126434, 1319046, 274691, 2367634, 352514, 536626, 24630, 811026, 4729090, 8611, 533266, 10898, 8854, 10627, 10658, 12579, 12594, 12690, 13062, 24754, 25222, 73782, 74022, 90374, 156290, 274578, 336131, 339986, 417798, 1056931, 1057411, 1060914, 1073190, 1073314, 1319058, 1320963, 1335302]),
  (12, 47827, 4, [196685, 5636108, 2164876, 2244876, 4227117, 2363916, 718, 813, 6299788, 852012, 4194972, 548892, 544796, 197660, 18478, 33228, 10317, 5149, 266318, 1049900, 5242910, 4204588, 794668, 2236684, 1573260, 147486, 17166, 1565, 5013516, 116748, 3148812, 1101836, 1114254, 1069070, 327758, 3162380, 525468, 1376332, 329228, 9004, 6222, 1054733, 401484, 4988940, 1115276, 4194462, 536604, 66126, 1376270, 670, 8525, 8860, 12828, 25132, 33436, 53276, 65694, 66716, 81966, 83982, 90156, 98333, 98860, 98956, 100428, 196638, 221196, 274508, 335916, 561180, 590876, 1048734, 1048877, 1049388, 1050701, 1052701, 1052702, 1056845, 1060877, 1060892, 1081373, 1085468, 1114158, 1114189, 1116236, 1122317, 1180685, 1212444, 1245197, 1246220, 1253388, 1318956, 1318988, 1343564, 1344012, 1376300, 1449996, 1581100, 1581324, 1597452, 1605660, 1605708, 1638444, 3178764, 3179020, 3212300, 5767196]),
  (294912, 160, 1, [301096, 5013528, 829441, 4501508, 819276, 5013516, 5013576]),
  (16386, 45449, 4, [24675, 544842, 2146498, 4308995, 180866, 5783562, 543874, 942082, 1359878, 345346, 2245666, 4212762, 147486, 6308114, 5791746, 348166, 5263363, 2376722, 24630, 412674, 17683, 1066146, 286802, 18478, 21254, 1101830, 24726, 148995, 213034, 870402, 156290, 83982, 84354, 19203, 20531, 315398, 3163170, 4212995, 3162274, 221218, 25222, 86114, 21763, 153090, 6438922, 51219, 2179234, 149554, 417798, 4378626, 17586, 18610, 18658, 19078, 19602, 20510, 20690, 20755, 21523, 21778, 24754, 24966, 24978, 53270, 82310, 84042, 84102, 87170, 90371, 116742, 151578, 213006, 215046, 413714, 543762, 544850, 741378, 811026, 933906, 1067022, 1069091, 1069098, 1073286, 1335302, 2244754, 4211090, 4219266, 4407426, 4409346, 4866178, 4870146, 4931586, 6439042]),
  (12, 55533, 4, [2164876, 196685, 2244876, 548892, 5636108, 4227117, 813, 2363916, 852012, 33228, 1573260, 18478, 4194972, 5149, 266318, 544796, 66126, 6299788, 5013516, 4726828, 1376270, 5242910, 3148812, 1054796, 10317, 1069070, 4227612, 17166, 1565, 155916, 1573020, 3194892, 718, 401484, 20510, 2254, 164109, 819276, 4204588, 2236684, 8525, 147486, 196638, 1054733, 2368012, 3162380, 1180685, 100428, 794668, 1597452, 6222, 4194462, 1376332, 4988940, 180252, 3293196, 1049629, 1049756, 4718748, 1376300, 1054734, 116748, 536604, 2146828, 274956, 670, 4638, 8860, 12828, 21006, 33436, 53276, 65694, 67726, 98333, 274508, 561180, 1048734, 1048877, 1049388, 1049900, 1050670, 1050701, 1052701, 1052702, 1053198, 1056813, 1056845, 1056924, 1058829, 1060892, 1061388, 1065006, 1067022, 1081373, 1085468, 1114158, 1114189, 1116174, 1116236, 1122317, 1146956, 1204236, 1212429, 1212444, 1245197, 1253388, 1318956, 1318988, 1319436, 1343532, 1384460, 1449996, 1581084, 1581100, 1581324, 1605660, 1605708, 1638444, 3154060, 3408396, 5767196, 7602188]),
  (4097, 10516, 3, [2363681, 530817, 2233353, 741377, 4199555, 339973, 536617, 399363, 2166929, 3215489, 5149, 1126403, 13573, 21763, 21523, 530577, 339971, 1054739, 6171, 1061125, 1060899, 3150097, 1060905, 331795, 152833, 274691, 1054731, 5267, 6291, 6531, 12579, 69779, 152579, 274721, 1052819, 1052977, 1118339, 3149969]),
  (1040, 47713, 4, [5244208, 4202000, 4523152, 99664, 197784, 11856, 543888, 3279888, 2171924, 2147345, 410672, 525906, 132630, 263251, 1059920, 2135060, 13648, 2376722, 1049654, 2769936, 17683, 25776, 7341074, 525876, 5149, 78868, 1049750, 148760, 165424, 2657296, 1180824, 558612, 558225, 525593, 5426, 2167828, 287792, 525649, 271536, 1213488, 1049756, 4232240, 21777, 152600, 394832, 591122, 296112, 656434, 3277844, 201808, 1235, 5267, 5395, 5654, 7314, 7320, 7376, 7698, 9780, 13616, 13872, 17586, 21523, 21778, 33941, 54416, 70678, 134290, 134352, 136722, 138320, 150672, 152848, 165072, 166992, 169232, 171024, 183312, 394386, 394448, 525490, 541842, 543762, 558228, 623636, 689172, 689232, 1049747, 1049749, 1049778, 1049809, 1057940, 1213460, 2231314, 4199570, 4201490, 4719792, 4752912]),
  (1048577, 51723, 4, [3410433, 1054745, 1048789, 5244425, 1671177, 5263393, 5570625, 1343537, 1049809, 3195905, 1573537, 3215489, 1212457, 1126403, 5767265, 5570565, 1198085, 1074433, 1583361, 1591361, 5263363, 1384451, 3155009, 1069317, 1057925, 7405633, 1442309, 1213445, 1057157, 3277345, 1605657, 3186721, 3293217, 3277833, 1061249, 1155329, 1574993, 1573145, 1573265, 1105925, 1228805, 1181189, 1343507, 1059331, 1049133, 1060995, 1057411, 1114501, 1052715, 3154465, 3178769, 1058889, 3154441, 1048755, 1048877, 1049381, 1049629, 1049747, 1049749, 1050125, 1050701, 1052699, 1052701, 1052723, 1053073, 1056813, 1056845, 1056931, 1057321, 1057441, 1058053, 1058829, 1059585, 1060877, 1060899, 1060905, 1061125, 1073187, 1073189, 1073249, 1073413, 1081373, 1081397, 1082389, 1089797, 1114189, 1122317, 1126405, 1155077, 1212429, 1310821, 1319009, 1343525, 1384705, 1581097, 1581321, 1581601, 1581825, 3149969, 3154081, 3219465, 3416097, 5242925, 5243173, 5243405, 5767937, 7340321, 7356449]),
  (8224, 65771, 4, [24675, 13664, 2761760, 221224, 2138273, 536617, 10664, 174176, 5255264, 2368548, 43568, 4300836, 534578, 1159200, 90150, 401704, 533556, 287792, 340016, 10928, 1583152, 4204588, 2171170, 1073249, 205600, 74034, 303141, 25776, 4728868, 110640, 1221152, 1253416, 4726828, 1061416, 1384488, 1583138, 3187232, 6299940, 10658, 4204896, 1060899, 1452064, 5252384, 534052, 3678752, 24630, 1319088, 13616, 2138660, 25125, 1060905, 303204, 5267496, 1384736, 3186721, 1093680, 12594, 10342, 1351728, 3809312, 1057576, 274784, 3154082, 1074336, 1321000, 9001, 335916, 8493, 8549, 8626, 8749, 9004, 9060, 25132, 43556, 73782, 74022, 74284, 77874, 90156, 271712, 274721, 352292, 533044, 794668, 1056813, 1056822, 1056869, 1056946, 1057061, 1057068, 1057200, 1057321, 1057324, 1057968, 1058096, 1058854, 1059112, 1059364, 1059424, 1059616, 1061153, 1061168, 1061664, 1073189, 1073190, 1073196, 1089573, 1122342, 1122348, 1126434, 1318956, 1335332, 1581097, 1581100, 1581106, 1581108, 1581601, 1583140, 2171172, 2171428, 3154081, 3154465, 3154980, 3416097, 3416100, 3416352, 5316644, 7348512]),
  (65538, 52957, 4, [197251, 7406594, 4292690, 101122, 2167874, 4308995, 328838, 98579, 2171170, 345346, 1638442, 720946, 98406, 2165314, 86114, 1126403, 339974, 1378314, 1384451, 209410, 591122, 4392966, 3215394, 65970, 327763, 196762, 76546, 202242, 4270086, 1115270, 870402, 4931586, 331846, 2171154, 2164874, 104454, 738306, 4261970, 76294, 206854, 213034, 327758, 352262, 1151010, 339971, 7413762, 74022, 331795, 851994, 98694, 628738, 90150, 4409346, 4261010, 1386498, 66126, 67726, 67738, 68230, 69718, 70678, 71174, 71750, 71826, 72198, 73782, 77846, 77874, 78342, 81966, 82310, 83982, 84102, 90371, 90374, 98358, 98482, 116742, 118790, 196638, 197654, 198150, 198802, 202770, 213006, 215046, 218114, 221190, 221218, 331858, 339986, 346178, 348166, 348226, 352514, 725010, 1114158, 1116174, 1120262, 1122342, 1124358, 1126406, 1146918, 1150982, 1384454, 2179234, 3213322, 5316614, 6359058]),
  (68, 19877, 3, [196685, 66404, 2236996, 12374, 33228, 98406, 726, 174148, 1048789, 10317, 1573476, 34918, 1120324, 2138436, 295110, 688212, 718, 1376325, 819276, 1054796, 3215428, 1311428, 1605708, 3148356, 331846, 1060948, 1343588, 8790, 2254, 1605716, 328268, 1060940, 10342, 3408452, 303204, 66126, 274502, 1146980, 2758, 6222, 32982, 43108, 67662, 68166, 69718, 98390, 100422, 100428, 274508, 327758, 401484, 1049292, 1059396, 1114189, 1116236, 1311308, 1343564, 1376332, 1376356, 2165316, 2368068]),
  (32784, 59215, 4, [164248, 319568, 99664, 2147345, 4509712, 4292690, 4292660, 688212, 2132498, 165938, 622617, 1216536, 3179537, 5013528, 3182864, 41648, 1343507, 2657296, 1082420, 2138260, 102450, 43568, 1343537, 98705, 6324498, 827920, 4755476, 184344, 2146452, 51219, 295122, 4232240, 98453, 4227612, 2662928, 1093904, 57492, 307344, 3710992, 4817936, 34356, 628752, 164498, 110612, 819282, 6328340, 303280, 1081395, 165424, 32947, 1605716, 560208, 1089620, 3186960, 171024, 110640, 1093680, 164374, 103568, 1351760, 303760, 692242, 169232, 98579, 296112, 819856, 33430, 33941, 38962, 41524, 45456, 49362, 53270, 53276, 54416, 98358, 98451, 98482, 99476, 103444, 165396, 170002, 307248, 557714, 557716, 558228, 558612, 561180, 561304, 569364, 623636, 626708, 689172, 1081398, 1082389, 1085468, 1089588, 1093652, 1213460, 1613844, 2134290, 2135060, 3182610, 4231190, 4292630, 4751442, 6328338, 6329360]),
  (4718592, 35229, 4, [5064704, 4818432, 4719440, 4886530, 4724832, 4719784, 5112192, 4739712, 5791752, 4721922, 5767940, 5013528, 5013576, 6950976, 4850818, 4728868, 4763652, 5767265, 5963780, 4730112, 4784180, 4719768, 5791746, 7864592, 5963808, 4981057, 7078032, 6883344, 6947872, 5832740, 4931586, 7086088, 5013516, 4751442, 4724784, 7864896, 7880712, 6824992, 5776128, 6849040, 4719252, 6963328, 4866178, 7094288, 4802562, 4729090, 5013584, 5767937, 8011776, 4719762, 4721682, 4723220, 4724754, 4724802, 4735002, 4739202, 4739216, 4751388, 4752912, 4755476, 4870146, 5767196, 5767220, 5783562, 6818112, 6818832, 6832272, 6849552, 6852624, 7078208, 7872544]),
  (147456, 41638, 4, [414464, 741377, 2245153, 221224, 215424, 182277, 1460256, 2244876, 3817600, 1232904, 180866, 1205376, 942082, 148760, 148995, 189056, 942084, 4409346, 156290, 675920, 182352, 2769040, 1198085, 184344, 1228805, 213034, 147486, 3294240, 3294216, 182278, 410672, 411744, 933968, 1197096, 413776, 6963328, 1728516, 180432, 149554, 419328, 156420, 148229, 418560, 222464, 152833, 4870146, 4866178, 4378626, 149712, 3293217, 155916, 2245666, 419072, 418368, 150672, 152579, 152600, 153090, 156166, 156256, 157216, 180246, 180742, 181392, 183312, 184338, 213006, 218114, 221218, 410642, 412674, 413714, 417798, 672786, 738306, 741378, 933906, 2244754, 2769936]),
  (520, 17768, 3, [795, 6341128, 329288, 22056, 5244425, 25416, 2363916, 2171401, 1344264, 5251656, 1344012, 2171404, 813, 3150346, 274968, 3179020, 336396, 17166, 1565, 4203148, 1049292, 4638, 5660, 8749, 8860, 9004, 12828, 21006, 33436, 66126, 66190, 98860, 271176, 274956, 328268, 329228, 1049133, 1049230, 1049388, 1050125, 1053198, 1057293, 1057356, 1081900, 1311308, 1319436, 1319496, 1319688, 2146828, 2368012, 3150348, 3154441, 3408396, 3416584, 4227612, 6300172]),
  (32772, 64773, 4, [4358916, 819844, 182277, 4227117, 628740, 3182852, 98406, 33228, 2132516, 4292660, 688212, 315398, 49798, 122885, 174148, 1359878, 2138436, 1148164, 1744900, 1082420, 5013516, 2138260, 4763652, 1150982, 4755476, 2146452, 4501508, 98453, 1105925, 34918, 4227612, 98693, 1343588, 1736724, 57492, 295110, 3194892, 110612, 6328340, 164109, 819276, 303141, 1343564, 1605716, 827908, 1089620, 1213445, 100428, 182278, 6324756, 164374, 1228805, 1093892, 57988, 1213956, 1368068, 116748, 180742, 1089797, 1101836, 4817412, 33430, 33436, 33941, 41349, 41524, 43556, 51718, 53276, 98333, 98358, 98390, 98454, 98460, 98860, 98956, 99078, 100422, 104454, 106548, 109060, 118790, 320004, 561180, 569364, 626708, 1081373, 1081389, 1081397, 1081398, 1081900, 1082124, 1082389, 1082629, 1085462, 1085468, 1089588, 1093652, 1101830, 1146893, 1146924, 1146956, 1146980, 1155077, 1155332, 1159172, 1212429, 1212444, 1236996, 1344012, 1351716, 1605660, 1613844, 1614340, 1671180, 2138644, 3179020, 3182604, 3186708, 4292630, 4751892]),
  (2113536, 8390, 3, [2179393, 2704392, 2900544, 6373536, 6341128, 2245153, 2146498, 2376722, 2244876, 3424292, 2146452, 6438922, 6308114, 3293217, 2146828, 3162274, 2245666, 3162380, 3194892, 2179234, 3163170, 3293196, 3294209, 3294216, 7356426, 7487496]),
  (516, 79613, 4, [4358916, 819844, 394757, 66404, 2236996, 2363916, 718, 1052166, 813, 2132516, 525876, 4194972, 4260485, 5767940, 21254, 6296084, 7686, 1311428, 180742, 8790, 624132, 1573476, 418308, 3148324, 6324756, 17166, 10885, 1565, 1442309, 25125, 2146828, 132630, 271877, 6359556, 726, 1181189, 57988, 76294, 3148356, 9004, 4270596, 2165316, 1049133, 4731396, 1060356, 328268, 2368068, 1581828, 8854, 1059334, 811524, 1051236, 2138644, 670, 5660, 8749, 9060, 9780, 10822, 10886, 12822, 12828, 13062, 25132, 25222, 25350, 25356, 41524, 43556, 66126, 66190, 71174, 74253, 74284, 74502, 78342, 79364, 98860, 99078, 107268, 156420, 164374, 172804, 188932, 205318, 270924, 320004, 336389, 336396, 337412, 340484, 402948, 533044, 1049230, 1049388, 1050125, 1050156, 1053198, 1055238, 1057293, 1057317, 1057324, 1057356, 1057414, 1059333, 1059364, 1061382, 1061388, 1081900, 1082124, 1082916, 1221124, 1311308, 1319436, 2138660, 2171404, 2171428, 2368012, 3150348, 3154444, 3179020, 3179044, 3408396, 3408452, 3416580, 4227612, 4236036, 4301316, 4727556, 4760068, 6300172, 6324748, 6332932]),
  (520, 4757, 2, [6341128, 329288, 22056, 1344264, 25416, 2363916, 5251656, 1565, 17166, 274968, 4227612, 2146828, 1344012, 3150348, 274956, 25132, 21006, 328268, 329228, 336396, 1057356, 1311308, 2368012, 3408396, 6324748]),
  (8448, 19905, 3, [13664, 25416, 2171170, 353536, 6332736, 2892040, 4202886, 10664, 307584, 2138436, 3678480, 1073540, 5529856, 401704, 24978, 1057157, 4219266, 1093904, 2236684, 3186960, 4497728, 13648, 274818, 1057576, 1057176, 74034, 1581336, 1073413, 5252384, 1059081, 8525, 9004, 9036, 24966, 155916, 271176, 274691, 274784, 287552, 1057192, 1057545, 1059112, 1093892, 1319208, 1319328, 1319688, 1581324, 3678472, 6562112]),
  (16386, 62355, 4, [24675, 544842, 2146498, 345346, 2376722, 4308995, 5791746, 18478, 315398, 49798, 1359878, 543874, 4212762, 942082, 352514, 870402, 116802, 148995, 24978, 4219266, 6308114, 4802562, 21254, 3163170, 86114, 21763, 24630, 1066146, 17683, 5263363, 2245666, 51219, 1069070, 811026, 4409346, 4211090, 2179234, 182275, 21523, 545410, 5783562, 20531, 19078, 4931586, 20510, 3162274, 19203, 1067046, 147486, 149554, 412674, 741378, 182278, 4870146, 21778, 118914, 24754, 24726, 151578, 6439042, 1335302, 802898, 180742, 90150, 1067050, 87170, 17586, 18610, 19602, 20690, 20882, 21650, 49302, 49362, 53270, 53394, 81966, 82310, 83982, 84102, 114822, 116742, 148530, 148626, 150658, 152579, 153090, 180246, 213006, 213034, 215046, 217091, 221190, 221218, 541842, 543762, 544850, 672898, 738306, 933906, 1067022, 1069091, 1073286, 1101830, 2244754, 4247570, 4378626, 4407426, 4739202, 4866178]),
  (147456, 50345, 4, [414464, 2245153, 221224, 215424, 741377, 2244876, 1232904, 3817600, 189056, 942082, 182275, 1460256, 149712, 1198085, 1205376, 180742, 6438922, 182277, 418308, 411744, 147486, 1728516, 184344, 675920, 3293217, 4378626, 156290, 4931586, 2245666, 933968, 2769040, 221444, 738306, 213034, 182352, 1228805, 148760, 410672, 4866178, 6963328, 933906, 5390376, 2245650, 152600, 180866, 183312, 410642, 182278, 152579, 413776, 4409346, 148626, 149554, 149650, 150672, 151578, 152848, 153090, 155916, 156166, 156256, 156420, 180246, 180252, 184338, 185360, 215046, 215170, 217091, 218114, 221190, 221218, 412674, 413714, 417798, 417888, 672786, 672898, 741378, 942084, 1204264, 1228812, 2244754, 2769936, 3294240, 4870146, 6439042, 7487520]),
  (520, 20080, 3, [1344264, 6341128, 329288, 22056, 98984, 2171401, 795, 5244425, 5251656, 25416, 813, 17166, 1565, 2146828, 1319688, 9004, 1049133, 329228, 328268, 1057576, 5660, 8749, 8860, 9001, 9036, 12828, 21006, 25132, 25356, 33436, 66126, 66190, 74284, 98860, 274956, 336396, 1049292, 1049388, 1050125, 1050156, 1057293, 1057321, 1057356, 1057545, 1081900, 1311308, 1319436, 1319496, 1344012, 2171404, 2368012, 3150348, 3154441, 3154444, 3179020, 3408396, 3416584, 4203148, 4227612, 5243405, 6300172]),
  (12, 20655, 3, [196685, 2244876, 2164876, 2363916, 4227117, 813, 5636108, 33228, 18478, 852012, 17166, 4204588, 718, 5242910, 4988940, 4194462, 4194972, 2236684, 266318, 329228, 3194892, 2146828, 6561804, 6324748, 4726828, 1376270, 3162380, 1049292, 66126, 6299788, 66190, 4227612, 8749, 21006, 25132, 74284, 81966, 98860, 327758, 328268, 335916, 336396, 1049133, 1049230, 1049388, 1050156, 1053198, 1057324, 1065006, 1081900, 1114158, 1311308, 1319436, 2368012, 3154444, 3408396, 4203148, 5242925, 5243405, 5767212, 6300172]),
  (2097664, 14161, 3, [2900544, 2171401, 2245153, 2691616, 6341128, 3410433, 2363916, 7475712, 2232850, 2165314, 6359616, 3277345, 7864896, 6296084, 6359556, 3150346, 3148356, 7348800, 2146828, 6324748, 7471620, 3408452, 2165316, 3285536, 7348744, 2138660, 6324756, 2171404, 2368012, 2368068, 3150348, 3154444, 3179020, 3408396, 3410496, 3416580, 3416640, 6300172, 6332932, 6365700, 7344644]),
  (131104, 3376, 2, [917601, 6424864, 394536, 2245153, 2761760, 1460256, 401704, 410672, 3277345, 205600, 156256, 3293217, 411744, 140896, 402720, 403552, 418848, 3285536, 3286048]),
  (524800, 14408, 3, [2900544, 852737, 2691616, 550401, 4719440, 4818432, 525876, 524977, 1573537, 525906, 3711488, 5767937, 1573476, 2892304, 7864896, 4723220, 5767940, 534052, 4817412, 537136, 4752912, 2662928, 534036, 534064, 795393, 827920, 3678752, 4719252, 4723344, 4727556, 4731396, 4760068, 5776128, 6820368, 6849040, 7873024]),
  (1048832, 30531, 3, [1068296, 5244208, 1344264, 3737856, 1376672, 1055520, 3182852, 1573260, 7618816, 5529856, 1148164, 3182864, 3211556, 3162380, 1583361, 7864592, 1123588, 1049009, 1074433, 1061264, 3186960, 7356673, 1059081, 1384736, 3678472, 3408161, 3678480, 3150097, 5252384, 1093904, 1049381, 1049388, 1049881, 1049900, 1052977, 1057037, 1057061, 1057068, 1057192, 1057200, 1057545, 1057576, 1058053, 1058084, 1058096, 1059112, 1059616, 1061168, 1061664, 1122565, 1319208, 1319328, 1319688, 1352448, 1384705, 1581324, 3148041, 3150113, 3178761, 3178764, 3416352, 7340321, 7340324]),
  (65792, 15975, 3, [2179393, 3737856, 852737, 109312, 1376672, 66404, 215424, 353536, 2171170, 345346, 101122, 205600, 2171154, 1155329, 3211556, 221444, 65970, 74034, 1123588, 76546, 213253, 352514, 98694, 1384736, 74022, 84354, 90374, 99078, 222464, 336131, 1114501, 1122565, 1384705, 2171172]),
  (5120, 15712, 3, [22056, 119936, 171264, 4199555, 2233353, 4202000, 6329376, 210432, 2167874, 7368, 7320, 5149, 5426, 4332546, 13573, 152600, 13648, 4232240, 54416, 201808, 6427650, 71174, 79364, 2135060, 103444, 5267, 5654, 5660, 7314, 13616, 13844, 13872, 21554, 70678, 4201490, 6329360]),
  (1056, 15822, 3, [1213984, 5244208, 296160, 22056, 13664, 4719784, 394536, 6329376, 525876, 2368548, 533556, 287792, 4232240, 25776, 1049654, 3163170, 410672, 1197096, 1049900, 4719792, 5252384, 271536, 296112, 13616, 1058400, 1082420, 9780, 13872, 140896, 148530, 157216, 402528, 402720, 418848, 534064, 1049778, 1050156, 1058096, 1058340, 1189408, 1213488, 3286048, 5375016, 7349280]),
  (12288, 26427, 3, [13664, 339973, 405576, 536617, 5255264, 537346, 210432, 1061512, 209410, 1060948, 12952, 1159200, 340016, 536604, 1126403, 13573, 13648, 5255174, 12374, 537348, 274502, 275088, 110640, 339971, 274968, 110612, 1061416, 1061125, 406272, 1060899, 1061016, 13616, 1060905, 339974, 340484, 1093680, 12594, 537136, 274784, 13844, 536850, 12579, 12690, 12822, 12828, 13062, 13074, 13104, 13872, 77846, 77874, 78342, 78868, 79364, 274508, 274514, 274578, 274721, 274956, 307248, 339986, 536626, 537108, 537360, 1060877, 1060886, 1060892, 1060914, 1060940, 1061010, 1061153, 1061382, 1061388, 1061664, 1093652, 1126405, 1126406, 1126434, 1159172, 5255684]),
  (4098, 85068, 4, [4199555, 399363, 544842, 4886530, 537346, 2167874, 299394, 2232850, 12374, 5255174, 545410, 209410, 3182626, 315398, 331846, 397338, 1151010, 5426, 20531, 4332546, 21763, 153090, 266318, 1054731, 530530, 339971, 1053322, 536850, 529170, 3150346, 5263363, 21254, 1118339, 1055238, 5246998, 4231190, 86114, 7686, 118914, 593970, 1120262, 1126403, 6346, 4724802, 6171, 628738, 1101830, 530818, 38962, 2363586, 339974, 4638, 274502, 102450, 268362, 71174, 87170, 348226, 1054739, 202242, 3215394, 136722, 118790, 5330, 5395, 5654, 6222, 6291, 7314, 7698, 13074, 20690, 20755, 20882, 21554, 21650, 21778, 37266, 69718, 70678, 70738, 72198, 72322, 77846, 102422, 104454, 104466, 152594, 201746, 274514, 282706, 331795, 331858, 333890, 339986, 348166, 529042, 530482, 530514, 537106, 544794, 544850, 544914, 1052702, 1052819, 1052826, 1053198, 1054734, 1054746, 1054770, 1060886, 1060995, 1061010, 1061382, 1061506, 1085462, 1085490, 1126406, 2363538, 3149970, 3182610, 4198610, 4199570, 4200530, 4201490, 4214930, 4247570, 4722770, 6296594, 7344146]),
  (257, 55785, 4, [4490497, 2179393, 2363681, 530817, 2132233, 4194785, 852737, 4213505, 525641, 813, 795, 13573, 1069317, 98691, 1155329, 21763, 1583361, 21777, 98705, 17683, 98693, 525593, 197381, 1049009, 6293825, 19203, 1073413, 8525, 5767937, 1058053, 525649, 336131, 7356673, 1573265, 10627, 3408161, 98579, 1122565, 1089797, 4403, 274691, 435, 6531, 8493, 8549, 8611, 9001, 12579, 41349, 90371, 148229, 165125, 213253, 528785, 795393, 1049381, 1052977, 1053073, 1057185, 1057569, 1059585, 1061249, 1081625, 1082629, 1082641, 1114501, 1384705, 1581321, 1581825, 2367809, 3148041, 3150097, 3150113, 3154185, 3178769, 5243173, 5243653]),
  (2097160, 16967, 3, [6556680, 2132233, 2171401, 6341128, 2704392, 2658440, 2164876, 2233353, 6422666, 3211402, 7356426, 3409930, 3194892, 3280905, 2146828, 2236684, 6324748, 3277836, 2164874, 3149962, 3150346, 3294216, 3219465, 3213324, 3154441, 3213322, 3277833, 2171404, 3148041, 3148812, 3178761, 3179020, 3212300, 3285004, 3285128, 7340553, 7341065, 7348744, 7487496, 7602188]),
  (8193, 32594, 3, [550401, 2171401, 829441, 24675, 2138273, 536617, 339973, 2368577, 122885, 10885, 339971, 3155009, 1073249, 1583361, 1320963, 1060899, 1105925, 271877, 1060995, 272451, 1073413, 303141, 1321473, 1384451, 1126403, 3186721, 1056931, 1089797, 274691, 8493, 8611, 8749, 8997, 12579, 25125, 25347, 41349, 90373, 270437, 270689, 271681, 274721, 795393, 1056813, 1057061, 1057185, 1057293, 1057321, 1057545, 1058309, 1061153, 1073187, 1073189, 1074433, 1089573, 1319009, 1351713, 1384705, 1581097, 1581321, 1581601, 1581825, 2367777, 2367809, 3154185, 3154441, 3154465, 3186945, 3416097]),
  (1048608, 98004, 4, [5244208, 1376672, 1213984, 5263393, 5255264, 1055520, 3424292, 5767220, 1573537, 3182626, 1638442, 1460256, 1114282, 1575012, 1573476, 1212457, 3277345, 1343537, 1074336, 1221152, 1253416, 1159200, 1573034, 1049654, 1066146, 3211556, 1054770, 1052977, 3163170, 1384488, 3187232, 1049900, 5375016, 1213488, 1574962, 1376356, 3211426, 1081397, 1351728, 3219490, 3809312, 1452064, 5963808, 1058854, 1581108, 1583152, 1583138, 1048877, 1067052, 3408161, 1058084, 1073189, 3179556, 1048755, 1049133, 1049381, 1049385, 1049388, 1049778, 1050156, 1050670, 1052715, 1054762, 1056813, 1056822, 1056869, 1056931, 1056946, 1057061, 1057065, 1057068, 1057185, 1057200, 1057317, 1057321, 1057324, 1057441, 1057448, 1057569, 1057572, 1057844, 1057968, 1058096, 1058340, 1058400, 1058860, 1058866, 1059364, 1060899, 1060914, 1061153, 1061168, 1061416, 1065006, 1067046, 1069098, 1073187, 1073190, 1073196, 1073314, 1081389, 1081395, 1081398, 1082916, 1089573, 1089588, 1089636, 1090084, 1093680, 1114158, 1122342, 1122596, 1126434, 1146918, 1146924, 1151010, 1189408, 1197096, 1205280, 1310821, 1318949, 1318956, 1319201, 1319328, 1335332, 1343525, 1343532, 1351716, 1376300, 1384484, 1384736, 1450024, 1466400, 1573041, 1581097, 1581100, 1581106, 1581601, 1583140, 3154082, 3154980, 3186724, 3285536, 3286048, 3416097, 3416100, 5242925, 5243173, 5251364, 5252384, 5316644]),
  (8193, 32943, 3, [550401, 24675, 2171401, 829441, 536617, 2138273, 2368577, 339973, 10317, 1074433, 10883, 1583361, 3155009, 303141, 10885, 25125, 272451, 1320963, 3186721, 1059331, 271877, 1060995, 1057411, 3154465, 8611, 3154441, 8493, 8749, 8997, 9001, 12579, 25347, 270437, 270689, 271681, 274721, 336389, 795393, 1056813, 1056845, 1056869, 1056931, 1057061, 1057185, 1057293, 1057321, 1057441, 1057545, 1057569, 1058309, 1058829, 1059333, 1059585, 1060899, 1060905, 1061153, 1073187, 1073189, 1073249, 1089573, 1318949, 1319009, 1321473, 1351713, 1581097, 1581321, 1581601, 1581825, 2367809, 3154081, 3154185, 3186945, 3219465, 3416097]),
  (294912, 13842, 3, [829441, 301096, 4490497, 296160, 1344264, 314880, 819844, 5013576, 1343507, 1359878, 303280, 1343537, 295110, 5013528, 1343525, 4501508, 819276, 320004, 5021700, 1351728, 307248, 303141, 5013516, 303204, 1343532, 296112, 827908, 1343588, 1344012, 1351776, 1352448]),
  (1049088, 40306, 3, [1213984, 3410433, 1344264, 5244425, 1055520, 3711488, 7475712, 1052166, 1053322, 5251656, 1061512, 1442309, 1573476, 1060416, 3148356, 1051236, 1450624, 1221152, 3148324, 1319688, 3277345, 1058400, 7348800, 5255684, 7471620, 3150346, 1321473, 1055238, 1181189, 3408452, 1057576, 7344644, 1049292, 1189408, 1213956, 1061416, 1352448, 3416640, 1049133, 1049230, 1049381, 1049385, 1049388, 1050125, 1050156, 1053198, 1057293, 1057317, 1057321, 1057324, 1057356, 1057380, 1057414, 1057420, 1057448, 1057545, 1057569, 1058309, 1058340, 1059333, 1059334, 1059364, 1059396, 1059424, 1059616, 1060356, 1061382, 1061388, 1061506, 1061664, 1081900, 1082124, 1082916, 1090084, 1189380, 1311308, 1319436, 1319496, 1344012, 1581604, 1614340, 3150348, 3154441, 3154444, 3154465, 3154468, 3179020, 3179044, 3187204, 3187232, 3285536, 3408396, 3416580, 3416584, 3678752, 5243405, 7340553, 7348744, 7873024]),
  (132096, 61934, 4, [171264, 2233353, 1213984, 394536, 689281, 722180, 404608, 2761760, 394757, 210432, 1246344, 1205376, 3279888, 664836, 148995, 202242, 410672, 148760, 4850818, 394832, 4332546, 6425602, 396418, 2245666, 3279876, 3277833, 197784, 3294216, 6947872, 132630, 1180824, 689232, 6427650, 165424, 419072, 197660, 721940, 412674, 1213488, 1181189, 403008, 136722, 222464, 150672, 1180685, 1246220, 171024, 722192, 2769936, 1190916, 4916226, 1189408, 1213956, 2231314, 7472160, 1229825, 140896, 157216, 134290, 138258, 138320, 148530, 150546, 152579, 152594, 152600, 153090, 165396, 183312, 197654, 201808, 218114, 394386, 410642, 418848, 419328, 656434, 672786, 672912, 689172, 738306, 1180700, 1205280, 1213460, 2233362, 2245650, 3277844, 3286048, 5375016]),
  (1064960, 25833, 3, [1068296, 1460256, 1232904, 1205376, 5263393, 3195905, 3424292, 7618816, 1069317, 1359878, 5791746, 1198085, 1073540, 5529856, 3163170, 5791752, 1368128, 7356426, 5390376, 5263363, 1067052, 1066146, 3194892, 1067050, 1073249, 1597452, 1101830, 1073413, 1728516, 1067046, 3162380, 7356673, 1105925, 1065006, 1067022, 1069070, 1069091, 1069098, 1073187, 1073189, 1073190, 1073196, 1073286, 1073314, 1074336, 1074433, 1101836, 1197096, 1204236, 1204264, 1205280, 1228805, 1228812, 1229825, 1335302, 1335332, 1335392, 3162274, 3293196, 3293217, 3294209, 3294216, 3294240, 5267496, 7356449, 7487520]),
  (2049, 4045, 2, [530817, 2230465, 829441, 4196427, 2132233, 399363, 10317, 1059331, 1583361, 10883, 2707, 1059081, 272451, 10569, 6291, 1320963]),
  (65540, 18410, 3, [66404, 196685, 4260485, 722180, 852012, 5963780, 2164876, 2171924, 628740, 4392966, 1148164, 328838, 1115270, 2171404, 4292660, 98406, 6357140, 3215428, 1255428, 4270596, 4784180, 196638, 624132, 6359556, 2165316, 1115276, 4270086, 66126, 67662, 74284, 98950, 100428, 197660, 198150, 206340, 328268, 721940, 1116174, 1116236, 1146980, 1638444, 3212300, 3213380, 4300836, 4301316, 4817412]),
  (98304, 20895, 3, [98984, 119936, 4818432, 116808, 4292690, 1671177, 101122, 98693, 99664, 4308995, 98579, 622617, 98406, 1148164, 103568, 624132, 122885, 116748, 104454, 1155329, 98694, 118914, 98453, 98333, 98390, 98451, 98460, 98691, 98705, 98706, 98950, 98956, 99078, 100422, 103444, 116742, 118790, 1146893, 1146956, 4816914, 4816916]),
  (262208, 50712, 4, [917601, 2900544, 329288, 296160, 348256, 5570625, 405576, 393936, 5013576, 2368577, 6557888, 266318, 327763, 5513288, 295110, 4460752, 2363586, 1368128, 286802, 4497728, 311378, 404544, 933968, 1351760, 319568, 1311428, 2362434, 1376332, 1376356, 4593728, 819276, 331846, 3410496, 394832, 270437, 263251, 271952, 2361538, 418368, 4981057, 394448, 4466760, 7602241, 413776, 3408068, 802898, 6553921, 3408452, 333890, 1376325, 396480, 6562112, 5013584, 265410, 268482, 274502, 274508, 274514, 296144, 331858, 402528, 403008, 821314, 1319009, 2368068, 3416640, 4982849, 6555713]),
  (20, 46184, 3, [548892, 1048789, 4292660, 2146452, 525876, 5242910, 544796, 4194972, 8790, 1060948, 5149, 1605716, 2171924, 5246998, 2167828, 533556, 536604, 1736724, 688212, 6296084, 3179540, 12374, 66716, 2138644, 110612, 726, 4259990, 2138260, 6324756, 34356, 3182612, 1049654, 197660, 57492, 525468, 1049750, 4194462, 32982, 33436, 3154068, 4719252, 7344148, 1565, 13844, 6328340, 4816916, 4723220, 1082420, 670, 4638, 5660, 8854, 8860, 9780, 12822, 12828, 33430, 33941, 41524, 41620, 49302, 53270, 53276, 66710, 69718, 77846, 78868, 98390, 98460, 99476, 102422, 103444, 106548, 165396, 534036, 537108, 557212, 557716, 558228, 558612, 561180, 565780, 569364, 590876, 623636, 626708, 689172, 721940, 1048734, 1049629, 1049756, 1052702, 1056918, 1056924, 1057940, 1060886, 1060892, 1081373, 1081398, 1082389, 1085462, 1085468, 1089620, 1093652, 1180700, 1212444, 1213460, 1573020, 1581084, 1605660, 1613844, 2135060, 3186708, 4227612, 4231190, 4718748, 4751388, 4751892, 4755476]),
  (513, 23296, 3, [550401, 2171401, 852737, 2245153, 4213505, 3410433, 197251, 5244425, 394757, 795, 1442309, 148995, 1057411, 1059331, 271877, 3277345, 197381, 19203, 5767937, 1181189, 8749, 8997, 9001, 11011, 25125, 25347, 148229, 336389, 795393, 1049133, 1049357, 1049381, 1049385, 1050125, 1057293, 1057317, 1057321, 1057441, 1057545, 1057569, 1058309, 1059333, 1059585, 1581601, 1581825, 3154441, 3154465, 5243405, 5243653, 7340553]),
  (1310720, 36467, 3, [1344264, 1376672, 3410433, 5570625, 1460256, 5636108, 3424292, 7618816, 1386504, 1359878, 5529856, 1343537, 1320963, 3408068, 1343507, 1319088, 1329248, 1376325, 1442309, 3409930, 5570565, 1386498, 1343588, 1376300, 1376270, 1376390, 1352448, 3408452, 1310821, 1318949, 1318956, 1318988, 1319009, 1319201, 1319208, 1319328, 1319429, 1319436, 1321000, 1321473, 1335302, 1335332, 1335392, 1343525, 1343532, 1343564, 1344012, 1351713, 1351716, 1351728, 1351776, 1368068, 1376332, 1376356, 1384454, 1384460, 1384488, 1384705, 1384736, 1449996, 1450024, 1466400, 3408161, 3408396, 3416076, 3416097, 3416100, 3416224, 3416352, 3416580, 3416584, 5513228, 5578756, 7602188, 7602433, 7610376]),
  (272, 24988, 3, [5244208, 164248, 20944, 2756880, 4719440, 795, 99664, 722192, 3182864, 1581336, 2171154, 6324498, 536850, 17683, 6308114, 1082641, 65970, 13616, 7864592, 98705, 21778, 4211090, 4403, 74034, 98706, 1049009, 45456, 1573272, 529170, 24978, 1061264, 524698, 591122, 5426, 98579, 1057176, 3678480, 525649, 533266, 33171, 1093904, 13648, 435, 4499, 5395, 8626, 12594, 12690, 13074, 37266, 525593, 1049881, 1053073, 1081625, 1573265, 2134290, 3178769]),
  (270336, 85504, 4, [829441, 405576, 2892040, 339973, 2368548, 403586, 2368577, 5529856, 404608, 4466760, 1386504, 353536, 307584, 942082, 1320963, 1368128, 4501508, 3416082, 2892304, 339971, 2367634, 4497728, 319568, 271952, 287792, 340016, 401704, 942084, 303760, 1450624, 1319088, 1384451, 6561924, 419072, 406272, 3416208, 336131, 1386498, 274968, 811524, 352262, 6561804, 271536, 794668, 1351760, 286802, 352292, 3416194, 339974, 4988940, 1319688, 811026, 303141, 274578, 1384736, 352514, 274818, 418560, 1319046, 3416577, 274502, 270437, 270689, 271176, 271681, 271712, 273984, 274508, 274691, 274784, 274956, 287552, 303748, 320004, 336389, 336396, 340484, 401484, 401988, 402948, 417798, 417888, 418308, 1318949, 1318981, 1318988, 1319058, 1319201, 1319208, 1319328, 1319429, 1319436, 1319556, 1321000, 1321473, 1335302, 1351685, 1352196, 1368068, 1384454, 1384460, 1384484, 1449996, 1450500, 1466372, 2368012, 2368068, 3416076, 3416132, 3416196, 3416224, 3416328, 3416640, 5513228, 5578756]),
  (2112, 69008, 4, [19168, 202832, 2230465, 4196427, 2657344, 7368, 116808, 174148, 4724832, 11856, 10342, 4466760, 821314, 542801, 1575012, 3410496, 1059920, 6359616, 1120324, 4593728, 1591361, 2362434, 1329248, 4261970, 2165314, 182352, 4205376, 34918, 1378376, 1060416, 265410, 10317, 174176, 2165316, 1574993, 530530, 2758, 2770, 3666, 6222, 6346, 6354, 7362, 7376, 10834, 11104, 18642, 18658, 19138, 43108, 51282, 67662, 68166, 71750, 84042, 100422, 100434, 116802, 138320, 166992, 268362, 268482, 273984, 313410, 329802, 333890, 346178, 396480, 403552, 404544, 530514, 1051236, 1059396, 1059424, 1321056, 3213380, 3409985, 4724802, 4724816, 6359106, 6555713, 7080000]),
  (3145728, 91686, 4, [3737856, 3410433, 3279888, 7475712, 3182852, 3195905, 3424292, 3155009, 7618816, 3801232, 3817600, 3211402, 7414784, 3182626, 3678480, 3163170, 3277345, 3416082, 7406594, 3711488, 7864896, 7356426, 3408068, 3408018, 3215489, 3149962, 3416208, 3809312, 3186960, 3179556, 3182612, 3409930, 3150346, 3219465, 7348800, 3148324, 3279876, 3182864, 3149969, 7471620, 3710992, 7344148, 3408452, 3215490, 3416194, 3186721, 3211426, 3154082, 7344161, 3277836, 7356673, 3285536, 3215428, 7348744, 3148818, 3149970, 3150348, 3154060, 3154066, 3154068, 3154081, 3154209, 3154212, 3154441, 3154444, 3154465, 3154468, 3154964, 3154980, 3178764, 3178769, 3179044, 3179540, 3182604, 3182610, 3186708, 3186724, 3186756, 3187204, 3211404, 3212300, 3219468, 3219490, 3219492, 3219744, 3220484, 3277844, 3285004, 3285128, 3285508, 3286020, 3293196, 3408396, 3416076, 3416100, 3416132, 3416196, 3416224, 3416328, 3416577, 3416580, 3416584, 3678472, 3678752, 7340324, 7340553, 7348740, 7413762, 7413792, 7471116, 7602433, 7610376, 7872544, 7873024, 7929888, 7995424]),
  (65544, 25659, 3, [2171401, 329288, 98984, 2704392, 221224, 196685, 2164876, 116808, 852012, 1638442, 851994, 329228, 1114282, 1376332, 213034, 3211402, 1253416, 1384488, 116748, 3213322, 100428, 2164874, 328268, 1378376, 84042, 3213324, 3219465, 3212300, 66126, 221196, 335916, 66190, 67662, 67726, 74253, 74284, 81966, 83982, 90156, 98860, 98956, 213006, 327758, 336396, 1114158, 1114189, 1114254, 1116174, 1116236, 1122317, 1122348, 1124364, 1146924, 1146956, 1245197, 1376270, 1376300, 1384460, 1638444, 2171404]),
  (132096, 68555, 4, [2233353, 1213984, 171264, 394536, 689281, 394757, 2761760, 210432, 404608, 722180, 1246344, 1205376, 722192, 3279876, 3279888, 202242, 664836, 689232, 4392066, 198150, 132365, 404544, 396418, 148760, 1180824, 410672, 6947872, 2245666, 140896, 148995, 197784, 6427650, 4916226, 201808, 394832, 3294216, 4850818, 1213956, 165424, 197660, 4332546, 412674, 6425602, 394448, 134352, 138320, 1197096, 5375016, 672898, 3277836, 3277833, 396480, 1229825, 1213488, 394386, 132630, 134290, 136722, 138258, 148530, 150546, 150658, 150672, 152594, 152600, 153090, 165396, 171024, 183312, 197654, 201746, 214146, 410642, 419328, 656434, 656530, 672786, 689172, 689296, 721938, 721940, 738306, 1180700, 1181189, 1189408, 1190916, 1213460, 2231314, 2233362, 2245650, 3277844, 3286048]),
  (4718592, 68037, 4, [4719784, 4886530, 5112192, 4719440, 5064704, 4739712, 4818432, 5963780, 4724832, 5783562, 5767220, 7864896, 6883344, 4721922, 4728868, 7086088, 5791746, 5013576, 4763652, 6950976, 4730112, 7094288, 6824992, 4751442, 5013528, 4916226, 5767241, 4784180, 6857216, 5791752, 6832272, 5767940, 5963808, 5013516, 4729090, 4724784, 4718746, 4718748, 4719762, 4719768, 4719792, 4719890, 4720722, 4721682, 4722770, 4722834, 4723220, 4723344, 4724754, 4724802, 4724816, 4726828, 4735002, 4737042, 4739202, 4739216, 4751388, 4751892, 4752912, 4755474, 4755476, 4760068, 4785170, 4786194, 4816914, 4816916, 4817936, 4850818, 4870146, 4931586, 4982849, 4988940, 5013584, 5021700, 5767194, 5767196, 5775400, 5775876, 6818832, 6819984, 6849552, 6963328, 7078208, 7080000, 7872520, 7995424]),
  (2105344, 39140, 3, [2171401, 2892040, 2761760, 6332736, 2236996, 2138273, 3711488, 2368577, 2368548, 2171924, 3155009, 3678480, 6332676, 2171170, 6561924, 2171154, 2138436, 6561804, 2236684, 2138644, 2138260, 3187232, 6299940, 3710992, 6824992, 3678752, 2892304, 2138660, 7872544, 3219465, 3678472, 3186721, 3809312, 6365700, 6365220, 3154964, 2171172, 2171404, 2171428, 2367777, 2367809, 2368012, 2368068, 3154081, 3154185, 3154444, 3154465, 3154468, 3154500, 3154980, 3186708, 3186756, 3186945, 3187204, 3219468, 3219744, 3220484, 3285536, 3286020, 3286048, 3416076, 3416097, 3416100, 3416224, 3416328, 3416352, 3416577, 3416580, 3416584, 3416640, 6332452, 7348512, 7349280, 7413792, 7610372]),
  (4194308, 34564, 3, [4358916, 4227117, 4202886, 5636108, 5255174, 4784180, 4260485, 5963780, 4204588, 5242910, 4292660, 4988940, 4392966, 4194462, 4501508, 5767220, 4300836, 4194972, 6357140, 6359556, 5570565, 4817412, 6299940, 4723220, 5246998, 6561804, 6324748, 4731396, 4726828, 5767940, 7471620, 6328340, 7344148, 4763652, 4270596, 7405604, 5021700, 4719252, 6365220, 6299788, 4718748, 4227612, 6324756, 4203148, 4236036, 4259990, 4270086, 4292630, 4301316, 4751388, 4751892, 4760068, 4816916, 5243405, 5251596, 5255684, 5316614, 5513228, 5578756, 5767196, 5767212, 5832740, 6300172, 6332452, 6332676, 6332932, 6365700, 7340556, 7344644, 7348260, 7602188]),
  (262208, 61252, 4, [2900544, 329288, 296160, 917601, 393936, 405576, 5570625, 348256, 6557888, 2368577, 4466760, 331846, 263251, 819276, 1368128, 3408068, 1351760, 4593728, 5013576, 1376325, 1311428, 4497728, 2362434, 5013584, 266318, 933968, 319568, 4982849, 411744, 311378, 1343588, 295110, 6553921, 271952, 7078208, 286802, 402528, 274502, 3408452, 5513288, 268362, 2361538, 346178, 348226, 821314, 295122, 404544, 4460752, 403008, 263378, 265410, 266450, 270437, 270924, 271176, 273984, 274508, 274514, 287552, 303204, 305248, 313410, 327758, 327763, 328786, 329802, 394832, 396480, 401484, 401988, 403552, 413776, 417888, 804930, 1335392, 1351776, 1376356, 3410496, 3416129]),
  (524320, 17129, 3, [917601, 2691616, 2761760, 4719784, 2885792, 1573537, 4724832, 536617, 524977, 525876, 720946, 533556, 4724784, 5767209, 4728868, 530530, 5767220, 4726828, 1575012, 5767265, 4719792, 6824992, 593970, 656434, 7872544, 6947872, 537136, 3809312, 530482, 534064, 536626, 1573041, 1581097, 1581601, 5775400, 7929888, 7995424]),
  (8448, 112660, 4, [2892040, 537346, 4219266, 6332736, 25416, 353536, 13664, 205600, 2171170, 4202886, 10664, 664836, 13573, 307584, 109312, 5529856, 1074433, 4204896, 4730112, 13648, 1583361, 1073540, 3186960, 1093904, 2138436, 2236684, 4497728, 401704, 76546, 1057157, 11011, 1061249, 10569, 221444, 1352448, 2171154, 1123588, 12594, 1319688, 5776128, 1155329, 9004, 274784, 74022, 2171172, 41349, 1581336, 4729090, 1581828, 1057576, 1061664, 1057176, 13104, 10627, 1384736, 8493, 8525, 8549, 8626, 8997, 9001, 9036, 9060, 10658, 11104, 12579, 13062, 13074, 24966, 25347, 25349, 25350, 25356, 74034, 74499, 74502, 90371, 90373, 90374, 106757, 205572, 270689, 271712, 336131, 336641, 352514, 795393, 1057037, 1057065, 1057068, 1057164, 1057185, 1057192, 1057200, 1057541, 1057548, 1057569, 1057572, 1058053, 1058084, 1058096, 1059112, 1059585, 1061125, 1061153, 1061168, 1061636, 1073413, 1073420, 1090308, 1093892, 1122565, 1122596, 1155332, 1319208, 1319328, 1319681, 1351937, 1581321, 1581825, 2367777, 3154188, 3154209, 3154212, 3186945, 3219744, 3416321, 3416352, 4236036, 5251364, 5251844, 5252384, 5775620, 6299940, 7348512]),
  (8224, 126953, 4, [24675, 2138273, 221224, 13664, 5255264, 536617, 2368548, 10342, 10664, 340016, 43568, 2761760, 41648, 4728868, 4204588, 205600, 401704, 2171170, 1074336, 1221152, 1253416, 1159200, 10928, 24630, 25776, 303141, 536626, 12579, 287792, 1384488, 3187232, 25125, 156256, 221218, 534578, 6332452, 303280, 74022, 1351728, 3219490, 3809312, 1452064, 174176, 1058854, 1581108, 1583152, 1583138, 8997, 534052, 3416224, 2367777, 1058084, 1073189, 352292, 8493, 8549, 8626, 8749, 9001, 9004, 9060, 9780, 10658, 10852, 11104, 13104, 13872, 24754, 25132, 41524, 43108, 43556, 73782, 74034, 74532, 77874, 90156, 106548, 107044, 110640, 270437, 274721, 303204, 305248, 307248, 335916, 417888, 533044, 533556, 537136, 794668, 1056813, 1056822, 1056869, 1056946, 1057061, 1057065, 1057068, 1057200, 1057317, 1057324, 1057380, 1057448, 1057569, 1057572, 1057844, 1058096, 1058340, 1058860, 1058866, 1058916, 1059364, 1059616, 1060914, 1061153, 1061168, 1073187, 1073190, 1073196, 1073249, 1089573, 1089588, 1089636, 1093680, 1122342, 1122348, 1122596, 1126434, 1155108, 1204264, 1318949, 1318956, 1319012, 1319201, 1335332, 1351713, 1351716, 1384484, 1450024, 1466400, 1581100, 1581106, 1581604, 1583140, 2138660, 2171172, 2171428, 3154209, 3154212, 3154468, 3186724, 3219492, 3219744, 3416100, 3416352, 5251116, 5251364, 5775396, 6299940]),
  (8704, 97160, 4, [550401, 2171401, 2236996, 109312, 25416, 537346, 210432, 1061512, 209410, 3711488, 10885, 8790, 43568, 12952, 1060416, 10928, 11856, 189056, 5251656, 827920, 156290, 1450624, 205600, 4203148, 537348, 10883, 275088, 1059331, 2138644, 274968, 7348800, 533266, 1057411, 1221152, 271952, 1061416, 76546, 3187232, 811524, 57988, 406272, 419328, 1352448, 1321473, 6857216, 4205376, 3678752, 7873024, 403008, 2892304, 5776128, 340484, 418560, 287552, 4270596, 537136, 41648, 1060356, 1061506, 13844, 6365700, 1058400, 9036, 10852, 10898, 11104, 12822, 13062, 13074, 13104, 25350, 41620, 74502, 78342, 109060, 156166, 172804, 188932, 270924, 303748, 320004, 337412, 402948, 534036, 537106, 537108, 537360, 1057413, 1057420, 1057541, 1057548, 1057572, 1059333, 1059334, 1059585, 1061636, 1061664, 1090308, 1189380, 1221124, 1319556, 1319681, 1319688, 1321536, 1450500, 1581601, 1581604, 1581825, 1581828, 1614340, 3154500, 3187204, 3285508, 3285536, 3416577, 4301316, 5251596, 5251844, 5775876]),
  (2112, 71131, 4, [116808, 19168, 4196427, 2657344, 2230465, 7368, 4724832, 202832, 1120324, 6359616, 542801, 174148, 149712, 1059920, 2165314, 10317, 34918, 1060416, 4204896, 1591361, 174176, 4593728, 411744, 4466760, 560208, 1575012, 530530, 2361538, 272451, 2362434, 10569, 4200530, 11856, 1574993, 6359106, 821314, 3410496, 19138, 4261970, 3148356, 2165316, 1378376, 166992, 6222, 404544, 1058889, 10834, 2254, 1051236, 396480, 2758, 3666, 6354, 7362, 7376, 10342, 10822, 10852, 43108, 67662, 68166, 71750, 71762, 84042, 138320, 265410, 329802, 403552, 527442, 559186, 804930, 1058892, 1058916, 1059396, 1059424, 1116236, 1321032, 1321056, 1321536, 4720722, 4724802, 4724816, 6555713]),
  (2112, 77015, 4, [19168, 2230465, 4196427, 2657344, 7368, 116808, 4724832, 202832, 174176, 542801, 1059920, 1591361, 2165314, 6359616, 10317, 2362434, 174148, 1060416, 11856, 333890, 34918, 182352, 1120324, 2254, 560208, 4593728, 3148356, 530530, 4724816, 1575012, 4466760, 1329248, 2770, 411744, 116802, 2361538, 4204896, 134352, 2165316, 1574993, 100428, 3666, 1378376, 84042, 396480, 6346, 3213380, 10342, 149712, 71750, 4982849, 2259, 2758, 3282, 6222, 6354, 7250, 7362, 10822, 10834, 10852, 18515, 18642, 18658, 19138, 43108, 51282, 67662, 68166, 71762, 100422, 100434, 265410, 268482, 273984, 329802, 346178, 403552, 527442, 542802, 559186, 804930, 821314, 1051236, 1058892, 1059396, 1059424, 1321032, 1321056, 1321536, 4261970, 4720722, 6359106, 7080000]),
  (262176, 23339, 3, [301096, 917601, 2363681, 1376672, 394536, 296160, 2885792, 348256, 1460256, 3424292, 340016, 410672, 1329248, 401704, 1452064, 303280, 274784, 411744, 352292, 1319088, 3408161, 1384736, 296112, 270689, 274721, 303204, 305248, 307248, 402528, 402720, 403552, 417888, 418848, 1319009, 1319201, 1319208, 1319328, 1321000, 1335392, 1351776, 1450024, 1466400, 3416097, 3416352]),
  (4718592, 75479, 4, [5064704, 4818432, 5112192, 4719784, 4886530, 4719440, 4724832, 4721922, 4739712, 5013576, 5791746, 5963780, 5963808, 5783562, 5767940, 4729090, 4724784, 5013528, 4763652, 5767209, 4730112, 4728868, 7094288, 4916226, 4718746, 6820368, 5767220, 4724816, 4726828, 7078032, 5791752, 5767937, 6963328, 4719768, 7086088, 5767265, 6950976, 4719792, 5013516, 6824992, 6857216, 4784180, 6883344, 4752912, 7873024, 5013584, 7872544, 5776128, 5832740, 4719252, 7864896, 6852624, 7880712, 4870146, 4723220, 8011776, 4718994, 4719890, 4720722, 4721682, 4722834, 4723344, 4724754, 4724802, 4735002, 4735122, 4737042, 4739090, 4739202, 4751388, 4751442, 4751892, 4755474, 4755476, 4786194, 4816914, 5767194, 5767196, 5767212, 5775372, 5775396, 5775400, 5775876, 6818832, 6849040, 6849552, 7078208, 7080000, 7872520, 7872768, 7995424]),
  (2080, 18514, 3, [6424864, 301096, 19168, 1055520, 4724832, 2885792, 2474, 43568, 2132516, 18478, 10664, 1067046, 34918, 4728868, 165938, 4204896, 411744, 1575012, 530530, 1054762, 1051236, 10342, 10658, 10852, 11104, 38962, 43108, 305248, 403552, 1050670, 1059112, 1059616, 1329248]),
  (266240, 19554, 3, [301096, 2363681, 414464, 334464, 339973, 405576, 399363, 348256, 2363916, 299394, 397338, 340016, 333890, 274502, 275088, 339971, 274968, 413776, 274818, 406272, 333954, 266318, 331795, 339974, 340484, 331846, 274784, 274691, 268362, 268482, 274508, 274514, 274578, 282706, 307248, 339986, 348166, 348226]),
  (2113536, 16501, 3, [6341128, 2179393, 2146498, 2900544, 6373536, 2244876, 3817600, 3424292, 2245153, 2245666, 6308114, 2704392, 2146452, 7094288, 3163170, 3162274, 7356449, 6438922, 2179234, 3293196, 3293217, 3294209, 3294216, 3294240, 6340626, 6963328, 7356426, 7487496, 7487520, 8011776]),
  (2101248, 20247, 3, [2691616, 2363681, 2658440, 2233353, 6329376, 7475712, 2756880, 3182852, 2363916, 2166929, 3182864, 2232850, 6296084, 3150346, 6427650, 6820368, 3182612, 3149962, 7344161, 3182626, 3150097, 3215394, 3280905, 7344148, 6852624, 6328340, 2134290, 2135060, 2658448, 3149969, 3182604, 6329360, 6819984]),
  (66560, 23949, 3, [119936, 329288, 2704392, 4818432, 2167874, 99664, 4523152, 210432, 722180, 353536, 345346, 2171924, 722192, 202242, 2167828, 4392066, 329228, 198150, 103444, 201808, 591122, 590876, 4785170, 66710, 70678, 71174, 78868, 87170, 103568, 201746, 206340, 222464, 623636, 721940, 738306, 4261010, 6882320]),
  (65544, 31642, 3, [98984, 329288, 2171401, 2704392, 196685, 2164876, 116808, 1671177, 852012, 622617, 3211402, 851994, 196638, 1638442, 1376270, 2164874, 116748, 1114282, 1376300, 329228, 328268, 84042, 3219465, 1384488, 3213324, 66126, 3213322, 65694, 66190, 67662, 67726, 74253, 74284, 81966, 83982, 98333, 98460, 98860, 98956, 100428, 213006, 327758, 335916, 336396, 622620, 1114158, 1114189, 1114254, 1116174, 1116236, 1124364, 1146893, 1146924, 1146956, 1376332, 1384460, 1638444, 1671180, 2171404, 3212300, 3219468]),
  (2097160, 30572, 3, [2233353, 6341128, 6556680, 2244876, 6422666, 2658440, 2363916, 2164876, 2704392, 7086088, 3409930, 2236684, 2171404, 3162380, 3150346, 3285128, 3213322, 6438922, 3179020, 3211402, 3178764, 3148812, 2368012, 3149962, 3150348, 3154060, 3154444, 3182604, 3194892, 3211404, 3212300, 3213324, 3219468, 3277833, 3277836, 3280905, 3285004, 3293196, 3294216, 3408396, 3416076, 3416584, 6299788, 6300172, 6324748, 6561804, 7340553, 7340556, 7341065, 7348744, 7356426, 7472136, 7487496, 7602188, 7610376, 7872520, 7880712]),
  (262152, 24539, 3, [301096, 6556680, 329288, 1344264, 2892040, 394536, 405576, 2363916, 5013576, 397338, 266318, 5513288, 5013528, 401704, 274968, 329228, 1376332, 328268, 819276, 7086088, 4988940, 4466760, 5013516, 1376300, 1343564, 270924, 274508, 274956, 327758, 336396, 401484, 1311308, 1318988, 1319436, 1319496, 1344012, 1384460, 1450024, 2368012, 3408396, 5513228, 6561804, 7602188]),
  (2105344, 51515, 3, [6332736, 2138273, 3155009, 2236996, 2171401, 2368548, 6561924, 2171924, 2892040, 2761760, 2171154, 2171170, 2892304, 2236684, 2171404, 3711488, 6824992, 3285128, 3219465, 7610432, 3187232, 2368577, 3186945, 3710992, 3219490, 3809312, 3416224, 2367777, 6562112, 2138436, 2171172, 2171428, 2367809, 2368012, 3154060, 3154081, 3154082, 3154185, 3154188, 3154209, 3154212, 3154444, 3154465, 3154468, 3154500, 3154964, 3154980, 3186721, 3186724, 3186756, 3186948, 3187204, 3219468, 3219492, 3219713, 3219716, 3219744, 3220484, 3285004, 3285508, 3285536, 3286020, 3286048, 3416076, 3416097, 3416100, 3416129, 3416132, 3416321, 3416328, 3416352, 3416577, 3416580, 3416584, 3416640, 3678472, 3678480, 3678752, 6299940, 6332676, 6365220, 6365700, 6561804, 7086336, 7348260, 7348512, 7348740, 7348744, 7349280, 7413792, 7610372, 7872544, 7872768, 7873024]),
  (6291456, 75953, 4, [6424864, 6341128, 6332736, 6556680, 6373536, 6422666, 6329376, 7475712, 6561924, 7406594, 7864896, 6883344, 6308114, 6296084, 7344148, 7086088, 6359616, 6950976, 6295746, 7094288, 6357140, 6324498, 6824992, 7414784, 7341074, 6557888, 7413762, 7610432, 7618816, 6427650, 6857216, 6425602, 6332452, 7356449, 6832272, 6359556, 6438922, 7602241, 6562112, 6293825, 6294546, 6296594, 6299788, 6300172, 6307986, 6328338, 6332676, 6332932, 6340626, 6358034, 6359058, 6359106, 6365220, 6373506, 6555713, 6557840, 6561804, 6818112, 6818832, 6882320, 7078208, 7080000, 7086336, 7340324, 7340556, 7344146, 7344644, 7348260, 7348744, 7348800, 7349280, 7356673, 7413792, 7472136, 7487520, 7610376, 7610624, 7872520, 8011776]),
  (257, 98513, 4, [795, 2363681, 4194785, 4490497, 2179393, 525641, 4213505, 1069317, 13573, 1573265, 10627, 1583361, 813, 530817, 3178769, 336131, 2132233, 852737, 17683, 41349, 1114501, 1155329, 12579, 1052977, 19203, 525593, 795393, 3148041, 4212995, 525649, 1384705, 3186945, 98691, 98705, 21763, 21777, 8997, 1048877, 5767937, 10569, 1049009, 8611, 3408161, 2367777, 528785, 6531, 1147141, 106757, 8525, 5243653, 435, 4403, 5395, 8493, 8549, 8973, 9001, 12675, 20755, 25347, 33171, 65939, 74499, 90371, 90373, 98579, 197381, 271681, 274691, 336641, 1049357, 1049381, 1049385, 1049869, 1049881, 1057065, 1057185, 1057545, 1057569, 1059081, 1059585, 1061153, 1061249, 1074433, 1081625, 1082629, 1082641, 1319201, 1319681, 1351937, 1581321, 1581825, 2367809, 3150097, 3150113, 3154185, 3154209, 3219713, 3416321, 5243173, 7340321, 7602433]),
  (66560, 27640, 3, [119936, 4818432, 329288, 2704392, 345346, 2167874, 722180, 99664, 4523152, 1246344, 210432, 329228, 722192, 591122, 201808, 66716, 198150, 4916226, 197660, 197784, 202242, 624132, 6882320, 103568, 4785170, 4392066, 66710, 70678, 70802, 71174, 87170, 99476, 103444, 197654, 201746, 206340, 214146, 218114, 590876, 623636, 721938, 721940, 738306, 1246220, 4261010, 4817936]),
  (6291456, 76483, 4, [6424864, 6556680, 6373536, 6341128, 6329376, 7406594, 7618816, 6332736, 6557888, 6299788, 7475712, 6359616, 6950976, 6296084, 6357140, 6422666, 6425602, 6438922, 7864592, 6324756, 6553921, 7405633, 7348800, 7078032, 6324498, 6308114, 6332452, 6557840, 6883344, 6947872, 7086088, 7864896, 6820368, 6359106, 7880712, 6328340, 6359556, 6849040, 7413762, 6295746, 6963328, 7341074, 7472160, 7094288, 6294546, 7414784, 8011776, 7471620, 6295698, 6296594, 6300172, 6307986, 6329360, 6332676, 6332932, 6340626, 6365700, 6373506, 6427650, 6562112, 6818112, 6819984, 6832272, 6849552, 6857216, 6882320, 7078208, 7080000, 7086336, 7340324, 7340556, 7344146, 7344644, 7487496, 7487520, 7610432, 7610624, 7872768, 7929888]),
  (66, 47825, 3, [24675, 2146498, 4196427, 4292690, 544842, 718, 2167874, 98406, 2165314, 34918, 86114, 266318, 8790, 12374, 295110, 327763, 530530, 2363586, 2361538, 272451, 4200530, 331846, 6359106, 802898, 19138, 726, 263251, 4261970, 327758, 286802, 6295746, 6222, 10834, 32982, 2254, 1235, 2758, 2770, 5330, 6346, 6354, 7250, 7362, 10342, 10822, 18515, 18642, 18658, 20690, 49362, 67662, 68166, 69718, 70738, 71750, 84042, 98390, 100422, 116802, 263378, 265410, 268362, 268482, 274502, 274514, 282706, 295122, 311378, 313410, 328786, 329802, 331858, 333890, 346178, 348226, 530514, 542802, 544850, 804930, 4198610]),
  (66048, 27314, 3, [197251, 98984, 329288, 2691616, 2171401, 852737, 4818432, 334464, 210432, 101122, 205600, 209410, 624132, 76546, 202242, 76294, 329228, 328268, 66190, 68230, 71174, 72198, 74253, 74284, 78342, 79364, 98860, 98950, 98956, 99078, 107044, 197381, 198150, 205318, 206340, 336389, 336396, 336641, 337412, 340484, 2171404, 2171428, 4817412]),
  (4718592, 83713, 4, [4719784, 5112192, 4818432, 4719440, 5064704, 4886530, 4724832, 4739712, 4721922, 5791746, 5963808, 5013576, 5013528, 5963780, 5767940, 4730112, 6820368, 4802562, 5013516, 4726828, 7078032, 4850818, 4784180, 4763652, 4724784, 5767241, 4728868, 4755476, 5767194, 6950976, 5783562, 6947872, 4931586, 4817936, 4719252, 5767220, 7080000, 8011776, 4724816, 5832740, 7086336, 4724802, 7094288, 7864896, 4981057, 4988940, 4916226, 4752912, 4718748, 6857216, 7078208, 4719762, 4719768, 4719792, 4719890, 4720722, 4721682, 4722770, 4723220, 4729090, 4731396, 4735002, 4735122, 4739216, 4751388, 4751442, 4751892, 4755474, 4760068, 4785170, 4982849, 5013584, 5767196, 5775372, 5775400, 5791752, 6818112, 6818832, 6849040, 6883344, 7872520]),
  (132096, 101260, 4, [2233353, 171264, 689281, 722180, 394757, 1213984, 404608, 210432, 394536, 197784, 3279888, 2245666, 410672, 132630, 2761760, 664836, 1205376, 1246344, 222464, 1229825, 4332546, 2769936, 412674, 4916226, 148760, 148995, 165424, 1180824, 1190916, 3279876, 6427650, 5375016, 1213488, 202242, 4392066, 6425602, 152600, 153090, 394832, 1254404, 656434, 3277844, 201808, 132365, 134290, 134352, 136722, 138258, 138320, 140896, 148530, 148626, 150546, 150658, 150672, 152579, 152594, 152833, 152848, 157216, 165072, 165396, 166992, 169232, 171024, 181392, 183312, 185360, 197654, 197660, 197778, 198150, 201746, 206084, 214146, 218114, 394386, 394448, 396418, 396480, 402720, 402948, 410642, 418848, 419328, 656530, 672898, 672912, 689296, 721938, 721940, 722192, 738306, 1180700, 1181189, 2231314, 2233362, 2245650, 3294209]),
  (6291456, 86181, 4, [6424864, 6341128, 6373536, 6556680, 6332736, 6329376, 7475712, 6422666, 6557888, 7618816, 6359616, 6295746, 7414784, 7406594, 7413762, 6332676, 6561924, 6358034, 6296084, 6308114, 6357140, 6553921, 6425602, 6561804, 7094288, 6427650, 7348800, 7341065, 7602241, 6324756, 6557840, 6359556, 7405633, 7078032, 6963328, 6359058, 7086088, 6950976, 6438922, 6824992, 6857216, 6883344, 6882320, 7405604, 6439042, 7356426, 7864896, 7341074, 6852624, 7880712, 6324498, 7471620, 6365220, 8011776, 7472160, 6294546, 6295698, 6307986, 6328338, 6329360, 6332452, 6340626, 6357138, 6359106, 6555713, 6818112, 6818832, 6832272, 6849040, 6849552, 7078208, 7080000, 7086336, 7344146, 7344644, 7413792, 7472136, 7487520, 7602188, 7610432, 7610624, 7995424]),
  (4097, 32231, 3, [2363681, 2233353, 4199555, 1054745, 536617, 399363, 530817, 5263393, 13573, 3215489, 1126403, 5149, 530577, 5263363, 1069317, 21523, 4403, 1061249, 21763, 1060995, 1054733, 152579, 1060899, 4499, 5267, 5395, 6171, 6291, 6531, 12579, 12675, 20531, 20755, 69779, 152833, 217091, 528785, 1052699, 1052701, 1052715, 1052723, 1052819, 1052977, 1053073, 1054731, 1054739, 1060905, 1061125, 1061153, 1069091, 1118339, 3149969, 3150097, 3150113, 3280905]),
  (2228224, 22349, 3, [6424864, 2233353, 2230465, 2756880, 2244876, 6422666, 3817600, 2245153, 7475712, 3279888, 3801232, 2245666, 3277345, 6950976, 2232850, 2769936, 3285128, 6427650, 6438922, 3277844, 2244754, 2769040, 3277833, 3277836, 3280905, 3293196, 3293217, 3294209, 3294216, 3294240, 6439042, 6963328, 7472136, 7487496, 7487520, 8011776]),
  (16388, 17592, 2, [182277, 2244876, 548892, 18478, 1073540, 315398, 49798, 122885, 1359878, 24630, 811524, 942084, 1105925, 57492, 17166, 155916, 3194892, 1073413, 221444, 147486, 156420, 182278, 1597452, 352262, 24726, 180252, 156166, 3293196, 57988, 1368068, 116748, 1335302, 180742, 90150, 1101836, 2146828, 24966, 25132, 25222, 25350, 25356, 51718, 83982, 90156, 90374, 213006, 221190, 221196, 320004, 417798, 418308, 1067022, 1073190, 1073196, 1073286, 1073420, 1204236, 1228812, 1728516]),
  (2098176, 25321, 3, [2704392, 6556680, 2233353, 2376722, 6329376, 2657344, 7406594, 2368577, 2147345, 2167874, 3195905, 2171924, 6425602, 3155009, 2167828, 6947872, 3277833, 6824992, 3154964, 7472160, 7341074, 6427650, 2657296, 2233362, 2769936, 3179537, 3294209, 3294216, 3294240, 6329360, 6358034, 6818832, 6849552, 6882320, 7341065, 7472136]),
  (262208, 103284, 4, [917601, 329288, 5570625, 2900544, 296160, 393936, 348256, 405576, 3408068, 319568, 4466760, 821314, 263251, 266318, 274502, 3410496, 5013576, 4593728, 4460752, 2362434, 295110, 327763, 1329248, 1368128, 286802, 6557888, 1351760, 7610432, 2368577, 413776, 1378376, 933968, 1376356, 271712, 265410, 819276, 394832, 7602241, 6562112, 263378, 266450, 268362, 268482, 270437, 270924, 271176, 271681, 271952, 273984, 274508, 274514, 282706, 287552, 296144, 305248, 311378, 313410, 327758, 328786, 329802, 331858, 401484, 401988, 402528, 404544, 417888, 418368, 802898, 804930, 819282, 1311308, 1311428, 1319012, 1319492, 1319496, 1321025, 1321032, 1321056, 1321536, 1335392, 1351748, 1351776, 2363586, 3408452, 3416129, 3416640, 5013584, 5513288, 6555713, 7080000]),
  (8256, 50617, 3, [24675, 6332736, 13664, 25416, 2236996, 405576, 2368577, 1060948, 12374, 10317, 5255264, 3155009, 2138436, 5251656, 5513288, 1368128, 8790, 286802, 4497728, 4205376, 1351760, 1060940, 319568, 270437, 43108, 418368, 4466760, 2367809, 303204, 272451, 274784, 8525, 6562112, 271681, 271712, 8549, 9036, 9060, 10342, 10822, 10834, 10852, 11104, 270689, 270924, 271176, 274502, 274508, 287552, 401484, 401988, 1056845, 1057356, 1057380, 1058885, 1058892, 1058916, 1059424, 1089636, 1318981, 1318988, 1319009, 1319012, 1319492, 1319496, 1321056, 1335392, 1351776, 2368068, 3154500, 3416129, 3416132, 3416640, 7610432]),
  (49152, 32777, 3, [6341128, 119936, 116808, 314880, 182277, 4509712, 2146498, 189056, 4308995, 2147345, 2146452, 122885, 180866, 180252, 4378626, 51219, 182275, 182352, 57492, 180432, 180742, 118790, 1228812, 49798, 1228805, 2146828, 118914, 49302, 49362, 51718, 53270, 53276, 54416, 116742, 116748, 180246, 181392, 182278, 182290, 183312, 184338, 185360, 188932, 4247570, 6340626]),
  (393216, 25221, 3, [917601, 414464, 394536, 404608, 399363, 394757, 5112192, 405576, 397338, 942082, 393936, 403586, 394832, 4593728, 418308, 401704, 933968, 396418, 402528, 410672, 403008, 410642, 394386, 396480, 413776, 394448, 402720, 402948, 404544, 406272, 412674, 413714, 417798, 418368, 418560, 418848, 419072, 419328]),
  (264192, 26680, 3, [301096, 6556680, 829441, 5064704, 399363, 404608, 334464, 2885792, 403586, 4466760, 821314, 3409930, 4593728, 2362434, 1386504, 412674, 870402, 1378376, 1386498, 265410, 268362, 268482, 272451, 273984, 305248, 313410, 329802, 333890, 333954, 346178, 396418, 396480, 403552, 404544, 804930, 1321000, 1321032, 1321056, 1378314, 2361538]),
  (589824, 20683, 3, [2704392, 5064704, 2691616, 3737856, 852737, 4818432, 741377, 1671177, 622617, 1638442, 720946, 5963780, 4784180, 624132, 5963808, 5832740, 4931586, 738306, 4802562, 590876, 622620, 623636, 741378, 1638444, 1671180, 4785170, 4786194, 4816914, 4816916, 4817412, 4916226]),
  (16392, 26815, 3, [22056, 1068296, 6341128, 2704392, 544842, 116808, 2244876, 25416, 548892, 18478, 17166, 4212762, 5390376, 3194892, 2146828, 152600, 155916, 1597452, 148760, 116748, 21006, 3294216, 151578, 544796, 1204264, 25132, 25356, 81966, 83982, 147486, 180252, 213006, 1065006, 1067022, 1069070, 1073420, 1197096, 1204236, 3162380, 3293196]),
  (5, 16396, 2, [394757, 196685, 4227117, 339973, 4260485, 813, 122885, 5149, 41349, 10317, 13573, 25125, 10885, 1565, 271877, 1057925, 1049133, 1180685, 164109, 8493, 8749, 25349, 74253, 98333, 132365, 336389, 1049629, 1050125, 1057293, 1057317, 1058053, 1058829, 1059333, 1060877, 1122317, 1146893, 1155077, 5243405]),
  (3, 44300, 3, [24675, 4196427, 197251, 4199555, 399363, 795, 4308995, 1343507, 327763, 1235, 1059331, 98691, 339971, 182275, 5263363, 17683, 10883, 51219, 4212995, 4403, 32947, 20531, 1126403, 2707, 1073187, 1060995, 19203, 263251, 1054731, 1081395, 1069091, 1054739, 6171, 21523, 272451, 1118339, 98579, 1050651, 98451, 33171, 435, 2259, 4499, 5267, 6291, 6531, 10627, 11011, 12675, 18515, 20755, 25347, 65939, 69779, 74499, 90371, 217091, 331795, 336131, 1048755, 1049747, 1052699, 1052723, 1052819, 1057411, 1320963]),
  (32800, 33000, 3, [301096, 98984, 1213984, 2138273, 296160, 6329376, 4227117, 1159200, 43568, 2132516, 174176, 303280, 34918, 4232240, 32947, 43108, 3179556, 34356, 165424, 102450, 307248, 303141, 3179044, 110640, 303204, 41648, 1085490, 296112, 2138660, 1213488, 38962, 41524, 43556, 106548, 107044, 1082420, 1082916, 1089573, 1089588, 1089636, 1090084, 1093680, 1155108, 1343588, 1351716, 1351776]),
  (1050624, 43767, 3, [3737856, 1068296, 1055520, 3410433, 3279888, 1460256, 1060416, 1386504, 1052166, 1198085, 1583122, 1320963, 1583138, 1329248, 1255428, 3409930, 1583152, 1054796, 3148356, 1067052, 1386498, 1190916, 3148324, 3279876, 1055238, 1067050, 1124364, 1575012, 3213380, 1060356, 1378314, 1067046, 1058854, 1050670, 1051236, 1058829, 1058860, 1058866, 1058892, 1058916, 1059112, 1059333, 1059334, 1059364, 1059396, 1059424, 1059616, 1067022, 1116174, 1124358, 1321000, 1321032, 1321056, 1321473, 1321536, 1452064, 1583140, 3148041, 3148812, 3213322, 3213324, 3410496]),
  (4194308, 57183, 3, [4358916, 5636108, 4227117, 4202886, 4260485, 4292660, 5963780, 5242910, 4194972, 4392966, 4300836, 5246998, 5570565, 6332676, 5767940, 4204588, 5255174, 4203148, 4763652, 6357140, 6561804, 4728868, 4501508, 4259990, 6324756, 6359556, 5767220, 4726828, 4270086, 6299940, 4784180, 7405604, 5832740, 4719252, 5243653, 7344148, 6324748, 4731396, 4270596, 7471620, 6365700, 6365220, 4816916, 4723220, 4227612, 4236036, 4292630, 4301316, 4751388, 4751892, 4760068, 4817412, 4988940, 5021700, 5243405, 5251116, 5251596, 5251844, 5255684, 5316614, 5316644, 5513228, 5578756, 5767196, 5767212, 5775396, 5775620, 5775876, 6299788, 6300172, 6332452, 6332932, 7340556, 7344644, 7348236, 7348260, 7348740, 7471116]),
  (68, 57653, 3, [196685, 1048789, 66404, 2236996, 718, 1120324, 174148, 33228, 98406, 10317, 34918, 688212, 1311428, 1060948, 8790, 12374, 295110, 1573476, 2138436, 1575012, 3215428, 819276, 1343588, 1605716, 1376332, 327758, 3148356, 2165316, 6222, 328268, 1376356, 401484, 2368068, 2254, 1051236, 2758, 9036, 10342, 10822, 10852, 43108, 66126, 67662, 68166, 98390, 100422, 100428, 270924, 274502, 274508, 303204, 401988, 1049292, 1054796, 1056845, 1056869, 1057356, 1057380, 1058885, 1058892, 1058916, 1059396, 1060940, 1089620, 1089636, 1114189, 1116236, 1146956, 1146980, 1311308, 1318988, 1319012, 1319492, 1343564, 1351748, 1376325, 1605708, 3154500, 3186756, 3213380, 3408452]),
  (262656, 36105, 3, [852737, 2900544, 329288, 334464, 314880, 1344264, 414464, 393936, 819844, 303760, 2892304, 1311428, 1442309, 329228, 418560, 271952, 275088, 1352448, 1450624, 819856, 406272, 827908, 337412, 403008, 270924, 271176, 273984, 287552, 320004, 328268, 336389, 336396, 336641, 340484, 394832, 418308, 418368, 419328, 795393, 827920, 1319492, 1319496, 1319556, 1319688, 1352196, 2368068]),
  (4608, 30426, 3, [414464, 22056, 4202000, 2691616, 4739712, 2363916, 334464, 210432, 7475712, 6296084, 7686, 209410, 2232850, 3150346, 21254, 274968, 1055238, 202242, 153090, 78342, 4638, 4762, 5654, 5660, 6802, 7698, 12828, 12946, 13844, 21006, 71174, 72198, 72322, 79364, 136722, 274956, 545410, 3150348, 4723220, 6820368, 7344644]),
  (36864, 47190, 3, [4886530, 301096, 4509712, 171264, 2658440, 6329376, 1232904, 3182626, 628740, 3182852, 4763652, 2135060, 1216536, 4501508, 1101830, 626708, 104454, 1085462, 3182864, 38962, 315398, 1093904, 628738, 628752, 184344, 3182610, 4232240, 1085468, 4378626, 53270, 53276, 53394, 102422, 103444, 104466, 110612, 118790, 169232, 170002, 171024, 184338, 185360, 315410, 561180, 569364, 626706, 692242, 1093652, 1101836, 2134162, 2134290, 2658448, 3182604, 3182612, 4231190, 4247570, 4755476, 6328338, 6328340, 6329360, 6852624]),
  (516, 52052, 3, [2236996, 4358916, 819844, 66404, 394757, 813, 2363916, 4260485, 2132516, 525876, 4194972, 8790, 718, 329228, 1311308, 6296084, 271877, 4203148, 1573476, 2138644, 2146828, 726, 1442309, 6324756, 3148356, 34356, 328268, 33436, 2138660, 6324748, 3408452, 1565, 1311428, 66126, 3179044, 5660, 8749, 8860, 9004, 9036, 9060, 9780, 10852, 12828, 25132, 41524, 41620, 74284, 98860, 270924, 303748, 337412, 565780, 1049292, 1049388, 1050156, 1057324, 1057356, 1057380, 1081900, 1319436, 1352196, 2368012, 2368068, 3154444, 3154500, 3179020, 3408396, 4227612, 6300172]),
  (2560, 33628, 3, [334464, 314880, 19168, 4213505, 3410433, 109312, 1055520, 1052166, 2132516, 2132498, 101122, 10885, 10928, 6359556, 3148356, 1059331, 3148324, 4205376, 76546, 19078, 19203, 1321473, 1055238, 2165316, 10886, 72198, 273984, 2758, 10822, 11011, 11104, 19138, 43556, 51718, 68166, 68230, 76294, 109060, 1059333, 1059334, 1059585, 1059616, 1321536, 4270596]),
  (136, 35877, 3, [2658440, 98984, 164248, 4719784, 7368, 2164876, 10664, 1573260, 1246344, 33228, 2474, 12952, 1573034, 196762, 4718746, 1061016, 1180824, 7320, 197784, 1573272, 3149962, 4718748, 33436, 524698, 66716, 1115276, 525468, 4719768, 2254, 1057176, 1114254, 1049756, 4762, 6298, 6346, 65694, 67726, 67738, 98460, 528538, 557212, 561304, 1048734, 1052826, 1056924, 1114282, 1573018, 1573020]),
  (32776, 40486, 3, [4227117, 6341128, 164248, 33228, 622617, 2658440, 116808, 1232904, 1671177, 5013576, 1212457, 1344012, 1216536, 2132233, 1605708, 5013528, 184344, 116748, 819276, 3179020, 5013516, 1085468, 98333, 3178764, 53276, 100428, 164109, 180252, 557212, 561180, 622620, 1081373, 1081625, 1082124, 1101836, 1146893, 1146956, 1212444, 1228812, 1343532, 1343564, 1605657, 1605660, 1671180, 2146828, 3178761, 3182604, 3194892, 4751388, 6324748]),
  (32896, 47970, 3, [2146498, 2138273, 164248, 296160, 33228, 689281, 2658440, 819844, 180866, 299394, 41648, 2146452, 57492, 189056, 295110, 307584, 819856, 558225, 45456, 180432, 303280, 296112, 303760, 57988, 164498, 32947, 32982, 33430, 33941, 37266, 41620, 49302, 49362, 49798, 53394, 54416, 98482, 98950, 99476, 102546, 114822, 165072, 181392, 295122, 296144, 303748, 307344, 557212, 557714, 557716, 558228, 561298, 561304, 689296, 2134162, 2138260, 2146450, 2658448]),
  (524296, 36951, 3, [2658440, 2892040, 525641, 2704392, 4719784, 1671177, 536617, 548892, 852012, 5013576, 622617, 851994, 536604, 5013528, 5767209, 1605657, 1605708, 1581336, 4719768, 7086088, 525468, 5013516, 525593, 3678472, 7880712, 819276, 557212, 561180, 590876, 622620, 794668, 1573145, 1581084, 1581097, 1581321, 1581324, 1605660, 1638444, 1671180, 4718748, 4751388, 4988940, 5767196, 5767241, 7872520]),
  (1048832, 84553, 3, [3737856, 5244208, 1068296, 1344264, 1055520, 1376672, 3182852, 7618816, 1573260, 1573272, 5529856, 3678480, 1093904, 3186960, 1049009, 3211556, 3182864, 3150113, 1057576, 1581336, 1057176, 1352448, 5252384, 1049900, 3162380, 1059081, 7356673, 3150097, 7864592, 1048877, 1049357, 1049381, 1049385, 1049388, 1049869, 1049881, 1052977, 1057037, 1057061, 1057065, 1057068, 1057185, 1057192, 1057200, 1057545, 1057548, 1057569, 1057572, 1058084, 1058096, 1059112, 1059585, 1059616, 1061153, 1061168, 1061264, 1061664, 1073420, 1074433, 1081625, 1122596, 1319201, 1319208, 1319328, 1319681, 1319688, 1351937, 1384705, 1384736, 1573145, 1581321, 1581324, 1583361, 3148041, 3154185, 3154188, 3154209, 3154212, 3178761, 3178764, 3186945, 3186948, 3219713, 3219716, 3219744, 3408161, 3416321, 3416328, 3416352, 3678472, 5251364, 7340321, 7340324, 7348484, 7348512, 7602433, 7610624, 7872768]),
  (520, 63810, 3, [22056, 329288, 98984, 2171401, 1344264, 5244425, 25416, 6341128, 1061512, 5251656, 17166, 12952, 329228, 1565, 1053322, 2146828, 6324748, 1057576, 1061416, 1049292, 66126, 7348744, 98956, 66190, 4227612, 5660, 8860, 9036, 12828, 21006, 25132, 25356, 33436, 74253, 74284, 98860, 270924, 274956, 328268, 336396, 1049230, 1050125, 1050156, 1053198, 1057293, 1057321, 1057324, 1057356, 1057420, 1057448, 1057545, 1057548, 1061388, 1081900, 1082124, 1311308, 1319436, 1319496, 1319688, 1344012, 2171404, 2368012, 3150348, 3154441, 3154444, 3179020, 3408396, 3416584, 4203148, 5243405, 5251596, 6300172, 7340556]),
  (2112, 139708, 4, [2230465, 4196427, 19168, 202832, 116808, 2657344, 7368, 4724832, 174176, 1059920, 1591361, 174148, 542801, 6359616, 116802, 11856, 2165314, 1060416, 3148356, 1051236, 1329248, 4593728, 4204896, 1054796, 10317, 1575012, 34918, 4205376, 1378376, 2362434, 2361538, 10342, 272451, 6293825, 3213380, 530530, 4466760, 7080000, 4724816, 1574993, 821314, 71750, 4724802, 149712, 6346, 411744, 6222, 10569, 1120324, 2165316, 3666, 273984, 3282, 7362, 10822, 10834, 10852, 18515, 18658, 19138, 43108, 51282, 67662, 68166, 71762, 84042, 100434, 268362, 305248, 329802, 346178, 403552, 542802, 804930, 1058885, 1058889, 1058916, 1059424, 1321025, 1321032, 1321056, 1321536, 3409985, 3410496, 4261970, 4720722, 4982849, 6359106, 6555713]),
  (16416, 39646, 3, [22056, 24675, 2245153, 6373536, 19168, 348256, 5263393, 18478, 3424292, 221224, 213034, 3163170, 5390376, 1329248, 411744, 1067052, 25125, 1066146, 352292, 86114, 1067050, 1073249, 2179234, 1067046, 18658, 81966, 90150, 90156, 156256, 157216, 221218, 1065006, 1069091, 1073196, 1073314, 1197096, 1204264, 1205280, 1335332, 1335392, 1466400, 3162274, 3294240, 5267496]),
  (4112, 15392, 2, [20944, 202832, 4202000, 4509712, 2756880, 2166929, 6296084, 7344148, 4460752, 2135060, 2232850, 3182864, 2167828, 5246998, 201808, 2233362, 2363538, 4198610, 4200530, 4201490, 4231190, 4247570, 4722770, 4724816, 6295698, 6328338, 6328340, 6329360, 6557840, 6819984, 6820368, 6852624]),
  (264, 56899, 3, [1068296, 2892040, 525641, 1344264, 164248, 2132233, 394536, 25416, 2244876, 795, 401704, 148760, 1057176, 3162380, 2236684, 1581336, 132365, 164109, 1049900, 525593, 1059081, 3678472, 1057576, 155916, 9001, 8493, 8525, 8973, 9004, 9036, 10569, 25356, 271176, 1048877, 1049357, 1049385, 1049388, 1049869, 1049881, 1057037, 1057065, 1057068, 1057164, 1057192, 1057545, 1059112, 1073420, 1081613, 1081625, 1082124, 1319208, 1319688, 1573145, 1581321, 1581324, 3148041, 3154185, 3154188, 3178761, 3178764, 3416328]),
  (266240, 38546, 3, [334464, 2363681, 301096, 414464, 405576, 2363916, 399363, 348256, 6557888, 299394, 340016, 331846, 397338, 266318, 274968, 274818, 275088, 2363586, 274721, 274502, 268362, 348226, 406272, 4460752, 333954, 266450, 268482, 274508, 274514, 274578, 274691, 274784, 274956, 282706, 299154, 307248, 331858, 333890, 340484, 2363538]),
  (16416, 2118, 1, [24675, 86114, 221224, 90150, 24630, 24754, 18478, 2179234, 149554, 2245666, 81966, 213034, 221218, 1069098, 1073190, 1073314]),
  (524320, 36280, 3, [917601, 2691616, 4719784, 2885792, 2761760, 536617, 4724832, 720946, 852012, 5963808, 1638442, 4726828, 533556, 4784180, 4724784, 4728868, 1575012, 6947872, 3809312, 530530, 5767220, 5832740, 536626, 794668, 530482, 533044, 534064, 537136, 593970, 1581097, 1581100, 1638444, 5767209, 5767212, 5775396, 5775400, 7872544, 7929888]),
  (16640, 33087, 3, [2179393, 1068296, 20944, 4213505, 414464, 345346, 215424, 25416, 7618816, 1069317, 5529856, 17166, 353536, 1073540, 21254, 419072, 19203, 156420, 90371, 352514, 84354, 418560, 213253, 25347, 25349, 25350, 25356, 82310, 90373, 90374, 287552, 1073413, 1074433, 4212995]),
  (2050, 25639, 2, [399363, 4196427, 403586, 18478, 4212762, 396418, 1320963, 2474, 543874, 3409930, 870402, 51219, 10883, 1378314, 19078, 2164874, 19203, 1054731, 2254, 84042, 19138, 2707, 84354, 333954, 1050651, 19602, 6171, 2259, 6291, 6298, 6346, 6531, 10627, 18515, 18610, 18642, 18658, 67726, 67738, 83982, 84102, 150658, 182275, 265410, 268362, 268482, 272451, 313410, 329802, 346178, 412674, 804930, 1067022, 1067050, 2361538, 4212995]),
  (3072, 45033, 3, [1068296, 4202000, 6556680, 171264, 2657344, 7368, 1052166, 11856, 3279888, 4721922, 1059920, 4730112, 2362434, 7686, 4332546, 412674, 2657296, 1190916, 3279876, 6425602, 1060416, 265410, 3148812, 3282, 3666, 7250, 7314, 7320, 7362, 7698, 134290, 134352, 138258, 138320, 150546, 150658, 150672, 166992, 527442, 560208, 2231314, 3148818, 4201490, 4721682, 6294546, 6818832]),
  (278528, 35730, 3, [314880, 5064704, 414464, 2900544, 319568, 2376722, 348256, 7618816, 353536, 345346, 4509712, 5529856, 1359878, 418308, 411744, 315398, 870402, 352292, 352262, 286802, 410642, 287552, 311378, 313410, 315410, 346178, 348166, 348226, 352514, 418368, 418560, 418848, 419072, 419328, 804930, 1335302]),
  (2129920, 46144, 3, [2132233, 2138273, 6329376, 6341128, 2658440, 3182852, 2147345, 2146498, 3195905, 6332736, 3182626, 2138436, 2146452, 2138260, 6324498, 3182612, 3186960, 3179556, 6324748, 3194892, 2146828, 3182864, 6328340, 3186721, 2135060, 6324756, 3179537, 2134162, 2134290, 2146450, 2658448, 3178761, 3178764, 3178769, 3179020, 3179540, 3182604, 3182610, 3186724, 3186945, 3186948, 6328338, 6332452, 6332676, 6332932, 6340626]),
  (2560, 42159, 3, [19168, 109312, 4202000, 334464, 1055520, 314880, 4213505, 2132516, 1052166, 101122, 6359616, 2165314, 2132498, 10928, 7686, 1059331, 3148356, 19203, 6359556, 3148324, 76546, 2165316, 4205376, 51718, 4270596, 2758, 7698, 10822, 11011, 11104, 19078, 43556, 68166, 68230, 72198, 76294, 100870, 109060, 273984, 1059334, 1059616]),
  (257, 165842, 4, [2179393, 2363681, 4213505, 4490497, 4194785, 852737, 2132233, 530817, 795, 525641, 98693, 813, 98579, 13573, 1074433, 1583361, 1069317, 435, 4403, 165125, 525593, 4981057, 11011, 1061249, 10569, 1573145, 21763, 21777, 1573265, 1155329, 213253, 41349, 17683, 1114501, 4212995, 8611, 3178769, 525649, 19203, 10627, 5395, 6531, 8493, 8525, 8549, 8973, 12579, 12675, 20755, 25347, 25349, 33171, 65939, 74499, 90371, 90373, 98691, 98705, 106757, 132365, 148229, 164109, 270689, 271681, 274691, 274721, 336131, 336641, 528785, 1049357, 1049381, 1049385, 1049869, 1049881, 1052977, 1053073, 1057065, 1081613, 1081625, 1082629, 1082641, 1147141, 1351937, 2367777, 3178761, 3219713, 5243173, 5243653]),
  (263168, 35829, 3, [4490497, 296160, 329288, 6556680, 314880, 394536, 345346, 404608, 4523152, 353536, 2368548, 328838, 2362434, 287792, 263251, 271952, 410672, 419328, 271536, 296112, 396480, 419072, 263378, 265410, 271712, 296144, 328786, 394448, 394832, 402528, 402720, 404544, 418848]),
  (147456, 196626, 4, [414464, 741377, 215424, 182277, 2244876, 221224, 3817600, 1232904, 2245153, 180866, 942082, 2245666, 410672, 147486, 1460256, 1198085, 1205376, 189056, 222464, 1229825, 675920, 2769936, 412674, 182352, 148760, 148995, 213034, 156290, 1728516, 942084, 413776, 156256, 221218, 184344, 180432, 933968, 152600, 153090, 6438922, 1236996, 149554, 417798, 4378626, 148229, 148530, 148626, 149650, 149712, 150546, 150658, 150672, 151578, 152579, 152594, 152833, 152848, 155916, 156166, 157216, 180246, 180252, 180370, 180742, 181392, 182275, 182278, 182290, 183312, 184338, 185360, 188932, 213006, 214146, 215046, 215170, 217091, 218114, 221190, 221196, 410642, 413714, 418560, 418848, 419072, 419328, 671890, 672786, 672898, 672912, 675858, 738306, 741378, 933906, 1197096, 1204264, 1205280, 1466372, 1466400, 2244754, 2245650, 2769040, 3294209, 3294216, 3294240]),
  (655360, 9520, 2, [917601, 5112192, 741377, 689281, 722180, 2756880, 720946, 664836, 675920, 933968, 6947872, 721940, 722192, 2769936]),
  (264, 16597, 2, [1068296, 164248, 1344264, 2244876, 2132233, 25416, 795, 3162380, 1057176, 148760, 1581336, 164109, 1581321, 1049385, 25356, 132365, 155916, 1049357, 1049881, 1057037, 1057545, 1059081, 1073420, 1081625, 3154185, 3178761, 3178764, 3416328, 3678472]),
  (524416, 60817, 3, [530817, 2658440, 2885792, 5112192, 4719784, 689281, 1573537, 4739712, 3817600, 524977, 3801232, 1573034, 4718746, 545410, 530577, 917650, 4850818, 530818, 6963328, 4719252, 2658448, 4866178, 1573041, 4719768, 7078032, 1573042, 2769040, 6819984, 672898, 558225, 6832272, 525490, 526514, 528538, 528785, 528786, 529042, 544914, 561298, 561304, 656530, 671890, 672912, 688274, 689296, 1573265, 4718994, 4719762, 4719792, 4722834, 4723344, 4735122, 4739202, 4739216]),
  (2560, 1481, 1, [3410433, 1055238, 1052166, 2132498, 2165314, 2132516, 3148324, 3148356, 6359556, 3410496]),
  (640, 60671, 3, [334464, 98984, 19168, 197251, 819844, 393936, 10885, 524977, 4260485, 1573537, 726, 4194972, 10928, 718, 1053322, 164498, 10883, 1450624, 1311428, 41648, 1057411, 19078, 57988, 19138, 275088, 2707, 41620, 670, 2758, 2770, 6802, 8854, 8860, 10886, 10898, 12946, 25222, 33430, 33436, 49798, 66190, 68230, 98950, 303748, 557716, 1049230, 1049292, 1057413, 1057414, 1057420, 1057441, 1057448, 1061506, 1319556]),
  (20480, 59734, 3, [119936, 22056, 414464, 20944, 741377, 348256, 544842, 4509712, 4739712, 1232904, 1069317, 544796, 21254, 86114, 675920, 1069070, 545410, 20531, 20510, 413776, 4870146, 1101836, 87170, 20690, 20882, 21006, 21554, 21650, 53270, 53276, 53394, 118790, 153090, 217091, 218114, 282706, 315410, 348166, 348226, 413714, 544794, 544850, 544914, 1069098, 4247570, 4378626, 4739090]),
  (18432, 56172, 3, [1068296, 19168, 215424, 4213505, 5064704, 116808, 543874, 543888, 4212762, 542801, 1198085, 314880, 1329248, 412674, 182352, 870402, 84354, 19203, 4212995, 149554, 18515, 18610, 18642, 18658, 19138, 19602, 51282, 51718, 84042, 84102, 116802, 149650, 150546, 150658, 150672, 215170, 313410, 346178, 411744, 542802, 542866, 543762, 804930, 4409346, 4802562]),
  (294912, 40447, 3, [4490497, 296160, 314880, 1344264, 819844, 829441, 301096, 299394, 1359878, 307584, 5013528, 819276, 4501508, 5013584, 5013576, 4497728, 295110, 1352448, 5021700, 827908, 821314, 296144, 299154, 303280, 303748, 305248, 307248, 307344, 320004, 1343564, 1352196, 1368068, 5013516]),
  (544, 65059, 3, [2691616, 22056, 1213984, 2245153, 19168, 98984, 66404, 1055520, 1573537, 2132516, 524977, 41648, 10928, 1573476, 1051236, 3148324, 34356, 1058400, 2138660, 165424, 156256, 1189408, 1061416, 140896, 157216, 9060, 10852, 11104, 25125, 25132, 41524, 43556, 74284, 74532, 107044, 1050156, 1057380, 1057441, 1057448, 1058340, 1059364, 1059424, 1059616, 1061664, 1081900, 1082916, 1090084, 1581601, 1581604, 2171428, 3154465, 3154468, 3678752]),
  (2064, 32880, 2, [1054745, 1583122, 4202000, 202832, 542801, 4212762, 543888, 1059920, 3279888, 2231314, 560208, 51219, 4200530, 11856, 3148818, 1574993, 1054770, 7320, 534578, 1574962, 6294546, 543762, 2259, 2707, 2770, 3282, 3666, 6171, 6291, 6354, 7250, 7314, 7376, 7698, 18515, 18642, 19602, 51282, 71762, 134290, 138320, 150546, 170002, 202770, 527442, 527506, 530482, 530514, 542802, 559186, 563218, 595986, 1054739, 1054746, 4201490, 4720722, 4721682, 4724754]),
  (4104, 46742, 3, [22056, 301096, 2658440, 536617, 2233353, 405576, 2363916, 544842, 1232904, 397338, 5149, 184344, 3149962, 1216536, 266318, 152600, 544796, 3150346, 274968, 4638, 3280905, 1052715, 536604, 20510, 151578, 4762, 6222, 21006, 53276, 528538, 544794, 1052826, 1053198, 1069070, 1085468, 1101836, 3150348]),
  (525312, 59633, 3, [550401, 2704392, 2657344, 4719784, 525641, 4818432, 689281, 4721922, 543888, 525906, 543874, 2657296, 664836, 689232, 6947872, 4916226, 4850818, 4752912, 6824992, 4719768, 6849552, 560208, 525649, 4785170, 672898, 558225, 525490, 525593, 527442, 527506, 541842, 543762, 558228, 656434, 656530, 672786, 672912, 689296, 2769936, 4719762, 4719792, 4719890, 4721682, 4817936, 6818832, 6882320]),
  (131088, 27728, 2, [202832, 164248, 2756880, 720946, 1216536, 688212, 165938, 196762, 3801232, 2769040, 2232850, 675920, 397338, 184344, 1736724, 2230418, 164498, 689232, 196638, 149554, 136722, 151578, 692242, 202770, 134290, 138258, 149650, 150546, 170002, 182290, 184338, 201746, 413714, 656530, 672912, 675858, 689172, 689296, 721938, 725010, 917650, 2233362]),
  (20480, 20893, 2, [119936, 22056, 20944, 544842, 348256, 4509712, 1232904, 184344, 86114, 152600, 675920, 20531, 54416, 413776, 151578, 544796, 20510, 21554, 53270, 53276, 53394, 87170, 152594, 152848, 184338, 185360, 218114, 282706, 315410, 348226, 413714, 544794, 675858, 4247570]),
  (262208, 1656, 1, [393936, 413776, 933968, 411744, 418368, 403008, 2900544, 917601, 394832]),
  (532480, 96264, 3, [829441, 550401, 536617, 2892040, 537346, 548892, 942084, 5791746, 1583122, 942082, 3678480, 534052, 4988940, 5791752, 3711488, 1744900, 2892304, 1583138, 537348, 1583152, 811026, 4731396, 4726828, 537360, 3710992, 534064, 1597452, 1581336, 1728516, 5776128, 2662928, 536604, 5021700, 827908, 1581084, 1581108, 533044, 533266, 534036, 537106, 537108, 537136, 565780, 794668, 795393, 811524, 827920, 1581097, 1581100, 1581106, 1581321, 1581324, 1581601, 1581604, 1581825, 1581828, 1583140, 1613844, 1614340, 3678472, 3678752, 5775372, 5775396, 5775400, 5775876, 7086088, 7872520, 7873024]),
  (4194560, 55574, 3, [4490497, 6424864, 5112192, 5244208, 4194785, 4719440, 4213505, 4358916, 7618816, 5767940, 5529856, 6308114, 6324498, 4205376, 6293825, 6553921, 4497728, 7086336, 5767937, 4981057, 7356673, 5776128, 7864592, 6299940, 7078208, 4727556, 5243653, 5251844, 5775620, 6562112, 6818112, 7340321, 7340324, 7348512, 7602433, 7610624, 7872768]),
  (4098, 24068, 2, [4199555, 4886530, 544842, 2167874, 399363, 299394, 266318, 274502, 6295746, 348166, 397338, 339971, 315398, 12374, 4378626, 69718, 70738, 266450, 268362, 268482, 274514, 282706, 315410, 331795, 331846, 333890, 348226, 413714, 544850, 2363538, 2363586, 4198610, 4200530, 4722770, 4724802]),
  (65664, 89084, 3, [4523152, 1376672, 197251, 6373536, 4260485, 215424, 334464, 2164876, 197784, 2166929, 1114282, 328838, 1115270, 1246344, 6357140, 3215489, 2164874, 84354, 1118339, 4392066, 3211426, 2179234, 3211402, 1115276, 196762, 65694, 65970, 66710, 66716, 67726, 67738, 68230, 69779, 70802, 71826, 72322, 82310, 84102, 87170, 98460, 98482, 99476, 102546, 114822, 197778, 198802, 214146, 215170, 331922, 333954, 1114254, 1376390, 2164882, 3211404, 3215490, 4259990, 4261010, 4407426, 6357138, 6373506]),
  (589824, 60932, 3, [2691616, 3737856, 741377, 5064704, 622617, 4818432, 5963780, 720946, 628740, 1671177, 6883344, 1638442, 2704392, 626708, 4916226, 593970, 4784180, 628738, 628752, 5963808, 590876, 595986, 622620, 623636, 626706, 725010, 738306, 741378, 1638444, 1671180, 4785170, 4786194, 4802562, 4816914, 4816916, 4817412, 4817936, 4931586, 5832740, 6882320, 7929888]),
  (540672, 62790, 3, [550401, 5064704, 2704392, 2900544, 741377, 544842, 5791752, 4739712, 542801, 544796, 548892, 1591361, 5791746, 545410, 675920, 870402, 4931586, 933968, 802898, 4866178, 7094288, 4802562, 542802, 544794, 544850, 544914, 671890, 672786, 672898, 672912, 675858, 741378, 804930, 2769936, 4735002, 4735122, 4737042, 4739090, 4739202, 4739216, 4870146, 5783562, 6832272]),
  (768, 22131, 2, [414464, 1344264, 4358916, 109312, 852737, 4213505, 101122, 21254, 17166, 19203, 197381, 76546, 406272, 1352448, 156420, 418560, 287552, 11011, 25347, 25349, 25350, 25356, 74499, 107268, 172804, 336641, 795393, 1059585, 1319681, 4236036]),
  (1056768, 64908, 2, [5255264, 1059920, 5791746, 1057925, 1073540, 5529856, 1368128, 1060948, 1205376, 7414784, 3155009, 1060416, 5251656, 5255174, 1073249, 5513288, 7348800, 1190916, 1074433, 1058053, 5791752, 1105925, 1123588, 1728516, 5252384, 5267496, 1597452, 1060356, 1074336, 1335302, 1058400, 3154964, 1056845, 1056869, 1057356, 1057380, 1057844, 1057940, 1058084, 1058309, 1058340, 1058885, 1058892, 1058916, 1059396, 1060940, 1073189, 1073190, 1073196, 1073286, 1073413, 1073420, 1089620, 1089636, 1189380, 1204236, 1205280, 1236996, 1254404, 1318981, 1318988, 1319012, 1319492, 1335332, 1335392, 1351748, 1368068, 1466372, 3154500, 3154980, 3186756, 3220484, 3286020, 3416132, 5251116, 5251364, 5251596, 5251844, 5255684, 5316614, 5316644, 5513228, 5578756, 5775372, 5775396, 5775620, 5775876, 7348236, 7348260, 7348484, 7348740, 7349280, 7413764, 7610372, 7610432]),
  (40, 90021, 3, [98984, 301096, 22056, 394536, 221224, 536617, 4227117, 4719784, 852012, 2474, 1573034, 10664, 4204588, 1049900, 794668, 213034, 5267496, 5390376, 1054762, 25132, 74284, 81966, 90156, 335916, 1050156, 1057192, 1057448, 1058860, 1059112, 1060905, 1061416, 1073196, 1081389, 1081900, 1114158, 1114282, 1122348, 1146924, 1197096, 1204264, 1318956, 1319208, 1321000, 1343532, 1376300, 1581097, 1581100, 1638444, 5242925, 5251116, 5375016, 5767212, 5775400]),
  (260, 36034, 2, [4358916, 2244876, 66404, 722180, 3182852, 33228, 1573260, 2138436, 1073540, 98693, 2236684, 1148164, 1123588, 3211556, 98694, 221444, 1049900, 3162380, 74501, 74502, 74532, 99078, 106757, 107268, 172804, 206084, 1057037, 1057068, 1057164, 1057548, 1073420, 1081613, 1082124, 1090308, 1114501, 1122565, 1147141, 1155332, 1581324, 3154188, 3178764]),
  (12, 40788, 2, [196685, 5636108, 2164876, 4227117, 2244876, 2363916, 852012, 33228, 3162380, 6561804, 2236684, 2146828, 1605708, 164109, 116748, 1343564, 100428, 3213324, 6324748, 819276, 1228812, 98333, 3212300, 98460, 98860, 98956, 180252, 622620, 1081389, 1081613, 1146893, 1146924, 1146956, 1212429, 1212444, 1343532, 1344012, 1376300, 1671180, 2368012, 3178764, 3179020, 3182604, 3194892, 3211404, 3219468, 3408396, 3416076, 7602188]),
  (20480, 26748, 2, [20944, 414464, 22056, 544842, 4509712, 4739712, 348256, 544796, 675920, 21254, 20531, 413776, 20690, 20882, 21006, 21554, 21650, 53394, 218114, 282706, 315410, 348226, 413714, 544794, 544850, 545410, 675858, 4214930, 4247570, 4739090]),
  (49152, 28679, 2, [6341128, 2146498, 182277, 1359878, 314880, 116808, 180866, 4308995, 116748, 57988, 51219, 1101830, 182275, 315398, 2146828, 51718, 118790, 49798, 51282, 53270, 114822, 116742, 116802, 180246, 180742, 182278, 182290, 188932, 313410]),
  (34816, 94994, 3, [301096, 829441, 171264, 2657344, 101122, 116808, 174148, 165938, 628740, 109312, 821314, 43568, 314880, 104454, 182352, 38962, 34918, 628738, 628752, 174176, 43108, 43556, 51282, 51718, 100422, 100428, 100434, 100870, 104466, 109060, 116742, 116802, 166992, 170002, 171024, 183312, 305248, 313410, 559186, 560208, 563218, 624658]),
  (516, 51878, 2, [2236996, 4358916, 819844, 66404, 394757, 2363916, 4260485, 2132516, 329228, 271877, 198150, 1442309, 6359556, 197381, 624132, 328268, 2138660, 340484, 4270596, 3408452, 6365700, 74501, 74532, 98860, 98950, 98956, 99078, 100870, 107044, 107268, 109060, 205318, 205572, 206340, 303748, 320004, 336389, 336396, 337412, 827908, 1352196, 2171404, 2171428, 2368012, 2368068, 3408396, 3416580, 4301316, 4817412]),
  (272, 33254, 2, [5244208, 164248, 4719440, 20944, 2756880, 99664, 3182864, 3678480, 13648, 722192, 591122, 1093904, 1573272, 1581336, 45456, 1061264, 525593, 525649, 1082641, 169232, 37266, 152848, 524698, 528785, 528786, 1053073, 1573145, 1573265, 2134290, 4719890]),
  (2056, 23723, 2, [1068296, 301096, 6556680, 2132233, 2474, 10664, 1386504, 1067052, 3409930, 4204588, 3148812, 1054762, 1050670, 1059081, 1059112, 1067050, 1321000, 1321032, 3148041, 3213322, 3213324]),
  (98304, 31139, 2, [622617, 101122, 116808, 4818432, 99664, 4308995, 4292690, 109312, 122885, 1148164, 4292660, 104454, 624132, 116748, 99078, 98333, 98390, 98950, 100422, 100428, 100870, 107268, 116742, 4292630, 4301316, 4816916, 4817412]),
  (131074, 53380, 2, [197251, 4886530, 399363, 165938, 720946, 403586, 2232850, 4392966, 397338, 202242, 209410, 196762, 182275, 396418, 206854, 4332546, 2230418, 202770, 164498, 4409346, 170002, 164374, 134290, 136722, 138258, 149650, 150658, 151578, 152594, 182290, 184338, 197778, 198802, 201746, 215046, 215170, 413714, 671890, 672786, 675858, 688274, 692242, 721938, 725010, 2233362]),
  (5120, 5926, 1, [2233353, 21523, 136722, 21763, 202242, 4332546, 6427650, 2167874, 4199555, 152579, 218114, 2233362]),
  (5, 60950, 2, [4227117, 196685, 4260485, 182277, 394757, 122885, 339973, 1442309, 10885, 271877, 1057925, 41349, 303141, 25125, 98453, 8997, 98333, 336389, 1147141, 106757, 8749, 8973, 25349, 74253, 74501, 98693, 164109, 165125, 1057293, 1057317, 1057413, 1057541, 1058309, 1059333, 1081373, 1081389, 1081613, 1089573, 1089797, 1105925, 1122317, 1146893, 1155077, 1212429, 1213445, 1228805, 1245197, 1319429, 1351685]),
  (1114112, 51812, 2, [3737856, 1376672, 7406594, 5570625, 1638442, 3215489, 1126403, 1386504, 1378314, 5570565, 1384451, 3215394, 3211556, 7405633, 3215428, 7413762, 1376390, 3211426, 3219465, 7414784, 1386498, 1384736, 1122565, 1376270, 1384453, 1384454, 1384460, 1384484, 1384488, 3211402, 3211404, 3213322, 3215490, 3219468, 3219490, 3219492, 3219713, 3219744, 5316614, 7405604, 7413764, 7413792]),
  (2621440, 116688, 3, [2691616, 2900544, 3737856, 2657344, 2756880, 3817600, 2658440, 2885792, 3801232, 7864896, 6883344, 2892304, 6950976, 7094288, 3711488, 2769936, 2657296, 6857216, 3710992, 6832272, 2658448, 2662928, 2769040, 3678480, 3678752, 6818832, 6819984, 6820368, 6849040, 6849552, 6852624, 6882320, 7078032, 7864592, 7872544, 7873024, 7880712, 7929888, 7995424, 8011776]),
  (1536, 38107, 2, [22056, 4202000, 550401, 5244425, 394757, 1052166, 210432, 132630, 7686, 271877, 148995, 202242, 153090, 1565, 5654, 5660, 7698, 13844, 13872, 71174, 79364, 136722, 165396, 1050125, 1058309, 1060356, 1181189, 1189380, 1189408]),
  (133120, 30466, 2, [6424864, 171264, 2230465, 404608, 215424, 399363, 403586, 165938, 396418, 412674, 4332546, 2230418, 6425602, 2231314, 134290, 138258, 149650, 150546, 150658, 198802, 215170, 396480]),
  (80, 44610, 2, [20944, 202832, 4719440, 393936, 99664, 4292690, 688212, 525906, 4460752, 675920, 4751442, 413776, 180432, 933968, 1605716, 201808, 5330, 20690, 134352, 138320, 149712, 165072, 266450, 394448, 527442, 559186, 560208, 689232, 802898, 819282, 5013584]),
  (65600, 7379, 1, [4292690, 6359106, 346178, 84042, 116802, 2165314, 202832, 6359616, 116808, 100422, 333890]),
  (768, 7396, 1, [813, 795, 25416, 17166, 19203, 21254, 4213505, 8997, 25350, 148229, 1049357]),
  (33024, 7793, 1, [1344264, 33228, 3182852, 164109, 1148164, 4358916, 1089797, 3178764, 3186948, 4236036]),
  (32769, 42775, 2, [4490497, 2132233, 829441, 1671177, 689281, 2147345, 622617, 3195905, 1155329, 1605657, 558225, 3179537, 1213445, 1082641, 3178769, 33941, 106757, 165125, 1081373, 1081625, 1082389, 1082629, 1089797, 1229825, 1351937, 3186945]),
  (33024, 6201, 1, [1155329, 2132233, 1344264, 1082641, 4490497, 164109, 1089797, 3178761]),
  (65568, 11282, 1, [1376672, 1126434, 1159200, 1253416, 3211556, 1151010, 1638442, 3215394, 74034, 2171170, 1114158, 1114282, 1384488, 3211426, 3219490, 5316644]),
  (4194306, 6772, 1, [4199555, 4332546, 6427650, 4392066, 6425602, 6295746, 6422666, 4378626, 4886530, 4199570, 4407426, 4850818, 4866178, 4870146]),
  (6144, 11264, 1, [7368, 7320, 202832, 4202000, 171024, 4200530, 530577, 1054745, 6171, 6291, 6298, 6354, 6802, 71762, 71826, 138258, 138320, 530514, 4724816]),
  (1056, 47102, 2, [1213984, 5244208, 296160, 13664, 394536, 6329376, 2368548, 287792, 4232240, 3294240, 410672, 165424, 5252384, 6824992, 271536, 6947872, 7472160, 140896, 402528, 402720, 418848, 1189408, 1205280, 1213488, 3286048, 5375016, 7349280]),
  (1064960, 7487, 1, [1068296, 1197096, 3294216, 1198085, 1228812, 1232904, 1460256, 1205376, 3294209, 1204264, 3293196, 5390376, 7487496]),
  (3, 55980, 2, [24675, 197251, 4199555, 4196427, 399363, 4308995, 182275, 1126403, 10883, 5263363, 51219, 11011, 1320963, 339971, 331795, 1060995, 1059331, 4212995, 19203, 10627, 152579, 2259, 2707, 6291, 6531, 12675, 18515, 69779, 90371, 217091, 1118339]),
  (131104, 62372, 2, [917601, 221224, 2245153, 394536, 2761760, 1460256, 1212457, 205600, 1221152, 401704, 3277345, 1452064, 3809312, 156256, 1189408, 140896, 157216, 402528, 402720, 403552, 417888, 418848, 1204264, 1205280, 1253416, 1450024, 1466400, 3285536, 3286048, 3293217]),
  (266240, 40880, 2, [2363681, 414464, 301096, 4509712, 399363, 348256, 340016, 299394, 348166, 397338, 315398, 413776, 274721, 282706, 299154, 307248, 315410, 348226, 413714]),
  (4194312, 4393, 1, [6341128, 4212762, 6556680, 6422666, 7356426, 6438922, 7487496]),
  (4097, 11617, 1, [1060995, 530817, 4403, 274691, 21763, 1054731, 1054739, 1118339, 6171, 399363, 4199555, 4499, 5267, 5395, 6291, 6531, 12579, 12675, 20755, 69779, 1052819]),
  (5120, 76170, 2, [4202000, 119936, 22056, 4199555, 6329376, 7368, 2167874, 5149, 4232240, 7686, 103568, 7320, 54416, 5267, 5330, 5426, 5660, 7250, 7314, 7376, 7698, 13872, 21554, 21650, 70738, 70802, 138258, 185360, 2167826, 2233362, 4199570, 4201490, 6296594, 6329360]),
  (65792, 63845, 2, [2179393, 3737856, 852737, 109312, 345346, 215424, 101122, 353536, 336131, 1155329, 222464, 221444, 90371, 76546, 352514, 84354, 213253, 74499, 74502, 82310, 90373, 90374, 1122565, 1147141, 1384705, 3219713]),
  (524544, 60965, 2, [852737, 3737856, 525641, 530817, 4719440, 2756880, 1573272, 3678480, 591122, 5767937, 722192, 1581336, 525593, 7864592, 524698, 525649, 528785, 1573145, 1573265, 1581321, 1581825, 1583361, 4719890, 4720961]),
  (1048577, 16255, 1, [3179537, 5244425, 3195905, 3219465, 3280905, 3277345, 7344161, 3155009, 3410433, 7356673, 7405633, 3148041, 3154185, 3154441, 3154465, 3178761, 3277833, 3294209, 7340553, 7341065, 7356449]),
  (129, 6557, 1, [4199555, 98691, 197251, 1118339, 4260485, 2166929, 3215489, 98451]),
  (264192, 58056, 2, [301096, 314880, 6556680, 3410433, 829441, 399363, 1378314, 2361538, 3409930, 272451, 2362434, 1320963, 821314, 3410496, 1386498, 268362, 273984, 313410, 329802, 1321025, 3409985]),
  (49152, 12472, 1, [180742, 182277, 116802, 51219, 182275, 49798, 315398, 1359878, 180866, 314880, 51282, 51718, 116742, 313410]),
  (65544, 23740, 1, [1115276, 1246220, 1376270, 1376300, 1376332, 66126, 329288, 100428, 329228, 852012, 196685, 66716, 197660, 590876, 66190, 67662, 74253, 74284, 98860, 98956, 327758, 328268, 335916, 336396, 1114189, 1116236, 1146956, 1384460, 2171404, 3212300]),
  (2097153, 19812, 1, [3155009, 2171401, 3219465, 3215489, 3277345, 3154465, 3186721, 3277833, 3410433, 7405633, 3148041, 3154185, 3154441, 3178761, 3186945, 3219713, 3280905, 3416097, 3416577, 7340553, 7341065]),
  (9216, 13936, 1, [222464, 2761760, 419072, 210432, 664836, 403008, 419328, 1205376, 550401, 140896, 157216, 206340, 402948, 418848, 1189408, 1205280]),
  (16512, 21872, 1, [119936, 54416, 25776, 543888, 4739216, 20944, 57492, 180432, 2146452, 17586, 19602, 20690, 20882, 21650, 49302, 49362, 53394, 148626, 150672, 181392, 541842, 544914, 4214930]),
  (73728, 12818, 1, [209410, 210432, 1159200, 1126434, 1255428, 205600, 221224, 1253416, 74284, 221218, 1253388, 1254404, 2171428]),
  (16512, 23942, 1, [19168, 156290, 25222, 180866, 2146498, 84354, 543874, 1066146, 2179234, 3162274, 17586, 18610, 18642, 18658, 19078, 19138, 19602, 20690, 24754, 49362, 49798, 84102, 149650, 150658, 215170, 542866, 545410, 1073314]),
  (4227072, 16452, 1, [4755476, 4818432, 4752912, 4292690, 5013528, 5013584, 6852624, 4817412, 4886530, 5013576, 4751388, 4751442, 4751892, 4816916, 4817936, 6849040]),
  (4194306, 106264, 2, [4196427, 4199555, 6422666, 4886530, 4292690, 4308995, 4212762, 4270086, 4802562, 4850818, 4332546, 6425602, 6295746, 4409346, 4931586, 4392966, 6427650, 6359058, 4870146, 4392066, 6439042, 4214930, 4261970, 4378626, 4407426, 4737042, 4786194, 4866178, 6294546, 6359106]),
  (262176, 18109, 1, [352292, 348256, 1310821, 1343588, 1329248, 1460256, 3424292, 1376300, 1376672, 1319012, 1321056, 1335332, 1335392, 1351776, 1376356, 1384488, 1384736, 1466400]),
  (8448, 23483, 1, [353536, 25416, 1319688, 1352448, 5529856, 274784, 401704, 2892040, 4497728, 270689, 271176, 271681, 271712, 287552, 336641, 352514, 406272, 418560, 419072, 795393, 1319208, 1319681, 2367809, 3416328, 6562112]),
  (655360, 8500, 1, [2769040, 3801232, 2756880, 933968, 5112192, 3817600, 6963328, 6950976, 8011776]),
  (131104, 19132, 1, [1205280, 1189408, 3286048, 221224, 1452064, 1253416, 394536, 401704, 402528, 205600, 2761760, 140896, 157216, 402720, 403552, 417888, 418848, 1204264, 1450024, 1466400]),
  (32800, 16413, 1, [98984, 1159200, 110640, 4300836, 2138660, 41648, 43568, 1221152, 2138273, 41524, 106548, 107044, 303280, 1090084, 1155108, 3187232]),
  (524416, 31236, 1, [689281, 558225, 524977, 528785, 530577, 1573265, 543888, 819856, 917650, 3801232, 525468, 525490, 527506, 541842, 557212, 557716, 558228, 561304, 656530, 671890, 672912, 688274, 689296, 819346, 1573041, 2658448, 2769040, 4719762, 4719768, 4719792]),
  (2359296, 15894, 1, [3408068, 2885792, 3408018, 3416224, 3410496, 3409930, 3408161, 3410433, 3424292, 3409985, 3416097, 3416100, 3416194, 3416196, 3416208, 3416352]),
  (20480, 21185, 1, [414464, 151578, 21778, 20944, 21777, 152600, 184344, 413776, 675920, 4509712, 20755, 20882, 152594, 152848, 184338, 185360, 282706, 315410, 413714, 675858]),
  (9, 20531, 1, [795, 525593, 1565, 5149, 525641, 5244425, 813, 132365, 8973, 1048877, 1049357, 1049629, 1049869, 1049881, 1050125, 1057037, 1081613, 1081625, 1573145]),
  (4194816, 14209, 1, [4202000, 4731396, 4723220, 4719252, 4818432, 4739712, 4719440, 4752912, 6820368, 4723344, 4751892, 6849040]),
  (2101248, 92709, 2, [2363681, 2233353, 2691616, 2167874, 2756880, 6329376, 3182626, 2166929, 2135060, 2232850, 2167828, 6427650, 2166930, 2167826, 2233362, 3150113, 3215394, 6296594, 6329360]),
  (384, 12583, 1, [20944, 98705, 33228, 45456, 164248, 299394, 307584, 33171, 98706]),
  (131080, 29263, 1, [1212457, 1232904, 1216536, 1180824, 3293196, 3294216, 1180685, 1246220, 1246344, 3277833, 3280905, 3285128, 2233353, 1180700, 1197096, 1212429, 1245197, 3277836, 3285004, 5375016, 7471116, 7472136, 7487496]),
  (2097153, 20584, 1, [3155009, 7405633, 3410433, 3277833, 2230465, 3149969, 3215489, 3277345, 3280905, 3148041, 3154081, 3293217, 3294209, 3409985, 3416129, 7602241]),
  (2113536, 15776, 1, [3817600, 2179234, 2245666, 3294240, 6373536, 3162274, 3293217, 2245153, 3424292, 3163170, 7356449, 7487520]),
  (1056, 26752, 1, [1058096, 1213984, 5244208, 410672, 656434, 165424, 296112, 13872, 534064, 525876, 4232240, 9780, 34356, 148530, 1049654, 1049778, 1057968, 1082420, 1213488]),
  (80, 17471, 1, [689232, 560208, 1605716, 688212, 819282, 99664, 4292690, 4719440, 525906, 559186, 4751442, 5013584]),
  (1056, 22860, 1, [1189408, 1205280, 3286048, 5244208, 165424, 410672, 656434, 6947872, 1213984, 394536, 7472160, 148530, 402720, 1197096, 1213488, 3294240, 5375016]),
  (65537, 27083, 1, [196685, 122885, 2171401, 1122565, 197381, 339973, 4260485, 74253, 74501, 90373, 98333, 106757, 336389, 1114189, 1122317, 1126405, 1146893, 1155077, 1245197, 1384453]),
  (32800, 33467, 1, [98984, 34356, 98406, 4292660, 4300836, 2138660, 2132516, 3179044, 4227117, 41524, 43556, 98358, 98860, 106548, 107044, 1081389, 1081900, 1082916, 1090084, 1146918, 1146924, 1146980, 1155108, 1343532]),
  (4227072, 24579, 1, [4358916, 5013516, 6341128, 4227612, 4817412, 6324748, 6324756, 4752912, 6857216, 4818432, 4236036, 4301316, 4751388, 4751892, 4760068, 6332932, 6849040]),
  (262145, 20777, 1, [1376325, 852737, 5570565, 3410433, 1442309, 271877, 394757, 336389, 336641, 1319429, 1319681, 1321473, 1384453, 3416577]),
  (544, 22446, 1, [1055520, 2132516, 1573476, 19168, 66404, 10852, 11104, 43556, 1051236, 1057380, 1059364, 1059424, 1059616, 3148324]),
  (262272, 23594, 1, [296160, 296112, 303280, 303760, 393936, 404608, 271536, 4523152, 263378, 307344, 394386, 394448, 1319088]),
  (2099200, 19169, 1, [2165314, 3737856, 2165316, 6359616, 6359556, 3148356, 3410496, 3148324, 3410433, 3213322, 3213324, 3213380]),
  (262208, 14400, 1, [917601, 5013584, 393936, 394832, 413776, 933968, 819282, 2900544, 802898]),
  (263168, 22023, 1, [2368548, 394536, 404608, 410672, 271536, 287792, 296160, 403008, 271712, 402528, 402720, 404544, 418848]),
  (524296, 20411, 1, [525593, 536617, 1581336, 622617, 525641, 1671177, 5767241, 1573145, 1581097, 1581321, 1605657, 5767209]),
  (1152, 44519, 1, [119936, 87170, 543874, 1066146, 7362, 4199555, 328838, 1115270, 4392066, 5267, 5330, 7314, 17586, 19602, 21650, 66710, 70802, 148626, 150658, 197778, 214146, 328850, 541842, 672898, 4199570, 4261010]),
  (520, 34304, 1, [6341128, 1344012, 3179020, 1344264, 3150346, 5244425, 5251656, 1081900, 1082124, 3150348, 3154441, 3154444, 3408396, 3416584, 5243405, 5251596, 6324748, 7340553, 7340556, 7348744]),
  (131088, 24319, 1, [689232, 720946, 688212, 201808, 722192, 202832, 675920, 933968, 2756880, 675858, 692242, 721938, 721940, 725010]),
  (384, 21078, 1, [10664, 10658, 8611, 1049009, 2474, 530817, 4194785, 435, 6531, 10627, 12675, 1057185]),
  (262145, 33704, 1, [1442309, 1321473, 1384451, 852737, 5570565, 3410433, 3408161, 5570625, 336641, 1319201, 1319429, 1319681, 1351937, 1376325, 1384453, 1384705, 3416321, 3416577, 7602433]),
  (524416, 37790, 1, [543888, 917650, 2769040, 6832272, 1573042, 2885792, 530577, 524977, 819856, 1573041, 2658448, 3801232, 6819984, 7078032, 525490, 526514, 527506, 542866, 819346, 4719792]),
  (68, 29168, 1, [98406, 196685, 66404, 33228, 718, 66126, 67662, 98390, 100422, 100428, 327758, 328268, 1114189, 1116236, 1146956, 1376332]),
  (1152, 38475, 1, [543874, 396418, 404608, 134352, 150672, 543888, 689281, 1205376, 4850818, 134290, 148626, 150658, 181392, 197778, 214146, 394386, 396480, 656530, 672898, 672912, 689296]),
  (524352, 15530, 1, [2900544, 1591361, 542801, 917601, 933968, 675920, 802898]),
  (65, 29506, 1, [327763, 263251, 272451, 917601, 1310821, 270437, 271681, 2367809, 2368577, 24675, 270689, 1319009, 1321025, 3416129]),
  (131584, 45394, 1, [189056, 156290, 209410, 418308, 210432, 403008, 205600, 1450624, 414464, 156166, 156256, 156420, 157216, 172804, 188932, 205572, 401988, 402948, 406272, 418368, 418560, 419328, 1450500]),
  (262400, 21856, 1, [414464, 795393, 307584, 401704, 5529856, 5112192, 274818, 402720, 406272, 418560, 419072]),
  (40, 31764, 1, [852012, 4227117, 4204588, 536617, 4719784, 794668, 1581097, 1581100, 1638444, 4726828, 5242925, 5767209, 5767212, 5775400]),
  (98304, 39172, 1, [622617, 4818432, 4292660, 103568, 4292690, 99664, 626708, 628752, 99476, 103444, 622620, 623636, 624658, 626706, 4292630, 4816914, 4816916, 4817936]),
  (2176, 39595, 1, [543874, 530577, 530818, 7368, 7320, 530817, 543888, 2259, 6291, 6298, 6354, 6802, 7314, 7362, 7376, 71826, 527506]),
  (520, 40258, 1, [329288, 328268, 274968, 1319688, 1344264, 25416, 5251656, 9036, 270924, 271176, 274956, 336396, 1057356, 1311308, 1319436, 1319496, 2368012, 3416584]),
  (16416, 33807, 1, [221224, 213034, 410672, 2245666, 22056, 1197096, 2245153, 5390376, 148530, 156256, 157216, 418848, 1204264, 1205280, 3294240]),
  (6144, 40881, 1, [4202000, 7362, 202832, 334464, 7368, 7320, 530577, 6291, 6298, 6354, 6802, 7314, 7376, 7698, 71762, 71826, 72322]),
  (16416, 26150, 1, [2245153, 3163170, 5263393, 5390376, 3424292, 6373536, 3162274, 3293217, 3294240, 7356449, 7487520]),
  (131104, 33994, 1, [165424, 1213984, 2761760, 156256, 2245153, 3277345, 205600, 1221152, 140896, 157216, 1189408, 1205280, 3285536, 3286048]),
  (33024, 35954, 1, [101122, 99078, 1344264, 1352448, 109312, 1147141, 1148164, 4358916, 107268, 172804, 1082124, 1090308, 1155332, 4236036]),
  (768, 30856, 1, [4213505, 156420, 4358916, 17166, 21254, 414464, 418560, 25349, 25350, 25356, 148229, 197381]),
  (20480, 61580, 1, [21523, 21778, 152579, 21763, 21254, 1069070, 86114, 544842, 545410, 22056, 20510, 20531, 21006, 21554, 21650, 87170, 151578, 152594, 153090, 218114, 544794, 1069091, 1069098]),
  (2113536, 34839, 1, [3817600, 8011776, 3293217, 3162274, 3424292, 6373536, 2245153, 2245666, 3163170, 3294240, 7356449, 7487496, 7487520]),
  (4104, 35231, 1, [1054745, 1216536, 397338, 1232904, 2233353, 3149962, 3150346, 151578, 1052699, 1052701, 1052715, 1054731, 3280905]),
  (262272, 35484, 1, [334464, 393936, 275088, 6557888, 4460752, 4523152, 6557840, 266450, 274578, 299154, 307344, 331922, 2363538]),
  (524800, 36985, 1, [550401, 534052, 534064, 2662928, 525876, 624132, 525906, 4818432, 534036, 558612, 565780, 827920, 4752912]),
  (5, 40009, 1, [196685, 339973, 1376325, 1442309, 5570565, 394757, 213253, 4260485, 74253, 74501, 197381, 336389, 1245197, 1384453]),
  (540672, 37291, 1, [1591361, 543888, 542801, 802898, 870402, 5064704, 543874, 4802562, 542802, 542866, 543762, 804930, 4737042]),
  (5120, 66778, 1, [5426, 21523, 136722, 4202000, 22056, 152600, 21777, 54416, 5149, 7320, 4232240, 5654, 5660, 7698, 13616, 13844, 13872, 21554, 21650, 21778, 152594, 152848, 185360]),
  (655360, 37899, 1, [5112192, 4850818, 6947872, 689281, 3817600, 2769040, 3801232, 6963328, 656530, 672898, 672912, 689296, 4866178]),
  (4325376, 35148, 1, [6424864, 6950976, 7475712, 4332546, 6425602, 6427650, 6422666, 6438922, 6439042, 6947872, 7472136, 7472160]),
  (6291456, 35798, 1, [6424864, 6425602, 6329376, 6947872, 7472160, 6824992, 6294546, 6556680, 6427650, 6818832, 7349280, 7472136]),
  (65537, 24234, 1, [196685, 741377, 122885, 197381, 213253, 2179393, 90373, 217091]),
  (2097216, 33686, 1, [2138436, 3155009, 2368577, 2367809, 6562112, 6553921, 2179393, 6293825, 6332736, 3416129]),
  (1536, 40508, 1, [314880, 1213984, 394757, 624132, 1052166, 1060356, 34356, 165396, 402948, 558612, 1082916, 1213956]),
  (2621440, 38196, 1, [6950976, 6963328, 2658440, 7078032, 2769040, 3801232, 2756880, 3817600, 2658448, 6819984, 6832272]),
  (528384, 64861, 1, [544842, 4886530, 545410, 530818, 4739712, 2658440, 528538, 528786, 529042, 530578, 544794, 544914, 561298, 561304, 4722834, 4739202, 4739216, 4755474]),
  (16512, 43792, 1, [20944, 119936, 150672, 543888, 180432, 215424, 19602, 20882, 148626, 180370, 181392, 672912]),
  (1025, 43882, 1, [148995, 2233353, 1229825, 3195905, 3294209, 1213445, 689281, 2147345, 152579, 152833, 165125, 3277833]),
  (96, 26250, 1, [530530, 24675, 274784, 13664, 5255264, 86114, 348256]),
  (2097280, 50421, 1, [2658440, 2146498, 6422666, 3149962, 3215490, 2363586, 6295746, 6557888, 2134162, 2166930, 2363538, 3149970, 6295698]),
  (262208, 48926, 1, [411744, 1329248, 348256, 917601, 413776, 418368, 933968, 802898, 2900544, 417888, 804930, 1335392]),
  (540672, 37263, 1, [2704392, 543888, 543762, 543874, 738306, 870402, 4802562, 5064704, 4735002]),
  (266240, 38343, 1, [405576, 397338, 266318, 301096, 399363, 4593728, 268362, 268482, 333890]),
  (2176, 89535, 1, [2885792, 2474, 10658, 10418, 403586, 530818, 2164874, 333954, 396418, 543874, 2230418, 2361538, 18610, 18658, 265410, 268482, 526514, 527506, 530578, 542866, 2164882]),
  (4196352, 47752, 1, [4729090, 4721922, 4204896, 4724784, 4724832, 4728868, 4730112, 6424864, 4720961, 6818112, 7080000]),
  (16640, 40205, 1, [1069317, 1068296, 1074433, 4212995, 4213505, 5529856, 7618816, 1073413, 7356673]),
  (263168, 53880, 1, [394832, 396480, 296160, 329288, 403008, 404544, 314880, 2362434, 265410, 271952, 273984, 296144]),
  (2097280, 35961, 1, [2230465, 6557888, 2363586, 6295746, 2146498, 2361538, 6422666, 6439042]),
  (4194336, 83939, 1, [5767220, 5244208, 5963808, 5767265, 4724784, 6824992, 6947872, 4719784, 4784180, 4719792, 5767209, 5767212, 5775396, 5775400, 5832740, 7872544, 7929888, 7995424]),
  (393216, 58603, 1, [399363, 411744, 1460256, 404544, 942082, 396418, 403586, 404608, 1452064, 403552, 412674, 417798]),
  (1025, 49628, 1, [1565, 550401, 5244425, 1058053, 271877, 394757, 1057925, 1050125, 1058309, 1181189]),
  (9, 60451, 1, [1049629, 5149, 1565, 1180685, 525641, 164109, 196685, 2233353, 3277833, 132365, 1049869, 1050125]),
  (288, 35376, 1, [4194785, 10664, 10658, 2474, 4204896, 6424864, 11104]),
  (264, 56721, 1, [795, 2132233, 164248, 1573145, 1344264, 164109, 1049881, 1081613, 1081625, 1082124, 3178761]),
  (20480, 52020, 1, [414464, 348256, 413776, 675920, 20944, 4509712, 282706, 315410, 348226, 413714]),
  (2097184, 63313, 1, [2363681, 3150113, 7344161, 6424864, 2245153, 3277345, 2367777, 3154209, 3293217, 3408161, 7340321, 7356449]),
  (5120, 56580, 1, [2233353, 6329376, 6427650, 2167874, 4199555, 4332546, 2167826, 2233362, 6296594, 6329360]),
  (2098176, 62783, 1, [2704392, 2769936, 2245650, 2147345, 2233353, 2245666, 3195905, 3277833, 3294209, 3294216, 3294240]),
  (262176, 68540, 1, [2363681, 274784, 401704, 394536, 917601, 270689, 271712, 274721, 402720, 1319201, 2367777, 3408161]),
  (266240, 46479, 1, [414464, 2363681, 299394, 399363, 274691, 274721, 274818, 406272]),
  (2098176, 58511, 1, [2167874, 7406594, 6358034, 2376722, 2704392, 2167828, 2171924, 2167826, 2245650, 6882320]),
  (294912, 54352, 1, [4490497, 829441, 4497728, 4501508, 5013516, 5013528, 5013576, 5013584, 5021700]),
  (16640, 60743, 1, [1073413, 1068296, 25416, 1073540, 17166, 2244876, 3162380, 25356, 155916, 1073420]),
  (524800, 48874, 1, [550401, 2900544, 811524, 827908, 827920, 2892304, 852737, 795393]),
  (2101248, 55315, 1, [7475712, 2691616, 2232850, 2756880, 6296084, 6820368, 6950976, 6819984, 6852624]),
  (133120, 60489, 1, [2230465, 399363, 404608, 396418, 403586, 6425602, 4593728, 396480, 404544]),
  (2359296, 102209, 1, [2363916, 2368548, 6561924, 2892040, 7086088, 6556680, 2368012, 3408396, 3416076, 3416328, 3416584, 6561804, 7602188, 7610372, 7610376]),
  (2162688, 61874, 1, [3215428, 2165314, 3737856, 6359106, 7405633, 6359616, 2179393, 2165316, 3213380]),
  (2113536, 83279, 1, [6341128, 8011776, 7356426, 2704392, 6373536, 6963328, 7094288, 6373506, 6438922, 6832272, 7487496, 7880712]),
  (4194560, 75461, 1, [4194785, 4204896, 4205376, 4213505, 4720961, 6293825, 6553921, 6424864, 4212995, 6818112]),
  (49152, 48901, 1, [2147345, 4308995, 119936, 3195905, 2146498, 2146450]),
  (160, 70091, 1, [98984, 10664, 2474, 65970, 1376672, 1573034, 1057192, 1114282]),
  (2056, 72260, 1, [1068296, 3213322, 2132233, 3148812, 6556680, 3409930, 3148041, 3213324]),
  (513, 102479, 1, [197251, 795, 11011, 2171401, 852737, 25347, 74253, 74499, 74501, 197381, 336641]),
  (136, 63145, 1, [2474, 10664, 98984, 33228, 164248, 1057192]),
  (528384, 140952, 1, [544842, 4739712, 675920, 741377, 4886530, 6950976, 544850, 675858, 741378, 4739090, 4739202, 4739216, 4870146]),
  (2101248, 89533, 1, [2233353, 2363681, 2166929, 2756880, 3149969, 3150097, 3150113, 3280905]),
  (6144, 149236, 1, [171264, 7368, 4332546, 202832, 4202000, 4593728, 7250, 7362, 7376, 138258, 138320, 171024, 4201490]),
  (278528, 116738, 1, [314880, 315398, 1359878, 319568, 2376722, 4509712, 311378, 313410, 315410, 410642]),
  (40, 125078, 1, [301096, 4204588, 852012, 794668, 536617, 4227117, 335916, 1058860, 1081389, 1318956]),
  (65, 136570, 1, [4194785, 5767241, 5767265, 525641, 4982849, 6553921, 917601, 525649, 4720961, 4981057]),
  (32769, 82183, 1, [829441, 1155329, 2132233, 1605657, 1671177, 622617]),
  (2359296, 104447, 1, [6556680, 2885792, 2368548, 2892040, 6561924, 7086088, 7086336]),
  (66560, 96965, 1, [119936, 345346, 99664, 353536, 4523152, 328850]),
  (544, 173584, 1, [1055520, 2132516, 3148324, 2691616, 1573476, 66404, 74532, 1581604, 3154468, 3179044]),
  (2359296, 147256, 1, [3408068, 2885792, 3424292, 2900544, 3410433, 3409985, 3410496])]

end Rook

end

section
-- Bit24

namespace Rook
set_option maxHeartbeats 0

def trim (n z : Nat) : Nat := Nat.rec z (fun _ t => t &&& (t-1)) n

private theorem removeLow (z : Nat) (hz : z ≠ 0) :
    let l := (z - (z &&& (z-1))).log2
    z.testBit l ∧ ∀ i, z.testBit i → l ≤ i ∧ (i ≠ l → (z &&& (z-1)).testBit i) := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    dsimp
    by_cases ho : z % 2 = 1
    · have h : z &&& (z-1) = z-1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases i with
        | zero => simp [show (z-1)%2 = 0 by omega]
        | succ i => rw [Nat.testBit_succ, Nat.testBit_succ,show (z-1)/2 = z/2 by omega]; simp
      rw [h, show z-(z-1)=1 by omega,show Nat.log2 1=0 by decide]
      refine ⟨by simp [ho],fun i hi => ⟨Nat.zero_le _,?_⟩⟩
      intro hn
      cases i with
      | zero => contradiction
      | succ i => rwa [Nat.testBit_succ,show (z-1)/2=z/2 by omega, ← Nat.testBit_succ]
    let y := z/2
    have hy : y ≠ 0 := by dsimp [y]; omega
    have h := ih y (by dsimp [y];omega) hy
    have hval : z &&& (z-1) = 2 * (y &&& (y-1)) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases i with
      | zero => simp [ho]
      | succ i =>
        rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,show (z-1)/2 = y-1 by dsimp [y];omega]
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.testBit_and]
    have hdiff : z - (z &&& (z-1)) = 2 * (y - (y &&& (y-1))) := by
      rw [hval]; have : z = 2*y := by dsimp [y];omega
      omega
    have hd : y - (y &&& (y-1)) ≠ 0 := by
      have hh : y &&& (y-1) ≤ y-1 := Nat.and_le_right
      omega
    rw [hdiff,Nat.log2_two_mul hd]
    constructor
    · rw [Nat.testBit_succ];exact h.1
    · intro i hi
      cases i with
      | zero => simp [ho] at hi
      | succ i =>
        rw [Nat.testBit_succ] at hi
        obtain ⟨hl,hm⟩ := h.2 i hi
        refine ⟨by omega, fun hn => ?_⟩
        rw [hval,Nat.testBit_succ,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact hm (by omega)

theorem low24 {z : Nat} (hz : z ≠ 0) : z.testBit (z - (z &&& (z-1))).log2 :=
  (removeLow z hz).1

theorem keep {z i : Nat} (h : z.testBit i) (hne : i ≠ (z - (z &&& (z-1))).log2) :
    (z &&& (z-1)).testBit i := ((removeLow z (by rintro rfl; simp at h)).2 i h).2 hne

theorem low_le {z i : Nat} (h : z.testBit i) : (z - (z &&& (z-1))).log2 ≤ i :=
  ((removeLow z (by rintro rfl; simp at h)).2 i h).1

theorem trim_nonzero (n z : Nat) (s : Finset Nat) (h : ∀ i ∈ s, z.testBit i) (hc : n < s.card) : trim n z ≠ 0 := by
  have aux : ∀ k ≤ n, ∃ t : Finset Nat, s.card ≤ t.card + k ∧ ∀ i ∈ t, (trim k z).testBit i := by
    intro k hk
    induction k with
    | zero => exact ⟨s,le_rfl,h⟩
    | succ k ih =>
      obtain ⟨t,ht,hb⟩ := ih (by omega)
      let i := (trim k z - (trim k z &&& (trim k z - 1))).log2
      refine ⟨t.erase i,?_,?_⟩
      · by_cases hi : i ∈ t
        · rw [Finset.card_erase_of_mem hi];omega
        · rw [Finset.erase_eq_of_notMem hi];omega
      · intro j hj
        obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
        exact keep (hb j hj) hn
  obtain ⟨t,ht,hb⟩ := aux n le_rfl
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  intro he
  specialize hb i hi
  simp [he] at hb
#print axioms trim_nonzero
end Rook

end

section
-- Adj86


namespace Rook
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace A86

def col (q : List ℕ) (j : ℕ) : ℕ :=
  q.foldr (fun m t => (t <<< 1) ||| ((m >>> j) &&& 1)) 0

def tally (q : List ℕ) (x n : ℕ) : ℕ × ℕ × ℕ :=
  Nat.rec (0,0,0) (fun j p =>
    if (x >>> j) &&& 1 == 0 then p else
      let z := col q j
      (p.1 ||| z, p.2.1 ||| (p.1 &&& z), p.2.2 ||| (p.2.1 &&& z))) n
end A86
open A86

def adj86 (q : List ℕ) (x : ℕ) : ℕ := (2^q.length-1) ^^^ (tally q x 23).2.2

private theorem col_bit (q : List ℕ) (i j : ℕ) (hi : i < q.length) :
    (col q j).testBit i = (q[i]?.getD 0).testBit j := by
  induction q generalizing i with
  | nil => simp at hi
  | cons x q ih =>
    change (((col q j) <<< 1) ||| ((x >>> j) &&& 1)).testBit _ = _
    rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_shiftLeft]
      simp [ih i (by simpa using hi),show Nat.testBit 1 (i+1) = false by rw [Nat.testBit_succ]; simp]

private theorem nonzeroBit (x j : ℕ) (h : ((x >>> j) &&& 1 == 0) = false) : x.testBit j := by
  by_contra! hn
  have e : (x >>> j) &&& 1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_shiftRight]
    cases i with
    | zero => simp [hn]
    | succ i => simp [show Nat.testBit 1 (i+1) = false by rw [Nat.testBit_succ]; simp]
  simp [e] at h

private theorem boundTally (q : List ℕ) (x i n : ℕ) (hi : i < q.length) :
    let z := x &&& (q[i]?.getD 0)
    let c := ((range n).filter (fun j => z.testBit j)).card
    let p := tally q x n
    (p.1.testBit i → 1 ≤ c) ∧ (p.2.1.testBit i → 2 ≤ c) ∧ (p.2.2.testBit i → 3 ≤ c) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    let z := x &&& (q[i]?.getD 0)
    let c := ((range n).filter (fun j => z.testBit j)).card
    let d := ((range (n+1)).filter (fun j => z.testBit j)).card
    have le : c ≤ d := card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have gt (h : z.testBit n) : c < d := by
      dsimp [c,d]
      rw [range_add_one,filter_insert]
      simp [h]
    let p := tally q x n
    change (p.1.testBit i → 1 ≤ c) ∧ (p.2.1.testBit i → 2 ≤ c) ∧ (p.2.2.testBit i → 3 ≤ c) at ih
    let r := tally q x (n+1)
    change (r.1.testBit i → 1 ≤ d) ∧ (r.2.1.testBit i → 2 ≤ d) ∧ (r.2.2.testBit i → 3 ≤ d)
    have er : r = (if (x >>> n) &&& 1 == 0 then p else
        (p.1 ||| col q n, p.2.1 ||| (p.1 &&& col q n), p.2.2 ||| (p.2.1 &&& col q n))) := rfl
    rw [er]
    split
    · exact ⟨fun h => (ih.1 h).trans le,fun h => (ih.2.1 h).trans le,fun h => (ih.2.2 h).trans le⟩
    · rename_i h
      have aux (hy : (col q n).testBit i) : c < d := by
        apply gt
        rw [col_bit _ _ _ hi] at hy
        simp [z,Nat.testBit_and,hy,nonzeroBit x n (by simpa using h)]
      simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      exact ⟨fun h => h.elim (fun t => (ih.1 t).trans le) (fun t => by have := aux t; omega),
        fun h => h.elim (fun t => (ih.2.1 t).trans le) (fun t => Nat.succ_le_of_lt (lt_of_le_of_lt (ih.1 t.1) (aux t.2))),
        fun h => h.elim (fun t => (ih.2.2 t).trans le) (fun t => Nat.succ_le_of_lt (lt_of_le_of_lt (ih.2.1 t.1) (aux t.2)))⟩

theorem adj86_bit (q : List ℕ) (x i : ℕ) (hi : i < q.length)
    (h : clash86 x (q[i]?.getD 0) = false) : (adj86 q x).testBit i := by
  have no : (tally q x 23).2.2.testBit i = false := by
    by_contra! h1
    have c := (boundTally q x i 23 hi).2.2 (by simpa using h1)
    have ne := trim_nonzero 2 _ _ (fun j hj => (mem_filter.mp hj).2) c
    exact ne (by simpa [clash86] using! h)
  simp [adj86,Nat.testBit_xor,no,hi]
#print axioms adj86_bit
end Rook

end

section
-- Fast86


namespace Rook
open Finset SmallLeave
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Prep86
def rowsAux (q : List ℕ) (L : List ℕ) := L.foldr (fun x z => (z <<< 256) ||| adj86 q x) (0:ℕ)
def rows (q : List ℕ) := rowsAux q q
lemma rows_aux (q L : List ℕ) (i j : ℕ) (hi : i < L.length) (hj : j < q.length)
    (h : clash86 (L[i]?.getD 0) (q[j]?.getD 0) = false) : (rowsAux q L).testBit (i*256+j) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    change (((rowsAux q L) <<< 256) ||| adj86 q x).testBit _ = true
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [adj86_bit q x j hj h]
    | succ i =>
      have hz := ih i (by simpa using hi) h
      rw [Nat.testBit_shiftLeft]
      have le : 256 ≤ (i+1)*256+j := by omega
      rw [show (i+1)*256+j-256 = i*256+j by omega,hz]
      simp [le]
end Prep86

def fastRun86 (A : Nat) : Nat → Nat → Nat → Bool
| 0, _, _ => false
| f+1, z, r =>
  if r == 0 then false else
  if trim (r-1) z == 0 then true else
  let y := z &&& (z-1)
  let i := (z-y).log2
  fastRun86 A f (y &&& (A >>> (i*256))) (r-1) && fastRun86 A f y r

theorem fastSound86 (A f z r : Nat) (s : Finset Nat)
    (hit : ∀ i ∈ s, z.testBit i)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A >>> (i*256)).testBit j)
    (h : fastRun86 A f z r = true) : s.card < r := by
  induction f generalizing z r s with
  | zero => simp [fastRun86] at h
  | succ f ih =>
    rw [fastRun86] at h
    by_cases hr0 : r = 0
    · simp [hr0] at h
    by_contra! hsize
    have hnz := trim_nonzero (r-1) z s hit (by omega)
    simp only [beq_iff_eq, hr0, hnz, ↓reduceIte, Bool.and_eq_true] at h
    let y := z &&& (z-1)
    let i := (z-y).log2
    by_cases hi : i ∈ s
    · have hh := ih _ _ (s.erase i) (fun j hj => by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        rw [Nat.testBit_and,keep (hit j hj) hne,he i hi j hj hne.symm];rfl)
        (fun j hj k hk => he j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)) h.1
      rw [card_erase_of_mem hi] at hh
      omega
    · exact (not_lt_of_ge hsize) (ih y r s (fun j hj => keep (hit j hj) (by rintro rfl; contradiction)) he h.2)

def fastOK86 (k : ℕ) (q : List ℕ) := fastRun86 (Prep86.rows q) (q.length+1) (2^q.length-1) (k+1)

theorem fast86 {L C : Code} (h : Arc86 L C) (k : ℕ) (q : List ℕ) (hq : fastOK86 k q = true) :
    (C.filter fun w => q.contains (mask w)).card ≤ k := by
  let T := C.filter fun w => q.contains (mask w)
  let f (w : Word) := q.idxOf (mask w)
  have lt (w) (hw : w ∈ T) : f w < q.length := List.idxOf_lt_length_of_mem (by simpa using (mem_filter.mp hw).2)
  have eq (w) (hw : w ∈ T) : q[f w]?.getD 0 = mask w := by
    rw [List.getElem?_eq_getElem (lt w hw)]
    exact List.getElem_idxOf (lt w hw)
  have inj : Set.InjOn f T := by
    intro x hx y hy e
    have he := eq x hx
    rw [e,eq y hy] at he
    ext i; simp only [← bit_mask,he]
  change #T ≤ _
  rw [← card_image_of_injOn inj]
  apply Nat.le_of_lt_succ; refine fastSound86 _ _ _ (k+1) _ ?_ ?_ hq
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    simp [lt w hw]
  intro i hi j hj hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  rw [Nat.testBit_shiftRight]
  apply Prep86.rows_aux q q _ _ (lt _ ha) (lt _ hb)
  rw [eq _ ha,eq _ hb]
  by_contra! hc
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (clash_sound86 a b (by simpa using hc))
  apply hn; congr 1
  exact card_le_one.mp (h.three s hc) a (mem_filter.mpr ⟨(mem_filter.mp ha).1,hs.trans inter_subset_left⟩)
    b (mem_filter.mpr ⟨(mem_filter.mp hb).1,hs.trans inter_subset_right⟩)
#print axioms fast86
end Rook

end

section
-- Fast85


namespace Rook
open Finset SmallLeave
abbrev fastOK85 := fastOK86
theorem fast85 {L C : Code} (h : Arc85 L C) (k : ℕ) (q : List ℕ) (hq : fastOK85 k q = true) :
    (C.filter fun w => q.contains (mask w)).card ≤ k := by
  let T := C.filter fun w => q.contains (mask w)
  let f (w : Word) := q.idxOf (mask w)
  have lt (w) (hw : w ∈ T) : f w < q.length := List.idxOf_lt_length_of_mem (by simpa using (mem_filter.mp hw).2)
  have eq (w) (hw : w ∈ T) : q[f w]?.getD 0 = mask w := by
    rw [List.getElem?_eq_getElem (lt w hw)]
    exact List.getElem_idxOf (lt w hw)
  have inj : Set.InjOn f T := by
    intro x hx y hy e
    have he := eq x hx
    rw [e,eq y hy] at he
    ext i; simp only [← bit_mask,he]
  change #T ≤ _
  rw [← card_image_of_injOn inj]
  apply Nat.le_of_lt_succ; refine fastSound86 _ _ _ (k+1) _ ?_ ?_ hq
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    simp [lt w hw]
  intro i hi j hj hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  rw [Nat.testBit_shiftRight]
  apply Prep86.rows_aux q q _ _ (lt _ ha) (lt _ hb)
  rw [eq _ ha,eq _ hb]
  by_contra! hc
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (clash_sound86 a b (by simpa using hc))
  apply hn; congr 1
  exact card_le_one.mp (h.three s hc) a (mem_filter.mpr ⟨(mem_filter.mp ha).1,hs.trans inter_subset_left⟩)
    b (mem_filter.mpr ⟨(mem_filter.mp hb).1,hs.trans inter_subset_right⟩)
#print axioms fast85
end Rook

end

section
-- Batch85_0


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_0 : (((cuts85_4.drop 0).take 13).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_0
end Rook

end

section
-- Batch85_1


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_1 : (((cuts85_4.drop 13).take 12).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_1
end Rook

end

section
-- Batch85_2


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_2 : (((cuts85_4.drop 25).take 8).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_2
end Rook

end

section
-- Batch85_3


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_3 : (((cuts85_4.drop 33).take 9).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_3
end Rook

end

section
-- Batch85_4


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_4 : (((cuts85_4.drop 42).take 6).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_4
end Rook

end

section
-- Batch85_5


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_5 : (((cuts85_4.drop 48).take 5).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_5
end Rook

end

section
-- Batch85_6


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_6 : (((cuts85_4.drop 53).take 9).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_6
end Rook

end

section
-- Batch85_7


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_7 : (((cuts85_4.drop 62).take 6).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_7
end Rook

end

section
-- Batch85_8


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_8 : (((cuts85_4.drop 68).take 6).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_8
end Rook

end

section
-- Batch85_9


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_9 : (((cuts85_4.drop 74).take 5).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_9
end Rook

end

section
-- Batch85_10


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_10 : (((cuts85_4.drop 79).take 4).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_10
end Rook

end

section
-- Batch85_11


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_11 : (((cuts85_4.drop 83).take 3).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_11
end Rook

end

section
-- Batch85_12


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_12 : (((cuts85_4.drop 86).take 2).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_12
end Rook

end

section
-- Batch85_13


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_13 : (((cuts85_4.drop 88).take 4).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_13
end Rook

end

section
-- Batch85_14


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_14 : (((cuts85_4.drop 92).take 4).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_14
end Rook

end

section
-- Batch85_15


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_15 : (((cuts85_4.drop 96).take 4).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_15
end Rook

end

section
-- Batch85_16


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_16 : (((cuts85_4.drop 100).take 12).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_16
end Rook

end

section
-- Batch85_17


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_17 : (((cuts85_4.drop 112).take 7).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_17
end Rook

end

section
-- Batch85_18


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_18 : (((cuts85_4.drop 119).take 10).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_18
end Rook

end

section
-- Batch85_19


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_19 : (((cuts85_4.drop 129).take 3).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_19
end Rook

end

section
-- Batch85_20


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_20 : (((cuts85_4.drop 132).take 7).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_20
end Rook

end

section
-- Batch85_21


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_21 : (((cuts85_4.drop 139).take 2).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_21
end Rook

end

section
-- Batch85_22


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_22 : (((cuts85_4.drop 141).take 4).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_22
end Rook

end

section
-- Batch85_23


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_23 : (((cuts85_4.drop 145).take 13).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_23
end Rook

end

section
-- Batch85_24


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_24 : (((cuts85_4.drop 158).take 6).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_24
end Rook

end

section
-- Batch85_25


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_25 : (((cuts85_4.drop 164).take 28).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_25
end Rook

end

section
-- Batch85_26


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_26 : (((cuts85_4.drop 192).take 17).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_26
end Rook

end

section
-- Batch85_27


namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_27 : (((cuts85_4.drop 209).take 186).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_27
end Rook

end

section
-- Ok85




























namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false
private def okCuts85 (cs : Cuts85) := cs.all fun c => fastOK85 c.2.2.1 c.2.2.2

private lemma splitChecks (p q : Cuts85) (i : ℕ) (h : okCuts85 (p.take i))
    (he : q = p.drop i) (h' : okCuts85 q) : okCuts85 p := by
  unfold okCuts85 at *
  subst q
  rw [← List.take_append_drop i p, List.all_append, h, h']; rfl

private theorem testCuts85 : okCuts85 cuts85_4 = true := by
  refine splitChecks _ (cuts85_4.drop 13) 13 batch85_0 rfl ?_
  refine splitChecks _ (cuts85_4.drop 25) 12 batch85_1 rfl ?_
  refine splitChecks _ (cuts85_4.drop 33) 8 batch85_2 rfl ?_
  refine splitChecks _ (cuts85_4.drop 42) 9 batch85_3 rfl ?_
  refine splitChecks _ (cuts85_4.drop 48) 6 batch85_4 rfl ?_
  refine splitChecks _ (cuts85_4.drop 53) 5 batch85_5 rfl ?_
  refine splitChecks _ (cuts85_4.drop 62) 9 batch85_6 rfl ?_
  refine splitChecks _ (cuts85_4.drop 68) 6 batch85_7 rfl ?_
  refine splitChecks _ (cuts85_4.drop 74) 6 batch85_8 rfl ?_
  refine splitChecks _ (cuts85_4.drop 79) 5 batch85_9 rfl ?_
  refine splitChecks _ (cuts85_4.drop 83) 4 batch85_10 rfl ?_
  refine splitChecks _ (cuts85_4.drop 86) 3 batch85_11 rfl ?_
  refine splitChecks _ (cuts85_4.drop 88) 2 batch85_12 rfl ?_
  refine splitChecks _ (cuts85_4.drop 92) 4 batch85_13 rfl ?_
  refine splitChecks _ (cuts85_4.drop 96) 4 batch85_14 rfl ?_
  refine splitChecks _ (cuts85_4.drop 100) 4 batch85_15 rfl ?_
  refine splitChecks _ (cuts85_4.drop 112) 12 batch85_16 rfl ?_
  refine splitChecks _ (cuts85_4.drop 119) 7 batch85_17 rfl ?_
  refine splitChecks _ (cuts85_4.drop 129) 10 batch85_18 rfl ?_
  refine splitChecks _ (cuts85_4.drop 132) 3 batch85_19 rfl ?_
  refine splitChecks _ (cuts85_4.drop 139) 7 batch85_20 rfl ?_
  refine splitChecks _ (cuts85_4.drop 141) 2 batch85_21 rfl ?_
  refine splitChecks _ (cuts85_4.drop 145) 4 batch85_22 rfl ?_
  refine splitChecks _ (cuts85_4.drop 158) 13 batch85_23 rfl ?_
  refine splitChecks _ (cuts85_4.drop 164) 6 batch85_24 rfl ?_
  refine splitChecks _ (cuts85_4.drop 192) 28 batch85_25 rfl ?_
  refine splitChecks _ (cuts85_4.drop 209) 17 batch85_26 rfl ?_
  refine splitChecks _ (cuts85_4.drop 395) 186 batch85_27 rfl ?_
  rfl

theorem ok85_4 : GoodCuts85 cuts85_4 := by
  intro L C h c hc
  have e := testCuts85
  unfold okCuts85 at e
  exact fast85 h _ _ (List.all_eq_true.mp e c hc)
#print axioms ok85_4
end Rook

end

section
-- ArcData24

namespace Rook
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000
def ms24_0 : List ℕ := [2097167, 2097392, 2100992, 2158592, 3080192, 4264208, 4334081, 4472866, 4719684, 4229256, 74792, 82564, 136322, 147784, 268353, 534546, 557345, 1066001, 1146946, 1181732, 1319296, 1577480]
def arcs24_0 : List ℕ := [822, 826, 828, 851, 853, 854, 870, 915, 921, 922, 938, 963, 1334, 1436, 1590, 1626, 1635, 1737, 2453, 2502, 2617, 2652, 2666, 2723, 4454, 4524, 4659, 4661, 4662, 4694, 4710, 4902, 4934, 4962, 4964, 5669, 5684, 6442, 7196, 8533, 8550, 8796, 8806, 8906, 8988, 8998, 9012, 9030, 9044, 9058, 9060, 9539, 10828, 11397, 12341, 12380, 12390, 12437, 12441, 12444, 12453, 12492, 12582, 12614, 12642, 12644, 12838, 12852, 12870, 12884, 12898, 12900, 13062, 13090, 13092, 13122, 13124, 13152, 13573, 13844, 13904, 14604, 15008, 18819, 18985, 19000, 20540, 20566, 20649, 21074, 21251, 21796, 22112, 22556, 22584, 22790, 22944, 23088, 23564, 24677, 24771, 24884, 25392, 25862, 26178, 26785, 26885, 27232, 27840, 33174, 33334, 33338, 33340, 33365, 33369, 33372, 33388, 33427, 33558, 33562, 33564, 33620, 33682, 33846, 34070, 34074, 34076, 34196, 34326, 34330, 34332, 34342, 34354, 34356, 34377, 34392, 34497, 35156, 35349, 35412, 36918, 36922, 36924, 36956, 36972, 37013, 37316, 37395, 37397, 37398, 37414, 37426, 37428, 37460, 37476, 37521, 37638, 37700, 37824, 37916, 37940, 37976, 38156, 38405, 38420, 38436, 38448, 38480, 38496, 39174, 39430, 39444, 39458, 39472, 39956, 39984, 41045, 41049, 41052, 41109, 41126, 41157, 41244, 41300, 41500, 41510, 41524, 41548, 41556, 41560, 41572, 41634, 41734, 41738, 41740, 41748, 41752, 41796, 41808, 42117, 42132, 42177, 42246, 42260, 42320, 42502, 42516, 42576, 42640, 42688, 43332, 43588, 43616, 44037, 49212, 49430, 49554, 49690, 49720, 49938, 50438, 50698, 50784, 51284, 51462, 51476, 51715, 51760, 51792, 51808, 52230, 52320, 66099, 66137, 67009, 67676, 67747, 67971, 68002, 68121, 68131, 68145, 68184, 70179, 72226, 73813, 74053, 76037, 76100, 84227, 88074, 90371, 92417, 98841, 100373, 100881, 100912, 101381, 101396, 103429, 103937, 104992, 105476, 106517, 106641, 108549, 108804, 116784, 131477, 131642, 131670, 131862, 131890, 132636, 133521, 135225, 135764, 139420, 140564, 143388, 143444, 152112, 154128, 163898, 163925, 163989, 164037, 164118, 164244, 164374, 164378, 164380, 164394, 164402, 164408, 164436, 164614, 164626, 164628, 164752, 164892, 165140, 165388, 165396, 165400, 165424, 165456, 165472, 166480, 166992, 167957, 167961, 167964, 167992, 168020, 168468, 168496, 168516, 168528, 168544, 168708, 170512, 172060, 172116, 172180, 172228, 172294, 172308, 173076, 173136, 173316, 173328, 175168, 180246, 180754, 180784, 181792, 182275, 182786, 182800, 196659, 196693, 196761, 197146, 197170, 197410, 197893, 198224, 198681, 198801, 198915, 199041, 199178, 199192, 199248, 199760, 201312, 204884, 205062, 207040, 208964, 215043, 217121, 229397, 229401, 229404, 229521, 229912, 229936, 230405, 230420, 230660, 230928, 231441, 231952, 232449, 232464, 233477, 233481, 233484, 234016, 236032, 237588, 237712, 237828, 239872, 245808, 247809, 247824, 248832, 262460, 262486, 262709, 262713, 262716, 262742, 262746, 262748, 262764, 262803, 262809, 262810, 262825, 262858, 262931, 262933, 262934, 262937, 262938, 262940, 262956, 262964, 262968, 262982, 262994, 262996, 263012, 263258, 263324, 263333, 263446, 263450, 263452, 263476, 263506, 263702, 263706, 263708, 263717, 263732, 263754, 263762, 263768, 263817, 263832, 263841, 263880, 264476, 264504, 264732, 264760, 265244, 265364, 266300, 266396, 266412, 266540, 266774, 266804, 267014, 267044, 267292, 267316, 267532, 267556, 267796, 267812, 267824, 270389, 270428, 270876, 270900, 270918, 270922, 270924, 270932, 270936, 270948, 271878, 271892, 271938, 271952, 272908, 274460, 274484, 274950, 274964, 274980, 274992, 275476, 275972, 275984, 280604, 280852, 281112, 281612, 282652, 282776, 283660, 283908, 286748, 286804, 287256, 287312, 288320, 288780, 289288, 289796, 294972, 295004, 295020, 295059, 295061, 295062, 295190, 295194, 295196, 295252, 295443, 295445, 295446, 295449, 295450, 295452, 295468, 295476, 295480, 295500, 295508, 295512, 295524, 295528, 295555, 295569, 295570, 295686, 295690, 295692, 295698, 295700, 295704, 295748, 295760, 295958, 295962, 295964, 295988, 296024, 296069, 296084, 296100, 296198, 296202, 296204, 296210, 296212, 296216, 296272, 296451, 296453, 296454, 296457, 296458, 296460, 296466, 296468, 296472, 296484, 296496, 296520, 296528, 296544, 296577, 296592, 296608, 296640, 297222, 297236, 297478, 297492, 297520, 297990, 298004, 298032, 299030, 299034, 299036, 299052, 299060, 299064, 299156, 299172, 299270, 299274, 299276, 299526, 299538, 299540, 299556, 299568, 299664, 299680, 299778, 299780, 300044, 300052, 300056, 300068, 300080, 300292, 300296, 300548, 300560, 300576, 303125, 303129, 303132, 303156, 303180, 303188, 303192, 303204, 303622, 303626, 303628, 303636, 303640, 303652, 303664, 303684, 303688, 303696, 303712, 304131, 304133, 304134, 304148, 304208, 304642, 304644, 304656, 304704, 305668, 305696, 306180, 311324, 311380, 311572, 311817, 311832, 311888, 312080, 312332, 312512, 312580, 312840, 312896, 313364, 313604, 313616, 313872, 314372, 327733, 327772, 327827, 327833, 327834, 328036, 328211, 328217, 328218, 328241, 328280, 328451, 328457, 328458, 328544, 328726, 328963, 328965, 328966, 329219, 329234, 329296, 329756, 329990, 329994, 329996, 330250, 330264, 330288, 330758, 330772, 330896, 335893, 335956, 336464, 339974, 340482, 346136, 352336, 360469, 360473, 360476, 360500, 360593, 360716, 360969, 360977, 360984, 361008, 361224, 361477, 361492, 361601, 361616, 361732, 361985, 362000, 362516, 362544, 362756, 363024, 363040, 363524, 363536, 364556, 364580, 364704, 365088, 365572, 366080, 368645, 368657, 368660, 369168, 370692, 371200, 376841, 376856, 378112, 378896, 379136, 379904, 393273, 393302, 393365, 393369, 393372, 393385, 393491, 393493, 393494, 393750, 393754, 393756, 393784, 393798, 393810, 393812, 393880, 393896, 393990, 394002, 394004, 394032, 394268, 394501, 394516, 394544, 394764, 394772, 394776, 394800, 394832, 394848, 395786, 395800, 395920, 396312, 397340, 397368, 397844, 397872, 398084, 398112, 401436, 401478, 401492, 402452, 402512, 405516, 405524, 405528, 405552, 411792, 412176, 413716, 414224, 417812, 418820, 420864, 426003, 426005, 426006, 426009, 426010, 426012, 426040, 426068, 426117, 426129, 426132, 426180, 426246, 426258, 426260, 426502, 426506, 426508, 426514, 426516, 426520, 426536, 426544, 426564, 426576, 426592, 426640, 426656, 426688, 426754, 426756, 426768, 427013, 427017, 427020, 427028, 427032, 427056, 427088, 427104, 427268, 427280, 427524, 427528, 427536, 427552, 427584, 428290, 428304, 428546, 428560, 429072, 430092, 430100, 430104, 430120, 430128, 430340, 430596, 430608, 430624, 430848, 434182, 434186, 434188, 434196, 434200, 434224, 434244, 434256, 434272, 435204, 435216, 435264, 437248, 442373, 442388, 442497, 442512, 442896, 443396, 443904, 444432, 444928, 445440, 524700, 524995, 525250, 525720, 528533, 530820, 532681, 536709, 536740, 540732, 540867, 541251, 543328, 543904, 544820, 545030, 546976, 547076, 547200, 547872, 549001, 549057, 549472, 558736, 561300, 565952, 566912, 573468, 574032, 574474, 574978, 576064, 589913, 589977, 590025, 590218, 590417, 591363, 592140, 592320, 592480, 593025, 593958, 596128, 598209, 598848, 602117, 602241, 602304, 607490, 608265, 608352, 610307, 610400, 612384, 613376, 614465, 622620, 623760, 624144, 628740, 629760, 639000, 642048, 655509, 655513, 655516, 655764, 655970, 656134, 656148, 656272, 656944, 658112, 658441, 659477, 663692, 667744, 667908, 672304, 673312, 673921, 675845, 675860, 675888, 680096, 688156, 688276, 688646, 688660, 688720, 688784, 688832, 689176, 689680, 690752, 692244, 692304, 696332, 696452, 696512, 704518, 704532, 704656, 705026, 705040, 706048, 707072, 707584, 786492, 786581, 786585, 786588, 786604, 786634, 786716, 786965, 786996, 787075, 787089, 787138, 787206, 787220, 787266, 787280, 787593, 787608, 787722, 787736, 787971, 788016, 788097, 788112, 788128, 788748, 789152, 789664, 790580, 790676, 790692, 790790, 791600, 795172, 795232, 798756, 802844, 802953, 802968, 803092, 803408, 803600, 803976, 804876, 805124, 805896, 806016, 806932, 807056, 807172, 808192, 811013, 811017, 811020, 811584, 812544, 819228, 819288, 819334, 819348, 819718, 819732, 819792, 819842, 819856, 819904, 820234, 820248, 820368, 820738, 820752, 820864, 821764, 823302, 823316, 823428, 823440, 824336, 827404, 827464, 827908, 827968, 828928, 835596, 835604, 835608, 835664, 835728, 835776, 836112, 836160, 836616, 836736, 837120, 837636, 838144, 838656, 1048890, 1049251, 1049366, 1049394, 1049413, 1049428, 1051267, 1054048, 1056860, 1057364, 1058310, 1060899, 1060948, 1069318, 1071362, 1073760, 1075776, 1081628, 1082132, 1082636, 1083040, 1085573, 1085588, 1086724, 1089564, 1090068, 1090096, 1091076, 1116425, 1118369, 1126405, 1180434, 1192016, 1213072, 1213200, 1220632, 1245321, 1245336, 1310812, 1311254, 1311316, 1312262, 1312352, 1313802, 1314838, 1343516, 1343544, 1344005, 1344020, 1344048, 1344524, 1345028, 1345056, 1346064, 1347604, 1347632, 1348612, 1348640, 1359884, 1362432, 1376284, 1376801, 1376816, 1378328, 1378832, 1381380, 1394696, 1441818, 1442322, 1442384, 1443392, 1474569, 1474584, 1475088, 1475592, 1476096, 1478672, 1491456, 1589510, 1591488, 1597536, 1605780, 1640577, 1641600, 1646597, 1657088, 1704129, 1736848, 1745920, 1753216, 1867796, 1870848, 1884164, 1886208, 2167329, 2167330, 2168866, 2171201, 2171204, 2172996, 2173057, 2181144, 2181153, 2195985, 2195992, 2196500, 2196609, 2197521, 2197524, 2232852, 2232900, 2234392, 2236692, 2236706, 2237460, 2245138, 2246785, 2261266, 2261268, 2261380, 2261522, 2261524, 2261528, 2261538, 2261544, 2261572, 2262036, 2262040, 2262081, 2263057, 2363684, 2363688, 2363922, 2363924, 2363940, 2364436, 2364440, 2364452, 2368020, 2368024, 2368036, 2368066, 2368068, 2368072, 2368532, 2368578, 2375956, 2376216, 2376840, 2377748, 2377752, 2392338, 2392340, 2392344, 2392388, 2392593, 2392594, 2392596, 2392600, 2392612, 2392616, 2392644, 2392648, 2392705, 2392706, 2393106, 2393108, 2393112, 2393124, 2393160, 2393217, 2393220, 2394132, 2625858, 2625924, 2627716, 2630180, 2630785, 2638100, 2638210, 2638401, 2638402, 2638984, 2639912, 2640001, 2654740, 2654850, 2655256, 3150114, 3150148, 3154452, 3154466, 3154500, 3156040, 3164290, 3178772, 3178776, 3179028, 3179137, 3179652, 3211809, 3213336, 3213441, 3215393, 3215489, 3216388, 3217536, 3219476, 3219984, 3221505, 3227936, 3229704, 3277074, 3277330, 3281153, 3285016, 3286080, 3293698, 3309592, 3309697, 3309840, 3310096, 3310208, 3310600, 3408402, 3408404, 3408417, 3408452, 3408968, 3409944, 3411986, 3411988, 3412996, 3413024, 3424324, 3424832, 3426312, 3440660, 3440664, 3440680, 3441153, 3441156, 3441168, 3441184, 3441668, 3441672, 3441696, 3442704, 3670292, 3671074, 3672193, 3678273, 3686530, 3686658, 3686660, 3688512, 3688576, 3702804, 3702916, 3703936, 4194755, 4194876, 4194906, 4195116, 4195266, 4195866, 4198565, 4200966, 4204896, 4206666, 4206756, 4212997, 4213328, 4218908, 4221188, 4227606, 4227636, 4227846, 4228626, 4228656, 4231686, 4231716, 4231776, 4232736, 4235316, 4235526, 4236546, 4244048, 4262496, 4262915, 4286528, 4358166, 4358406, 4359216, 4362336, 4374548, 4410368, 4441088, 4456597, 4456988, 4457048, 4457228, 4457737, 4458008, 4458128, 4459028, 4464668, 4464728, 4468748, 4489237, 4489748, 4489808, 4489988, 4490048, 4490768, 4493828, 4494848, 4497428, 4497488, 4498448, 4522568, 4523137, 4532228, 4554757, 4555777, 4556288, 4562948, 4587548, 4587668, 4588568, 4590608, 4591628, 4620308, 4620368, 4620548, 4621328, 4621568, 4624388, 4719490, 4731040, 4739201, 4768272, 4784259, 4786720, 4800521, 4802561, 4849720, 4866192, 4872192, 4898832, 4980761, 4980881, 4981392, 5014032, 5242985, 5243030, 5243414, 5243538, 5243654, 5243744, 5244170, 5244576, 5245187, 5245520, 5247109, 5247137, 5251100, 5251160, 5255174, 5255264, 5258240, 5261888, 5263552, 5267468, 5269568, 5276180, 5276208, 5276420, 5277216, 5279749, 5280800, 5283860, 5283888, 5292292, 5292800, 5308577, 5335040, 5373978, 5408000, 5505052, 5505112, 5505556, 5505616, 5507600, 5537797, 5537812, 5538308, 5538320, 5539328, 5541892, 5542912, 5570565, 5570569, 5570572, 5572096, 5573120, 5573632, 5636120, 5636176, 5637128, 5668880, 5669888, 5672960, 5767299, 5785856, 5832833, 5832864, 5834753, 5851136, 5857280, 5898384, 5898498, 5914752, 5931024, 5947392, 6062096, 6296100, 6296130, 6296609, 6299940, 6299970, 6308225, 6308376, 6309908, 6324754, 6324756, 6324772, 6325266, 6357576, 6358145, 6359073, 6365314, 6367236, 6367296, 6373441, 6375425, 6375488, 6389796, 6390304, 6390785, 6422916, 6423576, 6424642, 6426664, 6438932, 6440976, 6455314, 6455316, 6455554, 6455556, 6456336, 6456352, 6554132, 6554136, 6554184, 6554648, 6554753, 6555668, 6557828, 6558212, 6558336, 6558728, 6561812, 6561816, 6561864, 6562832, 6563844, 6586385, 6586388, 6586628, 6586688, 6586884, 6586896, 6586944, 6587393, 6587408, 6816130, 6816386, 6819969, 6821920, 6824200, 6832152, 6832257, 6832512, 6832656, 6834177, 6849026, 6849040, 7340328, 7340353, 7340562, 7340564, 7340674, 7344161, 7344257, 7344260, 7345184, 7346178, 7348244, 7348248, 7348296, 7349250, 7350336, 7356676, 7356992, 7358528, 7372820, 7373060, 7373316, 7373328, 7373344, 7373856, 7405601, 7405697, 7406112, 7406720, 7407617, 7413764, 7415808, 7421960, 7424000, 7471122, 7471128, 7471362, 7472136, 7475264, 7487616, 7503888, 7504128, 7504896, 7602196, 7602200, 7602248, 7602692, 7602704, 7602752, 7603208, 7604240, 7606276, 7607296, 7634945, 7634948, 7634960, 7635456, 7635968, 7864449, 7864450, 7864578, 7866369, 7872544, 7880832, 7880960, 7882752, 7897104]
def ms24_1 : List ℕ := [2097167, 2097392, 2100992, 2158592, 3080192, 4264208, 4334081, 4472866, 4719684, 4229256, 74792, 82564, 136322, 164132, 266824, 272404, 530465, 557586, 1116226, 1196056, 1344513, 1581440]
def arcs24_1 : List ℕ := [825, 853, 867, 921, 931, 937, 938, 963, 1331, 1363, 1369, 1370, 1379, 1429, 1433, 1436, 1481, 1589, 1635, 1689, 2362, 2393, 2451, 2501, 3161, 4549, 5653, 5684, 6596, 8499, 8531, 8537, 8538, 8547, 8806, 9030, 9058, 9299, 9491, 9539, 9553, 9554, 10569, 10914, 11457, 12371, 12390, 12441, 12485, 12611, 12613, 12614, 12642, 12838, 13062, 13090, 13393, 13573, 13633, 14602, 16723, 16725, 16726, 16745, 16787, 16809, 16835, 16841, 16842, 17193, 17201, 17219, 17233, 17249, 17461, 17491, 17609, 17683, 17685, 17686, 17713, 17731, 17737, 17738, 17745, 17746, 17761, 17801, 17809, 17825, 17857, 17864, 17969, 17987, 18001, 18017, 18540, 18579, 18707, 18757, 18761, 18764, 18769, 18792, 18819, 18833, 18834, 18881, 19025, 19475, 19529, 19537, 19601, 19649, 20563, 20565, 20566, 20803, 20805, 20806, 20873, 20904, 20929, 21251, 21525, 21556, 21585, 21765, 21769, 21772, 21825, 21856, 22033, 22064, 22790, 22794, 22796, 22852, 22976, 23564, 23632, 24659, 24677, 24723, 24771, 24777, 24778, 24851, 24881, 24899, 24901, 24902, 24905, 24906, 24908, 24913, 24914, 24929, 25354, 25392, 25410, 25424, 25440, 25619, 25667, 25681, 25682, 25745, 25793, 25859, 25861, 25862, 25873, 25874, 25921, 25922, 25936, 26178, 26192, 26697, 26755, 26817, 26883, 26889, 26890, 26945, 26952, 26976, 27146, 27232, 27651, 27713, 27777, 27840, 33113, 33219, 33729, 34122, 34136, 35153, 35397, 36949, 37013, 37061, 37187, 37313, 37761, 37916, 40016, 41049, 41059, 41123, 41155, 41157, 41158, 41241, 41283, 41289, 41290, 41297, 41304, 42306, 42320, 42688, 43267, 43329, 43616, 49237, 49257, 49347, 49475, 49481, 49482, 49489, 49539, 49553, 49601, 49602, 49705, 49761, 49929, 49985, 50250, 50442, 50498, 50504, 50512, 50576, 50624, 50784, 51269, 51281, 51459, 51473, 51521, 51536, 51777, 51808, 52230, 52272, 52304, 52320, 65955, 65993, 66339, 66401, 67009, 67153, 68121, 68753, 73875, 74053, 77893, 78017, 82249, 82273, 82963, 83025, 83203, 83265, 84233, 85009, 87105, 90131, 90193, 90371, 90433, 92417, 98389, 98393, 98396, 98467, 98633, 98691, 98753, 98913, 99081, 99137, 99776, 102469, 102593, 105476, 106565, 106577, 106627, 106641, 106689, 106755, 106817, 107328, 108801, 114737, 114761, 114769, 114785, 114947, 114953, 114954, 115009, 115016, 115792, 115970, 116032, 116753, 116784, 116993, 117776, 131411, 131529, 132425, 132433, 133317, 133395, 133449, 133457, 133521, 133569, 133674, 134217, 134225, 135253, 139468, 139594, 139602, 140624, 141578, 141640, 145672, 145728, 147779, 147905, 148290, 148577, 148801, 149088, 149573, 149697, 149763, 149825, 149889, 149952, 150112, 150533, 150593, 150624, 151621, 151873, 153668, 153920, 155718, 155970, 156992, 157792, 157856, 157888, 157954, 158016, 158784, 165969, 166992, 168017, 170064, 172106, 173136, 175168, 180291, 180417, 181824, 182275, 182337, 182848, 183360, 196659, 196693, 196809, 196937, 197001, 197057, 197064, 197386, 197653, 197713, 197953, 198224, 198801, 198921, 199041, 199216, 199685, 199697, 200773, 202764, 208964, 213089, 213251, 213313, 214081, 214273, 214336, 215297, 216065, 217153, 217184, 221442, 221504, 223488, 229449, 229457, 229521, 229569, 230480, 230976, 231441, 232464, 233481, 233537, 236032, 237648, 237712, 237760, 245763, 245825, 246848, 247809, 248832, 262457, 262483, 262547, 262553, 262554, 262569, 262595, 262597, 262598, 262961, 263043, 263057, 263073, 263450, 263506, 263564, 263576, 264579, 264641, 264835, 266629, 270531, 270659, 270689, 271682, 274691, 278853, 278865, 278921, 278929, 278977, 279313, 279820, 279888, 279944, 279952, 280000, 280769, 280841, 280897, 280961, 281024, 281792, 282769, 282885, 283009, 283908, 285056, 286857, 286913, 286985, 287041, 287936, 288064, 295110, 295362, 301314, 303298, 303370, 303426, 303776, 311632, 311696, 311744, 313664, 327781, 327827, 327833, 327834, 328005, 328033, 328067, 328073, 328074, 328097, 328129, 328241, 328451, 328481, 328966, 329152, 329993, 330113, 330144, 336003, 336065, 336131, 336193, 336642, 339971, 340097, 344145, 344329, 344385, 345168, 345408, 346121, 346369, 346376, 351232, 352321, 352513, 352576, 360714, 360834, 360896, 363040, 364550, 364704, 368770, 368832, 368898, 368960, 369408, 376912, 377096, 377152, 379136, 393299, 393385, 393413, 393491, 393539, 393553, 393554, 393609, 393617, 393665, 394128, 394576, 394800, 395457, 395523, 395529, 395530, 395585, 395649, 395712, 395936, 396384, 401674, 401730, 402752, 409669, 409793, 409921, 409985, 410048, 410944, 411713, 411777, 411840, 411905, 411968, 412032, 412736, 413701, 413953, 416000, 417984, 418112, 418880, 419072, 434186, 434242, 434368, 442560, 444480, 444928, 524633, 524650, 525465, 525593, 525961, 526680, 528540, 532569, 540867, 540873, 540874, 540949, 540995, 541001, 541002, 541009, 541032, 541449, 541480, 541505, 541536, 541833, 541841, 541955, 541961, 541962, 541969, 542000, 542217, 542982, 542986, 542988, 543048, 543056, 543754, 543888, 545030, 545034, 545036, 545090, 546056, 548931, 548937, 548938, 548945, 549472, 549891, 549905, 550922, 550984, 551432, 551488, 551938, 557385, 562440, 565321, 573513, 573544, 573633, 573705, 573761, 573768, 574624, 574728, 575808, 589913, 589977, 590025, 590153, 590601, 590657, 590688, 590993, 591107, 592140, 593040, 598097, 602118, 606281, 606289, 606467, 606473, 606474, 606529, 606536, 606560, 607235, 607249, 607489, 607490, 608520, 609296, 610314, 614403, 614417, 614465, 614480, 622665, 622785, 622857, 622913, 622920, 626700, 626880, 630789, 630849, 638985, 639041, 639048, 639072, 639233, 639240, 639296, 640256, 641280, 642048, 655466, 655509, 655561, 655683, 655689, 655690, 655697, 656040, 656649, 656657, 657674, 657736, 657744, 657932, 658112, 663626, 663650, 665610, 665672, 667660, 667728, 671811, 671937, 672003, 672065, 672066, 672352, 672576, 673025, 673312, 673798, 673984, 674050, 674112, 674368, 676160, 676608, 679942, 680002, 680032, 681986, 682048, 683008, 688201, 688321, 696392, 698432, 699392, 704577, 704641, 704704, 706624, 707584, 786585, 786604, 786627, 786713, 786744, 786755, 786769, 787205, 787608, 787722, 787736, 787760, 788128, 788746, 789514, 790790, 794691, 802897, 802953, 802961, 803009, 803077, 803081, 803084, 803089, 803137, 803152, 803585, 803976, 803984, 804104, 804112, 805056, 805128, 805184, 805896, 806016, 807056, 807172, 807952, 808192, 811017, 811073, 812544, 821568, 823428, 827488, 835596, 835776, 835848, 835904, 837696, 837888, 1048883, 1048917, 1048937, 1049141, 1049173, 1049189, 1049251, 1049257, 1049258, 1049365, 1049379, 1049385, 1049386, 1049393, 1049413, 1049425, 1049428, 1049441, 1049654, 1049878, 1049906, 1050150, 1050164, 1051180, 1051281, 1051812, 1052726, 1052757, 1052821, 1052844, 1052869, 1052970, 1052997, 1053205, 1053222, 1053236, 1053329, 1053443, 1053445, 1053446, 1053474, 1053748, 1053964, 1054048, 1054228, 1054244, 1054256, 1054988, 1055376, 1055756, 1056819, 1056869, 1057318, 1057380, 1058310, 1058384, 1060883, 1060902, 1060914, 1060933, 1060945, 1060964, 1061382, 1061410, 1061412, 1061424, 1061968, 1062404, 1062416, 1065061, 1065285, 1065313, 1065569, 1065731, 1065761, 1065793, 1065824, 1066246, 1066336, 1066592, 1067269, 1068068, 1068192, 1069125, 1069156, 1069249, 1069315, 1069317, 1069318, 1069377, 1069380, 1069408, 1069571, 1069825, 1069826, 1069856, 1070116, 1070176, 1070340, 1070368, 1070400, 1070624, 1071364, 1072132, 1073189, 1073221, 1073249, 1073252, 1073760, 1074182, 1074690, 1074752, 1075744, 1085482, 1085524, 1085588, 1085636, 1085706, 1086112, 1088004, 1089612, 1090060, 1090116, 1090144, 1092128, 1098336, 1098560, 1100320, 1114165, 1114673, 1114889, 1114913, 1118345, 1126405, 1130785, 1147656, 1150988, 1151136, 1151520, 1179845, 1181280, 1181829, 1182368, 1183813, 1184065, 1186308, 1192004, 1192032, 1213120, 1219072, 1245345, 1249285, 1249824, 1257476, 1282560, 1310892, 1311494, 1311536, 1313064, 1313440, 1314980, 1315078, 1327428, 1331460, 1333376, 1333504, 1376524, 1376816, 1377056, 1380388, 1380512, 1441988, 1442310, 1442464, 1442562, 1444000, 1444384, 1444480, 1448192, 1450080, 1454112, 1573420, 1575436, 1589825, 1589856, 1590816, 1593350, 1594880, 1605736, 1609740, 1622112, 1624068, 1638421, 1638452, 1638921, 1642508, 1644032, 1659904, 1671180, 1675268, 1675272, 1687584, 1704544, 1705504, 1706500, 1708548, 1740864, 1835052, 1835556, 1839110, 1853952, 1855492, 2167330, 2167873, 2171201, 2171204, 2173057, 2179361, 2179393, 2179400, 2180113, 2180114, 2180161, 2181137, 2195777, 2195784, 2195841, 2195842, 2196001, 2196033, 2196500, 2197521, 2232641, 2232852, 2234436, 2236690, 2236738, 2236744, 2238498, 2238536, 2244929, 2244930, 2244993, 2245186, 2245665, 2245697, 2246721, 2246724, 2246785, 2262088, 2263057, 2263105, 2363777, 2363780, 2364452, 2367777, 2367809, 2367810, 2368130, 2368578, 2375953, 2376001, 2376004, 2376065, 2376072, 2376209, 2376840, 2377793, 2377857, 2392344, 2392386, 2392450, 2625858, 2626584, 2630180, 2630673, 2631752, 2638097, 2638100, 2638120, 2638145, 2638146, 2638152, 2638376, 2638401, 2638865, 2638977, 2638984, 2639944, 2640002, 2654529, 2654536, 3150114, 3150120, 3150145, 3150148, 3150353, 3150356, 3150370, 3150372, 3150465, 3150868, 3150884, 3152004, 3154466, 3154468, 3154500, 3154962, 3162401, 3162433, 3162436, 3162657, 3162689, 3163172, 3164196, 3164289, 3178824, 3179048, 3179076, 3211553, 3211793, 3211809, 3212308, 3215396, 3215489, 3215496, 3215873, 3215904, 3216388, 3219473, 3219984, 3227681, 3227905, 3227936, 3244052, 3244296, 3244552, 3244576, 3277121, 3277346, 3277380, 3278977, 3278980, 3280961, 3280964, 3281153, 3281216, 3281412, 3281440, 3282948, 3285026, 3285060, 3286020, 3286080, 3287072, 3310144, 3310208, 3408146, 3408168, 3408196, 3408420, 3408514, 3409960, 3411986, 3412004, 3412100, 3412226, 3412228, 3412256, 3414144, 3416578, 3416608, 3424324, 3424516, 3424576, 3426432, 3670564, 3670568, 3670593, 3671074, 3674132, 3674628, 3675144, 3675152, 3686436, 3686465, 3686913, 3686944, 3686976, 3687426, 3687456, 3688452, 3702824, 3702856, 3704836, 4194665, 4194755, 4194876, 4195266, 4195745, 4197395, 4200966, 4202586, 4202826, 4204896, 4206756, 4211017, 4211137, 4211857, 4211977, 4212097, 4212817, 4212997, 4213057, 4213328, 4213777, 4214977, 4215817, 4219148, 4219208, 4220048, 4221248, 4227395, 4231235, 4232736, 4235586, 4236546, 4243477, 4243537, 4243777, 4244288, 4276297, 4279297, 4292705, 4293216, 4300806, 4309057, 4325706, 4328496, 4342208, 4344128, 4347908, 4347968, 4410368, 4440128, 4441088, 4456837, 4456897, 4458128, 4458817, 4460677, 4497728, 4522177, 4530368, 4563008, 4587968, 4588808, 4589888, 4620368, 4719400, 4730890, 4735121, 4735241, 4735752, 4768001, 4784259, 4800521, 4810752, 4833281, 4849930, 4851970, 4868352, 4980761, 4980881, 4981001, 5242933, 5242985, 5243027, 5243029, 5243030, 5243045, 5243177, 5243209, 5243233, 5243240, 5243436, 5243444, 5243654, 5243658, 5243660, 5243688, 5243744, 5244170, 5244426, 5244464, 5244560, 5244576, 5245189, 5245476, 5245488, 5246000, 5247020, 5247109, 5247140, 5247169, 5247494, 5247524, 5247648, 5248544, 5249540, 5252114, 5255174, 5255178, 5255180, 5255204, 5255264, 5258240, 5259457, 5259525, 5259585, 5260096, 5261317, 5261569, 5261572, 5263365, 5263425, 5263489, 5263552, 5264896, 5265412, 5265920, 5266432, 5270528, 5276256, 5276480, 5279750, 5279840, 5280260, 5280288, 5283846, 5283888, 5283920, 5283936, 5292352, 5292608, 5292800, 5308453, 5308577, 5341728, 5349380, 5377056, 5378144, 5380100, 5410880, 5439648, 5505292, 5505680, 5505796, 5509252, 5570572, 5636228, 5636288, 5636416, 5638400, 5640196, 5642240, 5767720, 5771274, 5786112, 5788160, 5832713, 5833224, 5833248, 5849089, 5865504, 5881856, 5935104, 6031872, 6296100, 6299970, 6299976, 6300690, 6308161, 6308168, 6308225, 6308881, 6308993, 6309905, 6309953, 6324545, 6324546, 6358145, 6359076, 6365314, 6373441, 6373448, 6374401, 6375425, 6389793, 6389825, 6390304, 6390336, 6390786, 6422850, 6422856, 6424594, 6426664, 6428676, 6428736, 6439232, 6439296, 6440964, 6441024, 6455362, 6456336, 6553921, 6553985, 6553988, 6554648, 6555713, 6557825, 6557828, 6562056, 6562112, 6562944, 6586688, 6586884, 6816040, 6816296, 6820480, 6823960, 6825986, 6832145, 6832257, 6832385, 6832392, 6832648, 6834192, 6848769, 7340321, 7340328, 7340353, 7340360, 7340564, 7340580, 7340584, 7340674, 7341074, 7342097, 7342116, 7344164, 7344168, 7344193, 7344257, 7344260, 7344642, 7344644, 7344672, 7344768, 7345160, 7345184, 7346180, 7348242, 7348260, 7348296, 7349250, 7349264, 7350304, 7356481, 7356545, 7356673, 7356676, 7356736, 7356992, 7357568, 7358465, 7358468, 7372820, 7373058, 7373120, 7373316, 7373344, 7373376, 7405601, 7405604, 7405697, 7406088, 7406112, 7406720, 7413764, 7421953, 7422976, 7438340, 7438368, 7438848, 7471236, 7471362, 7471424, 7472160, 7473156, 7473184, 7475204, 7475232, 7475264, 7477248, 7503874, 7503936, 7602308, 7602436, 7602440, 7602496, 7602692, 7602704, 7602816, 7606276, 7606400, 7608320, 7610376, 7610432, 7864337, 7864360, 7864840, 7864864, 7866384, 7868418, 7868424, 7868928, 7880705, 7881216, 7882752, 7897120]
def ms24_2 : List ℕ := [2621447, 2097272, 2099072, 2127872, 2588672, 5277824, 4264200, 4333585, 4456994, 4211780, 37396, 41282, 68161, 82066, 134154, 270476, 599072, 659648, 788752, 1179940, 1315841, 1589768]
def arcs24_2 : List ℕ := [427, 469, 795, 1205, 1251, 1309, 1331, 1581, 2229, 2278, 2467, 2473, 3125, 3221, 3237, 3249, 3252, 4267, 4403, 4515, 4529, 4747, 4777, 5286, 5426, 6189, 6195, 6246, 6297, 6307, 6309, 6310, 6313, 6321, 6435, 6531, 6533, 6534, 6561, 6562, 6824, 7332, 7344, 7520, 9001, 10294, 10403, 10537, 10657, 10928, 11048, 11472, 11525, 12331, 12389, 12451, 12705, 12720, 12811, 12841, 12931, 12961, 13089, 13896, 16669, 16683, 16809, 16841, 16865, 17061, 17201, 17577, 17689, 17699, 17705, 17713, 17969, 18461, 18477, 18485, 18597, 18601, 18701, 18723, 18729, 18821, 18825, 18849, 18856, 18888, 18912, 19108, 19206, 19505, 19617, 19745, 20016, 20523, 20525, 20526, 20555, 20579, 20645, 20649, 20771, 20785, 20817, 20833, 20869, 20897, 21153, 21251, 21281, 21344, 21672, 21794, 21808, 24619, 24801, 24873, 24993, 25125, 25249, 25312, 25349, 25377, 25392, 25865, 25880, 26115, 32939, 32997, 33177, 33193, 33201, 33419, 33449, 33577, 33837, 33843, 33945, 33955, 33957, 33958, 33961, 33969, 33993, 34001, 34017, 34061, 34073, 34089, 34097, 34345, 34861, 34867, 35085, 35113, 35624, 35877, 35889, 36101, 36129, 36907, 37003, 37027, 37033, 37034, 37281, 38050, 38056, 38947, 38953, 39201, 40032, 40224, 41513, 41633, 42505, 43045, 43049, 43560, 44037, 45097, 45217, 49195, 49197, 49198, 49317, 49321, 49353, 49377, 49421, 49433, 49449, 49457, 49541, 49545, 49569, 49576, 49825, 49888, 49953, 50201, 50211, 50217, 50225, 50313, 50337, 50344, 50441, 50449, 50456, 50465, 50472, 50480, 50691, 50721, 51213, 51225, 51235, 51237, 51238, 51241, 51244, 51249, 51461, 51465, 51468, 51489, 51496, 52000, 52241, 52257, 52272, 52481, 52512, 52768, 53259, 53283, 53289, 53290, 53321, 53345, 53385, 53409, 53416, 53537, 53633, 53664, 54306, 54312, 54408, 54432, 54560, 57381, 57385, 57505, 57889, 57985, 58016, 58377, 58392, 58497, 58881, 66589, 66837, 69734, 69797, 71718, 71844, 72836, 81965, 84012, 86053, 90373, 90884, 98347, 98349, 98350, 98469, 98473, 98532, 98609, 98693, 98721, 98984, 99341, 99353, 99461, 99465, 99528, 99589, 99601, 100390, 100396, 101636, 102435, 102561, 104482, 108568, 110721, 114701, 114725, 114729, 114732, 114949, 114977, 115488, 115721, 115969, 116748, 116772, 116776, 116996, 117024, 118016, 118817, 118880, 122885, 122889, 131753, 133808, 135721, 135939, 141984, 143912, 147555, 147625, 147785, 147849, 148101, 148129, 148227, 148304, 148641, 149025, 149040, 149637, 149665, 149889, 150064, 150148, 150176, 151565, 151587, 151593, 151811, 152067, 152097, 152321, 152322, 152624, 152848, 153120, 156166, 156256, 156320, 163917, 164003, 164009, 164233, 164248, 164393, 164483, 164489, 164513, 164520, 164617, 164961, 164997, 165025, 165040, 165409, 165472, 167971, 167977, 170017, 170241, 172584, 172704, 174624, 176168, 180237, 180259, 180265, 180297, 180321, 180357, 180361, 180385, 180392, 180489, 180504, 180609, 180616, 180739, 180769, 180832, 180865, 180896, 180993, 181281, 181296, 181377, 181408, 181505, 181520, 181761, 181792, 182277, 182305, 182320, 182352, 182368, 182529, 182816, 183040, 184323, 184329, 184353, 184354, 184360, 184577, 185376, 185600, 188456, 188576, 188960, 189056, 189568, 189952, 196777, 197288, 197765, 197968, 200739, 202800, 205318, 207232, 208902, 209410, 213005, 213033, 214273, 217093, 217121, 217632, 218624, 221256, 221700, 221952, 262625, 265440, 268358, 268388, 271952, 278581, 278603, 278753, 278795, 278825, 278857, 278881, 278945, 278977, 279008, 279301, 279848, 280613, 280617, 280737, 280800, 281760, 282698, 282886, 282976, 283040, 283456, 286817, 287009, 287312, 287489, 288272, 294939, 295013, 295089, 295121, 295137, 295209, 295329, 295689, 296112, 296144, 296160, 296232, 296520, 296997, 297001, 297060, 298020, 298080, 299424, 301096, 301128, 301152, 305185, 306688, 311307, 311321, 311333, 311337, 311345, 311369, 311377, 311393, 311457, 311489, 311520, 311557, 311561, 311585, 311592, 311681, 311712, 311937, 312000, 312065, 312344, 312360, 312368, 312480, 312584, 312608, 313347, 313349, 313350, 313353, 313377, 313380, 313384, 313416, 313440, 314400, 314880, 315402, 315432, 315464, 315488, 315552, 315680, 315776, 319521, 319536, 320001, 320528, 321024, 327733, 328097, 328160, 328966, 329240, 331846, 331876, 333830, 333860, 333984, 340048, 344101, 344105, 344325, 344353, 344416, 344836, 346148, 346152, 348196, 348256, 352513, 353024, 393302, 393545, 393603, 393993, 394056, 394416, 394832, 395425, 403008, 403552, 406272, 409641, 409667, 409673, 409697, 409761, 409859, 409865, 409921, 409928, 409985, 410117, 410192, 410241, 410369, 410432, 410672, 410784, 411152, 411653, 411681, 411744, 411777, 411808, 412164, 412288, 413702, 413720, 413736, 413744, 413954, 414464, 417888, 418368, 418560, 419072, 419328, 524713, 524714, 524977, 525465, 525641, 525906, 526505, 527012, 529185, 530473, 530476, 535170, 536602, 537345, 541025, 541089, 542818, 542881, 542884, 543873, 544817, 545057, 545058, 546050, 549249, 557209, 557225, 557226, 557233, 557353, 557449, 557473, 557480, 557729, 557857, 558105, 558153, 558161, 558217, 558225, 558232, 558345, 558348, 559145, 559148, 559180, 559204, 561193, 561194, 561441, 563209, 563233, 563234, 563240, 565889, 567305, 569353, 573489, 573521, 573537, 573601, 573604, 573729, 573825, 573828, 573856, 574481, 574593, 574721, 575521, 575522, 575524, 575584, 576513, 577569, 577570, 577793, 577824, 578562, 578816, 581761, 622617, 622668, 622729, 622977, 622980, 624652, 628738, 639233, 639236, 641028, 643073, 666116, 673025, 673825, 688169, 688178, 688393, 688673, 688897, 689409, 689665, 690209, 690720, 698372, 698880, 704545, 704546, 704560, 704769, 705537, 705552, 705792, 706561, 706564, 706592, 712708, 720924, 721666, 737537, 739332, 802913, 802977, 806948, 811073, 819241, 819273, 819297, 819300, 819361, 819841, 820296, 820354, 820800, 823306, 823336, 827905, 835617, 835620, 835649, 835680, 835713, 835744, 836610, 836736, 839682, 839712, 843777, 852042, 872452, 917545, 919044, 933921, 942082, 1048747, 1048779, 1048789, 1048803, 1048859, 1048971, 1048985, 1049033, 1049041, 1049265, 1049286, 1049363, 1049826, 1050194, 1050653, 1050675, 1050710, 1052208, 1052750, 1052842, 1054770, 1054790, 1054796, 1054802, 1054818, 1055490, 1056811, 1056931, 1056993, 1057411, 1057441, 1057456, 1057488, 1057504, 1057814, 1058000, 1058072, 1058310, 1058322, 1058384, 1058838, 1058851, 1058857, 1058866, 1058900, 1059081, 1059334, 1059346, 1059376, 1059860, 1059920, 1060356, 1060368, 1060890, 1060906, 1060914, 1061026, 1061040, 1061264, 1061472, 1061506, 1061536, 1065059, 1065185, 1065297, 1065409, 1067029, 1067043, 1067057, 1067106, 1067267, 1068080, 1069154, 1069392, 1073187, 1073249, 1073313, 1073345, 1073376, 1073537, 1074448, 1081371, 1081387, 1081395, 1081421, 1081625, 1082418, 1082648, 1082976, 1085482, 1089577, 1090081, 1090584, 1093672, 1097763, 1097777, 1097809, 1097825, 1098001, 1098786, 1098800, 1099024, 1101858, 1101920, 1105925, 1105953, 1105968, 1106960, 1114141, 1114155, 1114190, 1114281, 1115164, 1115336, 1115472, 1115654, 1116188, 1117204, 1118278, 1118306, 1118880, 1120262, 1120290, 1120304, 1122315, 1122388, 1122689, 1122822, 1123088, 1124358, 1124372, 1124376, 1126406, 1126468, 1126480, 1126914, 1127040, 1133824, 1134688, 1138693, 1138945, 1146891, 1146893, 1146894, 1146905, 1146915, 1146921, 1146922, 1146929, 1146956, 1147153, 1147910, 1147916, 1147928, 1147976, 1147984, 1148176, 1148418, 1151010, 1151072, 1155077, 1155081, 1155096, 1163269, 1163297, 1163360, 1163521, 1164544, 1167392, 1167424, 1171457, 1171460, 1180242, 1180291, 1181264, 1188482, 1189440, 1192450, 1196099, 1198160, 1205376, 1212489, 1212931, 1213520, 1214016, 1222144, 1224712, 1228803, 1228865, 1228880, 1229840, 1232898, 1238016, 1245321, 1246288, 1246736, 1249794, 1251344, 1253448, 1253890, 1254016, 1257474, 1257984, 1269824, 1310806, 1311440, 1312838, 1319504, 1321056, 1327328, 1327552, 1329158, 1329218, 1329248, 1335344, 1335376, 1335392, 1343514, 1351728, 1359878, 1359920, 1359952, 1359968, 1368080, 1368096, 1376326, 1376330, 1376340, 1376480, 1376704, 1378310, 1378344, 1384528, 1384976, 1385216, 1386498, 1392736, 1392960, 1394692, 1394720, 1400896, 1401088, 1441874, 1442384, 1442448, 1450560, 1452096, 1452544, 1458242, 1458256, 1460288, 1466370, 1466432, 1573041, 1573970, 1574036, 1575010, 1577010, 1579042, 1581140, 1581441, 1583172, 1585170, 1605681, 1605682, 1605713, 1605729, 1606674, 1606736, 1609762, 1638484, 1638785, 1644546, 1644548, 1671185, 1671236, 1671248, 1671425, 1675266, 1736722, 1737744, 1867844, 1867872, 1900610, 1900612, 1974274, 2132233, 2132236, 2132257, 2133009, 2133025, 2133028, 2134153, 2134154, 2134177, 2134178, 2134305, 2135074, 2138273, 2138633, 2138657, 2139145, 2146441, 2146465, 2146468, 2146497, 2146569, 2146572, 2146577, 2146593, 2146849, 2147337, 2147345, 2147361, 2147362, 2164900, 2165026, 2165780, 2166945, 2166948, 2167874, 2171156, 2171402, 2179361, 2179620, 2180105, 2230420, 2230433, 2232594, 2232841, 2232865, 2236578, 2236996, 2244745, 2244769, 2244873, 2244929, 2245153, 2245186, 2245665, 2361505, 2361538, 2362404, 2363716, 2367777, 2368530, 2375841, 2375873, 2375945, 2375946, 2375969, 2376001, 2376209, 2656800, 2657344, 2658592, 2659336, 2662544, 2670752, 2670880, 2671632, 2689160, 2703680, 2755104, 2760968, 2769936, 2892352, 2900128, 3148041, 3148306, 3148820, 3149962, 3149986, 3150098, 3150402, 3154081, 3154082, 3154113, 3154185, 3154450, 3154465, 3154500, 3154962, 3154964, 3162273, 3162305, 3162385, 3162433, 3163170, 3178761, 3178769, 3179041, 3179532, 3179538, 3179554, 3182602, 3182626, 3186697, 3186721, 3187201, 3187232, 3187716, 3187720, 3187728, 3194897, 3194913, 3194914, 3194945, 3195137, 3195152, 3195906, 3195920, 3195936, 3211401, 3211425, 3211460, 3211537, 3212300, 3212308, 3212354, 3213324, 3213332, 3213346, 3213570, 3214340, 3214352, 3215394, 3215426, 3215428, 3215492, 3215520, 3215874, 3215904, 3219465, 3219466, 3219476, 3219524, 3219585, 3219648, 3219713, 3219728, 3219970, 3219972, 3219984, 3227681, 3227905, 3227968, 3276937, 3277330, 3277378, 3279376, 3280914, 3281410, 3285122, 3285506, 3285568, 3286080, 3293249, 3293250, 3293313, 3294224, 3408066, 3408138, 3408452, 3409986, 3409988, 3410436, 3416082, 3416592, 3416640, 3424276, 3424322, 3424416, 3424448, 3424514, 3424576, 3673152, 3678352, 3703824, 3703872, 3706912, 3707136, 3710992, 3735872, 3739664, 3802128, 3932320, 3940416, 4194507, 4194785, 4195497, 4196397, 4197665, 4198565, 4199600, 4200485, 4200530, 4201520, 4205316, 4207746, 4210857, 4211105, 4212777, 4212995, 4213025, 4214945, 4215425, 4219296, 4227117, 4228137, 4228385, 4228400, 4228617, 4231265, 4236808, 4243467, 4243497, 4243745, 4243760, 4244225, 4247555, 4247585, 4251688, 4260005, 4261940, 4270086, 4292645, 4293635, 4309025, 4317696, 4341928, 4344576, 4358728, 4363296, 4374568, 4375296, 4378626, 4378656, 4391556, 4409376, 4456897, 4473217, 4474889, 4489289, 4489477, 4490264, 4505609, 4505624, 4505857, 4593668, 4604288, 4718761, 4718772, 4718945, 4719009, 4719753, 4719768, 4720681, 4720684, 4723730, 4724769, 4724772, 4726272, 4727556, 4728904, 4729348, 4735137, 4735265, 4735361, 4735392, 4737057, 4739105, 4739120, 4743552, 4751386, 4751401, 4751404, 4751433, 4751457, 4751649, 4752129, 4752393, 4752402, 4752408, 4752641, 4752897, 4755489, 4756482, 4767777, 4767792, 4768001, 4768032, 4771841, 4771842, 4771872, 4784772, 4816976, 4833281, 4852228, 4866306, 4868128, 4882444, 4882472, 4883200, 4883712, 4883968, 4898818, 4898848, 4899072, 4915716, 4917252, 4933632, 4980809, 4997249, 5013513, 5013569, 5013576, 5014536, 5025792, 5029889, 5033984, 5038080, 5046401, 5062657, 5242910, 5242955, 5243728, 5244178, 5247058, 5255174, 5255264, 5255744, 5259523, 5263408, 5309968, 5316614, 5317124, 5324833, 5394434, 5439554, 5441024, 5529856, 5570580, 5570640, 5578816, 5595136, 5636168, 5767250, 5767265, 5767489, 5768210, 5768450, 5771282, 5771312, 5779458, 5779460, 5832724, 5832770, 5832784, 5963778, 6037568, 6094852, 6094912, 6293793, 6294028, 6294561, 6295713, 6295716, 6296594, 6307977, 6308001, 6308129, 6324513, 6324745, 6325257, 6325266, 6325281, 6328353, 6328385, 6329346, 6329376, 6332452, 6332936, 6333448, 6340617, 6340618, 6340641, 6340865, 6340880, 6340896, 6341121, 6357153, 6357156, 6359060, 6359076, 6360080, 6365376, 6365700, 6373409, 6423052, 6424896, 6425092, 6427680, 6439048, 6439072, 6439170, 6553793, 6553921, 6555657, 6557840, 6569993, 6570113, 6570241, 6820880, 6824512, 6832288, 6832416, 6848800, 6849088, 6849544, 6849552, 6852640, 6853632, 6856712, 6857216, 6864912, 6864928, 6865152, 6881808, 6948896, 6949376, 6963232, 6963456, 7078920, 7086144, 7094400, 7340306, 7340353, 7341074, 7344146, 7344194, 7344704, 7348234, 7348740, 7348800, 7349250, 7349256, 7356449, 7356673, 7356674, 7356688, 7405588, 7405601, 7405634, 7406084, 7406096, 7406594, 7406608, 7413762, 7413764, 7413824, 7414272, 7421953, 7421984, 7471170, 7471680, 7475202, 7475712, 7487490, 7602196, 7602496, 7610432, 7610624, 7618576, 7618816, 7864640, 7865360, 7868432, 7868448, 7872576, 7872768, 7929872, 7929920, 7996416, 8126528, 8134656]
def ms24_3 : List ℕ := [2621447, 2097272, 2099072, 2127872, 2588672, 5277824, 4264200, 4333585, 4456994, 4211780, 37441, 41994, 68641, 82066, 135332, 264468, 573728, 657928, 794816, 1122820, 1179970, 1327113]
def arcs24_3 : List ℕ := [427, 461, 669, 718, 795, 813, 1181, 1565, 2251, 2253, 2254, 2443, 2474, 2505, 2758, 3666, 4403, 4638, 5149, 5273, 5395, 5426, 5654, 5660, 6171, 6222, 6283, 6297, 6346, 6531, 7250, 7320, 7362, 7368, 7376, 7686, 7698, 8493, 8525, 8549, 8589, 8611, 8617, 8873, 9001, 10317, 10342, 10381, 10569, 10627, 10633, 10658, 10664, 10834, 10883, 10928, 11011, 11104, 11856, 12374, 12579, 12594, 12675, 12952, 13074, 13104, 13573, 13616, 13648, 13664, 13872, 16949, 17166, 18478, 18881, 18888, 19077, 19168, 19203, 21006, 21020, 21254, 21763, 21777, 22040, 22056, 22064, 24675, 24965, 24972, 25249, 25256, 25347, 25368, 25416, 25424, 26160, 32925, 33165, 33177, 33228, 33436, 33941, 34356, 34918, 38962, 41349, 41648, 43108, 43568, 45456, 49692, 49804, 51718, 52752, 53276, 57477, 65741, 65989, 67662, 67788, 71750, 75088, 77922, 78928, 84800, 90433, 98333, 98406, 98445, 98508, 98693, 98756, 98984, 99664, 100422, 100428, 101122, 103444, 104454, 106832, 106881, 108624, 108864, 110640, 116748, 116808, 132297, 132365, 132630, 134352, 136722, 138258, 138320, 140896, 148229, 148760, 148995, 149040, 149697, 149889, 152336, 152579, 152600, 152833, 152848, 153090, 153104, 155916, 156040, 156256, 157216, 164109, 164233, 164248, 164374, 165072, 165125, 165396, 165424, 165938, 166992, 169232, 170002, 171024, 171264, 174148, 174176, 180252, 180424, 180742, 180756, 181377, 181776, 182275, 182277, 182278, 182352, 183312, 184344, 185360, 189056, 196685, 196809, 197424, 197660, 197832, 198224, 201808, 202242, 202256, 202832, 207232, 209984, 213253, 213600, 213761, 218624, 221224, 221256, 221280, 222464, 263251, 266318, 266627, 266904, 267283, 267346, 267395, 267409, 267416, 267523, 267616, 267788, 267800, 268362, 268419, 268426, 269378, 269384, 269442, 269448, 274691, 274721, 274968, 275461, 275504, 275713, 275744, 275984, 283696, 283906, 284176, 287792, 288272, 295089, 295299, 295564, 295576, 296069, 296081, 296112, 299160, 299394, 300080, 300176, 301096, 303141, 307248, 311940, 312848, 313410, 314880, 315398, 316432, 316544, 320016, 327758, 328844, 329240, 329288, 329296, 329802, 331846, 332806, 332866, 332880, 333328, 333890, 334464, 336131, 339971, 340016, 341008, 344896, 346688, 348256, 349696, 353536, 394371, 394392, 394536, 394757, 394832, 395395, 396418, 397338, 398339, 398354, 398360, 398408, 398416, 398593, 398864, 399363, 400386, 400448, 401704, 402720, 406272, 406784, 407040, 410192, 410672, 411152, 411744, 412674, 412800, 413776, 414224, 414464, 414722, 414736, 414976, 415232, 417798, 418560, 418848, 419072, 419328, 524697, 524977, 525465, 525468, 525593, 525641, 525649, 525876, 525906, 527442, 528537, 528785, 529170, 529433, 529436, 529458, 529490, 529506, 529545, 529553, 529560, 529681, 529682, 529744, 529938, 529940, 529968, 530482, 530514, 530530, 530577, 530817, 530818, 531474, 531522, 531536, 531586, 531600, 531714, 531776, 533266, 533556, 534064, 534578, 536604, 536617, 536626, 536850, 537106, 537136, 537346, 537360, 537620, 537648, 537857, 537860, 537872, 538128, 538144, 542225, 542801, 544796, 544842, 545300, 545809, 545816, 545921, 545928, 546306, 546320, 548892, 550401, 550416, 557209, 557212, 557716, 558225, 558228, 558612, 559186, 560208, 561180, 561304, 562196, 562320, 563218, 564228, 564240, 569364, 590161, 590609, 590672, 590876, 590988, 591184, 591426, 591440, 594004, 594018, 594480, 594964, 595010, 595024, 595458, 595472, 596034, 596036, 596048, 599312, 600322, 602146, 602160, 603152, 611840, 622617, 622620, 622668, 622676, 622729, 622732, 623636, 623696, 623748, 624144, 624706, 624708, 624720, 626708, 627716, 627728, 627840, 628738, 628740, 628752, 632848, 634896, 656434, 660498, 660560, 660737, 660752, 664836, 668928, 672897, 675920, 676865, 676866, 676880, 688212, 689172, 689232, 689281, 689296, 692242, 693264, 720980, 721281, 721940, 722000, 722180, 722192, 725072, 726018, 726032, 726080, 729122, 730368, 733186, 734208, 737345, 741377, 741440, 742400, 746496, 787500, 787985, 790554, 790577, 791564, 791569, 791570, 791576, 791592, 791600, 791809, 791810, 792068, 792080, 793602, 804368, 805890, 807428, 807440, 807938, 807952, 808448, 820241, 820740, 820752, 823308, 823314, 823320, 824324, 824336, 825346, 826368, 852012, 852497, 852737, 853004, 853016, 853250, 853520, 856081, 856112, 856592, 857090, 857092, 857104, 857600, 858114, 869888, 872452, 872960, 873472, 918546, 918576, 918785, 921618, 921857, 922625, 922626, 922640, 922880, 934914, 934928, 937986, 938000, 939008, 1048789, 1049009, 1049265, 1049393, 1049654, 1049749, 1049756, 1049809, 1049900, 1050131, 1050670, 1051155, 1052178, 1052240, 1052702, 1052723, 1052977, 1053073, 1053210, 1053322, 1053336, 1053488, 1053715, 1053717, 1053718, 1053724, 1053746, 1053827, 1053841, 1053848, 1053896, 1053904, 1053957, 1053969, 1054000, 1054226, 1054232, 1054248, 1054256, 1054734, 1054739, 1054746, 1054762, 1054770, 1054796, 1055250, 1055280, 1055520, 1055750, 1055756, 1055762, 1055768, 1055816, 1055824, 1056258, 1056272, 1056931, 1057176, 1057185, 1057192, 1057200, 1057968, 1058096, 1058866, 1059112, 1059920, 1060899, 1060914, 1060995, 1061016, 1061153, 1061168, 1061249, 1061264, 1061936, 1061968, 1061984, 1062017, 1062032, 1062145, 1062160, 1062176, 1065696, 1066544, 1067046, 1067568, 1067600, 1067616, 1068546, 1068560, 1069616, 1069840, 1070114, 1070128, 1070352, 1070594, 1070608, 1070624, 1074224, 1074336, 1074448, 1081395, 1081397, 1081398, 1082136, 1082389, 1082420, 1082629, 1082641, 1082928, 1085462, 1085468, 1085490, 1086484, 1086512, 1086724, 1086736, 1093680, 1093904, 1099280, 1101830, 1101844, 1102864, 1106000, 1115336, 1119312, 1119424, 1120336, 1134688, 1147153, 1147984, 1148176, 1151010, 1151024, 1152016, 1168384, 1180700, 1180824, 1181232, 1184792, 1185296, 1186832, 1196592, 1197104, 1197584, 1197600, 1198128, 1199120, 1200656, 1201168, 1201664, 1205280, 1205376, 1212444, 1212976, 1213445, 1213460, 1213488, 1213968, 1213984, 1216536, 1217552, 1228820, 1229328, 1229840, 1230336, 1232912, 1233920, 1246232, 1246344, 1250320, 1251344, 1266688, 1311878, 1311920, 1312336, 1314368, 1315472, 1315846, 1315858, 1315888, 1315920, 1315936, 1315970, 1315984, 1316128, 1316368, 1316960, 1317890, 1317952, 1318400, 1319984, 1320224, 1323026, 1323056, 1323296, 1324048, 1324064, 1324288, 1343588, 1344548, 1344560, 1344592, 1344608, 1345040, 1347590, 1347602, 1347632, 1348612, 1348624, 1348640, 1348864, 1351728, 1355792, 1355808, 1356032, 1376672, 1377360, 1380400, 1380432, 1380448, 1381378, 1381392, 1381440, 1381504, 1382402, 1382464, 1442448, 1442864, 1442960, 1443344, 1446416, 1446928, 1447424, 1448960, 1451040, 1452064, 1453056, 1455104, 1573020, 1573034, 1573041, 1573260, 1573265, 1573272, 1573425, 1573521, 1573537, 1573552, 1573649, 1573916, 1573932, 1573938, 1573940, 1573969, 1574028, 1574033, 1574036, 1574040, 1574050, 1574056, 1574064, 1574156, 1574161, 1574168, 1574417, 1574418, 1574448, 1574480, 1574496, 1574962, 1574993, 1575012, 1575954, 1576016, 1576986, 1576988, 1577002, 1577009, 1577010, 1577036, 1577044, 1577098, 1577105, 1577112, 1577233, 1577345, 1577360, 1577490, 1577520, 1577602, 1577616, 1577744, 1577996, 1578001, 1578002, 1578004, 1578008, 1578018, 1578024, 1578032, 1578056, 1578064, 1578080, 1578113, 1578114, 1578120, 1578128, 1578241, 1578244, 1578256, 1578498, 1578512, 1578528, 1579025, 1579026, 1579042, 1579056, 1579076, 1579088, 1579104, 1579265, 1580034, 1580036, 1580048, 1580096, 1580288, 1581106, 1581336, 1582128, 1582337, 1582352, 1583122, 1583138, 1583152, 1583361, 1584144, 1584384, 1585170, 1585176, 1585185, 1585186, 1585192, 1585200, 1585409, 1585424, 1586177, 1586192, 1586208, 1586432, 1589840, 1590786, 1590800, 1591376, 1592322, 1592336, 1593364, 1593424, 1593858, 1593872, 1593984, 1594370, 1594384, 1594496, 1594880, 1598480, 1605660, 1605708, 1605716, 1606162, 1606673, 1606676, 1606736, 1607184, 1609740, 1609746, 1609748, 1609752, 1610756, 1610768, 1617936, 1638442, 1638481, 1638568, 1638673, 1638785, 1639448, 1639496, 1639504, 1639560, 1639696, 1640528, 1642513, 1642530, 1642544, 1642576, 1642592, 1642625, 1643522, 1643536, 1643584, 1643648, 1644546, 1644560, 1644608, 1656896, 1658944, 1659904, 1671185, 1671192, 1671240, 1671248, 1672208, 1672256, 1675266, 1675280, 1676288, 1704980, 1705008, 1705089, 1705104, 1709057, 1709072, 1713184, 1717248, 1720340, 1721360, 1721472, 1724432, 1725440, 1729536, 1736724, 1737729, 1737732, 1737744, 1740816, 1741824, 1748992, 1769520, 1769601, 1770512, 1770624, 1773569, 1773584, 1774592, 1786880, 1789952, 1836050, 1836068, 1836080, 1836560, 1838082, 1839122, 1839152, 1839632, 1839872, 1840130, 1840132, 1840144, 1840160, 1840384, 1840640, 1841154, 1841184, 1842176, 1867794, 1868304, 1868804, 1868816, 1869312, 1871874, 1871876, 1871888, 1872896, 1900592, 1901570, 1901584, 1901824, 1902594, 1904642, 1904656, 1904672, 1905664, 1906688, 1966128, 1967108, 1967120, 1967136, 1970192, 1971200, 2132233, 2132498, 2132516, 2134290, 2135060, 2138260, 2138273, 2138436, 2146444, 2146828, 2146836, 2147345, 2164876, 2164932, 2165314, 2167828, 2167874, 2171017, 2171170, 2171201, 2179393, 2230465, 2231314, 2232850, 2233353, 2233362, 2236684, 2244801, 2244876, 2245140, 2245153, 2245666, 2361482, 2362434, 2363530, 2363537, 2363681, 2363916, 2364428, 2364433, 2364434, 2364482, 2367777, 2368548, 2657296, 2657344, 2658440, 2658448, 2659344, 2662928, 2689344, 2691600, 2691616, 2692112, 2692160, 2695440, 2696208, 2703936, 2704392, 2756880, 2757648, 2757696, 2761760, 2769936, 2888208, 2888712, 2888720, 2888736, 2900496, 2901008, 3148305, 3148306, 3148812, 3148818, 3149962, 3149969, 3150097, 3150113, 3150346, 3150354, 3150860, 3150865, 3150866, 3150868, 3150882, 3154081, 3154082, 3154209, 3155009, 3163170, 3178764, 3178769, 3179026, 3179537, 3179540, 3179556, 3182604, 3182610, 3182612, 3182626, 3182852, 3182864, 3183620, 3183632, 3183648, 3186721, 3186945, 3186960, 3194900, 3195394, 3195408, 3195920, 3211457, 3211537, 3213322, 3215377, 3215394, 3215489, 3215552, 3216386, 3216400, 3216448, 3277345, 3277836, 3277844, 3279876, 3279888, 3281424, 3281921, 3281928, 3281936, 3285128, 3286048, 3293204, 3293712, 3293728, 3294224, 3294240, 3408914, 3408932, 3410496, 3410946, 3411008, 3411986, 3412036, 3412098, 3412112, 3412256, 3412496, 3412994, 3412996, 3413008, 3413024, 3413056, 3416082, 3416352, 3417104, 3417120, 3673104, 3673152, 3674248, 3674256, 3674384, 3674640, 3674656, 3675144, 3675152, 3675168, 3675200, 3678472, 3678480, 3679248, 3679264, 3686928, 3686976, 3687440, 3703312, 3703824, 3703872, 3706888, 3706896, 3707904, 3710992, 3735688, 3735712, 3735824, 3736584, 3736592, 3736640, 3737616, 3737664, 3737856, 3739664, 3739680, 3739712, 3739776, 3740672, 3752000, 3752960, 3801232, 3802128, 3802144, 3805200, 3806208, 3809312, 3810304, 3817488, 3817600, 3818496, 3932688, 3933200, 3933216, 3934240, 3935232, 3936272, 3936288, 3936512, 3936768, 3937280, 4194507, 4194785, 4194957, 4194972, 4196427, 4199555, 4200530, 4201490, 4202000, 4202886, 4204588, 4204896, 4205376, 4212995, 4213505, 4219048, 4219528, 4227117, 4227612, 4231190, 4232240, 4243992, 4262480, 4270146, 4292660, 4294160, 4300896, 4332546, 4358916, 4378626, 4391616, 4392966, 4457624, 4461697, 4461712, 4490497, 4494352, 4501508, 4509712, 4522117, 4588680, 4593728, 4594688, 4604288, 4718748, 4718761, 4719252, 4719440, 4719753, 4719768, 4719784, 4719792, 4719890, 4720722, 4720961, 4721682, 4721922, 4722770, 4723220, 4723344, 4723730, 4723760, 4723841, 4723842, 4723856, 4724240, 4724754, 4724784, 4724802, 4724816, 4724832, 4725762, 4725776, 4726828, 4728868, 4729090, 4730112, 4731936, 4732416, 4735617, 4739201, 4739600, 4739712, 4751388, 4751442, 4751892, 4752912, 4755474, 4755476, 4756496, 4763652, 4784180, 4784720, 4784769, 4785680, 4786242, 4786256, 4794370, 4801025, 4816916, 4816962, 4816976, 4817424, 4817936, 4818432, 4850818, 4854786, 4870146, 4886530, 4887552, 4915296, 4916226, 4916352, 4981784, 4982017, 4985857, 4985872, 4986881, 4987904, 5001232, 5013516, 5013528, 5014529, 5014544, 5017604, 5017616, 5018624, 5047312, 5064704, 5113088, 5116928, 5132288, 5242910, 5243173, 5244208, 5244440, 5246998, 5248003, 5248018, 5248048, 5248528, 5252384, 5255264, 5256224, 5260048, 5263408, 5263888, 5375016, 5379584, 5394944, 5455904, 5509200, 5510160, 5514496, 5518336, 5570640, 5571600, 5641216, 5767194, 5767196, 5767212, 5767220, 5767265, 5767760, 5767937, 5767952, 5768210, 5768216, 5768232, 5768240, 5768449, 5768464, 5768705, 5768720, 5771282, 5771284, 5771297, 5771312, 5771344, 5771360, 5771792, 5772289, 5772290, 5772304, 5772320, 5772800, 5775400, 5776416, 5776640, 5779458, 5779488, 5780480, 5784080, 5787650, 5787664, 5788160, 5791746, 5832752, 5832769, 5832784, 5832800, 5833730, 5833744, 5899296, 5903360, 5918720, 5963808, 5964800, 5980160, 6030352, 6030592, 6033412, 6033424, 6034432, 6094864, 6095872, 6160388, 6161408, 6164480, 6293825, 6294546, 6295746, 6296084, 6296594, 6299788, 6299940, 6308001, 6324498, 6324748, 6324756, 6328338, 6328340, 6329360, 6329376, 6332452, 6332676, 6332736, 6341128, 6341136, 6357185, 6359106, 6359568, 6359616, 6365250, 6365344, 6373889, 6422666, 6424864, 6425602, 6427650, 6438922, 6439048, 6553740, 6553921, 6555713, 6556680, 6557825, 6557840, 6558721, 6558736, 6561804, 6818112, 6818832, 6819984, 6820368, 6820880, 6820896, 6824992, 6832264, 6832656, 6849040, 6849552, 6852624, 6853632, 6857216, 6881440, 6881808, 6881856, 6882320, 6883344, 6883392, 6889504, 6890496, 6898176, 6947872, 6950976, 6951936, 6963328, 7078920, 7078928, 7080960, 7082000, 7083008, 7094288, 7340321, 7340324, 7341074, 7344146, 7344148, 7344161, 7344656, 7345153, 7345154, 7345168, 7345184, 7348512, 7349280, 7356688, 7356944, 7405633, 7406594, 7406608, 7421984, 7471116, 7472136, 7472160, 7475712, 7476224, 7487520, 7488000, 7603216, 7606276, 7606288, 7606336, 7607296, 7610624, 7611392, 7864592, 7864848, 7864896, 7865352, 7865360, 7865376, 7868432, 7868448, 7868480, 7868928, 7869440, 7872520, 7872544, 7872768, 7873536, 7880720, 7881216, 7929872, 7929888, 7929920, 7930880, 7946240, 7995424, 7996416, 7999488, 8011776, 8126480, 8126720, 8127488, 8130560]
def ms24_4 : List ℕ := [2621447, 2097272, 2099072, 2127872, 2588672, 5277824, 4264200, 4333585, 4456994, 4211780, 37441, 41994, 68641, 135332, 264468, 278665, 573728, 598208, 657928, 1131024, 1179970, 1840128]
def arcs24_4 : List ℕ := [435, 670, 718, 726, 795, 813, 1235, 1565, 2254, 2259, 2474, 2707, 2758, 2770, 3282, 3666, 4403, 4499, 4638, 4762, 5149, 5267, 5330, 5395, 5426, 5654, 5660, 6171, 6222, 6291, 6298, 6346, 6354, 6531, 6802, 7250, 7314, 7320, 7362, 7368, 7376, 7686, 7698, 8493, 8525, 8549, 8611, 8626, 8749, 8790, 8854, 8860, 8973, 8997, 9001, 9004, 9036, 9060, 9780, 10317, 10342, 10418, 10569, 10627, 10658, 10664, 10822, 10834, 10852, 10883, 10885, 10886, 10898, 10928, 11011, 11104, 11856, 12374, 12579, 12594, 12675, 12690, 12822, 12828, 12946, 12952, 13062, 13074, 13104, 13573, 13616, 13648, 13664, 13844, 13872, 17166, 17586, 17683, 18478, 18515, 18610, 18642, 18658, 19078, 19138, 19168, 19203, 19602, 20510, 20531, 20690, 20755, 20882, 20944, 21006, 21254, 21523, 21554, 21650, 21763, 21777, 21778, 22056, 24630, 24675, 24726, 24754, 24966, 24978, 25125, 25132, 25222, 25347, 25349, 25350, 25356, 25416, 25776, 32947, 32982, 33171, 33228, 33430, 33436, 33941, 34356, 34918, 37266, 38962, 41349, 41524, 41620, 41648, 43108, 43556, 43568, 45456, 49302, 49362, 49798, 51219, 51282, 51718, 53270, 53276, 53394, 54416, 57492, 57988, 65694, 65939, 65970, 66126, 66190, 66404, 66710, 66716, 67662, 67726, 67738, 68166, 68230, 69718, 69779, 70678, 70738, 70802, 71174, 71750, 71762, 71826, 72198, 72322, 73782, 74022, 74034, 74253, 74284, 74499, 74501, 74502, 74532, 76294, 76546, 77846, 77874, 78342, 78868, 79364, 81966, 82310, 83982, 84042, 84102, 84354, 86114, 87170, 90150, 90156, 90371, 90373, 90374, 98333, 98358, 98390, 98406, 98451, 98453, 98454, 98460, 98482, 98579, 98691, 98693, 98694, 98705, 98706, 98860, 98950, 98956, 98984, 99078, 99476, 99664, 100422, 100428, 100434, 100870, 101122, 102422, 102450, 102546, 103444, 103568, 104454, 104466, 106548, 106757, 107044, 107268, 109060, 109312, 110612, 110640, 114822, 116742, 116748, 116802, 116808, 118790, 118914, 119936, 122885, 132365, 132630, 134290, 134352, 136722, 138258, 138320, 140896, 147486, 148229, 148530, 148626, 148760, 148995, 149554, 149650, 149712, 150546, 150658, 150672, 151578, 152579, 152594, 152600, 152833, 152848, 153090, 155916, 156166, 156256, 156290, 156420, 157216, 164109, 164248, 164374, 164498, 165072, 165125, 165396, 165424, 165938, 166992, 169232, 170002, 171024, 171264, 172804, 174148, 174176, 180246, 180252, 180370, 180432, 180742, 180866, 181392, 182275, 182277, 182278, 182290, 182352, 183312, 184338, 184344, 185360, 188932, 189056, 196638, 196685, 196762, 197251, 197381, 197654, 197660, 197778, 197784, 198150, 198802, 201746, 201808, 202242, 202770, 202832, 205318, 205572, 205600, 206084, 206340, 206854, 209410, 210432, 213006, 213034, 213253, 214146, 215046, 215170, 215424, 217091, 218114, 221190, 221196, 221218, 221224, 221444, 222464, 263251, 263378, 265410, 266318, 266450, 268362, 268482, 270437, 270689, 270924, 271176, 271536, 271681, 271712, 271877, 271952, 272451, 273984, 274502, 274508, 274514, 274578, 274691, 274721, 274784, 274818, 274956, 274968, 275088, 282706, 286802, 287552, 287792, 295110, 295122, 296112, 296144, 296160, 299154, 299394, 301096, 303141, 303204, 303280, 303748, 303760, 305248, 307248, 307344, 307584, 311378, 313410, 314880, 315398, 315410, 319568, 320004, 327758, 327763, 328268, 328786, 328838, 328850, 329228, 329288, 329802, 331795, 331846, 331858, 331922, 333890, 333954, 334464, 335916, 336131, 336389, 336396, 336641, 337412, 339971, 339973, 339974, 339986, 340016, 340484, 345346, 346178, 348166, 348226, 348256, 352262, 352292, 352514, 353536, 393936, 394386, 394448, 394536, 394757, 394832, 396418, 396480, 397338, 399363, 401484, 401704, 401988, 402528, 402720, 402948, 403008, 403552, 403586, 404544, 404608, 405576, 406272, 410642, 410672, 411744, 412674, 413714, 413776, 414464, 417798, 417888, 418308, 418368, 418560, 418848, 419072, 419328, 524698, 524977, 525468, 525490, 525593, 525641, 525649, 525876, 525906, 526514, 527442, 527506, 528538, 528785, 528786, 529042, 529170, 530482, 530514, 530530, 530577, 530578, 530817, 530818, 533044, 533266, 533556, 534036, 534052, 534064, 534578, 536604, 536617, 536626, 536850, 537106, 537108, 537136, 537346, 537348, 537360, 541842, 542801, 542802, 542866, 543762, 543874, 543888, 544794, 544796, 544842, 544850, 544914, 545410, 548892, 550401, 557212, 557714, 557716, 558225, 558228, 558612, 559186, 560208, 561180, 561298, 561304, 563218, 565780, 569364, 590876, 591122, 593970, 595986, 622617, 622620, 623636, 624132, 624658, 626706, 626708, 628738, 628740, 628752, 656434, 656530, 664836, 671890, 672786, 672898, 672912, 675858, 675920, 688212, 688274, 689172, 689232, 689281, 689296, 692242, 720946, 721938, 721940, 722180, 722192, 725010, 738306, 741377, 741378, 794668, 795393, 802898, 804930, 811026, 811524, 819276, 819282, 819346, 819844, 819856, 821314, 827908, 827920, 829441, 851994, 852012, 852737, 870402, 917601, 917650, 933906, 933968, 942082, 942084, 1048734, 1048755, 1048789, 1048877, 1049009, 1049133, 1049230, 1049292, 1049357, 1049381, 1049385, 1049388, 1049629, 1049654, 1049747, 1049749, 1049750, 1049756, 1049778, 1049809, 1049869, 1049881, 1049900, 1050125, 1050156, 1050651, 1050670, 1050701, 1051236, 1052166, 1052699, 1052701, 1052702, 1052715, 1052723, 1052819, 1052826, 1052977, 1053073, 1053198, 1053322, 1054731, 1054733, 1054734, 1054739, 1054745, 1054746, 1054762, 1054770, 1054796, 1055238, 1055520, 1056813, 1056822, 1056845, 1056869, 1056918, 1056924, 1056931, 1056946, 1057037, 1057061, 1057065, 1057068, 1057157, 1057164, 1057176, 1057185, 1057192, 1057200, 1057293, 1057317, 1057321, 1057324, 1057356, 1057380, 1057411, 1057413, 1057414, 1057420, 1057441, 1057448, 1057541, 1057545, 1057548, 1057569, 1057572, 1057576, 1057844, 1057925, 1057940, 1057968, 1058053, 1058084, 1058096, 1058309, 1058340, 1058400, 1058829, 1058854, 1058860, 1058866, 1058885, 1058889, 1058892, 1058916, 1059081, 1059112, 1059331, 1059333, 1059334, 1059364, 1059396, 1059424, 1059585, 1059616, 1059920, 1060356, 1060416, 1060877, 1060886, 1060892, 1060899, 1060905, 1060914, 1060940, 1060948, 1060995, 1061010, 1061016, 1061125, 1061153, 1061168, 1061249, 1061264, 1061382, 1061388, 1061416, 1061506, 1061512, 1061636, 1061664, 1065006, 1066146, 1067022, 1067046, 1067050, 1067052, 1068296, 1069070, 1069091, 1069098, 1069317, 1073187, 1073189, 1073190, 1073196, 1073249, 1073286, 1073314, 1073413, 1073420, 1073540, 1074336, 1074433, 1081373, 1081389, 1081395, 1081397, 1081398, 1081613, 1081625, 1081900, 1082124, 1082389, 1082420, 1082629, 1082641, 1082916, 1085462, 1085468, 1085490, 1089573, 1089588, 1089620, 1089636, 1089797, 1090084, 1090308, 1093652, 1093680, 1093892, 1093904, 1101830, 1101836, 1105925, 1114158, 1114189, 1114254, 1114282, 1114501, 1115270, 1115276, 1116174, 1116236, 1118339, 1120262, 1120324, 1122317, 1122342, 1122348, 1122565, 1122596, 1123588, 1124358, 1124364, 1126403, 1126405, 1126406, 1126434, 1146893, 1146918, 1146924, 1146956, 1146980, 1147141, 1148164, 1150982, 1151010, 1155077, 1155108, 1155329, 1155332, 1159172, 1159200, 1180685, 1180700, 1180824, 1181189, 1189380, 1189408, 1190916, 1197096, 1198085, 1204236, 1204264, 1205280, 1205376, 1212429, 1212444, 1212457, 1213445, 1213460, 1213488, 1213956, 1213984, 1216536, 1221124, 1221152, 1228805, 1228812, 1229825, 1232904, 1236996, 1245197, 1246220, 1246344, 1253388, 1253416, 1254404, 1255428, 1310821, 1311308, 1311428, 1318949, 1318956, 1318981, 1318988, 1319009, 1319012, 1319046, 1319058, 1319088, 1319201, 1319208, 1319328, 1319429, 1319436, 1319492, 1319496, 1319556, 1319681, 1319688, 1320963, 1321000, 1321025, 1321032, 1321056, 1321473, 1321536, 1329248, 1335302, 1335332, 1335392, 1343507, 1343525, 1343532, 1343537, 1343564, 1343588, 1344012, 1344264, 1351685, 1351713, 1351716, 1351728, 1351748, 1351760, 1351776, 1351937, 1352196, 1352448, 1359878, 1368068, 1368128, 1376270, 1376300, 1376325, 1376332, 1376356, 1376390, 1376672, 1378314, 1378376, 1384451, 1384453, 1384454, 1384460, 1384484, 1384488, 1384705, 1384736, 1386498, 1386504, 1442309, 1449996, 1450024, 1450500, 1450624, 1452064, 1460256, 1466372, 1466400, 1573018, 1573020, 1573034, 1573041, 1573042, 1573145, 1573260, 1573265, 1573272, 1573476, 1573537, 1574962, 1574993, 1575012, 1581084, 1581097, 1581100, 1581106, 1581108, 1581321, 1581324, 1581336, 1581601, 1581604, 1581825, 1581828, 1583122, 1583138, 1583140, 1583152, 1583361, 1591361, 1597452, 1605657, 1605660, 1605708, 1605716, 1613844, 1614340, 1638442, 1638444, 1671177, 1671180, 1728516, 1736724, 1744900, 2132233, 2132498, 2132516, 2134162, 2134290, 2135060, 2138260, 2138273, 2138436, 2138644, 2138660, 2146450, 2146452, 2146498, 2146828, 2147345, 2164874, 2164876, 2164882, 2165314, 2165316, 2166929, 2166930, 2167826, 2167828, 2167874, 2171154, 2171170, 2171172, 2171401, 2171404, 2171428, 2171924, 2179234, 2179393, 2230418, 2230465, 2231314, 2232850, 2233353, 2233362, 2236684, 2236996, 2244754, 2244876, 2245153, 2245650, 2245666, 2361538, 2362434, 2363538, 2363586, 2363681, 2363916, 2367634, 2367777, 2367809, 2368012, 2368068, 2368548, 2368577, 2376722, 2657296, 2657344, 2658440, 2658448, 2662928, 2691616, 2704392, 2756880, 2761760, 2769040, 2769936, 2885792, 2892040, 2892304, 2900544, 3148041, 3148324, 3148356, 3148812, 3148818, 3149962, 3149969, 3149970, 3150097, 3150113, 3150346, 3150348, 3154060, 3154066, 3154068, 3154081, 3154082, 3154185, 3154188, 3154209, 3154212, 3154441, 3154444, 3154465, 3154468, 3154500, 3154964, 3154980, 3155009, 3162274, 3162380, 3163170, 3178761, 3178764, 3178769, 3179020, 3179044, 3179537, 3179540, 3179556, 3182604, 3182610, 3182612, 3182626, 3182852, 3182864, 3186708, 3186721, 3186724, 3186756, 3186945, 3186948, 3186960, 3187204, 3187232, 3194892, 3195905, 3211402, 3211404, 3211426, 3211556, 3212300, 3213322, 3213324, 3213380, 3215394, 3215428, 3215489, 3215490, 3219465, 3219468, 3219490, 3219492, 3219713, 3219716, 3219744, 3220484, 3277345, 3277833, 3277836, 3277844, 3279876, 3279888, 3280905, 3285004, 3285128, 3285508, 3285536, 3286020, 3286048, 3293196, 3293217, 3294209, 3294216, 3294240, 3408018, 3408068, 3408161, 3408396, 3408452, 3409930, 3409985, 3410433, 3410496, 3416076, 3416082, 3416097, 3416100, 3416129, 3416132, 3416194, 3416196, 3416208, 3416224, 3416321, 3416328, 3416352, 3416577, 3416580, 3416584, 3416640, 3424292, 3678472, 3678480, 3678752, 3710992, 3711488, 3737856, 3801232, 3809312, 3817600, 4194462, 4194785, 4194972, 4196427, 4198610, 4199555, 4199570, 4200530, 4201490, 4202000, 4202886, 4203148, 4204588, 4204896, 4205376, 4211090, 4212762, 4212995, 4213505, 4214930, 4219266, 4227117, 4227612, 4231190, 4232240, 4236036, 4247570, 4259990, 4260485, 4261010, 4261970, 4270086, 4270596, 4292630, 4292660, 4292690, 4300836, 4301316, 4308995, 4332546, 4358916, 4378626, 4392066, 4392966, 4407426, 4409346, 4460752, 4466760, 4490497, 4497728, 4501508, 4509712, 4523152, 4593728, 4718746, 4718748, 4718994, 4719252, 4719440, 4719762, 4719768, 4719784, 4719792, 4719890, 4720722, 4720961, 4721682, 4721922, 4722770, 4722834, 4723220, 4723344, 4724754, 4724784, 4724802, 4724816, 4724832, 4726828, 4727556, 4728868, 4729090, 4730112, 4731396, 4735002, 4735122, 4737042, 4739090, 4739202, 4739216, 4739712, 4751388, 4751442, 4751892, 4752912, 4755474, 4755476, 4760068, 4763652, 4784180, 4785170, 4786194, 4802562, 4816914, 4816916, 4817412, 4817936, 4818432, 4850818, 4866178, 4870146, 4886530, 4916226, 4931586, 4981057, 4982849, 4988940, 5013516, 5013528, 5013576, 5013584, 5021700, 5064704, 5112192, 5242910, 5242925, 5243173, 5243405, 5243653, 5244208, 5244425, 5246998, 5251116, 5251364, 5251596, 5251656, 5251844, 5252384, 5255174, 5255264, 5255684, 5263363, 5263393, 5267496, 5316614, 5316644, 5375016, 5390376, 5513228, 5513288, 5529856, 5570565, 5570625, 5578756, 5636108, 5767194, 5767196, 5767209, 5767212, 5767220, 5767241, 5767265, 5767937, 5767940, 5775372, 5775396, 5775400, 5775620, 5775876, 5776128, 5783562, 5791746, 5791752, 5832740, 5963780, 5963808, 6293825, 6294546, 6295698, 6295746, 6296084, 6296594, 6299788, 6299940, 6300172, 6307986, 6308114, 6324498, 6324748, 6324756, 6328338, 6328340, 6329360, 6329376, 6332452, 6332676, 6332736, 6332932, 6340626, 6341128, 6357138, 6357140, 6358034, 6359058, 6359106, 6359556, 6359616, 6365220, 6365700, 6373506, 6373536, 6422666, 6424864, 6425602, 6427650, 6438922, 6439042, 6553921, 6555713, 6556680, 6557840, 6557888, 6561804, 6561924, 6562112, 6818112, 6818832, 6819984, 6820368, 6824992, 6832272, 6849040, 6849552, 6852624, 6857216, 6882320, 6883344, 6947872, 6950976, 6963328, 7078032, 7078208, 7080000, 7086088, 7086336, 7094288, 7340321, 7340324, 7340553, 7340556, 7341065, 7341074, 7344146, 7344148, 7344161, 7344644, 7348236, 7348260, 7348484, 7348512, 7348740, 7348744, 7348800, 7349280, 7356426, 7356449, 7356673, 7405604, 7405633, 7406594, 7413762, 7413764, 7413792, 7414784, 7471116, 7471620, 7472136, 7472160, 7475712, 7487496, 7487520, 7602188, 7602241, 7602433, 7610372, 7610376, 7610432, 7610624, 7618816, 7864592, 7864896, 7872520, 7872544, 7872768, 7873024, 7880712, 7929888, 7995424, 8011776]
def ms24 (j : Fin 5) : List ℕ := ![ms24_0,ms24_1,ms24_2,ms24_3,ms24_4] j
def arcs24 (j : Fin 5) : List ℕ := ![arcs24_0,arcs24_1,arcs24_2,arcs24_3,arcs24_4] j
end Rook

end

section
-- AC24

open Finset
namespace Rook.Check24
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def allowPair (i j : ℕ) : List ℕ → ℕ
| [] => 8388607
| v :: vs => if (v >>> i)%2 == 1 && (v >>> j)%2 == 1 then
             allowPair i j vs &&& (8388607 ^^^ v) else allowPair i j vs

def allowNext (ms : List ℕ) (i : ℕ) : List ℕ → ℕ
| [] => 8388607
| j :: l => allowPair i j ms &&& allowNext ms i l

/-- Search by high bits to avoid scanning the entire arc list at each leaf. -/
def lookup (arcs : List (List ℕ)) (t : ℕ) := (arcs[t >>> 17]?.getD []).contains t

lemma lookup_sound {arcs : List (List ℕ)} {t : ℕ} (h : lookup arcs t = true) : t ∈ arcs.flatten := by
  unfold lookup at h
  cases e : arcs[t >>> 17]? with
  | none => simp [e] at h
  | some l =>
    rw [e] at h
    exact List.mem_flatten.mpr ⟨l, List.mem_of_getElem? e, by simpa using h⟩

def arcScan (ms : List ℕ) (arcs : List (List ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
| 0, k, _, t, _ => k != 0 || lookup arcs t
| n+1, k, m, t, l =>
    if k == 0 then lookup arcs t else if m == 0 || n+1 < k then true else
    arcScan ms arcs n k m t l && ((m >>> n)%2 == 0 ||
      arcScan ms arcs n (k-1) (m &&& allowNext ms n l &&& (2^n-1)) (t+2^n) (n::l))

lemma fullBit {x : ℕ} (h : x < 23) : (8388607 : ℕ).testBit x = true := by
  change (2^23 - 1 : ℕ).testBit x = true
  generalize 23 = n at *; simp [h]

lemma shiftEq (n k : ℕ) : ((n >>> k)%2 == 1) = n.testBit k := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

lemma allowPair_bit {w : Word} (x y z : Y) (h : x.val < 23) (e : x < y) (f : y < z)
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

lemma allowNext_bit {w : Word} (x y : Y) (h : x.val < 23) (e : x < y)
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

lemma arcScan_aux {w : Word} {ms : List ℕ} {arcs : List (List ℕ)}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 2)
    (n m t : ℕ) (l : List ℕ) (S : Word) (sb : S ⊆ w) (hn : n ≤ 23)
    (hb : ∀ x ∈ S, x.val < n ∧ m.testBit x.val = true)
    (hl : ∀ j ∈ l, ∃ z ∈ w, z.val = j ∧ n ≤ z.val)
    (ht : t + mask S = mask w)
    (chk : arcScan ms arcs n S.card m t l = true) : mask w ∈ arcs.flatten := by
  induction n generalizing S m t l with
  | zero =>
    have h : S = ∅ := eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ (hb _ hx).1
    subst S
    simp [mask] at ht
    rw [show mask w = t from ht.symm]; apply lookup_sound; simpa [arcScan] using chk
  | succ n ih =>
    rw [arcScan] at chk
    split at chk
    · next hh =>
        have h : S = ∅ := by simpa using hh
        subst S; simp [mask] at ht
        rw [show mask w = t from ht.symm]; apply lookup_sound; simpa using chk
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

lemma arcScan_sound {w : Word} {ms : List ℕ} {arcs : List ℕ} {buckets : List (List ℕ)} {model : Code}
    (hm : ∀ v ∈ ms, ∃ a ∈ model, mask a = v)
    (chk : buckets.flatten = arcs ∧ arcScan ms buckets 23 6 8388607 0 [] = true)
    (h : w.card = 6) (hw : ∀ a ∈ model, (w ∩ a).card ≤ 2) : mask w ∈ arcs := by
  obtain ⟨rfl,chk⟩ := chk
  rw [← h] at chk
  apply arcScan_aux _ _ _ _ _ w (Subset.refl _) le_rfl _ (by simp) (zero_add _) chk
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := hm _ hv
    exact ⟨a,rfl,hw a ha⟩
  · intro x hx
    exact ⟨x.isLt,fullBit x.isLt⟩
end Rook.Check24
#print axioms Rook.Check24.arcScan_sound

end

section
-- ArcTest240


namespace Rook
open Check24
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
lemma ms24_0_ok : ∀ t ∈ ms24_0, ∃ a ∈ model24_0, mask a = t := by decide +kernel
def buckets24_0 : List (List ℕ) := [[822, 826, 828, 851, 853, 854, 870, 915, 921, 922, 938, 963, 1334, 1436, 1590, 1626, 1635, 1737, 2453, 2502, 2617, 2652, 2666, 2723, 4454, 4524, 4659, 4661, 4662, 4694, 4710, 4902, 4934, 4962, 4964, 5669, 5684, 6442, 7196, 8533, 8550, 8796, 8806, 8906, 8988, 8998, 9012, 9030, 9044, 9058, 9060, 9539, 10828, 11397, 12341, 12380, 12390, 12437, 12441, 12444, 12453, 12492, 12582, 12614, 12642, 12644, 12838, 12852, 12870, 12884, 12898, 12900, 13062, 13090, 13092, 13122, 13124, 13152, 13573, 13844, 13904, 14604, 15008, 18819, 18985, 19000, 20540, 20566, 20649, 21074, 21251, 21796, 22112, 22556, 22584, 22790, 22944, 23088, 23564, 24677, 24771, 24884, 25392, 25862, 26178, 26785, 26885, 27232, 27840, 33174, 33334, 33338, 33340, 33365, 33369, 33372, 33388, 33427, 33558, 33562, 33564, 33620, 33682, 33846, 34070, 34074, 34076, 34196, 34326, 34330, 34332, 34342, 34354, 34356, 34377, 34392, 34497, 35156, 35349, 35412, 36918, 36922, 36924, 36956, 36972, 37013, 37316, 37395, 37397, 37398, 37414, 37426, 37428, 37460, 37476, 37521, 37638, 37700, 37824, 37916, 37940, 37976, 38156, 38405, 38420, 38436, 38448, 38480, 38496, 39174, 39430, 39444, 39458, 39472, 39956, 39984, 41045, 41049, 41052, 41109, 41126, 41157, 41244, 41300, 41500, 41510, 41524, 41548, 41556, 41560, 41572, 41634, 41734, 41738, 41740, 41748, 41752, 41796, 41808, 42117, 42132, 42177, 42246, 42260, 42320, 42502, 42516, 42576, 42640, 42688, 43332, 43588, 43616, 44037, 49212, 49430, 49554, 49690, 49720, 49938, 50438, 50698, 50784, 51284, 51462, 51476, 51715, 51760, 51792, 51808, 52230, 52320, 66099, 66137, 67009, 67676, 67747, 67971, 68002, 68121, 68131, 68145, 68184, 70179, 72226, 73813, 74053, 76037, 76100, 84227, 88074, 90371, 92417, 98841, 100373, 100881, 100912, 101381, 101396, 103429, 103937, 104992, 105476, 106517, 106641, 108549, 108804, 116784], [131477, 131642, 131670, 131862, 131890, 132636, 133521, 135225, 135764, 139420, 140564, 143388, 143444, 152112, 154128, 163898, 163925, 163989, 164037, 164118, 164244, 164374, 164378, 164380, 164394, 164402, 164408, 164436, 164614, 164626, 164628, 164752, 164892, 165140, 165388, 165396, 165400, 165424, 165456, 165472, 166480, 166992, 167957, 167961, 167964, 167992, 168020, 168468, 168496, 168516, 168528, 168544, 168708, 170512, 172060, 172116, 172180, 172228, 172294, 172308, 173076, 173136, 173316, 173328, 175168, 180246, 180754, 180784, 181792, 182275, 182786, 182800, 196659, 196693, 196761, 197146, 197170, 197410, 197893, 198224, 198681, 198801, 198915, 199041, 199178, 199192, 199248, 199760, 201312, 204884, 205062, 207040, 208964, 215043, 217121, 229397, 229401, 229404, 229521, 229912, 229936, 230405, 230420, 230660, 230928, 231441, 231952, 232449, 232464, 233477, 233481, 233484, 234016, 236032, 237588, 237712, 237828, 239872, 245808, 247809, 247824, 248832], [262460, 262486, 262709, 262713, 262716, 262742, 262746, 262748, 262764, 262803, 262809, 262810, 262825, 262858, 262931, 262933, 262934, 262937, 262938, 262940, 262956, 262964, 262968, 262982, 262994, 262996, 263012, 263258, 263324, 263333, 263446, 263450, 263452, 263476, 263506, 263702, 263706, 263708, 263717, 263732, 263754, 263762, 263768, 263817, 263832, 263841, 263880, 264476, 264504, 264732, 264760, 265244, 265364, 266300, 266396, 266412, 266540, 266774, 266804, 267014, 267044, 267292, 267316, 267532, 267556, 267796, 267812, 267824, 270389, 270428, 270876, 270900, 270918, 270922, 270924, 270932, 270936, 270948, 271878, 271892, 271938, 271952, 272908, 274460, 274484, 274950, 274964, 274980, 274992, 275476, 275972, 275984, 280604, 280852, 281112, 281612, 282652, 282776, 283660, 283908, 286748, 286804, 287256, 287312, 288320, 288780, 289288, 289796, 294972, 295004, 295020, 295059, 295061, 295062, 295190, 295194, 295196, 295252, 295443, 295445, 295446, 295449, 295450, 295452, 295468, 295476, 295480, 295500, 295508, 295512, 295524, 295528, 295555, 295569, 295570, 295686, 295690, 295692, 295698, 295700, 295704, 295748, 295760, 295958, 295962, 295964, 295988, 296024, 296069, 296084, 296100, 296198, 296202, 296204, 296210, 296212, 296216, 296272, 296451, 296453, 296454, 296457, 296458, 296460, 296466, 296468, 296472, 296484, 296496, 296520, 296528, 296544, 296577, 296592, 296608, 296640, 297222, 297236, 297478, 297492, 297520, 297990, 298004, 298032, 299030, 299034, 299036, 299052, 299060, 299064, 299156, 299172, 299270, 299274, 299276, 299526, 299538, 299540, 299556, 299568, 299664, 299680, 299778, 299780, 300044, 300052, 300056, 300068, 300080, 300292, 300296, 300548, 300560, 300576, 303125, 303129, 303132, 303156, 303180, 303188, 303192, 303204, 303622, 303626, 303628, 303636, 303640, 303652, 303664, 303684, 303688, 303696, 303712, 304131, 304133, 304134, 304148, 304208, 304642, 304644, 304656, 304704, 305668, 305696, 306180, 311324, 311380, 311572, 311817, 311832, 311888, 312080, 312332, 312512, 312580, 312840, 312896, 313364, 313604, 313616, 313872, 314372, 327733, 327772, 327827, 327833, 327834, 328036, 328211, 328217, 328218, 328241, 328280, 328451, 328457, 328458, 328544, 328726, 328963, 328965, 328966, 329219, 329234, 329296, 329756, 329990, 329994, 329996, 330250, 330264, 330288, 330758, 330772, 330896, 335893, 335956, 336464, 339974, 340482, 346136, 352336, 360469, 360473, 360476, 360500, 360593, 360716, 360969, 360977, 360984, 361008, 361224, 361477, 361492, 361601, 361616, 361732, 361985, 362000, 362516, 362544, 362756, 363024, 363040, 363524, 363536, 364556, 364580, 364704, 365088, 365572, 366080, 368645, 368657, 368660, 369168, 370692, 371200, 376841, 376856, 378112, 378896, 379136, 379904], [393273, 393302, 393365, 393369, 393372, 393385, 393491, 393493, 393494, 393750, 393754, 393756, 393784, 393798, 393810, 393812, 393880, 393896, 393990, 394002, 394004, 394032, 394268, 394501, 394516, 394544, 394764, 394772, 394776, 394800, 394832, 394848, 395786, 395800, 395920, 396312, 397340, 397368, 397844, 397872, 398084, 398112, 401436, 401478, 401492, 402452, 402512, 405516, 405524, 405528, 405552, 411792, 412176, 413716, 414224, 417812, 418820, 420864, 426003, 426005, 426006, 426009, 426010, 426012, 426040, 426068, 426117, 426129, 426132, 426180, 426246, 426258, 426260, 426502, 426506, 426508, 426514, 426516, 426520, 426536, 426544, 426564, 426576, 426592, 426640, 426656, 426688, 426754, 426756, 426768, 427013, 427017, 427020, 427028, 427032, 427056, 427088, 427104, 427268, 427280, 427524, 427528, 427536, 427552, 427584, 428290, 428304, 428546, 428560, 429072, 430092, 430100, 430104, 430120, 430128, 430340, 430596, 430608, 430624, 430848, 434182, 434186, 434188, 434196, 434200, 434224, 434244, 434256, 434272, 435204, 435216, 435264, 437248, 442373, 442388, 442497, 442512, 442896, 443396, 443904, 444432, 444928, 445440], [524700, 524995, 525250, 525720, 528533, 530820, 532681, 536709, 536740, 540732, 540867, 541251, 543328, 543904, 544820, 545030, 546976, 547076, 547200, 547872, 549001, 549057, 549472, 558736, 561300, 565952, 566912, 573468, 574032, 574474, 574978, 576064, 589913, 589977, 590025, 590218, 590417, 591363, 592140, 592320, 592480, 593025, 593958, 596128, 598209, 598848, 602117, 602241, 602304, 607490, 608265, 608352, 610307, 610400, 612384, 613376, 614465, 622620, 623760, 624144, 628740, 629760, 639000, 642048], [655509, 655513, 655516, 655764, 655970, 656134, 656148, 656272, 656944, 658112, 658441, 659477, 663692, 667744, 667908, 672304, 673312, 673921, 675845, 675860, 675888, 680096, 688156, 688276, 688646, 688660, 688720, 688784, 688832, 689176, 689680, 690752, 692244, 692304, 696332, 696452, 696512, 704518, 704532, 704656, 705026, 705040, 706048, 707072, 707584], [786492, 786581, 786585, 786588, 786604, 786634, 786716, 786965, 786996, 787075, 787089, 787138, 787206, 787220, 787266, 787280, 787593, 787608, 787722, 787736, 787971, 788016, 788097, 788112, 788128, 788748, 789152, 789664, 790580, 790676, 790692, 790790, 791600, 795172, 795232, 798756, 802844, 802953, 802968, 803092, 803408, 803600, 803976, 804876, 805124, 805896, 806016, 806932, 807056, 807172, 808192, 811013, 811017, 811020, 811584, 812544, 819228, 819288, 819334, 819348, 819718, 819732, 819792, 819842, 819856, 819904, 820234, 820248, 820368, 820738, 820752, 820864, 821764, 823302, 823316, 823428, 823440, 824336, 827404, 827464, 827908, 827968, 828928, 835596, 835604, 835608, 835664, 835728, 835776, 836112, 836160, 836616, 836736, 837120, 837636, 838144, 838656], [], [1048890, 1049251, 1049366, 1049394, 1049413, 1049428, 1051267, 1054048, 1056860, 1057364, 1058310, 1060899, 1060948, 1069318, 1071362, 1073760, 1075776, 1081628, 1082132, 1082636, 1083040, 1085573, 1085588, 1086724, 1089564, 1090068, 1090096, 1091076, 1116425, 1118369, 1126405], [1180434, 1192016, 1213072, 1213200, 1220632, 1245321, 1245336], [1310812, 1311254, 1311316, 1312262, 1312352, 1313802, 1314838, 1343516, 1343544, 1344005, 1344020, 1344048, 1344524, 1345028, 1345056, 1346064, 1347604, 1347632, 1348612, 1348640, 1359884, 1362432, 1376284, 1376801, 1376816, 1378328, 1378832, 1381380, 1394696], [1441818, 1442322, 1442384, 1443392, 1474569, 1474584, 1475088, 1475592, 1476096, 1478672, 1491456], [1589510, 1591488, 1597536, 1605780, 1640577, 1641600, 1646597, 1657088], [1704129, 1736848, 1745920, 1753216], [1867796, 1870848, 1884164, 1886208], [], [2167329, 2167330, 2168866, 2171201, 2171204, 2172996, 2173057, 2181144, 2181153, 2195985, 2195992, 2196500, 2196609, 2197521, 2197524], [2232852, 2232900, 2234392, 2236692, 2236706, 2237460, 2245138, 2246785, 2261266, 2261268, 2261380, 2261522, 2261524, 2261528, 2261538, 2261544, 2261572, 2262036, 2262040, 2262081, 2263057], [2363684, 2363688, 2363922, 2363924, 2363940, 2364436, 2364440, 2364452, 2368020, 2368024, 2368036, 2368066, 2368068, 2368072, 2368532, 2368578, 2375956, 2376216, 2376840, 2377748, 2377752, 2392338, 2392340, 2392344, 2392388, 2392593, 2392594, 2392596, 2392600, 2392612, 2392616, 2392644, 2392648, 2392705, 2392706, 2393106, 2393108, 2393112, 2393124, 2393160, 2393217, 2393220, 2394132], [], [2625858, 2625924, 2627716, 2630180, 2630785, 2638100, 2638210, 2638401, 2638402, 2638984, 2639912, 2640001, 2654740, 2654850, 2655256], [], [], [], [3150114, 3150148, 3154452, 3154466, 3154500, 3156040, 3164290, 3178772, 3178776, 3179028, 3179137, 3179652, 3211809, 3213336, 3213441, 3215393, 3215489, 3216388, 3217536, 3219476, 3219984, 3221505, 3227936, 3229704], [3277074, 3277330, 3281153, 3285016, 3286080, 3293698, 3309592, 3309697, 3309840, 3310096, 3310208, 3310600], [3408402, 3408404, 3408417, 3408452, 3408968, 3409944, 3411986, 3411988, 3412996, 3413024, 3424324, 3424832, 3426312, 3440660, 3440664, 3440680, 3441153, 3441156, 3441168, 3441184, 3441668, 3441672, 3441696, 3442704], [], [3670292, 3671074, 3672193, 3678273, 3686530, 3686658, 3686660, 3688512, 3688576, 3702804, 3702916, 3703936], [], [], [], [4194755, 4194876, 4194906, 4195116, 4195266, 4195866, 4198565, 4200966, 4204896, 4206666, 4206756, 4212997, 4213328, 4218908, 4221188, 4227606, 4227636, 4227846, 4228626, 4228656, 4231686, 4231716, 4231776, 4232736, 4235316, 4235526, 4236546, 4244048, 4262496, 4262915, 4286528], [4358166, 4358406, 4359216, 4362336, 4374548, 4410368, 4441088], [4456597, 4456988, 4457048, 4457228, 4457737, 4458008, 4458128, 4459028, 4464668, 4464728, 4468748, 4489237, 4489748, 4489808, 4489988, 4490048, 4490768, 4493828, 4494848, 4497428, 4497488, 4498448, 4522568, 4523137, 4532228, 4554757, 4555777, 4556288, 4562948], [4587548, 4587668, 4588568, 4590608, 4591628, 4620308, 4620368, 4620548, 4621328, 4621568, 4624388], [4719490, 4731040, 4739201, 4768272, 4784259, 4786720, 4800521, 4802561], [4849720, 4866192, 4872192, 4898832], [4980761, 4980881, 4981392, 5014032], [], [5242985, 5243030, 5243414, 5243538, 5243654, 5243744, 5244170, 5244576, 5245187, 5245520, 5247109, 5247137, 5251100, 5251160, 5255174, 5255264, 5258240, 5261888, 5263552, 5267468, 5269568, 5276180, 5276208, 5276420, 5277216, 5279749, 5280800, 5283860, 5283888, 5292292, 5292800, 5308577, 5335040], [5373978, 5408000], [5505052, 5505112, 5505556, 5505616, 5507600, 5537797, 5537812, 5538308, 5538320, 5539328, 5541892, 5542912, 5570565, 5570569, 5570572, 5572096, 5573120, 5573632], [5636120, 5636176, 5637128, 5668880, 5669888, 5672960], [5767299, 5785856, 5832833, 5832864, 5834753, 5851136, 5857280], [5898384, 5898498, 5914752, 5931024, 5947392], [6062096], [], [6296100, 6296130, 6296609, 6299940, 6299970, 6308225, 6308376, 6309908, 6324754, 6324756, 6324772, 6325266, 6357576, 6358145, 6359073, 6365314, 6367236, 6367296, 6373441, 6375425, 6375488, 6389796, 6390304, 6390785], [6422916, 6423576, 6424642, 6426664, 6438932, 6440976, 6455314, 6455316, 6455554, 6455556, 6456336, 6456352], [6554132, 6554136, 6554184, 6554648, 6554753, 6555668, 6557828, 6558212, 6558336, 6558728, 6561812, 6561816, 6561864, 6562832, 6563844, 6586385, 6586388, 6586628, 6586688, 6586884, 6586896, 6586944, 6587393, 6587408], [], [6816130, 6816386, 6819969, 6821920, 6824200, 6832152, 6832257, 6832512, 6832656, 6834177, 6849026, 6849040], [], [], [], [7340328, 7340353, 7340562, 7340564, 7340674, 7344161, 7344257, 7344260, 7345184, 7346178, 7348244, 7348248, 7348296, 7349250, 7350336, 7356676, 7356992, 7358528, 7372820, 7373060, 7373316, 7373328, 7373344, 7373856, 7405601, 7405697, 7406112, 7406720, 7407617, 7413764, 7415808, 7421960, 7424000], [7471122, 7471128, 7471362, 7472136, 7475264, 7487616, 7503888, 7504128, 7504896], [7602196, 7602200, 7602248, 7602692, 7602704, 7602752, 7603208, 7604240, 7606276, 7607296, 7634945, 7634948, 7634960, 7635456, 7635968], [], [7864449, 7864450, 7864578, 7866369, 7872544, 7880832, 7880960, 7882752, 7897104], [], [], []]
lemma arcs24_0_ok : buckets24_0.flatten = arcs24_0 ∧ arcScan ms24_0 buckets24_0 23 6 8388607 0 [] := by decide +kernel
#print axioms arcs24_0_ok
end Rook

end

section
-- ArcTest241


namespace Rook
open Check24
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
lemma ms24_1_ok : ∀ t ∈ ms24_1, ∃ a ∈ model24_1, mask a = t := by decide +kernel
def buckets24_1 : List (List ℕ) := [[825, 853, 867, 921, 931, 937, 938, 963, 1331, 1363, 1369, 1370, 1379, 1429, 1433, 1436, 1481, 1589, 1635, 1689, 2362, 2393, 2451, 2501, 3161, 4549, 5653, 5684, 6596, 8499, 8531, 8537, 8538, 8547, 8806, 9030, 9058, 9299, 9491, 9539, 9553, 9554, 10569, 10914, 11457, 12371, 12390, 12441, 12485, 12611, 12613, 12614, 12642, 12838, 13062, 13090, 13393, 13573, 13633, 14602, 16723, 16725, 16726, 16745, 16787, 16809, 16835, 16841, 16842, 17193, 17201, 17219, 17233, 17249, 17461, 17491, 17609, 17683, 17685, 17686, 17713, 17731, 17737, 17738, 17745, 17746, 17761, 17801, 17809, 17825, 17857, 17864, 17969, 17987, 18001, 18017, 18540, 18579, 18707, 18757, 18761, 18764, 18769, 18792, 18819, 18833, 18834, 18881, 19025, 19475, 19529, 19537, 19601, 19649, 20563, 20565, 20566, 20803, 20805, 20806, 20873, 20904, 20929, 21251, 21525, 21556, 21585, 21765, 21769, 21772, 21825, 21856, 22033, 22064, 22790, 22794, 22796, 22852, 22976, 23564, 23632, 24659, 24677, 24723, 24771, 24777, 24778, 24851, 24881, 24899, 24901, 24902, 24905, 24906, 24908, 24913, 24914, 24929, 25354, 25392, 25410, 25424, 25440, 25619, 25667, 25681, 25682, 25745, 25793, 25859, 25861, 25862, 25873, 25874, 25921, 25922, 25936, 26178, 26192, 26697, 26755, 26817, 26883, 26889, 26890, 26945, 26952, 26976, 27146, 27232, 27651, 27713, 27777, 27840, 33113, 33219, 33729, 34122, 34136, 35153, 35397, 36949, 37013, 37061, 37187, 37313, 37761, 37916, 40016, 41049, 41059, 41123, 41155, 41157, 41158, 41241, 41283, 41289, 41290, 41297, 41304, 42306, 42320, 42688, 43267, 43329, 43616, 49237, 49257, 49347, 49475, 49481, 49482, 49489, 49539, 49553, 49601, 49602, 49705, 49761, 49929, 49985, 50250, 50442, 50498, 50504, 50512, 50576, 50624, 50784, 51269, 51281, 51459, 51473, 51521, 51536, 51777, 51808, 52230, 52272, 52304, 52320, 65955, 65993, 66339, 66401, 67009, 67153, 68121, 68753, 73875, 74053, 77893, 78017, 82249, 82273, 82963, 83025, 83203, 83265, 84233, 85009, 87105, 90131, 90193, 90371, 90433, 92417, 98389, 98393, 98396, 98467, 98633, 98691, 98753, 98913, 99081, 99137, 99776, 102469, 102593, 105476, 106565, 106577, 106627, 106641, 106689, 106755, 106817, 107328, 108801, 114737, 114761, 114769, 114785, 114947, 114953, 114954, 115009, 115016, 115792, 115970, 116032, 116753, 116784, 116993, 117776], [131411, 131529, 132425, 132433, 133317, 133395, 133449, 133457, 133521, 133569, 133674, 134217, 134225, 135253, 139468, 139594, 139602, 140624, 141578, 141640, 145672, 145728, 147779, 147905, 148290, 148577, 148801, 149088, 149573, 149697, 149763, 149825, 149889, 149952, 150112, 150533, 150593, 150624, 151621, 151873, 153668, 153920, 155718, 155970, 156992, 157792, 157856, 157888, 157954, 158016, 158784, 165969, 166992, 168017, 170064, 172106, 173136, 175168, 180291, 180417, 181824, 182275, 182337, 182848, 183360, 196659, 196693, 196809, 196937, 197001, 197057, 197064, 197386, 197653, 197713, 197953, 198224, 198801, 198921, 199041, 199216, 199685, 199697, 200773, 202764, 208964, 213089, 213251, 213313, 214081, 214273, 214336, 215297, 216065, 217153, 217184, 221442, 221504, 223488, 229449, 229457, 229521, 229569, 230480, 230976, 231441, 232464, 233481, 233537, 236032, 237648, 237712, 237760, 245763, 245825, 246848, 247809, 248832], [262457, 262483, 262547, 262553, 262554, 262569, 262595, 262597, 262598, 262961, 263043, 263057, 263073, 263450, 263506, 263564, 263576, 264579, 264641, 264835, 266629, 270531, 270659, 270689, 271682, 274691, 278853, 278865, 278921, 278929, 278977, 279313, 279820, 279888, 279944, 279952, 280000, 280769, 280841, 280897, 280961, 281024, 281792, 282769, 282885, 283009, 283908, 285056, 286857, 286913, 286985, 287041, 287936, 288064, 295110, 295362, 301314, 303298, 303370, 303426, 303776, 311632, 311696, 311744, 313664, 327781, 327827, 327833, 327834, 328005, 328033, 328067, 328073, 328074, 328097, 328129, 328241, 328451, 328481, 328966, 329152, 329993, 330113, 330144, 336003, 336065, 336131, 336193, 336642, 339971, 340097, 344145, 344329, 344385, 345168, 345408, 346121, 346369, 346376, 351232, 352321, 352513, 352576, 360714, 360834, 360896, 363040, 364550, 364704, 368770, 368832, 368898, 368960, 369408, 376912, 377096, 377152, 379136], [393299, 393385, 393413, 393491, 393539, 393553, 393554, 393609, 393617, 393665, 394128, 394576, 394800, 395457, 395523, 395529, 395530, 395585, 395649, 395712, 395936, 396384, 401674, 401730, 402752, 409669, 409793, 409921, 409985, 410048, 410944, 411713, 411777, 411840, 411905, 411968, 412032, 412736, 413701, 413953, 416000, 417984, 418112, 418880, 419072, 434186, 434242, 434368, 442560, 444480, 444928], [524633, 524650, 525465, 525593, 525961, 526680, 528540, 532569, 540867, 540873, 540874, 540949, 540995, 541001, 541002, 541009, 541032, 541449, 541480, 541505, 541536, 541833, 541841, 541955, 541961, 541962, 541969, 542000, 542217, 542982, 542986, 542988, 543048, 543056, 543754, 543888, 545030, 545034, 545036, 545090, 546056, 548931, 548937, 548938, 548945, 549472, 549891, 549905, 550922, 550984, 551432, 551488, 551938, 557385, 562440, 565321, 573513, 573544, 573633, 573705, 573761, 573768, 574624, 574728, 575808, 589913, 589977, 590025, 590153, 590601, 590657, 590688, 590993, 591107, 592140, 593040, 598097, 602118, 606281, 606289, 606467, 606473, 606474, 606529, 606536, 606560, 607235, 607249, 607489, 607490, 608520, 609296, 610314, 614403, 614417, 614465, 614480, 622665, 622785, 622857, 622913, 622920, 626700, 626880, 630789, 630849, 638985, 639041, 639048, 639072, 639233, 639240, 639296, 640256, 641280, 642048], [655466, 655509, 655561, 655683, 655689, 655690, 655697, 656040, 656649, 656657, 657674, 657736, 657744, 657932, 658112, 663626, 663650, 665610, 665672, 667660, 667728, 671811, 671937, 672003, 672065, 672066, 672352, 672576, 673025, 673312, 673798, 673984, 674050, 674112, 674368, 676160, 676608, 679942, 680002, 680032, 681986, 682048, 683008, 688201, 688321, 696392, 698432, 699392, 704577, 704641, 704704, 706624, 707584], [786585, 786604, 786627, 786713, 786744, 786755, 786769, 787205, 787608, 787722, 787736, 787760, 788128, 788746, 789514, 790790, 794691, 802897, 802953, 802961, 803009, 803077, 803081, 803084, 803089, 803137, 803152, 803585, 803976, 803984, 804104, 804112, 805056, 805128, 805184, 805896, 806016, 807056, 807172, 807952, 808192, 811017, 811073, 812544, 821568, 823428, 827488, 835596, 835776, 835848, 835904, 837696, 837888], [], [1048883, 1048917, 1048937, 1049141, 1049173, 1049189, 1049251, 1049257, 1049258, 1049365, 1049379, 1049385, 1049386, 1049393, 1049413, 1049425, 1049428, 1049441, 1049654, 1049878, 1049906, 1050150, 1050164, 1051180, 1051281, 1051812, 1052726, 1052757, 1052821, 1052844, 1052869, 1052970, 1052997, 1053205, 1053222, 1053236, 1053329, 1053443, 1053445, 1053446, 1053474, 1053748, 1053964, 1054048, 1054228, 1054244, 1054256, 1054988, 1055376, 1055756, 1056819, 1056869, 1057318, 1057380, 1058310, 1058384, 1060883, 1060902, 1060914, 1060933, 1060945, 1060964, 1061382, 1061410, 1061412, 1061424, 1061968, 1062404, 1062416, 1065061, 1065285, 1065313, 1065569, 1065731, 1065761, 1065793, 1065824, 1066246, 1066336, 1066592, 1067269, 1068068, 1068192, 1069125, 1069156, 1069249, 1069315, 1069317, 1069318, 1069377, 1069380, 1069408, 1069571, 1069825, 1069826, 1069856, 1070116, 1070176, 1070340, 1070368, 1070400, 1070624, 1071364, 1072132, 1073189, 1073221, 1073249, 1073252, 1073760, 1074182, 1074690, 1074752, 1075744, 1085482, 1085524, 1085588, 1085636, 1085706, 1086112, 1088004, 1089612, 1090060, 1090116, 1090144, 1092128, 1098336, 1098560, 1100320, 1114165, 1114673, 1114889, 1114913, 1118345, 1126405, 1130785, 1147656, 1150988, 1151136, 1151520], [1179845, 1181280, 1181829, 1182368, 1183813, 1184065, 1186308, 1192004, 1192032, 1213120, 1219072, 1245345, 1249285, 1249824, 1257476, 1282560], [1310892, 1311494, 1311536, 1313064, 1313440, 1314980, 1315078, 1327428, 1331460, 1333376, 1333504, 1376524, 1376816, 1377056, 1380388, 1380512], [1441988, 1442310, 1442464, 1442562, 1444000, 1444384, 1444480, 1448192, 1450080, 1454112], [1573420, 1575436, 1589825, 1589856, 1590816, 1593350, 1594880, 1605736, 1609740, 1622112, 1624068, 1638421, 1638452, 1638921, 1642508, 1644032, 1659904, 1671180, 1675268, 1675272, 1687584], [1704544, 1705504, 1706500, 1708548, 1740864], [1835052, 1835556, 1839110, 1853952, 1855492], [], [2167330, 2167873, 2171201, 2171204, 2173057, 2179361, 2179393, 2179400, 2180113, 2180114, 2180161, 2181137, 2195777, 2195784, 2195841, 2195842, 2196001, 2196033, 2196500, 2197521], [2232641, 2232852, 2234436, 2236690, 2236738, 2236744, 2238498, 2238536, 2244929, 2244930, 2244993, 2245186, 2245665, 2245697, 2246721, 2246724, 2246785, 2262088, 2263057, 2263105], [2363777, 2363780, 2364452, 2367777, 2367809, 2367810, 2368130, 2368578, 2375953, 2376001, 2376004, 2376065, 2376072, 2376209, 2376840, 2377793, 2377857, 2392344, 2392386, 2392450], [], [2625858, 2626584, 2630180, 2630673, 2631752, 2638097, 2638100, 2638120, 2638145, 2638146, 2638152, 2638376, 2638401, 2638865, 2638977, 2638984, 2639944, 2640002, 2654529, 2654536], [], [], [], [3150114, 3150120, 3150145, 3150148, 3150353, 3150356, 3150370, 3150372, 3150465, 3150868, 3150884, 3152004, 3154466, 3154468, 3154500, 3154962, 3162401, 3162433, 3162436, 3162657, 3162689, 3163172, 3164196, 3164289, 3178824, 3179048, 3179076, 3211553, 3211793, 3211809, 3212308, 3215396, 3215489, 3215496, 3215873, 3215904, 3216388, 3219473, 3219984, 3227681, 3227905, 3227936, 3244052, 3244296, 3244552, 3244576], [3277121, 3277346, 3277380, 3278977, 3278980, 3280961, 3280964, 3281153, 3281216, 3281412, 3281440, 3282948, 3285026, 3285060, 3286020, 3286080, 3287072, 3310144, 3310208], [3408146, 3408168, 3408196, 3408420, 3408514, 3409960, 3411986, 3412004, 3412100, 3412226, 3412228, 3412256, 3414144, 3416578, 3416608, 3424324, 3424516, 3424576, 3426432], [], [3670564, 3670568, 3670593, 3671074, 3674132, 3674628, 3675144, 3675152, 3686436, 3686465, 3686913, 3686944, 3686976, 3687426, 3687456, 3688452, 3702824, 3702856, 3704836], [], [], [], [4194665, 4194755, 4194876, 4195266, 4195745, 4197395, 4200966, 4202586, 4202826, 4204896, 4206756, 4211017, 4211137, 4211857, 4211977, 4212097, 4212817, 4212997, 4213057, 4213328, 4213777, 4214977, 4215817, 4219148, 4219208, 4220048, 4221248, 4227395, 4231235, 4232736, 4235586, 4236546, 4243477, 4243537, 4243777, 4244288, 4276297, 4279297, 4292705, 4293216, 4300806, 4309057], [4325706, 4328496, 4342208, 4344128, 4347908, 4347968, 4410368, 4440128, 4441088], [4456837, 4456897, 4458128, 4458817, 4460677, 4497728, 4522177, 4530368, 4563008], [4587968, 4588808, 4589888, 4620368], [4719400, 4730890, 4735121, 4735241, 4735752, 4768001, 4784259, 4800521, 4810752, 4833281], [4849930, 4851970, 4868352], [4980761, 4980881, 4981001], [], [5242933, 5242985, 5243027, 5243029, 5243030, 5243045, 5243177, 5243209, 5243233, 5243240, 5243436, 5243444, 5243654, 5243658, 5243660, 5243688, 5243744, 5244170, 5244426, 5244464, 5244560, 5244576, 5245189, 5245476, 5245488, 5246000, 5247020, 5247109, 5247140, 5247169, 5247494, 5247524, 5247648, 5248544, 5249540, 5252114, 5255174, 5255178, 5255180, 5255204, 5255264, 5258240, 5259457, 5259525, 5259585, 5260096, 5261317, 5261569, 5261572, 5263365, 5263425, 5263489, 5263552, 5264896, 5265412, 5265920, 5266432, 5270528, 5276256, 5276480, 5279750, 5279840, 5280260, 5280288, 5283846, 5283888, 5283920, 5283936, 5292352, 5292608, 5292800, 5308453, 5308577, 5341728, 5349380], [5377056, 5378144, 5380100, 5410880, 5439648], [5505292, 5505680, 5505796, 5509252, 5570572], [5636228, 5636288, 5636416, 5638400, 5640196, 5642240], [5767720, 5771274, 5786112, 5788160, 5832713, 5833224, 5833248, 5849089, 5865504, 5881856], [5935104], [6031872], [], [6296100, 6299970, 6299976, 6300690, 6308161, 6308168, 6308225, 6308881, 6308993, 6309905, 6309953, 6324545, 6324546, 6358145, 6359076, 6365314, 6373441, 6373448, 6374401, 6375425, 6389793, 6389825, 6390304, 6390336, 6390786], [6422850, 6422856, 6424594, 6426664, 6428676, 6428736, 6439232, 6439296, 6440964, 6441024, 6455362, 6456336], [6553921, 6553985, 6553988, 6554648, 6555713, 6557825, 6557828, 6562056, 6562112, 6562944, 6586688, 6586884], [], [6816040, 6816296, 6820480, 6823960, 6825986, 6832145, 6832257, 6832385, 6832392, 6832648, 6834192, 6848769], [], [], [], [7340321, 7340328, 7340353, 7340360, 7340564, 7340580, 7340584, 7340674, 7341074, 7342097, 7342116, 7344164, 7344168, 7344193, 7344257, 7344260, 7344642, 7344644, 7344672, 7344768, 7345160, 7345184, 7346180, 7348242, 7348260, 7348296, 7349250, 7349264, 7350304, 7356481, 7356545, 7356673, 7356676, 7356736, 7356992, 7357568, 7358465, 7358468, 7372820, 7373058, 7373120, 7373316, 7373344, 7373376, 7405601, 7405604, 7405697, 7406088, 7406112, 7406720, 7413764, 7421953, 7422976, 7438340, 7438368, 7438848], [7471236, 7471362, 7471424, 7472160, 7473156, 7473184, 7475204, 7475232, 7475264, 7477248, 7503874, 7503936], [7602308, 7602436, 7602440, 7602496, 7602692, 7602704, 7602816, 7606276, 7606400, 7608320, 7610376, 7610432], [], [7864337, 7864360, 7864840, 7864864, 7866384, 7868418, 7868424, 7868928, 7880705, 7881216, 7882752, 7897120], [], [], []]
lemma arcs24_1_ok : buckets24_1.flatten = arcs24_1 ∧ arcScan ms24_1 buckets24_1 23 6 8388607 0 [] := by decide +kernel
#print axioms arcs24_1_ok
end Rook

end

section
-- ArcTest242


namespace Rook
open Check24
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
lemma ms24_2_ok : ∀ t ∈ ms24_2, ∃ a ∈ model24_2, mask a = t := by decide +kernel
def buckets24_2 : List (List ℕ) := [[427, 469, 795, 1205, 1251, 1309, 1331, 1581, 2229, 2278, 2467, 2473, 3125, 3221, 3237, 3249, 3252, 4267, 4403, 4515, 4529, 4747, 4777, 5286, 5426, 6189, 6195, 6246, 6297, 6307, 6309, 6310, 6313, 6321, 6435, 6531, 6533, 6534, 6561, 6562, 6824, 7332, 7344, 7520, 9001, 10294, 10403, 10537, 10657, 10928, 11048, 11472, 11525, 12331, 12389, 12451, 12705, 12720, 12811, 12841, 12931, 12961, 13089, 13896, 16669, 16683, 16809, 16841, 16865, 17061, 17201, 17577, 17689, 17699, 17705, 17713, 17969, 18461, 18477, 18485, 18597, 18601, 18701, 18723, 18729, 18821, 18825, 18849, 18856, 18888, 18912, 19108, 19206, 19505, 19617, 19745, 20016, 20523, 20525, 20526, 20555, 20579, 20645, 20649, 20771, 20785, 20817, 20833, 20869, 20897, 21153, 21251, 21281, 21344, 21672, 21794, 21808, 24619, 24801, 24873, 24993, 25125, 25249, 25312, 25349, 25377, 25392, 25865, 25880, 26115, 32939, 32997, 33177, 33193, 33201, 33419, 33449, 33577, 33837, 33843, 33945, 33955, 33957, 33958, 33961, 33969, 33993, 34001, 34017, 34061, 34073, 34089, 34097, 34345, 34861, 34867, 35085, 35113, 35624, 35877, 35889, 36101, 36129, 36907, 37003, 37027, 37033, 37034, 37281, 38050, 38056, 38947, 38953, 39201, 40032, 40224, 41513, 41633, 42505, 43045, 43049, 43560, 44037, 45097, 45217, 49195, 49197, 49198, 49317, 49321, 49353, 49377, 49421, 49433, 49449, 49457, 49541, 49545, 49569, 49576, 49825, 49888, 49953, 50201, 50211, 50217, 50225, 50313, 50337, 50344, 50441, 50449, 50456, 50465, 50472, 50480, 50691, 50721, 51213, 51225, 51235, 51237, 51238, 51241, 51244, 51249, 51461, 51465, 51468, 51489, 51496, 52000, 52241, 52257, 52272, 52481, 52512, 52768, 53259, 53283, 53289, 53290, 53321, 53345, 53385, 53409, 53416, 53537, 53633, 53664, 54306, 54312, 54408, 54432, 54560, 57381, 57385, 57505, 57889, 57985, 58016, 58377, 58392, 58497, 58881, 66589, 66837, 69734, 69797, 71718, 71844, 72836, 81965, 84012, 86053, 90373, 90884, 98347, 98349, 98350, 98469, 98473, 98532, 98609, 98693, 98721, 98984, 99341, 99353, 99461, 99465, 99528, 99589, 99601, 100390, 100396, 101636, 102435, 102561, 104482, 108568, 110721, 114701, 114725, 114729, 114732, 114949, 114977, 115488, 115721, 115969, 116748, 116772, 116776, 116996, 117024, 118016, 118817, 118880, 122885, 122889], [131753, 133808, 135721, 135939, 141984, 143912, 147555, 147625, 147785, 147849, 148101, 148129, 148227, 148304, 148641, 149025, 149040, 149637, 149665, 149889, 150064, 150148, 150176, 151565, 151587, 151593, 151811, 152067, 152097, 152321, 152322, 152624, 152848, 153120, 156166, 156256, 156320, 163917, 164003, 164009, 164233, 164248, 164393, 164483, 164489, 164513, 164520, 164617, 164961, 164997, 165025, 165040, 165409, 165472, 167971, 167977, 170017, 170241, 172584, 172704, 174624, 176168, 180237, 180259, 180265, 180297, 180321, 180357, 180361, 180385, 180392, 180489, 180504, 180609, 180616, 180739, 180769, 180832, 180865, 180896, 180993, 181281, 181296, 181377, 181408, 181505, 181520, 181761, 181792, 182277, 182305, 182320, 182352, 182368, 182529, 182816, 183040, 184323, 184329, 184353, 184354, 184360, 184577, 185376, 185600, 188456, 188576, 188960, 189056, 189568, 189952, 196777, 197288, 197765, 197968, 200739, 202800, 205318, 207232, 208902, 209410, 213005, 213033, 214273, 217093, 217121, 217632, 218624, 221256, 221700, 221952], [262625, 265440, 268358, 268388, 271952, 278581, 278603, 278753, 278795, 278825, 278857, 278881, 278945, 278977, 279008, 279301, 279848, 280613, 280617, 280737, 280800, 281760, 282698, 282886, 282976, 283040, 283456, 286817, 287009, 287312, 287489, 288272, 294939, 295013, 295089, 295121, 295137, 295209, 295329, 295689, 296112, 296144, 296160, 296232, 296520, 296997, 297001, 297060, 298020, 298080, 299424, 301096, 301128, 301152, 305185, 306688, 311307, 311321, 311333, 311337, 311345, 311369, 311377, 311393, 311457, 311489, 311520, 311557, 311561, 311585, 311592, 311681, 311712, 311937, 312000, 312065, 312344, 312360, 312368, 312480, 312584, 312608, 313347, 313349, 313350, 313353, 313377, 313380, 313384, 313416, 313440, 314400, 314880, 315402, 315432, 315464, 315488, 315552, 315680, 315776, 319521, 319536, 320001, 320528, 321024, 327733, 328097, 328160, 328966, 329240, 331846, 331876, 333830, 333860, 333984, 340048, 344101, 344105, 344325, 344353, 344416, 344836, 346148, 346152, 348196, 348256, 352513, 353024], [393302, 393545, 393603, 393993, 394056, 394416, 394832, 395425, 403008, 403552, 406272, 409641, 409667, 409673, 409697, 409761, 409859, 409865, 409921, 409928, 409985, 410117, 410192, 410241, 410369, 410432, 410672, 410784, 411152, 411653, 411681, 411744, 411777, 411808, 412164, 412288, 413702, 413720, 413736, 413744, 413954, 414464, 417888, 418368, 418560, 419072, 419328], [524713, 524714, 524977, 525465, 525641, 525906, 526505, 527012, 529185, 530473, 530476, 535170, 536602, 537345, 541025, 541089, 542818, 542881, 542884, 543873, 544817, 545057, 545058, 546050, 549249, 557209, 557225, 557226, 557233, 557353, 557449, 557473, 557480, 557729, 557857, 558105, 558153, 558161, 558217, 558225, 558232, 558345, 558348, 559145, 559148, 559180, 559204, 561193, 561194, 561441, 563209, 563233, 563234, 563240, 565889, 567305, 569353, 573489, 573521, 573537, 573601, 573604, 573729, 573825, 573828, 573856, 574481, 574593, 574721, 575521, 575522, 575524, 575584, 576513, 577569, 577570, 577793, 577824, 578562, 578816, 581761, 622617, 622668, 622729, 622977, 622980, 624652, 628738, 639233, 639236, 641028, 643073], [666116, 673025, 673825, 688169, 688178, 688393, 688673, 688897, 689409, 689665, 690209, 690720, 698372, 698880, 704545, 704546, 704560, 704769, 705537, 705552, 705792, 706561, 706564, 706592, 712708, 720924, 721666, 737537, 739332], [802913, 802977, 806948, 811073, 819241, 819273, 819297, 819300, 819361, 819841, 820296, 820354, 820800, 823306, 823336, 827905, 835617, 835620, 835649, 835680, 835713, 835744, 836610, 836736, 839682, 839712, 843777, 852042, 872452], [917545, 919044, 933921, 942082], [1048747, 1048779, 1048789, 1048803, 1048859, 1048971, 1048985, 1049033, 1049041, 1049265, 1049286, 1049363, 1049826, 1050194, 1050653, 1050675, 1050710, 1052208, 1052750, 1052842, 1054770, 1054790, 1054796, 1054802, 1054818, 1055490, 1056811, 1056931, 1056993, 1057411, 1057441, 1057456, 1057488, 1057504, 1057814, 1058000, 1058072, 1058310, 1058322, 1058384, 1058838, 1058851, 1058857, 1058866, 1058900, 1059081, 1059334, 1059346, 1059376, 1059860, 1059920, 1060356, 1060368, 1060890, 1060906, 1060914, 1061026, 1061040, 1061264, 1061472, 1061506, 1061536, 1065059, 1065185, 1065297, 1065409, 1067029, 1067043, 1067057, 1067106, 1067267, 1068080, 1069154, 1069392, 1073187, 1073249, 1073313, 1073345, 1073376, 1073537, 1074448, 1081371, 1081387, 1081395, 1081421, 1081625, 1082418, 1082648, 1082976, 1085482, 1089577, 1090081, 1090584, 1093672, 1097763, 1097777, 1097809, 1097825, 1098001, 1098786, 1098800, 1099024, 1101858, 1101920, 1105925, 1105953, 1105968, 1106960, 1114141, 1114155, 1114190, 1114281, 1115164, 1115336, 1115472, 1115654, 1116188, 1117204, 1118278, 1118306, 1118880, 1120262, 1120290, 1120304, 1122315, 1122388, 1122689, 1122822, 1123088, 1124358, 1124372, 1124376, 1126406, 1126468, 1126480, 1126914, 1127040, 1133824, 1134688, 1138693, 1138945, 1146891, 1146893, 1146894, 1146905, 1146915, 1146921, 1146922, 1146929, 1146956, 1147153, 1147910, 1147916, 1147928, 1147976, 1147984, 1148176, 1148418, 1151010, 1151072, 1155077, 1155081, 1155096, 1163269, 1163297, 1163360, 1163521, 1164544, 1167392, 1167424, 1171457, 1171460], [1180242, 1180291, 1181264, 1188482, 1189440, 1192450, 1196099, 1198160, 1205376, 1212489, 1212931, 1213520, 1214016, 1222144, 1224712, 1228803, 1228865, 1228880, 1229840, 1232898, 1238016, 1245321, 1246288, 1246736, 1249794, 1251344, 1253448, 1253890, 1254016, 1257474, 1257984, 1269824], [1310806, 1311440, 1312838, 1319504, 1321056, 1327328, 1327552, 1329158, 1329218, 1329248, 1335344, 1335376, 1335392, 1343514, 1351728, 1359878, 1359920, 1359952, 1359968, 1368080, 1368096, 1376326, 1376330, 1376340, 1376480, 1376704, 1378310, 1378344, 1384528, 1384976, 1385216, 1386498, 1392736, 1392960, 1394692, 1394720, 1400896, 1401088], [1441874, 1442384, 1442448, 1450560, 1452096, 1452544, 1458242, 1458256, 1460288, 1466370, 1466432], [1573041, 1573970, 1574036, 1575010, 1577010, 1579042, 1581140, 1581441, 1583172, 1585170, 1605681, 1605682, 1605713, 1605729, 1606674, 1606736, 1609762, 1638484, 1638785, 1644546, 1644548, 1671185, 1671236, 1671248, 1671425, 1675266], [1736722, 1737744], [1867844, 1867872, 1900610, 1900612], [1974274], [2132233, 2132236, 2132257, 2133009, 2133025, 2133028, 2134153, 2134154, 2134177, 2134178, 2134305, 2135074, 2138273, 2138633, 2138657, 2139145, 2146441, 2146465, 2146468, 2146497, 2146569, 2146572, 2146577, 2146593, 2146849, 2147337, 2147345, 2147361, 2147362, 2164900, 2165026, 2165780, 2166945, 2166948, 2167874, 2171156, 2171402, 2179361, 2179620, 2180105], [2230420, 2230433, 2232594, 2232841, 2232865, 2236578, 2236996, 2244745, 2244769, 2244873, 2244929, 2245153, 2245186, 2245665], [2361505, 2361538, 2362404, 2363716, 2367777, 2368530, 2375841, 2375873, 2375945, 2375946, 2375969, 2376001, 2376209], [], [2656800, 2657344, 2658592, 2659336, 2662544, 2670752, 2670880, 2671632, 2689160, 2703680], [2755104, 2760968, 2769936], [2892352, 2900128], [], [3148041, 3148306, 3148820, 3149962, 3149986, 3150098, 3150402, 3154081, 3154082, 3154113, 3154185, 3154450, 3154465, 3154500, 3154962, 3154964, 3162273, 3162305, 3162385, 3162433, 3163170, 3178761, 3178769, 3179041, 3179532, 3179538, 3179554, 3182602, 3182626, 3186697, 3186721, 3187201, 3187232, 3187716, 3187720, 3187728, 3194897, 3194913, 3194914, 3194945, 3195137, 3195152, 3195906, 3195920, 3195936, 3211401, 3211425, 3211460, 3211537, 3212300, 3212308, 3212354, 3213324, 3213332, 3213346, 3213570, 3214340, 3214352, 3215394, 3215426, 3215428, 3215492, 3215520, 3215874, 3215904, 3219465, 3219466, 3219476, 3219524, 3219585, 3219648, 3219713, 3219728, 3219970, 3219972, 3219984, 3227681, 3227905, 3227968], [3276937, 3277330, 3277378, 3279376, 3280914, 3281410, 3285122, 3285506, 3285568, 3286080, 3293249, 3293250, 3293313, 3294224], [3408066, 3408138, 3408452, 3409986, 3409988, 3410436, 3416082, 3416592, 3416640, 3424276, 3424322, 3424416, 3424448, 3424514, 3424576], [], [3673152, 3678352, 3703824, 3703872, 3706912, 3707136, 3710992, 3735872, 3739664], [3802128], [3932320, 3940416], [], [4194507, 4194785, 4195497, 4196397, 4197665, 4198565, 4199600, 4200485, 4200530, 4201520, 4205316, 4207746, 4210857, 4211105, 4212777, 4212995, 4213025, 4214945, 4215425, 4219296, 4227117, 4228137, 4228385, 4228400, 4228617, 4231265, 4236808, 4243467, 4243497, 4243745, 4243760, 4244225, 4247555, 4247585, 4251688, 4260005, 4261940, 4270086, 4292645, 4293635, 4309025, 4317696], [4341928, 4344576, 4358728, 4363296, 4374568, 4375296, 4378626, 4378656, 4391556, 4409376], [4456897, 4473217, 4474889, 4489289, 4489477, 4490264, 4505609, 4505624, 4505857], [4593668, 4604288], [4718761, 4718772, 4718945, 4719009, 4719753, 4719768, 4720681, 4720684, 4723730, 4724769, 4724772, 4726272, 4727556, 4728904, 4729348, 4735137, 4735265, 4735361, 4735392, 4737057, 4739105, 4739120, 4743552, 4751386, 4751401, 4751404, 4751433, 4751457, 4751649, 4752129, 4752393, 4752402, 4752408, 4752641, 4752897, 4755489, 4756482, 4767777, 4767792, 4768001, 4768032, 4771841, 4771842, 4771872, 4784772, 4816976, 4833281], [4852228, 4866306, 4868128, 4882444, 4882472, 4883200, 4883712, 4883968, 4898818, 4898848, 4899072, 4915716, 4917252, 4933632], [4980809, 4997249, 5013513, 5013569, 5013576, 5014536, 5025792, 5029889, 5033984, 5038080, 5046401, 5062657], [], [5242910, 5242955, 5243728, 5244178, 5247058, 5255174, 5255264, 5255744, 5259523, 5263408, 5309968, 5316614, 5317124, 5324833], [5394434, 5439554, 5441024], [5529856, 5570580, 5570640, 5578816, 5595136], [5636168], [5767250, 5767265, 5767489, 5768210, 5768450, 5771282, 5771312, 5779458, 5779460, 5832724, 5832770, 5832784], [5963778], [6037568, 6094852, 6094912], [], [6293793, 6294028, 6294561, 6295713, 6295716, 6296594, 6307977, 6308001, 6308129, 6324513, 6324745, 6325257, 6325266, 6325281, 6328353, 6328385, 6329346, 6329376, 6332452, 6332936, 6333448, 6340617, 6340618, 6340641, 6340865, 6340880, 6340896, 6341121, 6357153, 6357156, 6359060, 6359076, 6360080, 6365376, 6365700, 6373409], [6423052, 6424896, 6425092, 6427680, 6439048, 6439072, 6439170], [6553793, 6553921, 6555657, 6557840, 6569993, 6570113, 6570241], [], [6820880, 6824512, 6832288, 6832416, 6848800, 6849088, 6849544, 6849552, 6852640, 6853632, 6856712, 6857216, 6864912, 6864928, 6865152, 6881808], [6948896, 6949376, 6963232, 6963456], [7078920, 7086144, 7094400], [], [7340306, 7340353, 7341074, 7344146, 7344194, 7344704, 7348234, 7348740, 7348800, 7349250, 7349256, 7356449, 7356673, 7356674, 7356688, 7405588, 7405601, 7405634, 7406084, 7406096, 7406594, 7406608, 7413762, 7413764, 7413824, 7414272, 7421953, 7421984], [7471170, 7471680, 7475202, 7475712, 7487490], [7602196, 7602496, 7610432, 7610624, 7618576, 7618816], [], [7864640, 7865360, 7868432, 7868448, 7872576, 7872768, 7929872, 7929920], [7996416], [8126528, 8134656], []]
lemma arcs24_2_ok : buckets24_2.flatten = arcs24_2 ∧ arcScan ms24_2 buckets24_2 23 6 8388607 0 [] := by decide +kernel
#print axioms arcs24_2_ok
end Rook

end

section
-- ArcTest243


namespace Rook
open Check24
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
lemma ms24_3_ok : ∀ t ∈ ms24_3, ∃ a ∈ model24_3, mask a = t := by decide +kernel
def buckets24_3 : List (List ℕ) := [[427, 461, 669, 718, 795, 813, 1181, 1565, 2251, 2253, 2254, 2443, 2474, 2505, 2758, 3666, 4403, 4638, 5149, 5273, 5395, 5426, 5654, 5660, 6171, 6222, 6283, 6297, 6346, 6531, 7250, 7320, 7362, 7368, 7376, 7686, 7698, 8493, 8525, 8549, 8589, 8611, 8617, 8873, 9001, 10317, 10342, 10381, 10569, 10627, 10633, 10658, 10664, 10834, 10883, 10928, 11011, 11104, 11856, 12374, 12579, 12594, 12675, 12952, 13074, 13104, 13573, 13616, 13648, 13664, 13872, 16949, 17166, 18478, 18881, 18888, 19077, 19168, 19203, 21006, 21020, 21254, 21763, 21777, 22040, 22056, 22064, 24675, 24965, 24972, 25249, 25256, 25347, 25368, 25416, 25424, 26160, 32925, 33165, 33177, 33228, 33436, 33941, 34356, 34918, 38962, 41349, 41648, 43108, 43568, 45456, 49692, 49804, 51718, 52752, 53276, 57477, 65741, 65989, 67662, 67788, 71750, 75088, 77922, 78928, 84800, 90433, 98333, 98406, 98445, 98508, 98693, 98756, 98984, 99664, 100422, 100428, 101122, 103444, 104454, 106832, 106881, 108624, 108864, 110640, 116748, 116808], [132297, 132365, 132630, 134352, 136722, 138258, 138320, 140896, 148229, 148760, 148995, 149040, 149697, 149889, 152336, 152579, 152600, 152833, 152848, 153090, 153104, 155916, 156040, 156256, 157216, 164109, 164233, 164248, 164374, 165072, 165125, 165396, 165424, 165938, 166992, 169232, 170002, 171024, 171264, 174148, 174176, 180252, 180424, 180742, 180756, 181377, 181776, 182275, 182277, 182278, 182352, 183312, 184344, 185360, 189056, 196685, 196809, 197424, 197660, 197832, 198224, 201808, 202242, 202256, 202832, 207232, 209984, 213253, 213600, 213761, 218624, 221224, 221256, 221280, 222464], [263251, 266318, 266627, 266904, 267283, 267346, 267395, 267409, 267416, 267523, 267616, 267788, 267800, 268362, 268419, 268426, 269378, 269384, 269442, 269448, 274691, 274721, 274968, 275461, 275504, 275713, 275744, 275984, 283696, 283906, 284176, 287792, 288272, 295089, 295299, 295564, 295576, 296069, 296081, 296112, 299160, 299394, 300080, 300176, 301096, 303141, 307248, 311940, 312848, 313410, 314880, 315398, 316432, 316544, 320016, 327758, 328844, 329240, 329288, 329296, 329802, 331846, 332806, 332866, 332880, 333328, 333890, 334464, 336131, 339971, 340016, 341008, 344896, 346688, 348256, 349696, 353536], [394371, 394392, 394536, 394757, 394832, 395395, 396418, 397338, 398339, 398354, 398360, 398408, 398416, 398593, 398864, 399363, 400386, 400448, 401704, 402720, 406272, 406784, 407040, 410192, 410672, 411152, 411744, 412674, 412800, 413776, 414224, 414464, 414722, 414736, 414976, 415232, 417798, 418560, 418848, 419072, 419328], [524697, 524977, 525465, 525468, 525593, 525641, 525649, 525876, 525906, 527442, 528537, 528785, 529170, 529433, 529436, 529458, 529490, 529506, 529545, 529553, 529560, 529681, 529682, 529744, 529938, 529940, 529968, 530482, 530514, 530530, 530577, 530817, 530818, 531474, 531522, 531536, 531586, 531600, 531714, 531776, 533266, 533556, 534064, 534578, 536604, 536617, 536626, 536850, 537106, 537136, 537346, 537360, 537620, 537648, 537857, 537860, 537872, 538128, 538144, 542225, 542801, 544796, 544842, 545300, 545809, 545816, 545921, 545928, 546306, 546320, 548892, 550401, 550416, 557209, 557212, 557716, 558225, 558228, 558612, 559186, 560208, 561180, 561304, 562196, 562320, 563218, 564228, 564240, 569364, 590161, 590609, 590672, 590876, 590988, 591184, 591426, 591440, 594004, 594018, 594480, 594964, 595010, 595024, 595458, 595472, 596034, 596036, 596048, 599312, 600322, 602146, 602160, 603152, 611840, 622617, 622620, 622668, 622676, 622729, 622732, 623636, 623696, 623748, 624144, 624706, 624708, 624720, 626708, 627716, 627728, 627840, 628738, 628740, 628752, 632848, 634896], [656434, 660498, 660560, 660737, 660752, 664836, 668928, 672897, 675920, 676865, 676866, 676880, 688212, 689172, 689232, 689281, 689296, 692242, 693264, 720980, 721281, 721940, 722000, 722180, 722192, 725072, 726018, 726032, 726080, 729122, 730368, 733186, 734208, 737345, 741377, 741440, 742400, 746496], [787500, 787985, 790554, 790577, 791564, 791569, 791570, 791576, 791592, 791600, 791809, 791810, 792068, 792080, 793602, 804368, 805890, 807428, 807440, 807938, 807952, 808448, 820241, 820740, 820752, 823308, 823314, 823320, 824324, 824336, 825346, 826368, 852012, 852497, 852737, 853004, 853016, 853250, 853520, 856081, 856112, 856592, 857090, 857092, 857104, 857600, 858114, 869888, 872452, 872960, 873472], [918546, 918576, 918785, 921618, 921857, 922625, 922626, 922640, 922880, 934914, 934928, 937986, 938000, 939008], [1048789, 1049009, 1049265, 1049393, 1049654, 1049749, 1049756, 1049809, 1049900, 1050131, 1050670, 1051155, 1052178, 1052240, 1052702, 1052723, 1052977, 1053073, 1053210, 1053322, 1053336, 1053488, 1053715, 1053717, 1053718, 1053724, 1053746, 1053827, 1053841, 1053848, 1053896, 1053904, 1053957, 1053969, 1054000, 1054226, 1054232, 1054248, 1054256, 1054734, 1054739, 1054746, 1054762, 1054770, 1054796, 1055250, 1055280, 1055520, 1055750, 1055756, 1055762, 1055768, 1055816, 1055824, 1056258, 1056272, 1056931, 1057176, 1057185, 1057192, 1057200, 1057968, 1058096, 1058866, 1059112, 1059920, 1060899, 1060914, 1060995, 1061016, 1061153, 1061168, 1061249, 1061264, 1061936, 1061968, 1061984, 1062017, 1062032, 1062145, 1062160, 1062176, 1065696, 1066544, 1067046, 1067568, 1067600, 1067616, 1068546, 1068560, 1069616, 1069840, 1070114, 1070128, 1070352, 1070594, 1070608, 1070624, 1074224, 1074336, 1074448, 1081395, 1081397, 1081398, 1082136, 1082389, 1082420, 1082629, 1082641, 1082928, 1085462, 1085468, 1085490, 1086484, 1086512, 1086724, 1086736, 1093680, 1093904, 1099280, 1101830, 1101844, 1102864, 1106000, 1115336, 1119312, 1119424, 1120336, 1134688, 1147153, 1147984, 1148176, 1151010, 1151024, 1152016, 1168384], [1180700, 1180824, 1181232, 1184792, 1185296, 1186832, 1196592, 1197104, 1197584, 1197600, 1198128, 1199120, 1200656, 1201168, 1201664, 1205280, 1205376, 1212444, 1212976, 1213445, 1213460, 1213488, 1213968, 1213984, 1216536, 1217552, 1228820, 1229328, 1229840, 1230336, 1232912, 1233920, 1246232, 1246344, 1250320, 1251344, 1266688], [1311878, 1311920, 1312336, 1314368, 1315472, 1315846, 1315858, 1315888, 1315920, 1315936, 1315970, 1315984, 1316128, 1316368, 1316960, 1317890, 1317952, 1318400, 1319984, 1320224, 1323026, 1323056, 1323296, 1324048, 1324064, 1324288, 1343588, 1344548, 1344560, 1344592, 1344608, 1345040, 1347590, 1347602, 1347632, 1348612, 1348624, 1348640, 1348864, 1351728, 1355792, 1355808, 1356032, 1376672, 1377360, 1380400, 1380432, 1380448, 1381378, 1381392, 1381440, 1381504, 1382402, 1382464], [1442448, 1442864, 1442960, 1443344, 1446416, 1446928, 1447424, 1448960, 1451040, 1452064, 1453056, 1455104], [1573020, 1573034, 1573041, 1573260, 1573265, 1573272, 1573425, 1573521, 1573537, 1573552, 1573649, 1573916, 1573932, 1573938, 1573940, 1573969, 1574028, 1574033, 1574036, 1574040, 1574050, 1574056, 1574064, 1574156, 1574161, 1574168, 1574417, 1574418, 1574448, 1574480, 1574496, 1574962, 1574993, 1575012, 1575954, 1576016, 1576986, 1576988, 1577002, 1577009, 1577010, 1577036, 1577044, 1577098, 1577105, 1577112, 1577233, 1577345, 1577360, 1577490, 1577520, 1577602, 1577616, 1577744, 1577996, 1578001, 1578002, 1578004, 1578008, 1578018, 1578024, 1578032, 1578056, 1578064, 1578080, 1578113, 1578114, 1578120, 1578128, 1578241, 1578244, 1578256, 1578498, 1578512, 1578528, 1579025, 1579026, 1579042, 1579056, 1579076, 1579088, 1579104, 1579265, 1580034, 1580036, 1580048, 1580096, 1580288, 1581106, 1581336, 1582128, 1582337, 1582352, 1583122, 1583138, 1583152, 1583361, 1584144, 1584384, 1585170, 1585176, 1585185, 1585186, 1585192, 1585200, 1585409, 1585424, 1586177, 1586192, 1586208, 1586432, 1589840, 1590786, 1590800, 1591376, 1592322, 1592336, 1593364, 1593424, 1593858, 1593872, 1593984, 1594370, 1594384, 1594496, 1594880, 1598480, 1605660, 1605708, 1605716, 1606162, 1606673, 1606676, 1606736, 1607184, 1609740, 1609746, 1609748, 1609752, 1610756, 1610768, 1617936, 1638442, 1638481, 1638568, 1638673, 1638785, 1639448, 1639496, 1639504, 1639560, 1639696, 1640528, 1642513, 1642530, 1642544, 1642576, 1642592, 1642625, 1643522, 1643536, 1643584, 1643648, 1644546, 1644560, 1644608, 1656896, 1658944, 1659904, 1671185, 1671192, 1671240, 1671248, 1672208, 1672256, 1675266, 1675280, 1676288], [1704980, 1705008, 1705089, 1705104, 1709057, 1709072, 1713184, 1717248, 1720340, 1721360, 1721472, 1724432, 1725440, 1729536, 1736724, 1737729, 1737732, 1737744, 1740816, 1741824, 1748992, 1769520, 1769601, 1770512, 1770624, 1773569, 1773584, 1774592, 1786880, 1789952], [1836050, 1836068, 1836080, 1836560, 1838082, 1839122, 1839152, 1839632, 1839872, 1840130, 1840132, 1840144, 1840160, 1840384, 1840640, 1841154, 1841184, 1842176, 1867794, 1868304, 1868804, 1868816, 1869312, 1871874, 1871876, 1871888, 1872896, 1900592, 1901570, 1901584, 1901824, 1902594, 1904642, 1904656, 1904672, 1905664, 1906688], [1966128, 1967108, 1967120, 1967136, 1970192, 1971200], [2132233, 2132498, 2132516, 2134290, 2135060, 2138260, 2138273, 2138436, 2146444, 2146828, 2146836, 2147345, 2164876, 2164932, 2165314, 2167828, 2167874, 2171017, 2171170, 2171201, 2179393], [2230465, 2231314, 2232850, 2233353, 2233362, 2236684, 2244801, 2244876, 2245140, 2245153, 2245666], [2361482, 2362434, 2363530, 2363537, 2363681, 2363916, 2364428, 2364433, 2364434, 2364482, 2367777, 2368548], [], [2657296, 2657344, 2658440, 2658448, 2659344, 2662928, 2689344, 2691600, 2691616, 2692112, 2692160, 2695440, 2696208, 2703936, 2704392], [2756880, 2757648, 2757696, 2761760, 2769936], [2888208, 2888712, 2888720, 2888736, 2900496, 2901008], [], [3148305, 3148306, 3148812, 3148818, 3149962, 3149969, 3150097, 3150113, 3150346, 3150354, 3150860, 3150865, 3150866, 3150868, 3150882, 3154081, 3154082, 3154209, 3155009, 3163170, 3178764, 3178769, 3179026, 3179537, 3179540, 3179556, 3182604, 3182610, 3182612, 3182626, 3182852, 3182864, 3183620, 3183632, 3183648, 3186721, 3186945, 3186960, 3194900, 3195394, 3195408, 3195920, 3211457, 3211537, 3213322, 3215377, 3215394, 3215489, 3215552, 3216386, 3216400, 3216448], [3277345, 3277836, 3277844, 3279876, 3279888, 3281424, 3281921, 3281928, 3281936, 3285128, 3286048, 3293204, 3293712, 3293728, 3294224, 3294240], [3408914, 3408932, 3410496, 3410946, 3411008, 3411986, 3412036, 3412098, 3412112, 3412256, 3412496, 3412994, 3412996, 3413008, 3413024, 3413056, 3416082, 3416352, 3417104, 3417120], [], [3673104, 3673152, 3674248, 3674256, 3674384, 3674640, 3674656, 3675144, 3675152, 3675168, 3675200, 3678472, 3678480, 3679248, 3679264, 3686928, 3686976, 3687440, 3703312, 3703824, 3703872, 3706888, 3706896, 3707904, 3710992, 3735688, 3735712, 3735824, 3736584, 3736592, 3736640, 3737616, 3737664, 3737856, 3739664, 3739680, 3739712, 3739776, 3740672, 3752000, 3752960], [3801232, 3802128, 3802144, 3805200, 3806208, 3809312, 3810304, 3817488, 3817600, 3818496], [3932688, 3933200, 3933216, 3934240, 3935232, 3936272, 3936288, 3936512, 3936768, 3937280], [], [4194507, 4194785, 4194957, 4194972, 4196427, 4199555, 4200530, 4201490, 4202000, 4202886, 4204588, 4204896, 4205376, 4212995, 4213505, 4219048, 4219528, 4227117, 4227612, 4231190, 4232240, 4243992, 4262480, 4270146, 4292660, 4294160, 4300896], [4332546, 4358916, 4378626, 4391616, 4392966], [4457624, 4461697, 4461712, 4490497, 4494352, 4501508, 4509712, 4522117], [4588680, 4593728, 4594688, 4604288], [4718748, 4718761, 4719252, 4719440, 4719753, 4719768, 4719784, 4719792, 4719890, 4720722, 4720961, 4721682, 4721922, 4722770, 4723220, 4723344, 4723730, 4723760, 4723841, 4723842, 4723856, 4724240, 4724754, 4724784, 4724802, 4724816, 4724832, 4725762, 4725776, 4726828, 4728868, 4729090, 4730112, 4731936, 4732416, 4735617, 4739201, 4739600, 4739712, 4751388, 4751442, 4751892, 4752912, 4755474, 4755476, 4756496, 4763652, 4784180, 4784720, 4784769, 4785680, 4786242, 4786256, 4794370, 4801025, 4816916, 4816962, 4816976, 4817424, 4817936, 4818432], [4850818, 4854786, 4870146, 4886530, 4887552, 4915296, 4916226, 4916352], [4981784, 4982017, 4985857, 4985872, 4986881, 4987904, 5001232, 5013516, 5013528, 5014529, 5014544, 5017604, 5017616, 5018624, 5047312, 5064704], [5113088, 5116928, 5132288], [5242910, 5243173, 5244208, 5244440, 5246998, 5248003, 5248018, 5248048, 5248528, 5252384, 5255264, 5256224, 5260048, 5263408, 5263888], [5375016, 5379584, 5394944, 5455904], [5509200, 5510160, 5514496, 5518336, 5570640, 5571600], [5641216], [5767194, 5767196, 5767212, 5767220, 5767265, 5767760, 5767937, 5767952, 5768210, 5768216, 5768232, 5768240, 5768449, 5768464, 5768705, 5768720, 5771282, 5771284, 5771297, 5771312, 5771344, 5771360, 5771792, 5772289, 5772290, 5772304, 5772320, 5772800, 5775400, 5776416, 5776640, 5779458, 5779488, 5780480, 5784080, 5787650, 5787664, 5788160, 5791746, 5832752, 5832769, 5832784, 5832800, 5833730, 5833744], [5899296, 5903360, 5918720, 5963808, 5964800, 5980160], [6030352, 6030592, 6033412, 6033424, 6034432, 6094864, 6095872], [6160388, 6161408, 6164480], [6293825, 6294546, 6295746, 6296084, 6296594, 6299788, 6299940, 6308001, 6324498, 6324748, 6324756, 6328338, 6328340, 6329360, 6329376, 6332452, 6332676, 6332736, 6341128, 6341136, 6357185, 6359106, 6359568, 6359616, 6365250, 6365344, 6373889], [6422666, 6424864, 6425602, 6427650, 6438922, 6439048], [6553740, 6553921, 6555713, 6556680, 6557825, 6557840, 6558721, 6558736, 6561804], [], [6818112, 6818832, 6819984, 6820368, 6820880, 6820896, 6824992, 6832264, 6832656, 6849040, 6849552, 6852624, 6853632, 6857216, 6881440, 6881808, 6881856, 6882320, 6883344, 6883392, 6889504, 6890496, 6898176], [6947872, 6950976, 6951936, 6963328], [7078920, 7078928, 7080960, 7082000, 7083008, 7094288], [], [7340321, 7340324, 7341074, 7344146, 7344148, 7344161, 7344656, 7345153, 7345154, 7345168, 7345184, 7348512, 7349280, 7356688, 7356944, 7405633, 7406594, 7406608, 7421984], [7471116, 7472136, 7472160, 7475712, 7476224, 7487520, 7488000], [7603216, 7606276, 7606288, 7606336, 7607296, 7610624, 7611392], [], [7864592, 7864848, 7864896, 7865352, 7865360, 7865376, 7868432, 7868448, 7868480, 7868928, 7869440, 7872520, 7872544, 7872768, 7873536, 7880720, 7881216, 7929872, 7929888, 7929920, 7930880, 7946240], [7995424, 7996416, 7999488, 8011776], [8126480, 8126720, 8127488, 8130560], []]
lemma arcs24_3_ok : buckets24_3.flatten = arcs24_3 ∧ arcScan ms24_3 buckets24_3 23 6 8388607 0 [] := by decide +kernel
#print axioms arcs24_3_ok
end Rook

end

section
-- ArcTest244


namespace Rook
open Check24
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
lemma ms24_4_ok : ∀ t ∈ ms24_4, ∃ a ∈ model24_4, mask a = t := by decide +kernel
def buckets24_4 : List (List ℕ) := [[435, 670, 718, 726, 795, 813, 1235, 1565, 2254, 2259, 2474, 2707, 2758, 2770, 3282, 3666, 4403, 4499, 4638, 4762, 5149, 5267, 5330, 5395, 5426, 5654, 5660, 6171, 6222, 6291, 6298, 6346, 6354, 6531, 6802, 7250, 7314, 7320, 7362, 7368, 7376, 7686, 7698, 8493, 8525, 8549, 8611, 8626, 8749, 8790, 8854, 8860, 8973, 8997, 9001, 9004, 9036, 9060, 9780, 10317, 10342, 10418, 10569, 10627, 10658, 10664, 10822, 10834, 10852, 10883, 10885, 10886, 10898, 10928, 11011, 11104, 11856, 12374, 12579, 12594, 12675, 12690, 12822, 12828, 12946, 12952, 13062, 13074, 13104, 13573, 13616, 13648, 13664, 13844, 13872, 17166, 17586, 17683, 18478, 18515, 18610, 18642, 18658, 19078, 19138, 19168, 19203, 19602, 20510, 20531, 20690, 20755, 20882, 20944, 21006, 21254, 21523, 21554, 21650, 21763, 21777, 21778, 22056, 24630, 24675, 24726, 24754, 24966, 24978, 25125, 25132, 25222, 25347, 25349, 25350, 25356, 25416, 25776, 32947, 32982, 33171, 33228, 33430, 33436, 33941, 34356, 34918, 37266, 38962, 41349, 41524, 41620, 41648, 43108, 43556, 43568, 45456, 49302, 49362, 49798, 51219, 51282, 51718, 53270, 53276, 53394, 54416, 57492, 57988, 65694, 65939, 65970, 66126, 66190, 66404, 66710, 66716, 67662, 67726, 67738, 68166, 68230, 69718, 69779, 70678, 70738, 70802, 71174, 71750, 71762, 71826, 72198, 72322, 73782, 74022, 74034, 74253, 74284, 74499, 74501, 74502, 74532, 76294, 76546, 77846, 77874, 78342, 78868, 79364, 81966, 82310, 83982, 84042, 84102, 84354, 86114, 87170, 90150, 90156, 90371, 90373, 90374, 98333, 98358, 98390, 98406, 98451, 98453, 98454, 98460, 98482, 98579, 98691, 98693, 98694, 98705, 98706, 98860, 98950, 98956, 98984, 99078, 99476, 99664, 100422, 100428, 100434, 100870, 101122, 102422, 102450, 102546, 103444, 103568, 104454, 104466, 106548, 106757, 107044, 107268, 109060, 109312, 110612, 110640, 114822, 116742, 116748, 116802, 116808, 118790, 118914, 119936, 122885], [132365, 132630, 134290, 134352, 136722, 138258, 138320, 140896, 147486, 148229, 148530, 148626, 148760, 148995, 149554, 149650, 149712, 150546, 150658, 150672, 151578, 152579, 152594, 152600, 152833, 152848, 153090, 155916, 156166, 156256, 156290, 156420, 157216, 164109, 164248, 164374, 164498, 165072, 165125, 165396, 165424, 165938, 166992, 169232, 170002, 171024, 171264, 172804, 174148, 174176, 180246, 180252, 180370, 180432, 180742, 180866, 181392, 182275, 182277, 182278, 182290, 182352, 183312, 184338, 184344, 185360, 188932, 189056, 196638, 196685, 196762, 197251, 197381, 197654, 197660, 197778, 197784, 198150, 198802, 201746, 201808, 202242, 202770, 202832, 205318, 205572, 205600, 206084, 206340, 206854, 209410, 210432, 213006, 213034, 213253, 214146, 215046, 215170, 215424, 217091, 218114, 221190, 221196, 221218, 221224, 221444, 222464], [263251, 263378, 265410, 266318, 266450, 268362, 268482, 270437, 270689, 270924, 271176, 271536, 271681, 271712, 271877, 271952, 272451, 273984, 274502, 274508, 274514, 274578, 274691, 274721, 274784, 274818, 274956, 274968, 275088, 282706, 286802, 287552, 287792, 295110, 295122, 296112, 296144, 296160, 299154, 299394, 301096, 303141, 303204, 303280, 303748, 303760, 305248, 307248, 307344, 307584, 311378, 313410, 314880, 315398, 315410, 319568, 320004, 327758, 327763, 328268, 328786, 328838, 328850, 329228, 329288, 329802, 331795, 331846, 331858, 331922, 333890, 333954, 334464, 335916, 336131, 336389, 336396, 336641, 337412, 339971, 339973, 339974, 339986, 340016, 340484, 345346, 346178, 348166, 348226, 348256, 352262, 352292, 352514, 353536], [393936, 394386, 394448, 394536, 394757, 394832, 396418, 396480, 397338, 399363, 401484, 401704, 401988, 402528, 402720, 402948, 403008, 403552, 403586, 404544, 404608, 405576, 406272, 410642, 410672, 411744, 412674, 413714, 413776, 414464, 417798, 417888, 418308, 418368, 418560, 418848, 419072, 419328], [524698, 524977, 525468, 525490, 525593, 525641, 525649, 525876, 525906, 526514, 527442, 527506, 528538, 528785, 528786, 529042, 529170, 530482, 530514, 530530, 530577, 530578, 530817, 530818, 533044, 533266, 533556, 534036, 534052, 534064, 534578, 536604, 536617, 536626, 536850, 537106, 537108, 537136, 537346, 537348, 537360, 541842, 542801, 542802, 542866, 543762, 543874, 543888, 544794, 544796, 544842, 544850, 544914, 545410, 548892, 550401, 557212, 557714, 557716, 558225, 558228, 558612, 559186, 560208, 561180, 561298, 561304, 563218, 565780, 569364, 590876, 591122, 593970, 595986, 622617, 622620, 623636, 624132, 624658, 626706, 626708, 628738, 628740, 628752], [656434, 656530, 664836, 671890, 672786, 672898, 672912, 675858, 675920, 688212, 688274, 689172, 689232, 689281, 689296, 692242, 720946, 721938, 721940, 722180, 722192, 725010, 738306, 741377, 741378], [794668, 795393, 802898, 804930, 811026, 811524, 819276, 819282, 819346, 819844, 819856, 821314, 827908, 827920, 829441, 851994, 852012, 852737, 870402], [917601, 917650, 933906, 933968, 942082, 942084], [1048734, 1048755, 1048789, 1048877, 1049009, 1049133, 1049230, 1049292, 1049357, 1049381, 1049385, 1049388, 1049629, 1049654, 1049747, 1049749, 1049750, 1049756, 1049778, 1049809, 1049869, 1049881, 1049900, 1050125, 1050156, 1050651, 1050670, 1050701, 1051236, 1052166, 1052699, 1052701, 1052702, 1052715, 1052723, 1052819, 1052826, 1052977, 1053073, 1053198, 1053322, 1054731, 1054733, 1054734, 1054739, 1054745, 1054746, 1054762, 1054770, 1054796, 1055238, 1055520, 1056813, 1056822, 1056845, 1056869, 1056918, 1056924, 1056931, 1056946, 1057037, 1057061, 1057065, 1057068, 1057157, 1057164, 1057176, 1057185, 1057192, 1057200, 1057293, 1057317, 1057321, 1057324, 1057356, 1057380, 1057411, 1057413, 1057414, 1057420, 1057441, 1057448, 1057541, 1057545, 1057548, 1057569, 1057572, 1057576, 1057844, 1057925, 1057940, 1057968, 1058053, 1058084, 1058096, 1058309, 1058340, 1058400, 1058829, 1058854, 1058860, 1058866, 1058885, 1058889, 1058892, 1058916, 1059081, 1059112, 1059331, 1059333, 1059334, 1059364, 1059396, 1059424, 1059585, 1059616, 1059920, 1060356, 1060416, 1060877, 1060886, 1060892, 1060899, 1060905, 1060914, 1060940, 1060948, 1060995, 1061010, 1061016, 1061125, 1061153, 1061168, 1061249, 1061264, 1061382, 1061388, 1061416, 1061506, 1061512, 1061636, 1061664, 1065006, 1066146, 1067022, 1067046, 1067050, 1067052, 1068296, 1069070, 1069091, 1069098, 1069317, 1073187, 1073189, 1073190, 1073196, 1073249, 1073286, 1073314, 1073413, 1073420, 1073540, 1074336, 1074433, 1081373, 1081389, 1081395, 1081397, 1081398, 1081613, 1081625, 1081900, 1082124, 1082389, 1082420, 1082629, 1082641, 1082916, 1085462, 1085468, 1085490, 1089573, 1089588, 1089620, 1089636, 1089797, 1090084, 1090308, 1093652, 1093680, 1093892, 1093904, 1101830, 1101836, 1105925, 1114158, 1114189, 1114254, 1114282, 1114501, 1115270, 1115276, 1116174, 1116236, 1118339, 1120262, 1120324, 1122317, 1122342, 1122348, 1122565, 1122596, 1123588, 1124358, 1124364, 1126403, 1126405, 1126406, 1126434, 1146893, 1146918, 1146924, 1146956, 1146980, 1147141, 1148164, 1150982, 1151010, 1155077, 1155108, 1155329, 1155332, 1159172, 1159200], [1180685, 1180700, 1180824, 1181189, 1189380, 1189408, 1190916, 1197096, 1198085, 1204236, 1204264, 1205280, 1205376, 1212429, 1212444, 1212457, 1213445, 1213460, 1213488, 1213956, 1213984, 1216536, 1221124, 1221152, 1228805, 1228812, 1229825, 1232904, 1236996, 1245197, 1246220, 1246344, 1253388, 1253416, 1254404, 1255428], [1310821, 1311308, 1311428, 1318949, 1318956, 1318981, 1318988, 1319009, 1319012, 1319046, 1319058, 1319088, 1319201, 1319208, 1319328, 1319429, 1319436, 1319492, 1319496, 1319556, 1319681, 1319688, 1320963, 1321000, 1321025, 1321032, 1321056, 1321473, 1321536, 1329248, 1335302, 1335332, 1335392, 1343507, 1343525, 1343532, 1343537, 1343564, 1343588, 1344012, 1344264, 1351685, 1351713, 1351716, 1351728, 1351748, 1351760, 1351776, 1351937, 1352196, 1352448, 1359878, 1368068, 1368128, 1376270, 1376300, 1376325, 1376332, 1376356, 1376390, 1376672, 1378314, 1378376, 1384451, 1384453, 1384454, 1384460, 1384484, 1384488, 1384705, 1384736, 1386498, 1386504], [1442309, 1449996, 1450024, 1450500, 1450624, 1452064, 1460256, 1466372, 1466400], [1573018, 1573020, 1573034, 1573041, 1573042, 1573145, 1573260, 1573265, 1573272, 1573476, 1573537, 1574962, 1574993, 1575012, 1581084, 1581097, 1581100, 1581106, 1581108, 1581321, 1581324, 1581336, 1581601, 1581604, 1581825, 1581828, 1583122, 1583138, 1583140, 1583152, 1583361, 1591361, 1597452, 1605657, 1605660, 1605708, 1605716, 1613844, 1614340, 1638442, 1638444, 1671177, 1671180], [1728516, 1736724, 1744900], [], [], [2132233, 2132498, 2132516, 2134162, 2134290, 2135060, 2138260, 2138273, 2138436, 2138644, 2138660, 2146450, 2146452, 2146498, 2146828, 2147345, 2164874, 2164876, 2164882, 2165314, 2165316, 2166929, 2166930, 2167826, 2167828, 2167874, 2171154, 2171170, 2171172, 2171401, 2171404, 2171428, 2171924, 2179234, 2179393], [2230418, 2230465, 2231314, 2232850, 2233353, 2233362, 2236684, 2236996, 2244754, 2244876, 2245153, 2245650, 2245666], [2361538, 2362434, 2363538, 2363586, 2363681, 2363916, 2367634, 2367777, 2367809, 2368012, 2368068, 2368548, 2368577, 2376722], [], [2657296, 2657344, 2658440, 2658448, 2662928, 2691616, 2704392], [2756880, 2761760, 2769040, 2769936], [2885792, 2892040, 2892304, 2900544], [], [3148041, 3148324, 3148356, 3148812, 3148818, 3149962, 3149969, 3149970, 3150097, 3150113, 3150346, 3150348, 3154060, 3154066, 3154068, 3154081, 3154082, 3154185, 3154188, 3154209, 3154212, 3154441, 3154444, 3154465, 3154468, 3154500, 3154964, 3154980, 3155009, 3162274, 3162380, 3163170, 3178761, 3178764, 3178769, 3179020, 3179044, 3179537, 3179540, 3179556, 3182604, 3182610, 3182612, 3182626, 3182852, 3182864, 3186708, 3186721, 3186724, 3186756, 3186945, 3186948, 3186960, 3187204, 3187232, 3194892, 3195905, 3211402, 3211404, 3211426, 3211556, 3212300, 3213322, 3213324, 3213380, 3215394, 3215428, 3215489, 3215490, 3219465, 3219468, 3219490, 3219492, 3219713, 3219716, 3219744, 3220484], [3277345, 3277833, 3277836, 3277844, 3279876, 3279888, 3280905, 3285004, 3285128, 3285508, 3285536, 3286020, 3286048, 3293196, 3293217, 3294209, 3294216, 3294240], [3408018, 3408068, 3408161, 3408396, 3408452, 3409930, 3409985, 3410433, 3410496, 3416076, 3416082, 3416097, 3416100, 3416129, 3416132, 3416194, 3416196, 3416208, 3416224, 3416321, 3416328, 3416352, 3416577, 3416580, 3416584, 3416640, 3424292], [], [3678472, 3678480, 3678752, 3710992, 3711488, 3737856], [3801232, 3809312, 3817600], [], [], [4194462, 4194785, 4194972, 4196427, 4198610, 4199555, 4199570, 4200530, 4201490, 4202000, 4202886, 4203148, 4204588, 4204896, 4205376, 4211090, 4212762, 4212995, 4213505, 4214930, 4219266, 4227117, 4227612, 4231190, 4232240, 4236036, 4247570, 4259990, 4260485, 4261010, 4261970, 4270086, 4270596, 4292630, 4292660, 4292690, 4300836, 4301316, 4308995], [4332546, 4358916, 4378626, 4392066, 4392966, 4407426, 4409346], [4460752, 4466760, 4490497, 4497728, 4501508, 4509712, 4523152], [4593728], [4718746, 4718748, 4718994, 4719252, 4719440, 4719762, 4719768, 4719784, 4719792, 4719890, 4720722, 4720961, 4721682, 4721922, 4722770, 4722834, 4723220, 4723344, 4724754, 4724784, 4724802, 4724816, 4724832, 4726828, 4727556, 4728868, 4729090, 4730112, 4731396, 4735002, 4735122, 4737042, 4739090, 4739202, 4739216, 4739712, 4751388, 4751442, 4751892, 4752912, 4755474, 4755476, 4760068, 4763652, 4784180, 4785170, 4786194, 4802562, 4816914, 4816916, 4817412, 4817936, 4818432], [4850818, 4866178, 4870146, 4886530, 4916226, 4931586], [4981057, 4982849, 4988940, 5013516, 5013528, 5013576, 5013584, 5021700, 5064704], [5112192], [5242910, 5242925, 5243173, 5243405, 5243653, 5244208, 5244425, 5246998, 5251116, 5251364, 5251596, 5251656, 5251844, 5252384, 5255174, 5255264, 5255684, 5263363, 5263393, 5267496, 5316614, 5316644], [5375016, 5390376], [5513228, 5513288, 5529856, 5570565, 5570625, 5578756], [5636108], [5767194, 5767196, 5767209, 5767212, 5767220, 5767241, 5767265, 5767937, 5767940, 5775372, 5775396, 5775400, 5775620, 5775876, 5776128, 5783562, 5791746, 5791752, 5832740], [5963780, 5963808], [], [], [6293825, 6294546, 6295698, 6295746, 6296084, 6296594, 6299788, 6299940, 6300172, 6307986, 6308114, 6324498, 6324748, 6324756, 6328338, 6328340, 6329360, 6329376, 6332452, 6332676, 6332736, 6332932, 6340626, 6341128, 6357138, 6357140, 6358034, 6359058, 6359106, 6359556, 6359616, 6365220, 6365700, 6373506, 6373536], [6422666, 6424864, 6425602, 6427650, 6438922, 6439042], [6553921, 6555713, 6556680, 6557840, 6557888, 6561804, 6561924, 6562112], [], [6818112, 6818832, 6819984, 6820368, 6824992, 6832272, 6849040, 6849552, 6852624, 6857216, 6882320, 6883344], [6947872, 6950976, 6963328], [7078032, 7078208, 7080000, 7086088, 7086336, 7094288], [], [7340321, 7340324, 7340553, 7340556, 7341065, 7341074, 7344146, 7344148, 7344161, 7344644, 7348236, 7348260, 7348484, 7348512, 7348740, 7348744, 7348800, 7349280, 7356426, 7356449, 7356673, 7405604, 7405633, 7406594, 7413762, 7413764, 7413792, 7414784], [7471116, 7471620, 7472136, 7472160, 7475712, 7487496, 7487520], [7602188, 7602241, 7602433, 7610372, 7610376, 7610432, 7610624, 7618816], [], [7864592, 7864896, 7872520, 7872544, 7872768, 7873024, 7880712, 7929888], [7995424, 8011776], [], []]
lemma arcs24_4_ok : buckets24_4.flatten = arcs24_4 ∧ arcScan ms24_4 buckets24_4 23 6 8388607 0 [] := by decide +kernel
#print axioms arcs24_4_ok
end Rook

end

section
-- ArcCheck24





namespace Rook
open Check24
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
def buckets24 (j : Fin 5) := ![buckets24_0,buckets24_1,buckets24_2,buckets24_3,buckets24_4] j

theorem arcScan24 {C : Code} (j : Fin 5) (p : Arc24 (model24 j) C) (A : Word) (h : A ∈ C) : mask A ∈ arcs24 j := by
  apply arcScan_sound (ms := ms24 j) (buckets := buckets24 j) _ _ (p.size A h) (p.arc A h)
  · fin_cases j
    · exact ms24_0_ok
    · exact ms24_1_ok
    · exact ms24_2_ok
    · exact ms24_3_ok
    · exact ms24_4_ok
  · fin_cases j
    · exact arcs24_0_ok
    · exact arcs24_1_ok
    · exact arcs24_2_ok
    · exact arcs24_3_ok
    · exact arcs24_4_ok
#print axioms arcScan24
end Rook

end

section
-- ArcScan85


namespace Rook
open Check24
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000

theorem arcScan85 {C : Code} (j : Fin 5) (p : Arc85 (model24 j) C) (A : Word) (h : A ∈ C) : mask A ∈ arcs24 j := by
  apply arcScan_sound (ms := ms24 j) (buckets := buckets24 j) _ _ (p.size A h) (p.arc A h)
  · fin_cases j
    · exact ms24_0_ok
    · exact ms24_1_ok
    · exact ms24_2_ok
    · exact ms24_3_ok
    · exact ms24_4_ok
  · fin_cases j
    · exact arcs24_0_ok
    · exact arcs24_1_ok
    · exact arcs24_2_ok
    · exact arcs24_3_ok
    · exact arcs24_4_ok
#print axioms arcScan85
end Rook

end

section
-- Dual85_0


namespace Rook
open Cover24
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option Elab.async false

-- Nonnegative covering weights on point, pair, and triple masks.
private def dual85_0 : Cover24 :=
  (node 4 0
    (node 20 71788
    (leaf [(21,84014), (22,161300), (28,120192), (52,5401), (276,10454), (532,17110), (2068,21596), (8212,3377), (16404,307633), (131092,35295), (262164,26357), (524308,4970), (1048596,33617), (2097172,101315), (4194324,5753)])
    (node 262148 38717
    (leaf [(262149,29516), (262150,5697), (262156,16836), (262212,176400), (262660,9266), (263172,129575), (264196,42363), (266244,36586), (270340,73858), (294916,8927), (327684,319458), (786436,69731), (1310724,17951), (4456452,80340)])
    (node 32772 85179
    (leaf [(32773,2204), (32780,12043), (32804,142983), (32900,339784), (33284,7733), (33796,3410), (34820,44293), (36868,23088), (163844,99948), (1081348,105668), (2129924,7167), (4227076,33207)])
    (node 260 73910
    (leaf [(268,143682), (292,11215), (324,174205), (772,43162), (1284,190478), (2308,304871), (16644,98442), (131332,129950), (524548,10610), (2097412,41964), (4194564,90894)])
    (node 4100 68097
    (leaf [(4102,153593), (4108,211323), (4228,26348), (4612,56054), (5124,135154), (6148,21845), (135172,113248), (528388,313315), (1052676,21816), (2101252,112314)])
    (node 8196 76969
    (leaf [(8197,315045), (8204,95186), (8228,124018), (8708,41990), (9220,125590), (73732,63213), (139268,213905), (1056772,61865), (4202500,43066)])
    (node 516 143395
    (leaf [(518,60181), (548,76274), (580,38651)])
    (node 4194308 19582
    (leaf [(4194316,46159), (4194340,47329)])
    (leaf [(1048580,30536), (2097156,27497), (1048582,25573), (2097220,6701)])))))))))
    (node 32768 0
    (node 32784 110657
    (leaf [(32785,29068), (32792,209068), (32816,137972), (32848,89934), (33296,13177), (33808,70453), (34832,35790), (36880,49449), (40976,92728), (98320,69797), (557072,664), (1081360,31711), (2129936,101410)])
    (node 33280 52927
    (leaf [(33281,12941), (33282,65396), (33312,53083), (33408,264334), (33536,223830), (34304,95088), (35328,110776), (37376,15769), (164352,29604), (1081856,5417), (2130432,153905)])
    (node 294912 143788
    (leaf [(294914,27349), (294920,10597), (294944,1303), (294976,118032), (295168,78496), (296960,5184), (303104,13703), (311296,71030), (425984,208258), (819200,86634), (1343488,73910)])
    (node 163840 50854
    (leaf [(163841,112464), (163904,33074), (164864,163717), (165888,7488), (172032,112911), (180224,149121), (229376,215328), (688128,202949), (2260992,130393)])
    (node 33792 210863
    (leaf [(33793,73347), (33856,1230), (35840,48345), (50176,69650), (99328,140470), (558080,103206), (1082368,20514)])
    (node 1081344 0
    (leaf [(1081472,2269), (1081600,86671), (3178496,20552), (5275648,105492)])
    (node 36864 0
    (leaf [(36896,59745), (36928,125159), (102400,120897)])
    (node 49152 0
    (leaf [(49154,140894), (51200,174040), (573440,38130)])
    (node 2129920 0
    (leaf [(2129952,131712), (2130048,13358), (6324224,172908)])
    (leaf [(98305,67809), (33026,147383), (33088,19023), (100352,60128)]))))))))))
    (node 262144 0
    (node 262656 70608
    (leaf [(262657,31713), (262664,66645), (262688,51450), (262720,14316), (263680,6011), (264704,5190), (266752,217014), (270848,25143), (328192,307613), (786944,75299), (1311232,115646), (2359808,39301)])
    (node 262160 110975
    (leaf [(262161,27069), (262162,110175), (262192,60297), (262288,60859), (262416,90954), (263184,153112), (264208,17006), (266256,87231), (270352,544), (393232,75480), (4456464,131369)])
    (node 262152 245201
    (leaf [(262153,154932), (262154,66098), (262280,28360), (262408,7411), (263176,159620), (264200,46674), (270344,1966), (278536,139624), (2359304,41788)])
    (node 263168 68886
    (leaf [(263169,142691), (263170,53507), (263296,174846), (263424,75142), (265216,83926), (279552,141679), (787456,47852), (1311744,69846)])
    (node 1310720 0
    (leaf [(1310784,108383), (1376256,26333), (3407872,192459), (5505024,22929)])
    (node 270336 0
    (leaf [(270338,119281), (270400,92369), (286720,130826)])
    (node 4456448 0
    (leaf [(4456449,9823), (4460544,119052), (6553600,162937)])
    (leaf [(262304,163107), (266272,144677), (786560,188196), (280576,33407), (802816,37881)]))))))))
    (node 4194304 0
    (node 5242880 0
    (leaf [(5242881,192240), (5242888,131100), (5242896,181877), (5242912,133582), (5242944,126098), (5243008,317002), (5243136,109582), (5243904,215259), (5244928,202010), (5246976,275721), (5251072,205986), (5259264,281181)])
    (node 6291456 0
    (leaf [(6291458,162575), (6291464,214588), (6291520,153253), (6291584,323653), (6291712,151566), (6293504,142411), (6295552,22908), (6299648,270658), (6356992,241157), (6422528,140988), (6815744,170260)])
    (node 4194312 4865
    (leaf [(4194328,151465), (4194344,6239), (4194568,55194), (4202504,3511)])
    (node 4194305 0
    (leaf [(4194433,9522), (4194561,38898), (4210689,100656), (4259841,146436)])
    (node 4194336 0
    (leaf [(4194848,38650), (4198432,84261), (4259872,91285), (4718624,60889)])
    (node 4196352 0
    (leaf [(4196416,153930), (4204544,21607), (4212736,53670), (4261888,15887)])
    (node 4194306 0
    (leaf [(4194322,138620), (4194562,226624), (4195330,32517)])
    (node 4194816 0
    (leaf [(4194832,122755), (4194880,27488), (4195072,17746)])
    (leaf [(4210704,47408), (4718720,35799), (4210944,88316), (4784128,28803)])))))))))
    (node 524288 0
    (node 524416 6005
    (leaf [(524417,60629), (524424,243852), (524432,65438), (524480,222291), (525440,128037), (526464,84893), (528512,90111), (532608,139544), (589952,94415), (655488,174481), (1572992,111722), (2621568,139556)])
    (node 540672 160382
    (leaf [(540673,67081), (540680,41439), (540704,58657), (540736,31900), (541696,235440), (542720,34835), (544768,205333), (606208,54220), (671744,72548), (1589248,31545), (2637824,45292)])
    (node 532480 0
    (leaf [(532488,20674), (532544,469), (1581056,72774), (2629632,41603)])
    (node 524304 0
    (leaf [(524312,161252), (524816,32120), (655376,94453)])
    (node 524320 0
    (leaf [(524832,35669), (526368,54258), (528416,73061)])
    (node 2621440 0
    (leaf [(2621442,135485), (2621696,45749), (3670016,110714)])
    (leaf [(524353,41193), (524546,350248), (655368,29389), (524864,271398), (591872,58217), (1638400,54316)])))))))
    (node 1 0
    (node 65537 15020
    (leaf [(65539,301429), (65553,170504), (65569,40891), (65793,100861), (66561,180114), (67585,31003), (73729,148344), (81921,152003), (196609,188530), (1114113,51126), (2162689,45430)])
    (node 129 216204
    (leaf [(131,85743), (137,148194), (145,78119), (193,60293), (1153,21703), (8321,229732), (16513,48285), (1048705,41636), (2097281,927)])
    (node 65 0
    (leaf [(577,27452), (1089,38593), (8257,90473), (2097217,64330)])
    (node 1025 14760
    (leaf [(1033,22583), (132097,106380)])
    (node 1048577 0
    (leaf [(1048609,133106), (1052673,37179), (3145729,186694)])
    (leaf [(515,322797), (2051,4962), (529,56778), (131089,7706), (4129,320513), (18433,2088), (2113537,21978)]))))))
    (node 2 0
    (node 258 0
    (leaf [(266,73575), (274,142916), (290,175278), (322,65600), (386,231908), (1282,47595), (2306,84297), (4354,109198), (8450,181855), (16642,87198), (131330,246908), (1048834,66641)])
    (node 514 49183
    (leaf [(522,205856), (530,10945), (642,82492), (1538,116700), (2562,23859), (4610,166625), (131586,152657), (1049090,14154), (2097666,37365)])
    (node 4098 0
    (leaf [(4106,90909), (4130,114496), (69634,44537)])
    (node 1048578 0
    (leaf [(1048706,14356), (1050626,74750), (3145730,110587)])
    (leaf [(2058,68035), (65570,9649), (8258,132632), (9218,131830), (2228226,18044)])))))
    (node 16 0
    (node 131088 187822
    (leaf [(131096,167675), (131120,67666), (131216,155669), (131600,44384), (133136,171429), (135184,19298), (196624,10788), (1179664,33527), (2228240,54925)])
    (node 24 3054
    (leaf [(56,65237), (152,223939), (536,34084), (1048,29378), (2072,186285), (4120,100761), (65560,151344)])
    (node 528 100584
    (leaf [(8720,159898), (16912,321202)])
    (leaf [(304,109672), (8272,108451), (65616,228538), (400,139049), (67600,12262), (2105360,100217), (3145744,156563)]))))
    (node 64 0
    (node 8256 0
    (leaf [(8264,266573), (8288,105347), (8512,83332), (9280,132190), (10304,341674), (12352,255508), (24640,136641), (73792,191661), (139328,70177), (1056832,250779), (2105408,39201)])
    (node 576 56418
    (leaf [(584,206850), (832,177333), (1600,186955), (16960,57455), (131648,184517), (2097728,95385)])
    (node 16448 0
    (leaf [(16480,44383), (18496,18952), (2113600,59741)])
    (leaf [(4192,213732), (448,65213), (1344,81145), (135232,35694), (1179712,21547)]))))
    (node 32 0
    (node 4128 0
    (leaf [(4136,58657), (4256,208150), (4384,141383), (5152,253915), (6176,22816), (12320,71116), (69664,158336), (135200,124710), (2101280,303646)])
    (node 544 0
    (leaf [(552,124472), (1568,187145), (2592,265332), (8736,201520), (66080,116167), (131616,250161), (1049120,11490)])
    (leaf [(296,57240), (18464,209209), (67616,29903), (24608,107127), (139296,50190), (3145760,138695)])))
    (node 2048 0
    (node 18432 40143
    (leaf [(18440,194579), (18560,147215), (18688,88536), (19456,183188), (22528,115143), (1067008,69098), (2115584,161209)])
    (node 67584 204946
    (leaf [(67712,60257), (67840,203768), (68608,52931), (198656,131289), (2164736,46183)])
    (leaf [(3080,26411), (6152,4122), (1050752,41026), (2103296,65494)])))
    (node 1048576 0
    (node 3145728 0
    (leaf [(3145984,280319), (3146752,96157), (3149824,232013), (3153920,101775), (3162112,341620), (3211264,239367), (3276800,224656)])
    (node 1049600 37053
    (leaf [(1050112,30979), (1057792,25164)])
    (leaf [(1049088,28844), (1114240,66188), (1122304,110796)])))
    (node 2097152 0
    (leaf [(2101376,44530), (2228736,22895), (2106368,1306), (2232320,39142), (2170880,1960)])
    (leaf [(132104,45246), (20736,27411), (73984,13294)]))))))))))))))

private def cuts85_0 : Cuts85 := [
  (12288, 17203, 1, [1060899, 1192016, 1060948, 5255174, 4206666, 5258240]),
  (8448, 21338, 1, [2236706, 4235526, 4204896, 4236546, 6299940, 6824200]),
  (131073, 44005, 1, [658441, 133521, 2246785, 393385, 1245321, 1704129]),
  (524290, 64921, 1, [593958, 3671074, 607490, 1589510, 2625858]),
  (9, 229100, 1, [658441, 589913, 4800521, 233481, 1116425, 1245321]),
  (2056, 164180, 1, [199178, 2617, 18985, 1116425, 658441, 68121]),
  (320, 206099, 1, [328036, 1049413, 67009, 2171204, 328544, 598848, 2171201]),
  (8224, 231070, 1, [41126, 41634, 15008, 2630180, 680096, 4206756, 4731040]),
  (4098, 237592, 1, [20566, 21074, 21251, 4200966, 88074, 1069318, 1071362]),
  (133120, 317950, 1, [658441, 182275, 2246785, 420864, 4410368, 4872192]),
  (66, 228803, 1, [2625858, 2368578, 2368066, 4206666, 6296130, 6424642]),
  (96, 272775, 1, [4204896, 4362336, 4231776, 5242985, 5243744, 1054048]),
  (34, 306391, 1, [2236706, 1049394, 1060899, 1048890, 3154466, 3671074])]

private theorem ok85_0 : valid85 cuts85_0 = true := by decide +kernel

private def covers85_0 (a : ℕ) : Bool := decide (1000000 ≤ Cover24.score a dual85_0 + bonus85 a cuts85_0)

private theorem check85_0_0 : (((arcs24 0).drop 0).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_1 : (((arcs24 0).drop 100).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_2 : (((arcs24 0).drop 200).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_3 : (((arcs24 0).drop 300).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_4 : (((arcs24 0).drop 400).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_5 : (((arcs24 0).drop 500).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_6 : (((arcs24 0).drop 600).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_7 : (((arcs24 0).drop 700).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_8 : (((arcs24 0).drop 800).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_9 : (((arcs24 0).drop 900).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_10 : (((arcs24 0).drop 1000).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_11 : (((arcs24 0).drop 1100).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_12 : (((arcs24 0).drop 1200).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_13 : (((arcs24 0).drop 1300).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_14 : (((arcs24 0).drop 1400).take 100).all covers85_0 = true := by decide +kernel
private theorem check85_0_15 : ((arcs24 0).drop 1500).all covers85_0 = true := by decide +kernel

private theorem cost85_0 : lpCost (lpCap24 (model24 0)) dual85_0.coeff + extraCost85 cuts85_0 < 1000000 * 63 := by
  decide +kernel

theorem forbid85_0 {C : Code} (h : Arc85 (model24 0) C)
    (ha : ∀ w ∈ C, mask w ∈ arcs24 0) : False := by
  apply Cover24.sound85 h ha 1000000 dual85_0 cuts85_0 (goodOfValid85 ok85_0) cost85_0
  change (arcs24 0).all covers85_0 = true
  refine splitDual24 (arcs24 0) 0 _ check85_0_0 ?_
  refine splitDual24 (arcs24 0) 100 _ check85_0_1 ?_
  refine splitDual24 (arcs24 0) 200 _ check85_0_2 ?_
  refine splitDual24 (arcs24 0) 300 _ check85_0_3 ?_
  refine splitDual24 (arcs24 0) 400 _ check85_0_4 ?_
  refine splitDual24 (arcs24 0) 500 _ check85_0_5 ?_
  refine splitDual24 (arcs24 0) 600 _ check85_0_6 ?_
  refine splitDual24 (arcs24 0) 700 _ check85_0_7 ?_
  refine splitDual24 (arcs24 0) 800 _ check85_0_8 ?_
  refine splitDual24 (arcs24 0) 900 _ check85_0_9 ?_
  refine splitDual24 (arcs24 0) 1000 _ check85_0_10 ?_
  refine splitDual24 (arcs24 0) 1100 _ check85_0_11 ?_
  refine splitDual24 (arcs24 0) 1200 _ check85_0_12 ?_
  refine splitDual24 (arcs24 0) 1300 _ check85_0_13 ?_
  refine splitDual24 (arcs24 0) 1400 _ check85_0_14 ?_
  exact check85_0_15

end Rook

end

section
-- Dual85_1


namespace Rook
open Cover24
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option Elab.async false

-- Nonnegative covering weights on point, pair, and triple masks.
private def dual85_1 : Cover24 :=
  (node 1 151917
    (node 17 0
    (leaf [(19,136539), (21,63211), (25,179907), (145,9333), (529,58908), (1041,99081), (2065,24815), (8209,109934), (16401,70960), (32785,14590), (65553,19159), (131089,227289), (262161,18841), (524305,74068), (2097169,12418), (4194321,5474)])
    (node 65 49832
    (leaf [(67,39373), (69,67109), (73,10953), (97,30069), (577,42981), (1089,63128), (2113,70683), (4161,100356), (32833,79267), (65601,112972), (262209,14135), (2097217,14265), (4194369,27058)])
    (node 129 0
    (leaf [(131,38139), (137,104041), (161,5393), (385,103848), (641,86083), (1153,6450), (2177,138884), (4225,33702), (8321,150976), (32897,58301), (131201,93143), (262273,77322), (524417,193097), (4194433,68082)])
    (node 65537 0
    (leaf [(65539,184606), (65541,33958), (65545,115538), (65569,20061), (66561,5161), (67585,207695), (69633,73922), (73729,23365), (98305,91813), (196609,71535), (327681,32535), (589825,125353), (2162689,64483)])
    (node 257 23767
    (leaf [(261,69568), (289,68599), (769,41658), (1281,63729), (4353,73346), (8449,61251), (33025,55731), (262401,109709), (524545,60721), (2097409,16735), (4194561,33893)])
    (node 16385 63274
    (leaf [(16393,27291), (16417,67839), (16897,23701), (17409,80076), (20481,56715), (49153,89909), (147457,62977), (278529,51708), (540673,1618), (2113537,72751), (4210689,33814)])
    (node 5 0
    (leaf [(2053,1016), (131077,45050), (1048581,6756)])
    (leaf [(35,13102), (521,16470), (524297,38936), (1048609,1986), (133121,47051), (2099201,18082), (1052673,7522), (4718593,10990)]))))))))
    (node 256 132434
    (node 16640 44730
    (leaf [(16644,43198), (16648,110283), (16656,15797), (16672,76254), (16768,76974), (17152,39151), (20736,101448), (24832,73165), (82176,2010), (147712,69930), (278784,1796), (540928,118188), (1065216,6000), (2113792,22208), (4210944,6039)])
    (node 258 0
    (leaf [(274,162067), (322,108967), (386,16487), (770,28824), (1282,57191), (2306,185373), (4354,93342), (8450,105806), (33026,54016), (65794,194260), (131330,79558), (262402,7508), (524546,866), (2097410,28747), (4194562,18816)])
    (node 320 52099
    (leaf [(324,62401), (336,6246), (352,48435), (448,21474), (832,12772), (2368,103183), (4416,5891), (8512,80001), (524608,40337), (1048896,632), (2097472,69141), (4194624,75894)])
    (node 264 0
    (leaf [(268,28685), (280,131287), (296,54902), (392,29900), (1288,89069), (2312,46799), (4360,11881), (33032,139185), (65800,132555), (131336,225640), (524552,68914), (4194568,72885)])
    (node 262400 0
    (leaf [(262404,57981), (262416,98664), (262432,53926), (262528,53332), (262912,40275), (263424,244475), (264448,124052), (295168,76432), (327936,55301), (393472,91296), (786688,10067), (2359552,97715)])
    (leaf [(1284,62038), (1296,32990), (66304,55798), (133376,47339), (98560,7914), (2130176,16969), (4325632,44813), (5243136,8052)]))))))
    (node 1048576 0
    (node 3145728 146392
    (leaf [(3145732,86271), (3145760,94037), (3145792,5322), (3146240,12403), (3149824,89663), (3162112,30459), (3178496,3117), (3211264,132369), (3276800,125435), (3407872,62292), (3670016,79162)])
    (node 5242880 172616
    (leaf [(5242882,1358), (5242884,51442), (5242888,83127), (5242912,87186), (5242944,7483), (5243008,81414), (5243392,12809), (5244928,49208), (5246976,79419), (5259264,11288), (5275648,40140)])
    (node 1049088 190606
    (leaf [(1049090,136773), (1049104,96147), (1049152,12927), (1049216,3847), (1053184,52368), (1081856,95010), (1180160,13507), (1573376,57930)])
    (node 1048608 62975
    (leaf [(1048612,75607), (1048616,121812), (1048672,25722), (1049632,159722), (1052704,125764), (1056800,110967), (1114144,105216)])
    (node 1048580 164727
    (leaf [(1048644,19428), (1050628,68761), (1056772,133574), (1310724,101326)])
    (node 1052672 110038
    (leaf [(1052674,44996), (1052800,122491), (1053696,178725), (1183744,96620)])
    (leaf [(1048594,174995), (1049602,151030), (1081352,98623), (1114120,89154), (1056784,131377), (1050752,133128), (1179776,151058), (1057792,114280), (1312768,209822), (1605632,232868), (1638400,178155), (1441792,151243)])))))))
    (node 16384 90478
    (node 16448 37898
    (leaf [(16450,549), (16452,47634), (16456,122191), (16464,38305), (16480,75925), (16960,93988), (18496,98679), (20544,66444), (24640,7253), (81984,2358), (147520,136254), (2113600,58964), (4210752,19010)])
    (node 18432 0
    (leaf [(18434,191161), (18436,100866), (18440,15253), (18464,19252), (18560,84504), (18944,58679), (19456,5792), (26624,95420), (51200,101323), (83968,89877), (149504,94719), (280576,154440), (4212736,80408)])
    (node 540672 0
    (leaf [(540674,79286), (540676,113671), (540680,95454), (540800,56268), (541184,100664), (544768,26967), (548864,259409), (573440,118762), (606208,107580), (671744,20262), (802816,31531), (2637824,56227)])
    (node 17408 0
    (leaf [(17410,142013), (17416,15197), (17424,97367), (17440,89338), (17536,79914), (21504,81064), (25600,131933), (50176,259351), (82944,89638), (148480,15905), (279552,45662)])
    (node 81920 0
    (leaf [(81952,12561), (114688,28921), (4276224,52922)])
    (leaf [(16390,59841), (49184,6384), (20608,11973), (278656,47156), (25088,48116)]))))))
    (node 64 97365
    (node 32832 0
    (leaf [(32836,46935), (32840,76223), (32848,84369), (32960,107446), (33344,65074), (33856,158738), (34880,19578), (36928,54447), (98368,113039), (294976,189582), (557120,154877), (4227136,105763)])
    (node 8256 0
    (leaf [(8258,123415), (8260,86908), (8264,51999), (8272,130209), (8288,56600), (8384,145333), (9280,123649), (10304,1788), (270400,124722), (532544,104882), (4202560,24039)])
    (node 131136 0
    (leaf [(131144,56059), (131152,55549), (131168,10493), (131264,136650), (131648,15072), (132160,80634), (133184,75663), (135232,98187), (393280,108254), (655424,68012), (2228288,70588)])
    (node 262208 0
    (leaf [(262212,7368), (262336,68642), (4456512,57826)])
    (leaf [(196,16970), (2097224,81310), (524384,65665), (1600,51513)])))))
    (node 32768 0
    (node 98304 0
    (leaf [(98306,5044), (98308,189526), (98320,97897), (98336,88193), (98432,193664), (98816,35226), (102400,156397), (106496,158115), (229376,159531), (2195456,81770), (4292608,32655)])
    (node 32772 0
    (leaf [(32780,22847), (36868,26659), (294916,46697), (557060,8548)])
    (node 40960 0
    (leaf [(40962,201907), (40992,549), (41472,40899), (303104,901)])
    (node 4227072 0
    (leaf [(4227074,10113), (4228096,35257), (4358144,7984), (6324224,297391)])
    (node 34816 0
    (leaf [(34832,13021), (35840,1240), (165888,107195)])
    (leaf [(163856,872), (33312,267193), (36992,5214)]))))))
    (node 16 0
    (node 1040 0
    (leaf [(1044,59863), (1072,66600), (1168,121776), (1552,51932), (3088,187814), (5136,74532), (66576,165311), (525328,134007), (2098192,129849), (4195344,106962)])
    (node 2097168 0
    (leaf [(2105360,20198), (2621456,5712), (6291472,46173)])
    (leaf [(28,1194), (4116,343841), (4194328,42936), (560,237624), (4240,5338), (262288,189750), (66064,30746), (133136,183), (196624,2020), (786448,59805)])))
    (node 8 0
    (node 524296 0
    (leaf [(524298,213063), (524300,15556), (524328,58783), (524808,35945), (525320,144878), (526344,192854), (528392,134768), (786440,188389), (2621448,71151), (4718600,84840)])
    (leaf [(2058,23404), (8202,216982), (4108,75583), (552,195549), (262280,235842), (10248,7734), (135176,12871), (2359304,7669), (6291464,265789)]))
    (node 32 0
    (node 544 0
    (leaf [(546,249857), (672,59327), (1568,210867), (2592,81256), (8736,242256), (66080,199346), (131616,68602), (262688,62585), (524832,295753)])
    (node 262176 0
    (leaf [(262304,104999), (263200,106299), (327712,41543)])
    (leaf [(8226,34588), (5152,204), (67616,12470), (133152,186777)])))
    (node 4096 0
    (node 4100 0
    (leaf [(4102,217650), (4228,197198), (5124,96719), (6148,310989), (12292,265235), (69636,28991), (135172,208969), (266244,268915), (528388,92351)])
    (leaf [(12290,61063), (69634,60125), (266368,76689), (528512,1890), (137216,47344)]))
    (node 4194304 0
    (node 6291456 0
    (leaf [(6291458,11668), (6291584,285319), (6292480,58837), (6293504,301286), (6299648,64563), (6356992,171719), (6422528,183792), (6553600,197556), (6815744,199455)])
    (leaf [(4196354,106693), (4202498,147386), (4259968,6257), (4456576,59928), (4327424,57558)]))
    (node 131072 0
    (node 133120 0
    (leaf [(133124,8674), (133632,88221), (134144,232212), (141312,201701), (657408,193108), (2230272,82225)])
    (leaf [(139266,154321), (131712,3362), (655872,15377), (197632,32446)]))
    (node 262144 0
    (node 262272 0
    (leaf [(262274,135294), (262276,66250), (262784,52092), (327808,159053), (2359424,49489)])
    (leaf [(270338,121660), (264704,3119), (335872,24366)]))
    (node 2 0
    (node 8194 0
    (leaf [(8198,57179), (8706,51835), (2105346,131884)])
    (leaf []))
    (leaf [(2162816,659), (68608,264)])))))))))))))))

private def cuts85_1 : Cuts85 := [
  (32832, 21110, 2, [4231235, 35397, 40016, 295110, 827488, 42688, 4620368, 43616, 43329, 1085524, 5283920, 1089612, 42320, 41158, 170064, 4563008, 35153, 41059, 41304, 434368]),
  (2097168, 33494, 3, [3411986, 3219984, 2638100, 2376209, 2263057, 2392344, 2232852, 6424594, 6823960, 2236690, 2180114, 2630673, 2626584, 2196500, 6456336, 6834192, 3408146, 3212308, 6832145]),
  (17, 24004, 2, [4243477, 2376209, 4980761, 2263057, 68121, 196659, 655509, 328241, 344145, 7864337, 3219473, 1638421, 589913, 197653, 4980881, 2197521, 802897, 114737, 198801, 598097, 6832145]),
  (2105344, 37069, 3, [3286020, 3219984, 2367777, 2171204, 2631752, 2173057, 2630180, 6562944, 6823960, 2236690, 2630673, 2368578, 2238498, 2368130, 6825986, 6562056, 3219473, 3285026, 3285060, 3416578, 3416608]),
  (1081344, 31086, 2, [1085482, 3310208, 5935104, 3704836, 1090060, 5283888, 1622112, 3178824, 1085524, 1085636, 1089612, 3179076, 5279840, 1085588, 1090116, 1605736, 3310144, 3702824, 5283936, 5410880]),
  (4194320, 62504, 3, [5243030, 5283888, 4243477, 4213328, 4980761, 4620368, 4194876, 6424594, 6823960, 4202586, 4220048, 4197395, 4458128, 4328496, 6554648, 6834192, 5283920, 5243029, 5244560, 5246000, 6309905, 6832145]),
  (4202496, 66122, 3, [5283888, 5258240, 4219148, 4204896, 4530368, 4810752, 4206756, 6562944, 6823960, 4202586, 4220048, 4236546, 4730890, 4300806, 6365314, 6562056, 5270528, 5255178, 5283936]),
  (160, 66467, 3, [5439648, 1051812, 20904, 4195745, 41123, 574624, 4206756, 10914, 656040, 157856, 393385, 330144, 786604, 364704, 303776, 938, 1068192, 1310892, 1380512, 5308577]),
  (4104, 75780, 3, [1085482, 3215496, 20904, 4215817, 145672, 12441, 6426664, 37916, 202764, 610314, 233481, 562440, 2626584, 4730890, 667660, 23564, 1118345, 1052970, 3675144, 5771274]),
  (8448, 58202, 2, [2367777, 4219148, 4204896, 2171204, 145672, 369408, 419072, 221442, 108801, 223488, 6562056, 221504, 286985, 336642, 352576, 26889, 10569, 352513, 25354, 274691]),
  (260, 32515, 2, [2638100, 787205, 4219148, 2171204, 5245189, 1049428, 592140, 2376004, 4212997, 853, 1376524, 5243660, 5505796, 1048917, 1067269, 1327428]),
  (2098176, 81729, 3, [3286020, 3671074, 2245665, 2167873, 2376840, 2262088, 2364452, 6390786, 6562944, 2180114, 2630673, 2368578, 2626584, 2196500, 6554648, 6358145, 3286080, 3212308, 3675152, 3687456, 6300690]),
  (768, 35223, 2, [37761, 787205, 676608, 4195266, 5292800, 1049428, 394128, 4244288, 21251, 853, 1442562, 5243654, 5505796, 1049425, 1065731, 1098560]),
  (258, 58178, 2, [4195266, 2625858, 4851970, 2195842, 301314, 2362, 197386, 938, 16842, 7373058, 5244170, 1085706, 114954, 2392450, 4849930, 14602, 49602, 34122, 360714, 395530, 524650, 5243658]),
  (36864, 90701, 3, [1085482, 5935104, 37761, 4231235, 40016, 301314, 4232736, 823428, 37916, 233481, 562440, 626880, 236032, 364704, 105476, 37013, 1085706, 1151136, 1282560, 5279750, 5410880]),
  (131584, 92759, 3, [3310208, 1442310, 2245186, 676608, 198224, 197386, 2232852, 394800, 656040, 658112, 394128, 444928, 236032, 657932, 199216, 673312, 1442562, 1219072, 1706500, 3310144]),
  (1048584, 50108, 2, [1085482, 5570572, 1090060, 3409960, 3215496, 5244426, 1114889, 3178824, 1053964, 1054988, 1085706, 1376524, 3150120, 5243660, 1147656, 1575436, 3244296, 3244552, 3408168, 5243658]),
  (65540, 98519, 3, [5570572, 1638452, 327781, 2171204, 199685, 328966, 6359076, 602118, 202764, 592140, 98396, 630789, 2196500, 4300806, 105476, 208964, 1376524, 1114165, 3244052, 5349380]),
  (4195328, 99393, 3, [5244426, 5258240, 4195745, 4215817, 4441088, 4588808, 4232736, 6390786, 6562944, 4220048, 4197395, 4236546, 4458128, 4328496, 6456336, 6358145, 5244170, 7349264, 5244560, 5246000, 5266432, 6300690, 6374401]),
  (262656, 102737, 3, [1442310, 6031872, 787205, 2376209, 369408, 812544, 6586884, 363040, 394800, 394128, 444928, 264835, 4458128, 2368130, 303776, 328241, 1853952, 395936, 1311494, 3408514, 5505680, 7602704]),
  (2097216, 44083, 2, [2245186, 2625858, 2171204, 2167873, 3424324, 3670593, 2368578, 2232641, 2376004, 2638401, 3286080, 3154500, 3277380, 3277121, 3285060, 3424576, 3686465]),
  (2560, 106337, 3, [1055376, 6031872, 35397, 4213328, 27146, 68121, 4200966, 363040, 10914, 658112, 444928, 264835, 236032, 657932, 133674, 43616, 1051281, 395936, 1219072, 1706500, 5786112]),
  (640, 108081, 3, [3310208, 1055376, 37761, 4195266, 525961, 42688, 6820480, 10914, 656040, 658112, 394128, 264835, 4458128, 2368130, 788128, 938, 1213120, 1442464, 1313440, 395936, 1053329, 3408514, 5505680]),
  (2097154, 114428, 3, [3671074, 3411986, 2245186, 2625858, 2195842, 2640002, 2167330, 6390786, 6424594, 2236690, 2180114, 2368578, 2238498, 2368130, 6365314, 6455362, 3687426, 7341074, 3285026, 3412226, 3416578, 6300690, 6422850]),
  (524292, 118891, 3, [3704836, 1638452, 2638100, 787205, 679942, 655509, 2630180, 602118, 823428, 592140, 835596, 630789, 786604, 657932, 667660, 790790, 1638421, 626700, 1575436, 1835052, 3688452]),
  (66, 100911, 2, [4231235, 2245186, 4195266, 2625858, 655466, 295110, 393299, 794691, 786627, 540874, 6455362, 786755, 180291, 663650, 671811, 655683, 49347, 49602, 41059, 155718, 540867]),
  (1048592, 71624, 2, [1055376, 5243030, 1638452, 5283888, 3411986, 3219984, 1048883, 1060945, 7342097, 7864337, 3219473, 5243027, 3150353, 5242933, 1056819, 1060883, 1060914, 1114165, 5243029, 5245488]),
  (12, 132285, 3, [5570572, 1090060, 18540, 4219148, 1436, 139468, 4194876, 37916, 202764, 592140, 835596, 98396, 786604, 657932, 528540, 23564, 1089612, 1150988, 1609740, 1642508, 21772, 626700, 1051180, 1575436, 1835052, 5505292]),
  (65600, 115830, 2, [327781, 217184, 2171204, 2167873, 198224, 4530368, 197064, 99776, 329152, 345168, 208964, 67009, 221504, 230976, 352576, 197953, 214336, 352321, 107328, 345408, 2171201, 4440128]),
  (16400, 124267, 2, [2638100, 4243477, 4213328, 2376209, 116784, 807056, 614480, 376912, 345168, 311696, 6834192, 344145, 543056, 807952, 803152, 51536, 51473, 802897, 23632, 311632, 542000, 4212817]),
  (33, 69905, 2, [2367777, 327781, 4195745, 2245665, 5242985, 1073189, 393385, 2179361, 24677, 4194665, 1245345, 5308453, 5243045, 1048937, 1073249, 1130785, 5308577]),
  (4210688, 92088, 2, [4219148, 4243477, 4213328, 4215817, 5292800, 5263552, 4220048, 4244288, 4214977, 4212997, 5270528, 5264896, 5265920, 5259457, 5261569, 5266432, 5292352]),
  (786432, 12544, 1, [787205, 786604, 786744, 787760, 4980881, 4980761, 4981001]),
  (33280, 23344, 1, [3310208, 6586884, 3179076, 5292800, 1090060, 1090116, 3244552, 3310144, 5280260]),
  (135168, 26137, 1, [3281153, 1454112, 6426664, 5378144, 5935104, 1192032, 5410880, 5642240]),
  (327680, 17084, 1, [327781, 364704, 339971, 340097, 4530368, 4563008, 4522177]),
  (2052, 33334, 1, [3704836, 6359076, 3164196, 5245189, 1051812, 1068068, 3278980]),
  (1310720, 24768, 1, [1311536, 3411986, 1333504, 3412256, 3409960, 1454112, 1380512, 3408168, 3412226]),
  (1050624, 26848, 1, [3704836, 3164196, 3164289, 1051812, 1100320, 3409960, 1068068]),
  (2162688, 41884, 1, [2167330, 3215496, 3219984, 3227936, 3211793, 3215489, 3244552]),
  (8193, 27800, 1, [2367777, 41123, 43267, 108801, 339971, 2173057]),
  (12, 16896, 1, [1089612, 1090060, 4219148, 835596, 1376524, 5570572]),
  (73728, 33440, 1, [369408, 4530368, 4563008, 336642, 4300806, 2171204, 107328]),
  (4195328, 18812, 1, [5244170, 5244426, 4215817, 5258240, 5270528, 4197395]),
  (1056768, 39829, 1, [1454112, 5255264, 1060945, 5258240, 7610432, 5283888, 1061968, 1192032, 5255178, 5283936]),
  (2113536, 43288, 1, [2376840, 2638984, 6439296, 7357568, 3164289, 2245665, 7422976, 6308993]),
  (2050, 47941, 1, [789514, 27651, 27146, 2640002, 673798, 52230, 551938]),
  (1048578, 46327, 1, [1442310, 5243654, 1066246, 5243030, 7471362, 5244426, 1049878, 1311494, 5283846]),
  (4098, 71618, 1, [1085482, 2167330, 3150114, 3411986, 1069571, 1052970, 1060914, 3412226, 7868418]),
  (262160, 44851, 1, [807056, 4980761, 4980881, 807952, 4458128, 2376209, 282769]),
  (69632, 24964, 1, [1644032, 2167873, 1659904, 3215496, 626880, 3215489]),
  (16386, 46668, 1, [2245186, 27146, 24778, 2640002, 540874, 679942]),
  (272, 48195, 1, [2638100, 1436, 50576, 311696, 787760, 2392344]),
  (20, 84485, 1, [1638452, 4194876, 5242933, 5243030, 1049428, 1049365, 1049654, 1114165, 5243029]),
  (10240, 57011, 1, [2238498, 4204896, 2238536, 14602, 145672, 2631752, 145728]),
  (524352, 53218, 1, [2625858, 2631752, 655466, 526680, 667728, 657744]),
  (262400, 90299, 1, [301314, 2392450, 330144, 328966, 336642, 369408, 377096, 360714, 379136]),
  (524800, 94823, 1, [3670593, 1644032, 6820480, 5788160, 6031872, 5786112, 5833224]),
  (32784, 62047, 1, [2196500, 4243477, 2197521, 52272, 116784, 2263057, 114737]),
  (72, 59873, 1, [18540, 655466, 24778, 540874, 139468, 2631752]),
  (33792, 80796, 1, [40016, 42320, 2262088, 230976, 42688, 699392, 173136]),
  (4194306, 37047, 1, [5243027, 5243030, 4195266, 5244170, 5244426, 4202586, 5243658]),
  (2049, 64508, 1, [35397, 199685, 3161, 134217, 68121, 2263057]),
  (294912, 87670, 1, [369408, 377096, 301314, 2392450, 434186, 2392344, 360714, 2392386]),
  (65540, 39806, 1, [1376524, 5570572, 327781, 98396, 1638421, 1638452, 1114165]),
  (3, 71792, 1, [4231235, 339971, 41123, 786627, 794691, 4784259, 24771]),
  (2304, 75270, 1, [4204896, 4851970, 526680, 2362, 145672, 657744]),
  (36, 108592, 1, [4206756, 2630180, 6359076, 4194876, 6296100]),
  (4128, 109449, 1, [4206756, 4232736, 6296100, 2364452, 6426664]),
  (4608, 123498, 1, [2167330, 2232852, 6296100, 6820480, 4200966]),
  (130, 95436, 1, [295110, 41158, 2368130, 4195266, 2195842, 2392450, 262598]),
  (4194320, 51468, 1, [5283888, 5283920, 4243477, 5243027, 5243030, 4220048, 5243029]),
  (4194308, 134836, 1, [4194876, 4200966, 6296100, 6586884, 6359076, 7340564]),
  (2097168, 55698, 1, [3408146, 3411986, 2376209, 3219473, 3219984, 2180114, 3211793]),
  (81920, 95527, 1, [217184, 116784, 345168, 376912, 351232, 4441088, 377152]),
  (24, 130291, 1, [1436, 1370, 2392344, 786744, 2362, 327834, 263450]),
  (2097184, 139248, 1, [2364452, 6359076, 6296100, 2167330, 6426664]),
  (1032, 114107, 1, [525961, 1689, 2626584, 4215817, 2376840, 2638984, 542217]),
  (34816, 116295, 1, [35397, 236032, 2197521, 2263057, 40016, 170064, 2263105]),
  (65538, 149772, 1, [339971, 90131, 4784259, 98467, 196659, 327834, 65955]),
  (67584, 157788, 1, [116784, 641280, 351232, 4410368, 593040, 4810752, 609296, 642048, 2181137, 4279297]),
  (4202496, 71563, 1, [5258240, 5270528, 4204896, 5283888, 5283920, 4236546, 5283936]),
  (4198400, 186938, 1, [4232736, 6820480, 6296100, 4206756, 6426664]),
  (8320, 179076, 1, [237712, 24723, 41123, 2173057, 340097, 12441, 73875, 78017]),
  (532480, 183752, 1, [699392, 667728, 565321, 2631752, 663650, 827488, 696392]),
  (2097156, 197442, 1, [2630180, 2364452, 6296100, 2232852, 6586884]),
  (263168, 189475, 1, [789514, 351232, 281792, 807952, 812544, 2376840, 279820, 805896, 806016, 808192]),
  (262176, 90976, 1, [1450080, 1454112, 1313064, 3409960, 2367777, 393385, 3408168]),
  (131088, 208830, 1, [198224, 140624, 4620368, 170064, 237712, 667728, 173136, 196693, 237648]),
  (131080, 216563, 1, [655466, 688201, 139468, 2238536, 434186, 2262088, 172106, 696392, 2236744, 4325706]),
  (524416, 233043, 1, [805056, 807056, 574624, 2638984, 593040, 2640002, 543888, 803984, 806016, 2638977, 4735121]),
  (2080, 102307, 1, [1313064, 3409960, 1051812, 1068192, 18540, 396384, 1068068]),
  (160, 106129, 1, [1051812, 1068192, 4195745, 330144, 1245345, 5439648, 5308577]),
  (2098176, 110529, 1, [3286020, 3286080, 2245665, 3671074, 3687426, 2630673, 3687456]),
  (528384, 112396, 1, [1740864, 5935104, 676608, 562440, 1644032, 1659904, 1594880]),
  (4104, 116504, 1, [1118345, 3215496, 1085482, 1085706, 20904, 610314, 1052970]),
  (131104, 160687, 1, [1245345, 5439648, 217184, 157856, 1450080, 1454112, 1192032])]

private theorem ok85_1 : valid85 cuts85_1 = true := by decide +kernel

private def covers85_1 (a : ℕ) : Bool := decide (1000000 ≤ Cover24.score a dual85_1 + bonus85 a cuts85_1)

private theorem check85_1_0 : (((arcs24 1).drop 0).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_1 : (((arcs24 1).drop 100).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_2 : (((arcs24 1).drop 200).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_3 : (((arcs24 1).drop 300).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_4 : (((arcs24 1).drop 400).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_5 : (((arcs24 1).drop 500).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_6 : (((arcs24 1).drop 600).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_7 : (((arcs24 1).drop 700).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_8 : (((arcs24 1).drop 800).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_9 : (((arcs24 1).drop 900).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_10 : (((arcs24 1).drop 1000).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_11 : (((arcs24 1).drop 1100).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_12 : (((arcs24 1).drop 1200).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_13 : (((arcs24 1).drop 1300).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_14 : (((arcs24 1).drop 1400).take 100).all covers85_1 = true := by decide +kernel
private theorem check85_1_15 : ((arcs24 1).drop 1500).all covers85_1 = true := by decide +kernel

private theorem cost85_1 : lpCost (lpCap24 (model24 1)) dual85_1.coeff + extraCost85 cuts85_1 < 1000000 * 63 := by
  decide +kernel

theorem forbid85_1 {C : Code} (h : Arc85 (model24 1) C)
    (ha : ∀ w ∈ C, mask w ∈ arcs24 1) : False := by
  apply Cover24.sound85 h ha 1000000 dual85_1 cuts85_1 (goodOfValid85 ok85_1) cost85_1
  change (arcs24 1).all covers85_1 = true
  refine splitDual24 (arcs24 1) 0 _ check85_1_0 ?_
  refine splitDual24 (arcs24 1) 100 _ check85_1_1 ?_
  refine splitDual24 (arcs24 1) 200 _ check85_1_2 ?_
  refine splitDual24 (arcs24 1) 300 _ check85_1_3 ?_
  refine splitDual24 (arcs24 1) 400 _ check85_1_4 ?_
  refine splitDual24 (arcs24 1) 500 _ check85_1_5 ?_
  refine splitDual24 (arcs24 1) 600 _ check85_1_6 ?_
  refine splitDual24 (arcs24 1) 700 _ check85_1_7 ?_
  refine splitDual24 (arcs24 1) 800 _ check85_1_8 ?_
  refine splitDual24 (arcs24 1) 900 _ check85_1_9 ?_
  refine splitDual24 (arcs24 1) 1000 _ check85_1_10 ?_
  refine splitDual24 (arcs24 1) 1100 _ check85_1_11 ?_
  refine splitDual24 (arcs24 1) 1200 _ check85_1_12 ?_
  refine splitDual24 (arcs24 1) 1300 _ check85_1_13 ?_
  refine splitDual24 (arcs24 1) 1400 _ check85_1_14 ?_
  exact check85_1_15

end Rook

end

section
-- Dual85_2



namespace Rook
open Cover24
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option Elab.async false

-- Nonnegative covering weights on point, pair, and triple masks.
private def dual85_2 : Cover24 :=
  (node 16384 64910
    (node 16416 46927
    (leaf [(16418,11157), (16424,58139), (16432,44152), (16480,93492), (16544,130106), (16928,57778), (17440,38890), (18464,26814), (20512,178693), (24608,41), (49184,16724), (81952,74158), (278560,41329), (540704,14836), (1064992,8606), (2113568,85704)])
    (node 16640 17831
    (leaf [(16642,64395), (16648,81297), (16656,70298), (16704,229766), (16768,25262), (17152,54864), (17664,168533), (18688,141430), (24832,91372), (49408,141945), (82176,153702), (278784,211909), (540928,9608), (1065216,6321), (2113792,12217), (4210944,207835)])
    (node 16385 107315
    (leaf [(16387,62763), (16389,93025), (16393,54791), (16401,3215), (16513,44550), (16897,33047), (17409,45811), (18433,3000), (20481,40627), (147457,23793), (278529,65722), (1064961,50853), (2113537,109992)])
    (node 49152 14205
    (leaf [(49154,61280), (49156,19194), (49168,72097), (49216,48754), (49280,17127), (50176,31592), (51200,44467), (57344,60674), (114688,63971), (180224,12072), (311296,178799), (1097728,3560), (4243456,95660)])
    (node 147456 0
    (leaf [(147458,92910), (147520,234839), (147584,64142), (147968,32536), (148480,189069), (149504,208635), (151552,77258), (409600,52632), (671744,40707), (2244608,3174), (4341760,103173)])
    (node 278528 0
    (leaf [(278530,11898), (278532,102008), (278544,75483), (279040,108044), (280576,53158), (282624,30227), (286720,8071), (802816,73580), (1327104,3770)])
    (node 16386 0
    (leaf [(18434,18603), (20482,117070), (1064962,61298)])
    (leaf [(18436,117035), (1064976,74080), (18496,165), (1065024,38338), (4210816,88054), (25088,58088), (6307840,66320)]))))))))
    (node 1048576 0
    (node 1048578 9691
    (leaf [(1048582,37545), (1048586,149319), (1048594,11551), (1048610,60363), (1048642,46248), (1049090,127489), (1049602,6189), (1050626,57522), (1052674,2), (1056770,50890), (1081346,93718), (1114114,36308), (1179650,73140), (1310722,1817), (3145730,101433), (5242882,129001)])
    (node 1048640 0
    (leaf [(1048644,134986), (1048656,56006), (1048672,79398), (1048768,161958), (1049152,64390), (1049664,21187), (1052736,29052), (1056832,60103), (1081408,62072), (1114176,165875), (1179712,16965), (1572928,57822), (3145792,64722), (5242944,131669)])
    (node 1056768 0
    (leaf [(1056769,127813), (1056772,129940), (1056776,2722), (1056784,144069), (1056800,1466), (1056896,90949), (1057792,128003), (1089536,16791), (1122304,128768), (1187840,79096), (1318912,226887), (3153920,134732), (5251072,59263)])
    (node 1114112 0
    (leaf [(1114113,71087), (1114116,13568), (1114120,112837), (1114128,55227), (1114624,69764), (1115136,6516), (1116160,148347), (1118208,206739), (1146880,52686), (1376256,82002), (3211264,131501), (5308416,163981)])
    (node 1048592 0
    (leaf [(1048596,208476), (1048624,130551), (1048848,121046), (1049104,154136), (1050640,34707), (1052688,17653), (1081360,52548), (1572880,32168), (3145744,101318), (5242896,10182)])
    (node 3145728 83743
    (leaf [(3145729,22672), (3145984,38305), (3146240,108861), (3146752,170322), (3149824,91723), (3670016,42202), (7340032,10196)])
    (node 1048577 0
    (leaf [(1048585,79358), (1048609,15496), (1048705,43899), (1048833,97623), (1081345,20968)])
    (leaf [(1082368,19249)]))))))))
    (node 32 8152
    (node 160 61968
    (leaf [(162,248906), (164,65579), (168,47140), (176,4147), (224,74183), (672,151173), (1184,37845), (4256,242005), (8352,15894), (65696,105474), (131232,67636), (262304,166726), (524448,97560), (2097312,100869)])
    (node 33 206579
    (leaf [(37,13481), (41,29167), (49,52813), (289,50550), (1057,13657), (2081,10080), (4129,3971), (8225,55581), (262177,65102), (524321,9516), (2097185,22588), (4194337,15840)])
    (node 32800 0
    (leaf [(32802,115599), (32804,47911), (32808,133193), (32864,36067), (33056,109355), (33312,34735), (33824,138327), (36896,38138), (40992,59026), (163872,71351), (294944,31951), (557088,55444), (2129952,103638)])
    (node 2080 0
    (leaf [(2082,224993), (2084,67863), (2088,96322), (2096,104390), (2592,136483), (3104,108399), (6176,55449), (133152,65723), (264224,214782), (526368,163019), (2099232,1345)])
    (node 4128 0
    (leaf [(4132,106005), (4144,69438), (4192,110806), (69664,12012), (135200,54081), (528416,66904), (4198432,172964)])
    (leaf [(1058,7707), (65572,61068), (552,103025), (1072,108942), (524336,30602), (262240,43158), (8736,44683), (327712,3000), (4718624,136818), (6291488,3875)]))))))
    (node 32768 89916
    (node 32769 140648
    (leaf [(32771,2244), (32773,3147), (32833,93155), (32897,38332), (33025,40545), (33793,47185), (34817,7485), (36865,20192), (98305,110771), (163841,14725), (294913,73596), (557057,63120), (4227073,25337)])
    (node 32776 15888
    (leaf [(32778,122337), (32780,174476), (32792,188150), (32840,66709), (32904,39391), (33032,81423), (33800,216045), (34824,70338), (36872,200090), (40968,169032), (163848,43334), (2129928,57330), (4227080,110471)])
    (node 557056 916
    (leaf [(557060,153866), (557072,194963), (557120,60739), (558080,86615), (559104,26799), (561152,244727), (565248,17498), (688128,185389), (819200,6366), (2654208,13074), (4751360,51736)])
    (node 33792 0
    (leaf [(33794,63531), (33856,36335), (33920,26779), (34304,80660), (35840,67504), (164864,53664), (2130944,27658), (4228096,31888)])
    (leaf [(33028,112068), (98308,93903), (294928,5602), (294976,90104), (41472,28410), (164352,65291), (6324224,52302)])))))
    (node 1 0
    (node 257 0
    (leaf [(261,88298), (265,41475), (273,190676), (321,42939), (385,33618), (2305,191753), (8449,17192), (262401,130612), (524545,273038), (4194561,4904)])
    (node 129 0
    (leaf [(193,207054), (641,64322), (1153,45004), (4225,169500), (65665,66887), (131201,319215), (524417,157060), (4194433,24444)])
    (node 9 0
    (leaf [(11,221648), (13,118682), (521,2192), (1033,164907), (2057,294136), (131081,154758)])
    (node 4194305 0
    (leaf [(4194369,23149), (4456449,69885), (6291457,2170)])
    (leaf [(515,54861), (21,2428), (1029,115601), (4609,139858), (135169,11621)])))))
    (node 512 0
    (node 8704 0
    (leaf [(8706,184286), (8768,41327), (8960,194120), (9728,92920), (10752,123158), (12800,62039), (74240,15408), (532992,18471)])
    (node 131584 0
    (leaf [(131588,31858), (131648,26040), (131712,8700), (131840,18268), (132608,12710), (197120,32539), (393728,128907), (2228736,201021)])
    (node 1536 0
    (leaf [(1544,8068), (1552,53682), (1600,51060), (263680,126154)])
    (leaf [(2097668,23073), (526848,112971), (4260352,6201), (4719104,102596)]))))
    (node 2 0
    (node 4098 0
    (leaf [(4106,279731), (4114,33909), (4354,78789), (5122,79057), (6146,186961), (12290,4125), (69634,193059), (135170,100567), (2101250,55758), (4198402,42574)])
    (node 6 0
    (leaf [(2054,2322), (65542,111859), (262150,73489)])
    (node 66 0
    (leaf [(194,23890), (2114,17755), (262210,102763)])
    (node 1026 0
    (leaf [(1154,11445), (66562,43685), (2098178,15003)])
    (leaf [(524306,33775), (655362,97516)])))))
    (node 4194304 0
    (node 6291456 0
    (leaf [(6291464,181862), (6291472,87104), (6291520,151510), (6293504,42968), (6295552,133234), (6299648,29892), (6422528,168944), (6553600,70555)])
    (node 4718592 0
    (leaf [(4718608,51198), (4718656,9029), (4718848,53295), (4719616,126818), (4720640,31390), (4726784,91755), (4784128,250382)])
    (leaf [(4196356,73974), (4202500,6183), (4195344,19545), (4199424,101174), (4327424,56886)])))
    (node 16 0
    (node 1040 0
    (leaf [(1048,47707), (1104,13733), (1168,103481), (1296,304520), (3088,104346), (9232,32698), (263184,74688), (525328,93577), (2098192,238096)])
    (leaf [(65556,230013), (65560,15358), (262168,16742), (131152,27125), (524432,1438), (8464,23688), (133136,72825)]))
    (node 262144 0
    (node 262208 0
    (leaf [(262212,24841), (262216,78818), (262336,236403), (266304,64325), (270400,171940), (327744,88581), (393280,163614), (786496,112400), (2359360,17081)])
    (leaf [(266244,39865), (327684,92509), (393224,8091), (2359424,27162), (2359552,40979)]))
    (node 4 0
    (node 2052 0
    (leaf [(2060,28623), (6148,106172), (10244,204619), (2099204,43917)])
    (node 65540 0
    (leaf [(65548,25704), (65668,136288), (66564,98102), (589828,113658)])
    (leaf [(655364,123082)])))
    (node 256 0
    (leaf [(2097416,30730), (4416,25036), (8576,25093), (6400,18551), (2621696,38232)])
    (node 2048 0
    (node 2056 0
    (leaf [(10248,26462), (67592,1320), (526344,10029)])
    (leaf [(526400,145893)]))
    (node 128 0
    (leaf [(8320,2361), (525440,58262), (139392,33999)])
    (leaf [(69696,20052), (200704,3250)])))))))))))))))

private def cuts85_2 : Cuts85 := [
  (524296, 2623, 3, [524714, 2760968, 2689160, 917545, 4728904, 525641, 852042, 720924, 536602, 7078920, 4719768, 4720684, 622668, 4751386, 4980809, 624652, 823336, 559180, 4719753, 5014536, 6856712]),
  (16400, 7367, 3, [413720, 2376209, 5263408, 182352, 2769936, 6340880, 1067029, 20817, 1068080, 20016, 1069392, 149040, 3195152, 1097809, 544817, 25392, 4739120, 573521, 319536, 7618576, 287312, 1229840, 1105968, 17969, 278581, 152848, 3424276, 2147345, 150064, 52241, 182320, 288272, 704560, 1067057, 1098800, 1106960, 1359920]),
  (2228224, 3772, 3, [2760968, 2230420, 2769936, 2232594, 6424896, 2755104, 3276937, 2245186, 3286080, 6423052, 2236578, 3285122, 2236996, 7996416, 2245665, 6949376, 7487490, 3293249, 3279376, 3280914, 2244929, 3277330, 6439170, 3293313, 6963456]),
  (9, 17401, 3, [917545, 1581, 525641, 6297, 2180105, 4474889, 795, 4194507, 2232841, 3178761, 6555657, 151565, 294939, 163917, 4195497, 295689, 213005, 3276937, 24619, 20555, 16669, 213033, 393545, 344105, 1212489, 25865, 2244873, 6307977]),
  (8200, 9566, 3, [2760968, 13896, 4728904, 221256, 2171402, 536602, 108568, 1224712, 1059081, 1122315, 1058072, 3154185, 7349256, 2139145, 12841, 1124376, 143912, 567305, 2138633, 12331, 1058857, 7348234]),
  (532480, 2046, 2, [2760968, 535170, 4728904, 2662544, 536602, 698372, 827905, 4727556, 712708, 666116, 567305, 698880, 565889, 4729348, 6856712]),
  (526336, 9575, 3, [2689160, 4726272, 543873, 4728904, 535170, 2657344, 542818, 2656800, 628738, 3673152, 4852228, 530476, 542884, 567305, 4720684, 1583172, 698880, 559204, 527012, 530473, 559180, 575584, 576513, 666116, 4729348]),
  (24576, 21687, 3, [221256, 25392, 26115, 4317696, 25880, 1205376, 942082, 5595136, 4219296, 1171460, 811073, 58497, 4251688, 1106960, 319536, 419072, 24619, 1073187, 25125, 1105925, 287312, 5529856, 353024, 417888, 712708, 1466370, 122889, 189568, 25865, 1138693, 156256, 25349, 122885, 188576, 286817, 352513, 1073537, 1105968, 1238016, 1368096]),
  (129, 25194, 3, [543873, 4215425, 469, 110721, 4194507, 6297, 1638785, 1573041, 197765, 1251, 819841, 164483, 393603, 58497, 164997, 4719753, 5046401, 20869, 295121, 2146497, 525465, 4195497, 295089, 3221, 524977]),
  (4718592, 50929, 4, [4726272, 4728904, 4816976, 4718772, 5768450, 7094400, 7078920, 4727556, 5046401, 6881808, 5779460, 4719768, 4743552, 5025792, 5767265, 4852228, 4883712, 6094852, 4882472, 5767489, 4724769, 4720684, 4883200, 6963232, 4771842, 5963778, 4933632, 4739120, 6849088, 4751386, 4980809, 5062657, 6963456, 5771312, 5779458, 7868448, 4718945, 4784772, 6948896, 4898818, 7996416, 4719753, 4729348, 4737057, 4751404, 4752897, 4868128, 4882444, 4917252, 5014536, 5038080]),
  (139264, 16317, 3, [207232, 2760968, 403552, 221256, 1224712, 698372, 1205376, 942082, 3286080, 1974274, 2236578, 3285122, 419072, 172704, 1452544, 417888, 712708, 1466370, 189056, 189568, 698880, 1254016, 156256, 141984, 156166, 188576, 188960, 221700, 403008, 1189440, 1238016, 1452096]),
  (147456, 29674, 3, [413720, 1205376, 2245186, 942082, 182352, 712708, 2769936, 221256, 3293249, 4341928, 412288, 151565, 410784, 213005, 150148, 411653, 149040, 156166, 6439048, 148304, 147555, 2245665, 213033, 419072, 3293313, 150064, 148101, 156256, 188456, 188576, 188960, 189056, 189568, 221700, 410117]),
  (2080, 37107, 3, [7520, 1378344, 10294, 202800, 542818, 4409376, 403552, 2165026, 1058851, 35624, 530476, 4197665, 6293793, 4724769, 4720684, 297060, 4261940, 11048, 2278, 34867, 305185, 2132257, 333984, 1058857, 559204, 43045, 100390, 346152, 530473, 4196397, 4200485, 6359076]),
  (9, 33749, 3, [1581, 917545, 2180105, 4194507, 795, 3276937, 6297, 525641, 6555657, 151565, 18461, 393993, 294939, 1212489, 4719753, 20555, 24619, 4474889, 163917, 295689, 4980809, 4195497, 2134153, 2232841, 393545, 53321, 2146441]),
  (557056, 38688, 3, [820354, 3707136, 4816976, 2657344, 688178, 2656800, 628738, 2662544, 1671185, 573828, 4883712, 819841, 578816, 689665, 565889, 4883200, 4771842, 6849088, 622980, 4751386, 573521, 643073, 581761, 2659336, 1671425, 4898818, 622617, 689409, 2658592, 2670880, 4752129, 4752897, 4767792, 6848800, 6853632, 6857216, 6864912]),
  (67584, 23244, 3, [207232, 2689160, 628738, 2165026, 1378344, 108568, 1133824, 202800, 1386498, 4933632, 1251344, 1644548, 116748, 4917252, 100390, 116776, 1124376, 346152, 1394720, 4409376, 333830, 4261940, 3213324, 624652, 641028, 1394692, 2164900, 6359076]),
  (8704, 18027, 3, [13896, 535170, 2171402, 25392, 26115, 4317696, 306688, 827905, 537345, 3187232, 4205316, 2892352, 2236996, 406272, 6824512, 1058310, 25125, 4727556, 287312, 1452544, 666116, 288272, 189056, 698880, 2138633, 156166, 188960]),
  (2052, 79099, 4, [4593668, 2230420, 10294, 19206, 1054796, 101636, 72836, 6294028, 11525, 4270086, 3410436, 6534, 2132236, 2362404, 1067029, 4852228, 530476, 1060356, 542884, 1050653, 150148, 411653, 4720684, 641028, 1583172, 297060, 698372, 313350, 4261940, 2278, 3221, 44037, 624652, 1329158, 3409988, 1394692, 18461, 4205316, 739332, 559204, 1644548, 2229, 3237, 6533, 18485, 19108, 43045, 51238, 100390, 116772, 182277, 296997, 298020, 333860, 527012, 575524, 666116, 2133028, 4200485]),
  (8208, 27099, 3, [2662544, 340048, 2368530, 536602, 11472, 108568, 25392, 1351728, 12720, 25880, 1057488, 1058072, 1106960, 319536, 1061264, 10928, 287312, 1059920, 1124376, 288272, 1057456, 320528, 1058000, 1058900, 1105968]),
  (131328, 27261, 3, [164248, 2760968, 207232, 170241, 721666, 393603, 2232594, 6424896, 197968, 406272, 394056, 4883200, 6439170, 148304, 135939, 6963456, 152848, 185600, 180616, 393993, 2244873, 2244929, 4866306]),
  (131584, 93638, 4, [919044, 721666, 2245186, 4358728, 1442448, 143912, 406272, 4391556, 2232841, 2236996, 5441024, 394056, 197288, 218624, 1212931, 4852228, 412288, 7475712, 183040, 1180291, 689665, 150148, 4883200, 174624, 3279376, 149040, 2755104, 156166, 165472, 148304, 135939, 2232865, 141984, 1214016, 1222144, 164483, 6423052, 698880, 150064, 1452544, 148227, 149025, 152321, 153120, 156256, 164617, 172704, 180739, 180832, 180993, 182816, 188960, 189952, 217632, 403008, 410117, 688897, 1189440, 4344576, 4375296, 6949376]),
  (8704, 87770, 4, [2171402, 26115, 4317696, 535170, 13896, 306688, 1385216, 143912, 406272, 2892352, 4727556, 2236996, 25312, 537345, 1060356, 3154465, 565889, 174624, 5255744, 827905, 2138633, 10928, 25392, 25349, 156166, 11048, 4236808, 1061472, 287312, 5317124, 7348740, 141984, 12931, 1222144, 1057456, 4205316, 1059376, 3187201, 698880, 1060368, 1127040, 1452544, 1057411, 2138657, 1058310, 1254016, 9001, 12841, 13089, 25125, 57985, 156256, 188960, 189056, 205318, 271952, 666116, 1057504, 1059334, 1090081, 1188482, 3187232]),
  (264, 48365, 3, [524714, 18888, 164248, 2760968, 525641, 279848, 795, 2375946, 25880, 3408138, 35624, 394056, 295689, 1059081, 558348, 16669, 393545, 1058072, 24873, 25865, 180616, 393993, 557480, 2244873, 3154185]),
  (40960, 35363, 3, [2662544, 110721, 108568, 1224712, 4317696, 698372, 1351728, 6332452, 306688, 827905, 5025792, 1171460, 3187232, 4251688, 1106960, 3187716, 319536, 1105925, 2138273, 569353, 712708, 567305, 122889, 2138633, 58881, 172584, 188456, 565889, 1093672, 1105968, 1368096, 2138657, 3186697, 6857216]),
  (786432, 33614, 3, [820354, 919044, 917545, 852042, 942082, 872452, 7094400, 7078920, 811073, 5046401, 3932320, 1974274, 6094852, 1867872, 819300, 806948, 827905, 4980809, 5062657, 1867844, 823336, 1900612, 836736, 933921, 2900128, 5014536]),
  (6291456, 26249, 3, [6424896, 6557840, 6365376, 6328385, 6332452, 6340618, 6555657, 6423052, 6427680, 6360080, 6295716, 7421984, 6294561, 6439048, 6329346, 6359060, 7996416, 7349256, 6570113, 7078920, 6357156, 6294028, 6325266, 6357153, 6307977, 6853632, 6948896]),
  (1152, 8356, 2, [4207746, 820354, 394416, 1205376, 11472, 1049826, 164997, 54408, 1574036, 58497, 5286, 33958, 189568, 165040, 1058000]),
  (513, 82919, 3, [26115, 4215425, 1581, 2376209, 529185, 795, 2232841, 1212931, 819841, 524977, 3154465, 1180291, 295689, 1049265, 565889, 827905, 2138633, 6324745, 25349, 33419, 2232865, 17969, 12931, 50691, 164483, 3179041, 3187201, 1057441, 1057411, 2138657, 9001, 12841, 13089, 25125, 57985, 58881, 135721, 148101, 148227, 149025, 152321, 164617, 180739, 180993, 393993, 688673, 1090081, 6341121]),
  (131584, 8628, 2, [721666, 919044, 4358728, 2755104, 2232841, 1212931, 2236996, 5441024, 6423052, 2245186, 4883200, 4852228, 689665, 4915716, 6425092, 6949376]),
  (524416, 46564, 3, [2689160, 543873, 535170, 2662544, 820354, 3932320, 524714, 4718772, 1574036, 1638785, 1573041, 573828, 819841, 2900128, 5046401, 622980, 527012, 542884, 4997249, 524977, 565889, 581761]),
  (81920, 50835, 3, [221256, 2180105, 1133824, 4317696, 2703680, 872452, 4933632, 2179620, 218624, 5595136, 217093, 118880, 1171460, 7421984, 1167424, 737537, 5324833, 115488, 1392736, 214273, 122889, 90373, 4409376, 1138693, 217632, 122885, 213005, 221700, 1164544, 1167392]),
  (2097160, 41277, 3, [2689160, 2760968, 2171402, 2180105, 2146572, 3276937, 2375946, 6340618, 2134154, 6555657, 6423052, 6439048, 3154185, 7349256, 3408138, 3149962, 2132236, 3179532, 3211401, 6333448, 6332936, 6324745, 2134153, 2138633, 2146441, 2244873, 3148041, 3178761, 6307977, 6856712, 7348234]),
  (4160, 11519, 2, [4200530, 2363716, 7520, 340048, 2167874, 12389, 1054796, 348256, 5255744, 69734, 5255264, 331876, 1054802]),
  (2097408, 45301, 3, [2760968, 2363716, 2165026, 2232594, 6424896, 2367777, 2146572, 3707136, 2375946, 2703680, 3211537, 3154185, 2134305, 6832416, 7618816, 3408138, 7610624, 6293793, 2244929, 6848800, 7356674, 3162433, 6439170, 6553921, 7340353, 2244873, 2670880, 3148041, 3178761, 3227905]),
  (131080, 46469, 3, [164248, 2760968, 413720, 917545, 720924, 4358728, 5636168, 143912, 2232841, 1224712, 221256, 4341928, 197288, 4882472, 3276937, 6439048, 1253448, 213033, 180504, 176168, 135721, 164617, 172584, 4374568]),
  (1310720, 80151, 3, [1378344, 1343514, 3932320, 3410436, 1351728, 1386498, 5595136, 5636168, 1974274, 3424276, 1329158, 3408452, 7602196, 1311440, 1329248, 1376704, 3408138, 1392736, 7610624, 1442448, 5570580, 5529856, 1452544, 1900610, 1329218, 1466370, 1394720, 1335344, 1900612, 1441874, 7618576, 1321056, 1335392, 1359952, 1394692, 1442384, 1452096, 3409988, 3416082, 3424448, 5570640]),
  (2097184, 59092, 3, [2165026, 2367777, 2755104, 3163170, 3932320, 6332452, 2179620, 6427680, 2362404, 2236578, 3187232, 7421984, 6294561, 3215904, 2147362, 3182626, 3179041, 2138273, 2146468, 2230433, 2656800, 6293793, 2361505, 2179361, 6357153, 2133028, 3154081, 3195936, 3211425, 3424416, 6359076, 6373409]),
  (136, 98287, 3, [2689160, 4194507, 164248, 3276937, 6297, 524714, 18888, 2134154, 98984, 197288, 4341928, 54408, 1115336, 99528, 3149962, 4747, 33419, 3211401, 4195497, 6824, 2134153, 180616, 18856, 164520, 557480, 622729, 1048985, 1114281, 1245321, 2146441, 4718761]),
  (2105344, 60188, 3, [2760968, 2662544, 2171402, 6365376, 2368530, 2367777, 6332452, 2171156, 6365700, 2236578, 3285122, 2892352, 2236996, 3154185, 3187716, 6824512, 7610624, 7086144, 6332936, 3154082, 3219713, 3416082, 3416592, 3678352, 6857216, 7348740, 7872768]),
  (262152, 72084, 3, [329240, 852042, 301128, 917545, 1378344, 1343514, 413720, 296232, 394056, 5636168, 393993, 294939, 344105, 279848, 4505624, 4474889, 282698, 295689, 4980809, 413736, 346152, 6569993, 393545, 301096, 278603, 296520, 313416, 823336, 5013513]),
  (4194305, 115266, 3, [6328385, 4489477, 4215425, 4293635, 4474889, 4194507, 5046401, 5767265, 4197665, 7421953, 4212995, 4195497, 5767489, 6293793, 5259523, 6294561, 6357153, 4260005, 6324745, 4194785, 5062657, 4247555, 6553921, 4231265, 4718945, 5324833, 7405601, 7356673, 6373409, 7340353, 4210857, 4292645, 4456897, 4718761, 4719753, 4737057, 4751433, 4752129, 4771841, 4997249, 5013513, 6307977, 6325281, 6341121, 6553793, 6569993, 6570113, 7356449]),
  (1052672, 89042, 3, [5779460, 1069392, 3739664, 1224712, 3707136, 1055490, 5255264, 1052750, 3215492, 1251344, 3215904, 1167424, 5255744, 1644548, 3149962, 3182626, 1054796, 7344704, 1061264, 5771282, 1118880, 1120304, 5255174, 1609762, 3280914, 1257984, 1577010, 1151072, 1054802, 1060906, 1061472, 1061506, 1069154, 1093672, 1127040, 1151010, 1167392, 1675266, 3150098, 3150402, 3215428, 3706912, 5779458]),
  (65664, 53676, 3, [207232, 2689160, 6365376, 98532, 110721, 98984, 1638785, 197765, 197288, 4784772, 328160, 3215492, 1115336, 99528, 1122689, 1376704, 6357156, 1118880, 3211401, 622980, 1254016, 3211460, 6357153, 98693, 622729, 1114281, 1245321, 2164900, 2166948, 4260005]),
  (12288, 62278, 3, [13896, 340048, 4207746, 536602, 5779460, 110721, 1224712, 12720, 5255264, 208902, 12389, 1061536, 5255744, 176168, 12841, 1061264, 5255174, 1257984, 143912, 209410, 12331, 1060906, 1061472, 1061506, 1093672, 1127040, 5779458]),
  (1049600, 104101, 3, [1049826, 3163170, 1133824, 1205376, 1148418, 1574036, 5441024, 3286080, 1214016, 3673152, 1115336, 5768450, 1058072, 5309968, 1106960, 1229840, 3187716, 7996416, 1058310, 3179532, 5244178, 1059920, 1115654, 3212300, 3703872, 1213520, 3195906, 1246736, 5768210, 1057814, 1058000, 1060368, 1147910, 1148176, 1181264, 1222144, 1238016, 1573970]),
  (144, 14436, 2, [164248, 2230420, 6297, 11472, 469, 1574036, 1442448, 12720, 1061264, 394416, 1057456, 165040, 1048789]),
  (2621440, 72389, 3, [2689160, 2760968, 2769936, 2662544, 2755104, 3739664, 3932320, 2657344, 3707136, 2703680, 3673152, 3735872, 7996416, 6832416, 2658592, 6949376, 2656800, 3703872, 2671632, 6848800, 6864912, 6849088, 6820880, 2670880, 3678352, 3706912, 3802128, 6856712, 6857216, 6864928, 6865152, 6948896, 6963232, 6963456, 7864640, 7868432, 7868448, 7872768]),
  (196608, 53745, 3, [207232, 720924, 221256, 721666, 197968, 202800, 4933632, 208902, 5441024, 218624, 217093, 1251344, 737537, 4917252, 205318, 4391556, 5963778, 1257984, 214273, 209410, 4409376, 4915716, 1254016, 1246736, 217632, 213005, 221700, 739332, 1246288, 1249794]),
  (384, 131359, 3, [207232, 469, 164248, 524714, 18888, 12720, 1638785, 4219296, 573828, 328160, 4456897, 299424, 1122689, 393603, 4743552, 1376704, 1061264, 18912, 328097, 20869, 4194785, 4604288, 180616, 10657, 16841, 18821, 18856, 33177, 549249, 557480, 1048971, 1048985, 1049033, 1073537, 1327552, 1581441, 4735392]),
  (528, 23852, 2, [329240, 525906, 795, 2376209, 1442448, 1049265, 1311440, 3148306, 5309968, 5243728, 17969, 1052208, 3279376, 1180242, 1057488, 1049363, 1058322, 1246736, 1384976, 1442384, 3277330]),
  (12288, 75206, 3, [4207746, 340048, 12389, 110721, 13896, 536602, 143912, 406272, 208902, 12720, 1061264, 1224712, 5779460, 5255744, 1093672, 1061472, 1060906, 12931, 5779458, 1060914, 5255174, 1127040, 12331, 12705, 12841, 209410, 1061506, 1061536, 1257984]),
  (4352, 111751, 3, [2363716, 2232594, 546050, 170241, 7520, 1069392, 3707136, 315776, 1055490, 6534, 299424, 20817, 2134305, 135939, 529185, 21344, 2658592, 20869, 283456, 578816, 4403, 6533, 6531, 13089, 21251, 40224, 152321, 184577, 185600, 282886, 414464, 545058, 3150098]),
  (524800, 18213, 2, [525906, 919044, 4726272, 721666, 535170, 2656800, 4852228, 689665, 4883200, 2755104, 698880, 666116, 688897, 820800, 4752897, 6824512, 6857216, 6949376]),
  (65540, 65639, 3, [328966, 720924, 327733, 98532, 2171156, 872452, 2179620, 208902, 197765, 217093, 1171460, 4784772, 3215492, 4270086, 72836, 69734, 1644548, 90884, 205318, 4391556, 622980, 90373, 348196, 331846, 331876, 333860, 739332]),
  (65540, 74399, 3, [2171156, 327733, 2179620, 720924, 328966, 872452, 3215492, 101636, 72836, 208902, 4391556, 4270086, 197765, 213005, 1115654, 641028, 217093, 90373, 622980, 5317124, 1394692, 1138693, 739332, 6365700, 84012, 90884, 116748, 1171460]),
  (786432, 19437, 2, [820354, 919044, 917545, 852042, 942082, 7078920, 811073, 5046401, 1974274, 827905, 4980809, 5062657, 819241, 933921, 5013513, 5014536]),
  (73728, 109682, 3, [2171402, 2171156, 6365376, 207232, 340048, 4317696, 110721, 108568, 1385216, 4270086, 1386498, 1124376, 5595136, 90373, 5317124, 1253448, 1138945, 6365700, 1127040, 1254016, 90884, 221700, 221952, 352513, 1122689, 1123088, 1384976, 1401088, 3219713, 5316614]),
  (8704, 85604, 3, [2171402, 26115, 4317696, 535170, 13896, 306688, 1385216, 143912, 406272, 2892352, 4727556, 2236996, 537345, 565889, 174624, 5255744, 827905, 2138633, 11048, 7348740, 1222144, 3187201, 698880, 6365700, 12811, 57985, 172584, 172704, 189056, 189952, 3187232, 6332936]),
  (258, 81212, 3, [328966, 2165026, 2232594, 546050, 721666, 795, 2375946, 524714, 19206, 1055490, 6534, 393603, 5768450, 7340306, 3408138, 4866306, 7356674, 4403, 5426, 6531, 545058, 1048971, 1049363, 3213570, 3424514]),
  (288, 8684, 1, [35624, 7520, 2134305, 2658592, 299424, 296232, 4228400, 39201, 40224]),
  (133120, 21198, 2, [207232, 2230420, 403552, 6424896, 4593668, 698372, 150148, 4917252, 6949376, 2230433, 666116, 4409376, 6425092, 4852228, 141984, 174624]),
  (66560, 114236, 3, [329240, 2167874, 4293635, 328966, 2180105, 197968, 101636, 72836, 6360080, 99528, 1115336, 5441024, 1133824, 1115654, 1164544, 1246288, 1147910, 1148176, 66589, 1246736, 1147984, 5309968, 3212300, 99589, 99601, 1115164, 1115472, 1147916, 1147928, 2165780, 3214340]),
  (33792, 44742, 2, [820354, 296232, 4293635, 4883712, 306688, 1148418, 4228400, 165472, 4363296, 314880, 6329346, 4236808, 820800, 6325266, 1082976, 4228617, 50691, 165409, 296520, 321024, 836610, 4228385, 4490264, 4752897, 5014536, 6329376]),
  (9, 55407, 2, [1581, 917545, 2180105, 3276937, 525641, 6555657, 393993, 3154185, 4719753, 2139145, 3211401, 295689, 525465, 6324745, 6569993, 4195497, 2134153, 2232841, 2138633, 427, 819241, 2146441, 2244745, 2244873, 3148041, 3178761, 6307977]),
  (2162688, 139376, 3, [2689160, 2165026, 2171402, 6365376, 2167874, 2180105, 2703680, 2171156, 2179620, 6365700, 6360080, 3215904, 6881808, 2165780, 3735872, 6359060, 6357156, 3211401, 3212300, 3219465, 3213324, 3213570, 3214340, 3219466, 3219585, 6359076, 7406084, 7406096]),
  (2359296, 119816, 3, [2363716, 2368530, 2376209, 2367777, 6557840, 2361538, 7094400, 7078920, 2892352, 2375946, 3408138, 3410436, 3932320, 7602196, 3424416, 7618576, 3424448, 6553921, 3409988, 3424322, 3408452, 7610624, 2375873, 2375945, 3424514, 3424576, 6553793, 6570113, 7086144, 7602496, 7618816, 8134656]),
  (131584, 122132, 3, [919044, 721666, 2245186, 4358728, 1442448, 143912, 406272, 4391556, 2232841, 2236996, 5441024, 394056, 197288, 218624, 1212931, 412288, 7475712, 1180291, 150148, 3279376, 156166, 6423052, 1452544, 1254016, 189056, 205318, 221700, 393993, 1188482, 1192450, 1249794, 1253890, 1257984, 3281410]),
  (6291456, 115759, 3, [6365376, 6328385, 6332452, 6424896, 6557840, 6427680, 7349256, 7094400, 7078920, 6360080, 6294028, 6881808, 6555657, 6293793, 7602196, 6963232, 6294561, 6357153, 6439048, 7406084, 7868448, 6948896, 6365700, 7405601, 6324513, 6357156, 6832288, 6832416, 6848800, 7421984]),
  (258, 127870, 3, [524714, 721666, 393603, 2232594, 328966, 19206, 1055490, 795, 5768450, 2375946, 3408138, 2165026, 6534, 546050, 1048859, 135939, 3213570, 6531, 545058, 4403, 5426, 21251, 21794, 148227, 152322, 1048971, 1049363, 3424514]),
  (257, 46766, 2, [170241, 4489477, 525641, 393603, 529185, 469, 795, 537345, 20817, 295689, 20869, 393545, 6533, 164617, 184577, 393993]),
  (135168, 30214, 2, [413720, 4593668, 170241, 2232594, 202800, 406272, 200739, 2232841, 1251344, 217093, 135939, 2232865, 152321, 170017, 184577]),
  (4718592, 140342, 3, [4726272, 4728904, 4816976, 4718772, 5768450, 7094400, 7078920, 4727556, 5046401, 6881808, 5779460, 4719768, 4743552, 5025792, 5767265, 4883712, 6094852, 5767489, 4883200, 5963778, 6849088, 4784772, 7996416, 7872768, 4719753, 4883968, 5767250, 6037568, 6824512, 6857216, 7864640, 8134656]),
  (8224, 61156, 2, [403552, 2367777, 25392, 1351728, 12720, 2236578, 4219296, 1061536, 319536, 1058851, 10928, 1059376, 172704, 1335344, 1073376, 1057504, 25312, 1057456, 1073249, 10657, 12705, 58016, 141984, 156320, 1057441, 1061040, 1368096]),
  (4098, 44001, 2, [4200530, 4207746, 2167874, 2232594, 536602, 208902, 200739, 5286, 1585170, 1577010, 1060906, 1060914, 5255174, 3280914, 5426, 12331, 1061026, 5247058, 6296594]),
  (2052, 154496, 3, [4593668, 2230420, 10294, 19206, 1054796, 101636, 72836, 6294028, 11525, 4270086, 3410436, 6534, 2132236, 2362404, 1067029, 530476, 1060356, 1050653, 4720684, 1583172, 4261940, 4205316, 1644548, 3213324, 6533, 84012, 1059860, 3148820, 3214340, 6359060, 6359076]),
  (72, 161333, 3, [18888, 4728904, 525641, 852042, 13896, 4358728, 5636168, 4194507, 1054796, 99528, 1115336, 221256, 394056, 301128, 1048779, 4980809, 1253448, 393545, 313416, 278603, 282698, 315464, 1049033, 1147976, 1376330, 4489289, 5242955]),
  (6291456, 11119, 1, [6295716, 7405601, 7868448, 6332452, 6357153, 6373409, 6293793, 6294561, 6427680, 6328385, 6324513, 6329376, 6848800, 6864928]),
  (144, 175728, 3, [164248, 2230420, 6297, 11472, 6557840, 4718772, 469, 1574036, 1442448, 12720, 1061264, 2662544, 4719768, 394416, 1049041, 3221, 3678352, 525465, 165040, 1205, 2229, 34001, 133808, 296112, 296144, 557209, 1048789, 1048985, 1061040]),
  (2105344, 53638, 2, [2760968, 2171156, 2171402, 6365376, 2662544, 6332452, 2892352, 2236996, 6365700, 7872768, 2138633, 6824512, 6332936, 3154500, 6857216, 7348740]),
  (2097156, 53688, 2, [2363716, 6332452, 2171156, 2362404, 2179620, 3215492, 6294028, 3408452, 6365700, 3424276, 3410436, 7602196, 6357156, 6359060, 7406084, 2164900, 3154500, 3211460, 3409988, 6359076, 6425092]),
  (8200, 6423, 1, [1224712, 1058072, 2139145, 7349256, 3154185, 1059081, 2760968, 3186697, 7348234]),
  (20, 4878, 1, [4718772, 1574036, 720924, 1581140, 5242910, 5570580]),
  (6144, 43271, 2, [4200530, 7520, 4593668, 4726272, 170241, 202800, 1055490, 1251344, 4724769, 6195, 40224, 104482, 170017, 1579042, 4200485, 4201520]),
  (4098, 78980, 2, [628738, 4200530, 4207746, 536602, 2167874, 546050, 5255174, 1577010, 69734, 5286, 1644546, 2135074, 4771842, 1609762, 6296594, 5779458, 578562, 1579042, 1585170, 4723730, 4756482, 5771282]),
  (4104, 9059, 1, [176168, 1224712, 569353, 13896, 2659336, 54408, 301128, 53321, 1093672]),
  (262208, 81342, 2, [393302, 2363716, 403552, 340048, 301128, 2361538, 3408452, 1329218, 283456, 287312, 1452096, 297060, 1329248, 348256, 268358, 331846, 1335376, 1458256, 1460288, 3409988]),
  (262148, 59019, 2, [328966, 2363716, 393302, 4593668, 327733, 4489477, 344836, 7602196, 5570580, 413702, 6094852, 331846, 333830, 331876, 282886, 1312838]),
  (1026, 5208, 1, [328966, 820354, 1147910, 5768450, 1148418, 4293635]),
  (2099200, 55560, 2, [2689160, 2165026, 2230420, 6424896, 2361538, 2755104, 6294561, 6949376, 2230433, 2656800, 6294028, 6293793, 2361505, 6425092, 2164900, 6359076, 6948896]),
  (4194308, 10892, 1, [7406084, 5317124, 6365700, 4270086, 4784772, 4391556, 4727556, 4852228, 7348740, 4205316, 6294028, 4729348, 4915716, 6425092]),
  (131328, 76897, 2, [207232, 2760968, 2232594, 6424896, 170241, 721666, 737537, 393603, 135939, 4866306, 2244929, 214273, 6439170, 148227, 151811, 152321, 152322, 409859, 414464, 2244873]),
  (1152, 72241, 2, [4207746, 820354, 543873, 11472, 1205376, 164997, 54408, 1574036, 4719768, 525465, 58497, 189568, 836736]),
  (67584, 93330, 2, [207232, 2689160, 1378344, 202800, 108568, 4409376, 2165026, 1251344, 1124376, 4261940, 333984, 3213346, 3213324, 84012, 100396, 116776, 333860, 346152, 1116188, 1120304, 1394720, 2164900, 6359076]),
  (196608, 65168, 2, [207232, 720924, 221256, 721666, 197968, 4933632, 217093, 737537, 4917252, 4391556, 214273, 4409376, 4915716, 213005, 221700, 221952, 739332]),
  (139264, 95103, 2, [2760968, 207232, 1205376, 942082, 2236578, 712708, 221256, 1974274, 3285122, 156166, 419072, 1269824, 1254016, 156320, 188576, 189056, 189568, 221700, 221952, 419328, 1188482, 1238016, 1466370]),
  (524296, 11191, 1, [567305, 4728904, 4720684, 2689160, 530476, 559180, 622668, 624652]),
  (32832, 32198, 1, [1867872, 1163360, 1082976, 295013, 819300, 297060, 98532, 312000, 118880, 165472, 49888, 575584, 1101920]),
  (2105344, 91837, 2, [2760968, 2662544, 2171402, 6365376, 6332452, 2171156, 6365700, 2236578, 3285122, 2236996, 3154500, 3219728, 3219972, 7348740, 7413764, 7414272, 7872768]),
  (262146, 16846, 1, [1359878, 1329158, 1329218, 282698, 942082, 413702, 282886, 313350, 393302, 409667, 1466370]),
  (32772, 20426, 1, [116748, 101636, 573828, 559180, 559204, 622668, 622980, 558348, 698372, 2132236, 624652, 641028]),
  (131584, 9834, 1, [919044, 4391556, 4852228, 4883200, 5441024, 721666, 4915716, 6949376]),
  (393216, 32897, 1, [410117, 412288, 4604288, 413720, 413736, 419072, 417888, 413702, 942082, 1466370, 406272, 409859, 414464, 419328]),
  (262176, 27327, 1, [1329248, 1867872, 297060, 403552, 348256, 328160, 1378344, 331876, 1321056, 1335392, 1392736, 1394720]),
  (1040, 138622, 2, [2769936, 329240, 525906, 197968, 2368530, 394416, 5309968, 1213520, 4490264, 6325266, 3802128, 149040, 320528, 410672, 1229840, 271952, 394832, 1181264, 1246288, 1246736, 1737744]),
  (524296, 112002, 2, [2689160, 2760968, 4728904, 720924, 852042, 917545, 525641, 7078920, 622617, 4751433, 559180, 4980809, 622668, 622729, 5013513, 5013576, 5014536]),
  (48, 29281, 1, [394416, 688178, 295089, 4228400, 182320, 319536, 1351728, 33843, 165040, 704560, 1098800, 1359920]),
  (520, 27021, 1, [1581, 12841, 135721, 35624, 33419, 795, 295689, 393993, 2138633, 4228617, 6324745, 9001, 164489, 164617]),
  (786432, 125856, 2, [852042, 917545, 919044, 820354, 827905, 942082, 819300, 1974274, 811073, 819841, 820800, 1900610, 4980809, 933921, 1867844, 1867872, 802913, 819273, 820296, 836610, 5013569, 5013576]),
  (135168, 128411, 2, [2232594, 4593668, 170241, 413720, 202800, 4378626, 217093, 151565, 1251344, 200739, 135939, 170017, 413702, 3280914, 1232898, 151811, 152067, 152322, 167971, 413954, 5394434]),
  (1056, 50245, 1, [165472, 164961, 7520, 2135074, 1082976, 40224, 296232, 4228400, 4363296, 40032, 298020, 2133028, 4228385, 6329376]),
  (12288, 140745, 2, [13896, 340048, 4207746, 536602, 5779460, 5255264, 208902, 12389, 1061536, 5255744, 5255174, 209410, 1060890, 1060906, 1060914, 1061026, 1061472, 1061506, 1126406, 1126468, 1126480, 1192450, 1257474, 1585170, 5779458]),
  (655360, 17390, 1, [942082, 712708, 2760968, 737537, 2769936, 6963232, 6963456, 673025, 4866306]),
  (1026, 146557, 2, [525906, 4207746, 820354, 2368530, 2167874, 4293635, 5768450, 2135074, 1115654, 6325266, 1082418, 1148418, 1050194, 1573970, 1606674, 3212354, 4723730, 4752402, 5768210, 6329346, 7349250, 7406594]),
  (34, 28421, 1, [1049826, 542818, 1065059, 1073187, 1050675, 1058851, 3163170, 1251, 147555, 17699, 1098786]),
  (73728, 30591, 1, [2171402, 2171156, 6365700, 90884, 205318, 208902, 4270086, 221700, 5316614, 5317124, 7413764]),
  (3072, 32365, 1, [2133009, 2362404, 6294561, 4197665, 3221, 20016, 1052208, 1068080, 4201520, 6360080, 2133028]),
  (1026, 18793, 1, [4207746, 5768450, 820354, 4293635, 6325266, 578562, 4723730, 6329346]),
  (262656, 23923, 1, [919044, 288272, 306688, 406272, 1452544, 827905, 2892352, 321024, 403008]),
  (4202496, 24197, 1, [6332452, 6824512, 6332936, 6365700, 4727556, 4205316, 4236808, 4317696, 4729348, 5317124, 6857216, 7348740, 7348800]),
  (2113536, 28302, 1, [2769936, 3424276, 7618576, 3195152, 3163170, 3293249, 3293313, 3294224, 7356688, 7487490]),
  (3072, 148946, 2, [543873, 4726272, 11472, 7520, 2657344, 11525, 3673152, 4197665, 6294561, 2133009, 44037, 1059920, 576513, 3221, 3125, 3252, 40032, 52241]),
  (2176, 171574, 2, [207232, 2689160, 2230420, 543873, 535170, 11472, 6297, 72836, 10928, 10403, 3221, 2229, 3237, 3249, 3252, 6321, 7332, 10657, 133808]),
  (2050, 44699, 1, [1055490, 2165026, 1058851, 1067267, 1386498, 1575010, 3148306, 1050675, 1054818, 1058866, 1067106, 1124358, 1378310, 1579042, 1644546, 3213570, 3409986]),
  (524290, 48416, 1, [628738, 1609762, 4771842, 823306, 4751386, 688178, 1585170, 536602, 1577010, 578562, 1605682, 1736722, 4723730, 4752402, 4756482, 5771282]),
  (1056, 56409, 1, [7520, 1331, 4197665, 4228400, 20016, 1068080, 279848, 5426, 17699, 40224]),
  (32832, 23423, 1, [99528, 4358728, 312000, 49888, 165472, 820800, 1082976, 1214016, 296520]),
  (80, 45903, 1, [1213520, 11472, 1059920, 525906, 1057488, 1311440, 1050710, 1054802, 1581140, 1058000, 1147984, 1181264, 1246288, 1573970]),
  (786432, 46509, 1, [811073, 5025792, 827905, 819841, 4980809, 819300, 820800, 1867844, 1867872, 2892352, 820296, 5013576, 5038080]),
  (12288, 40544, 1, [1060906, 1060914, 208902, 536602, 4207746, 1585170, 5255174, 5779458, 5779460, 1061026, 1061506]),
  (514, 23157, 1, [19206, 1055490, 535170, 1049286, 1058310, 3148306, 1122822]),
  (80, 49353, 1, [1213520, 525906, 1573970, 393302, 1441874, 1180242, 1050710, 1311440, 1581140, 1054802, 1181264, 1246288, 1442384, 5247058]),
  (16392, 85231, 1, [413720, 413736, 344105, 20526, 213033, 21672, 4341928, 279848, 346152, 188456, 409641, 4374568]),
  (18, 54295, 1, [1577010, 1054802, 5771282, 3280914, 5244178, 7340306, 2232594, 1180242, 1441874, 3148306, 4200530, 1060890, 1060914, 1585170, 3150098, 5247058]),
  (65540, 65807, 1, [344836, 1138693, 1394692, 872452, 327733, 90373, 122885, 213005, 217093, 2179620, 81965, 84012, 116772, 346148, 348196]),
  (10240, 23472, 1, [4728904, 1583172, 698372, 535170, 4205316, 4270086, 666116, 4729348]),
  (32896, 96124, 1, [58497, 820354, 312000, 836736, 315776, 573604, 2670752, 573828, 54408, 189568, 573856, 581761]),
  (2052, 28897, 1, [3410436, 4593668, 150148, 6294028, 2230420, 4852228, 412164, 666116, 6425092]),
  (65538, 58724, 1, [104482, 628738, 2167874, 200739, 69734, 333830, 2165026, 102435, 1118306, 1644546, 3213346, 3215394]),
  (18, 63554, 1, [1577010, 4200530, 525906, 1573970, 5244178, 5767250, 3148306, 1050710, 1180242, 1441874, 1050194, 1054802, 1585170, 5247058, 5768210, 5771282]),
  (20480, 43992, 1, [151565, 413720, 413736, 20526, 217093, 217632, 544817, 348196, 806948, 872452]),
  (524304, 76302, 1, [1737744, 1736722, 1671248, 1671185, 3739664, 1574036, 1581140, 1573041, 2662544, 1585170, 1605682, 1605713, 1606674, 3678352, 3710992, 3802128, 7868432]),
  (66, 68322, 1, [393302, 1329218, 1441874, 4200530, 1050710, 1052750, 1180242, 1573970, 5439554, 5767250, 1050194, 1054790, 1054802, 1310806, 1312838, 3409986, 5247058]),
  (131088, 72957, 1, [182352, 1228880, 1229840, 148304, 149040, 2769936, 180504, 410672, 197968, 1213520, 152848, 410192, 1198160, 3294224]),
  (576, 51455, 1, [1214016, 394056, 4358728, 165472, 156256, 2236996, 13896, 403008, 1181264, 1189440, 3285568]),
  (131328, 45067, 1, [2760968, 721666, 4883200, 737537, 4883712, 4866306, 6439170, 673025, 6963456]),
  (6, 52782, 1, [333830, 19206, 100390, 1329158, 313350, 6534, 328966, 4270086, 268358, 1124358, 1312838, 1378310]),
  (36, 67987, 1, [4718772, 4292645, 6332452, 4260005, 6295716, 6357156, 33958, 98532, 2146468, 2164900, 2166948]),
  (4194320, 56117, 1, [5771312, 4719768, 6557840, 4718772, 4739120, 5771282, 6820880, 6864912, 6881808, 4723730, 7868432]),
  (2112, 88189, 1, [403552, 1329248, 297060, 265440, 2278, 542818, 3409986, 1329218, 2361538, 268358, 298080, 301152, 1054818, 1067106, 1312838, 1321056, 1575010]),
  (272, 41509, 1, [197968, 1069392, 3211537, 5243728, 469, 20817, 1115472]),
  (131080, 33417, 1, [4358728, 163917, 1212489, 1224712, 5636168, 221256]),
  (65552, 67269, 1, [108568, 1124376, 66589, 1114141, 720924, 2171156, 4261940, 1116188, 1117204, 2165780, 6359060]),
  (4718592, 38796, 1, [4726272, 5779460, 4720684, 4727556, 4852228, 4728904, 4724772, 4729348, 4917252]),
  (3072, 95857, 1, [44037, 2133009, 40032, 2657344, 306688, 101636, 314880, 2362404, 36101, 40224, 298020, 298080, 2133025, 2133028]),
  (4194312, 48589, 1, [4194507, 4474889, 6555657, 4980809, 4728904, 5636168, 4751433, 5013513, 5013576, 5242955]),
  (65544, 57990, 1, [2689160, 98984, 99528, 116776, 622617, 108568, 116748, 622668, 622729, 624652]),
  (8194, 72758, 1, [2236578, 3285122, 12931, 1057411, 535170, 156166, 2171402, 205318, 209410, 1061506, 1188482, 1192450, 1253890]),
  (4194368, 41864, 1, [4358728, 5439554, 5243728, 5636168, 7344704, 6424896, 7348800]),
  (80, 61168, 1, [525906, 5243728, 4816976, 1147984, 1213520, 1246288, 197968, 1115472, 1573970, 1606736, 1671248]),
  (66048, 69402, 1, [344836, 90884, 205318, 4317696, 2179620, 4391556, 4915716, 4784772, 6365700, 221700, 1122822, 3219972, 5317124, 7406084]),
  (66560, 79962, 1, [1148176, 1147984, 197968, 1246288, 6360080, 1246736, 5309968, 329240, 5441024, 1115164, 1115472, 1117204, 1147928]),
  (131136, 116944, 1, [3286080, 1198160, 1460288, 3293249, 1212489, 5439554, 5636168, 221256, 1189440, 1196099, 1228880, 1246288, 1253448, 1269824, 1450560, 1452096, 1458256, 3285568, 3293250]),
  (262146, 90494, 1, [852042, 1900610, 1329218, 1441874, 1974274, 393302, 1343514, 1310806, 1312838, 1378310, 3409986, 3424322]),
  (8448, 57119, 1, [2760968, 2367777, 3154185, 1059081, 11048, 25865, 537345, 9001, 24873]),
  (4198400, 71571, 1, [4207746, 5771282, 4200530, 6329346, 4201520, 6820880, 6557840, 4199600, 4723730, 5247058, 6296594]),
  (4160, 43551, 1, [7520, 13896, 1061472, 12389, 5255264, 1054796, 40032]),
  (135168, 145364, 1, [143912, 218624, 2232865, 200739, 413744, 202800, 4363296, 6427680, 135721, 152624, 153120, 217121, 217632, 413736]),
  (66, 86732, 1, [393302, 1329218, 3409986, 1049286, 3424322, 2361538, 2245186, 1441874, 1458242, 7471170]),
  (786432, 148965, 1, [942082, 836610, 811073, 5062657, 872452, 806948, 5025792, 7094400, 835620, 836736, 839682, 843777, 4997249, 5033984, 5038080]),
  (262160, 81615, 1, [329240, 1442448, 413720, 287312, 2376209, 288272, 394832, 410192, 410672, 411152, 1442384]),
  (1088, 79105, 1, [11472, 1059920, 3673152, 2657344, 525906, 1147984, 1213520, 558161, 1573970, 1606736]),
  (576, 127853, 1, [1214016, 1082976, 1311440, 1049286, 3150402, 5243728, 525906, 1050194, 1057488, 1058384, 1180242, 1181264, 1189440, 1442384, 3277378]),
  (4718592, 74984, 1, [4726272, 4728904, 5025792, 6824512, 4727556, 5779460, 4729348, 5779458, 6857216]),
  (2359296, 143313, 1, [2361538, 3409986, 2892352, 3424322, 3408452, 3409988, 3424448, 2363716, 3410436, 3408066, 3416640, 3424576, 3940416, 7602496, 8126528]),
  (2052, 80952, 1, [3410436, 2230420, 6294028, 6425092, 2362404, 6359060, 4593668, 3409988, 6359076]),
  (18, 116964, 1, [536602, 1585170, 1577010, 1060914, 10294, 5242910, 4200530, 1054802, 1058866, 1059346, 1060890]),
  (6, 156067, 1, [1329158, 1359878, 1052750, 5242910, 1049286, 1057814, 393302, 1050710, 1054790, 1058838, 1114190, 1310806, 1312838, 1378310]),
  (131076, 97552, 1, [150148, 4593668, 2230420, 666116, 4391556, 4852228, 4917252, 6423052, 6425092, 412164]),
  (2097216, 165840, 1, [2703680, 3735872, 6553921, 7340353, 6424896, 6365376, 6849088, 6824512, 7086144, 7602496, 7864640, 7872576, 8126528]),
  (4194320, 166332, 1, [5771312, 5263408, 5243728, 5244178, 5242910, 5570640, 4200530, 5247058, 5767250, 5768210, 5771282, 5832784, 7340306, 7341074, 7344146, 7868432]),
  (262160, 147238, 1, [329240, 288272, 287312, 296144, 340048, 2368530, 271952, 320528, 394832, 1319504]),
  (131584, 122021, 1, [205318, 919044, 4915716, 4391556, 218624, 721666, 1246736, 5441024, 221700]),
  (4160, 162132, 1, [2363716, 7520, 1054796, 12389, 69734, 6246, 268358, 268388, 301152, 331876, 1054790]),
  (262160, 116710, 1, [413720, 1442448, 3424276, 7618576, 6557840, 2376209, 413744])]

private def okCuts85_Dual85_2 (cs : Cuts85) := cs.all fun c => fastOK85 c.2.2.1 c.2.2.2

private theorem testCuts85_Dual85_2 : okCuts85_Dual85_2 cuts85_2 = true := by decide +kernel

private theorem ok85_2 : GoodCuts85 cuts85_2 := by
  intro L C h c hc
  have e := testCuts85_Dual85_2
  unfold okCuts85_Dual85_2 at e
  exact fast85 h _ _ (List.all_eq_true.mp e c hc)

private def covers85_2 (a : ℕ) : Bool := decide (1000000 ≤ Cover24.score a dual85_2 + bonus85 a cuts85_2)

private theorem check85_2_0 : (((arcs24 2).drop 0).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_1 : (((arcs24 2).drop 100).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_2 : (((arcs24 2).drop 200).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_3 : (((arcs24 2).drop 300).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_4 : (((arcs24 2).drop 400).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_5 : (((arcs24 2).drop 500).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_6 : (((arcs24 2).drop 600).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_7 : (((arcs24 2).drop 700).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_8 : (((arcs24 2).drop 800).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_9 : (((arcs24 2).drop 900).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_10 : (((arcs24 2).drop 1000).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_11 : (((arcs24 2).drop 1100).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_12 : (((arcs24 2).drop 1200).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_13 : (((arcs24 2).drop 1300).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_14 : (((arcs24 2).drop 1400).take 100).all covers85_2 = true := by decide +kernel
private theorem check85_2_15 : ((arcs24 2).drop 1500).all covers85_2 = true := by decide +kernel

private theorem cost85_2 : lpCost (lpCap24 (model24 2)) dual85_2.coeff + extraCost85 cuts85_2 < 1000000 * 63 := by
  decide +kernel

theorem forbid85_2 {C : Code} (h : Arc85 (model24 2) C)
    (ha : ∀ w ∈ C, mask w ∈ arcs24 2) : False := by
  apply Cover24.sound85 h ha 1000000 dual85_2 cuts85_2 ok85_2 cost85_2
  change (arcs24 2).all covers85_2 = true
  refine splitDual24 (arcs24 2) 0 _ check85_2_0 ?_
  refine splitDual24 (arcs24 2) 100 _ check85_2_1 ?_
  refine splitDual24 (arcs24 2) 200 _ check85_2_2 ?_
  refine splitDual24 (arcs24 2) 300 _ check85_2_3 ?_
  refine splitDual24 (arcs24 2) 400 _ check85_2_4 ?_
  refine splitDual24 (arcs24 2) 500 _ check85_2_5 ?_
  refine splitDual24 (arcs24 2) 600 _ check85_2_6 ?_
  refine splitDual24 (arcs24 2) 700 _ check85_2_7 ?_
  refine splitDual24 (arcs24 2) 800 _ check85_2_8 ?_
  refine splitDual24 (arcs24 2) 900 _ check85_2_9 ?_
  refine splitDual24 (arcs24 2) 1000 _ check85_2_10 ?_
  refine splitDual24 (arcs24 2) 1100 _ check85_2_11 ?_
  refine splitDual24 (arcs24 2) 1200 _ check85_2_12 ?_
  refine splitDual24 (arcs24 2) 1300 _ check85_2_13 ?_
  refine splitDual24 (arcs24 2) 1400 _ check85_2_14 ?_
  exact check85_2_15

end Rook

end

section
-- Dual85_3


namespace Rook
open Cover24
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option Elab.async false

-- Nonnegative covering weights on point, pair, and triple masks.
private def dual85_3 : Cover24 :=
  (node 4096 0
    (node 528384 102504
    (leaf [(528385,34141), (528386,82134), (528392,109929), (528416,122115), (528512,26016), (528640,30481), (528896,11283), (530432,111960), (536576,76413), (544768,134367), (561152,1480), (593920,4537), (659456,214837), (1576960,18366), (2625536,108812), (4722688,84034)])
    (node 5120 59116
    (leaf [(5121,145721), (5122,89993), (5128,122372), (5136,46008), (5152,127939), (5184,24365), (5376,172775), (7168,134221), (37888,116223), (70656,122620), (136192,298070), (1053696,16893), (2102272,12350), (4199424,108)])
    (node 266240 101572
    (leaf [(266256,122340), (266272,118753), (266304,110533), (266368,39219), (266496,53684), (266752,145862), (268288,262393), (274432,30857), (282624,95735), (299008,263373), (331776,179052), (2363392,168185), (4460544,4764)])
    (node 4098 0
    (leaf [(4099,128514), (4102,17515), (4106,22426), (4114,305187), (4162,265162), (4226,160324), (4354,29226), (4610,39459), (12290,83797), (20482,27614), (36866,74586), (69634,97966), (1052674,139955)])
    (node 1052672 12315
    (leaf [(1052704,92907), (1052736,137038), (1052800,78510), (1052928,25476), (1053184,115605), (1054720,100923), (1085440,257690), (1118208,108523), (3149824,14641), (5246976,94549)])
    (node 4112 0
    (leaf [(4116,9318), (4120,124397), (4240,154439), (4368,3299), (6160,101623), (12304,113294), (69648,97236), (135184,267621), (2101264,96483)])
    (node 4608 0
    (leaf [(4616,62082), (4640,38338), (4864,34013), (20992,228572)])
    (node 4198400 0
    (leaf [(4198464,67131), (4231168,122318), (4329472,84628), (6295552,232400)])
    (node 4097 0
    (leaf [(4225,61116), (4353,150456), (12289,17899)])
    (leaf [(4128,20206), (36868,36547), (2101252,161856), (6152,35053), (69696,57220), (12544,97858), (53248,61434), (2166784,154252)]))))))))))
    (node 16 9924
    (node 1048592 14983
    (leaf [(1048593,113600), (1048594,182361), (1048596,2323), (1048656,110312), (1048720,164431), (1048848,150485), (1049104,69864), (1056784,44305), (1064976,230283), (1081360,65301), (1114128,69558), (1179664,36950), (1310736,104941), (3145744,82571), (5242896,111504)])
    (node 1040 43454
    (leaf [(1041,89629), (1042,105382), (1048,118421), (1104,214175), (3088,11105), (17424,83034), (33808,203908), (66576,68736), (132112,72222), (263184,39625), (525328,370), (2098192,48427), (4195344,134970)])
    (node 528 0
    (leaf [(529,22391), (532,33140), (536,122454), (560,159543), (656,13985), (784,250608), (2576,226444), (66064,22302), (131600,209792), (262672,167224), (524816,132163), (2097680,25001), (4194832,149292)])
    (node 32784 0
    (leaf [(32786,222003), (32792,203139), (32816,81901), (32912,243345), (33040,1432), (40976,224869), (49168,169004), (98320,177598), (163856,10851), (557072,98065), (2129936,39430), (4227088,33931)])
    (node 524304 0
    (leaf [(524305,30097), (524308,274909), (524336,65268), (524368,151134), (526352,53819), (532496,194469), (540688,33833), (786448,133211), (2621456,119507), (4718608,138552)])
    (node 24 0
    (leaf [(28,62561), (152,118252), (280,27165)])
    (node 48 0
    (leaf [(49,139876), (50,105696), (8240,110303)])
    (leaf [(20,70226), (131088,46537), (145,166626), (2128,43180), (8272,125581), (262288,6845), (65808,32200), (133136,108815), (2113552,5527), (6291472,49295)]))))))))
    (node 1024 0
    (node 1049600 49200
    (leaf [(1049601,48524), (1049602,125527), (1049604,204670), (1049632,38978), (1049664,108123), (1049728,43867), (1050112,15503), (1057792,149269), (1065984,48165), (1082368,113229), (1180672,117701), (1311744,41802), (3146752,46084), (5243904,76697)])
    (node 525312 0
    (leaf [(525313,78511), (525314,91839), (525320,32972), (525376,14632), (525440,170535), (525568,219536), (525824,127268), (541696,109881), (558080,108516), (590848,281248), (656384,152258), (2622464,80045), (4719616,99319)])
    (node 263168 2201
    (leaf [(263169,75431), (263170,166528), (263172,323388), (263176,99947), (263200,170150), (263680,221977), (265216,106944), (271360,128253), (279552,166965), (394240,47094), (4457472,198158)])
    (node 132096 0
    (leaf [(132097,61958), (132098,89363), (132100,28534), (132104,300416), (132128,217694), (132224,123978), (132352,16860), (132608,41847), (134144,93038), (197632,26907)])
    (node 17408 34596
    (leaf [(17920,79711), (25600,23362), (2114560,50963)])
    (node 1025 0
    (leaf [(1029,64104), (1281,33827), (33793,87067)])
    (leaf [(1536,83741), (1538,25925), (3074,9932), (1160,78652), (9248,188141), (66624,38016), (4195456,26956), (9472,31693), (2100224,161202), (2130944,22235)])))))))
    (node 4 0
    (node 12 0
    (leaf [(13,162650), (44,60876), (76,100666), (268,161669), (524,68441), (2060,70461), (8204,5936), (16396,48351), (32780,41751), (65548,127070), (262156,239604), (524300,70866), (1048588,252703), (2097164,52402), (4194316,58146)])
    (node 32772 0
    (leaf [(32773,37264), (32804,384623), (32836,76860), (32900,180386), (33028,82849), (33284,132912), (34820,329437), (40964,8452), (49156,163354), (98308,104991), (163844,124701), (1081348,62196), (2129924,70285), (4227076,68605)])
    (node 5 0
    (leaf [(37,711), (133,186606), (261,16929), (517,48872), (131077,859)])
    (node 6 0
    (leaf [(518,139920), (2054,39745), (16390,142665), (4194310,16951)])
    (node 68 0
    (leaf [(196,75556), (2116,90459), (65604,176693)])
    (node 8196 0
    (leaf [(8452,209628), (270340,51464), (4202500,174205)])
    (node 131076 0
    (leaf [(131332,244907), (147460,135869), (4325380,189229)])
    (leaf [(65668,92106), (16900,105024), (67588,67289), (4456452,137849), (3145732,37619)]))))))))
    (node 128 0
    (node 129 0
    (leaf [(161,9583), (193,30576), (2177,214188), (8321,262733), (32897,72852), (65665,176167), (131201,100830), (262273,70400), (524417,43501), (1048705,54843), (2097281,2857), (4194433,304952)])
    (node 136 0
    (leaf [(138,65820), (168,149555), (200,187442), (392,66505), (648,170982), (8328,83044), (32904,165927), (65672,41311), (524424,19065), (1048712,82114), (2097288,433892), (4194440,112293)])
    (node 16512 0
    (leaf [(17024,84187), (24704,44397), (49280,43961), (147584,365469), (4210816,1971)])
    (node 160 0
    (leaf [(672,166280), (8352,43651), (1048736,124782), (4194464,56218)])
    (node 2176 0
    (leaf [(2178,98496), (2240,158396), (2432,32), (2688,36995)])
    (node 4194432 10310
    (leaf [(4718720,54901), (6291584,4231)])
    (leaf [(386,269455), (262274,8566), (131264,31613), (8576,151545), (8832,27154), (1114240,110862), (1572992,9021)])))))))
    (node 16384 0
    (node 147456 0
    (leaf [(147457,2195), (147458,222307), (147488,92994), (147520,33803), (147712,140446), (147968,34229), (180224,107098), (212992,80901), (409600,46031), (2244608,109430), (4341760,270221)])
    (node 16448 5445
    (leaf [(16449,98330), (16456,59247), (16480,14061), (16960,166695), (18496,322551), (81984,94740), (278592,160464)])
    (node 16896 0
    (leaf [(16897,324132), (16904,97937), (16928,45396), (25088,138802), (49664,154708), (279040,119862), (2114048,215309)])
    (node 278528 0
    (leaf [(280576,13689), (311296,15611), (344064,42225), (802816,38446)])
    (node 1064960 0
    (leaf [(1064962,4134), (1064992,211597), (5259264,39608)])
    (leaf [(16641,128166), (2113537,112810), (18434,163133), (24584,228929), (82176,55203), (606208,116441), (4734976,149258), (6307840,24588)]))))))
    (node 1048576 0
    (node 1572864 86654
    (leaf [(1572866,25254), (1572872,138305), (1572896,201738), (1573120,113104), (1573376,92607), (1574912,209099), (1581056,133357), (1605632,827), (1703936,95562), (1835008,22227), (3670016,116102), (5767168,129379)])
    (node 1048608 0
    (leaf [(1048609,17079), (1048610,47283), (1048672,28416), (1048864,231907), (1049120,153147), (1050656,175168), (1114144,80368), (1179680,37188), (1310752,110570), (5242912,162129)])
    (node 3145728 0
    (leaf [(3145729,191408), (3145730,343477), (3145792,117562), (3145984,20097), (3146240,199630), (3147776,44191), (3153920,183187), (3211264,34511), (3276800,217766)])
    (leaf [(1310720,34256), (1048586,50415), (1114176,137171), (1310784,104429), (1057024,87255), (1180160,120278)]))))
    (node 2048 0
    (node 2050 0
    (leaf [(2058,258494), (2082,44861), (2306,46786), (2562,360438), (34818,34019), (67586,153441), (133122,200605), (264194,53262), (526338,42592), (4196354,101320)])
    (node 2112 0
    (leaf [(2113,43223), (2120,200387), (10304,227297), (133184,43570), (264256,231831), (526400,208471), (2099264,268105), (4196416,93582)])
    (node 2304 0
    (leaf [(2305,38205), (10496,144924), (133376,10473), (4196608,231250)])
    (node 67584 0
    (leaf [(100352,44470), (591872,134569), (2164736,34001)])
    (leaf [(2057,14387), (2099208,81473), (10272,205728), (133152,35567), (165888,99228), (4720640,771), (6293504,160582)])))))
    (node 65536 0
    (node 65600 0
    (leaf [(65602,41545), (65608,123248), (65856,63478), (66112,195963), (98368,147085), (196672,199281), (589888,46303), (2162752,37401), (4259904,302928)])
    (node 589824 0
    (leaf [(589825,297568), (589826,53527), (589832,86181), (589856,230281), (622592,62222), (851968,185125), (2686976,207677)])
    (node 65792 0
    (leaf [(65793,164777), (66304,40202), (73984,314284), (196864,4757)])
    (node 73728 0
    (leaf [(73730,106691), (73760,96469), (204800,149413)])
    (leaf [(196608,24998), (98312,2832), (98336,68206), (6356992,160094)])))))
    (node 4194304 0
    (node 6291456 0
    (leaf [(6291458,151520), (6291464,189497), (6291488,287109), (6291520,96032), (6291712,261142), (6291968,163071), (6299648,90900), (6422528,2643)])
    (node 4718592 0
    (leaf [(4718594,143766), (4718624,189231), (4719104,112603), (4726784,272510), (4751360,52937), (4849664,6983), (4980736,297866)])
    (leaf [(4194306,12894), (4194337,185378), (4194561,278249), (4325378,16905), (4202528,114616), (4227584,72150)])))
    (node 256 0
    (node 257 0
    (leaf [(265,331464), (289,107621), (321,17117), (33025,200148), (262401,124924), (524545,187407), (2097409,115891)])
    (node 8448 0
    (leaf [(8512,58465), (8960,173653), (139520,96588), (270592,35670), (2105600,121943)])
    (leaf [(770,235997), (131336,106930), (262432,38712), (832,55728), (2130176,218434)])))
    (node 32 0
    (node 8224 0
    (leaf [(8225,318835), (8226,121217), (8232,155021), (8288,270698), (139296,171279), (532512,42942), (2105376,136407)])
    (leaf [(545,40771), (131616,11501), (294944,198654), (2228256,11238)]))
    (node 64 0
    (leaf [(73,84539), (2097217,106648), (74,191177), (8768,15104), (557120,136798)])
    (node 8192 0
    (leaf [(532482,3190), (2138112,153087), (401408,230249)])
    (leaf [(262147,253657), (557064,32379), (2130432,82745)])))))))))))))))

private def cuts85_3 : Cuts85 := [
  (4259840, 21614, 1, [4784180, 4916352, 4522117, 5064704, 4392966]),
  (768, 84651, 1, [197424, 101122, 4358916, 1082136]),
  (262400, 165555, 1, [1376672, 4604288, 353536, 401704, 5514496, 7610624]),
  (65792, 102992, 1, [207232, 1376672, 2171170, 197424]),
  (16386, 171419, 1, [24675, 182275, 417798, 18478, 1067046, 2245666]),
  (4194308, 155015, 1, [4202886, 4204588, 5242910, 4392966]),
  (66048, 234911, 1, [98984, 329288, 4391616, 334464])]

private theorem ok85_3 : valid85 cuts85_3 = true := by decide +kernel

private def covers85_3 (a : ℕ) : Bool := decide (1000000 ≤ Cover24.score a dual85_3 + bonus85 a cuts85_3)

private theorem check85_3_0 : (((arcs24 3).drop 0).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_1 : (((arcs24 3).drop 100).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_2 : (((arcs24 3).drop 200).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_3 : (((arcs24 3).drop 300).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_4 : (((arcs24 3).drop 400).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_5 : (((arcs24 3).drop 500).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_6 : (((arcs24 3).drop 600).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_7 : (((arcs24 3).drop 700).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_8 : (((arcs24 3).drop 800).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_9 : (((arcs24 3).drop 900).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_10 : (((arcs24 3).drop 1000).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_11 : (((arcs24 3).drop 1100).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_12 : (((arcs24 3).drop 1200).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_13 : (((arcs24 3).drop 1300).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_14 : (((arcs24 3).drop 1400).take 100).all covers85_3 = true := by decide +kernel
private theorem check85_3_15 : ((arcs24 3).drop 1500).all covers85_3 = true := by decide +kernel

private theorem cost85_3 : lpCost (lpCap24 (model24 3)) dual85_3.coeff + extraCost85 cuts85_3 < 1000000 * 63 := by
  decide +kernel

theorem forbid85_3 {C : Code} (h : Arc85 (model24 3) C)
    (ha : ∀ w ∈ C, mask w ∈ arcs24 3) : False := by
  apply Cover24.sound85 h ha 1000000 dual85_3 cuts85_3 (goodOfValid85 ok85_3) cost85_3
  change (arcs24 3).all covers85_3 = true
  refine splitDual24 (arcs24 3) 0 _ check85_3_0 ?_
  refine splitDual24 (arcs24 3) 100 _ check85_3_1 ?_
  refine splitDual24 (arcs24 3) 200 _ check85_3_2 ?_
  refine splitDual24 (arcs24 3) 300 _ check85_3_3 ?_
  refine splitDual24 (arcs24 3) 400 _ check85_3_4 ?_
  refine splitDual24 (arcs24 3) 500 _ check85_3_5 ?_
  refine splitDual24 (arcs24 3) 600 _ check85_3_6 ?_
  refine splitDual24 (arcs24 3) 700 _ check85_3_7 ?_
  refine splitDual24 (arcs24 3) 800 _ check85_3_8 ?_
  refine splitDual24 (arcs24 3) 900 _ check85_3_9 ?_
  refine splitDual24 (arcs24 3) 1000 _ check85_3_10 ?_
  refine splitDual24 (arcs24 3) 1100 _ check85_3_11 ?_
  refine splitDual24 (arcs24 3) 1200 _ check85_3_12 ?_
  refine splitDual24 (arcs24 3) 1300 _ check85_3_13 ?_
  refine splitDual24 (arcs24 3) 1400 _ check85_3_14 ?_
  exact check85_3_15

end Rook

end

section
-- Dual85_4


namespace Rook
open Cover24
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option Elab.async false

-- Nonnegative covering weights on point, pair, and triple masks.
private def dual85_4 : Cover24 :=
  (node 1048576 0
    (node 1048580 27036
    (leaf [(1048581,54281), (1048582,24875), (1048588,50383), (1048644,115736), (1048708,17452), (1048836,64991), (1049604,70484), (1050628,8922), (1052676,102026), (1056772,123498), (1081348,109458), (1114116,36685), (1179652,119484), (3145732,52010)])
    (node 3145728 0
    (leaf [(3145729,16277), (3145744,14235), (3145984,9755), (3146240,14278), (3146752,81947), (3147776,6489), (3149824,50942), (3153920,92403), (3211264,45403), (3276800,75131), (3407872,27731), (7340032,125172)])
    (node 1048584 0
    (leaf [(1048585,77812), (1048712,49001), (1048840,33789), (1050632,197274), (1052680,37472), (1179656,111885), (1310728,1004), (1572872,50281), (5242888,188343)])
    (node 1048608 0
    (leaf [(1048609,65641), (1048610,40943), (1049120,31362), (1052704,65616), (1064992,102049), (1081376,6099), (1179680,21233), (1572896,6130), (5242912,84919)])
    (node 1056768 0
    (leaf [(1056770,52752), (1056784,39375), (1056832,28214), (1056896,110592), (1058816,77511), (1318912,130546), (1581056,8156), (5251072,37464)])
    (node 1048577 0
    (leaf [(1048593,93488), (1050625,1996), (1052673,10384), (1310721,122324), (5242881,136037)])
    (node 1050624 8154
    (leaf [(1050626,11685), (1051136,4186), (1051648,5470)])
    (node 1048592 0
    (leaf [(1048594,29488), (1048720,37365), (1049616,34539)])
    (leaf [(1052674,50259), (1180672,12077), (1085440,10215), (5259264,8297), (1376256,35143)])))))))))
    (node 8192 0
    (node 8196 2675
    (leaf [(8197,59328), (8212,39304), (8324,26068), (8452,49566), (8708,68589), (12292,78401), (24580,36317), (40964,4646), (73732,99737), (139268,117991), (270340,8645), (532484,64107), (4202500,113191)])
    (node 8224 0
    (leaf [(8225,322), (8232,15951), (8240,76273), (8288,61758), (8480,10061), (9248,146339), (10272,4781), (12320,16990), (40992,23113), (73760,36587)])
    (node 8704 0
    (leaf [(8705,125974), (8712,1734), (8768,79339), (8832,17484), (8960,60725), (9728,5926), (10752,18078), (41472,7193), (139776,48015), (532992,101593)])
    (node 270336 0
    (leaf [(270337,26683), (270400,47967), (270464,6225), (274432,39627), (286720,29058), (303104,52571), (401408,82400), (2367488,11525)])
    (node 8448 0
    (leaf [(8450,64354), (8456,24549), (8512,57578), (8576,951), (12544,93601), (2105600,132339)])
    (leaf [(8322,61805), (24578,14542), (8336,5189), (12304,32734), (9280,26891), (548864,9693), (2138112,69377)]))))))
    (node 16 0
    (node 18 146699
    (leaf [(50,10343), (146,4558), (1042,31160), (2066,116496), (4114,46392), (16402,34263), (32786,62612), (65554,52506), (262162,73212), (524306,148635), (2097170,120577), (4194322,1342)])
    (node 144 0
    (leaf [(145,72255), (148,1909), (152,27263), (208,74327), (656,185), (1168,21057), (4240,2298), (32912,34925), (262288,39381), (524432,38028)])
    (node 32784 0
    (leaf [(32785,4565), (32788,55843), (32816,28944), (32848,3587), (36880,27699), (163856,101093), (557072,66931), (2129936,71752)])
    (node 1040 0
    (leaf [(1044,72960), (1072,84810), (1104,169793), (17424,10681), (66576,66014), (525328,8488), (2098192,59195)])
    (node 4112 0
    (leaf [(4120,58113), (4368,149507), (135184,8130), (2101264,5429), (4198416,127446)])
    (node 524304 0
    (leaf [(524308,44527), (524312,92455), (524336,17691), (524816,146615), (655376,31055)])
    (leaf [(28,41531), (4194324,858)])))))))
    (node 4 0
    (node 516 0
    (leaf [(518,62678), (524,14704), (644,2804), (772,84202), (1540,123581), (33284,42846), (131588,36355), (262660,14422), (2097668,18875), (4194820,9695)])
    (node 32772 0
    (leaf [(32804,13537), (32836,4744), (49156,10479), (98308,88209), (163844,48820), (557060,71027), (4227076,13496)])
    (node 12 0
    (leaf [(13,15644), (140,82955), (16396,114932), (65548,22946), (131084,2427), (4194316,23787)])
    (node 65540 0
    (leaf [(65542,49972), (65572,53802), (65604,2581), (66564,14326), (196612,86988)])
    (node 6 0
    (leaf [(134,28743), (2054,91017), (16390,59441)])
    (leaf [(131077,18162), (131332,50465)]))))))
    (node 128 146563
    (node 130 0
    (leaf [(386,98044), (642,20073), (16514,52562), (65666,44284), (2097282,45232), (4194434,57805)])
    (node 160 0
    (leaf [(161,124025), (168,1237), (416,5724), (2208,38360)])
    (node 4224 14298
    (leaf [(4736,2566), (266368,61036), (2101376,13806)])
    (node 32896 4853
    (leaf [(33408,1661), (49280,75857), (295040,7715)])
    (node 524416 0
    (leaf [(526464,4249), (655488,7847), (4718720,5809)])
    (node 2097280 6779
    (leaf [(2162816,37270), (6291584,37221)])
    (leaf [(136,4436), (262272,28459), (392,4535), (147584,12767)])))))))
    (node 16384 0
    (node 16385 5049
    (leaf [(16641,15083), (17409,46378), (49153,21830), (147457,170586)])
    (node 16640 0
    (leaf [(17152,8056), (17664,8207), (82176,87490), (278784,5172)])
    (node 18432 2701
    (leaf [(18496,57181), (149504,25676), (542720,3020)])
    (node 16386 0
    (leaf [(16418,96616), (49154,463), (4210690,139094)])
    (node 278528 16609
    (leaf [(344064,79003), (802816,69181)])
    (leaf [(2113544,33649), (147968,18928), (180224,13999), (6307840,309)]))))))
    (node 65536 93959
    (node 65538 0
    (leaf [(65570,14465), (67586,30210), (69634,37966), (98306,49987), (196610,75043), (327682,65654)])
    (node 66560 16839
    (leaf [(66816,7405), (328704,43299), (590848,17284)])
    (node 589824 0
    (leaf [(589832,78675), (720896,6410), (4784128,21228)])
    (leaf [(69632,39675), (2162688,34858), (98305,7846), (327681,11777), (68096,34784), (70144,1981)]))))
    (node 1 0
    (node 257 0
    (leaf [(265,59457), (321,9599), (769,47035), (1281,65868), (4353,42750), (262401,8604), (2097409,57980), (4194561,14527)])
    (node 65 0
    (leaf [(97,24800), (2113,180139), (262209,71522), (524353,53465), (2097217,93609)])
    (leaf [(4099,57375), (33793,116268)])))
    (node 4194304 0
    (node 6291456 0
    (leaf [(6291464,52916), (6291488,65826), (6291712,40531), (6291968,51360), (6422528,16750)])
    (node 4718592 0
    (leaf [(4718624,6117), (4718848,228171), (4719616,52434), (4980736,11075)])
    (leaf [(4325378,681), (4196608,142807), (4456704,50148)])))
    (node 2048 0
    (node 2050 0
    (leaf [(2058,100872), (2562,85328), (133122,26588)])
    (leaf [(526336,59850), (133184,12455), (35328,94849), (2100224,70585), (530432,130904), (165888,57726), (2361344,7124)]))
    (node 4096 0
    (node 4098 0
    (leaf [(4162,68403), (4610,11634), (528386,11291)])
    (leaf [(4104,31476), (4608,67684), (4616,60104), (36896,8359), (299008,13057)]))
    (node 262144 0
    (node 262208 0
    (leaf [(262216,42148), (262240,42863), (262720,55653), (393280,42958)])
    (leaf [(294912,70687), (819200,772), (2883584,274)]))
    (node 1024 0
    (node 132096 0
    (leaf [(132128,332), (132352,219932), (132608,4662)])
    (leaf [(33792,1363), (525312,3581), (2130944,73427)]))
    (leaf [(520,525), (524296,4888), (2228256,47412), (32768,72784)]))))))))))))))

private def covers85_4 (a : ℕ) : Bool := decide (1000000 ≤ Cover24.score a dual85_4 + bonus85 a cuts85_4)

private theorem check85_4_0 : (((arcs24 4).drop 0).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_1 : (((arcs24 4).drop 100).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_2 : (((arcs24 4).drop 200).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_3 : (((arcs24 4).drop 300).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_4 : (((arcs24 4).drop 400).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_5 : (((arcs24 4).drop 500).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_6 : (((arcs24 4).drop 600).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_7 : (((arcs24 4).drop 700).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_8 : (((arcs24 4).drop 800).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_9 : (((arcs24 4).drop 900).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_10 : (((arcs24 4).drop 1000).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_11 : (((arcs24 4).drop 1100).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_12 : (((arcs24 4).drop 1200).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_13 : (((arcs24 4).drop 1300).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_14 : (((arcs24 4).drop 1400).take 100).all covers85_4 = true := by decide +kernel
private theorem check85_4_15 : ((arcs24 4).drop 1500).all covers85_4 = true := by decide +kernel

private theorem cost85_4 : lpCost (lpCap24 (model24 4)) dual85_4.coeff + extraCost85 cuts85_4 < 1000000 * 63 := by
  decide +kernel

theorem forbid85_4_aux (ok85_4 : GoodCuts85 cuts85_4) {C : Code} (h : Arc85 (model24 4) C)
    (ha : ∀ w ∈ C, mask w ∈ arcs24 4) : False := by
  apply Cover24.sound85 h ha 1000000 dual85_4 cuts85_4 ok85_4 cost85_4
  change (arcs24 4).all covers85_4 = true
  refine splitDual24 (arcs24 4) 0 _ check85_4_0 ?_
  refine splitDual24 (arcs24 4) 100 _ check85_4_1 ?_
  refine splitDual24 (arcs24 4) 200 _ check85_4_2 ?_
  refine splitDual24 (arcs24 4) 300 _ check85_4_3 ?_
  refine splitDual24 (arcs24 4) 400 _ check85_4_4 ?_
  refine splitDual24 (arcs24 4) 500 _ check85_4_5 ?_
  refine splitDual24 (arcs24 4) 600 _ check85_4_6 ?_
  refine splitDual24 (arcs24 4) 700 _ check85_4_7 ?_
  refine splitDual24 (arcs24 4) 800 _ check85_4_8 ?_
  refine splitDual24 (arcs24 4) 900 _ check85_4_9 ?_
  refine splitDual24 (arcs24 4) 1000 _ check85_4_10 ?_
  refine splitDual24 (arcs24 4) 1100 _ check85_4_11 ?_
  refine splitDual24 (arcs24 4) 1200 _ check85_4_12 ?_
  refine splitDual24 (arcs24 4) 1300 _ check85_4_13 ?_
  refine splitDual24 (arcs24 4) 1400 _ check85_4_14 ?_
  exact check85_4_15

end Rook

end

section
-- Dual85







namespace Rook

/-- LP dual certificates exclude 63 arcs on all five representative line systems. -/
theorem forbid85 {C : Code} (j : Fin 5) (h : Arc85 (model24 j) C) : False := by
  have ha := arcScan85 j h
  fin_cases j
  · exact forbid85_0 h ha
  · exact forbid85_1 h ha
  · exact forbid85_2 h ha
  · exact forbid85_3 h ha
  · exact forbid85_4_aux ok85_4 h ha

end Rook

end

section
-- Search24

namespace Rook.Search
set_option maxHeartbeats 0
set_option maxRecDepth 50000
open Finset

def run (A m n c d : Nat) (L : List Nat) : Nat → Nat → Nat → Nat → Bool
| 0, _, _, _ => false
| f+1, z, r, a =>
  if r == 0 then L.contains a else
  if c < r && trim (r-c-1) (z &&& m) == 0 then true else
  if d < r && trim (r-d-1) (z &&& n) == 0 then true else
  if trim (r-1) z == 0 then true else
  let y := z &&& (z-1)
  let i := (z-y).log2
  run A m n c d L f (y &&& ((A >>> (i*320)) &&& (2^320-1))) (r-1) (a+2^i) &&
  run A m n c d L f y r a

theorem bound {z m c r : Nat} {s : Finset Nat} {P : Nat → Prop} [DecidablePred P]
    (hit : ∀ i ∈ s, z.testBit i) (hm : ∀ i ∈ s, ¬ P i → m.testBit i)
    (hc : (s.filter P).card ≤ c) (hr : r = s.card) :
    (decide (c < r) && trim (r-c-1) (z &&& m) == 0) = false := by
  by_cases h : c < r
  · have ht : r-c-1 < (s.filter fun i => ¬ P i).card := by
      have := card_filter_add_card_filter_not (s := s) P
      omega
    have hz := trim_nonzero (r-c-1) (z &&& m) _ (by
      intro i hi
      obtain ⟨hi,hni⟩ := mem_filter.mp hi
      simp [Nat.testBit_and,hit i hi,hm i hi hni]) ht
    simp [h,hz]
  · simp [h]

theorem sound {A m n c d : Nat} {L : List Nat} {P Q : Nat → Prop}
    [DecidablePred P] [DecidablePred Q]
    (f z r a : Nat) (s : Finset Nat)
    (hit : ∀ i ∈ s, z.testBit i) (hm : ∀ i ∈ s, ¬ P i → m.testBit i)
    (hn : ∀ i ∈ s, ¬ Q i → n.testBit i) (hc : (s.filter P).card ≤ c)
    (hd : (s.filter Q).card ≤ d) (hr : r = s.card)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A >>> (i*320)) &&& (2^320-1)).testBit j)
    (h : run A m n c d L f z r a = true) : a + ∑ i ∈ s, 2^i ∈ L := by
  induction f generalizing z r a s with
  | zero => simp [run] at h
  | succ f ih =>
    rw [run] at h
    by_cases hr0 : r = 0
    · have hs := card_eq_zero.mp (hr.symm.trans hr0)
      simp [hr0] at h
      simpa [hs] using h
    have hnz := trim_nonzero (r-1) z s hit (by omega)
    simp only [bound hit hm hc hr, bound hit hn hd hr, beq_iff_eq, hr0, hnz,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    let y := z &&& (z-1)
    let i := (z-y).log2
    by_cases hi : i ∈ s
    · rw [← add_sum_erase _ _ hi, ← add_assoc]
      apply ih _ _ _ _ _ _ _ _ _ _ _ h.1
      · intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        rw [Nat.testBit_and,keep (hit j hj) hne,he i hi j hj hne.symm];rfl
      · exact fun j hj => hm j (mem_of_mem_erase hj)
      · exact fun j hj => hn j (mem_of_mem_erase hj)
      · exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) hc
      · exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) hd
      · rw [card_erase_of_mem hi,hr]
      · exact fun j hj k hk => he j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
    · exact ih y r a s (fun j hj => keep (hit j hj) (by rintro rfl; contradiction)) hm hn hc hd hr he h.2

end Rook.Search
#print axioms Rook.Search.sound

end

section
-- Prep24

namespace Rook
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Prep24

def row (x : ℕ) (L : List ℕ) : ℕ := L.foldr (fun y z =>
  let a := x &&& y
  (z <<< 1) ||| (if a &&& (a-1) == 0 then 1 else 0)) 0

def rows (L T : List ℕ) := L.foldr (fun x z => (z <<< 320) ||| row x T) (0:ℕ)

theorem row_bit (x : ℕ) (L : List ℕ) (j : ℕ) (hj : j < L.length)
    (h : let a := x &&& L[j]?.getD 0; a &&& (a-1) = 0) : (row x L).testBit j := by
  induction L generalizing j with
  | nil => simp at hj
  | cons y L ih =>
    change (((row x L) <<< 1) ||| (if (x &&& y) &&& ((x &&& y)-1) == 0 then 1 else 0)).testBit _ = true
    rw [Nat.testBit_or]
    cases j with
    | zero => simp at h; simp [h]
    | succ j =>
      have hz := ih j (by simpa using hj) h
      rw [Nat.testBit_shiftLeft]
      simp [hz]

theorem rows_bit (L T : List ℕ) (i j : ℕ) (hi : i < L.length) (hj : j < T.length)
    (h : let a := L[i]?.getD 0 &&& T[j]?.getD 0; a &&& (a-1) = 0) : (rows L T).testBit (i*320+j) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    change (((rows L T) <<< 320) ||| row x T).testBit _ = true
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [row_bit x T j hj h]
    | succ i =>
      have hz := ih i (by simpa using hi) h
      rw [Nat.testBit_shiftLeft]
      have le : 320 ≤ (i+1)*320+j := by omega
      rw [show (i+1)*320+j-320 = i*320+j by omega,hz]
      simp [le]
end Prep24

def packed24 (k : Fin 3) : Nat := Prep24.rows (cand24 k) (cand24 k)

theorem adj24 (k : Fin 3) (i j : Nat) (hi : i < (cand24 k).length) (hj : j < (cand24 k).length)
    (h : let a := ((cand24 k)[i]?.getD 0) &&& ((cand24 k)[j]?.getD 0); a &&& (a-1) = 0) :
    ((packed24 k >>> (i*320)) &&& (2^320-1)).testBit j := by
  have small : (cand24 k).length ≤ 320 := by fin_cases k <;> decide +kernel
  have hj' := lt_of_lt_of_le hj small
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,packed24]
  simp [Prep24.rows_bit _ _ i j hi hj h,hj']
#print axioms adj24
end Rook

end

section
-- Lit24

namespace Rook
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def lit24_0 : ℕ := ([
0x1e07d01ebfd072f7ffcbfd7efefceb0c001ffc37fffbff7ff7fffbfecffb3fffcd9bfdfff7f868001ae76981e7eb03ff7ffcee7b777afc09001ffc5bfffeff9fdffffdff3bfcefff7a67ff7ffdf818000fb89e81dfdd0cffdfff1efdfbbd7c06001ffffe39affdffffe3ddbffefffff77ffdbfb6feeb18f7800003c7dddfff068cffbf9fd9efbd60001ffffe2edffbffffe3f35fff7ffffbdffe7fe9ff9ce0fce0000639ef6fff0b733fefa7d7f3da50001fffff99bfbf77fffc3bf7ffdffeffefffdaff6bc73f0e600038177ffbff602fceff9be6dfe990001ffffee67fefbdfffc6cfbffeffbfffbffe7df9f45e71ba0006068fffdffb0d3f3dfedebfdf2a0,
0xfffdfff0e7dff8e6e1dc000602efff7ffed7f9df7ffbfff6bdc0bfdbfe4c87bd001ffffffedce7bdffff7ff1bbeff8bbe364000b0d1fffbfff3efe7afffdfff9f7034fe5ee9503fe000d2ffffffff3fe3e5ffffdffd7f8bbffffefffbfc0061f561e40782e3afffbffa3fbf6bed7f0380002dfffffff7f6fc37fffff7ffdfe66ffffffb7fec003e18dd19b8140ffbf7fedfe37fb3f8fb8450001bffffffdffbfc5bfffffdffb7b99ffffffebff8005e0f36e6600c33f6fbffb7dc3fd7f77d8ca001ff3e5fff7faffff6fffaffcbff7ff1eedfff7fff3900001f98567fec2b87ffcbffd77bdfb3903001ff9a5ffffdffbbffdfff5f7d7dfffe1dfdfff7fc7d000,
0x737febef37c252fb001ff2f97ffffcffffb3ff5fff3f7dd800003de0c7bff8fcfbffeffff7c4478fff7ffcbf5fd01f5b001ff659ff7fffdf7ffe7efbffe6f8fc0003c35c0d7fff1bbfbffeff3fe08df8fff7fcfeefd867ae001ffd87dffffff3fdffb3ffeffb9f0900035ce9703ffd6c7fefffbfff6b60ff3bfdff5ff7604f9f001fff0bf7fffffdfbffcdfffbfde7070001f717903ffbb39ffbffeffcdd90ffc7ff7e6fbba0376f001fffffbfc73dffffefff8f78fffe661eec000068ffbbffedfd9ff7dddfff6fec1e3fb3fd8b0577001ffffeffc5e3fffffbff8fcf7ffb991f980000b73fedfff3ff67fdef6fff9ff831cff5dd7286fb001ffffffdeb1f77,
0x7ffc3f37ffffdaffcfff97fffed7fe7ffc2b3df6983f9f77001ffff7fff397fb3e5c3b80008397ffefffc0ff7ff7ff5f7efff97ebffafbf7fe80ff72a43fe3bd001ffdfffff81f7fc5b9b30001581fffffdf5ceff7feffecffefff9de7ff67ff7f4c0ff9543ecedf001fff7ffff86f9fc36f4c8000e867ffffedf71ffdfbfff3bffbffe3dfff9dffdcf40ef9283f35ef0012cfffffbffdef2f9effffffe7f800a3f382b40ac73fffffdffbfe11fcffe4ffdff7be6fc1a1fd00185ffffbfffff7d87fdfffffffe0007c2dba36602b1ffffffdbff7583ffc7f8dffb3dfbbc62df7000c3fffeffffffcf0bff7ffffffb800dc1a6dc9b01ce7ffffff6ffce43ff7bf,
0x3ceffffffffcf0012f25e0f203dd8fffbfffdfff86ffdffffffbd036f4fdffffde6fe0713fcdf001c2feffffffffa000f85ad70958707fefffffffcf397ffdfffdffe9c1ff8ffcefffb7e30a7797f001ff7fe3f3ffcff6580000fce223ffd9ffb7ff8fffffdffe1ef6ffff7e7ef0c7b7ffdbe417bdff3001ffffb763fffdf2f800071bb046dfff3f7f7ff8fffffbffe1afeff3ffcdfc0d7f7feae429df7fc001fffbfc1fffff3f0a00056c75b07dffd9ffdfff3bffffefae77fbfff7f739703fdff4f0276ffd9001fffdfc27ffffdd860003b38ec877ffe6fff7ffc7fffffafb8ffeffcffbc7903ff7fcf81af7fe6001ffbffffc7d2ff9a43dd800015c7ff,
0xe1d5bfff7be7ff04adfff483cfdbbff100185d86002b1d60fffd83ffffff9feffdfffeff72fffffffcc5fbdffdfff36603def30bf3eeeff5000c3f0a001ce390ffff04ffffffefbfff7fffdfbd3ffffff73a7efbff3ffdb903f7da05e3f777fa000d23e42ec000b8ffffff8df4bffffffffc2fcbfffff6fff7ffc77eff97ffbffc23c921fcff937b0002dc3799800503fffffff607fbffffffff98bf7bff7feffff7fb97dbff7ff7bdcc0611fe3faddd0001bc5ae640030cfffffffa1bfcfffffffee74fbf7dfffbfffefee9efff9ffbf73002e1ff3fd6ee00170ffdfffffeff00147e61f40650fcf7ffffffcfc7d7dffffffd7e32b0fffcffebf1fe0cddfbbf,
0xc5bbf30001783b99df980009b71865e0f36e6600c32f079b70000ff17f37d6db0000047939283c07479ffffffffe7ce4fffffffeefe83fffffffffd701ffcfeefffeb0987fcffcff00000b84c2d5c2b0b85fffffffffd30bffffffffff15c7fffffff77eac3ffafff3bbf144bfe7faff001700003f07d0caffd7ffeffe37ffff17f3fffcfffff8df5fffd7ffbfc0cacffebff036ddf9ff3f0003c00176386c0deffffeffbfec7fffb363ffffdfffffa1bfffffebf3e40dfdffff54296fb97fcf001c2001c1f39270feffbffff7df97ffec1ffffff3fffe4e5ffffdfffe9270ff3feff843b6fe7f1f0012c2f800073847ffe2fe7fff3ffffebfffbff4efffffff,
0xd0000fe5eebdc3fe000d2be4eec002b83e5c7f800087d0bbe3fc000b0f05c61f561e40782e10fab0f0000bf4fcffc3be0003fc37ddc00703c5b9b30001581fd9cd98000973b86d607ae76981c36b039738000ff9763ecedf0002dc3799800503c7fdbb8001d81ee6eddc000662e83f607cc5b98141fb03662c0007d9fe3faddd0003fc5bf640070dc36f4c8000e867777a6400079c781ba18fb89e81c0dd0c79c4000ef9f93f35ef0002dc7fb9800507c36fdd8000f866667eec000668e81be18dd19b8140df0c668c0007f9fd2fade70001bc5ae640030cc7ff6c8001e86bbbfb64000b9d1867a1b73a6600c33d0db9d0000ee1ff3fd6ee0001bc7eeec0030c,
0x1eec000068eb18f781d183c758c7bc068c000fb3fdaf8d77001f23e43fc000fa9a43dd800015c7771eec0000fcf390d701f985669c82b80fcc000df7bcbf9f77000db3fe2ec000bcf5a3f300003b3b991f980000b71ce0fce16e0638e707670b70000ff5dd7396fb000d23e42ec000b8be43ff800017d3bb1ffc0000bf15c0df417e0478ae02fa0bf00009f5fcff937b001addb7998005633ffc3b8001c398e6e1dc000602c73f0e7c05b81619f873602c000fdbfe5fa7bd001f29a5ddc002723e5c3b80008390ffe1dc000f03c7d60e5e07d01e3e9072f03c000f72fc7fe3bd000dbf5ae640039c3ffc6c8001c4e8bbe364000b0d05e71bb61a60682f389db0,
0x1c7d86003b9f70f0a00056c75b0709cc1b5ce9703eed6c6000699de42b6000034cef4fd376ffd900185d86002b1d60f8e00076e7db8606ec1f98b6602f3f6e60003997583b700001ccbf0bf3eeeff5001c7f0a003eef90d860003b38ec87077825f717903b9bb380001ee3dc1d900000f71fcfa3af7fe600185f8e002f3d60d860003f78fd86067c2dba36602b1bf780001bc7581fb00000de3f8fb3ef3df5000c3f0a001ce390f8e0007bbbec830bf826e74b901de7bba0006668ec3d900003334bcde3f777fa000c3f8e001de3b0f0a0005fcf7b0309dc1a6dc9b01ce5fce0006638e42f60000331cbcfd3f6defa001ad3fe39800067db63dd80003de666,
0xe0000638e70767000031cfa7d7f3def20017c2f80007f8cf6580000fce223dd817903de0c7bee8fce00007bd23444700003dedbf47fbdff30012c2f8000738476f80000ffe267ce417f03ab04aef38ffe00003d711c4cf00001eb59fcfdbbff1001addb6002b1d633fe00070e7c398e6e1df80b602c73f0e6000381619f8730001c0bf9be6dfefb4000dbf5a001ce39c3fe00071bbc4e8bbe366c34b0d05e71ba00060682f389d0003034fedebfdf3f80017c658003eec8d2f800071bb0468fca363c35c0d47ff1ba000786a33e08d0003c35eaecbddf7fc0012c6f8002f3c472f800071ff0678e4a3f382b40ac73f1fe000385611e0cf0001c2b79ecfddeff4,
0x4592f25e0f203dd800037de8c7b868001bef6f810340008c7b7c04ff5f78fecf001c7001c1fb9f70f0b98356c75b070900035ce9703ee8001ae7699de4000097034cef5ff7727f9f001c2001c1f39270b85d83e4e493870f0003dcff7037d0001ee7d11ebc0000f70288f95fb6fe7f1f001c7001c27eef90d86f04bb38ec87070001f717903b98000fb89ee3dc00007900f71e6fbbac7f6f001c2001c3f7d2f0984f85ad709587070001ff37f03390000ff995669c00007f00ab397fb9ee7f2f001ad3fe00073867db60000f783de6661eec3a3068eb18f7800003c758c7bc00001e3f9fd9efbd71000db3fe0005e0bcf5a0000fce3b3b991f982dc0b71ce0fc,
0xfc2bfc36ddf9ff3f001f2001ddf392723e5c3be0e48390ff0003c0ff03c7d0001e07d01e3e8000f03e80fd7efefceb1d0017c001763eec8d2f946c71bb0468fc0003c35c0d47f8001e1af86a33c000c0d7c35cfeefd977ae001700017f37d0ca2e147e61f40650fc0003c3fc0fc7d0001e1fd07e328000c0fe83fc7eeed9fb3f0003f001ddf81f03c5b9b35607581fd900035ce973b868001ae76981c34000973b4c0e7b777afe8f0003f001f6786f0dc36f4cba18e867770001f7179c7818000fb89e81c0c00079c4f40efdfbbd7d4f0003c00176386c0d47966c7a1b206dfc0003f75c8d7878001fbafe8103c000c8d7f404fd6fb97fcf0003c0017f387c0f,
0x7c2dba36600003f78dd19bc6001fb06600de33dfbbc73df700000b85c3f7d2f0000f85ad709580007c2dff37f00002d70ff995660012b07f00ab3b7eb9e7797f00000f8ec2dde3b0001b835fcf7b0000dc1a6dc9b00005fcf36e6638002f609b0331cbef37e6dafb00000b84c2d5c2b0001f87edf4978000fc3eefcbb00006df577e44780012f0bb0223cb66bfe7faff001f20003fc7d0fa9a43dd8d7015c77700003f30fcf3900001f985669c80000fcc2b3d77bdfb3f270017c0003f07f8cf6582f20fce223dd800003de0c7bee80001ef07bd2340000c783decbf5ff8df5b001700003f07d0ca2e02fe0df40655fc00003ff0cff7d00001ff857e3280000c,
0x6f9392f3c4700147e71ff067800a3f382b40ac0071ffc15b8560020cf40adc2b7be6fcde9fd000002e17f37d0ca00147e61f4065000a3f3c3fc0fc0061f5e1fd07e0000cac0fe83f1fe2eddfbbf00000c7fb9a83d07000fddbe18f860007eedba3668c003e18dd19b80001f0c668cdc07fb3f8fbce700000c7eeed8630c001bf35e0f783800df9a6dc9b70005e0f36e6600002f079b733003fd7f77d8db000004797f387c0f0012f25e0f20380097937de8c78005e0fbef6f800024078c7b7c06fe5f53fcdf0000047939283c070016fe7e1f207800b7f3bab44ac007e1fdd5bb8000240f44addc06ba7fcffcff00000f8f81af3d60000f85bf78fd8000,
0x1c36b03973b4c0ffb777efc890002dc3799a81d03c7fdbbf607d81ee6eddf98b662c000000000000141fb03662dcc07dbff7fec850003fc5bf6786f0dc36f4cba18e867777a65f7179c40000000000001c0dd0c79c4f40efdfbbf7c460002dc7fb9a83d07c36fddbe18f866667eedba3668c000000000000140df0c668cdc07fbffafbc450001bc5ae658630cc7ff6cfa1be86bbbfb66e74b9d00000000000000c33d0db9d3300eedffbff0ca0001bc7eeed8630cc5bbf35e0f783b99df9a6dc9b700000000000000c32f079b73300ffd7f77d8ca00000be4eed5c2b8001c7fe1f487d000e3fec3cb0f00061f561e40780010fab0f203cbf6bed7f2be,
0xf5a3f30fce3b3b991f982dc0b700000000000000e707670b7031cff7dff3da52000d23e42ec5c0b8be43ff8df417d3bb1ffc2fc0bf00000000000000ae02fa0bf023c9f7fdffda32001addb799ab1d633ffc3bf0e7c398e6e1df80b602c000000000000019f873602dc0bfdbfedfe994001f29a5ddf392723e5c3be0e48390ffe1dfc0ff03c00000000000003e9072f03e80ff7efeffeb1c000dbf5ae65ce39c3ffc6cf1bbc4e8bbe366c34b0d000000000000002f389db0d3034fedeffdf2a8000d2be4eed5c2b83e5c7fe1f487d0bbe3fec3cb0f000000000000002e10fab0f203cbf6fefff2380003fc37ddf81f03c5b9b35607581fd9cd9b5ce973800000,
0x1ccbf9bf7ffed90001fff5a003eef9ddb60003b38ece7777a65f7179c40000000000001dcdd9c0000f71fefebbf7d60001adffe002f3d67db60003f78fde6667eedba3668c000000000000158dfbc0000de3f9ffbefbd60000dbf5a001ce39cffe0007bbbecebbbfb66e74b9d00000000000000ef3d9d0003334fedebfff2e0000dbffe001de3bcf5a0005fcf7b3b99df9a6dc9b700000000000000e72f67000331cfefd7f7dad0001ad3fe39873867db63dd8f783de6661eec3a3068c000000000000158c7bc068c1e3fbffdefbd61001f23e43fc7d0fa9a43dd8d7015c7771eec3f30fcc00000000000009c82b80fcc2b3df7bdffb923000db3fe2ec5e0bc,
0x1ffc3ab06ac000000000000159c7ff00001ebf9fdfffbd70001ffdb6003b9f733fe00070e7c398ffe1dfc0ff03c00000000000003ff8730003c0ffdfe6ffeb90000dbffe001de3bc3fe00071ffc7f8bbe3fec3cb0f000000000000002f38ff000303cfefeffff2b0001fff5a003eef9d3fe00071bbc4e8ffe367c35f0d400000000000003ff89d0003c35fefebfdf3a0001adffe002f3d673fe00071ffc7f8e6e3ff82b60ac000000000000019f8ff0001c2bf9fefdfe9b0001ffdb6003b9f73f5a00056c75b1fd9cd9b5ce97380000000000001e76b6300034cefdfd77efe90001addb6002b1d63ffe00076e7db9ee6eddf98b662c000000000000159fb7300,
0x1f2001ddf39272be5dbbe4e49397ff0003dcff73c0000000000000be8000f73e88fd7ffefefb0d001ff001f67eef9ddb6f4cbb38ece7770001f7179c40000000000001dcc00079c4f71efffbbd7d06001f2001fff7d2fa9a4fddad7095c7770001ff37fcc00000000000009c80007fccab3d7fbdff7907001ff3fe0007f8ffdb60000f783de7771eec3f30fcc0000000000001dcc7bc00003f3fbfd9ffbd60000db3fe0005e0bcffe0000ffe3ffbbb1ffc2fc0bf00000000000000ef07ff000033cfa7dfffda70001ff3fe0007f8fff5a0000fce3b3fd91f983de0f780000000000001e7476700003defbfd7fbde50001ad3fe00073867ffe0000ffe3ffee6,
0x3fc000f0d7c35effeffd730c001f2001fff7d2fa3e5c7fe1f487d0ff0003c3ff0fc00000000000003e8000f0fe83fd7efefdfb0c0003f001ddf81f03c7fdbbf607d81fff0003dcff73c0000000000001c3c000f73fcc0e7bff7efc0d0003f001fff87f0fc36fddbe18f867770001ff37fcc0000000000001c0c0007fccfc0effffbf7c070003f001f6786f0dc7ff6cfa1be86fff0003f75f9d40000000000001c3c000f9d7f40efdffbd7c0e0003f001fff87f0fc5bbf35e0f783fd900037de9f780000000000001c340009f7b7c0eff7f7afc0b001ff001ddfb9f73f5b9b356c75b1fd900035ce97380000000000001e74000973b4cef7ff77afe09,
0x1bf35fcf7b3800df9a6dc9b700000000000000002f679b7331cbff7ff7d8da00000be4eed5c2b8001fffedf497d000fffeefcbbf000000000000000012fabbf223cbf6bff7f83a001ff0003fc7f8ffdb63dd8f783de77700003f30fcc0000000000001dcc0000fcc3f3dfffdfb3d03001ff0003fc7f8fff5a3f30fce3b3fd900003de0f780000000000001e740000f783dedffdffade03001f20003fc7d0fabe43ff8df417d7ff00003ff0ffc0000000000000be80000ffc2bfd77fdfbfb03001ff001ddfb9f733ffc3bf0e7c398ff0003c0ff03c00000000000003fc000f03fc0ff7ffefceb0c001ff001f67eef9d3ffc6cf1bbc4e8ff0003c35f0d400000,
0xfe83fbfebedff83c00000c7ffff87f0f000fddbe18f860007eedff37fcc0000000000000001f0c7fccfc07ff3faff84700000c7eeed8630c001ffffe1ff87800fffeefcbbf00000000000000003f0fbbf33003fd7ff7f8ca00000c7ffff87f0f001bf35e0f783800df9b7de9f780000000000000002f079f7b7c07ff7f77f8cb00000c7fb9a83d07001ffffe1ff87800ffffbab66ac0000000000000003f0f66addc07fb7fcff8c500000fffb9af3d67000fddbf78fde0007eedba3668c0000000000000001fbc668cde37ffbfcfb86500000be5fff7d2fa000fddad7095c0007eedff37fcc00000000000000012b87fccab3bfebdeff82700000ffeeedde3bc,
0x3b9bb38fb89ee3dc1d907900f71fefbba437ef00185f8f81af3d60d86f85bf78fd800000000000002b1bf78dd19bc7581fb06600de3fdfbbc62df7000c3f0ac25ce390f8ff04fbbbec800000000000001de7bbb73a6668ec3d90b903334bedfbe457fe000c3f8ec2dde3b0f0bb835fcf7b000000000000001ce5fcf36e6638e42f609b0331cbeff7e256fb00000ffeeedde3bc001c7ff1ffc7f800e3fec3cb0f000000000000000038ffb0f303cbfeffd7f0b800000fffb9af3d67001c7ff1ffc7f800e3ff82b60ac00000000000000038ff60adc2b7feffcfe8b400000be5fff7d2fa001c7fe1f487d000e3ffc3ff0fc00000000000000010faf0,
0x1addb799ab1d633ffc3bf0e7c398000000000000073f0e7c05b81619f873602dc0bfdbfecca7bd000dbf5ae65ce39c3ffc6cf1bbc4e800000000000005e71bb61a60682f389db0d3034fedefd543fe0017c659763eec8d2f946c71bb046800000000000007ff1bbe1af86a33e08dc0d7c35efeefd967fe0012c6f9392f3c472f947e71ff0678000000000000073f1ffc15b85611e0cf40adc2b7beefc9a7fd001c7d87c1fb9f70f0b98356c75b000000000000003eed6c7ae7699de42b6097034cef5ff7624fdf00185d8781ab1d60f8fd83f6e7db800000000000002f3f6e7cc5b997583b706601ccbf5bf7c62ffd001c7f0bc27eef90d86f04bb38ec8000,
0x8dd19bc758dfbc668c000ffbfd8f05f7000dbf5ae640039cffff6c8001ece80000000000001de7bbb73a6668ef3d9db9d0000fe5ffb507fe000dbffeeec003bcf5bbf300017b380000000000001ce5fcf36e6638e72f679b70000ff5ff7286fb001ad3fe39873867db63dd8f783de00000000000002b18f781d183c758c7bc068c1e3fbffdcb0d77000db3fe2ec5e0bcf5a3f30fce3b380000000000001ce0fce16e0638e707670b7031cff7dff296fb0017c2f83f07f8cf6582f20fce22380000000000003ee8fce1ef07bd2344470c783dedbf5fd09ffb0012c2f8390738476f82fe0ffe26780000000000002f38ffe1d583d711c4cf04ac1eb5bfdfc98ff7,
0x3ffc7f8001c7f800000000000005e71ff61e60782f38ffb0f0000ff5fed583fe001fff5bf640079d3ffc6c8001c4e800000000000007ff1bbe1af86a3ff89df0d4000ffdee9d07fe001adfffb98005673ffc7f8001c7f8000000000000073f1ffc15b85619f8ff60ac000ffbfecd87fd001ffdb7ddc00773f5b9b300015b180000000000003eed6c7ae7699de76b639738000ffbf67287df001addb799800563fffdbb8001db980000000000002f3f6e7cc5b99759fb73662c000fdbfe4e87fd001fff5bf640079ddb6f4c8000ece00000000000003b9bb38fb89ee3dcdd9c79c4000ffdf9ad07ef001adfffb9800567db6fdd8000fde00000000000002b1bf7,
0xd7f75cffefd877ef0017c0017f3ffccf6592f25fcf22380000000000003ee8001bef6fbd2340008c7b7decff5fd05fdf001ff3fe3fc000ffdb63dd80003de00000000000003b98f781f987e7dcc7bc0fcc000ff7fdab0777000db3fe2ec000bcffe3ff80003ff80000000000001de0ffe17e0678ef07ff0bf0000ff5fdf387fb001ff3fe3fc000fff5a3f300003b380000000000003ee8fce1ef07bde747670f78000ff7dd7287fb001ad3fe39800067ffe3ff80003ff80000000000002f38ffe1d583d759c7ff06ac000fb3fdcb87f7001ffdb7ddc007733ffc3b8001c39800000000000007ff0e7e07f81e3ff873f03c000ffbfe5c87bd000dbffeeec003bc,
0x3ff8001ee7f99ffc0000f703ccff5ff7e06f9f001c7001c3fffff0d86f85bf78fd800000000000003b98000ff99fe7dc00007f00ff3f7fbbe03f6f001c7001c27eef90f8ff04fbbbec800000000000003ff8001fbafeebfc0000f903f75e6ffbe077ef001c7001c3fffff0f0bb835fcf7b000000000000003ee8001bef6fbde400009f037def7ff7e05fdf001ff001ddfb9f73f5b9b356c75b180000000000003ee8001ae7699de74000973b4cef7ff7704f9f001ff001f67eef9ddb6f4cbb38ece00000000000003b98000fb89ee3dcc00079c4f71efffba8376f0017c001763eec8d6f966c7bbb24680000000000003ff8001fbafeeb33c000c8,
0x1ff0003fc7f8ffdb63dd8f783de00000000000003b980001f987e7dcc0000fcc3f3dfffde81f670017c0003f07f8cf6f82fe0ffe26780000000000003ff80001ff87ff33c0000cfc3ffcbfdfd81f7f001ff0003fc7f8fff5a3f30fce3b380000000000003ee80001ef07bde740000f783dedffdff01f5b001ff001ddfb9f733ffc3bf0e7c39800000000000007f8001e07f81e3fc000f03fc0ff7ffed8679d0017c0017f3ffccf2f947e71ff067800000000000007f8001e1ff87e33c000c0ffc3fcfeefd867bf001ff001f67eef9d3ffc6cf1bbc4e800000000000007f8001e1af86a3fc000f0d7c35effefd867ae001c7001c1fb9f70f8fd83f6e7db8000,
0xf77e6678003ff0bb0333cbefbfc652ff00000f8fc3fffff0001b835fcf7b000000000000000005fcfbef6fbc002f609f037debff37c25eff00000f8f81af3d60001f87ffffff800000000000000007fffdd5bbd6003ff06601deb3dfbfc62dff00000fffb9af3d67000fddbf78fde00000000000000003f78dd19bc6001fbc668cde37ffbfc72df700000ffeeedde3bc001bf35fcf7b380000000000000005fcf36e6638002f679b7331cbff7fc2d2fb000006f97f3ffccf0012f25fcf22380000000000000005fcfbef6fbc0024478c7b7de7fe5fc0deff000006f9392f3c470016fe7fff26780000000000000007fffdd5bbd60024cf44addeb7be7fc1adff,
0x7077825f717903b9bb38fb89ee3dc1d907900f71fefa1af7fef001c2b85c3f7d2f000000000000007077c2dff37f03392d70ff995669c12b07f00ab3b7eb0af7f7f00000ffeeedde3bc001c7ff1ffc7f800000000000000071ff61e60780038ffb0f303cbfeffc5c2fe000006f97f3ffccf00147e71ff067800000000000000071ffe1ff87e0020cfc0ffc3f7fe6fc1e3ff00000fffb9af3d67001c7ff1ffc7f800000000000000071ffc15b8560038ff60adc2b7feffc5a1fd00000f8fc3fffff0000f85bf78fd800000000000000003f78ff99fe6001fb07f00ff3bffbbc63dff00000f8ec2dde3b0001f87ffffff800000000000000007ff,
0xfe83fdfe0cddfbbf0003fc37ddf81f0300000000000007d9cd9b5ce973b86d607ae76981c36b03973b4c0ffb563efedf0003fc5bf6786f0d00000000000007777a65f7179c781ba18fb89e81c0dd0c79c4f40efd293f7def0003c45976386c0d00000000000005fcb363f75c8d787fa1bfbafe8103e40dc8d7f406fc4b3dffef0003c4797f387c0f00000000000005d897937de8c7b86de0fbef6f810364078c7b7c06fe473bfedf001c7d87c1fb9f700000000000000709cc1b5ce9703eed6c7ae7699de42b6097034cef5f1276ffdf001c2985c1f39270000000000000070fec1fdcff7037d64e5ee7d11ebc1270f70288fb5eb07effbf001c7f0bc27eef90,
0x7eec0007fcf392d70ff995669c92b87fcc000ff6b83fbf7f001f23e43fc7d0fa00000000000007771eec3f30fcf390d701f985669c82b80fcc2b3df698bfbf770017c2f83f07f8cf00000000000005d817903de0c7bee8fce1ef07bd2344470c783dedbe457bdffb001702e03f07d0ca00000000000005fc17f03ff0cff7d0df41ff857e3280ca0cfc2bfdb60cfbff7f001f29a5ddf3927200000000000000ffe1dfc0ff03c7d60e5e07d01e3e9072f03e80ff7ea47febbd0017c659763eec8d00000000000000fca363c35c0d47ff1bbe1af86a33e08dc0d7c35efe4a9df7fe001702e17f37d0ca00000000000000fca3f3c3fc0fc7d61f5e1fd07e3280cac0,
0x3fc7fffc0070f00000000000007777eec0007fcf81be18ff99f81c0df0c7fcc000ff9383fbdef0003fc5bf640070d00000000000007fffb64000f9d787fa1bfbafe81c3fd0df9d4000ef9683ff7ef0003fc7fffc0070f00000000000007d9df980009f7b86de0fbef6f81c36f079f78000ff9543fdedf001ffdb7ddc0077300000000000007d9cd98000973beed6c7ae7699de76b639738000ffb543ecfdf001f29a5ddc0027200000000000007ffeddc000f73f7d64e5ee7d11ebe9272f73c000f72b43fefbf001fff5bf640079d00000000000007777a6400079c7b9bb38fb89ee3dcdd9c79c4000ffda83f37ef001f2be5ffc002fa0000000000000777,
0x81f987e7dcc7bc0fcc000ff7983f9f77001ff3fe3fc000ff00000000000007d91f980000f7bee8fce1ef07bde747670f78000ff7543b9ffb001f23e43fc000fa00000000000007ff1ffc0000fff7d0df41ff857ebe82fa0ffc000df69c3f9f7f001ffdb7ddc0077300000000000000ffe1dc000f03c7ff0e7e07f81e3ff873f03c000ffae43fe7bd001fff5bf640079d00000000000000ffe364000f0d47ff1bbe1af86a3ff89df0d4000ffce83de7fe001f2be5ffc002fa00000000000000ffe3fc000f0fc7d61f5e1fd07e3e90faf0fc000ff6ac3fe3bf0003fc37ddc0070300000000000007ffeddc000f73f87f607ee7f981c3fb03f73c000ff9743fefdf,
0x70ff827f75f903fffbba0007eebfc3d900003f75fcf83bf7ffe001c7f8e003ffff00000000000000709dc1b7de9f03eedfce0006fbde42f6000037defcf0376fffb001ffdb6003b9f7300000000000007d9cd9b5ce973beed6c6000699de76b6300034cefdf427effd9001fff5a003eef9d00000000000007777a65f7179c7b9bb380001ee3dcdd9c0000f71fef81bf7fe60017c658003eec8d00000000000005fcb363f75c8d7fffbba0007eeb33e48d0003f75eae43bdfffe0017c6f8003ffccf00000000000005d897937de8c7beedfce0006fbd23644700037defbe437bfffb001ff3fe3fc000ff00000000000007771eec0000fcfb98f7,
0x3ffdbe41fbfff3001ff3fe0007f8ff00000000000007d91f983de0f7bee8fce00007bde7476700003defbf417bdff3001ffdb6003b9f7300000000000000ffe1dfc0ff03c7ff0e6000781e3ff8730003c0ffdec27fefbc0017c6f8003ffccf00000000000000fca3f3c3fc0fc7ff1fe000787e33e0cf0003c3ffbe42ddfffc001fff5a003eef9d00000000000000ffe367c35f0d47ff1ba000786a3ff89d0003c35feec2bdf7fc001c7d86003b9f70000000000000070fec1fdcff703fff6e6000799ffc3b700003ccff4f827efffd001c7f8e003ffff000000000000007077c2dff37f03b9bf780001fe7dc1fb00000ff3fcf81af7ff7001c7f0a003eef90,
0xdc1b7de9f00005fcfbef6fbc002f609f037debfe1366feff00000b85c3f7d2f00000000000000000fc3ffffff00006df5fffd57e0012f0ff02abfb7e30e7fbff00000be5fff7d2fa00000000000000007eedff37fcc002d70ff995660012b87fccab3bfe38aff97f000006f97f3ffccf000000000000000097937de8c78005fcfbef6fbc0024478c7b7de7fe0753feff000002e17f37d0ca0000000000000000b7f3fffccfc006df5fffd57e0000caccfeabf1fe0cdffbff001ff3fe0007f8ff00000000000007771eec3f30fcfb98f7800007e7dcc7bc00003f3fbf81bfbf730017c2f80007f8cf00000000000005fc17f03ff0cffff8ffe00007ff33c4cf00,
0x6f97f3ffccf0000000000000000a3f3c3fc0fc0071ffe1ff87e0020cfc0ffc3f7fe0eddfbff00000be5fff7d2fa0000000000000000e3ffc3ff0fc0061f5e1fd07e0010faf0fe83fbfe2cdffbbf00000c7ffff87f0f00000000000000007eedff37fcc003e18ff99f80001f0c7fccfc07fe392ffcef000004797f387c0f0000000000000000b7f3fffccfc007e1ffffff8000240fccfffc06fe0f1ffcff00000c7ffff87f0f0000000000000000df9b7de9f78005e0fbef6f80002f079f7b7c07fe1737fcdf00000f8fc3fffff000000000000000007c2dff37f00003f78ff99fe6001fb07f00ff3bfe31a77dff00000f8fc3fffff00000000000000000,
0xb73a6600c33d0db9d33002e1ffbff6ee000000000000000047966c7a1b206dfcb363f75c8d787fa1bfbafe8103e40dc8d7f404a96fbdffef00000000000000004796fe7e1f207ce4b7f3bab44ae83fe1fdd5bb8101e40f44addc04997fdffdff0000000000000000f8fd83f6e7db8606ec1f98b6602f3f6e7cc5b997583b706601ccb30bf7eeeffd0000000000000000b85d83e4e493870fec1fdcff7037d64e5ee7d11ebc1270f70288f943b6feffbf0000000000000000f8ff04fbbbec830bf826e74b901de7bbb73a6668ec3d90b903334a45fbf777fe0000000000000000b85f87edf497830bfc3eefcbb015c6df577e4478ac12f0bb0223c945bff7fbff,
0xffff6c8001ecebbbfb64000b9d1de7bbb73a6668ef3d9db9d0000ae1ffbfd7fe0000000000000000be5fff800097d3bbfffc000bbf15c6df577e4478ae12fabbf0000961fcffd3ff0000000000000000be43ff8df417d3bb1ffc2fc0bf15c0df417e0478ae02fa0bf023c925fdffdb7b00000000000000006f82fe0ffe267ce417f03ab04aef38ffe1d583d711c4cf04ac1eb493dfdbbff700000000000000002e02fe0df40655fc17f03ff0cff7d0df41ff857e3280ca0cfc2bf036ddfbff7f0000000000000000c7fdbbf607d81ee6eddf98b662e83f607cc5b98141fb03662dcc0619ff7feddd0000000000000000c7ff6cfa1be86bbbfb66e74b9d1867a1,
0xfc000931fcff9f7f0000000000000000c7fdbb8001d81fffeddc000f73f87f607ee7f981c3fb03f73c000651fe3fefdf0000000000000000c7ffff8001f87bbbfffc000bbf1867e1f77e6600c33f0fbbf00002e1ff3fd6ff0000000000000000c7ff6c8001e86ffffb64000f9d787fa1bfbafe81c3fd0df9d40006e1ff3ff7ef0000000000000000c7ffff8001f87ee6fffc00066ae83fe1fdd5bb8141ff0f66ac000691ff3fadff0000000000000000fffdbb8001db9ee6eddc000662ef3f6e7cc5b99759fb73662c000711fe7faffd0000000000000000be5dbb80009397ffeddc000f73f7d64e5ee7d11ebe9272f73c000951fc7fefbf0000000000000000,
0xeddf98b662ef3f6e6000399759fb730001ccb70bf7ffeff50000000000000000ffe0007bbbecebbbfb66e74b9d1de7bba0006668ef3d9d0003334a85ebfff7fa00000000000000006f80007bbb246dfcb363f75c8d7fffbba0007eeb33e48d0003f7548dcbfdfffe00000000000000006f80007fff267ce4b7f3bab44aef3fffe0003bd711e4cf0001deb48bcfdffff50000000000000000ffe3ff80003ffbbb1ffc0000bf1de0ffe17e0678ef07ff0bf00009a1fdff97fb0000000000000000ffe3ff80003ffee61ffc00006aef38ffe1d583d759c7ff06ac000591fdff8ff70000000000000000be43ff800017d7ff1ffc0000fff7d0df41ff857ebe82fa0f,
0x6f80000ffe267dfc17f03ff0cffff8ffe00007ff33c4cf00003ff487cffbfff30000000000000000ffe0000ffe3ffee61ffc3ab06aef38ffe00003d759c7ff00001eb583dfffbff10000000000000000f8e00076e7db870fec1fdcff703fff6e6000799ffc3b700003ccfb0bf3fefffd0000000000000000f8e0007fffff830bfc3eefcbb01de7ffe0006678ec3ff0000333cb05f3f7fffa0000000000000000f8e0007bbbec870ff827f75f903fffbba0007eebfc3d900003f75a0de3ff7ffe0000000000000000f8e0007fffff8606fc3fbab6602f3fffe0003bd7583ff00001deb30bf3effff50000000000000000ffe00076e7db9ee6,
0x1ee7f99ffc0000f703ccf84bf7fe7f9f0000000000000000f8ff04fbbbec870f0003f75f903ff8001fbafeebfc0000f903f7584dfbfc7fef0000000000000000b85f87edf497870f0003fffff037d0001fffd57ebc0000ff02abf847bffe7f3f0000000000000000be5dbbe4e49397ff0003dcff73f7d0001ee7d11ebe8000f73e88f853fefeff1f00000000000000006f966c7bbb246dfc0003f75c8d7ff8001fbafeeb33c000c8d7f7542deff97fef00000000000000002e16fe6df40655fc0003fffccff7d0001fffd57e328000ccfeabf036fff9ff3f0000000000000000ffe0000ffe3ffbbb1ffc2fc0bf1de0ffe0000678ef07ff000033c985dfffdff2,
0x16fe6df4065000b7f3fffccfc006df5fffd57e0000caccfeabf0363fdffbff00000000000000006f82fe0ffe267dfc00003ff0cffff80001ff87ff33c0000cfc3ff437dff9ff7f0000000000000000be43ff8df417d7ff00003ff0fff7d00001ff857ebe80000ffc2bf837fdfbff3f0000000000000000c7fdbbf607d81fff0003dcff73f878001ee7f981c3c000f73fcc0459ff7eff8f00000000000000004796fe7e1f207dfc0003fffccff878001fffff8103c000ccfffc04397ff9ffcf0000000000000000c7ff6cfa1be86fff0003f75f9d7878001fbafe81c3c000f9d7f40469ffbd7fcf0000000000000000f8fd83f6e7db870f0003dcff703ff800,
0xfffc00b87fdffcff0000000000000000001ffffe1ff87800ffffbab66ac007e1fdd5bb80003f0f66addc02997fcffcff0000000000000000001f87ffffff8000fc3eefcbb00007fff77e6678003ff0bb0333c345bfe7faff0000000000000000001f87ffffff8000fc3fbab6600007fffdd5bbd6003ff06601deb30bbfc7fdff0000000000000000001f87edf4978000fc3ffffff00006df5fffd57e0012f0ff02abf146bfe7fbff0000000000000000001fffedf497d000fffeefcbbf0006df577e44780012fabbf223c164bff7faff00000000000000000016fe7fff267800b7f3bab44ac007fffdd5bbd60024cf44addeb09a7fcffdff0000000000000000,
0x1ffffe1ff87800fffeefcbbf0007e1f77e6600003f0fbbf33002e17ff7f8ff00000000000000000016fe7e1f207800b7f3fffccfc007e1ffffff8000240fcc
] : List ℕ).foldr (fun x y => (y <<< 2048) ||| x) 0
def lit24_1 : ℕ := ([
0xefddfe5ccbbb7f7fefdf98197fdf730c00000000000000000000000000000000f3f7ffdfbffa7f9fbbeefcbf93fcfdfff7cfe01bf6eefc0900000000000000000000000000000000f7ffffefdfae7f8fd7f77b5f63fdffbffbb7e00f7b777c0600000000000000000000000000000000feffd9ffefef9ff17e77ebef7c7fbff67fbbe9c1af7bb96000000000000000000000000000000000fe9fdffff7ff97f2fe6bf5f79cbfa7f7fffdb1e1debdde5000000000000000000000000000000000ff7fe77ffbfbe7f9bf8fdefafd3fdff9dfde9e21b6ffe99000000000000000000000000000000000ffbfeffffcffc7f6df95bf7dee3faffbfdff1661db5ff2a0,
0xffffff7739fbeffdbfbf8e28ff7ffdfbc5c87efba7ca83fd00000000000000000000000000000000fffffff570fff7fedfdd9651efbff6ffcd583ffddbd507be00000000000000000000000000000000dffdbfb7fe7dfcff6dfd8ffa6f77ff6fedff8478eddbe834000000000000000000000000000000007ffe7febff9f78ffb3ff4fee39dfff9ffaff838ef7f3b8c5000000000000000000000000000000003ffafffdfe9ff9ffd1feb7f736cffebffd7f8795f9edd84a00000000000000000000000000000000edeffefeffe5ff6f7d7bf9b7c6fb7bffbfbfd8076dbeda0300000000000000000000000000000000fdffffbf7f71ff4f,
0x3fbefdff30735ef00000000000000000000000000000000ffff7ff1cfbffcfff7ff83ca7de7ff8efc23effebd7829f700000000000000000000000000000000bffffff1f4dffbfff9ff85b5bec7efcffc6537fedcf856fb00000000000000000000000000000000fbfffffe1bfaffbfffeef013d7fc5ffdfe06febf3ce84f5f00000000000000000000000000000000fffffffa0fef7fcffff7680debfe7fdefe03fbdf5f7037af00000000000000000000000000000000fffffdfac7efbffb7effc9c37dfff3f73ab07befe7b305f700000000000000000000000000000000ffdffffce5ffdff7ff7bb1a59effb2ff3d387ff7ebac867b0000000000000000,
0xdffc3ebfff7ffeffe168f7fe9fe77f0cae7fdffe7c08fa7f00000000000000000000000000000000ff7fc35fffffeffdf802ffbff67ecfc0d7effffb9c2cffd900000000000000000000000000000000ffff41efffffbffef6057fdff9bfcf807af7ffef1c537fe600000000000000000000000000000000ffef9cbffff7ff7f6868fdf7defbf36703f9fdffec879f7b00000000000000000000000000000000fffdae3fff7dffefed917f7cefbffb6b03fe5f7f6907e3be00000000000000000000000000000000fff6f74ffffeffbfb12a7fbfb7fdfcb903feffbff086cedf00000000000000000000000000000000fffe79cfffbf7fdfd2d47fdf7bfffc96,
0xc1effffffff5fe0e5ffdff5fcbe04befffe7fd7e095e7f2f00000000000000000000000000000000fa37f7ffffffecb03faffffbfd640df8ffeffffa067aeff500000000000000000000000000000000be1bffffffffd3c0dfd7fffdfe8606fcff7ffff41a7d77fa00000000000000000000000000000000cccffefffff7fc613ffbffeeddf330ff2ff9fdfe239f8b77000000000000000000000000000000007373ffdffffef8991ffefffb775cd0ffd3feffbea3e7addd000000000000000000000000000000003793ffffffdff9869fff7ffdbb8da0fff3fd77ff43c7d6ee00000000000000000000000000000000,
0xbffefebff3d85cb9d3868001f7eefc0d0000000000000000000000000000000061f279ca0f803f9ff7ff7bdf73d87c9672838001fff77c0700000000000000000000000000000000ee0f40eac7a707f3fe77fbeffcfb83903ab18001ff7fbd6000000000000000000000000000000000ae0bc0fce4c787f2fe7ffff7fc8b82f03d390001dfffde7000000000000000000000000000000000fa35c317387887fdff8ffefbff3c8d70c5ce0001beffeb9000000000000000000000000000000000be19c335705987f6ff9fbffdfe0f8670cd5c0001dffff2b0000000000000000000000000000000001defbfffff7ff8692dffcffe7fc24b4ffe7fdffe05f9f9ff,
0x17f039c1ce0e39fff3ff6fff3bc5fc0670338001fff3f8c70000000000000000000000000000000017903fc1f41e51ffd3ffb7ff3fc5a40ff07d0001fbfdf8ca00000000000000000000000000000000e0cf58ea07a01f7ffefff9cfd9f833963a818001ffff3d0300000000000000000000000000000000c0cf9cbe07601f6f7ffbf9ffcff033672f8180016fbffb0300000000000000000000000000000000e175e716186067bfffbffe3be7785d79c5860001fffeeb0c00000000000000000000000000000000c1edae361860676feffdfe7ecff07b6b8d8600017fdffb0c000000000000000000000000000000006172f74e1b806f9f,
0x7800680f7f783fef00000000000000000000000000000000eecf58e001a71ffffeffe9c7fdfbb096000069c7efb307f700000000000000000000000000000000ae8bdcf000c797f7ffffb1e5fecba0f7000031e5ebbd87fb00000000000000000000000000000000fb75e7100078e7ffffbf9e39ff7cd07900001e39f7ce87fd00000000000000000000000000000000bf99ef300059c7ffffff9671ff8fa07b00001671fbdd87fe000000000000000000000000000000001f982f317019c3ffefff97fcbf87a60bcc5c0001fffdf0b8000000000000000000000000000000001dec2e317811e6ffedfd9ffeefc37b0b8c5e0000fddff83c0000000000000000,
0x1f982f300019c3ffefff8670bf87a60bcc000671fff9c2fe000000000000000000000000000000001ffc39e0000f3ffff7ff83cf7fc64f04780003cefd783dff000000000000000000000000000000001f983ff0001fd3ffffff87f5bfc6060cfc0007f4ddf856ff00000000000000000000000000000000e0cf58e001a01f7ffeffe807d9f8339638006807fffa1f6700000000000000000000000000000000e175e710006067bfffbf9819e7785d79c4001819fffe679d00000000000000000000000000000000e177f75001e06fbffffff81bf7e04dc8d400781b3ef86fdf00000000000000000000000000000000e1ff79e001a03fffffffe80ffbe04f84,
0xeecc000ac7a71ffff6737beffdfbb00002b069c7ef079ff700000000000000000000000000000000cccc000ee7659f7f6c79ffffdff3300003b85967ed879f7f00000000000000000000000000000000fb7400073878e7ffef8cfefbff7cd00001c81e39f687e7fd00000000000000000000000000000000ddec00077871e7ffed99fffeeff3700001d81c79ed87e3bf000000000000000000000000000000007370000fbb9a6fbfb3ae7ffff7dcd00003c8669bf287efdf0000000000000000000000000000000077f0000bcf8e3ffff2f67fff7bddf00002b0638ff307bdef00000000000000000000000000000000,
0xe0f66fff3bc5fc000033838ffd63fcef000000000000000000000000000000001ffc0001ce0f3fffe0f76fff7fc64f00002383cefc717dff000000000000000000000000000000001dec0001fe15feffe1f9fffeffc24b000067857e7c19fbff00000000000000000000000000000000ee0c000ac7a707f3f6037beffcfb830002b1e9c1fe37bff300000000000000000000000000000000fa340007387887fdee04fefbff3c8d0001ce1e21be4feffc00000000000000000000000000000000fa34000fbbfa87fdfe06ffffff640d000246fea19c6efffd00000000000000000000000000000000fe3c000bcfaf07fff6077ffffde60f000223ebc19c737ff7,
0x3c3fdf4df83f0dffffffffe8000c0fc6537e01a7dfffa000000000000000000000000000000000003dcfce4c793725ffffff7fec000f7013831e5c3bf97fb0000000000000000000000000000000000039cbee7659e637ffbffffdfc0006703b85966639f9f7f000000000000000000000000000000000002f74fbb9a699d9ffefffff7c000b903c8669ba3e7efdf000000000000000000000000000000000002ffcdf49e51969fffffffbfc000bf01782795c3e7d6ff000000000000000000000000000000001dec00017811e6ffe1999ffeefc37b00005e0478fd9ffbbf0000000000000000000000000000000017f00001ce0e39ff,
0xac67857e0df9fbff0000000000000000000000000000000000039cbe07601e037ffbf9ffcfc000672f81d8066fbfff3f000000000000000000000000000000000002f74e1b80690d9ffefebff3c000b9d386e01b33eeffcf000000000000000000000000000000000003f75e1be06f0dbffffebff7c000c8d606f81a16fe7fdf000000000000000000000000000000000003bebe1f607e0f7fffffffcfc0004cae07d81e0dfe7f3f000000000000000000000000000000000003c0fce4c783705e7ffff7fc8000f03d3931e18bffdff2000000000000000000000000000000000003c35fbbfa87b0bfafffffff4000c0d646fea0167efffd0000000000000000,
0xee0f40eac7a70470360349c2583fbff67fbbfbe7af7bbdf100000000000000000000000000000000ae0bc0fce4c783705802b1a5943fa7f7fffdffe5debdde7200000000000000000000000000000000fa35c317387884b02e048e28643fdff9dfdefef9b6ffebf400000000000000000000000000000000be19c335705983c0ce051650a83faffbfdff3ff1db5ff7b80000000000000000000000000000000000003fc1f41e509693ffb7ff3fc0000ff07d0794d3fdfcff0000000000000000000000000000000000003ff1f41fd0f6dfffb7ffbfc0000cfc6507f419f9feff0000000000000000000000000000000000003eb1fe15f86f6dfffffeffc0000c,
0x17f039c1ce0e389900f603ca315fff9ffaffe7def7f3b8e70000000000000000000000000000000017903fc1f41e5096816a05b4128ffebffd7fa7fff9eddcdb00000000000000000000000000000000c0cf9cbe07601e036868f00680fb7bffbfbff97f6dbedf1b00000000000000000000000000000000c1edae361860660e4d911818c33b7f7fefdfdc7f7fdf732e000000000000000000000000000000006172f74e1b80690d912a7013027cfdfff7cffe9ff6eefe4f0000000000000000000000000000000061f279ca0f80390e92d4680d01bdffbffbb7eb9f7b777d8f00000000000000000000000000000000,
0xb92a8001827cffffff86febffeec4f5f00000000000000000000000000000000e1ff79e001a03f0ed6d5000141bffffffe83fbdf7f7237af00000000000000000000000000000000eecf58e001a71c7136730000587ffff77eb1fbefeffb0df700000000000000000000000000000000ae8bdcf000c79372586a800194bfb7fffd397ff7ffbc967b00000000000000000000000000000000fb75e7100078e4b92f8c8000653ffffbddce7efbb7faa3fd00000000000000000000000000000000bf99ef300059c3c6cf950000aa3ffffffd5c3ffddbdd47be000000000000000000000000000000001dec2e317811e069219986680d37ff6fedff9f7eeddbe9bd,
0x1ffc39e0000f38f920f70000397fff9ffc33effefff929f7000000000000000000000000000000001f983ff0001fd0f6c16a8000168ffffffc7d37fffdf8d6fb00000000000000000000000000000000e0cf58e001a01f037673000140fbfff77e81f9cffffa1f6700000000000000000000000000000000e0cfdcf001e01f03786a800180fbffffff81f9ffffbc1f5b00000000000000000000000000000000e175e7100060670daf8c8000c33cfffbdd867e3bfffe679d00000000000000000000000000000000e1fdef300060670ecf950000c33ffffffd867e7f7fde67ae00000000000000000000000000000000e177f75001e06f0d,
0x7bffffefde577fe600000000000000000000000000000000cccc000ee7659e63600071a684fbfb672ffffdffec8fdf7b00000000000000000000000000000000ddec00077871e64e40001e58cb3fff6b8fffdf7f7d17f3be000000000000000000000000000000007370000fbb9a699d800074b3127dfdb9d3ffffbff4a6fedf0000000000000000000000000000000077f0000bcf8e398e80006b4d21bfff9673ffefdffb477def000000000000000000000000000000001f982f300019c0f6c19d80002e0fff7ffc5c17fdfff9c2fe000000000000000000000000000000001ffc2f300019e0f9219d80002d3fff7ffc5e1ffefff9a1fd0000000000000000,
0x1dec0001fe15f86f600005b606f7ff0fafffdffefc8dfa7f00000000000000000000000000000000ee0c000ac7a70770600069c7583fbf903bbbfbe7fe37bff300000000000000000000000000000000ee0c000ee7e78770600071a7943fbff03fffffe7fc2fdf7300000000000000000000000000000000fa340007387887b0a0001e38e43fdf70c7defef9be4feffc00000000000000000000000000000000fe3c0007787987c0c0001e58e83fff70cffffff9de57f7bc00000000000000000000000000000000fa34000fbbfa87b0a00074b3943fdff0d7fffffbbc2effd900000000000000000000000000000000fe3c000bcfaf07c0c0006b4d683fff90,
0x39cbee76598000c79c9e24c7333ffbffffdfe27bfbb77000000000000000000000000000000000002f74fbb9a680013ae4eaa315cdcfff7ffffbea3efeddd000000000000000000000000000000000002ffcdf49e500013d43755228da4fffffff7ff53f7f6ee000000000000000000000000000000001dec00017811e06f600006780f37ff0b8dff9f7efd9ffbbf0000000000000000000000000000000017f00001ce0e389f800003ce31dfff0672ffe7dffd63fcef0000000000000000000000000000000017f00001fe1e789f800005b612dfff0ff3ffe7fffca5fcdf00000000000000000000000000000000,
0x13ae781b03585cfff7cffe9f33eeffcf000000000000000000000000000000000002ffce1f80780013d4781d03987cffffffff9f53f77f8f000000000000000000000000000000000003bebe1f6078000dd1781cc3b07bfffffffd7e4bdf7f2f000000000000000000000000000000000003c0fce4c780001e03b1e59c0b82f7fffdffe58bffdff2000000000000000000000000000000000003c0fee7e780001e03c9e25c3b83f7ffffffe687ffbff1000000000000000000000000000000000003c35fbbfa80001e06ceaa743c8df9fffffffa86ffeff5000000000000000000000000000000000003c3fdf4df80001e053755a80f86fffffffff51b7ff7fa,
0x7b0ae049e38e43c8d70c5ce1e21beffeffc0000000000000000000000000000000000000000000003f0ce059670ac0f8670cd5c1661dffff7f80000000000000000000000000000000000003fc1f41e500001fe07f43285a4bffd7fa7fed3fdfcff0000000000000000000000000000000000003fc1fe1e780001fe07ea3145fcbfffffe7fea3fbf8ff0000000000000000000000000000000000003eb1fe15f80001f987ea0d437b6fffffdffe25fbf9ff0000000000000000000000000000000000039cbe076018000c79f806c0f033ffbfbff97e6fbfff3f000000000000000000000000000000000002f74e1b806800,
0x2f81d8076fbfff3f00000000000000000000000000000000000000000000070daf8c9818c3385d79c5861819fffeef9d00000000000000000000000000000000000000000000060f6d999818c3307b6b8d8618197fdffb3f00000000000000000000000000000000000000000000010d93ae781b03585cb9d386e01bf7eeffcf00000000000000000000000000000000000000000000010f92f6680f01d87c967283e00ffff77dcf000000000000000000000000000000000000000000000770760369c7583b83903ab1e9c1ff7fbff30000000000000000000000000000000000000000000003705e03b1e59c0b82f03d3931e1dfffdff20000000000000000,
0x3f6cf9d8000ae0fa67bcc001671fffdc7fe0000000000000000000000000000000000000000000000f6c19d86702e07a60bcc5c0671fffdf2fe00000000000000000000000000000000000000000000006f619986780f037b0b8c5e0478fddffbbf00000000000000000000000000000000000000000000009f80f603ce31c5fc067033838ffff3fcef00000000000000000000000000000000000000000000009681fe07f43285a40ff07d0795fbfdfcff0000000000000000000000000000000000000000000007037673680740f833963a81e807ffff3f670000000000000000000000000000000000000000000006036c79f806c0f03367,
0x70fef9d8000c3387f7bcc001819fffe67bf00000000000000000000000000000000000000000000070dbfae8001c3785df9d400781bfffe6fdf00000000000000000000000000000000000000000000070ff6f7000141f87f967800680ffffa3fef0000000000000000000000000000000000000000000007737673000158fbb396380069c7fffb1ff70000000000000000000000000000000000000000000003725e7b80019c8ba2f73c0031e5fffd97fb0000000000000000000000000000000000000000000007bdaf8c8000e73cdd79c4001e39fffee7fd00000000000000000000000000000000,
0x60001e78cf337b0001de1c79fd9ffbbf00000000000000000000000000000000000000000000019d80007ebb335cdc0003cee69bf6e7ffdf00000000000000000000000000000000000000000000019f80006bcf31ddfc0002b3e38fff67fdef0000000000000000000000000000000000000000000000ffe19d80002f07ff0bcc000679fff9e3ff0000000000000000000000000000000000000000000000ffe0f7000039c7ff06780003cffff93dff0000000000000000000000000000000000000000000000f6c1ff80003e87a60ffc0007f5fff9d6ff0000000000000000000000000000000000000000000007037e7b8001c0f833f73c007807fffe1f7f,
0x7f0e0001e78ec3f8f0001de1e61fe5ffffc0000000000000000000000000000000000000000000007b0a0007ebbf43c8d0003cefea1be6ffffd0000000000000000000000000000000000000000000007f0e0006bcf783f8f0002b3ebc1fe77fff7000000000000000000000000000000000000000000000773600069c758fbb30002b1e9c7ff37bff7000000000000000000000000000000000000000000000663600079e6ccf3330003b9d967ed9fff7f0000000000000000000000000000000000000000000007bda0001e38e73cdd0001ce1e39fecfeffd00000000000000000000000000000000000000000000066f,
0xd3cee69bb3efffdf00000000000000000000000000000000000000000000000013fe37f5328000bff17d2795d3fffeff0000000000000000000000000000000000000000000000ffe00006782f07ff00005e0679fddffbff00000000000000000000000000000000000000000000009f800007fe33c5fc00007f879ffde7fcff0000000000000000000000000000000000000000000000ffe00003ce39c7ff00003383cffd73fdff00000000000000000000000000000000000000000000006f600007fe0fc37b00007f857efd9ffbff000000000000000000000000000000000000000000000770600079e7dc3b830003b9f9e1fe3ffff30000000000000000,
0xdf9f81ec3c0006faf87d81e6fffff3f0000000000000000000000000000000000000000000000001e03f9e7dc0000f03fb9f9e18ffffff30000000000000000000000000000000000000000000000001e06febbf40000f0d7cefea196fffffd0000000000000000000000000000000000000000000000001e07b7f5bc0000f0fd7d37e19bfffffa0000000000000000000000000000000000000000000000001e7bb1e59c8000f73d3931e5cbffdffb0000000000000000000000000000000000000000000000000c79f9e6ccc000672fb9d9666fbfff7f00000000000000000000000000000000000000000000000013ae7ebb334000b9,
0x1fe07fe33c0000ff07f879ef3fffcff00000000000000000000000000000000000000000000000001ff87f43e80000ffc7d07f4dbfdfeff00000000000000000000000000000000000000000000000001f987fe0fc0000fac7f857e6dfffbff0000000000000000000000000000000000000000000000001e7bf807c0c000f73f81f8076fffff7f00000000000000000000000000000000000000000000000013fe781f03c000bff387e01f73ffffcf0000000000000000000000000000000000000000000000001faef81bc34000f9d786f81b37feffdf00000000000000000000000000000000
] : List ℕ).foldr (fun x y => (y <<< 2048) ||| x) 0
def lit24_2 : ℕ := ([
0xf5fbbfcaf2bdff7efbf2c0cf75efad0a0000000000000000000000000000003e7fdfff7f7fff4ff9ff7ddf9764defdff7bff00d7bff7b4050000000000000000000000000000003effffffbfbff5cff8fafeef6bb8eeffbfb7fd007bbafb7a0a0000000000000000000000000000003fd9ff7fffeffff2ff6fcd7ebde71f5fdffef78f03df5fdc500000000000000000000000000000003ffbffbffffb7ff8ff4bf2b7eefb2f7fefdfb3b303dbadeea00000000000000000000000000000003fe77fdffffdfffd3f9fe5ddf75d4fb7efffdcf503efb7f4500000000000000000000000000000003fefffeffffedff73f87daebfbbe8fbfdfefec5e03e77af9a0,
0x3fffffffdae37ffeffebfbb6c8bbbfdefcd807ffeff3e983bb0000000000000000000000000000003fff7fffef74ffff7fbffdd8951ddfb1fd680ffff7e7d681dd0000000000000000000000000000003fffffffe79cdfffbfd7fee96a3eeff3f7a40dfffbf3ea43ee0000000000000000000000000000001bffbeffefff8fffdff53f78ff47d7fb7feff02bf1f5def41400000000000000000000000000000027ffebfffbff73ffeffa3fd4fdcd7bfebfdff03caefaf5dc410000000000000000000000000000003dbefffbfdfffcbff6ffaf7f35d17deffbf7fac03f7fdf5c050000000000000000000000000000003fbffffefeffbe3ff4,
0x3f5ffdffba83d6dd0000000000000000000000000000003ffff9e73ffff7effdfa5a8ffbbeeffc903def7efff243ebee00000000000000000000000000000037fff7ffc2e33bfeeffdfff0ccefbbff7fca33bfecdcbc0efb0000000000000000000000000000001ffffdffc39cc7ff9ffefff07b1fe7ffbfc5cc7ff8ec7c31fe0000000000000000000000000000003dfffff7f40efce7f7ffdffb01b6fdffd7e0efce7f1e7c1b6f0000000000000000000000000000003f7ffffddc31ff1dfbfff7f70279feffedd31ff1df2dbc279f0000000000000000000000000000003ffdfffff9cbfffbff7fef7434677f4ef3d40fffbfdbd542770000000000000000,
0xfff0b8dfff2fbfdffc3337ffdbf7ff28dff2fbfc7c0cbdbf0000000000000000000000000000002ffff0e737ffd3efeffc1ecbffeefbff172ffd3efcbc307eef0000000000000000000000000000003fdffd03bfdffdf3bf7ec06f7fff6f7f83b5ffdf3b4c1a7ff60000000000000000000000000000003ff7f70c7ff7ff7c7fbdc09fdfff9fbf4c7b7ff7c78c25bff90000000000000000000000000000003ffefe72fffffefff7fd0d1fbdd77dcb503cffefff7543d5770000000000000000000000000000003ffff6b8ffffbfbffef5b22feefbbfeb603f3bfbfff183ebbb0000000000000000000000000000003fffdbdd3fffffdffbfe254ff76ddef4a0,
0x381cbffbfdfffcbfd077ff7f3ff3f44bfbf7ffcbfc055f3f3f0000000000000000000000000000002c374fff7f7fff4fe0bbffdfd7fcf8b4ff7bfff4fc0ab73fcf00000000000000000000000000000035c0ef7fffeffff2e70bcffffdff390edffeffff2c0b3d5ff30000000000000000000000000000001f431fdffffdfffd1b07f5ffff7fc631efffdfffd0073eb7fc0000000000000000000000000000001bae3fffffffefffd483ffbfff9be580faffcefffd63cbe1be00000000000000000000000000000026f9cffffffffbffe843ffeffeeeba40ff3ebfbffe93e3caeb0000000000000000000000000000003b,
0x6fcffffdff390ec3d4b00003df7fde700000000000000000000000000000003f43570c5e713f103fbff1ffdfff9e354c5b100003efbfbf9000000000000000000000000000000037c1e70cdae33b303f6ff3f7feff3b1e4cda300003dfbdeeb00000000000000000000000000000001f431f0d6f74cf503f9ff5ffff7fc631cd6b400003efbff5d00000000000000000000000000000001fc33d07a79cc5e03f9fdefbffbfc73387a5c00003ef7ef9e000000000000000000000000000000003ae3effefff8fffc695bff9ffdff1a37feff8fffc04fcfdff00000000000000000000000000000002f9cbfffbff73ffc96a7ff6ffeff25cbfdff73ffc08fcfeff,
0x381cbe72fc0fac03f6ffff7f3ff3f44b52f0f000037fdf7d070000000000000000000000000000003c37579c5c313c0c7bfff7ffc7f9fcb56c53100003bfbfbf09000000000000000000000000000000383eb6b8dc332c0cf6fdffbfcff3f4eb68d33000037defbd0b0000000000000000000000000000002c374bdd3c35f00d79ffffdfd7fcf8b4ad33500003bff7be0d0000000000000000000000000000002c3fc9e7341ed007b9feffef7bfcf8fc9721e00003befb7e0e0000000000000000000000000000003dc0fd03b58ed4e03f7fceff7fff6d0f83a4e00003df7f7f6000000000000000000000000000000035c0ef03f9cb78f03f,
0xca300002fdfdecb300000000000000000000000000000003beb0b8c2f3023cdffdbfb7ffdbf1eb28cb300001fdedfc3b00000000000000000000000000000003ef30e7839c01e71ffefff9ff9fe3b31785c00001fefef8ec00000000000000000000000000000003ae30fac3fc02bf1ff5bff9ffdff1a33acfc00001f5fefc3c00000000000000000000000000000002ffc0e7039e01c7affe7febffeef2fc1705e00002fefafcce00000000000000000000000000000002f9c0ff03eb03caeffa7ff6ffeff25c3f0eb00002fafdfcc30000000000000000000000000000003c1cfd63b40ed403b7ffdfff3bf6fc4f93a0e000037f7f7f060000000000000000,
0xdcfd638000d4e3bfffdffb39bffd4090000d4e3bff5a43ff00000000000000000000000000000035d8ef73c00078f2ff7ffff63cff7940d000078f2fdbdd43f70000000000000000000000000000003f77579c40003f1c7ffff7f7c67ffe80600003f1c7ffa583ff00000000000000000000000000000037f9e7bcc0003b38fffffff6ccffbb40600003b38ffbed83fb0000000000000000000000000000001f671fdd4000cf5d3fbffff9d73fd680e0000cf5d3e7f683fd0000000000000000000000000000001fef3de78000c5e73ffffff97b3fe78090000c5e73f7fa43fe00000000000000000000000000000003f9e0bcc2e30338effdfff6feefb35e2c,
0x2e7740003f75f34d7bfe75cffffdfa8000380f34d7ba83f7df0000000000000000000000000000002effc000379ed1c7bffe5ecffffefac000240d1c7bfa43fbef00000000000000000000000000000003f9e0bcc0000338effdfff0ccefb35e2cc000338efdfc8efb00000000000000000000000000000003ef30e7800001e71ffefff07b1fe3b31780001e71fefc71fe0000000000000000000000000000003c1cfd638000d403b7ffdffb01b6fc4f93800d403b7f7e1b6f0000000000000000000000000000003c37579c40003c0c7bfff7f70279fcb56c4003c0c7bfbd279f0000000000000000000000000000003d,
0xfc1ecbffeef2fc0005e01c7afc72feef0000000000000000000000000000003dc0f000358ed4e03f7ec06f7fff6d0f0024ed4e03de1b7ff60000000000000000000000000000003f4350001e713f103fbdc09fdfff9e35001b13f103ed27bff90000000000000000000000000000003ddcf000358ed4e3bffece6f7ffffd4000240d4e3bfe435bff000000000000000000000000000000399cb0003dcfacb3f7fd8f3ffff7f54000340acb3f7543df7f0000000000000000000000000000003f7750001e713f1c7ffdf19fdffffe80001803f1c7fd83a7ff0000000000000000000000000000003bbeb0001ef32e3cfffdb33ffffbf5c0001802e3cff583efbf,
0xe72fdcfacb3d677ff7ffff7f00050340acb3d53cfdf7f00000000000000000000000000000000000fdd6f74cf5d1b97ffffff7fd000e0280cf5d1a3f7f3fd00000000000000000000000000000000000efaeffc8ebf1697ffffffdff000702c08ebf163cff1ff00000000000000000000000000000000000bdd3f75f34d69bbffdffffdf000a0380f34d6a3f3f7df00000000000000000000000000000000000bff3beb73cae96bffffffeff000b01c073cae93f3ceff00000000000000000000000000000003beb00002f3023cdffc3337ffdbf1eb000b3023cdfc8dfdbf00000000000000000000000000000002ffc000039e01c7af,
0xcfc02bf065fefdff000000000000000000000000000000000000ff03eb03cac96a7ff6ffeff0003f0eb03cac9afdfeff00000000000000000000000000000000000e72fc0fac03d077ff7f3ff3f00052f0fac03d17df7f3f00000000000000000000000000000000000bdd3c35f00d60bbffdfd7fcf000ad335f00d62bf7bfcf00000000000000000000000000000000000f03f9cb78f0270bcffffdff3000c3d4b78f024b7fdff300000000000000000000000000000000000f0d6f74cf501b07f5ffff7fc000cd6b4cf50187bff7fc00000000000000000000000000000000000f73f9cb78f2e76bfffffdff7000d014078f2e53dfcff70000000000000000,
0x374bdd3c35f00d60ba254c01405efdff7bfff4ffbff7b64d0000000000000000000000000000002c3fc9e7341ed007a0c25a8b02a0aeffbfb7ff5cffbafb7b8e00000000000000000000000000000035c0ef03f9cb78f0270b005434450f5fdffeffff2fdf5fde7100000000000000000000000000000037c1e70cdae33b302c01c0a6c8aa0f7fefdfb7ff8fdbadefb20000000000000000000000000000001f431f0d6f74cf501b07005895050fb7efffdfffd3efb7f5d40000000000000000000000000000001fc33d07a79cc5e01c02c0a96a1a0fbfdfefedff73e77afbe8000000000000000000000000000000000000fac3fc02bf0695bff9ffdff0003a,
0x1f671fdd4000cf5d1b97255000054fb7ffeb4ffff7eff691dd0000000000000000000000000000001fef3de78000c5e71c82daa0001a8fffffe5cdfffbf7fa63ee00000000000000000000000000000003ae30fac3fc02bf06942d10b50147fb7feff8fffdf5def47d00000000000000000000000000000002f9c0ff03eb03cac9682d40b4441bfebfdff73ffefaf5dcd7000000000000000000000000000000381cbe72fc0fac03d0750d1c01405deffbf7ffcbff7fdf5d17000000000000000000000000000000383eb6b8dc332c0cd0c1b2270290adff7efbfbe3ff75efaf2b0000000000000000000000000000002c,
0x7f0d5000005dfffff0ffcfff7fdf17570000000000000000000000000000003c37579c40003c0c70bdf19000309effedd31ff1dfbfbd279f0000000000000000000000000000003c3ff7bcc0003c0cf0c1f2a00030afffffd33ff3ffffed2bab0000000000000000000000000000003c375fdd4000fc0d70bf255000005efffff35ff5ffbff7175d0000000000000000000000000000003c3ffde78000d407b0c2daa00030afffffe1efdefffffa2bae00000000000000000000000000000035d8ef73c00078f2e76b0d5000051f5fffd4bfffbfdfdd467700000000000000000000000000000037f9e7bcc0003b38ec41f2a0002a2fffffda37ffeffbed8bbb,
0x2effc000379ed1c7a8c0000b6aa8afff973fff7efffa63fbee00000000000000000000000000000003f9e0bcc0000338cf6833b0000b3bff7fca33bfeefdfc8efb00000000000000000000000000000003ef30e7800001e70f941ee0000ec7ffbfc5cc7ff9fefc71fe00000000000000000000000000000003ef30ffc00003ff0f942d50000547ffffcfccfffdfffcd0fd00000000000000000000000000000003f9e0ffc00003facf682d5000051bffffceb7bffefffcc4f70000000000000000000000000000003c1cfd638000d403b07ece6000306dffd7e0efce7f7f7e1b6f0000000000000000000000000000003c1cff73c000fc03f0,
0x7b7ff7c7ed27bff90000000000000000000000000000003fc3f0001ef33f303c000007caba0fff4cffffffcffd2befba0000000000000000000000000000003f4350003f75ff503b0c000c95450fbfcd7fffffd7ef17f7d50000000000000000000000000000003fc3f000379ed5e03c00000b6aba0fff87bfffff7bfe2bfbea000000000000000000000000000000399cb0003dcfacb3d674000c35415def52ffffefff7d47dd770000000000000000000000000000003bbeb0001ef32e3cd4c00007ca92afff68fffbfbfff58befbb0000000000000000000000000000002e7740003f75f34d69b8000c95445efdad3ffffdffbe93f6dd0000000000000000,
0xbeb00002f3023cc6f40000cec3b7ff28dff2fbfdfc8dfdbf00000000000000000000000000000002ffc000039e01c789f800007b8cebff172ffd3efefc72feef00000000000000000000000000000002ffc00003ff03cfc9f80000b5445bff3f3fff3ffefcd3fcdf00000000000000000000000000000003beb00003ff02bfc6f40000b54157ff3afffafffdfcc7fc7f0000000000000000000000000000003dc0f000358ed4e0370c000b39b60f7f83b5ffdf3bde1b7ff60000000000000000000000000000003dc0f0003dcffcf0370c000c35450f7fc3ffffff3fdf17df750000000000000000000000000000003f4350001e713f103b0c0007c6790fbf4c,
0xf03f9cb78f00003c0763ce7090edffeffff2e4b7fdff300000000000000000000000000000000000f0d6f74cf500003c0d9d71d0631efffdfffd187bff7fc00000000000000000000000000000000000f0feffccff00003c0a9ea1a0733fffffffff1c3fffbf800000000000000000000000000000000000f0ffbeb7bf00003c0a6e8aa0b1effffffffaec3ffeff200000000000000000000000000000000000efaeffc8ebf0001ba29ea1285a3fffffefffd63eff9be00000000000000000000000000000000000bff3beb73cac0027a86e8a82a5cffffffbffe93fbeeeb00000000000000000000000000000003,
0x6c0e97b1e073387a5cc5e03ef7efbfc000000000000000000000000000000000000fac3fc02bf00003f30ff03c1a37feff8fffc65fefdff000000000000000000000000000000000000ff03eb03cac0003fc0fccc325cbfdff73ffc9afdfeff00000000000000000000000000000000000e72fc0fac03c0018f3f01d0744bfbf7ffcbfd17df7f3f00000000000000000000000000000000000bdd3c35f00d400275cf0360d8b4ff7bfff4fe2bf7bfcf00000000000000000000000000000000000bff3c3ff00fc0027a8f02a0a8fcfffffffcfe33fbff8f00000000000000000000000000000000000efafc3fac0fc001ba2f0290a4ebffffffebfd33efff2f,
0x20fa5ecb03a0e8fc9721ed007bbefb7fcf0000000000000000000000000000000000000000000000370ec06b39b60d0f83a4ed4e03df7f7ff60000000000000000000000000000000000000000000000270bc0763ce7090ec3d4b78f03df7fdff300000000000000000000000000000000000000000000003b0dc097c6790e354c5b13f103efbfbff900000000000000000000000000000000000000000000002f09c0b6cceb0b1e4cda33b303dfbdeff300000000000000000000000000000000000000000000001b07c0d9d71d0631cd6b4cf503efbff7fc00000000000000000000000000000000000000000000001f,
0x5e01c7afefafeef000000000000000000000000000000000000000000000009683fc0fccc325c3f0eb03caefafdfeff0000000000000000000000000000000000000000000000307ece6b01b06c4f93a0ed403b7f7f7f6f000000000000000000000000000000000000000000000010758f3f01d0744b52f0fac03f7fdf7f3f000000000000000000000000000000000000000000000030bdf19702709cb56c5313c0c7bfbfbf9f000000000000000000000000000000000000000000000010f5b33702d0b4eb68d332c0cf7defbf3f000000000000000000000000000000000000000000000020ba75cf0360d8b4ad335f00d7bff7bfcf0000000000000000,
0x1b97f5d0001dc6b1ed400cf5d3effeb3fd00000000000000000000000000000000000000000000001f96dee0001ec7b397800c5e73fffe73fe00000000000000000000000000000000000000000000000f6833b0cccb335e2cca30338efdfdeefb000000000000000000000000000000000000000000000006f43330cec3b1eb28cb3023cdfdedfdbf00000000000000000000000000000000000000000000000f941ee07b0ec3b31785c01e71fefef9fe000000000000000000000000000000000000000000000006943f30ff03c1a33acfc02bf1f5fefdff000000000000000000000000000000000000000000000009f81ec07b8ce2fc17,
0x30bff5d00030dcb5ed400fc0d7bfff37df000000000000000000000000000000000000000000000030fedee00030ecff97800d407bfffe3bef0000000000000000000000000000000000000000000000377ece6000366d4f93800d4e3bff7e5bff0000000000000000000000000000000000000000000000276bcf700027394ed3c0078f2fdffd4ff700000000000000000000000000000000000000000000003bbdf19000399eb56c4003f1c7ffbda7ff00000000000000000000000000000000000000000000002f69f3b0002b3b5e6cc003b38ffffd8ffb00000000000000000000000000000000,
0xf8000b7baceafc0025ed1c7bfe73ffef00000000000000000000000000000000000000000000000ffc33b0000bb3ff2cc00033cffdfcafff00000000000000000000000000000000000000000000000f943ff0000fc3b33fc0003ff1fffcf1ff00000000000000000000000000000000000000000000000ffc1ee0000ee3ff1780001e7bfefc7bff00000000000000000000000000000000000000000000000f683ff0000f335e3fc0003faefffcceff0000000000000000000000000000000000000000000000307fcf7000307c4fd3c00fc03f7fff1f7f000000000000000000000000000000000000000000000030fdf3b00030bcff6cc003c0cffffd2fbf,
0x3f0c000b7bbe0f3f0025ed5e03fe3bfffe0000000000000000000000000000000000000000000000377c000b39b66d4f0024ed4e3bfe5b7fff00000000000000000000000000000000000000000000001674000f3dd3754b0034facb3f7d4fff7f00000000000000000000000000000000000000000000003bbc0007c6799eb5001b13f1c7fda7bfff000000000000000000000000000000000000000000000016f40007ced3b5eb001b32e3cffd8fffbf000000000000000000000000000000000000000000000029b8000fd76cdab4003b5f34d7beb3ffdf000000000000000000000000000000000000000000000029,
0xb3033cffcadffff000000000000000000000000000000000000000000000009f80000ffccf2fc000ff03cfefcf3feff00000000000000000000000000000000000000000000000ffc00007b8ee3ff0005e01e7bfc7affff000000000000000000000000000000000000000000000006f40000ffc3f1eb000ff02bfdfccffdff0000000000000000000000000000000000000000000000370c000f3df70d0f0034ffcf03df1ffff700000000000000000000000000000000000000000000003f0c0007cefb0f3f001b33f303fd2ffffb00000000000000000000000000000000000000000000003b0c000fd77d0e35003b5ff503ef37fffd0000000000000000,
0x3cf763ce73000d3d4b78f2e5bffdff7000000000000000000000000000000000000000000000000018f3f3dd3700052f4facb3d57dfff7f00000000000000000000000000000000000000000000000003f5d9d71dc000ed6b4cf5d1a7fff7fd00000000000000000000000000000000000000000000000001bf39ff13c0007aefc8ebf167fffdff0000000000000000000000000000000000000000000000000275cfd76cd000ad3b5f34d6abf7ffdf000000000000000000000000000000000000000000000000027fc6fcec3000bf1eb73cae9bfffeff00000000000000000000000000000000000000000000000ffc0000cecbb3ff00,
0x3f5df0370d000ed735fc0d72fffbfdf00000000000000000000000000000000000000000000000001bf3f03d0f0007af3fac0fd37ffff3f00000000000000000000000000000000000000000000000003c07f3df70000c3f4ffcf034f7ffff700000000000000000000000000000000000000000000000003c0f9ff1f0000cfefccff01c7fffffc00000000000000000000000000000000000000000000000003c0dfd77d0000cd7b5ff5038fbffffd00000000000000000000000000000000000000000000000003c0f6fcef0000cfdeb7bf02cbfffff300000000000000000000000000000000,
0x3ff0ff0fc0003fcfc03ff0e7fefdff000000000000000000000000000000000000000000000000003fc0ffccf0003f0ff03cfcbafffeff000000000000000000000000000000000000000000000000003ff0fccf30003fceb03facdbfdfeff000000000000000000000000000000000000000000000000003f30ffc3f0003acff02bfc75fffdff00000000000000000000000000000000000000000000000003cf7f01f07000d3f0ffc03f1fff7f7f000000000000000000000000000000000000000000000000027fcf03e0f000bf33ff00fe3bffffcf
] : List ℕ).foldr (fun x y => (y <<< 2048) ||| x) 0
def lit24 : Fin 3 → ℕ
| 0 => lit24_0
| 1 => lit24_1
| 2 => lit24_2
theorem packed_eq_lit (k : Fin 3) : packed24 k = lit24 k := by fin_cases k <;> decide +kernel
#print axioms packed_eq_lit
end Rook

end

section
-- Root24



namespace Rook.Search
set_option maxHeartbeats 0
set_option maxRecDepth 50000
open Finset

def first (k : Fin 3) : Nat := ![44,33,34] k
def second (k : Fin 3) : Nat := ![44,86,84] k

def branch (k : Fin 3) (i : Nat) : Bool :=
  run (lit24 k) (2^(first k)-1) (2^(second k)-1) (if k=0 then 5 else 8) (if k=0 then 5 else 4)
    (sols24 k) 321 (((2^320-1) ^^^ (2^(i+1)-1)) &&& ((lit24 k >>> (i*320)) &&& (2^320-1))) 11 (2^i)

def check (k : Fin 3) (l : List Nat) : Prop := l.all (branch k) = true
instance (k l) : Decidable (check k l) := inferInstanceAs (Decidable (_ = true))

theorem combine {k : Fin 3} {l r : List Nat} (h : check k l) (g : check k r) : check k (l ++ r) := by
  unfold check at *; simp [h,g]

theorem bounds (k : Fin 3) (i : Nat) (h : i < (cand24 k).length) :
    ( ((cand24 k)[i]?.getD 0) < 2^(if k=0 then 20 else 19) → i < first k ) ∧
    ( ((cand24 k)[i]?.getD 0) < 2^20 → i < second k ) ∧ i < 320 := by
  have aux : (List.range (cand24 k).length).all (fun i => decide (
    ( ((cand24 k)[i]?.getD 0) < 2^(if k=0 then 20 else 19) → i < first k ) ∧
    ( ((cand24 k)[i]?.getD 0) < 2^20 → i < second k ) ∧ i < 320)) = true := by
    fin_cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp aux i (List.mem_range.mpr h))

theorem complete (k : Fin 3) (s : Finset Nat) (hs : s.card = 12)
    (h : ∀ i ∈ s, i < (cand24 k).length)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → let a := ((cand24 k)[i]?.getD 0) &&& ((cand24 k)[j]?.getD 0); a &&& (a-1) = 0)
    (hc : (s.filter (fun i => 2^(if k=0 then 20 else 19) ≤ ((cand24 k)[i]?.getD 0))).card ≤ (if k=0 then 5 else 8))
    (hd : (s.filter (fun i => 2^20 ≤ ((cand24 k)[i]?.getD 0))).card ≤ (if k=0 then 5 else 4))
    (ok : check k (List.range (first k))) : (∑ i ∈ s, 2^i) ∈ sols24 k := by
  have hadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((lit24 k >>> (i*320)) &&& (2^320-1)).testBit j := by
    rw [← packed_eq_lit]
    exact fun i hi j hj hn => adj24 k i j (h i hi) (h j hj) (he i hi j hj hn)
  have ne : s.Nonempty := card_pos.mp (by omega)
  let i := s.min' ne
  have hi : i ∈ s := min'_mem _ _
  have lt : i < first k := by
    by_contra! hn
    have co : s ⊆ s.filter (fun j => 2^(if k=0 then 20 else 19) ≤ ((cand24 k)[j]?.getD 0)) := by
      intro j hj
      refine mem_filter.mpr ⟨hj,not_lt.mp fun hj' => ?_⟩
      exact (not_lt.mpr (hn.trans (min'_le s j hj))) ((bounds k j (h j hj)).1 hj')
    have := card_le_card co
    have : (if k=0 then 5 else 8 : Nat) ≤ 8 := by split <;> decide
    have := le_trans (le_trans (card_le_card co) hc) this
    omega
  have runok := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  rw [← add_sum_erase _ _ hi]
  refine sound _ _ _ _ _ ?_ ?_ ?_ (le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) hc)
    (le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) hd) ?_ ?_ runok
  · intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hij : ¬ j < i+1 := by have : i ≤ j := min'_le s _ hj; omega
    rw [Nat.testBit_and,hadj i hi j hj hne.symm]
    simp [Nat.testBit_xor,hij,(bounds k j (h j hj)).2.2]
  · intro j hj hlt
    simpa using (bounds k j (h j (mem_of_mem_erase hj))).1 (not_le.mp hlt)
  · intro j hj hlt
    simpa using (bounds k j (h j (mem_of_mem_erase hj))).2.1 (not_le.mp hlt)
  · rw [card_erase_of_mem hi,hs]
  · exact fun j hj q hq => hadj j (mem_of_mem_erase hj) q (mem_of_mem_erase hq)
end Rook.Search
#print axioms Rook.Search.complete

end

section
-- LeftTree024

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C0_0 : check 0 [0] := by decide +kernel
private theorem C0_1 : check 0 [1] := by decide +kernel
theorem ck0_2 : check 0 [0, 1] := (combine C0_0 C0_1)
#print axioms ck0_2
end Rook.Search

end

section
-- MidTree024

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C0_2 : check 0 [2] := by decide +kernel
private theorem C0_3 : check 0 [3] := by decide +kernel
theorem ck0_4 : check 0 [0, 1, 2, 3] := (combine (combine ck0_2 C0_2) C0_3)
#print axioms ck0_4
end Rook.Search

end

section
-- Tree024

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C0_4 : check 0 [4, 5] := by decide +kernel
private theorem C0_5 : check 0 [6, 7, 8] := by decide +kernel
private theorem C0_6 : check 0 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] := by decide +kernel
theorem tree0 : check 0 (List.range (first 0)) := (combine (combine (combine ck0_4 C0_4) C0_5) C0_6)
#print axioms tree0
end Rook.Search

end

section
-- LeftTree124

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C1_0 : check 1 [0] := by decide +kernel
private theorem C1_1 : check 1 [1] := by decide +kernel
theorem ck1_2 : check 1 [0, 1] := (combine C1_0 C1_1)
#print axioms ck1_2
end Rook.Search

end

section
-- MidTree124

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C1_2 : check 1 [2] := by decide +kernel
private theorem C1_3 : check 1 [3] := by decide +kernel
theorem ck1_4 : check 1 [0, 1, 2, 3] := (combine (combine ck1_2 C1_2) C1_3)
#print axioms ck1_4
end Rook.Search

end

section
-- Tree124

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C1_4 : check 1 [4, 5] := by decide +kernel
private theorem C1_5 : check 1 [6] := by decide +kernel
private theorem C1_6 : check 1 [7, 8, 9] := by decide +kernel
private theorem C1_7 : check 1 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] := by decide +kernel
theorem tree1 : check 1 (List.range (first 1)) := (combine (combine (combine (combine ck1_4 C1_4) C1_5) C1_6) C1_7)
#print axioms tree1
end Rook.Search

end

section
-- LeftTree224

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C2_0 : check 2 [0] := by decide +kernel
private theorem C2_1 : check 2 [1] := by decide +kernel
theorem ck2_2 : check 2 [0, 1] := (combine C2_0 C2_1)
#print axioms ck2_2
end Rook.Search

end

section
-- MidTree224

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C2_2 : check 2 [2] := by decide +kernel
private theorem C2_3 : check 2 [3] := by decide +kernel
theorem ck2_4 : check 2 [0, 1, 2, 3] := (combine (combine ck2_2 C2_2) C2_3)
#print axioms ck2_4
end Rook.Search

end

section
-- Tree224

namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C2_4 : check 2 [4, 5] := by decide +kernel
private theorem C2_5 : check 2 [6, 7] := by decide +kernel
private theorem C2_6 : check 2 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] := by decide +kernel
theorem tree2 : check 2 (List.range (first 2)) := (combine (combine (combine ck2_4 C2_4) C2_5) C2_6)
#print axioms tree2
end Rook.Search

end

section
-- Cand24

open Finset SmallLeave
namespace Rook
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem grid24_card (k : Fin 3) : (grid24 k).card = 10 := by
  fin_cases k <;> decide +kernel
lemma grid24_cent (k : Fin 3) : deg (grid24 k) {21} = 5 ∧ deg (grid24 k) {22} = 5 := by
  fin_cases k <;> decide +kernel


lemma fullCellBit {x : ℕ} (h : x < 22) : (4194303 : ℕ).testBit x = true := by
  change (2^22 - 1 : ℕ).testBit x = true
  generalize 22 = n at *; simp [h]

lemma shiftCellEq (n k : ℕ) : ((n >>> k)%2 == 1) = n.testBit k := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

private def allowCell (i : ℕ) : List ℕ → ℕ
| [] => 4194303
| v :: vs => if (v >>> i)%2 == 1 then
             allowCell i vs &&& (4194303 ^^^ v) else allowCell i vs

def cellScan (ms arcs : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
| 0, k, _, t, _ => k != 0 || arcs.contains t
| n+1, k, m, t, l =>
    if k == 0 then arcs.contains t else if m == 0 || n+1 < k then true else
    cellScan ms arcs n k m t l && ((m >>> n)%2 == 0 ||
      cellScan ms arcs n (k-1) (m &&& allowCell n ms &&& (2^n-1)) (t+2^n) (n::l))


private lemma allowCell_bit {w : Word} (x y : Y) (h : x.val < 22) (e : x < y)
    (hx : x ∈ w) (hy : y ∈ w) {ms : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 1) :
    (allowCell y.val ms).testBit x.val = true := by
  induction ms with
  | nil => exact fullCellBit h
  | cons v vs ih =>
    obtain ⟨a,rfl,ha⟩ := hs v (by simp)
    have p := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    rw [allowCell]
    split
    · next hh =>
        simp only [shiftCellEq,bit_mask] at hh
        have ne : x ∉ a := by
          intro nh
          have sb : ({x,y} : Word) ⊆ w ∩ a := by
            simp [insert_subset_iff, hx,hy,nh,hh]
          have ht := (card_le_card sb).trans ha
          simp [e.ne] at ht
        have q : (mask a).testBit x.val = false := Bool.eq_false_iff.mpr (fun g => ne ((bit_mask _ _).mp g))
        simp [Nat.testBit_and,Nat.testBit_xor,p,fullCellBit h,q]
    · exact p


lemma cellScan_aux {w : Word} {ms arcs : List ℕ}
    (hs : ∀ v ∈ ms, ∃ a : Word, mask a = v ∧ (w ∩ a).card ≤ 1)
    (n m t : ℕ) (l : List ℕ) (S : Word) (sb : S ⊆ w) (hn : n ≤ 22)
    (hb : ∀ x ∈ S, x.val < n ∧ m.testBit x.val = true)
    (hl : ∀ j ∈ l, ∃ z ∈ w, z.val = j ∧ n ≤ z.val)
    (ht : t + mask S = mask w)
    (chk : cellScan ms arcs n S.card m t l = true) : mask w ∈ arcs := by
  induction n generalizing S m t l with
  | zero =>
    have h : S = ∅ := eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ (hb _ hx).1
    subst S
    simp [mask] at ht
    rw [show mask w = t from ht.symm]; simpa [cellScan] using chk
  | succ n ih =>
    rw [cellScan] at chk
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
        · have h1 : (m >>> n)%2 = 1 := by simpa [← shiftCellEq,val] using (hb _ hy).2
          simp only [h1, Bool.false_or, Nat.reduceBEq] at hi
          have he : (S.erase y).card = S.card-1 := card_erase_of_mem hy
          rw [← he] at hi
          apply ih _ _ _ (S.erase y) ((erase_subset _ _).trans sb) (by omega) _ _ _ hi
          · intro x hx
            obtain ⟨ne,mem⟩ := mem_erase.mp hx
            obtain ⟨lt,bit⟩ := hb x mem
            have xy : x.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => ne (Fin.ext e))
            have ok := allowCell_bit x y (lt_of_lt_of_le lt hn) xy (sb mem) (sb hy) hs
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


private def gm24 (k : Fin 3) : List ℕ := (List.finRange 5).map (fun i => mask (grow k i)) ++
    (List.finRange 5).map (fun i => mask (gcol k i))

private theorem checked24 (k : Fin 3) : cellScan (gm24 k) (cand24 k) 21 5 4194303 0 [] = true := by
  fin_cases k <;> decide +kernel

theorem cand24_lt {L : Code} (p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L) (w : Word)
    (hw : w ∈ L \ grid24 k) (x : Y) (hx : x ∈ w) : x.val < 21 := by
  by_contra! hg
  have hd : deg (grid24 k) {x} = 5 := by
    have : x = 21 ∨ x = 22 := by rw [Fin.ext_iff, Fin.ext_iff]; change x.val = 21 ∨ x.val = 22; omega
    rcases this with rfl|rfl
    · exact (grid24_cent k).1
    · exact (grid24_cent k).2
  have ht : deg (grid24 k) {x} < deg L {x} := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ h, fun ht => (mem_sdiff.mp hw).2 ?_⟩
    exact (mem_filter.mp (ht (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,singleton_subset_iff.mpr hx⟩))).1
  exact not_lt_of_ge (p.high x) (hd ▸ ht)

theorem mem_cand24 {L : Code} (p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L) (w : Word)
    (hw : w ∈ L \ grid24 k) : mask w ∈ cand24 k := by
  obtain ⟨hwL,hnw⟩ := mem_sdiff.mp hw
  have chk := checked24 k
  rw [← p.size w hwL] at chk
  apply cellScan_aux _ _ _ _ _ w (Subset.refl _) (by decide) _ (by simp) (zero_add _) chk
  · intro v hv
    have prep (a : Word) (ha : a ∈ grid24 k) : #(w ∩ a) ≤ 1 :=
      p.sep w hwL a (h ha) (by rintro rfl; contradiction)
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact ⟨_,rfl,prep _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact ⟨_,rfl,prep _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩
  · intro x hx
    have hlt := cand24_lt p k h w hw x hx
    exact ⟨hlt,fullCellBit (by omega)⟩
#print axioms mem_cand24
end Rook

end

section
-- Clique24

open Finset SmallLeave
namespace Rook
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private lemma lowMeet (u v : Word) (h : #(u ∩ v) ≤ 1) :
    (mask u &&& mask v) &&& ((mask u &&& mask v)-1) = 0 := by
  have e : mask u &&& mask v = mask (u ∩ v) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,mask_iff,mem_inter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,y,hy,e⟩
      exact ⟨x,⟨hx,(Fin.ext e : y = x) ▸ hy⟩,rfl⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨_,hx,rfl⟩,_,hy,rfl⟩
  rw [e]
  rcases Nat.eq_zero_or_pos #(u ∩ v) with hz|hz
  · simp [card_eq_zero.mp hz, mask]
  obtain ⟨x,hx⟩ := card_eq_one.mp (show #(u ∩ v) = 1 by omega)
  rw [hx]
  simp only [mask,sum_singleton]
  apply Nat.eq_of_testBit_eq; intro i
  simp

private lemma grid24end (k : Fin 3) :
    deg (grid24 k) {20} = (if k=0 then 0 else 1) ∧
    deg (grid24 k) {19} = (if k=0 then 2 else 1) := by
  fin_cases k <;> decide +kernel

variable {L : Code} (p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L)
include p h
private lemma excess (x : Y) :
    #((L \ grid24 k).filter (fun a => x ∈ a)) + deg (grid24 k) {x} ≤ 5 := by
  apply le_trans _ (p.high x)
  unfold deg
  simp only [singleton_subset_iff]
  have heq : ((L \ grid24 k).filter (fun a => x ∈ a)) = (L.filter (fun a => x ∈ a)) \ ((grid24 k).filter (fun a => x ∈ a)) := by
    ext; simp; tauto
  rw [heq,card_sdiff_of_subset (filter_subset_filter _ h)]
  exact (Nat.sub_add_cancel (card_le_card (filter_subset_filter _ h))).le

private lemma tail20 :
    #((L \ grid24 k).filter (fun a => 2^20 ≤ mask a)) ≤ (if k=0 then 5 else 4) := by
  have hs : ((L \ grid24 k).filter (fun a => 2^20 ≤ mask a)) ⊆
      ((L \ grid24 k).filter (fun a => (20 : Y) ∈ a)) := by
    intro w hw
    obtain ⟨hw,le⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨hw, ?_⟩
    by_contra hn
    apply not_lt_of_ge le (mask_aux w 20 ?_).1
    intro x hx
    have hlt := cand24_lt p k h w hw x hx
    have hne : x.val ≠ 20 := fun e => hn ((Fin.ext e : x = 20) ▸ hx)
    omega
  apply le_trans (card_le_card hs)
  have e := excess p k h 20
  rw [(grid24end k).1] at e
  split <;> split at e <;> omega

private lemma tail19 (hne : k ≠ 0) :
    #((L \ grid24 k).filter (fun a => 2^19 ≤ mask a)) ≤ 8 := by
  have hs : ((L \ grid24 k).filter (fun a => 2^19 ≤ mask a)) ⊆
      ((L \ grid24 k).filter (fun a => (20 : Y) ∈ a)) ∪
      ((L \ grid24 k).filter (fun a => (19 : Y) ∈ a)) := by
    intro w hw
    obtain ⟨hw,le⟩ := mem_filter.mp hw
    simp only [mem_union,mem_filter,hw,true_and]
    by_contra! hn
    apply not_lt_of_ge le (mask_aux w 19 ?_).1
    intro x hx
    have hlt := cand24_lt p k h w hw x hx
    have hne : x.val ≠ 20 := fun e => hn.1 ((Fin.ext e : x = 20) ▸ hx)
    have hne' : x.val ≠ 19 := fun e => hn.2 ((Fin.ext e : x = 19) ▸ hx)
    omega
  apply le_trans ((card_le_card hs).trans (card_union_le _ _))
  have e := excess p k h 20
  have f := excess p k h 19
  rw [(grid24end k).1, ite_eq_right hne] at e
  rw [(grid24end k).2, ite_eq_right hne] at f
  omega
theorem clique24 : ∃ s : Finset Nat, s.card = 12 ∧
    L \ grid24 k = s.image (fun i => unmask ((cand24 k)[i]?.getD 0)) ∧
    (∀ i ∈ s, i < (cand24 k).length) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → let a := ((cand24 k)[i]?.getD 0) &&& ((cand24 k)[j]?.getD 0); a &&& (a-1) = 0) ∧
    (s.filter (fun i => 2^(if k=0 then 20 else 19) ≤ ((cand24 k)[i]?.getD 0))).card ≤ (if k=0 then 5 else 8) ∧
    (s.filter (fun i => 2^20 ≤ ((cand24 k)[i]?.getD 0))).card ≤ (if k=0 then 5 else 4) := by
  have ha : ∀ w ∈ L \ grid24 k, ∃ i : ℕ, i < (cand24 k).length ∧
      ((cand24 k)[i]?.getD 0) = mask w := by
    intro w hw
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (mem_cand24 p k h w hw)
    exact ⟨i,hi,by rw [List.getElem?_eq_getElem hi,eq]; rfl⟩
  choose! f hf he using ha
  have inj : Set.InjOn f ↑(L \ grid24 k) := by
    intro u hu v hv eq
    have e := he u hu
    rw [eq,he v hv] at e
    simpa [unmask_mask] using congrArg unmask e.symm
  have filterBound (n : ℕ) :
      #(((L \ grid24 k).image f).filter (fun i => 2^n ≤ ((cand24 k)[i]?.getD 0))) ≤
      #((L \ grid24 k).filter (fun a => 2^n ≤ mask a)) := by
    rw [filter_image]
    apply le_trans card_image_le
    apply card_le_card
    intro w hw
    obtain ⟨hw,a⟩ := mem_filter.mp hw
    rw [he w hw] at a
    exact mem_filter.mpr ⟨hw,a⟩
  refine ⟨(L \ grid24 k).image f, ?_, ?_, ?_, ?_, ?_, (filterBound _).trans (tail20 p k h)⟩
  · rw [card_image_of_injOn inj, card_sdiff_of_subset h,p.card,grid24_card]
  · rw [image_image]
    exact (image_congr (g:=id) (s:=L \ grid24 k) (fun w hw => by
      simp only [Function.comp_apply, he w hw, unmask_mask, id_eq])).trans image_id |>.symm
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact hf w hw
  · intro i hi j hj hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rw [he u hu, he v hv]
    exact lowMeet u v (p.sep u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 (fun e => hne (congrArg f e)))
  · apply le_trans (filterBound _)
    by_cases ht : k = 0
    · simpa only [ht, ↓reduceIte] using tail20 p k h
    · simpa only [ht, ↓reduceIte] using tail19 p k h ht
#print axioms clique24
end Rook

end

section
-- DFS24





namespace Rook
open Search

theorem dfs24 {L : Code} (p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L) : ∃ j : Fin 5, Rel24 L (model24 j) := by
  obtain ⟨s,hs,eq,hi,he,hc,hd⟩ := clique24 p k h
  refine iso24 p k h s hs eq (Search.complete k s hs hi he hc hd ?_)
  fin_cases k
  · exact tree0
  · exact tree1
  · exact tree2
#print axioms dfs24
end Rook

end







open Finset Rook

theorem base24 : CWBounds.UpperBound 24 8 6 84 := by
  intro C hc
  by_contra! h
  obtain ⟨L,E,p,a⟩ := reduce85 C hc (by omega) CyclicLink.cap22_85
  obtain ⟨k,hk⟩ := lay24 p
  obtain ⟨L',E',p',a',hg⟩ := reindex85 p a hk
  obtain ⟨j,hj⟩ := dfs24 p' k hg
  obtain ⟨M,F,q,b,hm⟩ := reindex85 p' a' hj
  have size : (model24 j).card = 22 := by fin_cases j <;> decide +kernel
  have eq : model24 j = M := eq_of_subset_of_card_le hm (by rw [q.card, size])
  subst M
  exact forbid85 j b

#print axioms base24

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

end CWJohnson

theorem base25 : CWBounds.UpperBound 25 8 7 300 := CWJohnson.j1 base24 (by decide)

#print axioms base25

theorem solution : CWBounds.UpperBound 26 8 8 975 := CWJohnson.j1 base25 (by decide)

#print axioms solution
