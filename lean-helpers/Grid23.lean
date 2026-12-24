import Check23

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
