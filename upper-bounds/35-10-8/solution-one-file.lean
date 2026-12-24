import CWBounds
import Mathlib

section
-- Dual33

open Finset
namespace P33
abbrev F := Fin 6
abbrev Cell := F × F
structure Dual where
  miss : Finset Cell
  j : F
  S : Finset (Finset Cell)
  B : Finset (Finset Cell)
  count : miss.card = 6 ∨ miss.card = 7
  rows : ∀ x, ∃ y, (x,y) ∈ miss
  cols : ∀ y, ∃ x, (x,y) ∈ miss
  twice : miss.card = 7 → ∃ x z, x ≠ z ∧ (x,j) ∈ miss ∧ (z,j) ∈ miss
  size : 10 ≤ S.card
  six : miss.card = 6 → 14 ≤ S.card
  many : 14 ≤ S.card ∨ 15 ≤ S.card + B.card
  full : ∀ s ∈ S, s.card = 6
  part : ∀ b ∈ B, b.card = 5 ∧ ∀ x, (x,j) ∉ b
  ok : ∀ s ∈ S ∪ B, Disjoint s miss ∧ Set.InjOn Prod.fst (s : Set Cell) ∧ Set.InjOn Prod.snd (s : Set Cell)
  lin : ∀ s ∈ S ∪ B, ∀ t ∈ S ∪ B, s ≠ t → (s ∩ t).card ≤ 1
  dis : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Disjoint b c

def forbidden (k : ℕ) (x y : F) : Prop :=
  if k = 0 then x = y else if k = 1 then x = y ∨ (x = 0 ∧ y = 1) else
  (x < 2 ∧ y = 2) ∨ (x = 2 ∧ y < 2) ∨ (3 ≤ x ∧ x = y)

def Normal (k : ℕ) (D : Dual) := (∀ x y, (x,y) ∈ D.miss ↔ forbidden k x y) ∧ (k = 0 ∧ 14 ≤ D.S.card ∨ k = 1 ∧ D.j = 1 ∨ k = 2 ∧ D.j = 2)
end P33

end

section
-- Search33

namespace P33.C
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev V := Fin 6
abbrev E := V × V
def pos (e : E) := 6*e.1.val + e.2.val
def mask : List E → ℕ
  | [] => 0
  | e :: es => 2^pos e ||| mask es

def reps := (List.finRange 6).permutations'.map ((List.finRange 6).zip ·)
def swaps := (List.finRange 6).flatMap fun i => ((List.finRange 6).filter (· < i)).map fun j => (i,j)
def ren (p : E) (v : V) := if p.1 = v then p.2 else if p.2 = v then p.1 else v
def minimal (L : List E) := swaps.all fun p => mask L ≤ mask (L.map (Prod.map (ren p) (ren p)))
def ders := reps.filter fun L => L.all fun e => e.1 != e.2
def red (q : E × E) (v : V) := ren q.1 (ren q.2 v)
def minimal2 (L : List E) := (swaps.product swaps).all fun q => mask L ≤ mask (L.map (Prod.map (red q) (red q)))
def first := ((ders.filter minimal).filter minimal2).map mask
def fits (x y : ℕ) : Bool := let z := x &&& y; z &&& (z-1) == 0
def pool (x : ℕ) := (ders.map mask).filter fun y => (x &&& y != 0) && fits x y
def edges (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => (if fits x y then 1 else 0) ||| (edges x ys <<< 1)
def G (P : List ℕ) := (P.map fun x => edges x P)

def remove (m i : ℕ) := m ^^^ (m &&& (2^i))
def cut (m a : ℕ) := m ^^^ (m &&& a)
-- k colors left, t options for current color, s uncolored
-- m full set, n clique goal
def pick (m : ℕ) :=
  let a := if m >>> 64 == 0 then 0 else 64
  let b := if m >>> (a+32) == 0 then a else a+32
  let c := if m >>> (b+16) == 0 then b else b+16
  let d := if m >>> (c+8) == 0 then c else c+8
  let e := if m >>> (d+4) == 0 then d else d+4
  let f := if m >>> (e+2) == 0 then e else e+2
  if m >>> (f+1) == 0 then f else f+1

def fail (A : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, n, m, k, s, t =>
    if s == 0 then true else if t != 0 then
      let i := pick t
      fail A f n m k (cut s (t &&& 2^i)) (cut (remove t i) (A.getD i 0))
    else if k != 0 then fail A f n m (k-1) s s
    else if n ≤ 1 then false else
      let i := pick s
      let r := remove m i &&& A.getD i 0
      fail A f n (remove m i) 0 (remove s i) 0 && fail A f (n-1) r (n-2) r 0

def check (P : List ℕ) := let m := 2^P.length-1; fail (G P) 400 12 m 11 m 0
open Finset

theorem cut_bit (m a j : ℕ) : (cut m a).testBit j = true ↔ m.testBit j = true ∧ a.testBit j = false := by
  rw [cut,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp

theorem remove_bit (m i j : ℕ) : (remove m i).testBit j = true ↔ m.testBit j = true ∧ i ≠ j := by
  simp [remove,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp [Nat.testBit_two_pow]

def part (X : Finset ℕ) (s : ℕ) := X.filter fun j => s.testBit j = true

theorem part_all {X : Finset ℕ} {s : ℕ} (h : ∀ j ∈ X, s.testBit j = true) : part X s = X :=
  filter_true_of_mem h

theorem part_remove {X : Finset ℕ} {s i : ℕ} (h : i ∉ X) : part X (remove s i) = part X s := by
  ext j; simp only [part,mem_filter,remove_bit]; grind

theorem sound (A : List ℕ) (f n m k s t : ℕ) (X : Finset ℕ)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (A.getD i 0).testBit j = true)
    (xm : ∀ j ∈ X, m.testBit j = true) (sz : n ≤ X.card)
    (ct : k < (part X s).card)
    (co : k+1 < (part X s).card ∨ ∀ j ∈ X, t.testBit j = false)
    (h : fail A f n m k s t = true) : False := by
  induction f generalizing n m k s t X with
  | zero => simp [fail] at h
  | succ f ih =>
    have ns : s ≠ 0 := by rintro rfl; simp [part] at ct
    rw [fail,ite_eq_right (by simpa)] at h
    by_cases nt : t ≠ 0
    · rw [ite_eq_left (by simpa)] at h
      let i := pick t
      let s' := cut s (t &&& 2^i)
      let t' := cut (remove t i) (A.getD i 0)
      have sub : (part X s).erase i ⊆ part X s' := by
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        obtain ⟨hj,hb⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,(cut_bit ..).mpr ⟨hb,by simp [Nat.testBit_and,hne.symm]⟩⟩
      by_cases hi : i ∈ X ∧ t.testBit i = true
      · have cc := co.resolve_right (by intro h; simpa [hi.2] using h i hi.1)
        have hh := card_le_card sub
        rw [card_erase_eq_ite] at hh
        refine ih n m k s' t' X cl xm sz (by split at hh <;> omega) (.inr ?_) h
        intro j hj
        by_cases he : i = j
        · simp [t',cut_bit,←Bool.not_eq_true,remove_bit,he]
        simp [t',←Bool.not_eq_true,cut_bit]; exact fun _ => cl i hi.1 j hj he
      · have hh : part X s' = part X s := by
          ext j
          simp only [part,s',mem_filter,cut_bit,Nat.testBit_and,Nat.testBit_two_pow]
          by_cases he : i = j
          · subst j; by_cases hx : i ∈ X <;> simp_all only [false_and,not_false_eq_true,decide_true, Bool.and_true, and_true, true_and, Bool.not_eq_true]
          simp [he]
        refine ih n m k s' t' X cl xm sz (hh.symm ▸ ct) ?_ h
        rw [hh]; refine co.imp_right fun hh j hj => ?_
        simp [t',←Bool.not_eq_true,cut_bit,remove_bit,hh j hj]
    · have ht := not_ne_iff.mp nt; subst t
      rw [ite_eq_right (by simp)] at h
      by_cases nk : k ≠ 0
      · rw [ite_eq_left (by simpa)] at h
        exact ih n m (k-1) s s X cl xm sz (by omega) (.inl (by omega)) h
      have hk := not_ne_iff.mp nk; subst k
      rw [ite_eq_right (by simp)] at h
      split at h
      · simp at h
      rename_i hn
      let i := pick s
      let r := remove m i &&& A.getD i 0
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      by_cases hi : i ∈ X
      · have inr : ∀ j ∈ X.erase i, r.testBit j = true := by
          intro j hj
          obtain ⟨he,hj⟩ := mem_erase.mp hj
          simp [r,Nat.testBit_and,remove_bit,he.symm,xm j hj]; exact cl i hi j hj he.symm
        have zz := card_erase_of_mem hi
        refine ih (n-1) r (n-2) r 0 (X.erase i) ?_ inr (by omega) ?_ (.inr (by simp)) h₂
        · exact fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
        rw [part_all inr]; omega
      · refine ih n (remove m i) 0 (remove s i) 0 X cl ?_ sz ?_ (.inr (by simp)) h₁
        · intro j hj; rw [remove_bit]; exact ⟨xm j hj,by grind⟩
        rw [part_remove hi]; exact ct

theorem edge (x : ℕ) (P : List ℕ) (j : ℕ) (hj : j < P.length) :
    (edges x P).testBit j = fits x P[j] := by
  induction P generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    cases j with
    | zero => cases he : fits x y <;> simp [edges,he]
    | succ j =>
      have hj' : j < ys.length := by simpa using hj
      rw [edges,Nat.testBit_or,Nat.testBit_shiftLeft]
      cases he : fits x y <;> simp [ih j hj',Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem adj (P : List ℕ) (i j : ℕ) (hi : i < P.length) (hj : j < P.length) :
    ((G P).getD i 0).testBit j = fits P[i] P[j] := by
  simp [G,List.getElem?_eq_getElem hi,edge _ _ j hj]

abbrev Perm := Equiv.Perm V

def graph (x : Perm) : List E := (List.finRange 6).zip ((List.finRange 6).map x)

theorem graph_mem (x : Perm) (e : E) : e ∈ graph x ↔ x e.1 = e.2 := by
  have h := List.zip_map' (f := id) (g := x) (l := List.finRange 6)
  rw [List.map_id] at h
  rcases e with ⟨a,b⟩
  simp [graph,h]

theorem in_ders {x : Perm} (h : ∀ i, x i ≠ i) : graph x ∈ ders := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨_,List.mem_permutations'.mpr ?_,rfl⟩,List.all_eq_true.mpr ?_⟩
  · rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map x.injective) (List.nodup_finRange _)]
    intro i; simp [x.surjective i]
  · intro e he
    have := graph_mem x e |>.mp he
    simp [←this,(h e.1).symm]

def relabel (p : Perm) (x : Perm) : Perm := p.symm.trans (x.trans p)

theorem trans_mem (p x : Perm) :
    ((graph x).map (Prod.map p p)).toFinset = (graph (relabel p x)).toFinset := by
  ext ⟨a,b⟩
  simp [graph_mem,relabel]
  constructor
  · rintro ⟨i,he,hh⟩; rw [←he,p.symm_apply_apply,hh]
  exact fun he => ⟨_,p.apply_symm_apply a,he⟩

theorem pos_inj : Function.Injective pos := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [pos] at h
  exact Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))

theorem mask_spec (L : List E) (i : ℕ) :
    (mask L).testBit i = true ↔ ∃ e ∈ L.toFinset, pos e = i := by
  induction L with
  | nil => simp [mask]
  | cons e L ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [Nat.testBit_two_pow,or_and_right,exists_or]

theorem mask_ext {L M : List E} (h : L.toFinset = M.toFinset) : mask L = mask M := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff,mask_spec,mask_spec,h]

def code (x : Perm) := mask (graph x)

theorem code_spec (x : Perm) (i : ℕ) :
    (code x).testBit i = true ↔ ∃ a : V, pos (a,x a) = i := by
  rw [code,mask_spec]
  simp [Prod.exists,graph_mem]

theorem code_inj : Function.Injective code := by
  intro x y h
  ext a
  obtain ⟨b,e⟩ := (code_spec y (pos (a,x a))).mp (h ▸ (code_spec x _).mpr ⟨a,rfl⟩)
  obtain ⟨rfl,he⟩ := Prod.mk.inj (pos_inj e)
  exact congrArg Fin.val he.symm

theorem code_fits {x y : Perm} (h : ∀ a b, x a = y a → x b = y b → a = b) :
    fits (code x) (code y) = true ∧ (code x &&& code y = 0 → ∀ a, x a ≠ y a) := by
  have inter (i : ℕ) : (code x &&& code y).testBit i = true ↔ ∃ a, x a = y a ∧ pos (a,x a) = i := by
    rw [Nat.testBit_and,Bool.and_eq_true,code_spec,code_spec]
    constructor
    · rintro ⟨⟨a,rfl⟩,b,he⟩
      obtain ⟨rfl,hb⟩ := Prod.mk.inj (pos_inj he)
      exact ⟨_,hb.symm,rfl⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨⟨a,rfl⟩,a,by rw [ha]⟩
  refine ⟨?_,fun he a ha => ?_⟩
  · by_cases hx : ∃ a, x a = y a
    · obtain ⟨a,ha⟩ := hx
      have hh : code x &&& code y = 2^(pos (a,x a)) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Bool.eq_iff_iff,inter,Nat.testBit_two_pow,decide_eq_true_eq]
        constructor
        · rintro ⟨b,hb,rfl⟩; rw [h a b ha hb]
        exact fun eq => ⟨a,ha,eq⟩
      simp [fits,hh]
    have hh : code x &&& code y = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Bool.eq_iff_iff,inter]; push Not at hx; simp [hx]
    simp [fits,hh]
  have := (inter _).mpr ⟨a,ha,rfl⟩
  simp [he] at this

theorem relabel_apply (p x : Perm) (a : V) : relabel p x a = p (x (p.symm a)) := rfl

theorem relabel_der (p x : Perm) (h : ∀ a, x a ≠ a) : ∀ a, relabel p x a ≠ a := by
  intro a he
  exact h _ (p.apply_eq_iff_eq.mp (he.trans (p.apply_symm_apply a).symm))

theorem ren_swap (q : E) : ren q = Equiv.swap q.1 q.2 := by
  funext a; simp [ren,Equiv.swap_apply_def,eq_comm]

theorem norm (x : Perm) (h : ∀ a, x a ≠ a) : ∃ p : Perm, code (relabel p x) ∈ first := by
  classical
  let Q (n : ℕ) := ∃ p : Perm, code (relabel p x) = n
  have ex : ∃ n, Q n := ⟨_,1,rfl⟩
  obtain ⟨p,hp⟩ := Nat.find_spec ex
  have small (g : Perm) : mask (graph (relabel p x)) ≤
      mask ((graph (relabel p x)).map (Prod.map g g)) := by
    rw [mask_ext (trans_mem g (relabel p x))]
    change code (relabel p x) ≤ code (relabel g (relabel p x))
    rw [hp]
    exact Nat.find_min' ex ⟨p.trans g,rfl⟩
  refine ⟨p,List.mem_map.mpr ⟨graph (relabel p x),List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨in_ders (relabel_der p x h),?_⟩,?_⟩,rfl⟩⟩
  · apply List.all_eq_true.mpr
    intro q _; simp only [decide_eq_true_eq,ren_swap]; exact small _
  · apply List.all_eq_true.mpr
    intro q _; simp only [decide_eq_true_eq]
    have he : red q = ((Equiv.swap q.2.1 q.2.2).trans (Equiv.swap q.1.1 q.1.2)) := by
      funext a; simp [red,ren_swap]
    rw [he]; exact small _

theorem ban (P : List ℕ) (hc : check P = true) (f : Fin 15 → Perm)
    (ha : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y)
    (S : Finset (Fin 15)) (hs : 12 ≤ S.card) (hin : ∀ i ∈ S, code (f i) ∈ P) : False := by
  have idx : ∀ i, ∃ j : ℕ, i ∈ S → ∃ hj : j < P.length, P[j] = code (f i) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hin i hi)
      exact ⟨j, fun _ => ⟨hj,he⟩⟩
    exact ⟨0,fun hh => (hi hh).elim⟩
  choose g hg using idx
  have gi : Set.InjOn g S := by
    intro i hi j hj e
    by_contra hn
    obtain ⟨a,ha'⟩ := hg i hi
    obtain ⟨b,hb'⟩ := hg j hj
    have he : f i = f j := code_inj (by rw [←ha',←hb']; simp only [e])
    have := ha i j hn 0 1 (by rw [he]) (by rw [he])
    exact absurd this (by decide)
  let X := S.image g
  let m := 2^P.length-1
  have hz : 12 ≤ X.card := by rw [show X = S.image g from rfl,card_image_of_injOn gi]; exact hs
  have hm : ∀ i ∈ X, m.testBit i = true := by
    intro i hi; obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    simpa [m,Nat.testBit_two_pow_sub_one] using (hg i hiS).choose
  refine sound (G P) 400 12 m 11 m 0 X ?_ hm hz ?_ (.inr (by simp)) hc
  · intro i hi j hj hn
    obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hjS,rfl⟩ := mem_image.mp hj
    obtain ⟨a,ha'⟩ := hg i hiS
    obtain ⟨b,hb'⟩ := hg j hjS
    rw [adj _ _ _ a b,ha',hb']
    exact (code_fits (ha i j (fun e => hn (congrArg _ e)))).1
  rw [part_all hm]; omega

theorem finish (hh : ∀ x ∈ first, check (pool x) = true)
    (f : Fin 15 → Equiv.Perm (Fin 6)) (hn : ∀ i x, f i x ≠ x)
    (ha : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y)
    (hg : ∀ i, (Finset.univ.filter (fun j => ∀ x, f i x ≠ f j x)).card ≤ 2) : False := by
  obtain ⟨p,hp⟩ := norm (f 0) (hn 0)
  let g := fun i => relabel p (f i)
  have hga : ∀ i j, i ≠ j → ∀ x y, g i x = g j x → g i y = g j y → x = y := by
    intro i j he x y hx hy
    apply p.symm.injective
    exact ha i j he _ _ (p.injective hx) (p.injective hy)
  let T := univ.filter (fun j => ∀ x, f 0 x ≠ f j x)
  have ht : T.card ≤ 2 := hg 0
  refine ban _ (hh _ hp) g hga ((univ \ T).erase 0) ?_ ?_
  · rw [card_erase_eq_ite,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    split <;> omega
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨hfit,hdis⟩ := code_fits (hga 0 j hne.symm)
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨graph (g j),in_ders (relabel_der p _ (hn j)),rfl⟩,Bool.and_eq_true_iff.mpr ⟨?_,hfit⟩⟩
  rw [bne_iff_ne]
  intro he
  apply (mem_sdiff.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,fun x heq => hdis he (p x) (by simp [g,relabel_apply,heq])⟩
end P33.C

end

section
-- Hunt33

namespace P33.Six
open C Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
-- X is a clique of n full permutations, with a further compatible permutation
-- in mask z. Require the latter only at leaves (without forcing disjointness).
def hunt (A B : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | f+1, z, n, m, k, s, t =>
    if s == 0 then true else if t != 0 then
      let i := pick t
      hunt A B f z n m k (cut s (t &&& 2^i)) (cut (remove t i) (A.getD i 0))
    else if k != 0 then hunt A B f z n m (k-1) s s
    else
      let i := pick s
      let r := remove m i &&& A.getD i 0
      hunt A B f z n (remove m i) 0 (remove s i) 0 &&
        (let w := z &&& B.getD i 0
         if n ≤ 1 then w == 0 else hunt A B f w (n-1) r (n-2) r 0)

def L := ders.map mask
def test (x : ℕ) :=
  let P := pool x
  let m := 2^P.length-1
  hunt (G P) (P.map (fun v => edges v L)) 400 (edges x L) 11 m 10 m 0

theorem hunt_sound (A B : List ℕ) (u z f n m k s t : ℕ) (X : Finset ℕ)
    (hz : z.testBit u = true) (hu : ∀ i ∈ X, (B.getD i 0).testBit u = true)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (A.getD i 0).testBit j = true)
    (xm : ∀ j ∈ X, m.testBit j = true) (sz : n ≤ X.card)
    (ct : k < (part X s).card)
    (co : k+1 < (part X s).card ∨ ∀ j ∈ X, t.testBit j = false)
    (h : hunt A B f z n m k s t = true) : False := by
  induction f generalizing z n m k s t X with
  | zero => simp [hunt] at h
  | succ f ih =>
    have ns : s ≠ 0 := by rintro rfl; simp [part] at ct
    rw [hunt,ite_eq_right (by simpa)] at h
    by_cases nt : t ≠ 0
    · rw [ite_eq_left (by simpa)] at h
      let i := pick t
      let s' := cut s (t &&& 2^i)
      let t' := cut (remove t i) (A.getD i 0)
      have sub : (part X s).erase i ⊆ part X s' := by
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        obtain ⟨hj,hb⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,(cut_bit ..).mpr ⟨hb,by simp [Nat.testBit_and,hne.symm]⟩⟩
      by_cases hi : i ∈ X ∧ t.testBit i = true
      · have cc := co.resolve_right (by intro h; simpa [hi.2] using h i hi.1)
        have hh := card_le_card sub
        rw [card_erase_eq_ite] at hh
        refine ih z n m k s' t' X hz hu cl xm sz (by split at hh <;> omega) (.inr ?_) h
        intro j hj
        by_cases he : i = j
        · simp [t',cut_bit,←Bool.not_eq_true,remove_bit,he]
        simp [t',←Bool.not_eq_true,cut_bit]; exact fun _ => cl i hi.1 j hj he
      · have hh : part X s' = part X s := by
          ext j
          simp only [part,s',mem_filter,cut_bit,Nat.testBit_and,Nat.testBit_two_pow]
          by_cases he : i = j
          · subst j; by_cases hx : i ∈ X <;> simp_all only [false_and,not_false_eq_true,decide_true, Bool.and_true, and_true, true_and, Bool.not_eq_true]
          simp [he]
        refine ih z n m k s' t' X hz hu cl xm sz (hh.symm ▸ ct) ?_ h
        rw [hh]; refine co.imp_right fun hh j hj => ?_
        simp [t',←Bool.not_eq_true,cut_bit,remove_bit,hh j hj]
    · have ht := not_ne_iff.mp nt; subst t
      rw [ite_eq_right (by simp)] at h
      by_cases nk : k ≠ 0
      · rw [ite_eq_left (by simpa)] at h
        exact ih z n m (k-1) s s X hz hu cl xm sz (by omega) (.inl (by omega)) h
      have hk := not_ne_iff.mp nk; subst k
      rw [ite_eq_right (by simp)] at h
      let i := pick s
      let r := remove m i &&& A.getD i 0
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      by_cases hi : i ∈ X
      · have inr : ∀ j ∈ X.erase i, r.testBit j = true := by
          intro j hj
          obtain ⟨he,hj⟩ := mem_erase.mp hj
          simp [r,Nat.testBit_and,remove_bit,he.symm,xm j hj]; exact cl i hi j hj he.symm
        have zz := card_erase_of_mem hi
        have he : (z &&& B.getD i 0).testBit u = true := by rw [Nat.testBit_and,hz,hu i hi]; rfl
        dsimp only at h₂
        split at h₂
        · rw [beq_iff_eq] at h₂; rw [h₂] at he; simp at he
        refine ih _ (n-1) r (n-2) r 0 (X.erase i) he (fun j hj => hu j (mem_of_mem_erase hj)) ?_ inr (by omega) ?_ (.inr (by simp)) h₂
        · exact fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
        rw [part_all inr]; omega
      · refine ih z n (remove m i) 0 (remove s i) 0 X hz hu cl ?_ sz ?_ (.inr (by simp)) h₁
        · intro j hj; rw [remove_bit]; exact ⟨xm j hj,by grind⟩
        rw [part_remove hi]; exact ct

end P33.Six

end

section
-- HuntTest33_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P33.Six
theorem chk1 : test 1108379664 = true := by decide +kernel
end P33.Six

end

section
-- HuntTest33_2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P33.Six
theorem chk2 : test 1111622148 = true := by decide +kernel
end P33.Six

end

section
-- HuntTest33_3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P33.Six
theorem chk3 : test 1108412424 = true := by decide +kernel
end P33.Six

end

section
-- HuntTest33_4

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P33.Six
theorem chk4 : test 1108378656 = true := by decide +kernel
end P33.Six

end

section
-- Six33





namespace P33.Six
open C Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
theorem noext (x : ℕ) (hc : test x = true) (f : Fin 14 → Perm)
    (ha : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y)
    (S : Finset (Fin 14)) (hs : 11 ≤ S.card) (hin : ∀ i ∈ S, code (f i) ∈ pool x)
    (w : Fin 14) (hw : w ∉ S) (hl : code (f w) ∈ L) (hf : fits x (code (f w)) = true) : False := by
  let P := pool x
  obtain ⟨u,hu,he⟩ := List.mem_iff_getElem.mp hl
  have idx : ∀ i, ∃ j : ℕ, i ∈ S → ∃ hj : j < P.length, P[j] = code (f i) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hin i hi)
      exact ⟨j, fun _ => ⟨hj,he⟩⟩
    exact ⟨0,fun hh => (hi hh).elim⟩
  choose g hg using idx
  have gi : Set.InjOn g S := by
    intro i hi j hj e
    by_contra hn
    obtain ⟨a,ha'⟩ := hg i hi
    obtain ⟨b,hb'⟩ := hg j hj
    have he : f i = f j := code_inj (by rw [←ha',←hb']; simp only [e])
    have := ha i j hn 0 1 (by rw [he]) (by rw [he])
    exact absurd this (by decide)
  let X := S.image g
  let m := 2^P.length-1
  have hz : 11 ≤ X.card := by rw [show X = S.image g from rfl,card_image_of_injOn gi]; exact hs
  have hm : ∀ i ∈ X, m.testBit i = true := by
    intro i hi; obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    simpa [m,Nat.testBit_two_pow_sub_one] using (hg i hiS).choose
  refine hunt_sound (G P) (P.map (fun v => edges v L)) u (edges x L) 400 11 m 10 m 0 X ?_ ?_ ?_ hm hz ?_ (.inr (by simp)) hc
  · rw [edge _ _ _ hu,he]; exact hf
  · intro i hi
    obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    obtain ⟨a,ha'⟩ := hg i hiS
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using a),Option.getD_some,List.getElem_map,ha',edge _ _ _ hu,he]
    exact (code_fits (ha i w (by rintro rfl; contradiction))).1
  · intro i hi j hj hn
    obtain ⟨i,hiS,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hjS,rfl⟩ := mem_image.mp hj
    obtain ⟨a,ha'⟩ := hg i hiS
    obtain ⟨b,hb'⟩ := hg j hjS
    rw [adj _ _ _ a b,ha',hb']
    exact (code_fits (ha i j (fun e => hn (congrArg _ e)))).1
  rw [part_all hm]; omega

theorem no14 (hh : ∀ x ∈ first, test x = true)
    (f : Fin 14 → Equiv.Perm (Fin 6)) (hn : ∀ i x, f i x ≠ x)
    (ha : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y)
    (a : Fin 14) (hg : (Finset.univ.filter (fun j => ∀ x, f a x ≠ f j x)).card ≤ 2) : False := by
  obtain ⟨p,hp⟩ := norm (f a) (hn a)
  let g := fun i => relabel p (f i)
  have hga : ∀ i j, i ≠ j → ∀ x y, g i x = g j x → g i y = g j y → x = y := by
    intro i j he x y hx hy
    apply p.symm.injective
    exact ha i j he _ _ (p.injective hx) (p.injective hy)
  let T := univ.filter (fun j => ∀ x, f a x ≠ f j x)
  have ht : T.card ≤ 2 := hg
  obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq (s := (univ \ T).erase a) (n := 11) (by
    rw [card_erase_eq_ite,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    split <;> omega)
  obtain ⟨w,hw⟩ := exists_mem_notMem_of_card_lt_card (s := insert a S) (t := univ) (by
    rw [card_univ,Fintype.card_fin,card_insert_eq_ite]; split <;> omega)
  have hw' := hw.2
  simp only [mem_insert,not_or] at hw'
  refine noext _ (hh _ hp) g hga S hSc.ge ?_ w hw'.2 ?_ (code_fits (hga a w (Ne.symm hw'.1))).1
  swap
  · exact List.mem_map.mpr ⟨graph (g w),in_ders (relabel_der p _ (hn w)),rfl⟩
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp (hS hj)
  obtain ⟨hfit,hdis⟩ := code_fits (hga a j hne.symm)
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨graph (g j),in_ders (relabel_der p _ (hn j)),rfl⟩,Bool.and_eq_true_iff.mpr ⟨?_,hfit⟩⟩
  rw [bne_iff_ne]
  intro he
  apply (mem_sdiff.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,fun x heq => hdis he (p x) (by simp [g,relabel_apply,heq])⟩
end P33.Six
open Finset
namespace P33
open C
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
private theorem nout {α : Type} [Fintype α] [DecidableEq α] (W : Finset α) :
    ∑ j, (if j ∈ W then 0 else 1 : ℕ) = Fintype.card α - W.card := by
  calc
    _ = ∑ j, (if j ∉ W then 1 else 0 : ℕ) := by
      apply sum_congr rfl; intro j _; by_cases h : j ∈ W <;> simp [h]
    _ = _ := by rw [←sum_filter,sum_const,smul_eq_mul,mul_one,filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _),card_univ]

private theorem good (f : Fin 14 → Equiv.Perm F) (hn : ∀ i x, f i x ≠ x)
    (ha : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y) :
    ∃ i, (univ.filter (fun j => ∀ x, f i x ≠ f j x)).card ≤ 2 := by
  let U := (univ : Finset Cell).filter (fun e => e.2 ≠ e.1)
  have hu : U.card = 30 := by decide +kernel
  let a (i : Fin 14) (e : Cell) : ℕ := if f i e.1 = e.2 then 1 else 0
  let m (e : Cell) := ∑ i, a i e
  have sum6 i : ∑ e ∈ U, a i e = 6 := by
    have he : U.filter (fun e => f i e.1 = e.2) = univ.image (fun x => (x, f i x)) := by
      ext ⟨x,y⟩
      simp [U]; exact fun h => by subst y; apply hn
    simp only [a, ← sum_filter, he, sum_const, smul_eq_mul, mul_one]
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    simp [F]
  have tot : ∑ e ∈ U, m e = 84 := by
    unfold m; rw [sum_comm]; simp [sum6]
  have lo : 240 ≤ ∑ e ∈ U, m e * m e := by
    have aux (n : ℕ) : 5*n ≤ n*n+6 := by
      rcases le_or_gt n 2 with h|h
      · interval_cases n <;> decide
      · nlinarith
    have h := sum_le_sum (s := U) (fun e _ => aux (m e))
    rw [←mul_sum,tot,sum_add_distrib,sum_const,hu] at h
    simp only [smul_eq_mul] at h
    omega
  by_contra! bad
  have hi (i : Fin 14) : ∑ e ∈ U, a i e * m e ≤ 16 := by
    simp only [m,mul_sum]; rw [sum_comm]
    let W := univ.filter (fun j => ∀ x, f i x ≠ f j x)
    have hw : 3 ≤ W.card := bad i
    calc
      _ ≤ ∑ j : Fin 14, ((if i = j then 5 else 0) + (if j ∈ W then 0 else 1)) := by
        refine sum_le_sum ?_
        intro j _
        by_cases h : i = j
        · subst j
          have nw : i ∉ W := by simp [W]
          have hh (e) : a i e * a i e = a i e := by unfold a; split <;> decide
          simp only [hh,sum6,ite_eq_right nw,ite_true,le_refl]
        rw [ite_eq_right h,zero_add]
        have he : ∑ e ∈ U, a i e * a j e = (U.filter (fun e => f i e.1 = e.2 ∧ f j e.1 = e.2)).card := by
          calc
            _ = ∑ e ∈ U, if f i e.1 = e.2 ∧ f j e.1 = e.2 then 1 else 0 := by
              apply sum_congr rfl; intro e _
              by_cases u : f i e.1 = e.2 <;> by_cases v : f j e.1 = e.2 <;> simp [a,u,v]
            _ = _ := by rw [←sum_filter]; simp
        rw [he]
        split
        · next hj =>
          simp only [nonpos_iff_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨_,h1,h2⟩ := mem_filter.mp he
          exact (mem_filter.mp hj).2 _ (h1.trans h2.symm)
        apply card_le_one.mpr
        intro e he r hr
        obtain ⟨_,h1,h2⟩ := mem_filter.mp he
        obtain ⟨_,h3,h4⟩ := mem_filter.mp hr
        have ht := ha i j h _ _ (h1.trans h2.symm) (h3.trans h4.symm)
        exact Prod.ext ht (h1.symm.trans ((congrArg (f i) ht).trans h3))
      _ ≤ 16 := by
        rw [sum_add_distrib]
        rw [nout W]
        simp; omega
  have h := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_comm] at h
  simp only [←sum_mul] at h
  change ∑ e ∈ U, m e * m e ≤ 14*16 at h
  omega

private theorem permOf (D : Dual) (s : Finset Cell) (hs : s ∈ D.S) :
    ∃ f : Equiv.Perm F, ∀ x, (x,f x) ∈ s := by
  obtain ⟨_,hx,hy⟩ := D.ok s (mem_union_left _ hs)
  have hc : Fintype.card ↥s = Fintype.card F := by simp [F,D.full s hs]
  let a : ↥s ≃ F := Equiv.ofBijective (fun e => e.val.1)
    ((Fintype.bijective_iff_injective_and_card ..).mpr
      ⟨fun x y h => Subtype.ext (hx x.property y.property h),hc⟩)
  let b : ↥s ≃ F := Equiv.ofBijective (fun e => e.val.2)
    ((Fintype.bijective_iff_injective_and_card ..).mpr
      ⟨fun x y h => Subtype.ext (hy x.property y.property h),hc⟩)
  refine ⟨a.symm.trans b, fun x => ?_⟩
  have he : (x,(a.symm.trans b) x) = (a.symm x).val := Prod.ext (a.apply_symm_apply x).symm rfl
  rw [he]; exact (a.symm x).property

theorem sixFalse (D : Dual) (h : Normal 0 D) : False := by
  have hs : 14 ≤ D.S.card := by rcases h.2 with h|h|h <;> simp_all
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hs
  let t := (Finset.equivFinOfCardEq hc).symm
  have ht (i) := hS (t i).property
  choose f hf using fun i => permOf D _ (ht i)
  have hn (i x) : f i x ≠ x := by
    intro he
    apply disjoint_left.mp (D.ok _ (mem_union_left _ (ht i))).1 (hf i x)
    exact (h.1 x _).mpr (by simp [forbidden,he])
  have ha (i j) (hi : i ≠ j) (x y) (h1 : f i x = f j x) (h2 : f i y = f j y) : x = y := by
    have hz : (t i).val ≠ (t j).val := fun hh => hi (t.injective (Subtype.ext hh))
    have hu := D.lin _ (mem_union_left _ (ht i)) _ (mem_union_left _ (ht j)) hz
    apply (Prod.mk.inj (card_le_one.mp hu _ (mem_inter.mpr ⟨hf i x,by rw [h1]; exact hf j x⟩)
      _ (mem_inter.mpr ⟨hf i y,by rw [h2]; exact hf j y⟩))).1
  obtain ⟨a,hg⟩ := good f hn ha
  refine Six.no14 ?_ f hn ha a hg
  have hh : first = [1108379664,1111622148,1108412424,1108378656] := by decide +kernel
  intro x hx
  simp [hh] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact Six.chk1
  · exact Six.chk2
  · exact Six.chk3
  · exact Six.chk4
end P33
#print axioms P33.sixFalse

end

section
-- Base33

open Finset
namespace P33
abbrev Pt := Fin 33
abbrev Row := Fin 32
structure Design where
  R : Row → Finset Pt
  T : Pt → Finset Row
  inc : ∀ x y, y ∈ R x ↔ x ∈ T y
  row : ∀ x, (R x).card = 6
  col : ∀ y, (T y).card ≤ 6
  lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1
  dualLin : ∀ x y, x ≠ y → (T x ∩ T y).card ≤ 1
namespace Design
variable (P : Design)
def gap (i : Pt) := univ.filter (fun j => i ≠ j ∧ Disjoint (P.T i) (P.T j))
def d (i : Pt) := 6 - (P.T i).card
def low := univ.filter (fun i => 0 < P.d i)
def high := univ \ P.low
def pure := univ.filter (fun X => P.R X ⊆ P.high)
def away (X : Row) := univ.filter (fun Y => Disjoint (P.R X) (P.R Y))
end Design
end P33

end

section
-- Reduce33

open Finset
namespace P33

lemma mkDesign (R : Row → Finset Pt) (lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1) (reg : ∀ x, (R x).card = 6) :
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
  have ht (y : Pt) : (T y).card ≤ 6 := by
    let u := fun x => (R x).erase y
    have hd : (↑(T y) : Set Row).PairwiseDisjoint u := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro z hza hzb
      exact (mem_erase.mp hza).1 (card_le_one.mp (lin a b hab) _ (mem_inter.mpr
        ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
        (mem_inter.mpr ⟨(h a y).mpr ha, (h b y).mpr hb⟩))
    have hcard (x) (hx : x ∈ T y) : (u x).card = 5 := by
      rw [show u x = (R x).erase y from rfl, card_erase_of_mem ((h x y).mpr hx), reg]
    have hlt := card_le_univ ((T y).biUnion u)
    rw [card_biUnion hd, sum_congr rfl hcard, sum_const] at hlt
    simp [Pt] at hlt
    omega
  exact ⟨⟨R,T,h,reg,ht,lin,dual⟩⟩

theorem design_of_code (C : Finset (Finset Pt)) (hc : CWBounds.IsCode 33 10 6 C)
    (h : 32 ≤ C.card) : Nonempty Design := by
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


theorem reduce (h : ∀ _ : Design, False) : CWBounds.UpperBound 33 10 6 31 := by
  intro C hc
  by_contra! he
  obtain ⟨P⟩ := design_of_code C hc he
  exact h P
end P33

end

section
-- Stats33

open Finset
namespace P33.Design
variable (P : Design)

theorem symm_gap (i j : Pt) : i ∈ P.gap j ↔ j ∈ P.gap i := by
  simp [gap, ne_comm, disjoint_comm]

theorem total : ∑ i, P.d i = 6 := by
  have h : ∑ i, (P.T i).card = ∑ x, (P.R x).card := by
    have hf i : P.T i = univ.filter fun x => i ∈ P.R x := by ext; simp [P.inc]
    simp_rw [hf, card_filter]
    rw [sum_comm]
    simp
  simp [P.row, Row] at h
  have hx (i) : P.d i + (P.T i).card = 6 := Nat.sub_add_cancel (P.col i)
  have e := sum_congr (s₁ := univ) rfl (fun i _ => hx i)
  rw [sum_add_distrib, h] at e
  simp [Pt] at e
  omega

theorem gap_card (i : Pt) : (P.gap i).card = 2 + 5 * P.d i := by
  let F (x) := (P.R x).erase i
  have hd : (↑(P.T i) : Set Row).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hza hzb
    exact (mem_erase.mp hza).1 (card_le_one.mp (P.lin a b hab) _ (mem_inter.mpr
      ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
      (mem_inter.mpr ⟨(P.inc a i).mpr ha, (P.inc b i).mpr hb⟩))
  have hc (x) (hx : x ∈ P.T i) : (F x).card = 5 := by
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

theorem low_card : P.low.card ≤ 6 := by
  calc
    _ = ∑ _i ∈ P.low, 1 := by simp
    _ ≤ ∑ i ∈ P.low, P.d i := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ ∑ i, P.d i := sum_le_sum_of_subset (subset_univ _)
    _ = _ := P.total

theorem away_card (X : Row) : (P.away X).card = 1 + ∑ i ∈ P.R X, P.d i := by
  let F (i) := (P.T i).erase X
  have hd : (↑(P.R X) : Set Pt).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hza hzb
    exact (mem_erase.mp hza).1 (card_le_one.mp (P.dualLin a b hab) _ (mem_inter.mpr
      ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
      (mem_inter.mpr ⟨(P.inc X a).mp ha, (P.inc X b).mp hb⟩))
  have hc (i) (hi : i ∈ P.R X) : (F i).card + P.d i = 5 := by
    rw [show F i = (P.T i).erase X from rfl, card_erase_of_mem ((P.inc X i).mp hi), d]
    have := card_pos.mpr (show (P.T i).Nonempty from ⟨X,(P.inc X i).mp hi⟩)
    have := P.col i
    omega
  have he : P.away X = (univ.erase X) \ (P.R X).biUnion F := by
    ext Y
    by_cases h : X = Y
    · subst Y; simp [away, disjoint_self, ← card_eq_zero, P.row]
    · simp [away, Ne.symm h, F, ← P.inc, disjoint_left]
  have hl : (P.R X).biUnion F ⊆ univ.erase X := by
    intro j hj
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
  rw [he, card_sdiff_of_subset hl, card_biUnion hd]
  have h := sum_congr rfl hc
  rw [sum_add_distrib,sum_const,P.row] at h
  simp [Row] at *
  omega
end P33.Design

end

section
-- MakeDual33


open Finset
namespace P33
namespace Design
variable (P : Design)
private theorem twoHigh : ∃ x ∈ P.high, ∃ y ∈ P.high, y ∈ P.gap x := by
  by_contra! hn
  have hh : 27 ≤ P.high.card := by
    have := P.low_card
    simp [high, card_sdiff_of_subset (subset_univ P.low), Pt]; omega
  have he : ∑ x ∈ P.high, (P.gap x).card = 2 * P.high.card := by
    have h x (hx : x ∈ P.high) : (P.gap x).card = 2 := by
      simp [high,low] at hx
      simp [P.gap_card, hx]
    rw [sum_congr rfl h]; simp [mul_comm]
  have ht := sum_le_sum_of_subset (f := P.d) (subset_univ P.low)
  rw [P.total] at ht
  have hl : ∑ y ∈ P.low, (P.gap y).card ≤ 42 := by
    simp_rw [P.gap_card, sum_add_distrib, ← mul_sum]
    simp only [sum_const, smul_eq_mul]
    have := P.low_card
    omega
  have hc : ∑ x ∈ P.high, (P.gap x).card ≤ ∑ y ∈ P.low, (P.gap y).card := by
    calc
      _ = ∑ x ∈ P.high, ∑ y ∈ P.low, if y ∈ P.gap x then 1 else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← card_filter]
        congr 1
        ext y
        exact ⟨fun h => mem_filter.mpr ⟨by by_contra h'; exact hn x hx y (mem_sdiff.mpr ⟨mem_univ _,h'⟩) h,h⟩,
          fun h => (mem_filter.mp h).2⟩
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun y _ => ?_
        rw [← card_filter]
        exact card_le_card (fun x hx => (P.symm_gap _ _).mp (mem_filter.mp hx).2)
  omega

private theorem axis {x y : Pt} (hx : x ∈ P.high) (hy : y ∈ P.gap x) :
    ∃ (a : Pt) (f : F → Row) (g : Pt → F), x ≠ a ∧ y ≠ a ∧ Disjoint (P.T x) (P.T a) ∧
    (P.T x).card = 6 ∧ (∀ k, f k ∈ P.T x) ∧
    ∀ i, i ≠ x → i ≠ y → i ≠ a → f (g i) ∈ P.T i := by
  have hd : P.d x = 0 := by simpa [high,low] using hx
  have hc : (P.T x).card = 6 := by unfold d at hd; have := P.col x; omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < ((P.gap x).erase y).card by
    rw [card_erase_of_mem hy,P.gap_card,hd]; decide)
  obtain ⟨hay,ha⟩ := mem_erase.mp ha
  have hxy := (mem_filter.mp hy).2.1
  have hxa := (mem_filter.mp ha).2
  have he : P.gap x = {y,a} := by
    symm; refine eq_of_subset_of_card_le (by simp [insert_subset_iff,hy,ha]) ?_
    simp [P.gap_card,hd,hay.symm]
  let e := equivFinOfCardEq hc
  let f (k : F) : Row := (e.symm k).val
  have H (i : Pt) : ∃ k, i ≠ x → i ≠ y → i ≠ a → f k ∈ P.T i := by
    by_cases hi : i ≠ x ∧ i ≠ y ∧ i ≠ a
    · have hm : ¬Disjoint (P.T x) (P.T i) := by
        intro h
        have : i ∈ P.gap x := mem_filter.mpr ⟨mem_univ _, hi.1.symm,h⟩
        simp [he,hi.2.1,hi.2.2] at this
      obtain ⟨r,hr,hr'⟩ := not_disjoint_iff.mp hm
      refine ⟨e ⟨r,hr⟩,fun _ _ _ => ?_⟩
      simpa [f] using hr'
    · exact ⟨0,fun e h j => (hi ⟨e,h,j⟩).elim⟩
  choose g hg using H
  exact ⟨a,f,g,hxa.1,hay.symm,hxa.2,hc,fun k => (e.symm k).property,hg⟩
private theorem small (s : Finset Pt) (g : Pt → F) :
    6 ≤ (univ \ s.image g).card + s.card := by
  rw [card_sdiff_of_subset (subset_univ _)]
  have h : (s.image g).card ≤ s.card := card_image_le
  simp [F]; omega

private theorem less (O : Finset Row) {a : Pt} {r : Row} (hr : r ∈ P.T a) (hr' : r ∉ O) :
    15 ≤ (O \ P.T a).card + (20 - O.card) := by
  have hle : (O ∩ P.T a).card ≤ ((P.T a).erase r).card := by
    apply card_le_card; intro i hi
    obtain ⟨h,h'⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,h'⟩
  rw [card_erase_of_mem hr] at hle
  have := P.col a
  have h := card_sdiff_add_card_inter O (P.T a)
  omega
end Design

set_option maxHeartbeats 2000000 in
/-- Choose disjoint high pencils. Their joint incidence embeds 29 or 30
points into the cells of a six-by-six board. The other twenty rows induce
nonattacking rook placements; keep full placements, and those missing only
the exceptional point of the first pencil. -/
theorem dualOf (P : Design) : Nonempty Dual := by
  classical
  obtain ⟨x,hx,y,hy,h⟩ := P.twoHigh
  obtain ⟨hxy,hdis⟩ := (mem_filter.mp h).2
  obtain ⟨a,f,u,xa,ya,da,cx,fx,fu⟩ := P.axis hx h
  obtain ⟨b,g,v,yb,xb,db,cy,gy,gv⟩ := P.axis hy ((P.symm_gap _ _).mp h)
  let U := (((univ.erase x).erase y).erase a).erase b
  have mem (i : Pt) : i ∈ U ↔ i ≠ b ∧ i ≠ a ∧ i ≠ y ∧ i ≠ x := by simp [U]
  let p (i : Pt) : Cell := (u i,v i)
  have hu (i) (hi : i ∈ U) : i ∈ P.R (f (u i)) := by
    obtain ⟨_,e,r,s⟩ := (mem i).mp hi
    exact (P.inc _ _).mpr (fu _ s r e)
  have hv (i) (hi : i ∈ U) : i ∈ P.R (g (v i)) := by
    obtain ⟨e,_,r,s⟩ := (mem i).mp hi
    exact (P.inc _ _).mpr (gv _ r s e)
  have hp : Set.InjOn p (↑U : Set Pt) := by
    intro i hi j hj he
    obtain ⟨eu,ev⟩ := Prod.mk.inj he
    exact card_le_one.mp (P.lin (f (u i)) (g (v i)) (fun eq =>
      disjoint_left.mp hdis (fx _) (eq.symm ▸ gy _))) _
      (mem_inter.mpr ⟨hu _ hi,hv _ hi⟩) _ (by rw [eu,ev]; exact mem_inter.mpr ⟨hu _ hj,hv _ hj⟩)
  let M := univ \ U.image p
  have cm : M.card = if a = b then 6 else 7 := by
    unfold M
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injOn hp]
    have hc : (((univ.erase x).erase y).erase a).card = 30 := by
      rw [card_erase_of_mem (by simp [xa.symm,ya.symm]), card_erase_of_mem (by simp [hxy.symm]),
        card_erase_of_mem (mem_univ _)]
      simp [Pt]
    by_cases hab : a = b
    · rw [ite_eq_left hab]
      unfold U; rw [← hab, erase_idem, hc]; simp [Cell,F]
    · rw [ite_eq_right hab]
      unfold U; rw [card_erase_of_mem (by simp [yb.symm,xb.symm,Ne.symm hab]),hc]; simp [Cell,F]
  have mr (k : F) : ∃ j, (k,j) ∈ M := by
    let s := (P.R (f k)).erase x
    have hs : s.card = 5 := by unfold s; rw [card_erase_of_mem ((P.inc _ _).mpr (fx k)),P.row]
    have := Design.small s v
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ \ s.image v).card by omega)
    refine ⟨j,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    intro h'
    obtain ⟨i,hi,e⟩ := mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (mem_sdiff.mp hj).2 (mem_image.mpr ⟨_,mem_erase.mpr ⟨((mem i).mp hi).2.2.2,hu i hi⟩,rfl⟩)
  have mc (k : F) : ∃ j, (j,k) ∈ M := by
    let s := (P.R (g k)).erase y
    have hs : s.card = 5 := by unfold s; rw [card_erase_of_mem ((P.inc _ _).mpr (gy k)),P.row]
    have := Design.small s u
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ \ s.image u).card by omega)
    refine ⟨j,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    intro h'
    obtain ⟨i,hi,e⟩ := mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (mem_sdiff.mp hj).2 (mem_image.mpr ⟨_,mem_erase.mpr ⟨((mem i).mp hi).2.2.1,hv i hi⟩,rfl⟩)
  have twice (hc : M.card = 7) : ∃ r s, r ≠ s ∧ (r,v a) ∈ M ∧ (s,v a) ∈ M := by
    have hab : a ≠ b := by intro e; simp [e] at cm; omega
    let t := ((P.R (g (v a))).erase y).erase a
    have ht : t.card = 4 := by
      unfold t
      rw [card_erase_of_mem (mem_erase.mpr ⟨ya.symm,(P.inc _ _).mpr (gv _ ya.symm xa.symm hab)⟩),
        card_erase_of_mem ((P.inc _ _).mpr (gy _)),P.row]
    have := Design.small t u
    have hsub (i) (hi : i ∈ univ \ t.image u) : (i,v a) ∈ M := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro h'
      obtain ⟨z,hz,e⟩ := mem_image.mp h'
      obtain ⟨rfl,e'⟩ := Prod.mk.inj e
      obtain ⟨_,e1,e2,_⟩ := (mem z).mp hz
      exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨z,mem_erase.mpr ⟨e1,mem_erase.mpr
        ⟨e2,by rw [← e']; exact hv _ hz⟩⟩,rfl⟩)
    obtain ⟨r,hr,s,hs,hne⟩ := one_lt_card.mp (show 1 < (univ \ t.image u).card by omega)
    exact ⟨r,s,hne,hsub _ hr,hsub _ hs⟩
  let O := univ \ (P.T x ∪ P.T y)
  have co : O.card = 20 := by
    unfold O
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hdis,cx,cy]
    simp [Row]
  let L := O \ P.T b
  let S := L \ P.T a
  let B := L ∩ P.T a
  have cs : (if a = b then 14 ≤ S.card else 10 ≤ S.card ∧ 15 ≤ S.card + B.card) := by
    split
    · next e =>
        have he : S = O \ P.T b := by ext; simp [S,L,e]
        rw [he]
        have ht := card_sdiff_add_card O (P.T b)
        have ho := card_le_card (show O ⊆ O ∪ P.T b from subset_union_left)
        have := P.col b; omega
    · next e =>
        have hl : 15 ≤ L.card := by
          have := P.less O (fu _ xb.symm yb.symm (Ne.symm e)) (fun h' =>
            (mem_sdiff.mp h').2 (mem_union_left _ (fx _)))
          unfold L; omega
        have ha := P.less L (gv _ ya.symm xa.symm e) (fun h' =>
          (mem_sdiff.mp (mem_sdiff.mp h').1).2 (mem_union_right _ (gy _)))
        have he : S.card + B.card = L.card := card_sdiff_add_card_inter _ _
        exact ⟨by unfold S; omega, by omega⟩
  have out (r) (hr : r ∈ L) : r ∉ P.T x ∧ r ∉ P.T y ∧ r ∉ P.T b := by simp [L,O] at hr; tauto
  let C (r) := P.R r ∩ U
  let E (r) := (C r).image p
  have sub (r) : C r ⊆ U := inter_subset_right
  have ce (r) (hr : r ∈ L) : (E r).card = if r ∈ P.T a then 5 else 6 := by
    have hf : C r = (P.R r).erase a := by
      ext i
      rw [show C r = _ from rfl,mem_inter,mem,mem_erase]
      obtain ⟨o1,o2,o3⟩ := out r hr
      refine ⟨fun h' => ⟨h'.2.2.1,h'.1⟩,fun h' => ⟨h'.2,?_,h'.1,?_,?_⟩⟩
      · exact fun e => o3 ((P.inc _ _).mp (e ▸ h'.2))
      · exact fun e => o2 ((P.inc _ _).mp (e ▸ h'.2))
      · exact fun e => o1 ((P.inc _ _).mp (e ▸ h'.2))
    unfold E
    rw [card_image_of_injOn (hp.mono (sub r)), hf]
    split
    · next h' => rw [card_erase_of_mem ((P.inc _ _).mpr h'),P.row]
    · next h' => rw [erase_eq_of_notMem (mt (P.inc _ _).mp h'),P.row]
  have he (r t) : E r ∩ E t = (C r ∩ C t).image p := by
    symm
    apply image_inter_of_injOn
    exact hp.mono (Set.union_subset (sub r) (sub t))
  have lin (r t) (hn : r ≠ t) : (E r ∩ E t).card ≤ 1 := by
    rw [he]
    apply card_image_le.trans
    refine (card_le_card ?_).trans (P.lin r t hn)
    exact inter_subset_inter inter_subset_left inter_subset_left
  have inj : Set.InjOn E (↑L : Set Row) := by
    intro r hr t _ e
    by_contra hn
    have := lin r t hn
    rw [← e,inter_self,ce r hr] at this
    split at this <;> omega
  have ss : S ⊆ L := sdiff_subset
  have sb : B ⊆ L := inter_subset_left
  have same (r) (hr : r ∈ L) (t) (ht : t ∉ L) (i j) (hi : i ∈ C r) (hj : j ∈ C r)
      (hti : i ∈ P.R t) (htj : j ∈ P.R t) : i = j := by
    exact card_le_one.mp (P.lin r t (by rintro rfl; contradiction)) _
      (mem_inter.mpr ⟨(mem_inter.mp hi).1,hti⟩) _ (mem_inter.mpr ⟨(mem_inter.mp hj).1,htj⟩)
  have ofx (k) : f k ∉ L := fun h' => (out _ h').1 (fx _)
  have ofy (k) : g k ∉ L := fun h' => (out _ h').2.1 (gy _)
  refine ⟨⟨M,v a,S.image E,B.image E,?_,mr,mc,twice,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · split at cm <;> tauto
  · rw [card_image_of_injOn (inj.mono ss)]
    split at cs <;> omega
  · rw [card_image_of_injOn (inj.mono ss)]
    split at cs
    · exact fun _ => cs
    · next h' => rw [ite_eq_right h'] at cm; omega
  · rw [card_image_of_injOn (inj.mono ss),card_image_of_injOn (inj.mono sb)]
    split at cs <;> tauto
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    rw [ce _ (ss hr),ite_eq_right (mem_sdiff.mp hr).2]
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    have ha := (mem_inter.mp hr).2
    refine ⟨by rw [ce _ (sb hr),ite_eq_left ha],?_⟩
    intro k hk
    obtain ⟨i,hi,e⟩ := mem_image.mp hk
    obtain ⟨hn,hU⟩ := mem_inter.mp hi
    have hab : a ≠ b := fun eq => (out r (sb hr)).2.2 (eq ▸ ha)
    exact ((mem i).mp hU).2.1 (card_le_one.mp (P.lin r (g (v a))
      (fun eq => ofy _ (eq ▸ sb hr))) _ (mem_inter.mpr ⟨hn,by rw [← (Prod.mk.inj e).2]; exact hv _ hU⟩)
      _ (mem_inter.mpr ⟨(P.inc _ _).mpr ha,(P.inc _ _).mpr (gv _ ya.symm xa.symm hab)⟩))
  · intro s hs
    rw [← image_union] at hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    have hr' := union_subset ss sb hr
    refine ⟨disjoint_left.mpr ?_,?_,?_⟩
    · intro z hz hz'
      exact (mem_sdiff.mp hz').2 (image_subset_image (sub _) hz)
    · intro c hc d hd e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      change u i = u j at e
      exact congrArg p (same r hr' _ (ofx (u i)) _ _ hi hj (hu _ (sub _ hi)) (by rw [e]; exact hu _ (sub _ hj)))
    · intro c hc d hd e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      change v i = v j at e
      exact congrArg p (same r hr' _ (ofy (v i)) _ _ hi hj (hv _ (sub _ hi)) (by rw [e]; exact hv _ (sub _ hj)))
  · intro s hs t ht hne
    rw [← image_union] at hs ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact lin i j (mt (congrArg E) hne)
  · intro s hs t ht hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    rw [disjoint_iff_inter_eq_empty,he]
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨k,hk,_⟩ := mem_image.mp hz
    obtain ⟨ki,kj⟩ := mem_inter.mp hk
    exact ((mem k).mp (sub _ ki)).2.1 (card_le_one.mp (P.lin i j (mt (congrArg E) hne)) _
      (mem_inter.mpr ⟨(mem_inter.mp ki).1,(mem_inter.mp kj).1⟩) _ (mem_inter.mpr
      ⟨(P.inc _ _).mpr (mem_inter.mp hi).2,(P.inc _ _).mpr (mem_inter.mp hj).2⟩))
#print axioms dualOf
end P33

end

section
-- Rename33

open Finset
namespace P33

def cellPerm (r c : Equiv.Perm F) := Equiv.prodCongr r c

def setPerm (r c : Equiv.Perm F) : Finset Cell ↪ Finset Cell :=
  ⟨map (cellPerm r c).toEmbedding, map_injective _⟩

def Dual.rename (D : Dual) (r c : Equiv.Perm F) : Dual where
  miss := D.miss.map (cellPerm r c).toEmbedding
  j := c D.j
  S := D.S.map (setPerm r c)
  B := D.B.map (setPerm r c)
  count := by simpa only [card_map] using D.count
  size := by simpa only [card_map] using D.size
  six := by simpa only [card_map] using D.six
  many := by simpa only [card_map] using D.many
  rows := by
    intro i
    obtain ⟨j,h⟩ := D.rows (r.symm i)
    exact ⟨c j, mem_map.mpr ⟨_,h,Prod.ext (r.apply_symm_apply i) rfl⟩⟩
  cols := by
    intro j
    obtain ⟨i,h⟩ := D.cols (c.symm j)
    exact ⟨r i, mem_map.mpr ⟨_,h,Prod.ext rfl (c.apply_symm_apply j)⟩⟩
  twice := by
    rw [card_map]
    intro h
    obtain ⟨i,j,hn,hi,hj⟩ := D.twice h
    exact ⟨r i,r j, r.injective.ne hn, mem_map.mpr ⟨_,hi,rfl⟩,mem_map.mpr ⟨_,hj,rfl⟩⟩
  full := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hs
    exact (card_map _).trans (D.full t ht)
  part := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hs
    refine ⟨(card_map _).trans (D.part t ht).1, ?_⟩
    intro x h
    obtain ⟨⟨u,v⟩,huv,h⟩ := mem_map.mp h
    have : v = D.j := c.injective (congrArg Prod.snd h)
    subst v
    exact (D.part t ht).2 u huv
  ok := by
    rw [← map_union]
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hs
    obtain ⟨hd,hx,hy⟩ := D.ok t ht
    refine ⟨(disjoint_map _).mpr hd, ?_, ?_⟩
    · intro x h y k e
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp k
      exact congrArg _ (hx hu hv (r.injective e))
    · intro x h y k e
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp k
      exact congrArg _ (hy hu hv (c.injective e))
  lin := by
    rw [← map_union]
    intro s hs t ht hn
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ht
    change ((u.map (cellPerm r c).toEmbedding) ∩ v.map (cellPerm r c).toEmbedding).card ≤ 1
    rw [← map_inter,card_map]
    exact D.lin u hu v hv (fun h => hn (h ▸ rfl))
  dis := by
    intro s hs t ht hn
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ht
    exact (disjoint_map _).mpr (D.dis u hu v hv (fun h => hn (h ▸ rfl)))

end P33

end

section
-- NormDual33

open Finset
namespace P33
private theorem labels (a b d : F) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ r : Equiv.Perm F, r a = 0 ∧ r b = 1 ∧ r d = 2 := by
  let u := Equiv.swap a (0:F)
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

private theorem normBy (D : Dual) (k : ℕ) (r c : Equiv.Perm F)
    (h : ∀ x y, (x,y) ∈ D.miss ↔ forbidden k (r x) (c y))
    (hj : k = 0 ∧ 14 ≤ D.S.card ∨ k = 1 ∧ c D.j = 1 ∨ k = 2 ∧ c D.j = 2) :
    ∃ k D', Normal k D' := by
  refine ⟨k, D.rename r c, ?_, ?_⟩
  · intro x y
    change (x,y) ∈ D.miss.map (cellPerm r c).toEmbedding ↔ _
    rw [mem_map_equiv]
    change (r.symm x,c.symm y) ∈ D.miss ↔ _
    rw [h, r.apply_symm_apply, c.apply_symm_apply]
  · simpa only [Dual.rename, card_map] using hj

private def graphF (f : F → F) : Finset Cell :=
  univ.map ⟨fun i => (i,f i), fun _ _ e => congrArg Prod.fst e⟩

private theorem graphCard (f : F → F) : (graphF f).card = 6 := by
  simp [graphF, F]

private theorem graphMem (f : F → F) (x y : F) : (x,y) ∈ graphF f ↔ f x = y := by
  rw [graphF, mem_map]
  change (∃ i ∈ univ, (i,f i) = (x,y)) ↔ _
  simp

private theorem graphSub (D : Dual) (f : F → F) (hf : ∀ i, (i, f i) ∈ D.miss) :
    graphF f ⊆ D.miss := by
  rintro ⟨i,j⟩ he
  obtain rfl := (graphMem f i j).mp he
  exact hf i

private theorem normSix (D : Dual) (h6 : D.miss.card = 6) : ∃ k D', Normal k D' := by
  choose f hf using D.rows
  have eq : graphF f = D.miss := eq_of_subset_of_card_le (graphSub D f hf) (by rw [h6,graphCard])
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := D.cols j
    rw [←eq,graphMem] at hi
    exact ⟨i,hi⟩
  let r := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  apply normBy D 0 r (Equiv.refl _) _ (Or.inl ⟨rfl,D.six h6⟩)
  intro x y
  rw [←eq,graphMem]
  exact Iff.rfl

private theorem doubleRow (D : Dual) (h7 : D.miss.card = 7) :
    ∃ x d c : F, d ≠ c ∧ d ≠ D.j ∧ (x,d) ∈ D.miss ∧ (x,c) ∈ D.miss := by
  have hlt : (univ : Finset F).card < D.miss.card := by rw [h7]; decide
  obtain ⟨⟨x,d⟩,hd,⟨x',c⟩,hc,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := Prod.fst) (fun _ _ => mem_univ _)
  change x = x' at he
  subst x'
  have hdc : d ≠ c := fun e => hn (by rw [e])
  by_cases hj : d = D.j
  · exact ⟨x,c,d,hdc.symm, hj ▸ hdc.symm,hc,hd⟩
  · exact ⟨x,d,c,hdc,hj,hd,hc⟩

private theorem extraEdge (D : Dual) (h7 : D.miss.card = 7) :
    ∃ x c : F, ∃ f : F → F, f x ≠ c ∧ f x ≠ D.j ∧
      ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = c) := by
  obtain ⟨x,d,c,hdc,hdj,hd,hc⟩ := doubleRow D h7
  choose g hg using D.rows
  let f : F → F := fun i => if i = x then d else g i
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

private theorem normOne (D : Dual) (x : F) (f : F → F) (hn : f x ≠ D.j)
    (hm : ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = D.j))
    (h7 : D.miss.card = 7) : ∃ k D', Normal k D' := by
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
  let p : Equiv.Perm F := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  obtain ⟨d,hd,hd'⟩ : ∃ d : F, p x ≠ d ∧ D.j ≠ d := by
    exact (by decide : ∀ a b : F, ∃ d : F, a ≠ d ∧ b ≠ d) (p x) D.j
  obtain ⟨c,hc,hj,-⟩ := labels (p x) D.j d hn hd hd'
  let r := p.trans c
  have hx : r x = 0 := hc
  apply normBy D 1 r c _ (Or.inr (Or.inl ⟨rfl,hj⟩))
  intro i y
  rw [hm]
  change p i = y ∨ (i = x ∧ y = D.j) ↔ r i = c y ∨ (r i = 0 ∧ c y = 1)
  have e : r i = c y ↔ p i = y := c.injective.eq_iff
  rw [e,←hx,←hj,r.injective.eq_iff,c.injective.eq_iff]

private theorem star (a b : F) :
    forbidden 2 a (Equiv.swap (1:F) 2 b) ↔
      (if a = 0 then 1 else a) = b ∨ (a = 2 ∧ b = 0) := by
  unfold forbidden
  decide +revert

private theorem normTwo (D : Dual) (x a : F) (f : F → F) (hn : f x ≠ D.j)
    (ha : a ≠ D.j) (hm : ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = a))
    (h7 : D.miss.card = 7) : ∃ k D', Normal k D' := by
  obtain ⟨z,w,hzw,hz,hw⟩ := D.twice h7
  have ez := ((hm z _).mp hz).resolve_right (fun h => ha h.2.symm)
  have ew := ((hm w _).mp hw).resolve_right (fun h => ha h.2.symm)
  have hzx : z ≠ x := fun e => hn (e ▸ ez)
  have hwx : w ≠ x := fun e => hn (e ▸ ew)
  let g : F → F := fun i => if i = z then a else f i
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
  let p : Equiv.Perm F := Equiv.ofBijective g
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
  let c := q.trans (Equiv.swap 1 2)
  have cj : c D.j = 2 := by
    change Equiv.swap 1 2 (q D.j) = 2
    rw [qj,Equiv.swap_apply_left]
  apply normBy D 2 r c _ (Or.inr (Or.inr ⟨rfl,cj⟩))
  intro i y
  change _ ↔ forbidden 2 (r i) (Equiv.swap 1 2 (q y))
  rw [hm,star (r i) (q y),←qf,←rx,←qa,r.injective.eq_iff,q.injective.eq_iff,q.injective.eq_iff]

theorem normDual (D : Dual) : ∃ k D', Normal k D' := by
  rcases D.count with h6 | h7
  · exact normSix D h6
  obtain ⟨x,a,f,_,hn,hm⟩ := extraEdge D h7
  by_cases ha : a = D.j
  · subst a; exact normOne D x f hn hm h7
  exact normTwo D x a f hn ha hm h7

end P33
#print axioms P33.normDual

end

section
-- DualBits33

open Finset
namespace P33
def cells (b : ℕ) : Finset Cell := univ.filter (fun x => b.testBit (6*x.1.val+x.2.val))
def fcnt (k : ℕ) : ℕ := if k = 0 then 265 else if k = 1 then 212 else 214
def fbits (k i : ℕ) : ℕ :=
  (if k = 0 then 108085377692584362471936811700635650127031316890906416059180032310606161032959836498237950359265994206340918680950298568781030693145864601591423064116089564203953778972526251356716710348180738357063004975622531444777805222622363252243280383851992849259195175313608883194540767237662345539246334876988646487554364864592810491423165285597687009179302816800045009829937742484161936908918373587007905141890955435779995311697904658794074028989919218942505514017916741481643124454566393785768952617305551589642890883790916920789073494033103342873657817784746878698005407100370327590594623734213138806571122011280869221093229959502868922640918523773022147272817232367857771703031855283730286384982947965759028983277600061595680551904172646003858052217279094845947538399815490949074369847909383484981893081172909317946523662106246534616274126594374189474411799652095538921933114896287134860179170241497325601611126122989571663546636243573488006186433056042597254389755727491893789370120369014676615988896794653748137188398892642899862977416089204816357723763539811429397911350095555161732059518609876403926863464520690519028334146713562728019254649125158683741259585187359435863771417323987504229775877398474351725832291603789366843678949556226416854299062213514319242583144803228497179681496667666810359462813950022395569945367464704171382658603889964220389680333339049254175519430170772047641108772547567327903471497504234449409046105368535997687727274164467232340965735797593797569711840854523452934234744904163215753104324017069298618390316528874843522040881549591856180235397306719384693918634689422166285727618136767378677859627861310617775488999085722546680169042718031066970614026844016200487484198110632571951153983356510747579428993766822742485973296671656258187179124808534945124842111317631803035553916385974697748927280098282122889256477700547348575053743583895740271023875444242705558466816527359559166330741071130576285994964632488603451200059705388181170475573589478509554624225008473358939215785742229219498244635396706440472165670366686620195874487189590725671606121061708086352803593665639452437570652312457429889587912621034819646202821461100128347498113808702030645548911168589844083875182896466644705029705398208206378208081021431559478324233544620983574208698169349741812597908313811336689161304069575815270774576263553600048816376129257793794219186238246640508126938629889638354782919869011030197193919243550149712079651084002247595173628828718178006282840404888293349840840917979871578879978276052724347712231011872695680306452550894140598890378123058866530050378536035367126651178588588040975553343099438905172857083599542324067663021803374179595509097496662854416199339540772744317035245288806654643107040028630956205310145646331702301543904805377085638355131428427406363245679732509455110999306641246879215797696252413101251314478406372396096216399938 else if k = 1 then 4661602281261939873231258120168714212173807828538222075587554990927703102796837156526575246478894070770634994987432293095139948385054890786751898058475365655573172954238722198583264767081027595043968842182045084279742762800731086138010137028510598026947026606778168602261084988714534870530482491220628949837202944095217602995992354499581966490566335587999896416696723248741520958218373421423389108340375162556166102603376902812265085558278326164897354897471175031813068293217562578954355913554564685342964767953600106071772606563594181436584603631314682850783804433504444740140692765619947762963915134001831814720632620647184662212985084885202018696366524861231815209666525670213093238380187937157056419109663936455536907723373452838848154106527652810079302795730293672037374628403393856430298457785347569551877403993589143771719491172772204719310891957085889785842360075587210427932898082122331870224480148807963502062787843555344265193552704451556042162860897050987809046288465155399215970914667002994365124196940881343193305282599524320167906744171163425742114879918877776436787945615802922738439938698257008440287557956906984750075216609831852476168719426553398817085030570290913130953923184250486520441932685036553958989094281547166337734813345176583301877210449270171693457058656886321390551834025154177433934699476965003150383391610534186218730002402726960129483580698424753040294093926416441943060232272864255002742160331596431087606170891047403483677202692471697474167060588923870798844169486240186346716116761724691986571910905178239652594632951701693426093325346419673120899647694450508923259929130086299372888966311115325065967376594258299474858635931074389014561109580236931789275974898466932550815813228992411349851641703294640576506609977174459769022896767717154855434536609742815510850752299088844235144747039617104314917095715293033759788520143009117633563420873091912799432433240373542937249984817652264097007067717101135924523169497852248053284309934576218500487234781094260162136925278963933015309724870591962223778528550167532695518263356353747749032758907405438308027258898722399537267733264348397212065200615447916445969324224301370284493277242027153281717524654691910984058643928530989385762916598637103595823237829811395513494761784836404109109154654876067325689909485636 else 22013794369500061631700423178982764798547683166417546379370300009716945810170831045206340475300429627921936163819913685136023218941953590914412390272372597112797502877003771296131739620164964536834958812647830144722033192146899013625774067891375843554975723614142232324782090100362263560912320025589077789991037829294074643279873207843355344945979369628253987962193582944942881595293835164360730758081812174860810568451093878301743885926280988607851261373821346884727050388466568792178145577818406412629071848533177107759421862430801739092108099581414196473569823290959639607605231736423920958386242616938940747001160058274868562283528023984465324658256904001073130541981271233197721323971369482980041551270057457806694827816475875734812656081275875855734661970215659111045960790100125021618058639080886654724023939181619291682310256330513291631235892707396174878805917400974574921148318277991249895506847510031068977679556716793994361986917583868387826172068636156431315135876304088948233763057699296574555073239101895339083770629436220817770263431664111033764594442122468225270703598911863076875752671906912059482989978291829239923828736295020195620771788628027368030193839974785021361506869865692953368534331518533011214085241636845602910133667632538979641527435531889989262419940471802733113743459426740312238938307160672370545437736199085452311012453423765790216824813271156514875791810346876850969752148338852740590697316545469356349100553749045647948546732731335708854081045240958647123865733268194148893628507364441135311322245673619916154236754117883187827753884936277124749604710903630738337163456612455151534801422106118289348730668149620720014249905330682581628942673536574120624591312055109547131435660220490088384327325955654500796904428372739638858968145694781686886603429234319142653235141254703441657120332270860635769764317357082809424874397979130762305267520398020418419314110498413403214236116207692174081748290329411755755686693293133529119830558667582450567877403656686785534085997273987966961969442539940220469127412433438893679533260646895579814445406698516919013983714385876961858646200625952458137607131974558188705215702705277510775717306497727439817707017336208649874438656611640989887745761346458972564353304078287099342818136888215309887732177429889120168244849047555366385064142734114945) / 2^(36*i) % 68719476736
def pcnt (k : ℕ) : ℕ := if k = 0 then 0 else if k = 1 then 309 else 298
def pbits (k i : ℕ) : ℕ :=
  (if k = 0 then 0 else if k = 1 then 71109785411239811323830588766217790325795169077682871185016934781941385598919995164310167697371140411307818378635712278608164831951447355847224675952249734672015357664968561981052893724624185849879608944553922810091422286196552163430131620416235307505108644085671023013983000373762909181189906061514903622057554448530289295025649662686519758172171357165106498487959493273162006985694909999868537489315808904611361297336984729384302900114048343971873675513073600565189219317151893941174529049169325481310511554754917737740231959428059813543527760325161335005456365289767600318034057612486835181090139123529351895663133889161488906258015102734764191963114922402719369405622821509899137729656890046960465943953191256300989843314425310365903757750895011573816888246428162873162187224540584078579611626059590027788402811292959960502404522536348824691402418626994706889865992747052007622019447099251142979601886528614323795034017551315615210639007939539832691479151640635981744338176000951184886005544506401083159530128174371403279364539020217673746361442800806515431974741023863901578556812642116131850666657679558682995640520940773509614178060085619987135275041909241996241008764053417410553759984175151387845514241007814719850398867994301986504733513768449523081934787306235550314582822067255328027690774103460506389760101568820321169703967228744015821053044567155395550963929789608266212673563237534251527383970571929912695033435156182128059013873614067187341292818270275227028449751271840154678359508331758407957436214884836629538275626384816157232158711283931736199366067040858188671443845744607424236447538131511307613758938365435572932050050177883548583510183001628931840075995139386961687952954526785087712359330540303216382810870815008328384831165984702129545457610055754491933043546219599815547224643634569545337408538399044009217463877142000828749416893486746121147763787720880692946351827691980350061722889637017355942922437375953979817554901121955855762657992283524888471617994128074727714586855982293445887431341479975703077721257575069638192259813867063325438693782999973917494567147260162813076914999772870929892061298514276867001377704113161039888407045646761366555380457428095186740705983589484550502696908023800069931675184805746597346357920508712145819449023343626784470699263094961030601886648232679184667145669143152892158732338742087362462160601711456102739165888388132665482412999109142212737284655508240269876572827747880013066900042481314757776589490876272615579661041617485597678812562490431062996421173364796136678182709053725507506673584685742808954494818233332968626671501309477552929305418492688186399043008471842617973540740882999263773209808857420011426453001662130005687395859318980506041655237491673161315571179292675118472003794363012430267286122761394582322004846894166771987966516667724575180391843997117205527759711645694222133720521695881621812454733949674470398684588057701912514005360830250528345241827388775609417046506133171055891891675711363212329197307504823497672097501383353603004805756381401182897596188580358931706256106655143282567286826598365946922060894047918868480260158359787046071580748350808592634417101779532342177509489649091445461404372156325389373132147444966653151158549005258474570879086633583176792970274064483272384783868373644175553998793783778250782608109706440339493481329095789805632 else 453931934431671914948247669433590088050329069312336858395707351755158235099125085983759948525316101581741918137990825405238974724984815663430038711805073445608509586201854008248633969717548499606693189375631962575781049806623378046300020935652792909241765319966104155001246012768055128152568158829741156506895878606088578999862054978525019960016961917540252712237991453136048863564037354408710649506635006672741832508767188278345283636491672091005603066038488094089536142167888858687879747119294978910646759445001439248903847117673063165048454562582291166991182648840100855729107458054083833382935187637764415549355259480907695077024425493130086264197571312399649176359725854367949456973220808412925905417084656716389800635699895263106384824516119127918022155573743911967774060126995105122871359083798379060130971668915495935120114198827069450489356531676462982552210972934341002865627050373033968616392523748685562206593070527019005709528541035832625832400449179755859842887046385849859109805005474803859247956605739386621416587702744956923161562428134846425223072856502722166870236829991792655162774490034770923959612451609446128004973877568064076916789567411035239919945158076805454357625290340184604038479413299645296169158289250695426812430805970360178657845900064897278337783686413728189761410602778824981541192321676406201213451958047433527618702020441625638835424897669673381170836589092252469581179095901051892603151582999734719484832501720710492305974306353615111312480670904912249173306452007840492526265689286207867164909733698295021293959957675580384856103247726283398996050994925620894798341477727322620879481423320941261171199889390282764086035745107330507898903427779247907282615925589194649489798203899536185045264628035853719424789614040673738180408364137261862505095228611319714997815105057963630255726922789817463021974960660723132374407499725232016899685319489014466225158560916107339150401934486843895567709525358846401810055706262921812285188251054943192109307039731574282025844081048504544234939836209573769918597714817261866276965373362127165729358619528408282057729122245950542113403970319503616428286587435633117210340422394170314052463592684342167934419170287296804001923338857392515858318465317363959995196717843473478511968138480462573012737553931925868788330586867504138201395279365849683984244385522682310356651689055454366001732270474483836049228692797029896113900686046234159075294073708781106523406136010749215606183678202128791868564976133440167064178053019626288938597305038961685996762735277955647042114148545724120279923271810532835041123910993857761541686305936549869346455408190349436329614047346351465548934680202374092576565750939999087362774431182712995629982264640950303451701893428623531918960284946439709395823473715527871398315013498284781426422416238944828368527087127244666304475786122959396854622971146991735869694274460096500491670729578789524798524591018369221912037482976235764516347733285456616586339507576227610374740023592785747855629509109551902004274230158803465236708579490924062430231074560123341179286831361650687610501272799950627017417015701184795523412312382134775817941651303750152747160608358461810752457360590720059205913505651791893056144439945324872819802241) / 2^(36*i) % 68719476736
end P33

end

section
-- Seek33

open Finset
namespace P33
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def fidx (k b : ℕ) : ℕ :=
  if k = 0 then (let u := (1074610940860879791646327000717310067348958892692126108109164496214673887357226341731331783295357610042213410075300886956236882965253984895173022137997405243570134709490639854377598718958066202745741541488484670376750552854935634456255488229308967843183906720828443541048699473241963528298945932294627509586279209213527934244124990458854363761829125836983399500880200537322469794641144436787617279190288386658558977237876336867658481271611946280930894044888639757598551269451042475237501564796295744182541261075270093253755015081606101135082405548724574617138759116344930297136034361416595697562777798317331252895747740193748019416768316592432984962698106514740339348608117978142452550995676278058150194288640980406916862479570498871908478058675930028818827350374729935013688470514240003930396833212941103416735281431948676074796591177910889553741903292180270117527363634891168153600 / 2^(9*(b%331))) % 512; (2852738655592062451293044683546206761595728409638445480483230074285534163010426060199549459566963651759336350797262997428430308074893549302875080252381207251052933747264440884586168806330684446774053641251257820600906996758491499391472321729460066555634110397912622986719519764856422644422979180483803378171315072851655575180776488079975747860465173481769001114145216259406015505817049950226576516032773700744997414557254194368612006360856217226886829784921894503245028842275330996063046394577276906804759969597848620697307440338637961517993264996960255440974844449059152361953159929307952002200475240913304004623324485749814083208869069247768182161161599010277681555822246549332066384490409424849076401164669395223299872642883341457417629990124174479703685139260731730109200794656940085169691519821429156840272770841353263811910350661137260699991712433178771712365404925494129864912860217143224492119481403834507 / 2^(9*((b+u)%337))) % 512) else if k = 1 then (let u := (358203646709584525980053260996156342402443933316821533873109922347880185432060624650038608561773977538761391354754561730411723867622812777388527375142951659285468362802349183665948607018060174060433186354533551002668053700419591244310495779040861266387254480076961862322031065893654006808147466600771807006928895539188442045160465464309077901116746865009222878193770516926026263542359004176943654780682978604654165000687401155048000675396968009760519634940323343369903230322428802567438482934203201938152741350131409462511357614905880356437677797876406319457233705929707233936583969007950856971613556328831846146075188295101027637100842654372706348033307311337204434457320976693206758964486733223275107978564624498142470599137534753122753093287249935048469332625844042077611851182462687190002841307728497549108323436909926991206618674560841413931306204498554345469241708032057933824 / 2^(9*(b%331))) % 512; (1762461911860398507476012165736002401644683521374238213469409970113525723859488430843840504347284653980146028025878557429559192161754149504519102946628545461423285762796361089930567153454286196778413952157105581126966415871096623177150591385622905624601873411083830362413592177836644042140329108066989463203259247790302253066430895685177161992753558338275562316800213291185611001909764655574568962436725771605061994732496806682329820648918446051644931391819897153145914656453954201532802647899347577393237151655553881999645587977807673479517821123576234613848321972036424128694863896708134128057357164968518159863462654177381048796127957990363686549146399718371764006044315359118855484997771841467009929400302695826208126647927709286374222558070327347807532669935548149462844983269861832665557932395550582466018797763244019233404277179696818798712719221997155048105550806456044045295642338915809493173146285506646 / 2^(9*((b+u)%337))) % 512) else (let u := (97691903759298273710320858020740335844544790761992403095812606989286146531747574956993263201183941520625756977531416291618630857533818290951000493630979142399878733260536015931469091809906012603382689560412272498701400077084211384643696898906857040996987789243192186859585293767409994321637992310727378259607522083645012488610492189502780946214253901469665384157719344993509209615437421001444937557731590608161810324247347204055382256257304249934008629663020049315396078101728642985821308400351105069189115054568173254616267993262051796188304754990112351690169512005910786632070509728775312283910093841440350875801301268169428506577245341790031329245173172941271174815394797744590026144703037109596731040221715914587080175248628283144568153740064192332551702719735740501550503483492141402121620774133347451004998441073597715748874266155910163551143494523488984505959066698579443712 / 2^(9*(b%331))) % 512; (619201461984118304036257011995612065778199083620736165106758269454850700110702693427504773092774742243170402231951489688226617785971085206513234748505497818391553244313259937084015181649963816938364631469079285183054690227525871190342811232835562896346911187558842409426843255915669562742426951276031065012542792959037305292722102864368094393010697558144984028102024318771779595980611388249448925137219330217764407659272829785355880577298677184791540266233481939030754055588405301419196662453106224501939219822529829116298151660438681505077656427431426357625799839427329257368317241051769530893454747760237573975194823333001062113717320977013518719984157855684498770529012703838965810628147571674053565338398233665425072868908347610728118419294646571312187417473377394312510345368752510577986125484781911100359680150796455752143653606085311189825597631966849092003081452913451531062471012896371655032885472657522 / 2^(9*((b+u)%337))) % 512)
private def pidx (k b : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then (let u := (2237778830314923437659676825710411077489358562936483821983847285633694596694176428615371472424711902915670637953139626391782531041362671189438351182419782612258335435162842529052317412792500591158707380994980343311710872343767359085798447110227897398573322344580924573820715135468175792290721725699368568851884544128537708127525280016278641399790745256036964610156080057944028346933547543059055765651726740296526118339856321604415092407849043423309332022697125336245487252485145380302678621696950543780564304769507735234484546719481724096022548594511267096088061770532013688358215387777436242742080023846224115925484728354910506581946497361813391477264286954350395116554216294615197139420701312080568543624530608313190110775823833524513840744418444028144803184336601955065893632097852585263531109224723993788568922386166813550506171397915020069079195233692774565973935937085509850265792807424 / 2^(9*(b%331))) % 512; (2139102815575769892563557297361465371184132474937267490619930089263137034584442321646478292485494027552466511623925804589486293439146181291074519708195034733986314452142670336624740911429172347137409383242318693287263293580152884746085656379784663405462601516412559630312847236055069370191015173771676566162875057305433378062470954939975881227024375917357172021110108387365322862991294141956589978030307928978976223939448530287522524772511472150702844698548523795236970325939479015144638495936040155180472151712693891097176731653904443381384331301809422126417817259933756700867305874645628060095411318430118196981491643371683617812813210261369102560248987252648442826253573326714230099744753143408866626210453388216274911964859629888418401423153997327232472230755461444835092415811792240612277623298488583599113652464000131858706073471777704642723792682238411134139827460666765592596684598130543130937939063566051585 / 2^(9*((b+u)%338))) % 512) else (let u := (12603170483308099623253960210875488453855822392037649267037878375106014850911038438155237616463371404385129670132661876724641109698912933729280603245509501868153912256018400537514081199943055110515581311880955336996628108809844484053945806371270927457112679365793711450506768864731351427194203207447897800401486093221484107407339586320359378476968917608067211088805137746464807858162278445315260799136097792324505193063804968567938386605753165905454903316209531939914020845753392734434779950341256084748184619828933487220080622667748790723349474006343284184097183030417292519008002237134532612074920960863966363139460734073827413442592307047982105316345890033583490166714134859269484439854342391268089729331623787077641470453935968276511437299791542087083972919863638881827580450109191167997385821218917271882527123742821534059874682820072326340961062277564122433338785438857656385321742939193344 / 2^(9*(b%331))) % 512; (10416396290449749110591783644888908738942321533013079687211270798708013598177410562976066942900850494228432498463219766694180736130321931725300961388712116507570902580144100538129958605651230264120699696717502616274865648357263934844331979627029611897550889427399989587312976737376087661833643699545727497477459861665363865910610242650065641420986304101586794525951449519647428885721722533568741390010171684363471678117124796616775109587626649249008143141975352404121352252259471100868996159132709957182209614574815669402603006385785669602099429978210360214529600444314134743339695986632588570215713057942994941554693394493151841951949364808185359692707352691823408195037241705541634842454772040984946295416661250251442468208379312322124325933692473858379797261484117488549605003801664730301386014225917909177043382844347964876165613400379399349234949602702776333030843460005071646082939745880859873071623307264 / 2^(9*((b+u)%337))) % 512)
private def clearCell (k : ℕ) (x y : F) : Bool :=
  if k = 0 then x != y else if k = 1 then !(x == y || (x == 0 && y == 1)) else
  !((x < 2 && y == 2) || (x == 2 && y < 2) || (3 ≤ x && x == y))

private theorem clear_iff (k : ℕ) (x y : F) : clearCell k x y = true ↔ ¬forbidden k x y := by
  unfold clearCell forbidden
  split_ifs <;> simp <;> grind

private def seek (k : ℕ) (accept : ℕ → Bool) : List F → List F → ℕ → Bool
  | [], _, b => accept b
  | y :: ys, xs, b => xs.all fun x => !clearCell k x y ||
    seek k accept ys (xs.filter (· != x)) (b ||| 2^(6*x.val+y.val))

private def ftest (k b : ℕ) : Bool := fidx k b < fcnt k && fbits k (fidx k b) == b
private def ptest (k b : ℕ) : Bool := pidx k b < pcnt k && pbits k (pidx k b) == b
private def axs := List.finRange 6
private def pys (k : ℕ) := axs.filter fun j => j.val != k
private theorem fchecked (k : ℕ) (hk : k ≤ 2) : seek k (ftest k) axs axs 0 = true := by
  interval_cases k <;> decide +kernel
private theorem pchecked (k : ℕ) (hk : k = 1 ∨ k = 2) : seek k (ptest k) (pys k) axs 0 = true := by
  rcases hk with rfl | rfl <;> decide +kernel
private theorem cells_add (b : ℕ) (x y : F) :
    cells (b ||| 2^(6*x.val+y.val)) = insert (x,y) (cells b) := by
  ext ⟨u,v⟩
  have e : ∀ a c d f : F, (6*a.val+c.val = 6*d.val+f.val) ↔ (a,c) = (d,f) := by decide +kernel
  simp only [cells, mem_filter, Nat.testBit_or, Nat.testBit_two_pow, mem_univ, true_and, mem_insert, Bool.or_eq_true, decide_eq_true_eq, e]
  tauto

private theorem runSeek (k : ℕ) (accept : ℕ → Bool) (ys xs : List F) (b : ℕ)
    (h : seek k accept ys xs b = true) (s : Finset Cell)
    (h1 : ∀ a ∈ s, ¬forbidden k a.1 a.2)
    (h2 : Set.InjOn Prod.fst (↑s : Set Cell)) (h3 : Set.InjOn Prod.snd (↑s : Set Cell))
    (h4 : ∀ a ∈ s, a.1 ∈ xs ∧ a.2 ∈ ys) (h5 : s.card = ys.length) :
    ∃ c : ℕ, accept c = true ∧ cells c = s ∪ cells b := by
  induction ys generalizing xs b s with
  | nil =>
    simp at h5
    exact ⟨b, h, by simp [h5]⟩
  | cons y ys ih =>
    have ht : s.image Prod.snd = (y::ys).toFinset := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
      · intro a ha; exact List.mem_toFinset.mpr (h4 a ha).2
      · rw [card_image_of_injOn h3, h5]; exact List.toFinset_card_le _
    obtain ⟨⟨x,z⟩,hx,hz⟩ := mem_image.mp (show y ∈ s.image Prod.snd from ht.symm ▸ by simp)
    change z = y at hz; subst z
    rw [seek, List.all_eq_true] at h
    have hh := h x (h4 _ hx).1
    rw [(clear_iff _ _ _).mpr (h1 _ hx)] at hh
    simp only [Bool.not_true, Bool.false_or] at hh
    have hx' : ∀ a ∈ s.erase (x,y), a.1 ∈ xs.filter (· != x) ∧ a.2 ∈ ys := by
      intro a ha
      obtain ⟨ne, hs⟩ := mem_erase.mp ha
      obtain ⟨hl, hr⟩ := h4 a hs
      exact ⟨List.mem_filter.mpr ⟨hl, by simpa using (show a.1 ≠ x from fun e => ne (h2 hs hx e))⟩,
        (List.mem_cons.mp hr).resolve_left fun e => ne (h3 hs hx e)⟩
    obtain ⟨c, hc, he⟩ := ih _ _ hh (s.erase (x,y))
      (fun a ha => h1 a (mem_of_mem_erase ha))
      (h2.mono (by exact_mod_cast erase_subset _ _))
      (h3.mono (by exact_mod_cast erase_subset _ _)) hx'
      (by rw [card_erase_of_mem hx, h5]; simp)
    refine ⟨c, hc, ?_⟩
    rw [he, cells_add]
    ext a
    by_cases ha : a = (x,y)
    · simp [ha, hx]
    · simp [ha]

theorem fullIndex (D : Dual) (k : ℕ) (h : Normal k D) (s : Finset Cell) (hs : s ∈ D.S) :
    ∃ i : ℕ, i < fcnt k ∧ cells (fbits k i) = s := by
  obtain ⟨hd, hl, hr⟩ := D.ok s (mem_union_left _ hs)
  have hk : k ≤ 2 := by rcases h.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  obtain ⟨b, hb, he⟩ := runSeek _ _ _ _ _ (fchecked k hk) s
    (fun a ha hf => disjoint_left.mp hd ha ((h.1 a.1 a.2).mpr hf)) hl hr
    (by simp [axs]) (by rw [D.full s hs]; rfl)
  simp only [ftest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact ⟨fidx k b, hb.1, by rw [hb.2, he]; simp [cells]⟩

theorem partIndex (D : Dual) (k : ℕ) (h : Normal k D) (hn : k ≠ 0)
    (s : Finset Cell) (hs : s ∈ D.B) : ∃ i : ℕ, i < pcnt k ∧ cells (pbits k i) = s := by
  obtain ⟨hd, hl, hr⟩ := D.ok s (mem_union_right _ hs)
  have hk : k = 1 ∨ k = 2 := by rcases h.2 with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> omega
  have hj : D.j.val = k := by rcases h.2 with ⟨e,_⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩; contradiction; all_goals rw [e]; rfl
  obtain ⟨b, hb, he⟩ := runSeek _ _ _ _ _ (pchecked k hk) s
    (fun a ha hf => disjoint_left.mp hd ha ((h.1 a.1 a.2).mpr hf)) hl hr
    (by
      rintro ⟨x,y⟩ ha
      have : y ≠ D.j := fun e => (D.part s hs).2 x (e ▸ ha)
      simpa [axs, pys, ← hj, Fin.ext_iff] using (show y.val ≠ D.j.val from fun e => this (Fin.ext e)))
    (by rw [(D.part s hs).1]; rcases hk with rfl | rfl <;> rfl)
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact ⟨pidx k b, hb.1, by rw [hb.2, he]; simp [cells]⟩

end P33
end

section
-- DualMasks33

open Finset
namespace P33
abbrev fn := fcnt
abbrev pn := pcnt

/- Intersection tables: the j-th bit of each row is the result for column j.
   Verified in parallel across columns by scanning the 36 possible cells. -/
def ff (k i : ℕ) : ℕ := (bif k == 0 then (bif Nat.ble i 131 then (bif Nat.ble i 65 then (bif Nat.ble i 32 then ((26948278679751096775157849628558476715727147216106174200049973569325170465767079973142146825147209630077347836048302535926119993232321128815519659565352221899187572102155658366938100414216372377260033963338734082494097903671882898448148771151170739882675150602634415900860916483182040629254995379062041790295297934641086054597742277384842968961834301980986647979584301573006476896064617656039349454309642798043961992890848487223009831332971889716362439723410049232407578398755981569765228230819446611282008670583962792826452368837776580237812175019800556370144066914291591830202323774644175076466404834888361356365706351268911751369353396313536331946324332443279499169788189304018661306949053808236270188755802195874466077487725738831613122877618979435997168452146154618097435405669843088655133481957874254304558127997510420206762914460600839802311057113233056715239441036199537608954767506664418326067419175900918326124825078078483654813749256967342736047641314005565772316181457868130090261590828811742168620483238167162235527206905035641763945024347799326212297923112486310133232152518700693474465807432075192265379540656319692016742626358950974713207976476792620997756104579890108169517594949170334456118775056927138809123106799592508491065326321370856088340632275101132365348411701803370397197838761389849848608087308003517745963100535657856898986895325797408945559700245898036481316794047053037527637030834219374649763085278338134011453379151625638805820798326758933317946349665538693914428604392024792558973561527808140633349808592897752255233583536694436334642280555230379760436074604650992891435881824178899268420971954806873031882967672155527077935279187802120127423581667055612986592988617544831451544017773019825280474825723266540259230719549052244307920239277761274822320339953270546746501222280602870636246937456533555984420734137321779934674974528186865789123359219576514588155033562254842787817293714784701829701762233465405488036950592764615653204410691656219052448213020971234169960781059473215417409818982332665024522710810195856621645885865468880963258521441573992042668662222307861933598600878991474380619130331003704073552630839627660003448325866289872148615535832916476480510867020468879888153293710616702260733916493034966961006916727751491183503629740584007956280227720012574723090037373285712562079629086301898998477754154029407342411095007626532385112284220693916904181374882517740012476936392870896565598495253018151873341273760221002300872790720876368264953882258193762886189903226523041956585999733482322385230915936718623007346184050013753592569070209934121275537199585627389253941879205265261401571328 >>> ((i-0)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231) else ((32143427024186178919581022889961937629141349247914573464062641896769542610204863680085993316925327260290689220179485077473691813205846270846477514509831551252947722262520855515269703449373580894828527796893248678418736420445621356841638055025921894303968392379690841255437462840520730761237055752725087260196707886448635953342244663013067323069266236399337121682777994267370373327222523708462753348521214218500415679958313512966767784581426912885063123228441017830918382647574549323805280924344809573587078483060725919037138101959861571969548839677905445436367639742276092139691770701886395334026744570534729770535171731680383959246539345883009404116044085059491387315954901910261454979014905503535018848213933831682382222248248090936922522341289112354927054599167594419550742601426049610284583634452749850521096940181837426616902532913960260659615110397928145802616089485354518074386658246615138163580268520873108241120370793570950892516785701078984335553698127080867106357268015562651048857008272639166440225055637823379173959573716159719923311299131984668985472209639320979223207371145694442716080686353423769319031988300226143240166325579638407423178904089229596178109458354591247672903258576604533441439052865066969079299207776284616872275844643154486904590874781998539702789423094734904267122653592573929828030801599767766352873511802123813983134831808627144709370790073947115010935359504500105967650555893205620092380950340194827863320365902774426944444842832717508644956626011809707040057593407667647334093460532717735743145227711729716449138381471471363036643911824420586628371780298052809850494024073924443083512864621983628618165235939175513154527176579610121283885651354272643629367127497039163676737733612488632629377109774070921133486887468986603274188820051954323274328778868881545020877674424773494044081951149601830973769440264320170764175810965616260051999155461683394711453218593046885877615974751655112547270336909915665116977910748172440989596893684522033710187016455657885431445644659012167963829256818340342392065567140926667211074335325803822148340508104976577718693028797625231145671058543087875386699766744250847596255289075780654764640635665789393415180685595903888941809438878054517302613297794103206214529289733796171514502583744320304520588458153608551566799547510531200004562422951816533609621265300914159050194016152469712250759266679532978185343701568849820982622880468823492441778644560849921801589707662829023689262186899691459547059481947568365644216089075813459596117091124582804090309189136070823783530776851479218636994741645845128376078715515643972750329797943401418110150364797269056768202889 >>> ((i-33)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231)) else (bif Nat.ble i 98 then ((14572334334329434460290268826510497104256704300386516364853051007191775195985165961799285803839559380343108675027251909392328069236264594587021528637768791798182329787066412795346360059847504110697740121994157150329475781833850593790531389482676011994105016803607732023994474514090160885455689215313674029316304272589582056534485263774097855897802145611614390793575055716915720022352688304635928089706337342913875849806343413456087977569652645967056314580011122963419146203703639213181416911795216618819080643236574732431954062846279623674569112100611523594042825628664301210085143686128259739596920223479588137737629644737165738064757037872912184006816140962100226745078464729648035082369152816783516330254220256911117614080817708454530089091456076638655768296092912410085211969997700449655640767839222935393024606128058688310830475299366678388279603402857365022810173416417644467580418075284982833977810171975739570693389435785544235705288969941130573146781708665834236198586546208141861115535214513310648884939616787719439297348236374348168841519784105172300412999996793224691254651797531351438896844767861303054778389106622717339333662791474118886607619765623256999498890838294792374024595360145389472374831488053912178054748799637482009251673661771378847008132351109490554554531296868630340258152031512155134940320992293609213617918191769759124149389703511727318802772623530955709606672852806454238397412436068655942473577394764715457353429037192188558264151097807321837188821517366567349876152414987518769143916542060190060410063945388026352820599210281074170052481265478858183851154306330993946037787149275985853637278898032468731474144154682947479531191063471444152636513672247795762168001960766728132292111507494352776530969153149303695861748163822448997636956730117429640935689703767404666383598062226242886985043813753194990890739482897398442762714405523581663296937120184803732334789462883241036464963709953489996876611801761182060711941679251877123098432845720607283054894888170672136399056456723673037772081511984042167787070839751641447202470332443261930150967300390935537708926473532758056923678529615834302316235090161874102653250390901679408119016031912135004906872800573577765582492263160402330213650920616511177042414814779897162373514656975022695232054337462416750245029285278264857825442415505732728621994401889597845578255086101208548962366343991600128943010108548712699165036287875820427490058400160673643668836423285102075937780007523397818799528632224320327190216482229525982746187111642514395379650086192849214462365472992451966282749692970615780087950370954379215238824959316644652669398941483276201614331 >>> ((i-66)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231) else ((25534888111320478649014419631171651040923800608723588283097596372273658941635140833481763789157214298867000371781409190132699819079521869472221144525836477004043016583634141620902583259775277337545229036316812360603508391100670408056275426055129176663183795612429281956651419116475210401531428028267579798417094698895161054837689360457603336358272350059843881603141740802840517610146098994040574124874893542441134744691147377385518472873847060204273634349566702957987082427128952214619651507341366750618110727244800611906609813274802765563268549327257807544995088329299187702657946766742042435907966264441644959992562141819883961582162152011331855821709579922897528945286733772898968752046038977015741284823249343291807903342004252082704087033629721996459611492578422952268285607943301243480997735433572889651646694928401454378950005934005801002268201505043886534166877355962810550376878876365487646602622089871161914149113437830641567746517481701947631638921266118829725657499774605879981737173713987726748795557279355497584817548209987408917809487631459308622069372795606436467752362356042186028419767159239526375067953597397801064716961254595611557102421968428045346144495068353330825113841727853994600723359625875425545753415042282652029981779472553434434775509458761174448883360603403819770023614031497900134835016985158762691492982398429444425962400920787628768073073455886989278662869896923076617112454529477879640497905838934939935239749724843309164369943350629679311253648932970109981726127407258044200370819275549286993850959121588391502603315751477237899984937208587227468670157303101281523088096517792359115332074348654124786558043883777982491452118296543506036267867197525037662915802709564226263951242018232616680371061923898046542893267122592091305859997334045034085021211299386646829342841919037083100867279694020659495197334496562149771511887572445648711581358157395130617479702144153890327284991205550146226743286149371143963923785542562110713754851310327886122428076613462444419698392068937072679895596890979090151081840743651627831191417118668795250358379462269169118832524634034607737047087385922213710571802809437237232983974340829481408350047573422777763288622477706645529553229590713376915010329375371603924231291987522244230813239440444932066517548277958660801854805385999278155919430654676359529221036825603198233523239377279094271234765224098805793534338951755980685466567479253745254531037489257668413438034252774255581153618439416559933600114124477540285909454887633209966865985200298928424471182872429157149643387209292561622092040660742075058614185987651968793582338032096744942421359098468930227787770 >>> ((i-99)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231))) else (bif Nat.ble i 197 then (bif Nat.ble i 164 then ((13567345180524196536773215577741107739846420123132162641335621472485558010541724179232701056737676105631591223009415333226807799516356452531019080153393239751250193335357278778366143711653727791692053190857652538940313096285997018162155768427714785419581608839395631686104984875638868429628501651137561899189590696395821894855999390681420534130433822572275191760033196928451576588163786963984221496585424056684212702671479365009171492583313906961247959836501878526979581901974202356276437991607512383119610190883603158607736215004391866061891964726090871832214870548739869220536952921158176732430451534814351477515333806528240174104545818214175330097237027115286731194343090528098719384923660359107373885501507285450595849174984313695452593341330510605972186765610020113873132353261916234091284110632540619761540323356946281001013309984350580755726585661538747138273039062538966576610807005814352796302102378822939999469417758788379943274641153843042786919672768410103528270126053322413450080336037066683475714996699943202182020932647817311323953313312187084261569450644620397466877014152178907801596539917856652343054193547139595661669552553813338779481329580500050538904121419212123692176290431129002094142746837789718204457547868846264259447034350142508208124074407107024676199735194940422368494918922890731336590648598696312915505590445530381002880950246317112907193794070511122673412560720083789745540315850665848869993942984444175643495879613933780312970810724350186704936019005996354372089944955539539563932461687037939235106376578986396029459936819733751960347991970875482500087548664647849938746951776424446788581192317524302760773914156747415820057496225205492789719826347997070464802885498062312190925625713013396638123883861784821177679219710465653136961642951263648181562680126979320482345390783217404188050020412754656887407074763417253732924814189602895244357777264199294368239896081350709175552735952149813356293573906850873303748088731301179528795926546372571697607651323763028636247391551916705888912101480546234551776157726608099046827600026974948551581915151067125323934972033880540214713352399244855659242168756708827680021028102046690936755570229726911748408311269497391088639615933715000004058295646552672453096518387554925730881833651929288920228562762619490898588413942497063428321038451417577862988528682621218952952600931113063301741100354214949809061829844644247465899246790853405948142194326818713108325550154450214443509655484852014188385525930719711555575155105159489293504188027327108237126978889578569943492872583320340893716652590727998519761832766490195705915746211487903102928782160686331164884470 >>> ((i-132)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231) else ((15818986157104002077027158570139774344047262428506444651643385724302551243154770163420618335757618480147342171118499825066102517961389300856612995707035262183810513549919378076573105566132372173907849858913442236047083609305000578034107859078759134811843887750154226269873174862988424843407187173571493652747953342347373570865730562853677288065007141894831000943428308175304220860363057316971632609951489111450119665114764439185478835447638488721969209294723255852186307761573861469357312941822820842211913623282806241996546535964004556465837477485134456829537790047237685863276182261745125586965791801698626077353333665283088787656967389341513383182424775339508438064146853789903411289391600038340115701468742373078268507549403438968743656256934271155119592991856726081681484131912150131864584053077993035737336575795408444190423470846382083909529187555458754525685277681629369408228928317508524922087538262124144348276289530490946829434485513227715716146444409979311097946364894739197711196901898741681942724842227263478351947426447255691143264994638638061114593940918483689294621194236499815896105335293368118670255515175538059390069109253716440397634147706531598827901527845449916671873544777084113367573120210893573895617955343845160587608899039765061210050489403219649826695754102866549532813328193766940046643832029527169597206224694381964288904051161438515457880813210519393241767363056601748893119246283951598651288084723750104650690061623890187794030359531543167392403406858244349691769315161615309497728038168032417821089119297217291417516494361741213280129072905699108409941550866303271205988704996391845168706933010394849324311262129053431812499445141179260127881660030125279949414942431153655557459187778566851624322174842821711280291854114019960306983853890756385396337613827865339293623314007728861938273224698463079634983993355798156824945251206901781426816701822954024166629078700141626127235701631626528464707087838501112760129626487240468588785506991034359569230532506413254301598299247504802022512083864294004667138690448551165898793998486918888544214097378894705658238882240536126266331422821963537756037474981689890942283511991530799870986340301664780048622531272990381524388485247440810350542718974763962613774212064473594408826581625161970160051534032768996529631231128385880523786774306685659401241955038872543319464327295011552058574714934964429922763092238854553379345975774438404638927851403173694981137326763660095350761972697655120870062807502754157674573365296102677006784068723576454441077147554840597067267217215826782894889626951295905192265588263834001191563975789418143606470046725204854133743432 >>> ((i-165)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231)) else (bif Nat.ble i 230 then ((370110292520816843328250092701641115101349023582980792616995915893616892885173195061531177253144479851464492658337044112067489006359193737401125399981937807043644108527309757960279115593663936098917374964636596334468624945874774192367884552715966506973640143704574508296293145901959169179398207155212912659315261474167377590587049568111330280394856646178452039498222119932482241269794663567350961142633965675632444444800614375871525973316736977437524146036606855243319578983858445355374771481700577320327393324246869779137829070371422129815682981308242671063743558442866348603646677441714218504033642568294052038463537873921193513803766362437863046017861814756619652772581418186826000681588906623325717763010130142130078718050452920745434897408786825381429441231576050606012182543361830392519969723659094275400119157767314003504228852361969874877597700904229143844991639547561449373503318103440004532398080430613780777791631674316692810155241719673594576755799678581126249385021379107625472836584443832919800949373178886893272841474239410569747739239255994324525293551236106039718363039364188208128794574946627318741808145571017044668476466951838777080096506079632800168255290331821986471249768871416692698684525743912073714608033761119366878545658111677604010402929566494726011448699545495306335617699202409128295904729279803254808706577288669252355862144506243097919379395369998370237574737468143274869252624199436459762794538651388437235594085819423172431592978838133134322655080727393867191580461526669904640141017712862033528827893110815935865767945014078329238689795250637422326272273138645116559837192633239464481209175832135529880214007552942054373712306613158490841896754332228088846197209521766653901559307033768136469696082354854753715894192179002359461981190451119453796874953790694185750628174802137458906762422489574012485742730769314869254819857927907603344477918287313663825990728162117986565599371142150463228131962959629730828097599901206766498252350172445971511601743632416676731071222604400981735716701124966785124524758423678713022520004386436656823477938577682021892638383440286805220879740842360274206050664024429715114395504333418735306259282351159710115198700909504782577428044740996048502004867533235846549041349301954477027671307104602807111434980906432023040092015782701696127212878879464951341643315723100479350618596246257674599231914128412264744005676454294720637097504148197537579017565491649026074945626193337946534684977076461366155257755016160343670056776666214140935567455354175024066490542966574554511796602758516289356262995902822698651260282969687163963857711625299411473336270496326328778095 >>> ((i-198)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231) else ((11544499399447706133596280952691556566494051305643139161918858436763217967218537879721589818723338154817227824055724500716712902632585862318269053598956882284989905746170158484406346987685825957366268994442892495747241479179905785132710597717978685965492826573141223402207977484414080929959973395278310489912590239305494794243092446987921767620549686513751723165426056374788305020376158121929363731998544743251420817556016546417895530911565849180510471030886685479676879153771305341681530568227958372374400256535721087964595414794632141713851578643180612270285380297695803663499600660441131821883533279711420323444072682950916230719163823530729238600533276498277421327690162359614251831393659297325052112035757737862003229516739539819721301341761630146851400040234857991011668145003814032431721677142463519841232262116506432038059571721984655671234615153642318306621150584297900312835155778380434443347429490516386305052557256398786528845806800655412664965152243916058705000796477163393536302690157637617437034511516044575396974999766573137195147604930738560109141040283084527596940282965202103489080549188733375303717877492744044394319757214936577134978914950474449979754162390963243734266503102240294322911305813379646337126276045934454686134814785526061755610584195654969109236207336595789214545805784574185874433275732219373892276278492520197330152458419223078127341948564636521077152711999943085185404724146470916570069822704495350987449138908210791950079009479296031988001876094701204779625869658600248847864408467490895760441668931201973264842947269434264440160244348815636725070729709250253301960856056612051820479808863755762791940677626316117053858837501833261759937416869317620871739225434601614327888426455332097713753743726729726761571241938887739489505412262736860863615013761946028931878970675369325793936918367145927806114722309881892396833533554679704117383350282635625288815049250439537158736469813618390554820425273372801914184796507438498794552722218310260747401049167978100551504407675223860631114937685086305498960448541966059127331673779944308695559202104797417123724630083482207894211139689746991872585040186915882380571943218577972746034265903546524643696302501097002887574538978543804400956836043130964962038969505231686738935858608737753143110883985942060370532772807492988948026408733941452416874536737537194378896675174563764552743643771569661243377931301103741535761289211378211416210654094164474142796577477914078147483901161733907127879881769095076288904486855246357670430657343482365968138583656434650159979761353797002859007854146505240930415736337744332041720511985454209102898883136398737763929859424264805791273814318883784413714208167229811725991217986007479330878473725 >>> ((i-231)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231)))) else bif k == 1 then (bif Nat.ble i 105 then (bif Nat.ble i 52 then ((20467374291933443869805915062264958981026098408405994908864416317829188161100301036087644682939805605348240628916799070206788302967494474836878273300125105839312679106443489220336724787828574407441493117952932426329164872535386034842355335550507708608560677023578657431456289249229106904089093036314138398953297574557093055257586232272332019303486950706526479680067301612703515790269329018569213870472530400130055393786621684965212002320361452863386991691877912568314677943247536024513033166285386221579624321734769164186181831185800956274319584987489413511367898477495954232612652281258145795221886952594521144061969569790293453298059536743453150171054403517697596974224291067369376227714041998285849240988571838076232554162646160288554935034284560540411436663164288601575876940925732768702405397757389433733216309001294262910945314705587588254701366392667384744092547508520439395435658181661560313838330000497478367079353932543905955556125357427476905422802446408291596993777945380250992081713275729936661719179629779971465455329473953309121056636230024626811707039705493364831616071733487465980115838044216836690797981147989490949879226687256237158309071306624955798270869388681052061226939390070678620769733297886372348458690688926567870051559008968854116940534736759659492439579720307594680286972754803784031101111998213254525461123831666849633578957651972820531236562833654279260822091019644583198658463973536454834127995011719275567931801350235701986216404943223743528545122672321900256952210770199738946219173802240409840106318211413822329864398406202475731128274013308667370993142781906209313376537561918539830196753252503367652179903177514076857309939606993899879476924136659788216676716243721416042209421218382775186989594888982816362753741569606645003540286389512469674019454150911671616514392039130407502552207226428828818738423844600168885843291378305172651297595821304756609514735653528606544155985145502911427690140878690291639451344641084938874905939805183686404489831334168044366117211888438636971477045132572042340592862975247279191409098275046803685221128961683362993634045703987357359566441274216128112559459708591588865912593686614523348696912081903785111513539618382315875861860212942558791928625567706185466605626311803061795210246564029105093560719218750431461863591675324926375909305977427703517790613008425660183718022754374039520007145650526045566639073261826349759316622895303084997171259335705124251300639129523670217979543828940166597638415423771098823302476235275446462179804336726496070301060228013235443231134175272538275502556851568376927289754527182855224041102969681383291097753751488678938185313150309242020544725496480152633204030252807505933264086139811814569395831770099392133539998439252955495447363635775948563476749375774490066672441042400990726667705892213705286103002997716383858436885170668295489689408827335120949822297471797371360014533699711404233680164715869580180675861211322127756073227124346852848968769109001226955284477156372125044690443887473540784698905105927835904606463821053724794282738568464843654111662478554292322537249857141326554010533428530017551818231221689224296328280049496802953435680666361624815163010199794130234330012165899833510892652021179723550811908253413447066103974975578398735299964463832064711825044306719035104784436145767456473472898445781514432718734164559878610071404072182528485850427963106402304 >>> ((i-0)*212)) &&& 6582018229284824168619876730229402019930943462534319453394436095) else ((11611768865985937874683993466859807453217751819585347612510636910978595276237872746289164520920679984550100626421551204047183913241509752527345515166938173321428815899968731809475666710884585409631476532351674368826187560821828301447866470434865132362356707311724712350360600082854245556020606088488224539147015949875968263947112738693694134828607112845054391781005566990000176624982651331918859550928792242338369838288533911065932298884812839363439127842155014690087877102379934765172842780680460142572383859692638897268228913736071574812737640469456491809569456841684918411896452448586843752597485273282285492185031312419367548037251445878186846869023185897473925465510275474194446310503794860593132372952321100973557595672823608552967227447520656957305248682137942554803907693326227247590402976204520941328347940176297682835889409101021329128504874868056641195093156543437394313766430884362359770898499784539443934335154874262353962755315638190134023591637512660714163243008341210150761167767525048549487227720787119416571787300715347645335210491820578397467532253208317382345517475012193415780224590716514353161845763369870797004293941871545535057969816172567086824482107529899958129107984152173383658397557802293611684207072150603821144898863330356374762764295819920866526573983482611472541826871956929257401447463831523398762692737360120816681736807414754394805237525764587008831466939744509019023608154691336808949247587970238081575506420477166099800339429984154635155239446312365451057409549240348496055422754783556648774205026375962604327950284706575359129284680991480042544026042782882045231427845624297766417032649207703569398757661753017551620174510016847594232215987047547531847706042081586367224772615348393707358021135863092615080885194754099738455430697848678944609379541792203380447163158225128808142117759559588094307797964589471511727627363937455547540401701630124899663185794993291661031104126373761632064494002732286825271606552707883774860183586978532505630436389001523591203380285236399301975660997540886133784308810107255212154535405615278974924725349676998395056425915425942569418836784652150238694106200173113801037750408148704269444511490009894401181840517764493257693858146624891451296681273268578119047211311757549058618385917757956540442886764796823084234989976002751143916813381246200489713462664957113942983758968960988788643966595708033876715977273604250903082767263876465399355220267328796275616074777572635182918213303142844101554734515900472481048621042921566360025704161174216241960621229996637247551985192889513676624811643011785079800016983619581568053938566830857408781395412088596116897410718250059115352324072229447078894641842704598760707555925763145588307309081660908473062297699493431512688291440428871364462789340476359276162179328352420490933886729442529392494531385795798680428746528224311790177688475537694083058456500602611743165948578778870998686177958122788757327747211147392027951533707018036572580721258280540012792360336302642888938699171946280360332856262325955426265231935832402886490301827050366527386894626001865609155397857604663776604968813362058141123737168733491937417368846322194140207589127680747844102264786677409224300704280625233749852134807223531922171333374016387937542746269312110423517028808232854095276326302167070460569362736539698607717260126593043748421240750519061293887171795053695098420870415955722647232 >>> ((i-53)*212)) &&& 6582018229284824168619876730229402019930943462534319453394436095)) else (bif Nat.ble i 158 then ((2391049491031017899011301222025361763289798146758224308918031287126636643779944879170981479629102979536628882415345581245757195573016459945331886850408838643508918272000785348772600762591497826056655231207201272539795581217115436398261957787800541826019836541217267682965926683708557722235618759008923322407775098529829700249557929490425669424058293124368110875587570187768858453713266574118545750820298205844964654575330366082908344864641533651774666250110353059747786796688247324434448609774363932528809488011982332485448955328936170491434061965821134594787765472000900171458895937331251479055992178458772515373853126840287797723883975953181553230889206222221424984870285305854379259724635423864595262267083005506935095387967122792591120204372105249251218962028211343379099278591575229491489237121500747851060099134401382669900869073483488912582963335612610475331656395750073684727237459698458002667431182567122863834181729132147255225352927141687982002968692578928219031574452059135326844605179461102696380170423840493057205783002074053376822518236241903635088235798863905970893679679030215587444944199561680668596572474980490385974770598313932879515497894778077723910291294927300165767139314000651127579267712560449675479619677210211900701148353513852953069159166891782826684436148520860756538008834152719854245095332426003087173569875519332041731594282847082417302791291596326950385637518382585106918415831057735205252390005347348772620544116987589473661538869632665892354090149894947037646279400608355039314734952980657644678498780504360549569176030650671755245244624744567506306293808542376807544979066079099566169577017690098967666489347063521104148430876517746255423562231183189187161577490905167408620141163033898974026464002663107194599186100614787885321051560786298070848116153847533650502933755579344254068861093215582601908041518463329868605006392326926998240505171582320751860371666608102709676402684427502418115705611726043835620486335387566252734991594148404540023857658524646026863263235688325615821555967723395376031622834700168730207338482189845336857695434455818665277732188541733773589000602758980215919785042039523978184345843116094456299649745986014517847859483880156393835305899354582266444106224214967809888919584618577461940798531527026543042833273290334829323465023295400213716658775507457335591537178376089276538223099974341770845583682717002043525263173650768751401632866695522732904879581778590131032210842095766324750801260759089574910710909018271859070721997791043027548539661188110450863610908437284683939332268826224491524628224095133801874480225141977365102493678529038884725680474316147871608824306353120062290473339651040199079651266797648067897010313657641487573807195861086821158532526310962330445762158727337356516837469136204791487678301198123992238409969788497891803509128435809445665579031230111279532155492177416846365113118278180947931441761941564975955589795220916782629719884711569242133966039262294440669920591665169908613373520428900916344613628303773009803183257213214551011718003263585469349151922850539839370075283758324526347816622688927801660885083180571880645109336573866240606859262016445898147813552637201663053727843719868837644111237771884384340465880811453960003500663805912576019370246236138553389658437250213438840673229424861045318459068234745205915846297963787466319455778979971367202250318941751065657459242998644112 >>> ((i-106)*212)) &&& 6582018229284824168619876730229402019930943462534319453394436095) else ((142937260250414018231609888176173524813101062310460068984097700437438080131715797157360269398109022261759624945742290215337558382110306830521763038010079294354244194094125473310238643260405470273531331750558465595496875307866231292826885749483567376915833223469896635039022837582248570326004831043247482654150160364589185164665951589380432013847262523258641514632241790458615954155062840888754911196438221076646360199875663937878185059147940453259196308042938974009613560693149375566956272931827873913239790212196429727621855862564347309526274444605829431999881876187871087515387156008884543301085186096504040025486534730356455606888312535548483450923940981084338872217570786728721367737526891489190140871900233573665563818897643323482616111050754289362353033340533198147497204387042475619062376765094605575900228731840969700633284886604803455654628105506250793109030607050956893767903991924555076816396792875344476253409266222258380952404019994712983240726109162265104288122573499620569952902187412402175305725648085640897730942491937281230747329125627020233724626203488243284529723904468857714988568251938859765339198702142052575094912850772880005005684604348963704069641954967423351111156887283765023628255054590457341233400678013709233911864482811175223024969182897821465047035014533837798559223510378100129495388930576934993752215752831223807443215973601150250632785082648287771482132711794916124163516481507114663799546558609993457117633134549781958007978722034874847479118622698474711503700967719257956861731472933787824728875007443049563434549064983960559832100399926158116372951238221305327118743329392404783215428637674773524690228894999919867228596491364004115238459631257697882002779857637669657327948492380532974093848077991128126515691858567266436864704011119789066203952664027171613049475652656903090969234526699989546874854859760683802728847602965917248596825778542501131853798161605363473816885798290137759779962416109293970200045062585689392056978467251957265060283128035124696611417875808983139130974087912534323778419506625320373081931974176321578494546202991812992065919948809571074978990814285148607328662657721686346732600125499676677327833829243513137119003118004673411594362799847126477574504861181452947309313934140389002224026390862378702621448297939867908263058316546196453941468278854163175181297761588529531095202601108647312938225638049201273660808577980116360163294498625775569670099854690313891210277852063137291040912771472056527385276029853592475370081286177593234308238436824458311896710942467116457506254723211689132863565171900957232969157990395057808276737809624083976089596528776186112115664724817776930777374222891190939771608453764236455923099136382614175199305494778926154833090231996904429210547174242846309537737159521634373287656196726468708558284119754618413849911353512802882065090406729366716122792452855410188386775949519869596197634660428050599261282457053210259003123412580253402816291416331642166593280200892093471539135175736439925189448417914783970563251567248871811190000961563924618850646037600761106295425273451916456514102527892704562332249830631015271637870383447993562967606592063199354865602280304501428705103344465507386232793868258759438958656054029155461850177930313658858941491226104455113639765834473484185495397393715770529448320297875312877685399982332859620002361700820382730511842413860307271531734776068712 >>> ((i-159)*212)) &&& 6582018229284824168619876730229402019930943462534319453394436095))) else (bif Nat.ble i 106 then (bif Nat.ble i 52 then ((1915184464417571743996152522274658826273515959346698654091348599706552545380328840372864033850313271292909900338633980698516526825794625680541434113314698982557219046261085757506726550833955208971019592448033161753444861733384709172075831480126922628302566575905039573727315423837928813288453417899197559191391638144990569772944038905756891278940498810554963248108786155283613062848074990735047912765886816058018383347735343812258447522965958655447105937597212246780077491816896321144333549973955895186305519829967435578521038254365888453520625505183433037472560184593499246189549347318542270772506105006289257842602514173885878363004314566392992230031120319005459717084585910423938606953585214528024844526592407137843060308318650362135625174781400099627788833736223865700663096362102642991260214888859138191254178555175256743838990359592410863205184039031217709889102745985556806740060847310961226328490220093312831907831797226682254764006919153816963554569891352552153949426632760526228471183110367887538316687115462620379874961635155001580685455700561490841320181102125301881518669631112218464440330212354854755327612593084475142970049914824683683233823517261691088834047318900332278529832033738411550409010412195900226621131111866598975162421189369204246872058621566426858274383141432845544409279871602431128217632843871420751778554932091910203879050334638704625390037386360040746771356835541154407815577396547652917779622582937509431827536504077245597631315088769990583542530920594087281940501846493499317803559224190064969481936381666203172038637901610130076083924636042710082278045242055290993432692329496081027587178848945162296333084875464939920315031387593880046379072611841217577345949393617322731443882811317816268701190899112400744476591512386157772074892881901573191653102459957252919771963314878814490386818428871223225104128058655275444501941470287290110066403845876078501928333589266592129201076541636324268449069020084758629655589965547305245972691258659367375344006542283191278968652917611811338828393425281845701076033582222547665037774152976008690196009366290190304894439462543636770376584626028480859950210702418471836907236055842450906379235833887455357504002980801519098709899597380514898026323057890904719479294198259350493778505469084822254295997146747527001633038275921429155602679024767778286172280387337978939054790163496101875425452752629390070502763660338588286925009166481116438790181782660952794943720352422180481344546654150311870990219904992405947574427666227305775735648655529734472861880572522554181389191417368174919863418047936166300620394392305654167348400118308770339732399781525908413162129994499565426474556649122603998250548877104853303857991566969047082107208680345444384509964163806497038258417500811850852047612614682052828343620947109714695732553592660813332207387405378103373576091187408994705106441504890968675392595990161783262838713181880047467415135824596428487381745125687922224592695618932134565093830760952314035810052216259273543418634470363478352879510380162045190271766020755508169529601968736778357944671044451063910288957588817736115369648300171710746485691525437193693485025495371336514862828822199791096236570277625187856351549705456016544784388137156099395474412876935810667845838126064350743748893467241685401210265134020580154174706445216959106900428729216671514560253029608584225375415865207784739106800213602525249377074311884589334882416407281664 >>> ((i-0)*214)) &&& 26328072917139296674479506920917608079723773850137277813577744383) else ((48845819560408970568612825127866198922039691770458421631630320056108690067689166026728667075520209968049928794958175680563450768304334962272327300389279993312853823826192240803630488815180543467832665943602320740273422989469899173857339626563152443056595037721484142613807343764135210823865298431043009437968243034928514720271079637906124921413983338394989173834634903695060530528043038296922446922562233394613956755096939781979645557370843943910885178982591082623876458917458402253220877595500479195070908000309540443614514413407772498308169047523009504337620764261475317612329830865101636138068835418548647525175400529307048957799989031600068994162072023453171482518278439484468981457270599754471711500958793537018280467229555380474262947516113714471462046761036174731011287738772520226686277384344851459473981612131867009366343916204269031550175716256395100433803338946586845008210940352725094368073905462867803301108578162954741378568124335775907333477233219042145487772719144636883891264985979918138477930241434236130524440291947466757049551049491811528200447002669439783426908025100202978057223913259601692297515008473542853129490146282464459331143921754069214817595394834136664442425200416055481233858019463977291475239786620259627737215974975336746940072109822550336315452093714944773840846675410691915071691044464653718422202204486612670217744867791629758458379263807978813284848219639242693624650689396663730047846705544105587034266562517364122467907370636933672069842940499646622610297465650810570330183529064624995722563992985438865192414631891940651223874511939038135226645190286450643967655526960929873424931606883895184936646314942944709723053873995798185405139279002864525193732869900604117248645574544197803197423528989200860591143122952197243414370354044658044275129492988093935789651376883408381197719554693729438590081246380346795087195429993331032445851379547444992476710279568326902163621854079392835097316509055299873741863374233690721369225816168615346764777181971128296724870205600175887463861921325759651067579190510013116943706697252372201016971586148530475300437894737379419733070686557716163391194492316962599018451727336260643593330811454307170794525548039060220236323379085115466207128938950441439857421377474571007682581870016509698358580818563101478871560059686774884691759126011652229054117294765133119288937560326282687240865178351021985798926797417529000403944072871045661002191490736798934179608195149534113682915710205990831869638488524273428497933890781345979633018294057225339822837906234924895502032177775431876842644331973534986886012899660725228568127427102935326948858360846629531738508826496980230372143845677922895231453858088184535465390623071701038017096793244887026876893687049222931802521694242351104677907547834165894669194140559244398047761508175700545337285151854101981195656255186736999090563448852866923653842182435178530227765810187044411892014984302169715797255304946963235577281100959078913520388926505632359532874388271497025662812645029232581587474241405142899859521290582251478083323423317621124757994622673613156176603609439511739397145402414908845452810462959748759344933782376923450174871517697752279432514585763052878767840149608405029255683077707231039964108109944953279632812182678931354901804348096940901744933312395046838401793949148130920363209073518684925967183332394945718137299558190763935753518003469832519962194923401134748096389327209934532463307787996407806008240328170600752268815873091964311121426878 >>> ((i-53)*214)) &&& 26328072917139296674479506920917608079723773850137277813577744383)) else (bif Nat.ble i 159 then ((1659462234890451927581202076230731372424438954227822042118939495344990992723296085040861303133544850048806529291490310804206177601428744604052343255509518710297970065141223161101943194886177401053723403070723575597367689588503557122279591045786819093750938635215019256358030764594285797386058196294473463490404558175120883085565579968574696157911862305230222734302649929788349487847312781987523367984021312694640501351117517712854263819753358838357636612879024550759332342416416069676725240324785665278692956451174038884499970340871061516815457692581032873715682106877482145134875173524236620122552691467596075105944749107363651077435850123614202175246186379935283110746799849170076013983283120679317310135546587156747447068391212422866475243967863233503475440802615884691243674193981601391614542475386394969175603058896511043124760620536968813677748352335714630641818033588235638235382671444520526570111748029549916904069443240848066505069883543450630430678151573258485747579907077988952873180567426777520510567142323285158654880322158780341423983480023599005640639547390387132198538627739531447596098629270260635799123988714558640745780127555824333770372918112299553066333039912132147333841356202913863086897553745551188788249694636893196198900061635072917294257396845804679542908104964027609486059091801806701864835316444573553839018612293942482112030886900842219259185190483508100529414977452007215453750488706147361080145776769477501691017155506715548598132837674624728135296057113183295694264636067504126171121788870413740481386685830731591382659590620392880564556689130670321658059269243997524884076840083227593442736548753393865813958458382852061631713587597438598073687400637666120231074475065552816433474649163123440283407769637688620039869784873859944152487460088458610551235802709550670875051306063251892848887689956061360482776698140915421800338480424668860324485393013088704264648724246111610734057090713126928805769135439552462330813172060143799869460460683351333444579282941576529705212012719152997219528986247497328788594190023024481483367504914336505543895828917306829133265473959835371207455915975202039270678167717261327945957487936322443532884943357542008437151962949880285598802777990417114117586357381131663019671668236862355617726480954807108720917677567559913528767644610302235560840854878230620613400221266973739978044034516693229899291910521895422872456806902497195341648988729397671543537770007534979739643765640204442055429771831185198292956263186878281314735878461902880354441185259683412770867033126362999604187606769970116011293928872417855389917485052325190897547845030320269506689619378491898702759363114124860509701269672511869875121757286487291427157358008602795944997494404744711873204485837197020554805226433264989942536306549906739669017098918924679020141076641168549483679617574536573560836841005071369692863782925625317125303721319335398492543775711460444932335980747716971260921463797988368692244105983454242763322835595318579550155741197301665410882539428502903161693347872549628191342737899884653799634818418191636235423118663517536420380177377209508492635746359500428539147593472185291723992836589335080373848927591535783619765780058356440941525003665478305570253910206199944122839612998361380904510315890420850521863584166558979188617099670773523447741676889377218634591143981100325382051725471251747623619422376991357133262409947764518344876789919028505227624141027529 >>> ((i-107)*214)) &&& 26328072917139296674479506920917608079723773850137277813577744383) else ((4913991193146204833795741585664786487269983824537071011134196500889022515259542443204130867543328559985026323974035401958124363328783474353013924535766638434272379081771885762998168878827804519071464323364680892953120364224522247588600908886963171034489083297122474527914599188611293610708782306745335842072617843541261851785151444591887880113310964258812839708323320879795626621022322179741427112414203354819260015041052749537971609482007428398287420622974235943624146354481246009866101041378548110477190973948785974994674755484264466543643925873505767062028971216723230693597818556745225222594325600820325676001589514579884947099033658947816728400757867238694940352597718675280068217928878536283892193229157394515903146207612547720407904006478561773244215031547530626817390866824475140260891465620492878656826350666088495457423103813189102326603328649426018535881863063867966802393199439826197070647115316415835009098692945825186169709338005706294290943059202286421618754354744770103777169222988356111024156617963006753507701725346556703191072167154094243769492884034963883119064641840850211582824430865125326624507252697734041717605631152881582080652513679318910978546109458559060286752993055197948976079708381776303941657473511342813229320181625554341498183658217493482948585807815281103637840775661979330795069965240047879595692590446014452058947598794632257179065248364078206887463058913620106161557360317201316865173890159094444427184718188692339565432356894181484207931039057773407260701836108905555707762700654820143148299746134531839725487116034357682378545221268853099970895437239489197620687874658612984991433114726709147808988990192944995219656779419894111275790194643414931593843040095375364951740831762601778752207376076279078453274090828162216421643089564580587101493270029798651324421855155266981421025173939203731292217107877275863660096674844601528145720706693590121475960249031351468140725912141262646867685208759324583655335068842270234637760333063183676830096302979143762555242206135617387901555494414731288563840466594025639768794622145377802660515838787258327915681906406907802706599054180857419452144896822329667496746275381560014629680751235575121191010376931862138162893924810233557161740777528361646774280904215399092478568300399167551983138033697887978016963041421066971878311249638233258574226048163785443072631150060463936468794174188603565244542755516647699878610223156464067241024760480442857963525917053255954941405509357841393472314745331930603569268882481991177831826511274847113100280756460670517281369852869014911984241590288366379112657684737301598745857332789637668919154526812383211851888750726179162644425591428201118527289535675252918672143123473083038668607687370250053735953800953749844015606940786437741536604107121635068463066240784327071121208139013526783063236447889551308581013791140074208390274595766309094703200064672294308243473714179044709481203233276877907143532516704723424145096216474090706546136552373515059469223248854156889507522551889232050333832778533056581198019214698803405969493262353080434123410330776625336907349827018072085637751014733785588495750310458794287565787973643859936901492412542757144944562251625879698320769400115685077440948381517067551974874813071718287390877798638183883837545958279105716026122420000824008496142675206390897758729157532845773788010589688969338103517880260552570662902134125264926756970227983718035971691802586767217266938775938023731110030870443732343265925273694026535628543 >>> ((i-160)*214)) &&& 26328072917139296674479506920917608079723773850137277813577744383))))
def fp (k i : ℕ) : ℕ := (bif k == 0 then ((0 >>> ((i-0)*0)) &&& 0) else bif k == 1 then (bif Nat.ble i 105 then (bif Nat.ble i 52 then (bif Nat.ble i 25 then ((2967970967792036816929303227772340528741730561007423389248742141511016867499311962794780750497871683504479440413738888775064307463476339830002384735023372708151275387674147677701225995191816787520972704810902446422453381917944975743672996221317602839807177550563629755622326299550817716426435239836256930229959421866565549133495743999086350178627529420358850198248132501286163391238824000833760924911572717018982726973976476771269050798332835579587682837335822625948022850352577721974403357408613661310885606339345952077250365655727421431565029524430820460968682231283709394524996463297113652336024960553521835102285853478660106532351685557626222258775507725574443229389314404749911455845362139267996421841467025676878839837503037472841424796232142039254421507954612403231620543000114772725025983303323920847036350400020046952830028619821214364501631880030459465015022993569821686901911365408929228985829386791788708474246288553725553262494994600576755094767867194363369661066641623705047103934750706171062607230307158925339255205215285443640941264277153532906415591030967848978605956720948047956990382515728151841084960244206501256316253916365504618857429823342304744972002726153532850051804413731273504255721557762251879874955840128702476679115391986744136150543907049100602189856652192530251905033183494697376977932479980480987606008384083800738838147542951847781522249302808530251336910614649732833163662694926500243329307646842560913725909169498446647401596569723477455835651029590800696397284418648674087353343394225596244520593737593154629303881259783494385187880607488739043382438550687166477285675934383242147891952126214963625911973325507700743550587192753809516958191400555791313084107426647477841631673084486640029126277892745173182931386017447506727812274077373892176088923996083229370089451923015180375572440776474938289839287994018006344515677268000726700840649557283024697893864466773905101104765257090751731565844866446029583541711526274436281001968335959706278151608330861999005798853627256431432359430722174870312740974270035215049236826868457887634600912532949413296328050288883304736529526267136782370089136477494641668541764893981806609219935785872109607098506255267924619014807743372739244015492813266759056664464467931287548300671622946670928401910342285989027722020395309692709894687269375582859559474206371838504353772793751677216083587019622590906829055505052816026292592021067997856709454948 >>> ((i-0)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((3089092244297358244938160196622760936201949872750654520028417528820757174533105710026036143472958501030602679127040164581145244227472977789830033324736212757812673143991522538660705452975228805008213058074073064659264143284425265983915956995342928026295861372444710998840538497236852548071719685168406203383729042375694661510532750920563246948134842708645563210994882285002991823012425825038174848044364136437584401544303176802980348382810655062529327317832685842279119843483606646008895903576466414003303025958972646290615572092142430366552724303700158453354751101189471942695882560715797401454844349467918165438959356278049921941808110907770099768301907265075086655354085574034300602460263994110716362011016735482487924257069243811077872596163077324780323679667361081802830172489753709854343577619232910458789260825519216722868089826206866318674431006110950200371826769629263853468819288464765614256456675736179757667751012842407454767370809375645947883736965983079675437116021366972163931510186137570465347791707669300111153559638758890717169900102314202058373683151997931731437131132872456038226346852351435756533681686116916006634588498139753738684992104127202327993711625900475552691077596186278905389442731749593402806358951750692897858437012857955758140328544566552581487789939595847389355796436895077637547581343499123588553709777803127935013015626773647779003440342555032281413808290162714539454247171681167046578865334307944137602023827997604774610218326313975104357209387629838418878747037450764292972643761839487902579224053833737162380989223459168008445896378093798962347531500686469290936146009130316787408903009964781397885675493880558702445001778711349208247952258121213645615856915315566750052221241745532505878222410279858154553326995172023106437920569259717495818750098321765660750361064847211423742537189010874869474188740961999920262988784202049370439501525755638998892058262871598764968868563090362063336763441623284675821602819451426991089796642230519745624390998251889756795415442532476259318314932496773656106176915400017090124624193200985594421753189501155881819487199661596534320412244965791675567413744203073335463256226495888276632449704841857043077427402582953510444798817203881595393637052559740363839091942653173857522330040705535159425805552343103160126713156586329817007003981083615291935072735763510255091651215470695821429300273904429373251287626116118921582373657924411102319277756849749125652155794191534041031231927971734044730592356928170963366609224343792762735552330223 >>> ((i-26)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511)) else (bif Nat.ble i 78 then ((2743491812724098488962122519355122499648613084712983453395492406349911758065053910718595459693640891610563489024466007796325978243263861045774437878753216983745310861835045806854183961410127817572322065008672809859199333573462595386540259690862432887169928821576393235105840130224687811072859694011939459448339173140919181383031289712361550950604365686884641033291739636860056624125684858505054554355089715225362138710529309825381294553563810991599097930186326642601057543046861318420434683992341996638253188093225529109513589658042354874241345646507008391246181350344314131887663810023030844184509438367290377916870857300022852802311008355656000197453483386410944712298800180739407540306537317091082560256039847289472241748062038159466826730162216927817519067432552593545510470228155159104060837579538134449636794531135212115608204356962847384945433275470954697949215791052222329226845721359813491581284454153856528038205213170175210337142337035618903121006079915950407817764282416588599457135955604435139941086046306775575412362995777735969841685439294951315840928340607341133440999978309801273907501278935112722523680446206774698082669030045351838834874492161134799737809472770712661853260982077974946024495683441382239408817384495624680454040355313270900619408863817626311603890047300740629463961629429359840835983328961401149295164279842658668344323645946008644310155762406221274771117619522253241531294787799754444073334566576742534706790586708939585785969655367683267322278434830037048094924693863420677844088496840320747590675926490202559289836639448687212153540567693543384399469067657295522016839510021529699421924207928793580678388627791113623867135473821525309325743719808526829938887350651366730343365802862534560505404611055710395607774727336703071880107621869856184919126371105306597272745701649316528582015184706233753297215317916430868673468393337465839103996044982872351107912829032097618703372402429738551258962363701077808558741925422670869674483852421954117087892667875993470229200866873805449250864822583804884772259628158476519845481265006840556574652261155822215400219451194506931635890533180923515935072840971132856564595077871298226117830669630270587579468617587749996247714305939362804859507132376013915281500247654893503409192574775854799880282817077145304549316030260914381309070655637989404393809504687142321024907946514640891635807795316033699605482162722208430098094976072125163284461488 >>> ((i-53)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((1532276977101903014089989890026729870174024163622821352795564783575632056726235475914619291824404447382260974140790795520731624348225169365902680914474896922224949238615288558792450581905042806343918548012053966673409517276363316387422754899762726200424977209624644867276112654216667632810889229435737741694675379777028788291453241584902896794349194618532191456383488321920880950994973407707893287903910317937236959513659019338683692921967429534461613166834139326811048066671646301679892733349069797952007460986249607472151481795659741719519453681622636505565813831458162754707599066782179746628777469868444425922980163426501315986096684251795972030486540612347579312822458875861268192705248165740934052649193471493128988520184611437553912514891998530828493125656183615885345927504422944974378318247314480894733137181883095198020095427419002791953758007102230105269456814187530054037670535797917348025121903135840677160223864114077198466823459976905625060332010887358344610554464267777440831218438852921350588387525867061025872541001965856325415478936745263521183119746550698504881287956843980357607760217163291206029206115933432529682355675837825292508599449140775128576536695271937899681526401760396549086812300697651823500292437496930057472969146965953979994266421890099797588499538530819495623076349311321475360708602135194687233281542856622498542790853318884436946360261164318136871678264705906115379140858627499336329260140570456777509408027144577961351267157389631111947588346970456039836819573797630704583933718486606700855904064455496258280890874727651400070168789022673872279799283551866892158551916073575088701433519238622522172881961699847050571932189120557490324043260263253277957604027002842659450918524226913307227794892701137588223825704456909152473788445290333500986174746427690128975797629359450851286681502842951322360364170426939441760944124965464293607002410181251734624302258191147741596247935904942839154603260976447968160696812420425150804894811830336019163406105101088984821352119195111967170683276011049864235685923471283126109911276643256412460553554062596476181401928328523025206015634694420531792486418648486741742355962844996474754015569325728728165001268612271114619331049937888231861730698040692408063689630746933608135458755129333962644742640581623766655802289591402864412298028590165508847207364096421785624504157067802803282183375104292545755704660737504821715851456378327578723759257935718846203663115031116433726298836476540561137237733905049361316526474606209350924996967926 >>> ((i-79)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511))) else (bif Nat.ble i 158 then (bif Nat.ble i 131 then ((2984901111840158848604961395701432768100543077761855205317853200287930714391833167975653400303237424379514567676611117126908219579802052709447891877715431217399502992297445176608609628016795942507418344999408217603888156884482400518660492071713323526020261693308988332337913569678671016956638520186871486421837981521111572803212034917424596517395859223014261178292842589229975573703068927198281059440928092490716867246984422463084773747993294366674098657033022381028076948170330979801073993660758038623044975523479164076866360586535388309327931097852685230004847177060315158634362521237291067338538609854734737178060145531021406027103122215644645782637922566584582822025787990761416759651457991482248133625038950501852202943686798084608307463721965653425028906104340534379980087570425000563575689656634882738739642145665996868812194667430196224939331030607662617209518280572628004328810881534005492607764918171352688515548730121539796485978771176844137251109825643307730317853112666240030418907953954097093951037662016795283262558535630548473088998041069906127908546457648164391249404700181179704395788931601901936414639407929180877219343064315845813866469702280657362662545330883345360232347021387428551349349556527425744508125011289292516675810676660001134873049595868185752081576821133619445812753605934309643562719849943499246725092772554140787211771215247418861379214532158523377058354807524696059043738307431084581638918024672185379092279178097635959980400850023485954229614661062517423920486758066662506879007097310425290990313909189288542230128296768157412044624820052820566028482287619986202812993413228536176963420906439186865724161178478004052968357398792067765257908938415186882413644127724559045434315062760271476025775939592703169095062480334405416102697493316830967320500248218342019552110452598008597090022999503842983837656955697291596259837775451948409332701715912105545409942660755813584732360913533163643307201738271392364448581307395976756960221286080772096246161261836637025968529613820107749797800160598826687749445797868192303486762462548846397079290255344677259489155345530149465341561913681593069950350001091100167016306867255459346289562460861109149395515116282940173387515212247682414337484444440669363223156121803064071126826956782049871973341552513611576019905630324537067382252053266311545397807524558671053828637356846426572389132643637583190253143229562391247732730118343016994256698660 >>> ((i-106)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((364772425796999304058208202430766960853636361999933071209864253049146909078921876992563008430187348562044783584849776045501588604288053325423169031508175364143805545351832422306649076544625254935862920657665785132050757298643627709148428622172056610064551431317542776280440554669696688624610791568154731620135044198062103662237834124083880876509920533573278907743775958074638214205962332463634710558706470765239508385447327649483794317447069370626154148067014296729872221447452191791438026509787008165133215000399027268076134140631582895920242393069193974776460823909411975652361359067452421893802399360459080118995252115626634654195873641389340219430010264672919229555303064034668563276373011981184223277558768944458555377162123484905989721276173965515953841125120035720081164264755239356467467466112835398042127349579121650320447661737165950451578722486408109604282186195868987084202454471942179428816585192979172420260554903204990404429568886550803015010138113384826023432896945901046729976109362072566935442510377807760846289318347628874241977907703549334623805750536843298656463029040308273818083588904094440987508552596159728561041681944328335165532782709304078006452327862377518459186365569398686960700957412370982788594172221155328218331516728620639908083036032162466627168626710943182038554677386989339830845883331713494641909390309074674948562638856121628508952744703708940993411123139124856926540454192839791374514749405179451131269036036124206629220501455130917701838365703101123013449696456244476866137218829153256619605049517949938941122136193070972458858668250763152807901614618414695935811301127162828785386137063508457425510592601098548942416362859653153267789666432123918326444414854926717622948365277722963858045043185944209890418683642492138333081225692617795689181581103586108619696895707767851688880016774220747734765728158610928938968418297794682062965568866055927989444797689244926424645830260339119317675351510178300134317492119356712674418398974798622197078516097713425186493468570999524278248544377853597221548810061158188765812061952871717319988616719894648909710510937598959670336628848008528042736457896047584751610971511886846868410759516090227243633285566375008919438486525025685958715793234992432095023307807543954862053577789886030292257141767760846012712631774989381083109651430304979243448703816398730254231590438887931823800459548739984544853337221327022726625434693526352456069332531696851973521169690686885550531333717320378555955626388841329306563610699347405423080635894 >>> ((i-132)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511)) else (bif Nat.ble i 184 then ((2512999924284312415782044003182326330477421649350946666990362314303327637034891038581216138176015367426606910996592079182819646100324492298052197314387589675739362722346364874253795172196482588221546872910736180902724876352350273794474670807754333539375522073894953871560819316256343287125114926160759849597465530264687473552462248524126334676566681415966713489337748537001264047794623578137735089893898951744645440049148688166795332512036264871950423813029913633994672354748916691071908527368455608036313074860173903693553682000147578418471373770658440394332971884687687097608940041515391910514454501716885064641525155611704457632953225109440121537992530983980481500259076499767056539136104497504253670724014261738482349169509607700941478790291403648755694607785361866720269478951307961074316390686996501592437748754167335123121590586390649336027538518628729505319987498528471418879461239818605334597974870360585472014337262693793958336713075223373082175583058716225180220518091448244423425033307449254601741075045860002558528223943880537940399458056608755829842380883076483844342884831822098965734096730775302218958515693648470826174335226110876362392678165550987448143789037670632138930447734371848442740379490644727956855331030182907127169332132389495501776837640295803647763442918383253953021756009092118300721955545875680050122010573677528726295036743352696967747396748116663693058593859414665422516738902429253577699146348906789596486668320044513457240207350611801512071845097262948669323301844444611830114211677213176162737082242303356437033815965278064590450441125544537435562516763480527977109981787000402316210383979775535005656845195685410027436282095555579399323113183404192460774302565267854695531311866150142423634867325633030226313830091781672531106980915757760120165975362438679622723876212735558805741908088278750979095946063420854736245940254121579639341002684166418179387530658012604682976393912154577704594081530374841097000720437371119384588885945753402584093417173238185446635006687842362718836819916218685971158303222740295102469553943572532758184358912698889457146891238401667851404434126972235286008637454317779768504537135422412731972513122665582197068141625290579181897492044439738432371572108375317820364115352234070365861086464108993515453296252193893848530597107392100836839581101671833216467898583718420747078066043295006536726527558690887498711391529554973470186487301995981988495751826 >>> ((i-159)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((21868879176138281788011624901437663327042403068432769557445716076949822856219240692303839076284635531221967558757437135465072493386325778835640196178004326908945764805189569242039516636646944735853959284997518493804568933230317207259286581281636819452677201883442665141050161026620873951361713863770778189945633936471275943425442783517976118578277266456260530049309944442237085256118858135256645395555578543187758666231490168988369639697842256435443084758014120888134780100729734701589115986932121770939486521544426043809634655656444103634740025419521815696882435160364378900792890973237491741880553255279845511822702724309014866419207848437642932564105999354524759687995660901257846995172165393807810803664300629381241049712290960338032772789960312919975323065715446724922691689790640546677770990252141107066295437666304602610400956673625222158725446517265250424784058161133313109519287530482547980853777915168380657666594671886890741466013044750338779692025350930276790324513542209258531848890351910916046869376132676647969252192766452446683013896438796959485109011093770947383772421757031129439245135240630516405173750178783206214219908453224462976712822215313433026476132993579900605572562393507728193012059592796758026822872746463926293752533450286983803835610582494048385051938396297284787538020916215377105291850111508504943838420765988315712736621030842333900166551378980758200611316256554320565464721788393941023668821254460885853870800527136665063115597312392494112750355365736755933707869931086692470988278925911416175721957019045177427128001281715052542318021522418586227711564112596231116332358175017830025519115878674647024020910704042225443189269447352336546889987038801281938799398733534049129875487816596526612795900795068979487363169635985455937688818372594705041532424721152266786526751154158520476625683835274969840515231508613111705966898938352030109971458885624245854969025807934431728210780237251506627039968973369091276476737426722717378762137398719083409569139025361393878096398335084529419747935006595605965252351220626091613313425810948858883387961807903810101669489184283668504343113451545035624130639981096716086853009944724909461601997457149420544151618563482398548106255087222501708301872074664506369128987095965057414816040108394686758259872111135320018227494454999154386210449269547119449029608283713520076857686748423989951744562738677168831781021181940443712548775462940192595102450430432954281323766584653435303227980084512443584905492633136341847718424311008645232982974 >>> ((i-185)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511)))) else (bif Nat.ble i 106 then (bif Nat.ble i 52 then (bif Nat.ble i 25 then ((93791959853050853517933710678380491744349449485834344812136377970104091664777247974917200741692670830481581292690636343918383991254064209082397476581000800726263706213531059977667941970007914362510047609979400412252691646074070868357803732549526473343716626884526729420028113265365872200561712339433409477001397213991973302563576826323060098785320607025606650883517376245463277499427833005429501870372482782471963321582647829942052768606388946073483098330227926353224714491599755840036890480497652331550496671865307437137141739014192152862810944193509887401347327697117509833978763429957573587638458489924049715299752525487682478341151935105574544305597187717197830620349292872438253837194227657406120372666445439135872615517156131312145780744795275008417486806234422624378675009635388705238001105088915410374990823000974374826873170832225324531923980361962939952892982928915269804373225317078303946177883952019096242221816877703788661643874914093732860375988416921361491210342795157477878101908678899045955148204914853907355221939959138733424196429735779080161258014400548403847820476398966527067772189597819269101148042523693562754722064860609623322316070608257810345151660450648412489818888602387973555827234535750751204607512370467292011759783514695590974153053367368049052653935076079646852082538218843931101655363294615019860226224034456971079703554681620874541690593395898045055101678429593618035729804727059785942268128186516334010677289325375747385983484954586844055219566585632095817334486810031083725555217082981547265239309996296819289317845189196990550214772891714954966314243422402311885722261135780594564465815803968876242961923978735615388088885667379736413575159355474118341644503715785544304821395628504541379278680862155395577365947750222534564774873897177623152856729084863373328590800584704575052586772583233423517888754123357079487301870561499826893437147304175024905540104818866538107473092653938399668769529850326376386846689497706135188965884050478608830392372309390204777670491386300071242318172871224993146412861498177835373039871573788520814050664547214755008911875501636948545372226080030903050854953538607410327003303033220551136244706036595526094087891473645075300947084782046325121016421081976974405253402845862148725637624262819405690160701413954499713399496065136972259561214193210237280271409152 >>> ((i-0)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) else ((12227709499232700438974138693897070270558700892483172930949812414013302946127310306697514722761426660608208133220909159548192264068480348007701313407103255029744029875991249139025294380566382034261268283550584360623341508161957915616448179245473886318256286314739542253031027566496147931828705201340499212325060733145447078054677847763979181378571837392048682732011368525401930273020347114071038628355271229439733582587414169662154792043131392474218978306410352291963930716972849317746882328662972339741745894441158026614508213335403913050906541323625736270784104465035985456455114224644286066670072096509682009131544062210124739409561582387649075096683797944437985782999453191940279239414127997197114025811754892308550124514575876191793989116488312827282484099794139988286598006359254725271225560367711149663461440464644272073361241975882366947557626519968022412744968690951903704796983856636231429532017231254042842723241625062232257248807014362167883193421029065830286344631812253657359257322573008281700217133893882752763631738521856531781215174540111979453034517148072948127857961407397985045819216966154626462314470775830355075030002521481555670254956361861841558036931459093449738377597314580980006038199528828394992290974474993953734197630151718954581728267092821131928822863109137832879270729534566007801574233141880956555254282419001799469488410573497940980989772740949769729057668792103636352097231779435337594502076320824928229935797722060868279322419502411498914173911874446390603955307903615116859679722805667049499224449468603624562161630390326543340846685655219957461602100381944684711944257005521329522688012773347137950528194292562409277616128611509714763387765223667345758573144627949322562370013451170312276408434176715211846207654315080950105677863432654069302141857056446903467729742926265457627005583791266308972901827959980505003727317395024324481079390322468023013304120534558398135958180612443163449084238070721407036050582970250922021258417473185921656234803216668683169293017202201876672146236403343398727010583503766889821909345887674830134609666798659415730360714119180741942538561170811437719866981402698975931101151196523017636751905001622647138886463417023824747781694186391403546902401285648044676459267313148589721448294786786531802493115263122136760927550093417065421586148499405639427368913769734876584907189858941616217295036602276341085670113824143096478102408922108643840479621187522 >>> ((i-26)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343)) else (bif Nat.ble i 79 then ((12132081009457350341735389162664713316191444091420602603736771643394148352536728969104602032044717230016785112176889503570769033864677350003019388685738425688630042383292708421988966369896428623070807769764145090560068883387531943528637260363055757780957603553602314861479830442047813122406255046536044366341302043127973924561317660982310797996162845058140139986709797592347066786873065739515698293527556226143197364262525514327019322501087458089959743685476313445034393323702732493007216479139481726744465520196303807219439746728184582743894032919479846243510762332763600678562791315812712883742762388073932190779476102583325117517756500284210870575365655523076317026747494847622997765326015638082134344154434365849343630436259220576122742627515208494643226060110866299820528642715795328496381489711658468577086036671649421597181413303942136209927925331540164211641829581655876759933143573735015229470404849580520917236321032654724081041866708248870387035560071358723489673295244915204613813993409047820205999734089398292454988538208946824970305342819216294760337087268627460002831709250333604605442999120870426912809325874829698721090536062675752246917916963585503381398537271724232302948722993414938723682076859224038323906484818046023184523254620802557229503822432302667205989195493413213203570526198353171936494342530956465466971746666266593740164185980680622960857920227615104737063441911253861968047264967657728167063228737522354966852239708984358284112190541752352338497100697008001983284423468502497651355842941505950728771380801720850131708213155549373357821102840826280590557196533140740629926501789152017692025373104561403037784982506355891364064965282758504143605250756459742757679938653819894682675150037746970911240820884206347451458395295243721437229877193585436050381764931417243342800106217490827324676394637795641249516261333240965654632097280882376125620383422896311874901467035178252556742061829709511695084492501890294946689134734892327777375560574238455286751145068666595268805996397038624730047237533175750385314307028719156753714104720872915039876363036663882293828486312553739788373313963784833915303985125519815961438630085874172018833648212389334761329998756093286556207638143952946071904032449571231537592306188760824462742386419344963256225948946944754773778516689333562702207850340054414839051827073587957064928552472199935304082230769420313955196991291342588101768149499211961452213692529150 >>> ((i-53)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) else ((12227697783367884990624345504846796772953728044216773079954789126508411566288327515086598352522781365468612225093275423205625668601135881543040478252916675148992292494738091212914510665852736013918321653041192550774373705899011473819431867228910347633932700618135346320588482710845166137754049967715938176425409333193270960026608359372717144355441483916215691795336096299810693043739612843099582716448573332601536584699914339002066223915408530373918033294572297759092076383016993301340022091592421150259176761236486692698230540344358158932290864983647986075495687163432959988431038475195430487688873281043098347326407374650100860217325125585377706141883758598351540100423058788537798802874815380773876226898126511376054327741501814896737604251510237879500535941949527982234299472077886382026142825862256586273064939794248771715764071971411659138838188069605808933051499879001373407983114526713257710848238692014318300927395489703589394996471788351623196292773007991325169390118623518424073565285327234302521552249492794906854296189570379569075327796317124040203178320876257770014110400012527531253454862242914056808245987042436243276445472017767233426896980883242254177116778514425966383631282247182760679636844528849808098845975437791823126441421719057385520024568936474181220790507807769733596955424306826860337803709672238988577465266138109617638402372908519796822934365118461310262921440027353638808587730938846259807976056419339401983749276945939429068276117711127701100828953949442084553820016696544173914304930912809045375041342346797281098214911894763700893539907091676220865968438072430896051176965956011931962398155375777595361937002935622063933177186641506948813941851525859968990954565169616234174035565250557745161487452935753973959286743684783271128093889975707345045710825847829579813118703948916945835832419875287416751219737490807238525691335983733308740808557766783326051606996289539201541688523969365125787075250518398059443777742465354825098959603691784014877133261812378571292652998810872644371650328086976502401483985193768883706566269797388739056898444033317786512000368033282332549218475400784558700949492238756561679648832981556757012225519232011131499111597742577140075223483334026329989789607118415389512944781724305243976487581034593130183414858975385922321099958455082510526838217623700709048813941183401079571560105996650782745672750704689556756793428740666604335396074297961065657749974538219 >>> ((i-80)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343))) else (bif Nat.ble i 159 then (bif Nat.ble i 132 then ((23963888587657002265000995846723236058187076173112645163406237576322028516637536612174345962890445511190100203760579103564062863870935467524853369168652785041633867651400197841111954134476597081807459634671392200365700929599252066877975346824119072597948631516412263540361708207679234809847277193761585897431432274984750144573407251157987740030335618999299917812089344134173706080726603638613102607682307344064279806828004410579268037062856697081215128437122848341310430261314426746319800318935889139626070196870242644299035397657389676332063184715521262494424685402862810057454586205497433886287972550150048880679146195930538381411896438600030024253243305142228436555501611450539031216647482323655123444867398605275333049558592094625550141603979396757888889945648095978701577428033525025943001136474647407317773479259668475416104291040190054472045268921263153976255552250320216259650218149984704513664279208852642124923627456303828919294489792785149802507262942413425643252410465812369454959228918998878177550036011439565300106749301415251324924786960526185120175236800268436264236603316493913690320588142247203091414192971057361751330896495154601301483732181379101770420191825332874828656269131393505956912435756526028506685574616258186917273912112020395738632231276659308015998137549437656926068814925004660190138662207237461376681937064336143455788099820583283459516546905981865826277323498933615505233777809794466011404106506712347975478646299395867670717085461381354925772560406960301784056147531017873394075694432015274179508734254745592442955757637223925569124493651181156290698663166069511756564705383258374126616511996422655256536221248451525580589741671985921492411325357696863672144239748333991723382010973684143348994207150462322903468294878205400178315563935035956961243827924552526009213768933702478188988163927836568084348613131098510377872765292875798061835445492789412051127670494234413660217185267153782042266427746897667781831641002366989841920133225113761678772543134183779288386862699242730705119750482511870800850207059697185725018669956367477763552950780913626476766768320333450000166087810765390898704890760496286164403487963486495007841809810100198614229125278150536989119881345426870888933159120081921584128876050281708195613674701757126382769260273271900608583244698009686595830312744645829808473524533481 >>> ((i-107)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) else ((10595384866487695220088379934446653591251442445515054255452567419296366820088094082479352544274080690341371727434350841120546814347526169893680763740767096538597726749641965969862877525074518118598914136186334552737083419956132108371836315030292049400426212255984083116445510099197256602603692672850827123024407536148968754397410891187141096772099349515911565014797216970495585041518784295001086145523089380151720693901123050752251483038880123081135719991452483625849706632713686707017244144514633947204542312625176139316860736546091661166565157152522205710147329240153437248936179410102145163441098768034898934500395531091119694456314437692846604524823107929660520723683502219035555063740800762755047846893310149623771079107738923604340946067508605474328460450715133959372623872580204047793369355527470563308207192721981695920108271856480223189714938637141579659875313014427352737621551464466072239597100608578597654734491644142569074846516736599771890624780000785578458743224284813750638151980066092850910585437808668064810670325040960259756271742448990690908342517452065479305711999547939397256294288973313920148552089485906025343746185982351260774067745718547448174163475047241848881311842777025377592483024833886064930423247821019496226334991290009451835824160243438907047000902919625128505370936834700446726765237909608576572989346210525869776910272717605576698508591107815154449970484255610833136347916749997349786666251884241655211050419654739814462490089471356053721151820630109034685312852897229160945229754199926548734898346185209374765279595476615600420926835209660726693625658146640320941092668110446842674823665601356756484346820771764970658490017019909808800860718432226234897640144683828591983652614309256407279921484884177802180302386130191274646202019620085852810842420140899323844843991726215992843570030181110371234443430019723823285920662252856213360330228104472349500640430987860485722138974774153712337380271754622477658107134141601255243749949185771092176386258919544379985920970173254254766110862807278011471248800249908088451755816405536238021300716323640225164825762682518716071556083927413104674762275284202438658905630824234761534637188700043030764791445832295033228664747052297845848007219649251660230298116750448942913516915201530507751155229794826654270876204801499186106578658045821910813818266346151657320866932436278326239483994006279274216972404548806047440942042529969301412557477619699 >>> ((i-133)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343)) else (bif Nat.ble i 186 then ((154636954082849051714116203436709096616997805334396928083346672435686315843424901644241266860808136066445780524097552976331389829383320104901025344697732124407253540121363510491516061918661875863532535052974571366393958215449247642799368411933035810617171150886974633020078898428553176159869214568985469828594951787816475868606582055544477037157055760456762991710532539244686706019824867188856283740183979273490855102854236235483791463025297580239738266529547792157650987252175729073734122605868900146943063819919592641268750943995329070263671801693479257308281844886819129096207301223694887086177526496509465057739731990776632846035607104382281884904637483370412892539944810352137823895027741688457003800826857803418739326847298254289840303123448704301943433127338945735014781054452094484559430324854827077852313309660261174312030449382475392525947020498560775550668044502678568151621142615161314718375763124994404292932141258537689054680940406260709908743119463001387830130640807952792615707516645707590031102064686299341807710968825556988120569237333385879562780185347074585860868249925613853568302411568574549398097009278615902453497003061054964939008039302041996128966031644271115770183912477354183338694775662716693589734727577520216816181208235809278163828959597837024085375007748887442433664316900252230401274847873872950066184744664046688759042011920794907269785544990954447137153128661786622198166037990949486479312128221195164058773179090416652480135007756003768005558329596953767007683972717136733135349369869447273605316038451410099118247779040612793444802589485255686657352059268683174155208203822545491444446932394722499610386451225969855610262901963926601667525245887715897825854604537895349831835166484407565998056447395815779736060505733125278762541821816737800055517238417008837416575651518879998854544201972824194758758466525107495230962680083530949590589368480956794333483948756582771995955697171151431295392031254553561332647553630250823593433350041734425155006312520691978476973290671152966170104666077530471997653004206022064434812849837350674626754960173349142217322473780261807944425364913978745540107031387986188611048324037295734150471307083476513682842527871687402913994706975230680109545007605089177410758463495424642912083885353356707861030232886128143087306837368028945411159199986205685973196789903174914165227511458645400064018272198767181559041787278995806200599505250040714217284698111 >>> ((i-160)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) else ((4179121374919724308338741632275792753250419624571090695010536304637979527976514914458835606033743822508737423592040777121409189469489242710344307280543320351710326333388445420854309747178489520364431905066144640926081664570885430179096165034107420756604057237255703439350990118281115336058889907841427742767647018143830191586910525398276987673345098200277363314083088355883545328152490608690748871201807979964709721646983477712511017525936239772956622717684948171856958666757044012521564313349484559354298614773525033459144239015103410485981365660610221222240296867351858235983346014989901922541991720350697801702129911085327166486436729322845931965812579670226124554999521708011044013582525712648779579193317947691933329381046098211499125947589763089799630147805268386972035239227103667795174811269454945210632578680442742396226072364267257633186868287385216475383126650177831800671079528359422389333511990201436804311652951317219329956394725753190490329889908622110075690161719791447942690021729079936322552402163214190943644501953138593620295861618346016758196156598254168728814931838098812635678134834550487194133168044431692121256971866013710277264817058982578210170100436611398020288442836526752664676000624682530401462092587678238217933732423906395704117317732544429688663969374610988759549576798965988005175771281561270611013491132937986861634084563831486386503401566674142091977646668117134534309954030006465898732715829933873252744171478330606582697681142367142972163326018404694130479376308661300958631224510930301081057975207690569176888342162663467801863299646387360693123372467527498415744530550761448305432403914330806756128958708308806207656477006214307132259878434129200672507161176122012486479055546855237557970553141796191973779902743165862780493416780047374792139543814859721775609011396329968547932353953984311579288835542520940148038371840896546132662189248366705208084326385779231740486689536599150911493136084780919112456257681810092541979011293906272142298997657179095644073373499465784098062464352743774156919189526064512915254675199521776616724704885855722342327802244416891763935585675909471322649987185075026437520161551458594954557479283699898283573481114481973144386495208418689271281035193278316369610149090496296983424175824133369130475813207020990092070126542208050418086146055422272823538390704598293395924018990361111291418760373450532219069015501926968460456857165903273374513092321 >>> ((i-187)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343)))))
def pp (k i : ℕ) : ℕ := (bif k == 0 then 0 else bif k == 1 then (bif Nat.ble i 153 then (bif Nat.ble i 76 then (bif Nat.ble i 37 then ((100931347432944944384295807385390435895755283058339384274808823594634763058002400898231634437258597357249001785516878231708802205553711132462520369004183068842745390094520289893411521455260523901510704212963045169425559176300517953790987324495471585405213295080405822844086459877562937169638806536819317225203887740371611393667283688028171448409991183802228044567466012958036151944209904355055930967010738018370780090335755940487764094538701415560316945134815228631072888900880393408132523875827012811277289110359164207027154341234250378172571905882421056445577412187683895607402786565094222891520504251894718278582997311076144246449835216796185068172722559063550475036932534686530255922867451724096210857744400675895770845197441326069270289165059265683543219279888909487839068617152282120736563879686396810795922425563205439355098975658542095447476600140828774797275633429235214963248477109362144148394966236323346849756799433541314230303708350608736919810593927524041305207438102095948988781139444377402515970397892214147157587616019479839109651174596675684868347963205705934281516634143327083036229765641126729900536778460687251760221441253294830364623855460268843750118945642680214533191311168784807395397104771491569401530444782211285969502058391713032553364740977738648398178873563030207514574620757346308643892216014332652977922713792883570173658040491559515016741115834291654659037147101911670003605835590149845738910227419953188954502073675392785935537483370358718912964389986930673856900908291872011070536001749457401155185493242686415905226552565767846335380388285738885191691985566755511632951385501908773897722697675105722787290116928854958390058119302022155229603268741407676978536910088794369722773071428357391797403177167752879102936751516620626872461016479935070465618430420841726777807667748288434570309247783405002428235347780189702827381075471390906819968135954810711308763738982655538465999666044418252884347585735409917014949309297585191659866514969399095475568854787689738043803097158727292756811919785636668796193588168493057099937858916619722983358793006914411727221244615444737662356047365144927689406201620280948422660273886616962020765071129308019799404200998669019097938199471527270076098494830073045808577506087503495817801951075275617055255320393108965548908351950980759925417584562529883477451722450093906452872826631283167392026919226950414505245260546057360606114309988530342624770794089827139961345824506998274144604154755193840573419541239808954055377402745747979824688314065076684550990041650523465111523724332609740756144495075492751800118055790671045028262085764888226899754375319862026012798586113203338579353503375270199446051395045420947340883252486771824189224829749717813310916009656762381023938260470264725293525057781056023593648048021399720561111812219383930862289674339462187583987290541259927001401755803511801133208548048207260025013337675044878010856910790189461560622585706998339624435402934747970348661710863414979400221875512119760148322390579789811132651554438917168792828345769132916092585968354463589615386235880409127870795839918764378411983311355372615869167896270676178413543446212785297505805486801166033977689205926561717340058631360156418985333066994426847897165006747338519200976864587674727655178732705051474975324138956287473740498273148208994675818181955869306993588440385154163574662730315836642190421899495037985103976039535911432998255145973633913991956268594796584697665208072193513460241451990423402644747119069788932055750578914544546601175756755239244234752 >>> ((i-0)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((5152920299396852326087718181272460302495140148235411700885090751196723497899048891141653295450799526420038896312534932633166121690476473887976178920440855929860195438207865759757121087224885312013827982353087419389612485598885344518292630592054508413393244298033030957920534279860511595964046453110037805859520721647320787702921612777638192561548743513834006965268920234316341436109469474220077618182274092994958648442660459907393106002438435942614234843504828157540101669413070382247209650183443152463510089780280437321770624866644049144528376471235371778948548480869150905487044791360336723999435139214087998890684122406337542109012454480669550667434954003740628129578200507144661211596230934444818730886975240333237715171445178386323631145380421911905974116953918869345522767791613456550152753712819852742675676454713160991453423460375200962973292675893959739864283333783745468506209075916800343644789692033052612485661249738385906119703222992871594995527113321117773842136995864164088299110170373939241074686481462062351531222481070015253474444236163149165237723551232200190275305732021022361562768148078896855081586016028013757556407213903281735359220697926666312204862165033352039501772032895321494727853566051862805768385437700369276029732486733982849063051622918698671635193869732756675636006707817041048074880727825464758772037431313950800795824045019926024078136166195787428374804289518622344128422855423143896150831457071484655075694502502949871692305179516469314731654441476216786446628059927517782583530380055241806020750210886807130849481114484455281164304687505382563392750800775626249439177901831389065740505500719910756630328841337748758278307725641429129747979220379043686785042693373390056090002109170114974908397343114617283926810614201924689313698289779525644662146713945949511371794884646668135578812855735917493084101804509692447353319788700198779351731768251365607365932604740193695251936361682869563101641272003170301079466988060147913074536154609555846808524811873229154408064482413421767494731808522486868213884603241717525930737824827744187009734262909251882923844269394275606045661968935278890450307222159383442578664714099004422270041209686321463475838260913695474252990236809455915669324871620466887886964132874225717874328048848469923987095716084014384506702616541960456485816016029099609400368825327956992526235853167711990976636360028849250926107593144293991180653020317448079304259721394525407057460212454105144043724933927862577355643759436775218111227134550423992090718781571985290976796373303542825669561084412406901633231871614025490091012521013711948535692273227042200324642280184970298503591576798776101460551349832878943459317393893977685506811918721382747824207223400940485431018241843574506327528477355779885141559531097072831445650691764140978642613199307774183787872396557529782079693687063376221930937914056454406220738771197076089146514059369041805940060049543033729813880927206738244089237149823825665619899989896635058573438035537475853212461832526230086369697026599225309296119766355486532770311147055362810579257962136961038325120822481083527087565127267345011382515211121641159732186491692842519480808849656971030830253569170545710367702294585023582053984762827726407068014126904109763994546418816697992907664766566251386721025488906277129271349647961377504360097315503207045471125950572709759798470015674127133185869652594970252477252506688170901450204859835643508410761371402678164109711630222119995299548714032226610459644753859339400887284790448365912325303298399871144160431046646959489165372520411553278490098008787765685195749395933840277518627557951437792277630628899 >>> ((i-38)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511)) else (bif Nat.ble i 114 then ((4657226252790551532069701385378716146783850191001944282557374730501705786828546945425744116096424594458287703891639990033617441883291290950349640686208422552473132634780092668770706624609887103076856816046328504005845427760914307832750705843111497574450838864563087156199201189757696998894893654188823462993160042037170729651752322789693857697921320781960541188902788350725746780446769516394065821062944826210860414303663465334261406741856819120571385514180454996985745662614245588696949588945526485419867718087392187800332199013235761691576929192868247418405908188132056372820068499485108876232791496470422343125649927034971303715369415327696483159036643942976209130572662529769590994198851901149708513838641935403985271595661835684869770906829311325352272278313014656271624567848022215650861970769401096959144843580920044938063345467704713876946333115194773067761576237377132228946545075391178984403491834252103099691902217490218909072606141276403793071640824432540045879708622337276717742526237421110688130537107809738668666397491257802320291906300003873170254686220956010222556178908075788797425570750852681312418376381942527892098211296994632925892465347175441206542044528513469935110662715707672794161660984163813235729723239680874688001939154389076949153666669209173024127846374686078365423438742180519616889356686569879023213717476542719560462630088475633335172030575226776576014482976973660861391950837961928936410738562436407969963749142138383578821512146236330332024911330631065114311379926160907452827855222265419009236913756411160425315371015287802575766343968611426269834851086976024994223448174130684378099320230746836109398147940750631847616233611774903802683229067427946958040121672817177195635199563358795974366795964558956705716626739086325364995186740031276449136751252529687012644559661036620153457032506076015523892679619223780844365616561139399590201176429033784985733288797210473826731467718358956998610955458368484475110575292873494148696496989584851360535287463444697008014271302359729755939688050933052307021119369399255997644832913784770571937926870105172336821998197471124700830501490142904047473992936037506021609613121579765124231844684521318837471022280082766614384973580794530661284978947100221580178546374517290629274689932984818200434746415842699850198773001005366463639197428703027951688969634622976097197232478023314863528880662663465361086935522661231967547472495231622586280026259514821646534281498986521641330315527646393380120436276933094537326211219914205224541319622387618007617004579651404656431743637948019916687633760459262449718355116755677215046293603035004561139158542612354809399977290138545673410435880337906975768010172113327044165544064882550123992719271355961717201525499082464467396483067576649138308698590358106539181861081173449958042130276580973009049567792876257484559242194425984196557218637081622153406624093801209922458487243473336825837225577849457415590259786959046168042888681176168692560757931115698637668547233005713598936513871299530765140752740762331749246995255409060239958395207975083035154752205891567663724823396364588560708795968600703027235292222345791323669454906966216840243537402540560000352956303567614089343093111315936602166267892855472002849311723002413532764133301382169219297734432838681361097137749051427672066672868491288509699375988081908018406146896105111696444530582189015937941370752681634013784998678643703133204922342500254525319213672392413175937410622707666340450261385425187012841158200274007414959210197291025063037788889787016090122736010 >>> ((i-77)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((288703690907718747759519077616148463487583464862763310126872767658621662614687530049669287845637938527388391660877812865739824460957940562357484202515010505337720881204256229996694785321510370029505122605335017667706942137047282972894666371263614973624862653713565523385518494266110115160924217339470952373089218719141880786271418648284413605541059666435602257388891459162605167779773885336576521593098006076301877958003139435535506663351279429589069040474754526647259613099740932719646455827215586526199288504972120352491976994517032873354679505368788918294660424818040096737516173680862452210566902326484719728780948168385098702125360024748730577608965457853803528385169732101766726427488566487869629034349289892862912038703094178776429617727316721403440404242690401112019624600791061857828017309619088750205006440386884118413986176073609807396022681704328223360512689251253619782617949991604495400933385663359969063216105007444465274453652582353306752600702702700036726358383083913771668928170105111220281916069172379331129095311720383091522194644748966817660232919869519954465762093575022920288162243765191383368363668195149450823879811292532399720842901357268365505129968739519316577067809003600227279982433912018223268027722862163494864387687610032712468906153781012569346757386606007467902362006750314216740437273905471449207681190434207984128815528179568317671492976432991397396726198608383851123381057969708974215675564940489641389069682805309503137983758567066960781953767700883490316115065032858252902819906621204319944404254707149984937843455595701754820212953501880478309140327321691907379233884568602036285411576926355832097902118017400032160306559475422360712511320846468429691539370481894588305838954690203002059198198837431531693283437327614976902124578662072043406703550958220141479835436506438731941822873120951735039493597912506830290093045615465371319655318633244587141688603375889516445859446699574794204857793337900983771621906907672183035890484921824236445493680735828715495368446854505375124351271990893944705701968183977078764014928880504052324623889927921904431561227218793914586358011671844008055603191567685604875637880841070718388425395929741593614259059208205887478228272204823881344036711352575697187195021923188902622984485029513324751560498546404759820376837489425664031038758638164339231800378648489802399395818049298172617275793025491152075926382761056950219633632545922380625803806917040997356407268281346608985012111087676162811050365784445437211305991536824353763693385213562205187193821908229083340359039347143095284825739529742564125316643029587869798933945788406764121031244656871139442796549398054966594544041986443650277703283990033046391565668220633660510972443686374602116555921079260819465894742299081050210053290634686761562210491742537728795507902896292439050382266552190353816762442635649721044539791543390381486575975222887637685019758834953541639167610517371859054360072304589982871644636444693848837274917023716355063856954579581724886320810909992012468346029254792325817317040797787655711070542797907621241586670861212468536364596348553940618751508992166345383218766224550043078515889107402335153309192163685764144313422938658058156593852477409836191265651960956845536033028634611720390242663261872202908827884494658079103933249802651788229081820486323111830499664508391262321093890156208312849474129793828759876241133241948889051385812388261506056269431125742792519901464115423600542274141089245829845423289419757593679203342614687691460403486998273438219820392240947792569816771412747640996664410318096481709741017966041119758547236206042178852919568131001111266598215 >>> ((i-115)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511))) else (bif Nat.ble i 230 then (bif Nat.ble i 191 then ((1164304824183003804974948258466636032636495452432062574979875405528621626497226529684672476360193402215846720278849690735472029032909330601137538019642658117006152438554177500478438054097590807445627878506750436557267936245497569418425644572892706594616585265718181604661800478556936993744853312371313481882548639137583020088827654591207482815103027729684916142986594334799575229688536465913554808155146858709121929432151500174669526058977929702845234648883488420330751116026619483217379949350733674109350117069631080954931904736734392806598763958407305325989314473148084477557869002288027817317736274177616706227943277278768209279826749808064920443969968830878606049173377869570214961774872920551068097503354188623154800153139215087571496355833562631270741300148317642085240957031993797628119079182991192018429284711131872090579070362367629594443615560693613428939541622280786517440018593490835331953105699376170050731793266856178373911349699136617080386451534328022577385045217221601518780843019200531719401763802215604988411705895570794293766211219015158080562720755176650042248066849229872004489896132009963833353339825967201749220212110214105604243185667932403578778022744751935794116614602033597899556560343164495377098922798209419277107431163844045391862601515743937844902842386153631823655351660812095835981328535242980203648425402150362971610334084318130358184752456820927615614714747287818720874854806754069639563791745470973323652583777015779285624478857847589481039896399065840694279003649427577006382426055375590805782570099831347692019845481503212380789247167810716333019402618214656334741683615787820094521081608945272941133162754526874629094941112417342516753428053816399534210731530628092637223877366828455267428205369016055764674180479235041818802622620328850680647385876184354137961370004266155095095622678518946550961065607517577542130906691137340026249517776341755890732979951300842905376383232102968576228881170750191507384023234027803799718494546028562737526292261708866008777291501926802826813830489523374469808480581023370991709474114069474509203931886553732247592068902383483129931321877008022499751234614878495717900381698989678546200029526180052482523360231625479917785768859208259842593045885513824682586899155572528891336244935363632225426008139781938915580690449914416155109977771682958641809243353631755207989742966323434690087522384795543900087687654974400591525197755433269676189614658024158047774442072829336686235177617617614170653352243544440071307813742732194155546745446871680981932709998321002853278051379030093049192058869353764870463504796724745211919301124262774523695229136431282593923913578989232760231013162049633775977185035225476264982647034036899037223270617098252655763373628507220832752943251984766986900672059875849577449160742571256843432786114761239780484759237493155551453623411206139682912055385432311082727893475608570738810608337987711615547289685792211813327839914580094777305900974147282800111970978770533638868797092685012652072024211348198675058679081897856014017232327046045626804625092110694648070003026607680721272328310570176130107511554190430500442931662812531865877988470419233414983640072503670541148504610592141274918407259035934456559169841657160691720215451073560077923615900103042890511731481332070041443089136310080993395873317501706974805956443986976363096647073286101789377444406503314228054207073277580280074824863379380176290263121276273109494775961153063756984445968097483445381925493375881367722143306118044580965968521671324582679892891334866473908674996 >>> ((i-154)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((580207247369936827568198929472676278364459827170747861223063805903330084594996924275484630917702187752473220334635190486311875089446070901934835960742638733837000372430609930837153571616964353266670679229862733595131897699416482151504809553753792918113006636857817498845983521000671049185126068851443990523181513626661246452358348171006530119971557481628854156302528737595851399676482969258218559875092536217279224792362231429200692543129722870949961459571854044970503475555542002896667603113400347660404175436415183540858300930862397135303184530440355431844307046503912965609477829945847587715730714471487869842958677440313557878204420113982383231760324096646958972041504143242191392169133924171214406834555506979076756347762852451911623585667076185561420162227998649977230603181534906141539867982878479223350263191206855654565492189269155225611436024925075839500521693358101881226736169815635993954442214530328906268622139011394882972144528677045305032923572493311680952513735815825603785495940683382574632262276015998709810153940879565838526357548526335684545652817424253065117182322470280374742486633756544125034570724861094315529253942610358454939289519459858917075891574435232348504865538282860205428057456793321877928082054185471740012304832600574042466318760370438065536536236349383006554366882833588812164706613603486688845913733528868257878101070913430477109650938941587652070409678753700008025569157220894406244976372383220755158931139985094725263946665955647839315012065129706940187512949857423248956905932914891249262166740689549713600783347850016491685077777788302753819600086918803282714884182984883974624421560113151071643485950290763451151037392954833651656831267685169566400551842303593379819160004935403452746281999203403540757599364858824815508511063202092746855867971591133504706487851427205276729875538534607463303282247551576593760039464340260158898839126702369870410467004145364265247998612388075711378065783293698076879722733834769850721362462981530310258445730640094476068442212455456667429963432114489945189610044011209210869424434855282208707369602850125459674606102274084881354146854724979213785744369465609678303943667586091216396985241892827087402363313588111400745233303547588937835926184182408577392669886251131618196823220879077155480788319874284895924144523893332911495852936016099010325367248103387422117035393395481639142999168974360640070548325887135462890712334833492285157028862114203319122068613119154597731802444848560967909747307828477602219780298277799436395791542982243492247180557870601189033465016887832597778645532393592936686669851958910755897760798435098520833162923499214467470483371935961597275173731628787596073926345349148605746575888718112514921110846376571278381719085629102304802212347313172003351430213099081966818171294766658199070075592058985888302099861051201964836093412636347518290665990556403191424670101618684602327963368953631293579957745022526514505078986513115876087982507534275967149788619244553925659164774021301996926619002119597598687278577264307393835995261282443661745854983609123524582996270387823591659307839802783968824529009853234628310565065109832594912533653200907407237752299164936255418624311184685883413058526804113295673938905172493929648482776376500077657697914226620830853811921431004878349876501573402890000589035510519914626359153020001332778493315794236172453740189702810505378243423047985052694244889122795160182470502425387037208872526515957511436566370156933671918990678796161701487594558952247884705386536053218170362447839976817719643621388653438283564969290721879637830544763017566443542114278898557925038638606798759164102899867940 >>> ((i-192)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511)) else (bif Nat.ble i 269 then ((276626817871872590159522896711103122479018748278811185338559963333822021521998041055230390629649522786069644023147555823484634278926214631911254635228671848676463648350089059354540553337355503066228470957478490044986711309387038815548709978128171249782077748617542420614855689952638276874672978630965372188997240103466986901560560153750235136390697449102168084288576492945276330281827178213940763070240492918483759215422423661523086928545498778326312279319205252211585485715120455743826230520144059684986629482808300921361272741846701772082810203662068603269193295146184937246912870541558682926299314247149966403647339402857626599040553440483906467851340346380353604084508471905841641231178221424437405131514822181935301043904821698734998697878639757775624335442170993931115164469371259525632376596928371842523160950084229592276727932581438844886914962022228418401848522840455872630577577251781885158278690687886994862266835491945737776077740442661354095405325175273710086138155621512788998287469096285554010725038356168062366801320428285317994564962647454669888237878608378672241665304155980883681419479149892182408188629836188645425689192674354644945183581864036390556501940382958622954984488162506988692536625618113305543591271746677304266824152805248123031721358926160420715477580741623159346551643394773269813392265823706735856428662528474822499269994941394377271810387792061032712976736641479828377085910161780875993541222770439933314719396140680604975500579166565998827813899302498343760374048046642080032122241831804073411346778754624488612794798963501530934991454293431187788715048079517546796065792515269348150607004871298088988180007469231324413662466721694771786527715721293536133247302666103562984282945933182232878826509209117388571500966080303470936031768012720972898472774835550402872064903596868325030931597527067441920116414994103791820396516764810062871149797792022984212230297028415695113525723049001861201667396429109977955456083677988508885146135979951471917912733482906787331046104243275449201119677615687149870068439020455477400212182054539495351206549442919394351568924362553192101429994111038515675644098961726445123012508551277353766371424535548228153716510045554736860359323463887317375164243040032997898953437678639445555672704907625509774114879510765640389781534422344115126970526478568237011782755251486697109401031100743153653487326928935501077613029344645237239528366765047715146898012154840796488132489932147109755994507454316897361907603157455333521557978624119694397152563162716673875720990746464951842563260534795480773029510366938251559492663749565812914061122371339819140419967763384318675635068597757241887000317566204472022862496921980612890465442945474605688078854533890853971036103027319335423323624223435044497270776277102424182147037052227681582237008895588896929255449124855534216954549192960286294619074060706429320083401254972737748917819180552190052617971011052851803669213724698444190907718601583916682495173658539587998303116744752078626253678648241075659818381146405676839817802703256698989909947644838726019861403063913239264550713903083352646678588990798182692484157695537696128679044433072817488981592425694370815213478654687867265406785380481226711473318998340026423468780934343634365431366982820221713163273177336327584541757005826895904924395518987499387557074396474727131101995350379915962553164713245985018646070571491393583654580423840022970386772328175537831464712243101456215223525998350449256391737028609677122774237721615961209008597670111461218766653175999799034052784731229946320118935360627563580667470799673384911597456474799934307369171299 >>> ((i-231)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((872342664496220961955697624540558767787177093915194748074202883545869077195744247464798032623822663672830037920098319243884946952688667550218312180516588626511206067751512224497728297173010785748343005528982606718009355481312803705266665009403630893868277572866250974337346480852672721449253518917696982081609971647591865827214507905414032913416540969390282215607324417939661841516262047001657824332792490313772656877929933338455599562652227633307512006568394752952421894814880990421440098444476017408720604745923126417631943919796233416305242098657913628170269618484916621706952497349069212086638845460913509004536242543325785482370184728826707620130983948411469170855500211383241838978637152600132863876623216238636026539243648764578373504721814350124648170804460784131039599210988922898098948045842373533203623474161028323177355121750997152764787178551045772767550168288355658568681989896056921928366449501385266331201698510731831032450704561529083661374245002317233796320059811936935663883207637151657489833868377915794139906831396496028546430947194064604905382944197618079477606215839988191616370253036528860119226011063319871777747120238184279462608926832443469531188161699237398278193062270976247584117574399782154806269328635577751870898326977411154231740032308359066094534449982879239629079919261514820327855214472930563886188296007048056196654558278609046447996701050780562960868901343448473082728897300362096781745987676956239165219142052833830454646598277057708755269804390705518286819282050898348492251586740447477155952591141967496408711126523151577352658300939832301235117599282096396020229696305672688465550205623295547580883859871236031051082320369225305311175490348010973059038969957912970380762564012162228813186468775196241576742225958683257917982520374631105808711575357153139258449257723482567617289837737086208892994866271316490552197034002132613633653006561360992360488807381895070866462906507962957629567437456218582222344074149383185699220606255036661240901682398129630228958004983761244636700803825808795651008627163759797504073570283541657367875247785385747692933090265574598469497750788162158182101019586415195244908229486022065084832894196221446054073102198034316737836949152200342273829320822885379563736642766643382452444978692321624413568884287256092967195491665559688760902032325983859731660713448087766869487821490600350716930438474616516701154380499860599334663737744262429217047803203966420128245097573323709027754686101879135158873442902324241702947159577822222516186819698261089294568429754959999962542474224229908351240171401671912514908842538365600719031992493674940593504731056549707385329897186871651553672608668659950676529273784510101905452533046779833375773308688431598466553617330907417858874694378357960927676685747235377765463380571270533675694040741005233358253289843737387920018685974291213077265623640180438144175423493024659192966090028201760171091840705464937447525408324029247928250191726494573367387044216665636868844396950188241276009886126291706449538803435465087201665232012440501296256709547583585281130200770625541005286887897003503664461228073389570137148882216331025396761153890938215100708018291424549859695118817929744290891306928183859238242814301727312927356630114585563268011430964331344149350944682758506518594444558636477829886059156719470859850399331606297169299287397465560825672748879820024961564365504284706407437389078230784736092241452043193254167670966256498434334482906633408168871855631085684770395759112101870022056431462558374588487240459253213285691735872295890245043781394647817356306083197324518881903698286509707984109722 >>> ((i-270)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511)))) else (bif Nat.ble i 148 then (bif Nat.ble i 73 then (bif Nat.ble i 36 then ((6661208575495595264898124982152621653344176196293968617834949519142381198592491834109013174514203788950891467109227821461929193279333667912138470514505993625929289162333190813446439222385978662489183159082817430947522596745304139163179641266290728273132237952574060815469929239102367522978041173338780231667307979498970907466236082902142547097986100692122422707440018815339424075245483838238930031450736550155828507690254451492704158189263822740374335623580932868232063914886032286542534196595020595537570566343245108634442643969699022494081672397251164364304579648855493201105130314775997818568782699395796222097067620799364084699735902458332157997801225677344492131419619224481332607348105005863524152126843987981125310509732599957029430841610560300913087765238271248095010910734100381055560489499743589874295202323157166269026159572838264158879243210193643564929558281551319026102787738726542460266007981407400618554193186137384311599793572021344385207005094343821193247034281362018680141444139661492888296443390849103928975248073788067349758439798672184285645527349428679539012945913459216009759095507701950267278328057392609419657361689223889561518362053389204827661885143363335480934577156580156797852891311679871167325728465283674939312915143064175228360720443446668649980364023782870618911256934380984763544047978706771250487467498714866129060349313622271625030140234915297522067459767562724593018004393908353595755865618464323214908543093518848478478405183873420186908786798884155432985630652554628099150590894273636010001777789933742115870198029433692820901793789491066822979015932623078581950798138286559163573466168161468245185939437447988391869766243353747616281065587398519492196638551146431189032876664679875732020258214663819700421393100471822617220749761880780975409993819366348859978478773288105640674043445755922029807270973156922256426750179935820111829209270816601251419286611518177909744247619298722485580208383596864241163656051061972036681676165125345005132410139735589694796522193166498735747352163582490009763891422980152451048457384166947301730997190923939814840516052958066876738182777482369596918965382224911250747676162083472012911035207896556895789321687172690064306699771860488072404645364077184809520546851197283327101994660332909851626237547948802749169999323101599811034546310486943802984437245314991449375380840307627229190582025982463325309116236245565649266911943644716135260895351969850593427561461460506877136205304946637011400106140409571747270822195392431648829920424800838747205126624834417341651901442145489210100509340277069322895869136937415388576551263213139645870627783213146234156857637675516068805589706582200965225697419405437216242272185044730659247381226226307008269775661173684193406756722256216319371950757752902773859371451631442261048900804488716394399500941736007960571725315653572114203280950367092607268971684162868928727600570017853097822799453023378443462823251446738185141155652356165501084644783971960387210214624005475649877634151108442842519565350850176903141686181818914433010427537835339311769985888419141831212661096035143712192972554152140091864279917277658863596512477438990710172662867691858120872214596556022356419809567257540330412319285762241007129613405023252863140908551916241470986875031518901561337606906547252937883128995928475621654528 >>> ((i-0)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) else ((13617545919031520746278419874481406694310747670783101926617729778889125862694642500679292708490193400653879130037997658288407813645038576297450895581975761218367584807329605376116495131882851587451727033084168514723224161767655489116197279694355206817822793366834919656262281491730015441069630664349073829006186605442599424206177532409795392349794604689513328589147851678910636407323750609805255483960771719784035098364625068717942296102594861259478708472772934045283819476301719076468381857805898310481845507999331423810156107830084278645979440672611365464156948451712324743922945472507448688170503772786415130055738166067870025881689634147524464164492756853276192535931087688987533056146477514548508747959554487819446501683968475099531798282995163290037530572766792628095598955492286675671524117290100006376605786851573442217809164814245142289222958132527021879916240222461033827255565036569115909393254586662457348775969139593570438832900448047634689806316406028820688629424832242855756548736878422634256156288882658724442337907002298477609846399536131015539563913837905291033259400727157189567722600541200284232274052833192910133930394911471439528279443883195506445713762908827599219121901460047782514524152019146995018013207803703546091738882634497173651488565979007531289103921515311776459586679235553675189941714068014433778429768464460012947924841684798777333284442721991621412425863305257273904523521760289497107165479856386370843422692859501636033330298395593044038102576888507921220935793569798386007203270467308624610104668385418558870099935286081981068635750139342270135835853816410463066251643939229275226055144526548958530460884716227573945420608343257520559312825821920590637678422040218112431583044256323458681016275682853057921901729383338919279217594617274577288754305115988829910947123458495400944597915888216237177252176131156428702012710300771960461491904609280124209301662296210879308624924345514178814654238050241955528120605221438091823994202387765157481289290087741662670199077435224414643676961558883471303978970101218727049308166192088991560764416898229131463545597044414937493646496806157526867650908573487634997815971248229702650849938705025980999094359071251557235400812307943591975150021115352037499839189267197956981460444006090839822416674762537976867289430280455939821391796870713142907012851162282271011938310566535265992041450520925709216643305760928818964051868279195045648677307096846787170883963009457081321515429783409652686531087453392566589677676138757587746864482857406002753726244797865634760846502656772236501819348378570907342248883592017229577752611335472646346990292185842233433078031348617345865071145586799122616147506584725641210256674394671010140046763635421071518359392971347089612883140955900928682922654008377700844390582823562125272546905502525240868753874485276812173061734803100682924903526390828176657311829887867114045256037938300121424185531005523282263859003796184375402687943462919265210360237576695342119130555671586149844434752253243450290163428277313867477630819513350762293160184848240917331222934846171492096717595490607898065442361543943831425209795142077085444663298766620132091969022215108941642688739286582784933054803552455486942669536364946342682397314449454482516800127097673018063678455382549158155435507814733651639920246227645252634480214016 >>> ((i-37)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343)) else (bif Nat.ble i 110 then ((6864889138151119969255893030697264350643396191501537661463220890836877104621657544688423341370782350406555805082643456638677321130014660825421551911780205196059453960864054309809311563618004530028903021163812056754680001648870872999340122740091362396407205489834255414918528702163346215606655931736003071581356919984534588703674157073073231939669267586858492337253518582453983051532142522685328953733349377657039084813713924934380961962282864224990828739649159538778915240979885850785960883360777186021046221146072619070171476290124529021354027629873797200792902800088955710755524767832921005526439933589127793727206651564000711664596921795893529702960630417917833479453920567817178484948114451647683837604863754583385691489509070229089079108367619426999694984932761095428575631889792766662772988947483976948819928907055174571739170080952466880532622805442532588912526313736336711506193677491036079893697498825663075412636766788530953906898563160194595554170985122773292654052753978008140692249664665153969789829147450635476408235150065078048899478250225785738565489780346904652038953340083540066859937976602606667033723809729242528546182258721689145173742908653036751569842371151775152513885040036356912518980054541688847215166937953708726680196514725475029609449969402648858293483551195660173633283909340926479757169014274020981357427905565388300255512046662001502715292656323292802336209963390420052880968351514901210088030560616485361619491096464463370522694221217816108096996686003490387045521213278684978688883695612806524817724669266008859188776218585035522357513908117015853764628016450321761090715132827651232498986381880052052212718671595203324541709054994631633921438160686470271393421537261981262965112910779832658952592669360131657778133172219704778554047196769540884423832176459838091925876948916123784089477042447915334651101077725562325753992564971734029181998650709316731199301292449569070837716967996885206066026938154890468272603420538427513747599840207679003254068255812452352335886192586237110634245206011609636639161349817197118103604371042997680040725058185017845356255075496674147063994457573684949850376148409982402625506277310824789584522003527264845741127268275874411786853358456645962812995316671617279401205298474419759757818224432938852676840220939503284765317342751844076482432986079940961900491113058462130032269894413856381376442106803324842373719981232356064482233084724201756082221683994590131292053985443091132893816453363075936209373873630928442608423941091268724141803606889458201794757756574978751113008240491920225432538057093755987679807539567324517693277755473592736889476219981179501122404578631240213142636782985423961537872928062322317555460153748577426240110657439317703843270126577670417193388482932189725696292404448408882293985746810846226572073609743231465276037913076332447571720195842531265114096437909633084289361890728614543686141339722083248832486806121256513953484179579644174383094638741827022434199384276618812763898616110116377103488868056002561355886049804574380550939638771046424613438081633490271535039608525650243398224802289857520553539703185862475267061815156873198299410041879927467774372149625643133030493124732714593259817672461411024755656131819832869213388212744688541785169047909798193012997458409517220594946349225702303167035100949237697352016338 >>> ((i-74)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) else ((5849025733264598846532821782174114380043081860592517727113948599146375921243090641571701406299007608153039874756890750056147444401619810163215102365931570631229537865957023834503825436809294064786690208868168273027004021271699835305897943653025086374890594582513702410774025768220596193239041212634237185414368745262646058733105809789765945493687423119024903325872283603571697857611612116941806417574420820257493914543355582364118320697974022254864444882306481193578709668268235714974952712035405067929199981354028549005983776705963016087319586627229371316970340860808950171161266350916026106583444827855817344054302619696508477242238941890491814717316048874223582360310224934741652745216563447247649285805573248790598785802868028383544412804348820037984407339486639122372422408973364711521288251974802052574951712110684431041684854551477045954697205440090516621887337536312965140576022736144449733479074096270988084285957162601490051641253750542131714483537104557385963338185468639658580818429580452038505476611179380615112132875447077204537271647721776393455846238765419285342995972335768495187000434445231862377198460316005071690347368492676861036260929843262241782882735314355287338358268570670317624125343243866566290310348239667146877291279125932925980429904811383669886860949846079788326266925278014756482519120745701139706724376499953545104578286363829484905889820685098308555571482537258444207448953385653798374781459609720928569205216839106357582575661545806264138440186377331223099720982652883776038713917811454131925211158224083539124280671006260617691533084684030571161912212763172486865896803186836659739766181614793984869896590962918563358377417254929877842731839671019146857701854472658021943098889249223439670605590985642861034678874523339271170771433304162500079958413230138696858983277462904346288501639087863502846309757157514336776909204869617693645951268525382813925348738433470239797474616648474249011257012749067564329029487807103079400310975332999824251315304487725504835453352617436504462975426545630158252040587138623750411347171879461043284978707854613621508150436380390982301778645163516657188348096955505617069704700933056989674190961935196613863764552987543774077831452318049724958596216059858965613978742774630173436940079728587782597950343114132930712808692829358830905654431977325043726214641392601959594151809262380995996168796029361289605292259541416395079192651861238388201985544276311108438854710165281715331511223164511877273283310086834283608662427616081994457601335780795371653287551468955159179986217887245147049667666230392752974865493737352493967708101970332129631756607874383233882695505273097365970991327423976666813715709446945969077558268618982643925200210621629573187543602935053627097701911660656048914278258851902083750320961941928681912783801457702454833405734605690822981205719592264888927051815623845131314120313946404153038099603255295606254536397138285315101683170001983582452689625800220907500211255559708509357754970249402410776104937357208772007428195184691905149449044560026005366514644053786695025141388984293427824618759841635160374216805140670683886149267516900324353627400407548624553976313248982647269741660588556934323722881233677822294642487947127395378374389319274682492373680109282105969485186184188692950016867968275011789901116742615048070910624075718898107012490291130243138578334498965087655069135044614116542234601795548543374230555149 >>> ((i-111)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343))) else (bif Nat.ble i 222 then (bif Nat.ble i 185 then ((4230426942447730607264815690851621133952209383297596429620175388514139778455992080499245517890082675679445595559320515820693635164081717930163347774768867118501534148063602788337535383955290424524174182945434869590589284694843074805794471885654833407080780968036044684566469678937880629861112037387943247933448143418796249688617512197090400664042198024386840307409723163827940685690812388762688362371855159654919953261171577050177321155503284708760139815569598193204472888318605146788335392831305032724900265919383899823081806600531727845586577836917576194806211474286418138897276034101143302883792872775932673287358976538558259275898260711395729611392218795429039652624599561559554262560386688144690110040948207765394322317362589930156446174617272148436413358206996290495851429169794076749785977283133532931768850364731138776422722691569836410500813156431752096238760077900869768579905713816311731826590275914111413464365844322538666181689050010836229014016551858796169939447755859673662711850939657317360923395430224744293513187266393547595400021844511240767603316690870165613523692674486178835646055015494078749585164499327141417165229408032374363328503558423025378245309868148666331929639478035330439924544785142062174923815535182451554530386122942151900828587995953794103999266597643686191525244458213570821160184272156749683660678758120931161500604953618648239966154827274172217004378322693537277067623754738715515489589600281083156537786148334090565259176588049655960733360335148423649260082277363125897560601124030960034139329394240381588515098668036941995621965702010314512596268914960082975661520118781322983436362326679798502801498258994741958403902683753505022091898022243131999125474109189284788163184838049577904275606916626752410954432997937694539884750241409169523349606466296601039532180026648500948483160216014764203660616673753916446795130531022696746716686272305315686497378038860385565228053887427521454344345375575678535925171578853640639168115332466713367048448348289496431242071651443827698862037371304838653926103902762829524403420784542673180285641111143027822128321498994224615516824865035893288322251987596089968986308362537480026192725554921385263101613256303650476770542384579712124448008450201355788075410415813263577601747618985526956451627333252805332514458066162555138483449037745381552099934127663561530608001642401227029035962115553982553071101036610434225301103889406594172153482094661093291962728471186148873577047063639336435082447702747947996884359892355527132503975636622834216049216697294703464471486857944073149777483224582295572117019472144965055458458758071111577420685676105639057575162044864507659540623930745274489461106652069823892230828567684726867134019754677663389719374814421464665634361187833792440032038853223169457104774454157805893066332325822693933037987352305878195269091523894192300257876239741976939337702493241402735357506020832629350745352389183901070712158111608376943451923422664397724911878199755141341962081101692263040083300543778533543332175866851678488929059852652234723859414843503510323708382785487082266922530254836629296645174808388127799177702544152766883384400060521664132136935621605995799130679256615026437252175091520297004032948375913516819412709224657167461462567822125911552043080783205380639699731952996941780884182854417476567081426 >>> ((i-149)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) else ((135194186893019359198801959989505529886648178032418254636548187720842232341960992270636396371958882974637834508890328586483426854356292269112029948800886227097406208934149200480237444484444868281505737819006660077831152058526727026988142576137426987466465693006720607163776854654377852385765500825418033642519204141818358712811846374295211055877169763519178861611237322949784055835398613334545711575519823739888080972573884630757141182387717490170199158752166639402994945873752150610339289930253431796631111698399432485256748587987033370465397406846192063571066374937725618335478248541383292966407096840696492928016688602249081577235819499106690210040403180507435503394443148416090945862972844380086164312566252511493868400896483396029607773560763015686418669595957197922539686242965632649449501828122780418124891169372529236239529511127769680514335878643661305792666973369795244871850622736328506502090949779715541184588900461663176266612571295927896311684154488398851573895929976707712579451197016865757322582354368321537781707648297794410295188436869979093285985661125788944235698990647387114846161266906866584955563808593144351895528390070240348690940911626272135125499363948575183296507490232798088868080156437150516768148821517710484543095038881159423579165793339296026920154751017670600043251574461452111721239480908405409246262761895898042339682556624899214460582200002925771468307183877740792151736460491973237836240428281518162790335379627143692073178053755903933547677577209430024071279220471851742974529740520471819367552414819085691977588935934574002128773275408784138573527235145561329098226118881902184947403938692030396895847586017384499159836393321977511469721441575782991913325243071916287996171831748277360064843850307279174610798165173305672846832651060373521120712745830591775776042074507653566378949551114562410372644991068286712654489656941492863827472348377640253894208592723688781622975767068983110355421233849914403203520295005348109918055254481849407597627266481765366070587397992375565835378786857074579289505379740467067654632934736092940895185425913851230626123909762932753538057606862336593004838125400684357937885685428519761910892034670641965665703322172089677082012269118843437220919234070674581745422099259048922047261586527878057395918073347746666058106527379495456376038791764421562125939810899263125576290597594019061659528835648667139365079017204932847406799825186173623057213761565628045750470860682631231493874403166830848299088723776111328962632033895602627246318676745358622643972134452126577072823438394728901550058392233099821980223798528027290097356511667048490045742189594359852524787102228139572186159118985687385626089008054020483255670254578500385734385253364607213759802919210210580218971374172042618630228938416017197136548809589725576731151006750171737663617087738034484889286522913380809649151725326722285957059125672968871187878692580218364547123182566708874809459625933520192297356292887451469084211124095937869062794459556033112560020280717492906426544742230454429023422292531319046123126111041880915761285091239954772491370809325437370178549864726318219702293262852909565648140261478711853293599619708436644752004268146714098386149918194315420550571698176182302617667046491762922397892547284913879974657626055933991342345974766120447902471630082463497112840447 >>> ((i-186)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343)) else (bif Nat.ble i 259 then ((12007094342957712080209235318301304489726014212076669210630396005331743160032763046159951108748276788263662073284009765324917599098773869809307941391981316206142363551725322733357832954165602887022285042137172587724203375922268759047473513176438931397505257281512693279527556070678528117266192153272479668861315879805300562580756188434485626214386017321124355882566342204545723626225812029781584608892431617566080293592290309475046222224903569071186840743219645852035121520018806334298296499846366684748723224292622132208073863482539215190996117083396901428040481535321748941123836385523553436793476174819647196286810837459861072321034553758915279887549468673467336757884210923870070607511838240427591821010878068385518487413668096142625063254471932458401916795191895146937628070377765640711488156403197804668250061497937420586938442186305195026107395697530749430914183368304529323954402995438171713576904648803117388521041771739308789683556082345067705670153971913589125948967418109044202855916112189733830726775036818691647581531692383816368597366872291707484864414574727099498571149611581132918923295487067307608744926359373759315608217172858548219557913769457125964494740156464256906615065524003527348571162481114921250397525377385226208916213433401430605333704170691156518158659354675282206441812758463934747377401526074950810500193382122737288971145854725391613903527901958266006711049339133581298930839631100473393119607979276405479529523147853497307080367157181852300013525787254543133754532135211544837003064758787325277385033250995666418109902245378466528340926306200207693845337164900788676990605604117996241367785495565119407225989194881624973197359817439471861706407982691514946686559454552242420115475311378381348960968892952055769029573974856857642886319405149324623540375843040427536148222020761194676600421280902806222075625056176762447785076000984128257752526813834725442655612172312551822301653158285845201173585416285888356044995001643706919254380637669571899572352808619052302434992701636171508803889213689481333450033430915959805585637749580558830430767195078810077591857313737862697911850891224431721122030071268645749250992597382414089180054546673761140311163895261532017530187878962449245392721456578917905582092705517233427226159058178608450597062044539901016813002833030353680497460324773110163899157273511872306755499262097062094007828402877390916290215922663345099329850670837719935535215337489139572180409843231387569539732259246247986490272719257746636039662179561525890166402558019699446632812023725393122346140476786194546804703258520804691265370429562200293216332703764605019854096652688451931185027749974228485536457779814333853457818891405870794973851442225166006464859766295373172238474962532060078138378013018788050813907241508371087586866534828409332682266616435015494191622125794893342362880599894374791650360966373081466034750645072746348135102414455273174679964787506719897107918752778511655307944675007355929895596728289963207089688128898337691012782908703121933754366148096529440708390366712249074048494838381875763017132706002480620002566327175007673878081402407597877163126145774050809603236317492206190366526621955144908199430164167612259642122182560932372595224559032270567214943598892019285287181844777674322416737789658543653797837150788261161397032470305 >>> ((i-223)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) else ((40232454980699155800680753097635409385255566628958802265204288254769829452113298089332690960195745323343367220797468409343334582707853031021320811554345227449845100014069939239621440876380448164321393075777440319192853803199186458863030273084051299430089830648451316047679601887358072360859391487982637541450838718871182597567641981988271480394977213328864613106301314362502530387932992466824500133821336252894428892446644507657539005516161355729499178226921664002305491065298692661299142269481523090255509116943401766815383282403919388700760911953437100269373657104762608297669565397858598597373117453407604468741549061443903108401413075598649316309941716496717230194244447937749568278538654144118823666299561828062841333183919175504402619216034368128287256031745686681285061860433872011965950424799213844449758394723876948655220607314845529081258715223034515232539729765826327252744790937340952663515225260985790693023096834719566011536733810736893594956705899417269133350953583769191243293014458673130603779832205932351539657090428529808565349975861683907369592413071723351495198218173399829919524453244608414597424579693126761478230247954218277898356777399119348103537955511206743759609984747226558865569507234258422121848575785685697438897641520039463414624375273135944722109300121032323164204182407865672679371263128049168962799183080507737402278126353818929516317769549945051416006838828887890365025818365606721247091191851923142063760834133396004658688921519467176979037241073439730089718273606857497980812019926451848788349243658990095913555070186643600502589563790092289561370672863890823889165429975632726438730253953837700535217710944252376477403931638406070279088304806535727097449777195520827060774597604431613055477719613239734767963070919289201499806960145699508595397706052858753476758570797044827558928544491433914595049548874261461168960226453886611914944884006912432500831945596496016343670600748511562776603366902475452790261473600132948693475994454370451565101302193750340536810816730780841748444760327664178757105034981990098406443905927361093645724488910661636697168930309653916723387254806417171763388665115100005254970105052865958619540187092731355812116518606586056948012676121822863889426500395767138280010617418027356595217979718838821744110445188297339825938593534589219603394183661207194528363262653854599161563073323262687239275771168784543333977573482470226539227664576596014211574373081293978908780796690483112726132154270314385050748059619472169138246361042445276630755766300008278573924644834780381349897095372855095384556111364096044457618129295598750354405346702765560271509407828656156695552620657906231731875307237446143612359834166627338751237257207702246503147443707983454651396800119964970818149808057003254468229655619402316404885027174370145300821244618738722955268754917200373265372961195212244476775616320411628891391334829439498914885436221063536104066022931444780717161601156040940051833570336787624373114394844204772604448320894450311492334992320988283826655891863709260011991096938703821766330843829326248151121910083501648944525816688969110534193448759636716909053578908417637156404184209836989968042852257619424203967563554197269520886577097145953756772518209985717398968679883079045114924185918218989438101557257255536952869879037514813578347867621753372740779334929171573630802451254226803706233583402168206409658339507112060188565383168 >>> ((i-260)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343)))))
private def fPresence (k i : ℕ) : ℕ := (bif k == 0 then ((21480507824871304990525804276157311825768608701026234297294482379524831278614680491180456529126723617965826494702381744800911871246620771391480818376450447558173179268483930431588120538177282942465458555521419899732742934058492906275028713130810070526167357618761816163435562122587113359397888560571196917091369433901257179642325234105907807189953170482265193165860129913021949198566728491928014248154554448648932284221377513693956724933535901719253182474274564698394674245134210456253545751401146164588219836813209117221433304521935433587299073110322629287980556143315225193676592167574902769632025327352430859074223687209841235015536631665254057648088731346307543064311957353683867263011070136397744693570419686482520881510165145809798807705334751311719360851594747214886340765773527968297823440875053452788398323730760710979322044549520196293934132245487056481868049472143001985643802079439739591787975627794450868140401306164944041280897092180390684169022026060184228711285988715280111283602589751227959069574538875920915543179514932979656690757081068949051644393691154856377359821200709554969755017910053661416901077694607238985010891831040892561390800508254722749578879007550848594609254128524215765357929871205179015645554254274324222236964686266981180373764301923387006895992441442265137520431779810218526812623017948716478924845004039340440102562966552881205162092447772673788508038842730838998200361489680289406123646700850641351346887486372510480851735313472994636737598795795329585127717124546232740027283232231780127439784024191627020250859690387061816060133330972568152123224617182882912499855812243776701994024999659326156542676738010417887089715567296788459096780935017305396586091872130908897745652980755122259351852218892178687622052205966446362472414249406833351966015352349647001152869893528347664625271095294429691104540266272565230517835102975741004715957922051724590965058579396586093524117258661020060334442965993827661386945784625550770555474238986091648383179807593332087282933368736246128619554774965259114072559787888995991392026856303113226343260715193683046751964977371785689590743445052649998501859092043035216418076370333093373408156872314208934263179398989763966825340585001292312846625826458670994084502254029126034547459968714337048182942482912083094546663709860427802087578905689992077809745715166531152910190269081875749959575482010271871628111482885631807658004674890346520446507126972480484026262166276351948199916025054147139955253107519319153499308453475130462989734130099680601172930520574487059474099659203954527468552283058391022441263069050662704596929231427960083157404962803393123841227030458121413029847265618965998406385408237736450162770630692165480432845188672553111080892000447596992905158763166476162883610314626142226989604522688512 >>> ((i-0)*265)) &&& 59285549689505892056868344324448208820874232148807968788202283012051522375647231) else bif k == 1 then ((8344543590885736099170352746017013649453252135232487087450819269894897256677329177994510384344517546918795203616735307749267610069789482628286182111508741672575562645547254338074710115372758910966031102026885112185948151431892450141396280442858607015110345544003025180338518845008592018093278674350228159834353712016981484268788901082815475793059458978190655526304405023314768723974190209622564774309080893583436287455393494199101613849246877564963842101874280590407621132306043522266717536445481539543748707687665663485585082122165239320301537725980570415627854669190860352256645223131739787324670554210725717887117799796244557858174958556128935846843765171546556682979866667308361662251272396031700159267926494695975899080572288716051216871519537589918515016113619654090249939054356553030745261374485112416801981082089978710231633614543677158446148771858624831457290426023552153850911609752722811481388948324935607090273043647407181256076806229570945136096591255332028389482813100786461694455346314391496745964299780863045780682536811628353359693860439740299828843556991101914457999136909347471745591474028267868947442120891678524543869335732201909079854654973431938252503999424194658079012761428086146974046943933970921325430120756141340995430409251235865519260710118710152331487323354145578696379870709193305758087986008431810755295833073506127666314375837398890714115708706246996012697839496930933481585491592417262163836335606549852631355766554565873417596603830106237213439258952509474789127789394466727863816381715455176492796521733148310595769726864932528709435147705522699905193594058956968647544277871366784384014076703447128879103255675207157640902078280946501387392505823897042676128436576063919134761981351085282181651674298333260130386178018640366441977235935905265441129633329771429984149688469703396096255286033616684135596634733398885499752684302991974885989027242930996227260214075622006847320430827231527570752698501504222221974870032400241442306485304030717428070870787905765386959430762718955919382918860472131543333249996534665975849794495438099029857060325586582344723909364851338085786781955639296687307909856360743724025230927297717926979697576138913070991520111139887187800371132377515384803919134720 >>> ((i-0)*212)) &&& 6582018229284824168619876730229402019930943462534319453394436095) else ((148920089051868393130783446864089630134435821780652327038839947835024444506390527875555691367202728918963273586433715189742375240160059123780020127899114696064785827471743199559792486869640968431633812366777113970691807248172829360712606350216667858956055095634058361627822153064154975274767018972941215620581742342140208256287603729871663125014104518325639323424173145389346998492755357733146783860499600762095055402615055341823559356572842280162071641038279601837695600825816663727986677377388690030357510569428707935361686375792072401976649977111558872253245523979639662427488897252606894395743121897142436440988842570942248042521154325435089742224785128231957385583149567944147350988269403113463011813055803289344385890124854905155360846752580408068580102883754060819754426813978118461123350391023878557805561426344315505110653608959483872430210208466792913443010060609159195461311817679398360955792855192736928355398423491595358100589509186030788445522518114404944852561789845467745243961475185059804494419118151475602978820202666522675480645527234119278111579640459415348107891474383572376281952223684561164009626541690846835112286123450067203443195230414808187243321079585640227660221819510866696300701381544523193701144330008900143330171188851501526693645013244975123885906760700864092136524259647606044133000146789439944169719459095239887428551377957262211942704702364400564765377520259135048332792035796371948403616485420561798060671358166824209318034933509098362289692379923262132731579161554961419713867751502065491751599568142724990203778747463358783393575631845181317378532016475100500429774422563862453506059235384118837408813593229717565685429426122549916588947638868723385663925053718507551024855999698158689346877334635144471245515780280495085656722974144518122909211049589085735604189802836495219940218482253666785008806526562661047867979119057145298226438756161854911492521747218918824216986163599999698851073222968122236838353975681451463079476657330132371630772473961970479182901328124763999440451987774869096802699806615025773588989271870853446086363213761740422613255607859351182698220980289614216213533576650962530258856255886270676957646270124451296781831666498148763678130369743688152875276360297715173931244654200509956095 >>> ((i-0)*214)) &&& 26328072917139296674479506920917608079723773850137277813577744383))
private def pPresence (k i : ℕ) : ℕ := (bif k == 0 then ((0 >>> ((i-0)*0)) &&& 0) else bif k == 1 then ((828395759155696343383820188448400152918118179290762430704239866851534296569208813651684170576695867604951454488057340281246002092343780800110079511757874269093377045934420408964683051312248455090585933722803708534247878953433886345678325681234485359363304214647316140147190127322132802948880366903039894672181956447803968049309089252611801004240156721105496848342994046073655604099183379088824434664872328255323814402292359954140766227771045433253603553733676071945215642393872856198609059354892997745176551611943128699310297911986468622674523673677061128125693868106996592879141681339404264756410876391141066411363778990340913981818138379635286150370933890995944499696160177744445858271873538821943512766371125066803943898034045410783267159519569693595974988386903433731181825909783778209066737426901383800538234262324255031581119568526703176155397097602591210833636592596768245447284952422789929949568864555081977938276813996012593753486215197789545027161001550864687878994860062370807740572726176671423529464114373730786065345341181191120074979068323575718963510828127657621518828276182456667966610566057067686449014256278760898827864219962629455309207771066360637319155325245291957420951650184602606840324966082429267689413210580063389719966176914930861413214822017774475377267747436859123071496682278642879762338313627063400617753567137059109870491089472478035430457887069120213932613055563067163602345568865346169055479997291304271294408423862859842431174547728915383732828497359625163338812605682491734984068221068748624153981814803525738266273310835747331838925488364979401243357442077398715580422246305175526724146635355473670481772465350628120262083954389376900815528636972760441175012258316010927812346650606203398843741832215444857178626951338231163991967510850155569409490754086085421528160917080657072030533010593309472655430885904498582368285882489701471516338429136432272323623827336708519538358118906775565100630170047294267199813765064117637848904185092652833352711564500717366738284223631687675783667313544426518095715698007596416065032426257645150900269750101458783319349018215522699939893611810435362597342022827074464143130740223058820065963738040795609523655395465977089116529297522770688713872503146585548315426969148370998757451899091171286833404526795426784319278382155113259087974948173519589343756744602037641255949828724300222833639230867666403842456568108036186654664565483716017448926771735810867565375423619014778741414039527717468442299316984958522758140139703204218895558971989883131448418393673949681031652275162140385142644552068715386003564115900686133886216807509375294646419562809919921047775126609021017439720585760559030968362184550096775593053089648326438349063915377318919664049077790261493371795390716536317803135212549299627884963797021630046907442422364132073585535513177030319477573195940071966347699511108293170326946253218367716025762436179278122624436415495241271571922691780449384405124102982953749861117945227648411590107355579148974074740311120334865802331823775356055171484926259369873897341888880202840829087278736304878206550906162392708156698714821321087206055697246521148404070961914176735697795959969283625479235140187407749718221610199572942354015075571354814440113518107134272472734498816 >>> ((i-0)*309)) &&& 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) else ((158882532694047911350357548096675773649202833352912661657157771887947403907738525971922749443988766184830780323418738688338999402036540906566648904345881720847785204473044544790233688428860934032834213791366300315732144139420548524954979350562678913551088783602122114273061777790437729612527538777240878959152272565168175552546943444125820041792346883898245557203473713231975412730436593133257180641213788678794125925450589860353567608371424118045830969227075071126356586859616200831906545955373382058804504697687306560039798233122385065083592487191683803188424714927301306628995776335528357216499734693211436410374578710458176122316523272784890827872529180804247583734825368402782023273364089409958501257654315329222538283837435393934131559398150622106268933708845133100260024706132993175865090527885136391019760502732995337009715471363905076091900582607518859670875259173839953908230230977048876814607732776209601585831749866372393934002497374850834307732455326962353686516178624783121630853265968508558278824178937526526527314179671148445148770707025927866960783133282386663806543471166740998726272325821303325771612803989527727451619193257257878663019931456425513499872954031459315185487674156781396828259752817546017330574426165554608127720898629216297218573403565711708008920572489870705881270900992358935093276132271299623425822840757053206026751741159454281976855796032316196694950483711742010299525279696647570199960608100624847374827626317822201183454346889056163846915338751776549954383101275130147099398161016891167346616863729783985027800118654667813307352066490272608459741271772386696080923680430965485952727698372887612854483922248140022249122120639452291722633649822451530653053385235211450953995638931714743059990024685126089335132383002907733909858711623873880131345885676765468657126029339865042080260641960090663769552471225702654009595328818150547844919901355645496275250670063028899647054849591423302442034043291661175621676135362597524875362779242474195420289466202867208799051472024332680586186437034285562273031151066802059935255067146644374089028338177376346772929857677140213640350590552466073449207487995150310853685207214149447483140639764881775976536349725850279931922266422598393353227735977503047990246998644696107451826720058328772833587654317619372367054667798020135257736771360916597839027810500041678668090611219088138533280714769455720230473275334598634114620096601840558958466191046726388959133028790703161856317517106865802808701922956671746388012862846444361363633853471038137052513875120485227306786806976094766475027437882470208096188089549449379083268777420982136872029751861024534480830378790259521890715525254094610448371875130316891861349569428971778471919723633662269307362179921104307977180753941598302848452767206146361388556365491831982094506475115483686936765801363665784661654950286726331966012264869180768593317315853347444678897097043312927457783522229894107592961311001608190686542902764920125815840989277617083898575913381335978488670569988544517602032405152086026970687691980614339657110751575726641906052813632142609526934071640573123185253519449765749491822437707817794142207 >>> ((i-0)*298)) &&& 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343))

private def scan : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k+1, f => f k && scan k f

private def tally (n : ℕ) (pres : ℕ → ℕ) (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2^n-1, 0)
  | k+1 =>
    let t := tally n pres a k
    bif a.testBit k then
      let s := pres k
      let ns := (2^n-1) ^^^ s
      (t.1 &&& ns, (t.2 &&& ns) ||| (t.1 &&& s))
    else t

private def adj (n : ℕ) (pres : ℕ → ℕ) (a : ℕ) : ℕ :=
  let t := tally n pres a 36
  t.1 ||| t.2

set_option maxHeartbeats 0
set_option maxRecDepth 4096
private theorem valid : scan 3 (fun k =>
    scan (fcnt k) (fun i =>
      let a := fbits k i
      (adj (fcnt k) (fPresence k) a == ff k i) &&
      (adj (pcnt k) (pPresence k) a == fp k i) &&
      scan 36 (fun s => (fPresence k s).testBit i == a.testBit s)) &&
    scan (pcnt k) (fun i =>
      let a := pbits k i
      ((tally (pcnt k) (pPresence k) a 36).1 == pp k i) &&
      scan 36 (fun s => (pPresence k s).testBit i == a.testBit s))) = true := by decide +kernel

private theorem scan_get {n : ℕ} {f : ℕ → Bool} (h : scan n f = true) {i : ℕ}
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

private theorem ftable {k i : ℕ} (hk : k ≤ 2) (hi : i < fcnt k) :
    adj (fcnt k) (fPresence k) (fbits k i) = ff k i ∧
    adj (pcnt k) (pPresence k) (fbits k i) = fp k i ∧
    ∀ s : ℕ, s < 36 → (fPresence k s).testBit i = (fbits k i).testBit s := by
  have e := scan_get valid (i:=k) (by omega)
  rw [Bool.and_eq_true] at e
  have h := scan_get e.1 hi
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, fun s hs => beq_iff_eq.mp (scan_get h.2 hs)⟩

private theorem ptable {k i : ℕ} (hk : k ≤ 2) (hi : i < pcnt k) :
    (tally (pcnt k) (pPresence k) (pbits k i) 36).1 = pp k i ∧
    ∀ s : ℕ, s < 36 → (pPresence k s).testBit i = (pbits k i).testBit s := by
  have e := scan_get valid (i:=k) (by omega)
  rw [Bool.and_eq_true] at e
  have h := scan_get e.2 hi
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun s hs => beq_iff_eq.mp (scan_get h.2 hs)⟩

private def slot (x : Cell) := 6*x.1.val+x.2.val
private theorem tally_spec {n a b j : ℕ} {pres : ℕ → ℕ} (hj : j < n)
    (hp : ∀ s, s < 36 → (pres s).testBit j = b.testBit s) (k : ℕ) (hk : k ≤ 36) :
    let S := (cells a ∩ cells b).filter fun x => slot x < k
    let t := tally n pres a k
    (t.1.testBit j = true ↔ S.card = 0) ∧ (t.2.testBit j = true ↔ S.card = 1) := by
  have full : (2^n-1 : ℕ).testBit j = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
  induction k with
  | zero => simp [tally, full]
  | succ k ih =>
    specialize ih (by omega)
    let x : Cell := (⟨k/6, by omega⟩, ⟨k%6, by omega⟩)
    have sx : slot x = k := by simp [slot,x, Nat.div_add_mod]
    let S := (cells a ∩ cells b).filter fun x => slot x < k
    have hx : x ∉ S := by simp [S, sx]
    have hs : ((cells a ∩ cells b).filter fun x => slot x < k+1) =
        if x ∈ cells a ∩ cells b then insert x S else S := by
      ext y
      have h : slot y < k+1 ↔ y = x ∨ slot y < k := by
        rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
        unfold slot at sx ⊢
        omega
      split <;> simp only [S, mem_filter, mem_insert, h] <;> grind
    have he : x ∈ cells a ∩ cells b ↔ a.testBit k = true ∧ b.testBit k = true := by
      unfold slot at sx
      simp [cells,sx]
    specialize hp k (by omega)
    dsimp only
    rw [hs, tally]
    simp only [he]
    cases ha : a.testBit k <;> cases hb : b.testBit k <;>
      simp [hb, hp, full, card_insert_of_notMem hx, ih.1, ih.2] <;> simp [S]

private theorem adj_spec {n a b j : ℕ} {pres : ℕ → ℕ} (hj : j < n)
    (hp : ∀ s, s < 36 → (pres s).testBit j = b.testBit s) :
    ((adj n pres a).testBit j = true ↔ (cells a ∩ cells b).card ≤ 1) ∧
    ((tally n pres a 36).1.testBit j = true ↔ Disjoint (cells a) (cells b)) := by
  have h := tally_spec (a:=a) hj hp 36 le_rfl
  simp only [filter_true_of_mem (s := cells a ∩ cells b) (p := fun x => slot x < 36)
    (fun x _ => by unfold slot; omega)] at h
  constructor
  · simp only [adj, Nat.testBit_or, Bool.or_eq_true, h.1, h.2]; omega
  · rw [h.1, card_eq_zero, disjoint_iff_inter_eq_empty]

theorem ff_bit (k i j : ℕ) (hk : k ≤ 2) (hi : i < fcnt k) (hj : j < fcnt k) :
    (ff k i).testBit j = true ↔ (cells (fbits k i) ∩ cells (fbits k j)).card ≤ 1 := by
  rw [← (ftable hk hi).1]; exact (adj_spec hj (ftable hk hj).2.2).1

theorem fp_bit (k i j : ℕ) (hk : k ≤ 2) (hi : i < fcnt k) (hj : j < pcnt k) :
    (fp k i).testBit j = true ↔ (cells (fbits k i) ∩ cells (pbits k j)).card ≤ 1 := by
  rw [← (ftable hk hi).2.1]; exact (adj_spec hj (ptable hk hj).2).1

theorem pp_bit (k i j : ℕ) (hk : k ≤ 2) (hi : i < pcnt k) (hj : j < pcnt k) :
    (pp k i).testBit j = true ↔ Disjoint (cells (pbits k i)) (cells (pbits k j)) := by
  rw [← (ptable hk hi).1]; exact (adj_spec hj (ptable hk hj).2).2

#print axioms ff_bit
#print axioms fp_bit
#print axioms pp_bit
end P33

end

section
-- DualLead33

namespace P33
def lead (k i : ℕ) : ℕ := (if k = 0 then 4674331037763634708408982687186035055967382544353891240540179839012348194923288949720401652774930461695025430120989170748684182612763427758943137873697550046059280878709258232312607083181813320162500280684569930284859415012427150397646998895281189362384570341106582577387546311910884621035336006098847773774031886313907083601481666843356314183847024732997532387077691108524280453523323822135082175004639512624157718929728621879764149136044344541204799492385076852919759686615713821620548969231591319096375906406731701422853442986504626739977970879861708663896355684460632099740606860705219113517763494652120116565225718330781966250920910557488028557339100427749123159120115433431286759273197917744007615974326978216448 else if k = 1 then 499383842336436995842583097923840732104578621823311784582127568945437503428579653438642396691776679712876287206961169232614971242819857767143802359293041150548789246814338726461701854370691781141132882332993717221788107457587171978857502174639751170993677895014003408267518483035694641779511637429644430560720814163975222119712626907465762042838498469533623102520059153526165722851766837150479361998789750684274609701083303959313153669958719389855165339914416377406558076697715391281597758936696529476631640565338218599384390839669084235544437356859835802361993430598942720 else 1355987276761941908827555124498684641790299213459458731752134963288555532909428244874502213158153151263154944832638735509943254023397225356770976752070636524950258998233620810692108816645524663423034391358824018511300304654311042676128007475429779290462426707650256008103747603244257599075262478771881715402926740097391467611035662181301913207717560074356739980241508713946903157001091807685594385127288652749939688166042151437361162314767531360305273709918339826112284953888103415452805472025277718805511080193877401611521493068805818221829490232273092678840208843031555026190336) / 2^(9*i) % 512
end P33

end

section
-- BitsDual33




open Finset
namespace P33
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def rx (k i : ℕ) (x : F) : F := ⟨(if k = 0 then 56802074972345071093281174450026319028432516310943882500666907072317861364996770817112084842519775465028435307483629420487888604765316120433316690738640694156466244954958724515901529406223722470694987653827349917496822276382742422294852845733002201913030808465552317714529701513503107136288037453045444208897640038522455413815260066750586576510520457985603573964056655545254577504025397111442263375971520735223064845234901868193027886571405247971929286008028205202551333288520037442826440371225744000794684137070941180699121410937325433698301056606834297556897262857432597016490845693642399111745026567567518103371821005182978280197923303923606025560488780615288598502659600655535069117953707542342894203487395140463737502627684887115021925685184225270477681604730616978334014051664663006777457137088208310054478542889348827665858115204259017879158311731964822896023984874963274670116584315129341667609942885420056491530093775204626797734789374059502352586148023035523537131187651938417600288005818163669303074361977732009201795348659718114929608653820674400888119025189934068595567332484619209179981061434874539994509009091215762872033923921403148830424284770767714234204621154133737063516293713480978608615692875352212116776666456163244041291198966739739862979164253052130758680684063885495138032038776943886573056920494931132766346927182458018373116750735479192590446842801496879329345782083843101597848843275578738834651336839186056 else if k = 1 then 165393634264308571910466037966747879035574011285233308776603075210980341805253563402311835612555359008174495920894878622654600080709100550473480015814369146150350910215881616090633460595247487196356097228967552707502851091959594261847545194199012818708819538150063238198740330401174368804389980436084503208235066547830137972165437692949724094271884550619721563369775188513248512834328195410440561858837872670074858427638446161575015725499227467113158251678616492294522249619907974556698113620721916036990005400126494441593004348718837983972317660076477717679960633696718043718874907164616085540103682459010572070928003705725710804521904783967588104756869830437097100569761175472165347563292912629631924836121292727825074839599756754225893300219838508538546621161522809653264838814593522265609912311051673623559810116535187584916688808781931443578740509370586727131751954487616177876865646794535884922584350609272081558460814366714910109577743684114990673459487969411841085750422875698216257643333994233484111291375167935982354933021629754382986689902501697258197294032448851644881527736550100537099463249115514383467256753483531767920999244463523464 else 16542987322977894649190953531221032106770074429913896999886528752551910003633452868853171901730537990514609714964220690114820240317908247843414261567284059507753367360365776038407843165662877841388090982153646872422713860236648740310168946912547542102459835148761993131905707759885723715818939233690743447770459818423488758473931244606890191550800933237570915367996694738847625345676278729355540245257239805100446156184156514281938590376654412779079802258879970515424832661433195467247353246986015685052180139427096350822028010613608884101660920922412039125302973004538984337057428860725728715130581369341775709386856343795227470972929562301483538099877571442270808613124803193357075727216901189238814268049359443968624451590090123536397364518294493342606131050629634554055470055482378535488364624013760563184587000521727314934254300724887313228616757763655339913879987509494697325002011413607710099483592669843205805129774013386353571529758717834099070598030280425082525473827681135901756462593938953210113714507816626097314162284687554388769898981636498009472285304525998460525634009690270250897522183597642442664368588204688875788364497963925664484240311944) / 2^(18*i+3*x.val) % 8 % 6, Nat.mod_lt _ (by decide)⟩
private def ry (k i : ℕ) (x : F) : F := ⟨(if k = 0 then 56802074972345071093281174450026319028432516310943882500666907072317861364996770817112084842519775465028435307483629420487888604765316120433316690738640694156466244954958724515901529406223722470694987653827349917496822276382742422294852845733002201913030808465552317714529701513503107136288037453045444208897640038522455413815260066750586576510520457985603573964056655545254577504025397111442263375971520735223064845234901868193027886571405247971929286008028205202551333288520037442826440371225744000794684137070941180699121410937325433698301056606834297556897262857432597016490845693642399111745026567567518103371821005182978280197923303923606025560488780615288598502659600655535069117953707542342894203487395140463737502627684887115021925685184225270477681604730616978334014051664663006777457137088208310054478542889348827665858115204259017879158311731964822896023984874963274670116584315129341667609942885420056491530093775204626797734789374059502352586148023035523537131187651938417600288005818163669303074361977732009201795348659718114929608653820674400888119025189934068595567332484619209179981061434874539994509009091215762872033923921403148830424284770767714234204621154133737063516293713480978608615692875352212116776666456163244041291198966739739862979164253052130758680684063885495138032038776943886573056920494931132766346927182458018373116750735479192590446842801496879329345782083843101597848843275578738834651336839186056 else if k = 1 then 165393634264308571910466037966747879035574011285233308776603075210980341805253563402311835612555359008174495920894878622654600080709100550473480015814369146150350910215881616090633460595247487196356097228967552707502851091959594261847545194199012818708819538150063238198740330401174368804389980436084503208235066547830137972165437692949724094271884550619721563369775188513248512834328195410440561858837872670074858427638446161575015725499227467113158251678616492294522249619907974556698113620721916036990005400126494441593004348718837983972317660076477717679960633696718043718874907164616085540103682459010572070928003705725710804521904783967588104756869830437097100569761175472165347563292912629631924836121292727825074839599756754225893300219838508538546621161522809653264838814593522265609912311051673623559810116535187584916688808781931443578740509370586727131751954487616177876865646794535884922584350609272081558460814366714910109577743684114990673459487969411841085750422875698216257643333994233484111291375167935982354933021629754382986689902501697258197294032448851644881527736550100537099463249115514383467256753483531767920999244463523464 else 16542987319214658310233706718545305752324403502960399504211408279909289562123902528621706138017557310327729736267965803645981078318654612702691956677310488008892668973822284146395183988076215095651319780538367391219341028579637804464606501104548263600233477977433198624618600877102778671478571849288328427180653640159225335721104332561322983869899811854488352018615387430042832610777503485597859546950626605103869715239340184509766159092406257703768394499727293444070943771868253981570137394623789150756046407626479592543506433905175306063479767804460936175211049746844843639540255693489703999710335397820120614357932395943185032132961190068434873875115559256458528153478409750911078402949759473483035551145652323036535913432585013836288268274353227389019307477246488679407766361312246679867059791526661018875319132368196112014803893565092674428876611306532813835045439738916481212950540652380255560200082355454463843173275363649152175308177260391551763461315551530607647210671872066425251261727445979743698511537514043917961462379245390082093326286960891286969400682546414242908289232239633706758838590298153176385302496439834729090294035950866993952600540808) / 2^(18*i+3*x.val) % 8 % 6, Nat.mod_lt _ (by decide)⟩
private def preserve (k : ℕ) (x y : F) : Bool :=
  if k = 0 then x != y else if k = 1 then !(x == y || (x == 0 && y == 1)) else
  !((x < 2 && y == 2) || (x == 2 && y < 2) || (3 ≤ x && x == y))

private theorem pres_iff (k : ℕ) (x y : F) : preserve k x y = true ↔ ¬forbidden k x y := by
  unfold preserve forbidden
  split_ifs <;> simp <;> grind

private theorem leadCheck : ∀ k : Fin 3,  k.val ≠ 0 → ∀ i : Fin (fcnt k.val),
    lead k.val i.val < fcnt k.val ∧ ∀ x y : F,
    (x ≠ y → rx k.val i.val x ≠ rx k.val i.val y ∧ ry k.val i.val x ≠ ry k.val i.val y) ∧
    (x.val = k.val → ry k.val i.val x = x) ∧
    preserve k.val (rx k.val i.val x) (ry k.val i.val y) = preserve k.val x y ∧
    (fbits k.val i.val).testBit (6*x.val+y.val) = (fbits k.val (lead k.val i.val)).testBit
        (6*(rx k.val i.val x).val + (ry k.val i.val y).val) := by decide +kernel

private theorem leadOk (D : Dual) (k i : ℕ) (h : Normal k D) (hk : k ≤ 2)
    (hi : i < fcnt k) (hm : cells (fbits k i) ∈ D.S) :
    lead k i < fcnt k ∧ ∃ E : Dual, Normal k E ∧ cells (fbits k (lead k i)) ∈ E.S := by
  by_cases hz : k = 0
  · subst k
    have h0 : ∀ j : Fin (fcnt 0), lead 0 j.val = j.val := by decide +kernel
    have he : lead 0 i = i := h0 ⟨i,hi⟩
    rw [he]
    exact ⟨hi,D,h,hm⟩
  obtain ⟨hlt, hx⟩ := leadCheck ⟨k, Nat.lt_succ_of_le hk⟩ hz ⟨i,hi⟩
  let r := Equiv.ofBijective (rx k i) (Finite.injective_iff_bijective.mp
    (fun x y e => by by_contra hn; exact ((hx x y).1 hn).1 e))
  let c := Equiv.ofBijective (ry k i) (Finite.injective_iff_bijective.mp
    (fun x y e => by by_contra hn; exact ((hx x y).1 hn).2 e))
  have hmem (s : Finset Cell) (x y : F) :
      (r x, c y) ∈ s.map (cellPerm r c).toEmbedding ↔ (x,y) ∈ s :=
    by change (cellPerm r c).toEmbedding (x,y) ∈ _ ↔ _; exact mem_map' (cellPerm r c).toEmbedding
  refine ⟨hlt, D.rename r c, ⟨?_,?_⟩, mem_map.mpr ⟨_,hm,?_⟩⟩
  · intro a b
    obtain ⟨x,rfl⟩ := r.surjective a
    obtain ⟨y,rfl⟩ := c.surjective b
    change (r x,c y) ∈ D.miss.map (cellPerm r c).toEmbedding ↔ _
    have hp : preserve k (r x) (c y) = preserve k x y := (hx x y).2.2.1
    rw [hmem, h.1, ← not_iff_not, ← pres_iff, ← pres_iff, hp]
  · change k = 0 ∧ 14 ≤ (D.S.map (setPerm r c)).card ∨ k = 1 ∧ c D.j = 1 ∨ k = 2 ∧ c D.j = 2
    rw [card_map]
    rcases h.2 with a | ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨a, ((hx D.j D.j).2.1 (by change D.j.val = k; rw [b,a]; rfl)).trans b⟩)
    · exact Or.inr (Or.inr ⟨a, ((hx D.j D.j).2.1 (by change D.j.val = k; rw [b,a]; rfl)).trans b⟩)
  · change (cells _).map (cellPerm r c).toEmbedding = _
    ext ⟨a,b⟩
    obtain ⟨x,rfl⟩ := r.surjective a
    obtain ⟨y,rfl⟩ := c.surjective b
    rw [hmem]
    simp only [cells, mem_filter, mem_univ, true_and]
    exact iff_of_eq (congrArg (· = true) (hx x y).2.2.2)

private theorem pickSet (S : Finset (Finset Cell)) (n : ℕ) (f : ℕ → Finset Cell)
    (hf : ∀ s ∈ S, ∃ i, i < n ∧ f i = s) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = S.card ∧ (∀ i ∈ A, i < n ∧ f i ∈ S) ∧
    Set.InjOn f (A : Set ℕ) ∧ (m < n → f m ∈ S → m ∈ A) := by
  classical
  have hh (s : Finset Cell) (hs : s ∈ S) : ∃ i, i < n ∧ f i = s ∧ (m < n → f m = s → i = m) := by
    by_cases h : m < n ∧ f m = s
    · exact ⟨m, h.1, h.2, fun _ _ => rfl⟩
    obtain ⟨i,hi,e⟩ := hf s hs
    exact ⟨i,hi,e,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose! g hg using hh
  refine ⟨S.image g, card_image_of_injOn ?_, ?_, ?_, ?_⟩
  · intro x hx y hy e
    exact (hg x hx).2.1.symm.trans ((congrArg f e).trans (hg y hy).2.1)
  · intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact ⟨(hg s hs).1, by rw [(hg s hs).2.1]; exact hs⟩
  · intro i hi j hj e
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    rw [(hg s hs).2.1, (hg t ht).2.1] at e
    exact congrArg g e
  · intro hm hs
    exact mem_image.mpr ⟨_,hs,(hg _ hs).2.2 hm rfl⟩

theorem bitsDual (D : Dual) (k : ℕ) (h : Normal k D) : ∃ A B : Finset ℕ,
    10 ≤ A.card ∧ (14 ≤ A.card ∨ 15 ≤ A.card + B.card) ∧ (k = 0 → 14 ≤ A.card) ∧ k ≤ 2 ∧
    (∀ i ∈ A, ∃ a ∈ A, a ≤ lead k i) ∧ (∀ i ∈ A, i < fcnt k) ∧ (∀ i ∈ B, i < pcnt k) ∧
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → (ff k i).testBit j = true) ∧
    (∀ i ∈ A, ∀ j ∈ B, (fp k i).testBit j = true) ∧
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j → (pp k i).testBit j = true) := by
  classical
  have hk : k ≤ 2 := by rcases h.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  let K := (range (fcnt k)).filter (fun i => ∃ E : Dual, Normal k E ∧ cells (fbits k i) ∈ E.S)
  have hn : K.Nonempty := by
    obtain ⟨s,hs⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 10) D.size)
    obtain ⟨i,hi,e⟩ := fullIndex D k h s hs
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,D,h,e.symm ▸ hs⟩⟩
  let m := K.min' hn
  obtain ⟨hl,E,hE,he⟩ := mem_filter.mp (K.min'_mem hn)
  obtain ⟨A,ha,fa,ia,ma⟩ := pickSet E.S (fcnt k) (fun i => cells (fbits k i)) (fullIndex E k hE) m
  let T := if k = 0 then ∅ else E.B
  have ht (b) (hb : b ∈ T) : k ≠ 0 ∧ b ∈ E.B := by by_cases hz : k = 0 <;> simp [T,hz] at hb ⊢; exact hb
  obtain ⟨B,hb,fb,ib,_⟩ := pickSet T (pcnt k) (fun i => cells (pbits k i))
    (fun s hs => partIndex E k hE (ht s hs).1 s (ht s hs).2) 0
  have h0 : k = 0 → 14 ≤ E.S.card := by
    intro hz
    rcases hE.2 with a | a | a
    · exact a.2
    · omega
    · omega
  refine ⟨A,B,ha.symm ▸ E.size,?_,by rw [ha]; exact h0,hk,?_,fun i hi => (fa i hi).1,
    fun i hi => (fb i hi).1,?_,?_,?_⟩
  · rw [ha,hb]
    by_cases hz : k = 0
    · exact Or.inl (h0 hz)
    · simpa [T,hz] using E.many
  · intro i hi
    obtain ⟨lt,ex⟩ := leadOk E k i hE hk (fa i hi).1 (fa i hi).2
    exact ⟨m,ma (mem_range.mp hl) he,K.min'_le _ (mem_filter.mpr ⟨mem_range.mpr lt,ex⟩)⟩
  · intro i hi j hj hne
    exact (ff_bit k i j hk (fa i hi).1 (fa j hj).1).mpr
      (E.lin _ (mem_union_left _ (fa i hi).2) _ (mem_union_left _ (fa j hj).2)
        (fun e => hne (ia hi hj e)))
  · intro i hi j hj
    have hj' := (ht _ (fb j hj).2).2
    apply (fp_bit k i j hk (fa i hi).1 (fb j hj).1).mpr
    apply E.lin _ (mem_union_left _ (fa i hi).2) _ (mem_union_right _ hj')
    intro e
    have hh := E.full _ (fa i hi).2
    rw [e,(E.part _ hj').1] at hh
    contradiction
  · intro i hi j hj hne
    exact (pp_bit k i j hk (fb i hi).1 (fb j hj).1).mpr
      (E.dis _ (ht _ (fb i hi).2).2 _ (ht _ (fb j hj).2).2 (fun e => hne (ib hi hj e)))

#print axioms bitsDual
end P33

end

section
-- DualSearch33


open Finset
namespace P33.Z
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def remove (m i : ℕ) := m ^^^ (m &&& (2^i))
def cut (m a : ℕ) := m ^^^ (m &&& a)
def pick (x : ℕ) := (2132153526847810076533983801915430164348791640853830812906930241559421100447377488670573155261973369083456243695300663371065096582601400861362278061040661971982497397038525968563963822047415217857130304862259448703610234671038641428736568152040326756492761385873609682350216416477468046788437038439930986096333700616360141676239268537400031909531042855935108360532842499390460576290329359036716640288337925210188167282037788888659172873170519397645784081506145599487963953980593350191208247378878434464210904031366014794488811146861691621309768552443650983260188725136966748461473748375892846566029035525670783927078141029874790838681177020100458223645698059933551077587226104312350014220134163007858438872235992429407648477700046682830852071904316267243813950270616494330075502549086188701384461568534049272879907293145564935567353692417464080976608556744704 >>> ((x ^^^ (x &&& (x-1))) % 317 * 9)) &&& 511

def small (P : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, n, w =>
    if n == 0 then false else if w == 0 then true else
    let i := pick w
    let r := remove w i
    small P f n r && small P f (n-1) (r &&& P i)

def fail (A C P : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f+1, n, m, w, k, s, t, G =>
    if n == 1 then false else
    if s == 0 then (if n ≤ 5 then small P 320 n w else true) else
    if t != 0 then
      let i := pick t
      fail A C P f n m w k (cut s (t &&& 2^i)) (cut (remove t i) (A i)) G
    else if k != 0 then fail A C P f n m w (k-1) s s G
    else
      let i := pick s
      let r := remove m i &&& A i
      fail A C P f n (remove m i) w 0 (remove s i) 0 G &&
      (!G i || fail A C P f (n-1) r (w &&& C i) (n-7) r 0 (fun _ => true))

def tails (k i : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => (tails k i n) ||| (if i ≤ lead k n ∧ i ≠ n then 2^n else 0)
def top (k i : ℕ) (G : ℕ → Bool) :=
 let m := tails k i (fcnt k) &&& ff k i
 fail (ff k) (fp k) (pp k) 1600 14 m (fp k i) 8 m 0 G

def cover (k i : ℕ) : Prop := ∀ j, ∃ G, G j = true ∧ top k i G = true


end P33.Z
end

section
-- DualSound33

namespace P33.Z
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem cut_bit (m a j : ℕ) : (cut m a).testBit j = true ↔ m.testBit j = true ∧ a.testBit j = false := by
  rw [cut,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp

theorem remove_bit (m i j : ℕ) : (remove m i).testBit j = true ↔ m.testBit j = true ∧ i ≠ j := by
  simp [remove,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp [Nat.testBit_two_pow]

def part (X : Finset ℕ) (s : ℕ) := X.filter fun j => s.testBit j = true

theorem part_all {X : Finset ℕ} {s : ℕ} (h : ∀ j ∈ X, s.testBit j = true) : part X s = X :=
  filter_true_of_mem h

theorem part_remove {X : Finset ℕ} {s i : ℕ} (h : i ∉ X) : part X (remove s i) = part X s := by
  ext j; simp only [part,mem_filter,remove_bit]; grind

theorem small_sound (P : ℕ → ℕ) (f n w : ℕ) (Y : Finset ℕ)
    (pl : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (P i).testBit j = true)
    (yw : ∀ j ∈ Y, w.testBit j = true) (sz : n ≤ Y.card)
    (h : small P f n w = true) : False := by
  induction f generalizing n w Y with
  | zero => simp [small] at h
  | succ f ih =>
    by_cases hn : n = 0
    · simp [small,hn] at h
    have wn : w ≠ 0 := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Y.card by omega)
      rintro rfl; simpa using yw j hj
    rw [small,ite_eq_right (by simpa),ite_eq_right (by simpa)] at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    let i := pick w
    by_cases hi : i ∈ Y
    · have zz := card_erase_of_mem hi
      refine ih (n-1) _ (Y.erase i) ?_ ?_ (by omega) h₂
      · exact fun a ha b hb => pl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      intro j hj
      obtain ⟨he,hj⟩ := mem_erase.mp hj
      simp [Nat.testBit_and,remove_bit,yw j hj,← show i = pick w from rfl,he.symm, pl i hi j hj he.symm]
    · refine ih n _ Y pl ?_ sz h₁
      intro j hj; rw [remove_bit]; exact ⟨yw j hj,show i ≠ j by grind⟩

-- The search must succeed on all possible first branch choices. We can
-- therefore shard the calculation without re-proving a coloring bound.
def Covers (H : (ℕ → Bool) → Bool) := ∀ j, ∃ G, G j = true ∧ H G = true

-- Color k independent sets greedily. The remaining search set s still
-- hits every sufficiently large clique. t is the pool of vertices that
-- could still join the color being formed.
def Inv (X : Finset ℕ) (n k s t : ℕ) : Prop :=
  if n ≤ 5 then part X s = X ∧ k = 0 ∧ t = 0
  else k < (part X s).card ∧ (k+1 < (part X s).card ∨ ∀ j ∈ X, t.testBit j = false)

theorem sound (A C P : ℕ → ℕ) (f n m w k s t : ℕ) (X Y : Finset ℕ)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (A i).testBit j = true)
    (cp : ∀ i ∈ X, ∀ j ∈ Y, (C i).testBit j = true)
    (pl : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (P i).testBit j = true)
    (xm : ∀ j ∈ X, m.testBit j = true) (yw : ∀ j ∈ Y, w.testBit j = true)
    (sz : n ≤ X.card+1 ∨ n ≤ X.card+Y.card) (sx : n ≤ X.card+5) (pos : 0 < n)
    (inv : Inv X n k s t) (h : Covers (fail A C P f n m w k s t)) : False := by
  induction f generalizing n m w k s t X with
  | zero => obtain ⟨G,_,h⟩ := h 0; simp [fail] at h
  | succ f ih =>
    by_cases hn : n = 1
    · obtain ⟨G,_,h⟩ := h 0; simp [fail,hn] at h
    by_cases ns : s = 0
    · subst s
      have hx : part X 0 = ∅ := by simp [part]
      by_cases nl : n ≤ 5
      · have hX : X = ∅ := by simp [Inv,nl,hx] at inv; exact inv.1.symm
        subst X; simp at sz
        obtain ⟨G,_,h⟩ := h 0
        simp [fail,hn,nl] at h
        exact small_sound P _ n w Y pl yw (by omega) h
      simp [Inv,nl,hx] at inv
    by_cases nt : t ≠ 0
    · have nl : ¬n ≤ 5 := by intro nl; simp [Inv,nl,nt] at inv
      rw [Inv,if_neg nl] at inv
      obtain ⟨ct,co⟩ := inv
      let i := pick t
      let s' := cut s (t &&& 2^i)
      let t' := cut (remove t i) (A i)
      have h' : Covers (fail A C P f n m w k s' t') := by
        intro j; obtain ⟨G,hG,he⟩ := h j
        refine ⟨G,hG,?_⟩; rw [fail] at he; simpa [hn,ns,nt] using he
      refine ih n m w k s' t' X cl cp xm yw sz sx pos ?_ h'
      rw [Inv,if_neg nl]
      have sub : (part X s).erase i ⊆ part X s' := by
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        obtain ⟨hj,hb⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,(cut_bit ..).mpr ⟨hb,by simp [Nat.testBit_and,hne.symm]⟩⟩
      by_cases hi : i ∈ X ∧ t.testBit i = true
      · have cc := co.resolve_right (by intro h; simpa [hi.2] using h i hi.1)
        have hh := card_le_card sub
        rw [card_erase_eq_ite] at hh
        refine ⟨by split at hh <;> omega, .inr ?_⟩
        intro j hj
        by_cases he : i = j
        · simp [t',cut_bit,←Bool.not_eq_true,remove_bit,he]
        simp [t',←Bool.not_eq_true,cut_bit]; exact fun _ => cl i hi.1 j hj he
      · have hh : part X s' = part X s := by
          ext j
          simp only [part,s',mem_filter,cut_bit,Nat.testBit_and,Nat.testBit_two_pow]
          by_cases he : i = j
          · subst j; by_cases hx : i ∈ X <;> simp_all only [false_and,not_false_eq_true,decide_true, Bool.and_true, and_true, true_and, Bool.not_eq_true]
          simp [he]
        refine ⟨hh.symm ▸ ct, ?_⟩
        rw [hh]; refine co.imp_right fun hh j hj => ?_
        simp [t',←Bool.not_eq_true,cut_bit,remove_bit,hh j hj]
    have ht := not_ne_iff.mp nt; subst t
    by_cases nk : k ≠ 0
    · have nl : ¬n ≤ 5 := by intro nl; simp [Inv,nl,nk] at inv
      rw [Inv,if_neg nl] at inv
      refine ih n m w (k-1) s s X cl cp xm yw sz sx pos ?_ ?_
      · rw [Inv,if_neg nl]; exact ⟨by omega, .inl (by omega)⟩
      intro j; obtain ⟨G,hG,he⟩ := h j
      refine ⟨G,hG,?_⟩; rw [fail] at he; simpa [hn,ns,nk] using he
    have hk := not_ne_iff.mp nk; subst k
    let i := pick s
    let r := remove m i &&& A i
    by_cases hi : i ∈ X
    · have inr : ∀ j ∈ X.erase i, r.testBit j = true := by
        intro j hj
        obtain ⟨he,hj⟩ := mem_erase.mp hj
        simp [r,Nat.testBit_and,remove_bit,he.symm,xm j hj]; exact cl i hi j hj he.symm
      have zz := card_erase_of_mem hi
      refine ih (n-1) r (w &&& C i) (n-7) r 0 (X.erase i) ?_ ?_ inr ?_ (by omega) (by omega) (by omega) ?_ ?_
      · exact fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      · exact fun a ha => cp a (mem_of_mem_erase ha)
      · intro j hj; simp [Nat.testBit_and, yw j hj, cp i hi j hj]
      · rw [Inv,part_all inr]; split
        · exact ⟨rfl, by omega, rfl⟩
        exact ⟨by omega,.inr (by simp)⟩
      intro j; obtain ⟨G,hG,he⟩ := h i
      refine ⟨fun _ => true,rfl,?_⟩
      rw [fail] at he; simp [hn,ns,← show i = pick s from rfl,hG] at he; exact he.2
    refine ih n (remove m i) w 0 (remove s i) 0 X cl cp ?_ yw sz sx pos ?_ ?_
    · intro j hj; rw [remove_bit]; exact ⟨xm j hj,by grind⟩
    · rwa [Inv,part_remove hi,← Inv]
    intro j; obtain ⟨G,hG,he⟩ := h j
    refine ⟨G,hG,?_⟩; rw [fail] at he; simp [hn,ns] at he; exact he.1

theorem tailbit {i j n k : ℕ} (h : j < n) (hl : i ≤ lead k j) (hne : i ≠ j) :
    (tails k i n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tails,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : j = n
    · subst n; right; simp [hl,hne,Nat.testBit_two_pow]
    exact .inl (ih (by omega))

theorem noDual (k : ℕ) (hc : ∀ i, i < fcnt k → i ≤ lead k i → cover k i)
    (X Y : Finset ℕ) (sx : 10 ≤ X.card) (sz : 14 ≤ X.card ∨ 15 ≤ X.card+Y.card)
    (leadX : ∀ i ∈ X, ∃ a ∈ X, a ≤ lead k i)
    (bound : ∀ i ∈ X, i < fcnt k)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (ff k i).testBit j = true)
    (cp : ∀ i ∈ X, ∀ j ∈ Y, (fp k i).testBit j = true)
    (pl : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (pp k i).testBit j = true) : False := by
  have hX : X.Nonempty := card_pos.mp (by omega)
  let i := X.min' hX
  have hi := X.min'_mem hX
  have hl (j) (hj : j ∈ X) : i ≤ lead k j := by
    obtain ⟨a,ha,e⟩ := leadX j hj
    exact (X.min'_le a ha).trans e
  let m := tails k i (fcnt k) &&& ff k i
  have inr : ∀ j ∈ X.erase i, m.testBit j = true := by
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    simp only [m,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨tailbit (bound j hj) (hl j hj) ne.symm, cl i hi j hj ne.symm⟩
  have c : (X.erase i).card = X.card - 1 := card_erase_of_mem hi
  refine sound (ff k) (fp k) (pp k) 1600 14 m (fp k i) 8 m 0 (X.erase i) Y ?_ ?_ pl inr (cp i hi) (by omega) (by omega) (by decide) ?_ (hc i (bound i hi) (hl i hi))
  · exact fun a ha b hb => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  · exact fun a ha => cp a (mem_of_mem_erase ha)
  rw [Inv,if_neg (by decide),part_all inr]
  exact ⟨by omega,.inr (by simp)⟩

#print axioms noDual

end P33.Z
end

section
-- DualCheck33_1

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_0_0 : top 1 0 (fun j : ℕ => decide (0 ≤ j ∧ j < 133)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_2

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_0_133 : top 1 0 (fun j : ℕ => decide (133 ≤ j ∧ j < 173)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_3

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_0_173 : top 1 0 (fun j : ℕ => decide (173 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_4

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_2_0 : top 1 2 (fun j : ℕ => decide (0 ≤ j ∧ j < 133)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_5

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_2_133 : top 1 2 (fun j : ℕ => decide (133 ≤ j ∧ j < 146)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_6

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_2_146 : top 1 2 (fun j : ℕ => decide (146 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_7

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_3_0 : top 1 3 (fun j : ℕ => decide (0 ≤ j ∧ j < 135)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_8

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_3_135 : top 1 3 (fun j : ℕ => decide (135 ≤ j ∧ j < 150)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_9

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_3_150 : top 1 3 (fun j : ℕ => decide (150 ≤ j)) = true := by decide +kernel
theorem z1_11_0 : top 1 11 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z1_12_0 : top 1 12 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_10

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_14_0 : top 1 14 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z1_15_0 : top 1 15 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z1_17_0 : top 1 17 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z1_18_0 : top 1 18 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z1_19_0 : top 1 19 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z1_20_0 : top 1 20 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_11

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_0_0 : top 2 0 (fun j : ℕ => decide (0 ≤ j ∧ j < 116)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_12

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_0_116 : top 2 0 (fun j : ℕ => decide (116 ≤ j ∧ j < 138)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_13

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_0_138 : top 2 0 (fun j : ℕ => decide (138 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_14

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_2_0 : top 2 2 (fun j : ℕ => decide (0 ≤ j ∧ j < 113)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_15

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_2_113 : top 2 2 (fun j : ℕ => decide (113 ≤ j ∧ j < 124)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_16

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_2_124 : top 2 2 (fun j : ℕ => decide (124 ≤ j ∧ j < 152)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_17

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_2_152 : top 2 2 (fun j : ℕ => decide (152 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_18

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_3_0 : top 2 3 (fun j : ℕ => decide (0 ≤ j ∧ j < 111)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_19

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_3_111 : top 2 3 (fun j : ℕ => decide (111 ≤ j ∧ j < 118)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_20

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_3_118 : top 2 3 (fun j : ℕ => decide (118 ≤ j ∧ j < 132)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_21

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_3_132 : top 2 3 (fun j : ℕ => decide (132 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_22

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_11_0 : top 2 11 (fun j : ℕ => decide (0 ≤ j ∧ j < 151)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_23

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_11_151 : top 2 11 (fun j : ℕ => decide (151 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_24

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_12_0 : top 2 12 (fun j : ℕ => decide (0 ≤ j ∧ j < 171)) = true := by decide +kernel

end P33.Z
end

section
-- DualCheck33_25

namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_12_171 : top 2 12 (fun j : ℕ => decide (171 ≤ j)) = true := by decide +kernel
theorem z2_14_0 : top 2 14 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z2_15_0 : top 2 15 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z2_16_0 : top 2 16 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z2_17_0 : top 2 17 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z2_110_0 : top 2 110 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z2_114_0 : top 2 114 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z2_115_0 : top 2 115 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel

end P33.Z
end

section
-- DualCover33

























namespace P33.Z
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem z1_0 : cover 1 0 := by
  intro j
  by_cases h133 : j < 133
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 133)), by simp <;> omega, z1_0_0⟩
  by_cases h173 : j < 173
  · exact ⟨(fun j : ℕ => decide (133 ≤ j ∧ j < 173)), by simp <;> omega, z1_0_133⟩
  exact ⟨(fun j : ℕ => decide (173 ≤ j)), by simp <;> omega, z1_0_173⟩
theorem z1_2 : cover 1 2 := by
  intro j
  by_cases h133 : j < 133
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 133)), by simp <;> omega, z1_2_0⟩
  by_cases h146 : j < 146
  · exact ⟨(fun j : ℕ => decide (133 ≤ j ∧ j < 146)), by simp <;> omega, z1_2_133⟩
  exact ⟨(fun j : ℕ => decide (146 ≤ j)), by simp <;> omega, z1_2_146⟩
theorem z1_3 : cover 1 3 := by
  intro j
  by_cases h135 : j < 135
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 135)), by simp <;> omega, z1_3_0⟩
  by_cases h150 : j < 150
  · exact ⟨(fun j : ℕ => decide (135 ≤ j ∧ j < 150)), by simp <;> omega, z1_3_135⟩
  exact ⟨(fun j : ℕ => decide (150 ≤ j)), by simp <;> omega, z1_3_150⟩
theorem z1_11 : cover 1 11 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_11_0⟩
theorem z1_12 : cover 1 12 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_12_0⟩
theorem z1_14 : cover 1 14 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_14_0⟩
theorem z1_15 : cover 1 15 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_15_0⟩
theorem z1_17 : cover 1 17 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_17_0⟩
theorem z1_18 : cover 1 18 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_18_0⟩
theorem z1_19 : cover 1 19 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_19_0⟩
theorem z1_20 : cover 1 20 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z1_20_0⟩
theorem z2_0 : cover 2 0 := by
  intro j
  by_cases h116 : j < 116
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 116)), by simp <;> omega, z2_0_0⟩
  by_cases h138 : j < 138
  · exact ⟨(fun j : ℕ => decide (116 ≤ j ∧ j < 138)), by simp <;> omega, z2_0_116⟩
  exact ⟨(fun j : ℕ => decide (138 ≤ j)), by simp <;> omega, z2_0_138⟩
theorem z2_2 : cover 2 2 := by
  intro j
  by_cases h113 : j < 113
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 113)), by simp <;> omega, z2_2_0⟩
  by_cases h124 : j < 124
  · exact ⟨(fun j : ℕ => decide (113 ≤ j ∧ j < 124)), by simp <;> omega, z2_2_113⟩
  by_cases h152 : j < 152
  · exact ⟨(fun j : ℕ => decide (124 ≤ j ∧ j < 152)), by simp <;> omega, z2_2_124⟩
  exact ⟨(fun j : ℕ => decide (152 ≤ j)), by simp <;> omega, z2_2_152⟩
theorem z2_3 : cover 2 3 := by
  intro j
  by_cases h111 : j < 111
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 111)), by simp <;> omega, z2_3_0⟩
  by_cases h118 : j < 118
  · exact ⟨(fun j : ℕ => decide (111 ≤ j ∧ j < 118)), by simp <;> omega, z2_3_111⟩
  by_cases h132 : j < 132
  · exact ⟨(fun j : ℕ => decide (118 ≤ j ∧ j < 132)), by simp <;> omega, z2_3_118⟩
  exact ⟨(fun j : ℕ => decide (132 ≤ j)), by simp <;> omega, z2_3_132⟩
theorem z2_11 : cover 2 11 := by
  intro j
  by_cases h151 : j < 151
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 151)), by simp <;> omega, z2_11_0⟩
  exact ⟨(fun j : ℕ => decide (151 ≤ j)), by simp <;> omega, z2_11_151⟩
theorem z2_12 : cover 2 12 := by
  intro j
  by_cases h171 : j < 171
  · exact ⟨(fun j : ℕ => decide (0 ≤ j ∧ j < 171)), by simp <;> omega, z2_12_0⟩
  exact ⟨(fun j : ℕ => decide (171 ≤ j)), by simp <;> omega, z2_12_171⟩
theorem z2_14 : cover 2 14 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_14_0⟩
theorem z2_15 : cover 2 15 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_15_0⟩
theorem z2_16 : cover 2 16 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_16_0⟩
theorem z2_17 : cover 2 17 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_17_0⟩
theorem z2_110 : cover 2 110 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_110_0⟩
theorem z2_114 : cover 2 114 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_114_0⟩
theorem z2_115 : cover 2 115 := by
  intro j
  exact ⟨(fun j : ℕ => decide (0 ≤ j)), by simp <;> omega, z2_115_0⟩

theorem all_cover (k i : ℕ) (hk : k = 1 ∨ k = 2) (hi : i < fcnt k) (hl : i ≤ lead k i) : cover k i := by
  have ids : ∀ k : Fin 3, k.val ≠ 0 → ∀ i : Fin (fcnt k), i.val ≤ lead k i → (k.val = 1 ∧ i.val = 0) ∨ (k.val = 1 ∧ i.val = 2) ∨ (k.val = 1 ∧ i.val = 3) ∨ (k.val = 1 ∧ i.val = 11) ∨ (k.val = 1 ∧ i.val = 12) ∨ (k.val = 1 ∧ i.val = 14) ∨ (k.val = 1 ∧ i.val = 15) ∨ (k.val = 1 ∧ i.val = 17) ∨ (k.val = 1 ∧ i.val = 18) ∨ (k.val = 1 ∧ i.val = 19) ∨ (k.val = 1 ∧ i.val = 20) ∨ (k.val = 2 ∧ i.val = 0) ∨ (k.val = 2 ∧ i.val = 2) ∨ (k.val = 2 ∧ i.val = 3) ∨ (k.val = 2 ∧ i.val = 11) ∨ (k.val = 2 ∧ i.val = 12) ∨ (k.val = 2 ∧ i.val = 14) ∨ (k.val = 2 ∧ i.val = 15) ∨ (k.val = 2 ∧ i.val = 16) ∨ (k.val = 2 ∧ i.val = 17) ∨ (k.val = 2 ∧ i.val = 110) ∨ (k.val = 2 ∧ i.val = 114) ∨ (k.val = 2 ∧ i.val = 115) := by decide +kernel
  have h := ids ⟨k, by omega⟩ (by simp <;> omega) ⟨i,hi⟩ hl
  dsimp only at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z1_0
  · exact z1_2
  · exact z1_3
  · exact z1_11
  · exact z1_12
  · exact z1_14
  · exact z1_15
  · exact z1_17
  · exact z1_18
  · exact z1_19
  · exact z1_20
  · exact z2_0
  · exact z2_2
  · exact z2_3
  · exact z2_11
  · exact z2_12
  · exact z2_14
  · exact z2_15
  · exact z2_16
  · exact z2_17
  · exact z2_110
  · exact z2_114
  · exact z2_115

end P33.Z
end







open P33

theorem source : CWBounds.UpperBound 33 10 6 31 := by
  apply P33.reduce
  intro P
  obtain ⟨D⟩ := dualOf P
  obtain ⟨k,E,h⟩ := normDual D
  by_cases hk : k = 0
  · subst k; exact sixFalse E h
  obtain ⟨X,Y,sx,sz,_,hb,leadX,bound,_,cl,cp,pl⟩ := bitsDual E k h
  have he : k = 1 ∨ k = 2 := by omega
  exact Z.noDual k (fun i => Z.all_cover k i he) X Y sx sz leadX bound cl cp pl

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

theorem lift34 : CWBounds.UpperBound 34 10 7 150 :=
  CWJohnson.j1 source (by decide)

theorem solution : CWBounds.UpperBound 35 10 8 656 :=
  CWJohnson.j1 lift34 (by decide)

#print axioms solution
