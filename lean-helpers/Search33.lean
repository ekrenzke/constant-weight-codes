import Mathlib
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
