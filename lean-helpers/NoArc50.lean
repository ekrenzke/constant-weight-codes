import Arc50
/-! Eliminate seven rows of the arc system by bit-mask intersection tests.
Each row is one permutation between the two surviving six-sets, packed
in both directions. The seven pools are filtered recursively by compatibility. -/
namespace Pack50.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev V := Fin 7
abbrev E := V × V
abbrev Row := ℕ × ℕ

def bit (e : E) : ℕ := 2^(7*e.1.val + e.2.val)
def mask : List E → ℕ
  | [] => 0
  | e :: es => bit e ||| mask es

def getRow (L : List E) : Row := (mask L, mask (L.map Prod.swap))

def poses (i : V) : List V := (List.finRange 7).erase i

def reps (e : E) := (poses e.2).permutations'.map ((poses e.1).zip ·)

def swaps := ([2,3,4,5,6] : List V).flatMap fun i => (([2,3,4,5,6] : List V).filter (· < i)).map fun j => (i,j)

def ren (p : E) (v : V) := if p.1 = v then p.2 else if p.2 = v then p.1 else v

def minimal (L : List E) := swaps.all fun p => mask L ≤ mask (L.map (Prod.map (ren p) (ren p)))

def first := ((reps (0,1)).filter fun L => ((getRow L).1 &&& (getRow L).2 == 0) && minimal L).map getRow

def pool (e : E) : List Row := ((reps e).map getRow).filter fun r => r.1 &&& r.2 == 0

def test (x y : ℕ) (e f : E) : Bool :=
  let z := x &&& y
  if e.1 == f.1 || e.2 == f.2 then z == 0 else z != 0 && z &&& (z-1) == 0

def fits (e : E) (r : Row) (f : E) (s : Row) := test r.1 s.1 e f && test r.2 s.1 e.swap f

abbrev Pool := E × List Row

def prune (e : E) (r : Row) (p : Pool) : Pool := (p.1, p.2.filter (fits e r p.1))

def fail : ℕ → List Pool → Bool
| 0, _ => false
| _+1, [] => false
| n+1, p :: ps => p.2.all fun r => fail n (ps.map (prune p.1 r))

def rest : List E := [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2)]

def pools : List Pool := ((0,1),first) :: rest.map fun e => (e,pool e)

theorem checked : fail 7 pools = true := by decide +kernel

open Finset

def renumber (Z : ArcSystem) (g : Equiv.Perm V) : ArcSystem where
  R i j := (Z.R (g.symm i) (g.symm j)).map (g.prodCongr g).toEmbedding
  src := by
    intro i j h a
    rw [filter_map,card_map]
    have e : (fun p : E => p.1 = a) ∘ (g.prodCongr g).toEmbedding =
        fun p : E => p.1 = g.symm a := by
      funext p; exact propext g.eq_symm_apply.symm
    simp only [e, Z.src (g.symm.injective.ne h),Equiv.apply_eq_iff_eq]
  tgt := by
    intro i j h a
    rw [filter_map,card_map]
    have e : (fun p : E => p.2 = a) ∘ (g.prodCongr g).toEmbedding =
        fun p : E => p.2 = g.symm a := by
      funext p; exact propext g.eq_symm_apply.symm
    simp only [e, Z.tgt (g.symm.injective.ne h),Equiv.apply_eq_iff_eq]
  ne := by
    intro i j h a b hab he
    subst b
    rw [mem_map_equiv] at hab
    exact Z.ne (g.symm.injective.ne h) (a := g.symm a) (b := g.symm a) hab rfl
  rev := by
    intro i j h a b
    rw [mem_map_equiv,mem_map_equiv]
    exact Z.rev (g.symm.injective.ne h) (g.symm a) (g.symm b)
  dot := by
    intro i j k l hij hkl h
    have h' : (g.symm i,g.symm j) ≠ (g.symm k,g.symm l) := by simpa using h
    rw [← map_inter,card_map,Z.dot (g.symm.injective.ne hij) (g.symm.injective.ne hkl) h']
    simp

theorem mem_poses {a i : V} : a ∈ poses i ↔ a ≠ i := by
  rw [poses,(List.nodup_finRange 7).mem_erase_iff]; simp

theorem rep_exists (Z : ArcSystem) (i j : V) (h : i ≠ j) :
    ∃ L ∈ reps (i,j), L.toFinset = Z.R i j := by
  have hx (a : V) : ∃ b, ∀ c, (a,c) ∈ Z.R i j ↔ a ≠ i ∧ b = c := by
    have H := Z.src h a
    by_cases e : a = i
    · rw [ite_eq_left e,card_eq_zero] at H
      refine ⟨0,fun c => ?_⟩
      have hh : (a,c) ∉ (Z.R i j).filter (fun p => p.1 = a) := by simp [H]
      simpa [e] using hh
    rw [ite_eq_right e,card_eq_one] at H
    obtain ⟨⟨b,d⟩,hd⟩ := H
    have hb := (mem_filter.mp (show (b,d) ∈ _ from hd.symm ▸ mem_singleton_self (b,d))).2
    change b = a at hb; subst b
    refine ⟨d, fun c => ?_⟩
    have hc := congrArg (fun t : Finset E => (a,c) ∈ t) hd
    simpa [e,eq_comm] using Iff.of_eq hc
  choose f hf using hx
  have hy (b : V) : ∃ a, ∀ c, (c,b) ∈ Z.R i j ↔ b ≠ j ∧ a = c := by
    have H := Z.tgt h b
    by_cases e : b = j
    · rw [ite_eq_left e,card_eq_zero] at H
      refine ⟨0,fun c => ?_⟩
      have hh : (c,b) ∉ (Z.R i j).filter (fun p => p.2 = b) := by simp [H]
      simpa [e] using hh
    rw [ite_eq_right e,card_eq_one] at H
    obtain ⟨⟨a,d⟩,hd⟩ := H
    have hb := (mem_filter.mp (show (a,d) ∈ _ from hd.symm ▸ mem_singleton_self (a,d))).2
    change d = b at hb; subst d
    refine ⟨a, fun c => ?_⟩
    have hc := congrArg (fun t : Finset E => (c,b) ∈ t) hd
    simpa [e,eq_comm] using Iff.of_eq hc
  choose g hg using hy
  have aux (a : V) (ha : a ∈ poses i) : f a ≠ j ∧ g (f a) = a :=
    (hg _ _).mp ((hf _ _).mpr ⟨mem_poses.mp ha,rfl⟩)
  have nod (a : V) : (poses a).Nodup := (List.nodup_finRange 7).erase _
  have nf : ((poses i).map f).Nodup := (nod i).map_on fun a ha b hb e =>
    (aux a ha).2.symm.trans ((congrArg g e).trans (aux b hb).2)
  have pm : ((poses i).map f).Perm (poses j) := by
    rw [List.perm_ext_iff_of_nodup nf (nod j)]
    intro a
    rw [mem_poses,List.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩; exact (aux b hb).1
    · intro e
      have hh := (hf _ _).mp ((hg a (g a)).mpr ⟨e,rfl⟩)
      exact ⟨g a,mem_poses.mpr hh.1,hh.2⟩
  refine ⟨(poses i).zip ((poses i).map f), List.mem_map.mpr ⟨_,List.mem_permutations'.mpr pm,rfl⟩,?_⟩
  have ez := List.zip_map' (f := id) (g := f) (l := poses i)
  rw [List.map_id] at ez
  rw [ez]
  ext ⟨a,b⟩; simp [mem_poses,hf]

def pos (e : E) := 7*e.1.val + e.2.val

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
    simp [bit,pos,Nat.testBit_two_pow,or_and_right,exists_or]

theorem mask_ext {L M : List E} (h : L.toFinset = M.toFinset) : mask L = mask M := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff,mask_spec,mask_spec,h]

theorem inter_bits (L M : List E) (i : ℕ) :
    (mask L &&& mask M).testBit i = true ↔ ∃ e ∈ L.toFinset ∩ M.toFinset, pos e = i := by
  rw [Nat.testBit_and,Bool.and_eq_true,mask_spec,mask_spec]
  constructor
  · rintro ⟨⟨e,he,rfl⟩,f,hf,h⟩
    have := pos_inj h; subst f
    exact ⟨e,mem_inter.mpr ⟨he,hf⟩,rfl⟩
  · rintro ⟨e,h,rfl⟩
    exact ⟨⟨_,(mem_inter.mp h).1,rfl⟩,_,(mem_inter.mp h).2,rfl⟩

theorem inter_zero {L M : List E} (h : (L.toFinset ∩ M.toFinset).card = 0) :
    mask L &&& mask M = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bool.eq_iff_iff,inter_bits,card_eq_zero.mp h]; simp

theorem inter_one {L M : List E} (h : (L.toFinset ∩ M.toFinset).card = 1) :
    ∃ n : ℕ, mask L &&& mask M = 2^n := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  refine ⟨pos x,Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [Bool.eq_iff_iff,inter_bits,hx,Nat.testBit_two_pow]; simp

theorem reversed {Z : ArcSystem} {e : E} (h : e.1 ≠ e.2) {L : List E}
    (hL : L.toFinset = Z.R e.1 e.2) : (L.map Prod.swap).toFinset = Z.R e.2 e.1 := by
  ext ⟨a,b⟩
  rw [← Z.rev h b a,← hL]
  simp

theorem test_ok {Z : ArcSystem} {e f : E} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (hne : e ≠ f) (hnr : e.swap ≠ f) {L M : List E}
    (hL : L.toFinset = Z.R e.1 e.2) (hM : M.toFinset = Z.R f.1 f.2) :
    test (mask L) (mask M) e f = true := by
  have hn : ¬(e.1 = f.2 ∧ e.2 = f.1) := fun h => hnr (Prod.ext h.2 h.1)
  have hh := Z.dot he hf hne
  rw [← hL,← hM] at hh
  by_cases h : e.1 = f.1 ∨ e.2 = f.2
  · rw [ite_eq_left (by tauto)] at hh
    simp [test,inter_zero hh]
    tauto
  · rw [ite_eq_right (by tauto)] at hh
    obtain ⟨n,hn⟩ := inter_one hh
    push Not at h
    simp [test,h.1,h.2,hn]

theorem ok {Z : ArcSystem} {e : E} (h : e.1 ≠ e.2) {L : List E}
    (hL : L.toFinset = Z.R e.1 e.2) : (getRow L).1 &&& (getRow L).2 = 0 := by
  apply inter_zero
  rw [reversed h hL,hL,Z.dot h h.symm (fun eq => h (congrArg Prod.fst eq))]
  simp

def Rep (Z : ArcSystem) (e : E) (r : Row) := ∃ L : List E, L.toFinset = Z.R e.1 e.2 ∧ getRow L = r

theorem fits_ok {Z : ArcSystem} {e f : E} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (hne : e ≠ f) (hnr : e.swap ≠ f) {r s : Row} (hr : Rep Z e r) (hs : Rep Z f s) :
    fits e r f s = true := by
  obtain ⟨L,hL,rfl⟩ := hr
  obtain ⟨M,hM,rfl⟩ := hs
  exact Bool.and_eq_true_iff.mpr ⟨test_ok he hf hne hnr hL hM,
    test_ok (e := e.swap) he.symm hf hnr hne (reversed he hL) hM⟩

-- Among all arc systems choose a minimum first mask. Swapping any two
-- labels from 2..6 cannot decrease this number, leaving seven candidates.
theorem first_exists (Z : ArcSystem) : ∃ Y : ArcSystem, ∃ r ∈ first, Rep Y (0,1) r := by
  classical
  let P (n : ℕ) := ∃ Y : ArcSystem, ∃ L : List E, L.toFinset = Y.R 0 1 ∧ mask L = n
  have hh : ∃ n, P n := by
    obtain ⟨L,_,hL⟩ := rep_exists Z 0 1 (by decide)
    exact ⟨_,Z,L,hL,rfl⟩
  obtain ⟨Y,M,hM,hmask⟩ := Nat.find_spec hh
  obtain ⟨L,hrep,hL⟩ := rep_exists Y 0 1 (by decide)
  have hmin : minimal L = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have fix : ∀ q ∈ swaps, ren q 0 = 0 ∧ ren q 1 = 1 := by decide +kernel
    let g := Equiv.swap p.1 p.2
    have hg : ren p = g := by
      funext a; simp [g,Equiv.swap_apply_def,ren,eq_comm]
    have h0 : g.symm 0 = 0 := g.symm_apply_eq.mpr ((congrFun hg 0).symm.trans (fix p hp).1).symm
    have h1 : g.symm 1 = 1 := g.symm_apply_eq.mpr ((congrFun hg 1).symm.trans (fix p hp).2).symm
    simp only [decide_eq_true_eq]
    rw [mask_ext (hL.trans hM.symm), hmask]
    refine Nat.find_min' hh ⟨renumber Y g,_,?_,rfl⟩
    change ((L.map (Prod.map (ren p) (ren p))).toFinset = (Y.R (g.symm 0) (g.symm 1)).map _)
    rw [h0,h1,←hL,hg]
    ext a
    rw [List.mem_toFinset,List.mem_map,mem_map]
    simp only [List.mem_toFinset]; rfl
  refine ⟨Y,getRow L,?_,L,hL,rfl⟩
  exact List.mem_map.mpr ⟨L,List.mem_filter.mpr ⟨hrep,by simp [ok (e := (0,1)) (Z := Y) (by decide) hL,hmin]⟩,rfl⟩

def witness (Z : ArcSystem) (p : Pool) := p.1.1 ≠ p.1.2 ∧ ∃ r ∈ p.2, Rep Z p.1 r

theorem pool_witness (Z : ArcSystem) (e : E) (he : e.1 ≠ e.2) : witness Z (e,pool e) := by
  obtain ⟨L,hrep,hL⟩ := rep_exists Z e.1 e.2 he
  refine ⟨he,getRow L, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨L,hrep,rfl⟩,?_⟩,L,hL,rfl⟩
  exact beq_iff_eq.mpr (ok (e := e) (Z := Z) he hL)

def apart (e f : E) := e ≠ f ∧ e.swap ≠ f
instance (e f : E) : Decidable (apart e f) := by unfold apart; infer_instance

theorem survives (Z : ArcSystem) (n : ℕ) (ps : List Pool)
    (hw : ∀ p ∈ ps, witness Z p) (hd : (ps.map Prod.fst).Pairwise apart) : fail n ps = false := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      obtain ⟨hp,r,hr,hR⟩ := hw p (by simp)
      rw [List.map_cons,List.pairwise_cons] at hd
      rw [fail,Bool.eq_false_iff]
      intro h
      have h' := List.all_eq_true.mp h r hr
      apply Bool.false_ne_true
      refine (ih _ ?_ ?_).symm.trans h'
      · intro z hz
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
        obtain ⟨hf,s,hs,hS⟩ := hw q (by simp [hq])
        obtain ⟨hne,hnr⟩ := hd.1 q.1 (List.mem_map.mpr ⟨q,hq,rfl⟩)
        exact ⟨hf,s,List.mem_filter.mpr ⟨hs,fits_ok hp hf hne hnr hR hS⟩,hS⟩
      · rw [List.map_map]; exact hd.2

end Pack50.Search

namespace Pack50
open Search

theorem noArc (Z : ArcSystem) : False := by
  obtain ⟨Y,r,hr,hR⟩ := first_exists Z
  have hw : ∀ p ∈ pools, witness Y p := by
    intro p hp
    obtain h | h := List.mem_cons.mp hp
    · subst p; exact ⟨by decide,r,hr,hR⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact pool_witness Y e ((show ∀ e ∈ rest, e.1 ≠ e.2 by decide +kernel) e he)
  have hd : (pools.map Prod.fst).Pairwise apart := by
    change ((0,1) :: rest).Pairwise apart
    decide +kernel
  exact Bool.false_ne_true ((survives Y 7 pools hw hd).symm.trans checked)
end Pack50
#print axioms Pack50.noArc
