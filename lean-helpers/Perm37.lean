import Mathlib
namespace Cap37.Cycle
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev V := Fin 7
abbrev E := V × V
def pos (e : E) := 7*e.1.val + e.2.val
def mask : List E → ℕ
  | [] => 0
  | e :: es => 2^pos e ||| mask es

def reps := (List.finRange 7).permutations'.map ((List.finRange 7).zip ·)
def L := reps.filter fun a =>
  let x := mask a
  let y := mask (a.map Prod.swap)
  decide (x < y) && x &&& y == 0

-- Transpose incidence from permutations to directed edges, then accumulate
-- masks with bit i iff permutation i meets us at least once, or at least twice.
def atEdge (e : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::r => (if a &&& e == 0 then 0 else 1) ||| (atEdge e r <<< 1)
def accum (P : List ℕ) : List E → ℕ × ℕ
  | [] => (0,0)
  | e::r =>
    let a := atEdge (2^pos e) P
    let b := accum P r
    (a ||| b.1, b.2 ||| (a &&& b.1))
def once (P : List ℕ) (x : List E) : ℕ :=
  let h := accum P x
  h.1 ^^^ h.2
def G (P : List (List E)) :=
  let Q := P.map mask
  P.map fun x => once Q x &&& once Q (x.map Prod.swap)

def remove (m i : ℕ) := m ^^^ (m &&& (2^i))
def cut (m a : ℕ) := m ^^^ (m &&& a)
-- k colors left, t options for current color, s uncolored
-- m full set, n clique goal
def pick (m : ℕ) :=
  let x := if m >>> 512 == 0 then 0 else 512
  let y := if m >>> (x+256) == 0 then x else x+256
  let z := if m >>> (y+128) == 0 then y else y+128
  let a := if m >>> (z+64) == 0 then z else z+64
  let b := if m >>> (a+32) == 0 then a else a+32
  let c := if m >>> (b+16) == 0 then b else b+16
  let d := if m >>> (c+8) == 0 then c else c+8
  let e := if m >>> (d+4) == 0 then d else d+4
  let f := if m >>> (e+2) == 0 then e else e+2
  if m >>> (f+1) == 0 then f else f+1

def look : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h::_, 0 => h
  | _::r, i+1 => look r i

def fail (A : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, n, m, k, s, t =>
    if s == 0 then true else if t != 0 then
      let i := pick t
      fail A f n m k (cut s (t &&& 2^i)) (cut (remove t i) (look A i))
    else if k != 0 then fail A f n m (k-1) s s
    else if n ≤ 1 then false else
      let i := pick s
      let r := remove m i &&& look A i
      fail A f n (remove m i) 0 (remove s i) 0 && fail A f (n-1) r (n-2) r 0

def check (P : List (List E)) := let m := 2^P.length-1; fail (G P) 1600 15 m 14 m 0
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
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (look A i).testBit j = true)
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
      let t' := cut (remove t i) (look A i)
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
      let r := remove m i &&& look A i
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

abbrev Perm := Equiv.Perm V

def graph (x : Perm) : List E := (List.finRange 7).zip ((List.finRange 7).map x)

theorem graph_mem (x : Perm) (e : E) : e ∈ graph x ↔ x e.1 = e.2 := by
  have h := List.zip_map' (f := id) (g := x) (l := List.finRange 7)
  rw [List.map_id] at h
  rcases e with ⟨a,b⟩
  simp [graph,h]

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

def cnt (p q : Perm) := (univ.filter (fun i => p i = q i)).card

private theorem no_fix {p : Perm} (h : ∀ i, p (p i) ≠ i) (i : V) : p i ≠ i := by
  intro he
  exact h i (by rw [he,he])

private theorem no_inv {p : Perm} (h : ∀ i, p (p i) ≠ i) (i : V) : p i ≠ p⁻¹ i := by
  intro he
  apply h i
  rw [he]; exact p.apply_symm_apply i

private theorem not_self {p : Perm} (h : ∀ i, p (p i) ≠ i) : p ≠ p⁻¹ :=
  fun he => no_inv h 0 (DFunLike.congr_fun he 0)

-- The 42 directed edges carry 210 incidences. Their second moment is at
-- least 1050, which forces *every* pair except the disjoint inverse to meet.
theorem regular (S : Finset Perm) (n : S.card = 30)
    (no : ∀ p ∈ S, ∀ i, p (p i) ≠ i) (inv : ∀ p ∈ S, p⁻¹ ∈ S)
    (meet : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → cnt p q ≤ 1)
    (p : Perm) (hp : p ∈ S) (q : Perm) (hq : q ∈ S) (hne : p ≠ q) (hne' : p⁻¹ ≠ q) :
    cnt p q = 1 := by
  let U := (univ : Finset E).filter (fun e => e.2 ≠ e.1)
  have hu : U.card = 42 := by decide +kernel
  let a (p : Perm) (e : E) : ℕ := if p e.1 = e.2 then 1 else 0
  let m (e : E) := ∑ p ∈ S, a p e
  have sum7 (p : Perm) (hp : p ∈ S) : ∑ e ∈ U, a p e = 7 := by
    have he : U.filter (fun e => p e.1 = e.2) = univ.image (fun x => (x,p x)) := by
      ext ⟨x,y⟩
      simp [U]; exact fun h => by subst y; apply no_fix (no p hp)
    simp only [a,← sum_filter,he,sum_const,smul_eq_mul,mul_one]
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    simp [V]
  have tot : ∑ e ∈ U, m e = 210 := by
    unfold m; rw [sum_comm,sum_congr rfl sum7]; simp [n]
  have lo : 1050 ≤ ∑ e ∈ U, m e * m e := by
    have aux (k : ℕ) : 10*k ≤ k*k+25 := by nlinarith [sq_nonneg ((k:ℤ)-5)]
    have h := sum_le_sum (s := U) (fun e _ => aux (m e))
    rw [←mul_sum,tot,sum_add_distrib,sum_const,hu] at h
    simp only [smul_eq_mul] at h
    omega
  have ident (p : Perm) (hp : p ∈ S) (q : Perm) : ∑ e ∈ U, a p e * a q e = cnt p q := by
    have he : U.filter (fun e => p e.1 = e.2 ∧ q e.1 = e.2) =
        (univ.filter (fun i => p i = q i)).image (fun x => (x,p x)) := by
      ext ⟨x,y⟩
      simp [U]; have := no_fix (no p hp) x; grind
    calc
      _ = ∑ e ∈ U, if p e.1 = e.2 ∧ q e.1 = e.2 then 1 else 0 := by
        apply sum_congr rfl; intro e _
        by_cases u : p e.1 = e.2 <;> by_cases v : q e.1 = e.2 <;> simp [a,u,v]
      _ = _ := by rw [←sum_filter,he,sum_const,card_image_of_injective _
                      (fun x y h => (Prod.mk.inj h).1)]; simp [cnt]
  have lo' : 1050 ≤ ∑ p ∈ S, ∑ q ∈ S, cnt p q := by
    rw [show (∑ p ∈ S, ∑ q ∈ S, cnt p q) = ∑ e ∈ U, m e * m e from ?_]
    · exact lo
    unfold m
    simp only [sum_mul_sum]
    rw [sum_comm (s := U)]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm (s := U)]
    exact sum_congr rfl fun y _ => (ident x hx y).symm
  let upper (x y : Perm) : ℕ := (if x = y then 6 else 0) + (if x⁻¹ ≠ y then 1 else 0)
  have bound (x) (hx : x ∈ S) (y) (hy : y ∈ S) : cnt x y ≤ upper x y := by
    by_cases h : x = y
    · subst y; simp [cnt,V,upper,(not_self (no x hx)).symm]
    by_cases t : x⁻¹ = y
    · subst y; simp only [cnt,no_inv (no x hx)]; simp
    simpa [upper,h,t] using meet x hx y hy h
  have eq : (∑ x ∈ S, ∑ y ∈ S, upper x y) = 1050 := by
    have aux (x) (hx : x ∈ S) : (∑ y ∈ S, upper x y) = 35 := by
      have e : S.filter (fun y => x⁻¹ ≠ y) = S.erase x⁻¹ := by ext; simp [eq_comm,and_comm]
      simp only [upper,sum_add_distrib]
      simp only [←sum_filter]; rw [e,sum_const,sum_const,card_erase_of_mem (inv x hx),n]
      have h : S.filter (fun y => x = y) = {x} := by ext; simp [eq_comm]; grind
      simp [h]
    rw [sum_congr rfl aux,sum_const,n]; rfl
  have ub := fun x hx => sum_le_sum (bound x hx)
  have he := (sum_eq_sum_iff_of_le ub).mp (le_antisymm (sum_le_sum ub) (eq.symm ▸ lo')) p hp
  have val := (sum_eq_sum_iff_of_le (bound p hp)).mp he q hq
  simpa [upper,hne,hne'] using val

theorem look_spec {X : List ℕ} {i : ℕ} (hi : i < X.length) : look X i = X[i] := by
  induction X generalizing i with
  | nil => simp at hi
  | cons a r ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

theorem atEdge_spec (e : E) (X : List ℕ) (i : ℕ) (hi : i < X.length) :
    (atEdge (2^pos e) X).testBit i = X[i].testBit (pos e) := by
  induction X generalizing i with
  | nil => simp at hi
  | cons a r ih =>
    cases i with
    | zero =>
      have hh : a &&& 2^pos e = 0 ↔ a.testBit (pos e) = false := by
        constructor
        · intro hz; have h := congrArg (fun z : ℕ => z.testBit (pos e)) hz
          simpa [Nat.testBit_and] using h
        intro hn
        apply Nat.eq_of_testBit_eq; intro j
        by_cases h : j = pos e <;> simp [Nat.testBit_and,h,hn,Ne.symm]
      cases he : a.testBit (pos e) <;> simp [atEdge,hh,he]
    | succ i =>
      have h : i < r.length := by simpa using hi
      rw [atEdge,Nat.testBit_or,Nat.testBit_shiftLeft]
      split <;> simp [ih i h,Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem once_spec (P : List (List E)) (i : ℕ) (hi : i < P.length)
    (x : List E) (hx : x.Nodup) (hc : (x.toFinset ∩ P[i].toFinset).card = 1) :
    (once (P.map mask) x).testBit i = true := by
  let Q := P.map mask
  have test (e : E) : (atEdge (2^pos e) Q).testBit i = true ↔ e ∈ P[i] := by
    rw [atEdge_spec _ _ _ (by simpa [Q]),List.getElem_map,mask_spec]
    simp [pos_inj.eq_iff]
  have fst (z : List E) : (accum Q z).1.testBit i = true ↔ ∃ e ∈ z, e ∈ P[i] := by
    induction z with
    | nil => simp [accum]
    | cons e z ih => simp [accum,Nat.testBit_or,test,ih]
  have snd (z : List E) (hz : z.Nodup) (h : (z.toFinset ∩ P[i].toFinset).card ≤ 1) :
      (accum Q z).2.testBit i = false := by
    induction z with
    | nil => simp [accum]
    | cons e z ih =>
      obtain ⟨he,hz⟩ := List.nodup_cons.mp hz
      have ch : (z.toFinset ∩ P[i].toFinset).card ≤ 1 := by
        refine le_trans (card_le_card ?_) h
        intro b hb; simp at hb ⊢; tauto
      rw [accum,Nat.testBit_or,ih hz ch,Nat.testBit_and]
      simp only [Bool.false_or,← Bool.not_eq_true,Bool.and_eq_true,test,fst]
      rintro ⟨he',b,hb,hb'⟩
      have eq : e = b := card_le_one.mp h _ (by simp [he']) _ (by simp [hb,hb'])
      exact he (eq.symm ▸ hb)
  have ha : (accum Q x).1.testBit i = true := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (x.toFinset ∩ P[i].toFinset).card by omega)
    simp at he
    exact (fst x).mpr ⟨e,he⟩
  change ((accum Q x).1 ^^^ (accum Q x).2).testBit i = true
  simp [Nat.testBit_xor,ha,snd x hx hc.le]
private theorem inv_graph (x : Perm) :
    ((graph x).map Prod.swap).toFinset = (graph x⁻¹).toFinset := by
  ext ⟨a,b⟩
  simp [graph_mem,eq_comm]; rw [x.eq_symm_apply,eq_comm]

private theorem graph_nd (x : Perm) : (graph x).Nodup := by
  have h := List.zip_map' (f := id) (g := x) (l := List.finRange 7)
  rw [List.map_id] at h
  rw [graph,h]
  apply List.Nodup.map _ (List.nodup_finRange _)
  exact fun _ _ he => (Prod.mk.inj he).1

private theorem graph_cnt (x y : Perm) :
    ((graph x).toFinset ∩ (graph y).toFinset).card = cnt x y := by
  have he : (graph x).toFinset ∩ (graph y).toFinset =
      (univ.filter (fun i => x i = y i)).image (fun i => (i,x i)) := by
    ext ⟨a,b⟩
    simp [graph_mem]; grind
  rw [he,card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]; rfl

private theorem graph_good {x : Perm} (h : ∀ i, x (x i) ≠ i) (c : code x < code x⁻¹) :
    graph x ∈ L := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨_,List.mem_permutations'.mpr ?_,rfl⟩,?_⟩
  · rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map x.injective) (List.nodup_finRange _)]
    intro i; simp [x.surjective i]
  rw [mask_ext (inv_graph x)]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true c,beq_iff_eq.mpr ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  change (code x &&& code x⁻¹).testBit i = Nat.testBit 0 i
  rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,code_spec,code_spec]
  constructor
  · rintro ⟨⟨a,rfl⟩,b,he⟩
    obtain ⟨rfl,hb⟩ := Prod.mk.inj (pos_inj he)
    exact (no_inv h _ hb.symm).elim
  · simp

private theorem exclude (hc : check L = true) (S : Finset Perm) (n : S.card = 30)
    (no : ∀ p ∈ S, ∀ i, p (p i) ≠ i) (inv : ∀ p ∈ S, p⁻¹ ∈ S)
    (meet : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → cnt p q ≤ 1) : False := by
  let T := S.filter fun p => code p < code p⁻¹
  have Tsub : T ⊆ S := filter_subset _ _
  have Tlt (p) (hp : p ∈ T) : code p < code p⁻¹ := (mem_filter.mp hp).2
  have Tinv (p) (hp : p ∈ T) (q) (hq : q ∈ T) : p⁻¹ ≠ q := by
    rintro rfl
    have h := Tlt _ hq
    rw [inv_inv] at h
    exact not_lt_of_ge h.le (Tlt _ hp)
  have Tsize : 15 ≤ T.card := by
    have h : S ⊆ T ∪ T.image Inv.inv := by
      intro x hx
      rcases lt_or_gt_of_ne (fun h => not_self (no x hx) (code_inj h)) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      exact mem_union_right _ (mem_image.mpr ⟨x⁻¹,mem_filter.mpr ⟨inv x hx,by rwa [inv_inv]⟩,inv_inv _⟩)
    have hh := (card_le_card h).trans (card_union_le _ _)
    have hi : (T.image Inv.inv).card ≤ T.card := card_image_le
    omega
  have idx (p : Perm) : ∃ j : ℕ, p ∈ T → ∃ hj : j < L.length, L[j] = graph p := by
    by_cases hp : p ∈ T
    · obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (graph_good (no p (Tsub hp)) (Tlt p hp))
      exact ⟨j,fun _ => ⟨hj,he⟩⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose g hg using idx
  have gi : Set.InjOn g T := by
    intro p hp q hq e
    obtain ⟨a,ha⟩ := hg p hp
    obtain ⟨b,hb⟩ := hg q hq
    exact code_inj (by unfold code; rw [←ha,←hb]; simp only [e])
  let X := T.image g
  let m := 2^L.length-1
  have hz : 15 ≤ X.card := by rw [show X = T.image g from rfl,card_image_of_injOn gi]; exact Tsize
  have hm : ∀ i ∈ X, m.testBit i = true := by
    intro i hi; obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    simpa [m,Nat.testBit_two_pow_sub_one] using (hg p hp).choose
  refine sound (G L) 1600 15 m 14 m 0 X ?_ hm hz ?_ (.inr (by simp)) hc
  swap
  · rw [part_all hm]; omega
  intro i hi j hj hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  obtain ⟨a,ha⟩ := hg p hp
  obtain ⟨b,hb⟩ := hg q hq
  have hne : p ≠ q := fun e => hn (congrArg g e)
  have h1 := regular S n no inv meet p (Tsub hp) q (Tsub hq) hne (Tinv _ hp _ hq)
  have h2 := regular S n no inv meet p⁻¹ (inv _ (Tsub hp)) q (Tsub hq) (Tinv _ hp _ hq) (by rwa [inv_inv])
  have hi : g p < (G L).length := by simpa [G] using a
  rw [look_spec hi]
  simp only [G,List.getElem_map,ha,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · exact once_spec _ _ b _ (graph_nd p) (by rw [hb,graph_cnt,h1])
  · exact once_spec _ _ b _ ((graph_nd p).map Prod.swap_injective) (by rw [hb,inv_graph,graph_cnt,h2])

-- The branch-and-bound step (kernel evaluation): 570 vertices, 20160
-- undirected edges. Greedily peel off independent sets of possible clique
-- members and branch on an uncovered vertex when 14 sets do not suffice.
private theorem check_ok : check L = true := by decide +kernel
end Cap37.Cycle

namespace Cap37
open Cycle

theorem cycleFalse (S : Finset (Equiv.Perm (Fin 7))) (n : S.card = 30)
    (no : ∀ p ∈ S, ∀ i, p (p i) ≠ i) (inv : ∀ p ∈ S, p⁻¹ ∈ S)
    (meet : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (Finset.univ.filter (fun i => p i = q i)).card ≤ 1) : False :=
  exclude check_ok S n no inv meet

#print axioms cycleFalse
end Cap37
