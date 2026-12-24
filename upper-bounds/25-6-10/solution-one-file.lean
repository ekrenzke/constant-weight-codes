import CWBounds
import Mathlib

section
-- Core25

open Finset
namespace Shell25
abbrev Pt := Fin 25
abbrev W := Finset Pt
abbrev Fam := Finset W
def layer (n : ℕ) : Fam := (univ : W).powersetCard n
def holes (C : Fam) := (layer 10).filter fun B => ∀ X ∈ C, (B ∩ X).card ≤ 8
def mids (C : Fam) := (layer 11).filter fun S => ∀ X ∈ C, ¬ X ⊆ S
def tops (C : Fam) := (layer 12).filter fun U => ∃ X ∈ C, X ⊆ U
def t (C : Fam) (S : W) : ℤ := (C.filter fun X => (S ∩ X).card = 9).card
def h (C : Fam) (S : W) : ℤ := if t C S = 0 then 1 else 0
def g (C : Fam) (S : W) : ℤ := if 1 ≤ t C S ∧ t C S ≤ 4 then 1 else 0
def e (C : Fam) (S : W) : ℤ := if 1 ≤ t C S ∧ t C S ≤ 3 then 1 else 0
def midB (C : Fam) (B : W) := (mids C).filter fun S => B ⊆ S
def midU (C : Fam) (U : W) := (mids C).filter fun S => S ⊆ U
def k (C : Fam) (B : W) : ℤ := ∑ S ∈ midB C B, h C S
def l (C : Fam) (B : W) : ℤ := ∑ S ∈ midB C B, g C S
def E (C : Fam) (B : W) : ℤ := ∑ S ∈ midB C B, e C S
def K (C : Fam) (U : W) : ℤ := ∑ S ∈ midU C U, h C S
def L (C : Fam) (U : W) : ℤ := ∑ S ∈ midU C U, g C S
def D (C : Fam) (U : W) : ℤ := (∑ S ∈ midU C U, (5 - t C S)) - 1
end Shell25

end

section
-- Charge25

open Finset
namespace Shell25
namespace Charge
variable {C : Fam} {S T U B : W}
set_option maxHeartbeats 800000

lemma step {A B : W} (ha : A ⊆ B) (hb : B.card = A.card + 1) :
    ∃ x ∈ B, x ∉ A ∧ insert x A = B := by
  obtain ⟨x, hx⟩ := card_eq_one.mp (show (B \ A).card = 1 by rw [card_sdiff_of_subset ha]; omega)
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (show x ∈ B \ A by rw [hx]; exact mem_singleton_self _)
  refine ⟨x,h1,h2,?_⟩
  simpa [hx] using sdiff_union_of_subset ha

lemma sumDown {R : Type} [AddCommMonoid R] (F : Fam) (X : W) (f : W → R)
    (hX : ∀ x ∈ X, X.erase x ∈ F) (hF : ∀ Y ∈ F, X.card = Y.card+1) :
    ∑ Y ∈ F with Y ⊆ X, f Y = ∑ x ∈ X, f (X.erase x) := by
  symm
  refine sum_bij (fun x _ => X.erase x) ?_ ?_ ?_ (by intros; rfl)
  · exact fun x hx => mem_filter.mpr ⟨hX x hx, erase_subset _ _⟩
  · exact fun _ h _ _ => (erase_inj X h).mp
  · intro Y hY
    obtain ⟨hy, hs⟩ := mem_filter.mp hY
    obtain ⟨x,hx,hn,he⟩ := step hs (hF Y hy)
    exact ⟨x,hx,by rw [← he,erase_insert hn]⟩

lemma sumUp (F : Fam) (X : W) (f : W → ℤ)
    (hX : ∀ x, x ∉ X → insert x X ∈ F) (hF : ∀ Y ∈ F, Y.card = X.card+1) :
    ∑ Y ∈ F with X ⊆ Y, f Y = ∑ x ∈ univ \ X, f (insert x X) := by
  symm
  refine sum_bij (fun x _ => insert x X) ?_ ?_ ?_ (by intros; rfl)
  · exact fun x hx => mem_filter.mpr ⟨hX x (mem_sdiff.mp hx).2, subset_insert _ _⟩
  · intro x hx y _ he
    exact (mem_insert.mp (he ▸ (mem_insert_self x X) : x ∈ insert y X)).resolve_right (mem_sdiff.mp hx).2
  · intro Y hY
    obtain ⟨hy, hs⟩ := mem_filter.mp hY
    obtain ⟨x,_,hn,he⟩ := step hs (hF Y hy)
    exact ⟨x,mem_sdiff.mpr ⟨mem_univ _,hn⟩,he⟩

lemma sizeS (hs : S ∈ mids C) : S.card = 11 := (mem_powersetCard.mp (mem_filter.mp hs).1).2
lemma yfrom (S : W) : (univ \ S : W).card = 25 - S.card := by
  rw [card_sdiff_of_subset (subset_univ _)]
  simp [Pt]

lemma alg (k l e r : ℤ) (hk : 1 ≤ k) (hel : e ≤ l) (he : 0 ≤ e) (hl : l ≤ 15)
    (hr : 1 ≤ r) (hre : r ≤ k+e) :
    2*r*(5-l-3*e-max 0 (l-10)) ≤ k*(10-2*l+5*max (k-r) 0) := by
  have hm : 0 ≤ max 0 (l-10) := le_max_left _ _
  by_cases h : k ≤ r
  · rw [max_eq_right (by omega : k-r ≤ 0)]
    by_cases hp : 5-l ≤ 0
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr hp),mul_nonneg (by omega : 0 ≤ r) hm]
    by_cases ez : e = 0
    · have : r = k := by omega
      nlinarith [mul_nonneg (by omega : 0 ≤ r) hm]
    by_cases ke : k = 1
    · subst k
      by_cases ee : e = 1
      · have : r ≤ 2 := by omega
        subst e
        nlinarith [mul_nonneg (by omega : 0 ≤ r) hm]
      nlinarith [mul_nonneg (by omega : 0 ≤ r) (by omega : 3*e-(5-l) ≥ 0),mul_nonneg (by omega : 0 ≤ r) hm]
    nlinarith [mul_nonneg (by omega : 0 ≤ r-k) (by omega : 0 ≤ l),mul_nonneg (by omega : 0 ≤ r) hm,
      mul_nonneg (by omega : 0 ≤ r-2) he]
  rw [max_eq_left (by omega : 0 ≤ k-r)]
  have hh : 0 ≤ 2*r*(3*e+max 0 (l-10)) := mul_nonneg (by omega) (by omega)
  by_cases good : 0 ≤ 10-2*l+5*k
  · nlinarith [mul_nonneg (by omega : 0 ≤ k-r) good]
  have : k = 2 ∨ k = 3 := by omega
  rcases this with h2|h3
  · subst k
    have : r = 1 := by omega
    subst r
    omega
  subst k
  have : r = 1 ∨ r = 2 := by omega
  rcases this with a|a <;> subst r <;> omega

def loss (C : Fam) (B : W) : ℤ := 5-l C B-3*E C B-max 0 (l C B-10)
def pay (C : Fam) (B : W) : ℚ := (loss C B : ℚ) / k C B

lemma lowerSet (hu : U ∈ layer 12) (ho : U ∉ tops C) {x : Pt} (hx : x ∈ U) : U.erase x ∈ mids C := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,?_⟩
  · rw [card_erase_of_mem hx, (mem_powersetCard.mp hu).2]
  · intro X hX sub
    exact ho (mem_filter.mpr ⟨hu,X,hX,sub.trans (erase_subset _ _)⟩)

section RowCol
variable (S : W) (C : Fam)
def repl (x y : Pt) : W := insert y (S.erase x)
def big (y : Pt) : ℤ := if 4 ≤ K C (insert y S) then 1 else 0
def r : ℤ := 1 + ∑ y ∈ univ \ S, big S C y
def extras (x y : Pt) : ℤ := (1 - big S C y) * h C (repl S x y)
end RowCol

variable (nt : ∀ {U : W}, S ⊆ U → U.card = 12 → U ∉ tops C)
lemma upMem (hs : S ∈ mids C) {y : Pt} (hy : y ∈ univ \ S) : insert y S ∈ layer 12 := by
  exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem (mem_sdiff.mp hy).2, sizeS hs]⟩
include nt in
lemma upN (hs : S ∈ mids C) {y : Pt} (hy : y ∈ univ \ S) : insert y S ∉ tops C :=
  nt (subset_insert _ _) (mem_powersetCard.mp (upMem hs hy)).2

include nt in
lemma row (hs : S ∈ mids C) {x : Pt} (hx : x ∈ S) (f : W → ℤ) :
    (∑ T ∈ midB C (S.erase x), f T) = f S + ∑ y ∈ univ \ S, f (repl S x y) := by
  have eq : univ \ S.erase x = insert x (univ \ S) := by
    ext z; by_cases hz : z = x <;> simp [hz]
  have ha : ∀ y, y ∉ S.erase x → insert y (S.erase x) ∈ mids C := by
    intro y hy
    by_cases yx : y = x
    · simpa [yx,insert_erase hx] using hs
    have ym : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,fun h => hy (mem_erase.mpr ⟨yx,h⟩)⟩
    simpa [erase_insert_of_ne yx] using lowerSet (upMem hs ym) (upN nt hs ym) (mem_insert_of_mem hx)
  rw [midB,sumUp _ _ _ ha (fun Y hy => by rw [sizeS hy,card_erase_of_mem hx,sizeS hs]),eq,
    sum_insert (by simp [hx]),insert_erase hx]
  rfl

include nt in
lemma col (hs : S ∈ mids C) {y : Pt} (hy : y ∈ univ \ S) (f : W → ℤ) :
    (∑ T ∈ midU C (insert y S), f T) = f S + ∑ x ∈ S, f (repl S x y) := by
  have yn := (mem_sdiff.mp hy).2
  rw [midU,sumDown _ _ _ (fun _ hx => lowerSet (upMem hs hy) (upN nt hs hy) hx)
    (fun Y hY => by rw [sizeS hY,card_insert_of_notMem yn, sizeS hs]),sum_insert yn,erase_insert yn]
  congr 1
  apply sum_congr rfl
  intro x hx
  have hn : y ≠ x := fun he => yn (he.symm ▸ hx)
  rw [erase_insert_of_ne hn]
  rfl

lemma hge (C : Fam) (T : W) : 0 ≤ h C T := by unfold h; split <;> omega
lemma ege (C : Fam) (T : W) : 0 ≤ e C T := by unfold e; split <;> omega
lemma egl (C : Fam) (T : W) : e C T ≤ g C T ∧ g C T ≤ 1 := by
  unfold e g; split_ifs <;> omega
lemma big01 (C : Fam) (S : W) (y : Pt) : 0 ≤ big S C y ∧ big S C y ≤ 1 := by unfold big; split <;> omega
lemma rge (C : Fam) (S : W) : 1 ≤ r S C := by
  unfold r; exact le_add_of_nonneg_right (sum_nonneg fun y _ => (big01 C S y).1)

variable (op : ∀ {U : W}, U ∈ layer 12 → U ∉ tops C → 1 ≤ K C U →
  (K C U ≥ 4 ∧ K C U + (∑ T ∈ midU C U, e C T) = 12) ∨
  (K C U ≤ 3 ∧ 8 + 5*(K C U-1) ≤ 2*L C U))

include nt op in
lemma localU (hs : S ∈ mids C) (hz : t C S = 0) {y : Pt} (hy : y ∈ univ \ S) :
    (∀ x ∈ S, big S C y ≤ h C (repl S x y) + e C (repl S x y)) ∧
    8*(1-big S C y) ≤ ∑ x ∈ S, (2*g C (repl S x y)-5*extras S C x y) := by
  have hk : K C (insert y S) = 1 + ∑ x ∈ S, h C (repl S x y) := by
    rw [K,col nt hs hy]; simp [h,hz]
  have hg : L C (insert y S) = ∑ x ∈ S, g C (repl S x y) := by
    rw [L,col nt hs hy]; simp [g,hz]
  have hp : 1 ≤ K C (insert y S) := by rw [hk]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hge _ _)
  rcases op (upMem hs hy) (upN nt hs hy) hp with ⟨h4,he⟩|⟨h3,hl⟩
  · have hb : big S C y = 1 := ite_eq_left h4
    have eq : ∑ x ∈ S, (1-h C (repl S x y)-e C (repl S x y)) = 0 := by
      rw [col nt hs hy (e C), show e C S = 0 by simp [e,hz]] at he
      rw [sum_sub_distrib,sum_sub_distrib,sum_const,sizeS hs]
      norm_num
      omega
    have ha : ∀ x ∈ S, 0 ≤ 1-h C (repl S x y)-e C (repl S x y) := by
      intros; unfold h e; split_ifs <;> omega
    constructor
    · intro x hx
      have ht := (sum_eq_zero_iff_of_nonneg ha).mp eq x hx
      omega
    · simp only [extras,hb,sub_self,zero_mul,mul_zero,sub_zero]
      exact sum_nonneg fun x _ => mul_nonneg (by decide) ((ege _ _).trans (egl _ _).1)
  have hb : big S C y = 0 := ite_eq_right (by omega)
  constructor
  · intro x _; rw [hb]; exact add_nonneg (hge _ _) (ege _ _)
  · simp only [extras,hb,sub_zero,one_mul,sum_sub_distrib,← mul_sum]
    omega

include nt op in
lemma perRow (hs : S ∈ mids C) (hz : t C S = 0) {x : Pt} (hx : x ∈ S) :
    2*(r S C : ℚ)*pay C (S.erase x) ≤
      ↑(10 - ∑ y ∈ univ \ S, (2*g C (repl S x y)-5*extras S C x y) : ℤ) := by
  let B := S.erase x
  have he : 0 ≤ E C B := sum_nonneg fun _ _ => ege _ _
  have hl : E C B ≤ l C B := sum_le_sum fun _ _ => (egl _ _).1
  have hk : k C B = 1 + ∑ y ∈ univ \ S, h C (repl S x y) := by
    rw [k,row nt hs hx]; simp [h,hz]
  have hg : l C B = ∑ y ∈ univ \ S, g C (repl S x y) := by
    rw [l,row nt hs hx]; simp [g,hz]
  have hE : E C B = ∑ y ∈ univ \ S, e C (repl S x y) := by
    rw [E,row nt hs hx]; simp [e,hz]
  have hk1 : 1 ≤ k C B := by rw [hk]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hge _ _)
  have hg1 : l C B ≤ 15 := by
    rw [hg]
    refine le_trans (sum_le_sum (fun y _ => (egl C (repl S x y)).2)) ?_
    norm_num [yfrom, sizeS hs]
  have hre : r S C ≤ k C B + E C B := by
    rw [r,hk,hE,add_assoc,← sum_add_distrib]
    exact add_le_add_right (sum_le_sum fun y hy => (localU nt op hs hz hy).1 x hx) _
  have hmax : max (k C B-r S C) 0 ≤ ∑ y ∈ univ \ S, extras S C x y := by
    apply max_le
    · rw [hk,r,add_sub_add_left_eq_sub,← sum_sub_distrib]
      refine sum_le_sum fun y _ => ?_
      unfold extras big h
      split_ifs <;> omega
    · refine sum_nonneg fun y _ => mul_nonneg (sub_nonneg.mpr (big01 C S y).2) (hge _ _)
  have hi : 2*r S C*loss C B ≤ (10 - ∑ y ∈ univ \ S, (2*g C (repl S x y)-5*extras S C x y))* k C B := by
    unfold loss
    refine le_trans (alg _ _ _ _ hk1 hl he hg1 (rge C S) hre) ?_
    rw [sum_sub_distrib,← mul_sum,← mul_sum,← hg,mul_comm (k C B)]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  change _ * ((loss C B : ℚ) / (k C B : ℚ)) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast (by omega : 0 < k C B))]
  exact_mod_cast hi

include nt op in
lemma perZero (hs : S ∈ mids C) (hz : t C S = 0) :
    (∑ x ∈ S, pay C (S.erase x)) ≤ 4 := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2*(r S C : ℚ) by exact_mod_cast (by have := rge C S; omega : 0 < 2*r S C))
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun _ hx => perRow nt op hs hz hx)) ?_
  rw [← Int.cast_sum]
  suffices (∑ x ∈ S, (10 - ∑ y ∈ univ \ S, (2*g C (repl S x y)-5*extras S C x y))) ≤ 2*r S C*4 by
    exact_mod_cast this
  have ha := sum_le_sum fun y hy => (localU nt op hs hz hy).2
  rw [← mul_sum,sum_sub_distrib,sum_const,yfrom,sizeS hs] at ha
  rw [sum_sub_distrib,sum_const,sizeS hs,sum_comm,r]
  norm_num at ha ⊢
  omega

end Charge
end Shell25

end

section
-- Tot25

open Finset
namespace Shell25
variable {C : Fam} (hc : CWBounds.IsCode 25 6 10 C)

private lemma tot_layer {X : W} {k : ℕ} : X ∈ layer k ↔ X.card = k := by
  simp [layer]

private lemma tot_split (S X : W) (k a : ℕ) (he : a ≤ k) :
    ((S.powersetCard k).filter fun B => (B ∩ X).card = a).card =
      (S ∩ X).card.choose a * (S \ X).card.choose (k-a) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  have hh (p : W × W) (hp : p ∈ (S ∩ X).powersetCard a ×ˢ (S \ X).powersetCard (k-a)) :
      (p.1 ∪ p.2) ∩ X = p.1 ∧ (p.1 ∪ p.2) \ X = p.2 := by
    simp only [mem_product, mem_powersetCard] at hp
    have ha := hp.1.1
    have hb := hp.2.1
    constructor <;> grind

  · refine card_bij' (fun B _ => (B ∩ X, B \ X)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro B hb
      simp only [mem_filter, mem_powersetCard, mem_product] at *
      have hi := card_sdiff_add_card_inter B X
      exact ⟨⟨by grind, hb.2⟩, by grind, by omega⟩
    · intro p hp
      have hei := (hh p hp).1
      have hed := (hh p hp).2
      simp only [mem_filter, mem_powersetCard, mem_product] at hp ⊢
      have hi := card_sdiff_add_card_inter (p.1 ∪ p.2) X
      rw [hei, hed] at hi
      exact ⟨⟨by grind, by omega⟩, by rw [hei,hp.1.2]⟩
    · intro B _; ext i; simp
    · intro p hp; exact Prod.ext (hh p hp).1 (hh p hp).2

private lemma tot_unique (A : Fam) (R : W → W → Prop) [DecidableRel R]
    (u : ∀ B ∈ A, ∀ X ∈ C, ∀ Y ∈ C, R B X → R B Y → X = Y) :
    (((A.filter fun B => ∃ X ∈ C, R B X).card) : ℤ) =
    ∑ X ∈ C, ((A.filter fun B => R B X).card : ℤ) := by
  classical
  simp only [← sum_boole]
  rw [sum_comm (s := C)]
  refine sum_congr rfl fun B hb => ?_
  split_ifs with hp
  · obtain ⟨X,hx,hr⟩ := hp
    rw [sum_eq_single_of_mem X hx]
    · simp [hr]
    · intro Y hy hne
      exact ite_eq_right (fun h => hne (u B hb Y hy X hx h hr))
  · exact (sum_eq_zero fun X hx => ite_eq_right fun h => hp ⟨X,hx,h⟩).symm

include hc
private lemma tot_dist {X Y : W} (hx : X ∈ C) (hy : Y ∈ C) (hne : X ≠ Y) :
    13 ≤ (X ∪ Y).card := by
  have hi := hc.2 X hx Y hy hne
  have h1 := hc.1 X hx
  have h2 := hc.1 Y hy
  have h3 := card_union_le (X \ Y) (Y \ X)
  have h4 := card_sdiff_add_card_inter X Y
  have h5 := card_sdiff_add_card_inter Y X
  rw [inter_comm] at h5
  have h6 := card_union_add_card_inter X Y
  omega

private lemma tot_near {B X Y : W} (hb : B.card = 10) (hx : X ∈ C) (hy : Y ∈ C)
    (hx' : 9 ≤ (B ∩ X).card) (hy' : 9 ≤ (B ∩ Y).card) : X = Y := by
  by_contra hn
  have h := tot_dist hc hx hy hn
  have hx1 := hc.1 X hx
  have hy1 := hc.1 Y hy
  have hi := card_sdiff_add_card_inter X B
  have hj := card_sdiff_add_card_inter Y B
  rw [inter_comm] at hi hj
  have hk := card_le_card (show X ∪ Y ⊆ B ∪ (X \ B) ∪ (Y \ B) by grind)
  have hu := card_union_le (B ∪ (X \ B)) (Y \ B)
  have hv := card_union_le B (X \ B)
  omega

private lemma tot_mid_lt {S X : W} (hs : S ∈ mids C) (hx : X ∈ C) : (S ∩ X).card ≤ 9 := by
  have hi := (mem_filter.mp hs).2 X hx
  have h1 := hc.1 X hx
  by_contra hn
  have he := eq_of_subset_of_card_le (inter_subset_right : S ∩ X ⊆ X) (by omega)
  exact hi (he ▸ (inter_subset_left : S ∩ X ⊆ S))

private lemma tot_mid_count {S : W} (hs : S ∈ mids C) :
    (((S.powersetCard 10).filter fun B => ∃ X ∈ C, 9 ≤ (B ∩ X).card).card : ℤ) = 2*t C S := by
  rw [tot_unique _ (fun B X => 9 ≤ (B ∩ X).card)
    (fun _ hb _ hx _ hy => tot_near hc (mem_powersetCard.mp hb).2 hx hy)]
  unfold t
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl fun X hx => ?_
  have hl := tot_mid_lt hc hs hx
  have hu := tot_layer.mp (mem_filter.mp hs).1
  have hi := card_sdiff_add_card_inter S X
  have eq : ((S.powersetCard 10).filter fun B => 9 ≤ (B ∩ X).card) =
      ((S.powersetCard 10).filter fun B => (B ∩ X).card = 9) := by
    refine filter_congr fun B hb => ?_
    have hd := card_le_card (inter_subset_inter (mem_powersetCard.mp hb).1 (Subset.refl X))
    omega
  rw [eq, tot_split S X 10 9 (by decide)]
  split_ifs with hh
  · rw [hh, show (S \ X).card = 2 by omega]; decide
  · rw [Nat.choose_eq_zero_of_lt (show (S ∩ X).card < 9 by omega)]; simp
theorem holeS {S : W} (hs : S ∈ mids C) : (((holes C).filter fun B => B ⊆ S).card : ℤ) = 11-2*t C S := by
  have h := tot_mid_count hc hs
  have eq : ((holes C).filter fun B => B ⊆ S) = ((S.powersetCard 10).filter fun B => ¬∃ X ∈ C, 9 ≤ (B ∩ X).card) := by
    ext B
    simp only [mem_filter, holes, tot_layer, mem_powersetCard, not_exists, not_and]
    grind
  have hd := card_filter_add_card_filter_not (s := S.powersetCard 10) (fun B => ∃ X ∈ C, 9 ≤ (B ∩ X).card)
  rw [card_powersetCard, tot_layer.mp (mem_filter.mp hs).1, show (11:ℕ).choose 10 = 11 by decide] at hd
  rw [eq]
  rw [← Int.natCast_inj] at hd
  rw [Nat.cast_add,h] at hd
  exact (eq_sub_of_add_eq' hd)

theorem tle {S : W} (hs : S ∈ mids C) : t C S ≤ 5 := by
  have h := holeS hc hs
  omega

private lemma tot_full {X : W} (hx : X ∈ C) {k a : ℕ} (hak : a ≤ k) :
    ((layer k).filter fun B => (B ∩ X).card = a).card =
      (10:ℕ).choose a * (15:ℕ).choose (k-a) := by
  have h : ((univ : W) \ X).card = 15 := by
    have hi := card_sdiff_add_card_inter (univ : W) X
    simp only [univ_inter, card_univ, Fintype.card_fin, hc.1 X hx] at hi
    omega
  unfold layer
  rw [tot_split _ _ _ _ hak, h, univ_inter, hc.1 X hx]

private lemma tot_sup {X : W} (hx : X ∈ C) {k : ℕ} (hak : 10 ≤ k) :
    ((layer k).filter fun B => X ⊆ B).card = (15:ℕ).choose (k-10) := by
  have eq : ((layer k).filter fun B => X ⊆ B) = ((layer k).filter fun B => (B ∩ X).card = 10) := by
    refine filter_congr fun B _ => ⟨fun h => ?_,fun h => ?_⟩
    · rw [inter_eq_right.mpr h,hc.1 X hx]
    · exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by rw [h, hc.1 X hx]))
  rw [eq,tot_full hc hx hak,Nat.choose_self,one_mul]

private lemma tot_contain {k : ℕ} (hl : 10 ≤ k) (hu : k ≤ 12) :
    (((layer k).filter fun B => ∃ X ∈ C, X ⊆ B).card : ℤ) = (15:ℕ).choose (k-10)*(C.card : ℤ) := by
  rw [tot_unique _ (fun B X => X ⊆ B)]
  · rw [sum_congr rfl (g := fun _ => ((15:ℕ).choose (k-10) : ℤ)) (fun X hx => by rw [tot_sup hc hx hl]), sum_const, nsmul_eq_mul, mul_comm]
  · intro B hb X hx Y hy hx' hy'
    by_contra hne
    have h1 := tot_dist hc hx hy hne
    have h2 := card_le_card (union_subset hx' hy')
    have h3 := tot_layer.mp hb
    omega

theorem holeNum : ((holes C).card : ℤ) = 3268760-151*C.card := by
  have h : (((layer 10).filter fun B => ∃ X ∈ C, 9 ≤ (B ∩ X).card).card : ℤ) = 151*C.card := by
    rw [tot_unique _ (fun B X => 9 ≤ (B ∩ X).card)
      (fun _ hb _ hx _ hy => tot_near hc (tot_layer.mp hb) hx hy)]
    rw [sum_congr rfl (g := fun _ => (151:ℤ)) ?_, sum_const, nsmul_eq_mul, mul_comm]
    intro X hx
    have ha := card_filter_add_card_filter_not (s := (layer 10).filter fun B => 9 ≤ (B ∩ X).card)
      (fun B => (B ∩ X).card = 9)
    rw [filter_filter, filter_filter] at ha
    have he : ∀ B ∈ layer 10, 9 ≤ (B ∩ X).card ∧ ¬(B ∩ X).card = 9 ↔ (B ∩ X).card = 10 := by
      intro B hb
      have h1 := tot_layer.mp hb
      have h2 := card_le_card (inter_subset_left : B ∩ X ⊆ B)
      omega
    rw [filter_congr he, filter_congr (show ∀ B ∈ layer 10, 9 ≤ (B ∩ X).card ∧ (B ∩ X).card = 9 ↔ (B ∩ X).card = 9 by intros; omega), tot_full hc hx (by decide),tot_full hc hx (by decide)] at ha
    rw [← ha]; decide
  have eq : holes C = ((layer 10).filter fun B => ¬∃ X ∈ C, 9 ≤ (B ∩ X).card) := by
    ext B; simp only [holes,mem_filter,not_exists,not_and]; grind
  have hd := card_filter_add_card_filter_not (s := layer 10) (fun B => ∃ X ∈ C, 9 ≤ (B ∩ X).card)
  rw [show (layer 10).card = 3268760 by simp [layer,Pt]; decide] at hd
  rw [eq]
  rw [← Int.natCast_inj,Nat.cast_add,h] at hd
  exact eq_sub_of_add_eq' hd

theorem midNum : ((mids C).card : ℤ) = 4457400-15*C.card := by
  have h := tot_contain hc (k := 11) (by decide) (by decide)
  rw [show (15:ℕ).choose (11-10) = 15 by decide] at h
  have eq : mids C = ((layer 11).filter fun B => ¬∃ X ∈ C, X ⊆ B) := by
    ext B; simp [mids]
  have hd := card_filter_add_card_filter_not (s := layer 11) (fun B => ∃ X ∈ C, X ⊆ B)
  rw [show (layer 11).card = 4457400 by simp [layer,Pt]; decide] at hd
  rw [eq]
  rw [← Int.natCast_inj,Nat.cast_add,h] at hd
  exact eq_sub_of_add_eq' hd

theorem tsum : (∑ S ∈ mids C, t C S) = 1050*(C.card:ℤ) := by
  unfold t
  simp only [← sum_boole]
  rw [sum_comm, sum_congr rfl (g := fun _ => (1050:ℤ)) ?_, sum_const,nsmul_eq_mul,mul_comm]
  intro X hx
  rw [sum_boole]
  have he : ((mids C).filter fun S => (S ∩ X).card = 9) = ((layer 11).filter fun S => (S ∩ X).card = 9) := by
    ext S
    simp only [mids,mem_filter,tot_layer]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    intro Y hy hy'
    by_cases hh : X = Y
    · subst Y
      have h1 := h.2
      rw [inter_eq_right.mpr hy', hc.1 X hx] at h1
      contradiction
    · have hd := tot_dist hc hx hy hh
      have hb := card_le_card (union_subset_union (Subset.refl X) hy')
      have ha := card_union_add_card_inter S X
      rw [union_comm] at ha
      have hh' := hc.1 X hx
      omega
  rw [he,tot_full hc hx (by decide)]; decide

/-- A shell word with 9 points in S yields exactly one covering 12-set S∪X. -/
private lemma tot_through {S : W} (hs : S ∈ mids C) :
    (((tops C).filter fun U => S ⊆ U).card : ℤ) = t C S := by
  have hh := tot_layer.mp (mem_filter.mp hs).1
  unfold t
  rw [Int.natCast_inj]
  symm
  refine card_bij (fun X _ => S ∪ X) ?_ ?_ ?_
  · intro X hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have h := card_inter_add_card_union S X
    have h1 := hc.1 X hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨tot_layer.mpr (by omega), X, hx, subset_union_right⟩,subset_union_left⟩
  · intro X hx Y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    by_contra hne
    have h := tot_dist hc hx hy hne
    have h1 := card_inter_add_card_union S X
    have h2 := hc.1 X hx
    have h3 := card_le_card (show X ∪ Y ⊆ S ∪ X by grind)
    omega
  · intro U hu
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨h12,X,hx,hxu⟩ := mem_filter.mp hu
    have h := tot_layer.mp h12
    have hi := card_inter_add_card_union S X
    have h1 := hc.1 X hx
    have h2 := tot_mid_lt hc hs hx
    have h3 := card_le_card (union_subset hu' hxu)
    exact ⟨X,mem_filter.mpr ⟨hx,by omega⟩,eq_of_subset_of_card_le (union_subset hu' hxu) (by omega)⟩

theorem topSum : (∑ U ∈ tops C, D C U) = (∑ S ∈ mids C, t C S*(5-t C S)) - 105*(C.card:ℤ) := by
  have ht : ((tops C).card : ℤ) = 105*C.card := by
    have h := tot_contain hc (k := 12) (by decide) (by decide)
    rw [show (15:ℕ).choose (12-10) = 105 by decide] at h
    exact h
  unfold D midU
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ht]
  simp only [sum_filter]
  rw [sum_comm]
  apply congrArg (fun z : ℤ => z - 105 * (C.card : ℤ))
  refine sum_congr rfl fun S hs => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,tot_through hc hs]

theorem gap {S : W} (hs : S ∈ mids C) (hz : t C S = 0) {B : W} (hb : B ⊆ S) (hcB : B.card = 10) : B ∈ holes C := by
  refine mem_filter.mpr ⟨tot_layer.mpr hcB,?_⟩
  intro X hx
  have hm := card_le_card (inter_subset_inter hb (Subset.refl X))
  have hi := tot_mid_lt hc hs hx
  by_contra hn
  have hp : X ∈ (C.filter fun X => (S ∩ X).card = 9) := mem_filter.mpr ⟨hx,by omega⟩
  have ht := card_pos.mpr ⟨X,hp⟩
  unfold t at hz
  omega

theorem ntop {S : W} (hs : S ∈ mids C) (hz : t C S = 0) {U : W} (hu : S ⊆ U) (hcU : U.card = 12) : U ∉ tops C := by
  intro hh
  have _ := hcU
  have hp : U ∈ ((tops C).filter fun U => S ⊆ U) := mem_filter.mpr ⟨hh,hu⟩
  have hi := card_pos.mpr ⟨U,hp⟩
  have h := tot_through hc hs
  omega

theorem topE : (∑ S ∈ mids C, t C S * e C S) = ∑ U ∈ tops C, ∑ S ∈ midU C U, e C S := by
  unfold midU
  simp only [sum_filter]
  rw [sum_comm]
  symm
  refine sum_congr rfl fun S hs => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,tot_through hc hs]
end Shell25

end

section
-- Sat25

open Finset CWBounds
namespace Shell25
variable {C : Fam} {X Y U : W}

private theorem apart (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hy : Y ∈ C) (h : X ≠ Y) :
    (X ∩ Y).card ≤ 7 := by
  have hp := (hc.2 X hx Y hy h).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter X Y
  have tq := card_sdiff_add_card_inter Y X
  rw [inter_comm] at tq
  have := hc.1 X hx
  have := hc.1 Y hy
  omega

private theorem topOverlap (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hu : U.card = 12)
    (hs : X ⊆ U) (hy : Y ∈ C) (ne : X ≠ Y) :
    (U ∩ Y).card ≤ 9 ∧ ((U ∩ Y).card = 9 → (X ∩ Y).card = 7) := by
  have := apart hc hx hy ne
  have := card_le_card (union_subset hs (inter_subset_left : U ∩ Y ⊆ U))
  have h := card_inter_add_card_union X (U ∩ Y)
  rw [← inter_assoc, inter_eq_left.mpr hs, hc.1 X hx] at h
  omega

private theorem midsOfTop (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hu : U.card = 12)
    (hs : X ⊆ U) (f : W → ℤ) :
    ∑ S ∈ midU C U, f S = ∑ x ∈ X, f (U.erase x) := by
  symm
  refine sum_bij (fun x _ => U.erase x) ?_ ?_ ?_ (by intros; rfl)
  · intro x h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_erase_of_mem (hs h),hu]⟩, ?_⟩,erase_subset _ _⟩
    intro Y hy sub
    by_cases eq : X = Y
    · subst Y; exact notMem_erase x U (sub h)
    have hb := (topOverlap hc hx hu hs hy eq).1
    rw [inter_eq_right.mpr (sub.trans (erase_subset _ _)),hc.1 Y hy] at hb
    omega
  · intro x hx y _ e; exact (erase_inj U (hs hx)).mp e
  · intro S h
    obtain ⟨hm, sb⟩ := mem_filter.mp h
    obtain ⟨hcS,ha⟩ := mem_filter.mp hm
    have hsS := (mem_powersetCard.mp hcS).2
    have xout : ∃ x ∈ X, x ∉ S := by simpa [Finset.subset_iff] using ha X hx
    obtain ⟨x,xm,xn⟩ := xout
    refine ⟨x,xm,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · exact fun a ha => mem_erase.mpr ⟨fun e => xn (e ▸ ha), sb ha⟩
    · rw [card_erase_of_mem (hs xm),hu,hsS]

private theorem contrib (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hu : U.card = 12)
    (hs : X ⊆ U) (hy : Y ∈ C) :
    (∑ x ∈ X, if (U.erase x ∩ Y).card = 9 then (1:ℤ) else 0) =
      (if Y = X then 10 else 0) + 3 * (if (U ∩ Y).card = 9 then 1 else 0) := by
  by_cases e : Y = X
  · subst Y
    have h (x) (h : x ∈ X) : (U.erase x ∩ X).card = 9 := by
      rw [erase_inter, inter_eq_right.mpr hs, card_erase_of_mem h, hc.1 X hx]
    rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun x hx => ite_eq_left (h x hx))]
    simp [inter_eq_right.mpr hs,hc.1 X hx]
  rw [ite_eq_right e,zero_add]
  obtain ⟨bd,ov⟩ := topOverlap hc hx hu hs hy (Ne.symm e)
  by_cases m : (U ∩ Y).card = 9
  · rw [ite_eq_left m,sum_boole]
    have ef : X.filter (fun x => (U.erase x ∩ Y).card = 9) = X \ Y := by
      ext x; simp only [mem_filter,mem_sdiff,erase_inter]
      by_cases hx : x ∈ X
      · by_cases hy : x ∈ Y
        · simp [hx,hy,card_erase_of_mem (mem_inter.mpr ⟨hs hx, hy⟩ : x ∈ U ∩ Y),m]
        · simp [hx,hy,m]
      · simp [hx]
    rw [ef,card_sdiff,inter_comm Y X,ov m,hc.1 X hx]; norm_num
  · rw [ite_eq_right m,mul_zero]
    refine sum_eq_zero (fun x _ => ite_eq_right ?_)
    rw [erase_inter]; have := card_le_card (erase_subset x (U ∩ Y)); omega

private theorem satFormula (hc : IsCode 25 6 10 C) (ht : U ∈ tops C) :
    D C U = 39 - 3*t C U := by
  obtain ⟨u,X,hx,hs⟩ := mem_filter.mp ht
  have hu := (mem_powersetCard.mp u).2
  have eq : ∑ x ∈ X, t C (U.erase x) = 10 + 3*t C U := by
    unfold t
    simp only [← sum_boole]
    rw [sum_comm,sum_congr rfl (fun Y hy => contrib hc hx hu hs hy),sum_add_distrib, ← mul_sum]
    simp [hx]
  rw [D,midsOfTop hc hx hu hs,sum_sub_distrib,eq,sum_const,hc.1 X hx]; simp; ring

theorem defNonneg (hc : IsCode 25 6 10 C) (hu : U ∈ tops C) : 0 ≤ D C U := by
  have a := satFormula hc hu
  have b : 0 ≤ ∑ S ∈ midU C U, (5 - t C S) :=
    sum_nonneg fun S h => sub_nonneg.mpr (tle hc (mem_filter.mp h).1)
  unfold D at *; omega

/- Count pairs by their common 7-sets. At the target size a 7-set occurs
   in just over four words on average; use the integral quadratic minorant. -/
private def inc (X B : W) : ℤ := if B ⊆ X then 1 else 0
private def ov (X Y : W) : ℤ := if (X ∩ Y).card = 7 then 1 else 0

private theorem seven (X : W) :
    ∑ B ∈ layer 7, inc X B = (X.card.choose 7 : ℤ) := by
  have h : (layer 7).filter (fun B => B ⊆ X) = X.powersetCard 7 := by
    ext B; simp [layer,mem_powersetCard,and_comm]
  unfold inc; rw [sum_boole,h,card_powersetCard]

private theorem twoSeven (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hy : Y ∈ C) :
    (∑ B ∈ layer 7, inc X B * inc Y B) = (if Y = X then 120 else 0) + ov X Y := by
  have aux (B : W) : inc X B * inc Y B = inc (X ∩ Y) B := by
    simp only [inc,subset_inter_iff]; split_ifs <;> norm_num1
    all_goals tauto
  rw [sum_congr rfl (fun B _ => aux B),seven]
  unfold ov
  by_cases h : Y = X
  · subst Y; rw [inter_self,hc.1 X hx,ite_eq_left (rfl : X = X)]; decide
  · rw [ite_eq_right h]
    have := apart hc hx hy (Ne.symm h)
    by_cases h : (X ∩ Y).card = 7
    · simp [h]
    · rw [Nat.choose_eq_zero_of_lt (by omega : (X ∩ Y).card < 7),ite_eq_right h]; norm_num

private theorem pairBound (hc : IsCode 25 6 10 C) :
    8*120*(C.card : ℤ) - 20*480700 ≤ ∑ X ∈ C, ∑ Y ∈ C, ov X Y := by
  let r (B : W) := ∑ X ∈ C, inc X B
  have a : ∑ B ∈ layer 7, r B = C.card * (120 : ℤ) := by
    unfold r; rw [sum_comm]
    have u (X) (hx : X ∈ C) : ∑ B ∈ layer 7, inc X B = 120 := by
      rw [seven,hc.1 X hx]; decide
    rw [sum_congr rfl u]; simp
  have b : ∑ B ∈ layer 7, r B*r B = C.card * (120 : ℤ) + ∑ X ∈ C, ∑ Y ∈ C, ov X Y := by
    unfold r
    simp only [sum_mul]; simp only [mul_sum]
    rw [sum_comm]
    have u (X) (hx : X ∈ C) : (∑ B ∈ layer 7, ∑ Y ∈ C, inc X B * inc Y B) =
        120 + ∑ Y ∈ C, ov X Y := by
      rw [sum_comm,sum_congr rfl (fun Y hy => twoSeven hc hx hy),sum_add_distrib]; simp [hx]
    rw [sum_congr rfl u,sum_add_distrib]; simp
  have point (B) (_ : B ∈ layer 7) : 9*r B - 20 ≤ r B*r B := by
    rcases show r B ≤ 4 ∨ 5 ≤ r B by omega with h|h
    · nlinarith [mul_nonneg (show 0 ≤ 4-r B by omega) (show 0 ≤ 5-r B by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ r B-4 by omega) (show 0 ≤ r B-5 by omega)]
  have num : (layer 7).card = 480700 := by
    rw [layer,card_powersetCard,card_univ,Fintype.card_fin]; decide
  have t := sum_le_sum point
  rw [sum_sub_distrib,← mul_sum,a,b,sum_const,num] at t
  norm_num at t; linarith

private theorem countTops (hc : IsCode 25 6 10 C) (hx : X ∈ C) :
    ((tops C).filter (fun U => X ⊆ U)).card ≤ 105 := by
  have num : ((univ \ X).powersetCard 2).card = 105 := by
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hc.1 X hx]; decide
  rw [← num]
  apply card_le_card_of_surjOn (fun A => X ∪ A)
  intro U hm
  obtain ⟨hu,sub⟩ := mem_filter.mp hm
  have eq := (mem_powersetCard.mp (mem_filter.mp hu).1).2
  refine ⟨U \ X,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset sub⟩
  · exact fun x h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
  · rw [card_sdiff_of_subset sub,eq,hc.1 X hx]

private theorem pairTops (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hy : Y ∈ C) :
    3 * ov X Y ≤ ∑ U ∈ (tops C).filter (fun U => X ⊆ U),
      if (U ∩ Y).card = 9 then (1:ℤ) else 0 := by
  unfold ov
  rw [sum_boole]
  by_cases h : (X ∩ Y).card = 7
  · rw [ite_eq_left h,mul_one]
    have num : ((Y \ X).powersetCard 2).card = 3 := by
      rw [card_powersetCard,card_sdiff,h,hc.1 Y hy]; decide
    apply Int.ofNat_le.mpr; change (3:ℕ) ≤ _
    rw [← num]
    have aux {A : W} (ha : A ∈ (Y \ X).powersetCard 2) : Disjoint X A ∧ A ⊆ Y := by
      have sub := (mem_powersetCard.mp ha).1
      exact ⟨disjoint_left.mpr fun x hx ha => (mem_sdiff.mp (sub ha)).2 hx,
        fun x ha => (mem_sdiff.mp (sub ha)).1⟩
    apply card_le_card_of_injOn (fun A => X ∪ A)
    · intro A ha
      obtain ⟨ds,sb⟩ := aux ha
      have n := (mem_powersetCard.mp ha).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _,?_⟩,X,hx,subset_union_left⟩,subset_union_left⟩,?_⟩
      · rw [card_union_of_disjoint ds,hc.1 X hx,n]
      · rw [union_inter_distrib_right,inter_eq_left.mpr sb,
          card_union_of_disjoint (ds.mono_left inter_subset_left),h,n]
    · intro A ha B hb eq
      have l (A : W) (ha : A ∈ (Y \ X).powersetCard 2) : (X ∪ A) \ X = A := by
        ext a; have h : a ∈ X → a ∉ A := fun h => disjoint_left.mp (aux ha).1 h
        simp only [mem_sdiff,mem_union]; tauto
      change X ∪ A = X ∪ B at eq
      rw [← l A ha,eq,l B hb]
  · rw [ite_eq_right h,mul_zero]; positivity

private theorem byWord (hc : IsCode 25 6 10 C) (f : W → ℤ) :
    ∑ U ∈ tops C, f U = ∑ X ∈ C, ∑ U ∈ (tops C).filter (fun U => X ⊆ U), f U := by
  simp only [sum_filter]
  rw [sum_comm (s := C)]
  refine sum_congr rfl ?_
  intro U hu
  obtain ⟨hu,X,hx,hs⟩ := mem_filter.mp hu
  rw [sum_eq_single_of_mem X hx,ite_eq_left hs]
  intro Y hy ne
  refine ite_eq_right (fun h => ?_)
  have b := (topOverlap hc hx (mem_powersetCard.mp hu).2 hs hy (Ne.symm ne)).1
  rw [inter_eq_right.mpr h,hc.1 Y hy] at b; omega

private theorem byX (hc : IsCode 25 6 10 C) (hx : X ∈ C) :
    (∑ U ∈ (tops C).filter (fun U => X ⊆ U), D C U) ≤
      39*105 - 9*∑ Y ∈ C, ov X Y := by
  let a := (tops C).filter (fun U => X ⊆ U)
  have lower : 3*∑ Y ∈ C, ov X Y ≤ ∑ U ∈ a, t C U := by
    rw [mul_sum]
    unfold t
    simp only [← sum_boole]
    rw [sum_comm (s := a)]
    exact sum_le_sum fun Y hy => pairTops hc hx hy
  have h (U) (hu : U ∈ a) := satFormula hc (mem_filter.mp hu).1
  change (∑ U ∈ a, D C U) ≤ _
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have upper : (a.card : ℤ) ≤ 105 := by exact_mod_cast countTops hc hx
  linarith

theorem defBudget (hc : IsCode 25 6 10 C) (hm : C.card = 19037) :
    (∑ U ∈ tops C, D C U) ≤ 2835 := by
  rw [byWord hc]
  refine (sum_le_sum (fun X hx => byX hc hx)).trans ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hp := pairBound hc
  have n : (C.card : ℤ) = 19037 := by exact_mod_cast hm
  linarith

end Shell25
#print axioms Shell25.defNonneg
#print axioms Shell25.defBudget

end

section
-- Hole25

open Finset
namespace Shell25

/-! For a hole B (size 10), consider a graph on the other 15 positions.
Edges are tops U containing B. Each contains a unique codeword X which
misses two points of B. Edges missing any one specified point of B
are a matching. Vertex degrees are the t-values of mids containing B. -/
namespace HoleGraph
variable {C : Fam} {B S U X Y : W}

lemma bsize (hb : B ∈ holes C) : B.card = 10 :=
  (mem_powersetCard.mp (mem_filter.mp hb).1).2
lemma ssize (hs : S ∈ mids C) : S.card = 11 :=
  (mem_powersetCard.mp (mem_filter.mp hs).1).2
lemma usize (hu : U ∈ tops C) : U.card = 12 :=
  (mem_powersetCard.mp (mem_filter.mp hu).1).2

variable (hc : CWBounds.IsCode 25 6 10 C)
include hc

lemma uniqueWord (hx : X ∈ C) (hy : Y ∈ C) (hu : (X ∪ Y).card ≤ 12) : X = Y := by
  by_contra h
  have ha := hc.2 X hx Y hy h
  have hd := card_union_le (X \ Y) (Y \ X)
  have hu' := card_union_add_card_inter X Y
  have hi := card_sdiff_add_card_inter X Y
  have hj := card_sdiff_add_card_inter Y X
  rw [inter_comm Y] at hj
  have h1 := hc.1 X hx
  have h2 := hc.1 Y hy
  omega

def near (C : Fam) (B : W) := C.filter fun X => (B ∩ X).card = 8

omit hc in lemma nsize (hx : X ∈ near C B) : (B ∩ X).card = 8 := (mem_filter.mp hx).2
omit hc in lemma ncode (hx : X ∈ near C B) : X ∈ C := (mem_filter.mp hx).1
lemma outsize (hx : X ∈ near C B) : (X \ B).card = 2 := by
  have hi := card_sdiff_add_card_inter X B
  rw [inter_comm, nsize hx, hc.1 X (ncode hx)] at hi
  omega

lemma matching (hb : B ∈ holes C) (p : Pt) (hp : p ∈ B) :
    ((near C B).filter fun X => p ∉ X).card ≤ 7 := by
  let A := (near C B).filter fun X => p ∉ X
  have dis : (↑A : Set W).PairwiseDisjoint (fun X => X \ B) := by
    intro X hx Y hy hxy
    obtain ⟨hx, px⟩ := mem_filter.mp (show X ∈ A from hx)
    obtain ⟨hy, py⟩ := mem_filter.mp (show Y ∈ A from hy)
    apply disjoint_left.mpr
    intro z zx zy
    apply hxy
    apply uniqueWord hc (ncode hx) (ncode hy)
    have hsub : X ∪ Y ⊆ B.erase p ∪ ((X \ B) ∪ (Y \ B)) := by
      intro a ha
      simp only [mem_union, mem_sdiff, mem_erase] at ha ⊢
      grind
    have ca := card_le_card hsub
    have cb := card_union_le (B.erase p) ((X \ B) ∪ (Y \ B))
    have cc := card_union_add_card_inter (X \ B) (Y \ B)
    have cd : 0 < ((X \ B) ∩ (Y \ B)).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨zx,zy⟩⟩
    rw [outsize hc hx, outsize hc hy] at cc
    rw [card_erase_of_mem hp, bsize hb] at cb
    omega
  have hsub : A.biUnion (fun X => X \ B) ⊆ univ \ B := by
    intro z hz
    obtain ⟨X, _, hx⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have he := card_le_card hsub
  rw [card_biUnion dis, card_sdiff_of_subset (subset_univ B), bsize hb] at he
  have heq : (∑ X ∈ A, (X \ B).card) = ∑ _X ∈ A, (2 : ℕ) := by
    apply sum_congr rfl
    intro X hx
    exact outsize hc (mem_filter.mp hx).1
  rw [heq] at he
  change A.card ≤ 7
  simp [Pt] at he
  omega

lemma nearLe (hb : B ∈ holes C) : (near C B).card ≤ 35 := by
  have htot : (near C B).card * 2 ≤ 10 * 7 := calc
    _ = ∑ X ∈ near C B, (B \ X).card := by
      trans ∑ _X ∈ near C B, (2 : ℕ)
      · simp
      apply sum_congr rfl
      intro X hx
      have h := card_sdiff_add_card_inter B X
      rw [nsize hx, bsize hb] at h
      omega
    _ = ∑ p ∈ B, ((near C B).filter fun X => p ∉ X).card := by
      have eq {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
          (s.filter p).card = ∑ a ∈ s, if p a then (1 : ℕ) else 0 := by simp
      simp only [sdiff_eq_filter, eq]
      rw [sum_comm]
    _ ≤ ∑ _p ∈ B, (7 : ℕ) := sum_le_sum fun p hp => matching hc hb p hp
    _ = _ := by simp [bsize hb]
  omega

lemma edgesLe (hb : B ∈ holes C) : ((tops C).filter fun U => B ⊆ U).card ≤ 35 := by
  have hsub : ((tops C).filter fun U => B ⊆ U) ⊆ (near C B).image (fun X => B ∪ X) := by
    intro U hu
    obtain ⟨hu,hb'⟩ := mem_filter.mp hu
    obtain ⟨X,hx,hx'⟩ := (mem_filter.mp hu).2
    have hle := (mem_filter.mp hb).2 X hx
    have hsub := union_subset hb' hx'
    have hu' := card_le_card hsub
    have he := card_union_add_card_inter B X
    rw [bsize hb, hc.1 X hx] at he
    rw [usize hu] at hu'
    exact mem_image.mpr ⟨X, mem_filter.mpr ⟨hx, by omega⟩,
      eq_of_subset_of_card_le hsub (by rw [usize hu]; omega)⟩
  exact (card_le_card hsub).trans (card_image_le.trans (nearLe hc hb))

lemma tEdges (hs : S ∈ mids C) :
    t C S = ((tops C).filter fun U => S ⊆ U).card := by
  unfold t
  apply congrArg (Nat.cast : ℕ → ℤ)
  refine card_bij (fun X _ => S ∪ X) ?_ ?_ ?_
  · intro X hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    have he := card_union_add_card_inter S X
    rw [hi, ssize hs, hc.1 X hx] at he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by omega⟩,
      X, hx, subset_union_right⟩, subset_union_left⟩
  · intro X hx Y hy he
    obtain ⟨hx, hi⟩ := mem_filter.mp hx
    apply uniqueWord hc hx (mem_filter.mp hy).1
    have hsub : X ∪ Y ⊆ S ∪ X := union_subset subset_union_right (by rw [he]; exact subset_union_right)
    have heq := card_union_add_card_inter S X
    rw [hi, ssize hs, hc.1 X hx] at heq
    exact (card_le_card hsub).trans (by omega)
  · intro U hu
    obtain ⟨hu,hs'⟩ := mem_filter.mp hu
    obtain ⟨X,hx,hx'⟩ := (mem_filter.mp hu).2
    have hsub := union_subset hs' hx'
    have hu' := card_le_card hsub
    have he := card_union_add_card_inter S X
    rw [ssize hs, hc.1 X hx] at he
    rw [usize hu] at hu'
    have hne : (S ∩ X).card < 10 := by
      by_contra! hn
      have heq : S ∩ X = X := eq_of_subset_of_card_le inter_subset_right (by rw [hc.1 X hx]; omega)
      exact (mem_filter.mp hs).2 X hx (by nth_rw 1 [← heq]; exact inter_subset_left)
    exact ⟨X, mem_filter.mpr ⟨hx, by omega⟩,
      eq_of_subset_of_card_le hsub (by rw [usize hu]; omega)⟩

lemma stars (hb : B ∈ holes C) (hu : B ⊆ U) :
    ((midB C B).filter fun S => S ⊆ U).card = U.card - 10 := by
  rw [← bsize hb, ← card_sdiff_of_subset hu]
  symm
  refine card_bij (fun z _ => insert z B) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have hcard : (insert z B).card = 11 := by rw [card_insert_of_notMem hz', bsize hb]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,hcard⟩, ?_⟩, subset_insert _ _⟩, insert_subset_iff.mpr ⟨hz,hu⟩⟩
    intro X hx hsub
    have hle := card_le_card (union_subset (subset_insert z B) hsub)
    rw [hcard] at hle
    have he := card_union_add_card_inter B X
    rw [bsize hb, hc.1 X hx] at he
    have h8 := (mem_filter.mp hb).2 X hx
    omega
  · intro x hx y hy he
    have h : x ∈ insert y B := he ▸ mem_insert_self x B
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hx).2
  · intro S hs
    obtain ⟨hs,hsub⟩ := mem_filter.mp hs
    obtain ⟨hs,hb'⟩ := mem_filter.mp hs
    have he := card_sdiff_of_subset hb'
    rw [ssize hs, bsize hb] at he
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (S \ B).card by omega)
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact ⟨z, mem_sdiff.mpr ⟨hsub hz,hz'⟩,
      eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hz,hb'⟩) (by
        rw [card_insert_of_notMem hz', bsize hb, ssize hs])⟩

lemma starSize (hb : B ∈ holes C) : (midB C B).card = 15 := by
  simpa [Pt] using stars hc hb (subset_univ B)

lemma sumEdges (f : W → ℤ) (B : W) :
    ∑ S ∈ midB C B, t C S * f S =
    ∑ U ∈ (tops C).filter (fun U => B ⊆ U),
      ∑ S ∈ (midB C B).filter (fun S => S ⊆ U), f S := by
  let A := (tops C).filter (fun U => B ⊆ U)
  trans ∑ S ∈ midB C B, ∑ U ∈ A, if S ⊆ U then f S else 0
  · apply sum_congr rfl
    intro S hs
    obtain ⟨hs,hb⟩ := mem_filter.mp hs
    have he : A.filter (fun U => S ⊆ U) = (tops C).filter (fun U => S ⊆ U) := by
      ext U
      simp only [A,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, hb.trans h.2⟩,h.2⟩⟩
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, tEdges hc hs]
  · rw [sum_comm]
    exact sum_congr rfl fun U _ => (sum_filter _ _).symm

lemma sumtLe (hb : B ∈ holes C) : ∑ S ∈ midB C B, t C S ≤ 70 := by
  have eq := sumEdges hc (fun _ => 1) B
  simp only [mul_one] at eq
  rw [eq]
  calc
    _ = ∑ _U ∈ (tops C).filter (fun U => B ⊆ U), (2 : ℤ) := by
      apply sum_congr rfl
      intro U hu
      obtain ⟨hu,hbu⟩ := mem_filter.mp hu
      simp [stars hc hb hbu, usize hu]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have he := edgesLe hc hb
      omega

omit hc in lemma ge5 (C : Fam) (S : W) :
    5 ≤ g C S + 3 * e C S + 5 * h C S + t C S := by
  have ht : 0 ≤ t C S := Int.natCast_nonneg _
  unfold g e h
  split_ifs <;> omega

end HoleGraph
open HoleGraph

variable {C : Fam} (hc : CWBounds.IsCode 25 6 10 C)
include hc

theorem holeZ {B : W} (hb : B ∈ holes C) (hz : k C B = 0) :
    5 ≤ l C B + 3 * E C B := by
  have htot := sum_le_sum (s := midB C B) fun S _ => ge5 C S
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, starSize hc hb] at htot
  have hs := sumtLe hc hb
  unfold k at hz
  unfold l E
  omega

namespace HoleGraph
variable {B S U : W}

def low (C : Fam) (U : W) := (midU C U).filter (fun S => 1 ≤ t C S ∧ t C S ≤ 4)
def ends (C : Fam) (U B : W) := (low C U).filter (fun S => B ⊆ S)
def dbl (C : Fam) (U B : W) : ℤ := if (ends C U B).card = 2 then 1 else 0

omit hc in lemma endCount (B U : W) :
    (∑ S ∈ (midB C B).filter (fun S => S ⊆ U), g C S) = (ends C U B).card := by
  unfold g
  rw [sum_boole]
  have heq : (((midB C B).filter (fun S => S ⊆ U)).filter
      (fun S => 1 ≤ t C S ∧ t C S ≤ 4)) = ends C U B := by
    ext S
    simp only [ends, low, midU, midB, mem_filter]
    exact ⟨fun h => ⟨⟨⟨h.1.1.1,h.1.2⟩,h.2⟩,h.1.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,h.1.2⟩⟩
  rw [heq]

lemma lowSum (hb : B ∈ holes C) (hu : U ∈ tops C) (hbu : B ⊆ U) :
    (∑ S ∈ (midB C B).filter (fun S => S ⊆ U), g C S) ≤ 1 + dbl C U B := by
  have hsub : ends C U B ⊆ (midB C B).filter (fun S => S ⊆ U) := by
    intro S hs
    simp only [ends, low, midU, midB, mem_filter] at hs ⊢
    exact ⟨⟨hs.1.1.1,hs.2⟩,hs.1.1.2⟩
  have hle := card_le_card hsub
  rw [stars hc hb hbu, usize hu] at hle
  rw [endCount B U]
  unfold dbl
  split <;> omega

omit hc in lemma lowCost (C : Fam) (S : W) :
    4 * g C S ≤ t C S * g C S + 3 * e C S := by
  unfold g e
  split_ifs <;> simp only [mul_one,mul_zero] <;> omega

lemma perHole (hb : B ∈ holes C) :
    4 * max 0 (l C B - 10) ≤ (∑ U ∈ tops C, dbl C U B) + 4 * E C B := by
  have hcost := sum_le_sum (s := midB C B) fun S _ => lowCost C S
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sumEdges hc (g C)] at hcost
  have hpay := sum_le_sum (s := (tops C).filter (fun U => B ⊆ U)) fun U hu =>
    lowSum hc hb (mem_filter.mp hu).1 (mem_filter.mp hu).2
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hpay
  have hd : (∑ U ∈ (tops C).filter (fun U => B ⊆ U), dbl C U B) ≤
      ∑ U ∈ tops C, dbl C U B := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro U _ _
    unfold dbl
    split <;> omega
  have h0 : 0 ≤ ∑ U ∈ tops C, dbl C U B := sum_nonneg fun U _ => by
    unfold dbl
    split <;> omega
  have he : 0 ≤ E C B := sum_nonneg fun S _ => by
    unfold e
    split <;> omega
  have hle := edgesLe hc hb
  unfold E l at *
  omega

omit hc in lemma endsInj (hb : B ∈ holes C) {B' : W} (hb' : B' ∈ holes C)
    (h2 : (ends C U B).card = 2) (he : ends C U B = ends C U B') : B = B' := by
  obtain ⟨S,hs,T,ht,hne⟩ := one_lt_card.mp (show 1 < (ends C U B).card by omega)
  have hs' : S ∈ ends C U B' := he ▸ hs
  have ht' : T ∈ ends C U B' := he ▸ ht
  have sc := ssize (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).1
  have tc := ssize (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  have hle : (S ∩ T).card ≤ 10 := by
    by_contra! h
    have he1 : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have he2 : S ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (he1.symm.trans he2)
  have he1 : B = S ∩ T := eq_of_subset_of_card_le
    (subset_inter (mem_filter.mp hs).2 (mem_filter.mp ht).2) (by rw [bsize hb]; omega)
  have he2 : B' = S ∩ T := eq_of_subset_of_card_le
    (subset_inter (mem_filter.mp hs').2 (mem_filter.mp ht').2) (by rw [bsize hb']; omega)
  exact he1.trans he2.symm

omit hc in lemma lowCard (hu : U ∈ tops C) : (low C U).card ≤ 12 := by
  have hsub : low C U ⊆ U.powersetCard 11 := by
    intro S hs
    obtain ⟨hs,hsub⟩ := mem_filter.mp (mem_filter.mp hs).1
    exact mem_powersetCard.mpr ⟨hsub,ssize hs⟩
  have hle := card_le_card hsub
  rw [card_powersetCard, usize hu] at hle
  exact hle.trans (by decide)

lemma lowDef (U : W) : ((low C U).card : ℤ) ≤ D C U + 1 := by
  have hle : ∑ S ∈ midU C U, g C S ≤ ∑ S ∈ midU C U, (5 - t C S) := by
    apply sum_le_sum
    intro S hs
    have ht := tle hc (mem_filter.mp hs).1
    unfold g
    split <;> omega
  unfold g at hle
  rw [sum_boole] at hle
  unfold low D
  omega

lemma perTop (hu : U ∈ tops C) : ∑ B ∈ holes C, dbl C U B ≤ 12 * D C U := by
  unfold dbl
  rw [sum_boole]
  have hinj : ((holes C).filter (fun B => (ends C U B).card = 2)).card ≤
      ((low C U).powersetCard 2).card := by
    apply card_le_card_of_injOn (ends C U)
    · intro B hb
      exact mem_powersetCard.mpr ⟨filter_subset _ _,(mem_filter.mp hb).2⟩
    · intro B hb B' hb' he
      exact endsInj (mem_filter.mp hb).1 (mem_filter.mp hb').1 (mem_filter.mp hb).2 he
  rw [card_powersetCard, Nat.choose_two_right] at hinj
  have hd := lowDef hc U
  have hd' := defNonneg hc hu
  have hle := Nat.mul_le_mul_right ((low C U).card - 1) (lowCard hu)
  omega

end HoleGraph

theorem holeBig : (∑ B ∈ holes C, max 0 (l C B - 10)) ≤
    3 * (∑ U ∈ tops C, D C U) + (∑ B ∈ holes C, E C B) := by
  have h := sum_le_sum (s := holes C) fun B hb => perHole hc hb
  rw [sum_add_distrib, sum_comm (s := holes C), ← mul_sum, ← mul_sum] at h
  have ht := sum_le_sum (s := tops C) fun U hu => perTop hc hu
  rw [← mul_sum] at ht
  omega

end Shell25
#print axioms Shell25.holeBig
#print axioms Shell25.holeZ

end

section
-- Open25

open Finset CWBounds
namespace Shell25

/-! For a 12-set U containing no word, consider the triple system with triples U\X for
words X hitting U in 9. Its degrees are precisely t on deletions from U. -/
namespace Vacant
variable {C : Fam} {U : W}

def lines (C : Fam) (U : W) : Fam := C.filter fun X => (U ∩ X).card = 9
def star (C : Fam) (U : W) (x : Pt) : Fam := (lines C U).filter fun X => x ∉ X
def adj (C : Fam) (U : W) (x : Pt) : W := (star C U x).biUnion fun X => (U \ X).erase x
def live (C : Fam) (U : W) : W := U.filter fun x => 0 < t C (U.erase x)
def full (C : Fam) (U : W) : W := U.filter fun x => t C (U.erase x) = 5

theorem erasum (hu : U ∈ layer 12) (ho : U ∉ tops C) (f : W → ℤ) :
    (∑ S ∈ midU C U, f S) = ∑ x ∈ U, f (U.erase x) := by
  have sz := (mem_powersetCard.mp hu).2
  have hm : midU C U = U.image U.erase := by
    ext S
    constructor
    · intro hs
      obtain ⟨h1,h2⟩ := mem_filter.mp hs
      have szS := (mem_powersetCard.mp (mem_filter.mp h1).1).2
      have h : (U \ S).card = 1 := by rw [card_sdiff_of_subset h2, sz, szS]
      obtain ⟨x,hx⟩ := card_eq_one.mp h
      have hx' := mem_sdiff.mp (show x ∈ U \ S by simp [hx])
      apply mem_image.mpr
      refine ⟨x,hx'.1,eq_of_subset_of_card_le ?_ ?_⟩
      · intro y hy
        by_contra hys
        have hxy : y ∈ U \ S := mem_sdiff.mpr ⟨mem_of_mem_erase hy,hys⟩
        rw [hx,mem_singleton] at hxy
        exact (mem_erase.mp hy).1 hxy
      · rw [szS,card_erase_of_mem hx'.1,sz]
    · intro hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,erase_subset _ _⟩
      · rw [card_erase_of_mem hx, sz]
      · exact fun X hX hs => ho (mem_filter.mpr ⟨hu,X,hX,hs.trans (erase_subset _ _)⟩)
  rw [hm,sum_image]
  intro x hx y hy eq
  by_contra ne
  have h : x ∈ U.erase y := mem_erase.mpr ⟨ne,hx⟩
  rw [← eq] at h
  exact notMem_erase x U h

theorem count (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C) {x : Pt} (hm : x ∈ U) :
    t C (U.erase x) = ((star C U x).card : ℤ) := by
  unfold t star lines
  congr 2
  ext X
  simp only [mem_filter]
  by_cases hx : X ∈ C
  · have lt : (U ∩ X).card < 10 := by
      by_contra! h
      have e := eq_of_subset_of_card_le (inter_subset_right : U ∩ X ⊆ X) (by rw [hc.1 X hx]; exact h)
      exact ho (mem_filter.mpr ⟨hu,X,hx,e ▸ (inter_subset_left : U ∩ X ⊆ U)⟩)
    simp only [hx,true_and]
    have eq : (U.erase x ∩ X) = (U ∩ X).erase x := by ext; simp
    rw [eq]
    by_cases h : x ∈ X
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hm,h⟩)]
      simp [h]; omega
    · simp [h]
  · simp [hx]

theorem size (hu : U ∈ layer 12) {X : W} (hx : X ∈ lines C U) : (U \ X).card = 3 := by
  have := (mem_powersetCard.mp hu).2
  have := (mem_filter.mp hx).2
  have := card_sdiff_add_card_inter U X
  omega

theorem adj_card (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    {x : Pt} (hm : x ∈ U) : ((adj C U x).card : ℤ) = 2*t C (U.erase x) := by
  rw [count hc hu ho hm]
  unfold adj
  rw [card_biUnion]
  · have hh : (∑ X ∈ star C U x, ((U \ X).erase x).card) = ∑ _X ∈ star C U x, 2 := by
      refine sum_congr rfl ?_
      intro X hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hm,hx'⟩),size hu hx]
    rw [hh,sum_const,smul_eq_mul, mul_comm]
    push_cast
    rfl
  intro X hx Y hy hn
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hx,h9⟩ := mem_filter.mp hx
  obtain ⟨hy,h9'⟩ := mem_filter.mp hy
  apply disjoint_left.mpr
  intro y h1 h2
  change y ∈ (U \ X).erase x at h1
  change y ∈ (U \ Y).erase x at h2
  obtain ⟨ne,h1⟩ := mem_erase.mp h1
  obtain ⟨hmy,h1⟩ := mem_sdiff.mp h1
  have h2 := (mem_sdiff.mp (mem_erase.mp h2).2).2
  have sub : U ∩ X ∪ U ∩ Y ⊆ (U.erase x).erase y := by
    intro i hi
    simp only [mem_union,mem_inter,mem_erase] at *
    grind
  have b := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hmy⟩),card_erase_of_mem hm,(mem_powersetCard.mp hu).2] at b
  have c := card_union_add_card_inter (U ∩ X) (U ∩ Y)
  have d := card_le_card (show (U ∩ X) ∩ (U ∩ Y) ⊆ X ∩ Y from
    inter_subset_inter inter_subset_right inter_subset_right)
  have hdist := (hc.2 X hx Y hy hn).trans (card_union_le _ _)
  have hp := card_sdiff_add_card_inter X Y
  have hq := card_sdiff_add_card_inter Y X
  rw [inter_comm] at hq
  have := hc.1 X hx
  have := hc.1 Y hy
  omega

theorem total (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C) :
    (∑ x ∈ U, t C (U.erase x)) = 3*((lines C U).card : ℤ) := by
  calc
    _ = ∑ x ∈ U, ∑ X ∈ lines C U, (if x ∉ X then (1 : ℤ) else 0) := by
      refine sum_congr rfl ?_
      intro x hx
      rw [count hc hu ho hx,sum_boole]
      rfl
    _ = ∑ _X ∈ lines C U, (3 : ℤ) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro X hx
      have hh : U.filter (· ∉ X) = U \ X := by ext; simp
      rw [sum_boole,hh,size hu hx]
      norm_num
    _ = _ := by rw [sum_const, nsmul_eq_mul,mul_comm]

theorem sub (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    (x : Pt) : adj C U x ⊆ (live C U).erase x := by
  intro y hy
  obtain ⟨X,hX,h⟩ := mem_biUnion.mp hy
  obtain ⟨ne,h⟩ := mem_erase.mp h
  obtain ⟨hm,hh⟩ := mem_sdiff.mp h
  refine mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hm,?_⟩⟩
  rw [count hc hu ho hm]
  exact_mod_cast card_pos.mpr (show (star C U y).Nonempty from
    ⟨X,mem_filter.mpr ⟨(mem_filter.mp hX).1,hh⟩⟩)

theorem part (hu : U ∈ layer 12) (ho : U ∉ tops C) :
    ((live C U).card : ℤ) + K C U = 12 := by
  unfold K live
  rw [erasum hu ho,← sum_boole,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, (1 : ℤ) := by
      refine sum_congr rfl ?_
      intro x hx
      unfold h t
      split_ifs <;> omega
    _ = _ := by simp [(mem_powersetCard.mp hu).2]

theorem bound (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    {x : Pt} (hx : x ∈ U) (ht : 0 < t C (U.erase x)) :
    2*t C (U.erase x) + K C U ≤ 11 := by
  have h := card_le_card (sub hc hu ho x)
  rw [card_erase_of_mem (show x ∈ live C U from mem_filter.mpr ⟨hx,ht⟩)] at h
  have := part hu ho
  have := adj_card hc hu ho hx
  have := card_pos.mpr (show (live C U).Nonempty from ⟨x,mem_filter.mpr ⟨hx,ht⟩⟩)
  omega

theorem part2 (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C) (hp : 1 ≤ K C U) :
    ((full C U).card : ℤ) + K C U + L C U = 12 := by
  unfold K L full
  rw [erasum hu ho,erasum hu ho,← sum_boole,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, (1 : ℤ) := by
      refine sum_congr rfl ?_
      intro x hx
      have h1 := bound hc hu ho hx
      have h2 : 0 ≤ t C (U.erase x) := by unfold t; omega
      unfold h g
      split_ifs <;> omega
    _ = _ := by simp [(mem_powersetCard.mp hu).2]

theorem lower (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    (hp : K C U = 1) {x : Pt} (hx : x ∈ U) (ht : 0 < t C (U.erase x))
    (hne : t C (U.erase x) ≠ 5) : 11 - L C U ≤ 2*t C (U.erase x) := by
  have hh : full C U ⊆ adj C U x := by
    intro y hy
    obtain ⟨hm,hs⟩ := mem_filter.mp hy
    have e : adj C U y = (live C U).erase y := by
      apply eq_of_subset_of_card_le (sub hc hu ho y)
      rw [card_erase_of_mem (show y ∈ live C U from mem_filter.mpr ⟨hm,show 0 < t C (U.erase y) by omega⟩)]
      have := adj_card hc hu ho hm
      have := part hu ho
      omega
    have ne : x ≠ y := fun eq => hne (by rw [eq]; exact hs)
    have hm' : x ∈ adj C U y := by
      rw [e]; exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hx,ht⟩⟩
    obtain ⟨X,hX,h⟩ := mem_biUnion.mp hm'
    obtain ⟨hX,hY⟩ := mem_filter.mp hX
    have miss := (mem_sdiff.mp (mem_erase.mp h).2).2
    exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hX,miss⟩,mem_erase.mpr ⟨ne.symm,mem_sdiff.mpr ⟨hm,hY⟩⟩⟩
  have := card_le_card hh
  have := adj_card hc hu ho hx
  have := part2 hc hu ho (by omega)
  omega

/-- A single isolated point forces at least four points of intermediate degree. -/
theorem one (hc : IsCode 25 6 10 C) (hu : U ∈ layer 12) (ho : U ∉ tops C)
    (hp : K C U = 1) : 4 ≤ L C U := by
  by_contra! hlt
  have key (x : Pt) (hx : x ∈ U) : t C (U.erase x) = 0 ∨ t C (U.erase x) = 5 ∨
      (t C (U.erase x) = 4 ∧ 3 ≤ L C U) := by
    have lo := lower hc hu ho hp hx
    have hi := bound hc hu ho hx
    have pos : 0 ≤ t C (U.erase x) := by unfold t; omega
    omega
  have eq : (∑ x ∈ U, t C (U.erase x)) + 5*K C U + L C U = 60 := by
    unfold K L
    rw [erasum hu ho,erasum hu ho,mul_sum,← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, (5 : ℤ) := by
        refine sum_congr rfl ?_
        intro x hx
        rcases key x hx with hz|hz|⟨hz,_⟩ <;> norm_num [h,g,hz]
      _ = _ := by simp [(mem_powersetCard.mp hu).2]
  rw [total hc hu ho] at eq
  have small : L C U ≤ 2 ∨ 3 ≤ L C U := by omega
  rcases small with hsmall|hlarge
  · have z : L C U = 0 := by
      unfold L
      rw [erasum hu ho]
      apply sum_eq_zero
      intro x hx
      rcases key x hx with hz|hz|⟨_,hbad⟩
      · norm_num [g,hz]
      · norm_num [g,hz]
      · omega
    omega
  · omega
end Vacant

open Vacant

theorem openU {C : Fam} (hc : IsCode 25 6 10 C) {U : W} (hu : U ∈ layer 12) (ho : U ∉ tops C)
    (hp : 1 ≤ K C U) : (K C U ≥ 4 ∧ K C U + (∑ S ∈ midU C U, e C S) = 12) ∨
    (K C U ≤ 3 ∧ 8 + 5*(K C U-1) ≤ 2*L C U) := by
  by_cases hk : K C U ≥ 4
  · refine Or.inl ⟨hk,?_⟩
    unfold K
    rw [erasum hu ho,erasum hu ho,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, (1 : ℤ) := by
        refine sum_congr rfl ?_
        intro x hx
        have hi := bound hc hu ho hx
        have pos : 0 ≤ t C (U.erase x) := by unfold t; omega
        unfold h e
        split_ifs <;> omega
      _ = _ := by simp [(mem_powersetCard.mp hu).2]
  refine Or.inr ⟨by omega,?_⟩
  by_cases he : K C U = 1
  · have := one hc hu ho he
    omega
  have z : full C U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    have := bound hc hu ho hx
    omega
  have eq := part2 hc hu ho hp
  rw [z,card_empty] at eq
  omega

end Shell25
#print axioms Shell25.openU

end



open Finset CWBounds
namespace Shell25.Charge
variable {C : Fam} (hc : IsCode 25 6 10 C)
include hc

theorem charge : (∑ B ∈ holes C, loss C B) ≤ 4 * ∑ S ∈ mids C, h C S := by
  suffices ((∑ B ∈ holes C, loss C B : ℤ) : ℚ) ≤ (4:ℚ) * ↑(∑ S ∈ mids C, h C S) by exact_mod_cast this
  rw [Int.cast_sum,Int.cast_sum,mul_sum]
  calc
    _ ≤ ∑ B ∈ holes C, ∑ S ∈ midB C B, (h C S : ℚ) * pay C B := by
      refine sum_le_sum fun B hb => ?_
      rw [← sum_mul,← Int.cast_sum,← k]
      by_cases hz : k C B = 0
      · have := holeZ hc hb hz
        rw [hz,Int.cast_zero,zero_mul]
        exact_mod_cast (by unfold loss; omega : loss C B ≤ 0)
      · rw [pay,mul_div_cancel₀ _ (by exact_mod_cast hz : (k C B : ℚ) ≠ 0)]
    _ = ∑ S ∈ mids C, (h C S : ℚ) * ∑ B ∈ holes C with B ⊆ S, pay C B := by
      simp only [midB,sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun S hs => ?_
      by_cases hz : t C S = 0
      · rw [show h C S = 1 by simp [h,hz], Int.cast_one,one_mul,mul_one]
        rw [sumDown _ _ _ (fun x hx => gap hc hs hz (erase_subset _ _) (by rw [card_erase_of_mem hx,sizeS hs]))
          (fun B hb => by rw [sizeS hs,(mem_powersetCard.mp (mem_filter.mp hb).1).2])]
        exact perZero (fun sub hU => ntop hc hs hz sub hU) (fun hu ho hp => openU hc hu ho hp) hs hz
      · simp [h,hz]

theorem rev (f : W → ℤ) : (∑ B ∈ holes C, ∑ S ∈ midB C B, f S) =
    ∑ S ∈ mids C, (11-2*t C S)*f S := by
  simp only [midB,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,holeS hc hs]

theorem topSmall (U : W) (hu : U ∈ tops C) : (∑ S ∈ midU C U, e C S) ≤ D C U := by
  have hp := defNonneg hc hu
  have h2 : 2 * ∑ S ∈ midU C U, e C S ≤ D C U + 1 := by
    rw [D,sub_add_cancel,mul_sum]
    refine sum_le_sum fun S hs => ?_
    have := tle hc (mem_filter.mp hs).1
    unfold e; split <;> omega
  omega

theorem stop (hm : C.card = 19037) : False := by
  have h1 := charge hc
  unfold loss at h1
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum] at h1
  have h2 := holeBig hc
  have h3 := defBudget hc hm
  have h4 := topSum hc
  have h5 := tsum hc
  have h6 := midNum hc
  have h7 := holeNum hc
  have h8 := sum_le_sum (topSmall hc)
  rw [← topE hc] at h8
  have h9 : (∑ S ∈ mids C, (80*h C S + 20*((11-2*t C S)*g C S) + 80*((11-2*t C S)*e C S))) ≤
      ∑ S ∈ mids C, (16*(5-t C S)+11*(t C S*(5-t C S))+900*(t C S * e C S)) := by
    refine sum_le_sum fun S hs => ?_
    have hu := tle hc hs
    have hl : 0 ≤ t C S := Int.natCast_nonneg _
    unfold h g e
    generalize t C S = x at *
    interval_cases x <;> norm_num
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h9
  rw [←rev hc (g C),←rev hc (e C)] at h9
  change 80*_ + 20*(∑ B ∈ holes C, l C B) + 80*(∑ B ∈ holes C, E C B) ≤ _ at h9
  omega
end Shell25.Charge

theorem solution : CWBounds.UpperBound 25 6 10 19036 := by
  intro C hc
  by_contra! h
  obtain ⟨A,ha,hm⟩ := Finset.exists_subset_card_eq (show 19037 ≤ C.card by omega)
  exact Shell25.Charge.stop (C := A) ⟨fun X hx => hc.1 X (ha hx),fun X hx Y hy => hc.2 X (ha hx) Y (ha hy)⟩ hm

#print axioms solution
