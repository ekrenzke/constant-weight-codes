import Core25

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
