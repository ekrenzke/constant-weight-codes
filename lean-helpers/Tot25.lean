import Core25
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
