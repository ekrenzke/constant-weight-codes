import Dual33
import HuntTest33_1
import HuntTest33_2
import HuntTest33_3
import HuntTest33_4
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
