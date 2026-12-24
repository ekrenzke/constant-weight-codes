import MDefs31
namespace Cap31
open Finset
namespace M
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem key_ok (b : Bool) (k : Key) (hk : k ∈ keys b) :
    k.1 < k.2.1 ∧ good b k.1 k.2.1 k.2.2.1 k.2.2.2 = true := by
  obtain ⟨⟨i,j⟩,hp,h⟩ := List.mem_flatMap.mp hk
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
  split at h
  · next he =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨of_decide_eq_true (List.mem_filter.mp hp).2,he⟩
  simp at h

theorem ok_tuple (b : Bool) (x : Row) (hi : Function.Injective x)
    (hs : ∀ i j, x i = X b j → x j ≠ X b i) (i j : I) (hne : i ≠ j) :
    ok b i j (x i) (x j) = true := by
  have ht : x i ≠ x j := fun h => hne (hi h)
  simp [ok,ht]; exact imp_iff_not_or.mp (hs i j)

theorem rows_mem (b : Bool) (x : Row) (hi : Function.Injective x)
    (hd : ∀ i, x i ≠ X b i) (hs : ∀ i j, x i = X b j → x j ≠ X b i) : x ∈ rows b := by
  have hh := ok_tuple b x hi hs
  apply List.mem_flatMap.mpr
  refine ⟨x 0, by simp, ?_⟩
  rw [ite_eq_left (by simpa using hd 0)]
  refine List.mem_flatMap.mpr ⟨x 1, by simp, ?_⟩
  rw [ite_eq_left (by simp [hd,hh 0 1 (by decide)])]
  refine List.mem_flatMap.mpr ⟨x 2, by simp, ?_⟩
  rw [ite_eq_left (by simp [hd,hh 0 2 (by decide),hh 1 2 (by decide)])]
  refine List.mem_flatMap.mpr ⟨x 3, by simp, ?_⟩
  rw [ite_eq_left (by simp [hd,hh 0 3 (by decide),hh 1 3 (by decide),hh 2 3 (by decide)])]
  refine List.mem_flatMap.mpr ⟨x 4, by simp, ?_⟩
  rw [ite_eq_left (by simp [hd,hh 0 4 (by decide),hh 1 4 (by decide),hh 2 4 (by decide),hh 3 4 (by decide)])]
  apply List.mem_singleton.mpr
  funext i; fin_cases i <;> rfl

theorem mark_bit (i : I) (v : V) (R : List Row) (k : ℕ) (hk : k < R.length) :
    (mark i v R).testBit k = true ↔ R[k] i = v := by
  induction R generalizing k with
  | nil => simp at hk
  | cons x r ih =>
    cases k with
    | zero => by_cases h : x i = v <;> simp [mark,h]
    | succ k =>
      have hl : k < r.length := by simpa using hk
      rw [mark,Nat.testBit_or,Nat.testBit_shiftLeft]
      split <;> simp [ih k hl,Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem atCell_eq (b : Bool) (i : I) (v : V) : atCell (table b) i v = mark i v (rows b) := by
  simp [atCell,table,List.getD_eq_getElem?_getD]

theorem col_bit (b : Bool) (p : Key) (k : ℕ) (hk : k < (rows b).length) :
    (col (table b) p).testBit k = true ↔
    (rows b)[k] p.1 = p.2.2.1 ∧ (rows b)[k] p.2.1 = p.2.2.2 := by
  simp [col,atCell_eq,Nat.testBit_and,mark_bit _ _ _ k hk]

theorem union_bit (L : List ℕ) (k : ℕ) :
    (unionMasks L).testBit k = true ↔ ∃ n ∈ L, n.testBit k = true := by
  induction L with
  | nil => simp [unionMasks]
  | cons x r ih => simp [unionMasks,Nat.testBit_or,ih]

theorem compat_bit (b : Bool) (i j : ℕ) (hi : i < (rows b).length) (hj : j < (rows b).length)
    (hp : ∀ a c, (rows b)[i] a = (rows b)[j] a → (rows b)[i] c = (rows b)[j] c → a = c) :
    ((compat b).getD i 0).testBit j = true := by
  have h : (deny (table b) (rows b)[i]).testBit j = false := by
    rw [← Bool.not_eq_true,deny,union_bit]
    rintro ⟨n,hm,h⟩
    obtain ⟨⟨a,c⟩,hmem,rfl⟩ := List.mem_map.mp hm
    have he := (col_bit _ _ _ hj).mp h
    have ha : a < c := of_decide_eq_true (List.mem_filter.mp hmem).2
    exact ha.ne (hp a c he.1.symm he.2.symm)
  rw [compat,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hi),Option.getD_some,List.getElem_map]
  simp [Nat.testBit_xor,h,Nat.testBit_two_pow_sub_one,hj]

-- Each pair of positions admits exactly 30 pairs of symbols. Since our
-- 30 tuples have pairwise distinct projections, every such column is hit.
def allowed (b : Bool) (i j : I) : Finset (V × V) :=
  univ.filter fun p => good b i j p.1 p.2 = true

theorem allowed_card : ∀ (b : Bool) (i j : I), i < j → (allowed b i j).card = 30 := by decide +kernel
theorem rows_bound : ∀ (b : Bool), (rows b).length < 1024 := by decide +kernel
theorem keys_len : ∀ (b : Bool), (keys b).length = 300 := by decide +kernel

theorem hits (b : Bool) (f : Fin 30 → Row) (hi : ∀ z, Function.Injective (f z))
    (hd : ∀ z i, f z i ≠ X b i) (hs : ∀ z i j, f z i = X b j → f z j ≠ X b i)
    (hp : ∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j)
    (k : Key) (hk : k ∈ keys b) : ∃ z, f z k.1 = k.2.2.1 ∧ f z k.2.1 = k.2.2.2 := by
  obtain ⟨i,j,u,v⟩ := k
  obtain ⟨hlt,h⟩ := key_ok b _ hk
  have hne : i ≠ j := hlt.ne
  let g (z : Fin 30) := (f z i, f z j)
  have gin : Function.Injective g := by
    intro z w e
    obtain ⟨he,ht⟩ := Prod.mk.inj e
    by_contra hzw
    exact hne (hp z w i j hzw he ht)
  have gsub : univ.image g ⊆ allowed b i j := by
    intro p hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simp [g,good,hd,ok_tuple b (f z) (hi z) (hs z) i j hne]⟩
  have eq := eq_of_subset_of_card_le gsub (by rw [card_image_of_injective _ gin,allowed_card b i j hlt]; simp)
  have hmem : (u,v) ∈ univ.image g := eq.symm ▸ mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨z,_,hz⟩ := mem_image.mp hmem
  exact ⟨z,Prod.mk.inj hz⟩
end M
open M

theorem maskOf (b : Bool) (f : Fin 30 → Fin 5 → Fin 7) (hi : ∀ z, Function.Injective (f z))
    (hd : ∀ z i, f z i ≠ X b i) (hs : ∀ z i j, f z i = X b j → f z j ≠ X b i)
    (hp : ∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) :
    ∃ Y : Finset ℕ, (∀ i ∈ Y, i < 1024) ∧
      (∀ c < 300, ∃ i ∈ Y, ((cols b).getD c 0).testBit i = true) ∧
      (∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ((compat b).getD i 0).testBit j = true) := by
  choose g hg hr using fun z => List.mem_iff_getElem.mp (rows_mem b (f z) (hi z) (hd z) (hs z))
  refine ⟨univ.image g,?_,?_,?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact (hg z).trans (rows_bound b)
  · intro c hc
    have h : c < (keys b).length := by rwa [keys_len]
    obtain ⟨z,hz,hz'⟩ := hits b f hi hd hs hp _ (List.getElem_mem h)
    refine ⟨g z,mem_image_of_mem g (mem_univ z),?_⟩
    rw [cols,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using h),Option.getD_some,List.getElem_map]
    exact (col_bit _ _ _ (hg z)).mpr (by rw [hr z]; exact ⟨hz,hz'⟩)
  · intro i hi j hj hn
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    obtain ⟨w,_,rfl⟩ := mem_image.mp hj
    apply compat_bit b _ _ (hg z) (hg w)
    rw [hr z,hr w]
    exact fun i j => hp z w i j (fun h => hn (congrArg g h))

#print axioms maskOf
end Cap31
