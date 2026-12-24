import Base58
open Matrix Finset
namespace P58
namespace Matching
variable {H : Type} [Fintype H] [LinearOrder H]
variable (R : H → H → Prop) [DecidableRel R]
variable (hs : ∀ i j, R i j ↔ R j i) (hn : ∀ i, ¬ R i i) (hu : ∀ i j k, R i j → R i k → j = k)

def mat : Matrix H H ℚ := of fun i j => if i = j then 7 else if R i j then -1 else 0
def iso : Finset H := {i | ∀ j, ¬ R i j}
def inv : Matrix H H ℚ := of fun i j =>
  ((if i = j then (if i ∈ iso R then 48 else 49) else 0) + (if R i j then 7 else 0))/336

private def t : Finset H := {i | ∃ j, R i j ∧ i < j}
private def U : Matrix H H ℚ := of fun i j =>
  if i = j then 1 else if R i j ∧ i < j then 1/7 else 0

include hs hn hu in
private lemma t_card : 2 * (t R).card + (iso R).card = Fintype.card H := by
  let s : Finset H := {i | ∃ j, R i j ∧ j < i}
  have eq : (t R).card = s.card := by
    let z := fun i : H => fun j : H => if R i j ∧ i < j then 1 else 0
    have h1 (i : H) : (∑ j, z i j) = if i ∈ t R then (1:ℕ) else 0 := by
      simp only [t, mem_filter, mem_univ, true_and]
      split
      next h =>
        obtain ⟨j,hj,hij⟩ := h
        rw [sum_eq_single_of_mem j (mem_univ _)]
        · simp [z,hj,hij]
        · intro k _ hkj
          simp [z,show ¬ R i k from fun hk => hkj (hu i k j hk hj)]
      next h => exact sum_eq_zero fun j _ => ite_eq_right fun hj => h ⟨j,hj⟩
    have h2 (i : H) : (∑ j, z j i) = if i ∈ s then (1:ℕ) else 0 := by
      simp only [s, mem_filter, mem_univ, true_and]
      split
      next h =>
        obtain ⟨j,hj,hji⟩ := h
        rw [sum_eq_single_of_mem j (mem_univ _)]
        · simp [z,(hs i j).mp hj,hji]
        · intro k _ hkj
          simp [z,show ¬ R k i from fun hk => hkj (hu i k j ((hs k i).mp hk) hj)]
      next h => exact sum_eq_zero fun j _ => ite_eq_right fun hj => h ⟨j,(hs j i).mp hj.1,hj.2⟩
    have e := sum_comm (s := univ) (t := univ) (f := z)
    simp_rw [h1,h2] at e
    simpa using e
  have q (i : H) : (if i ∈ t R then (1:ℕ) else 0) + (if i ∈ s then 1 else 0) +
      (if i ∈ iso R then 1 else 0) = 1 := by
    simp only [t,s,iso,mem_filter,mem_univ,true_and]
    by_cases h : ∃ j, R i j
    · obtain ⟨j,hj⟩ := h
      have a : ¬ ∀ k, ¬ R i k := fun hc => hc j hj
      rcases lt_or_gt_of_ne (show i ≠ j from fun h => hn i (h ▸ hj)) with hij|hji
      · have b : ¬ ∃ k, R i k ∧ k < i := by
          rintro ⟨k,hk,hki⟩; exact (lt_asymm hij) (hu i k j hk hj ▸ hki)
        simp [a,b,show ∃ k, R i k ∧ i < k from ⟨j,hj,hij⟩]
      · have b : ¬ ∃ k, R i k ∧ i < k := by
          rintro ⟨k,hk,hik⟩; exact (lt_asymm hji) (hu i k j hk hj ▸ hik)
        simp [a,b,show ∃ k, R i k ∧ k < i from ⟨j,hj,hji⟩]
    · push Not at h; simp [h]
  have e := sum_congr (s₁ := univ) rfl (fun i _ => q i)
  simp only [sum_add_distrib] at e
  simp at e
  omega

include hs hu in
private lemma product (i j : H) (hij : i ≤ j) :
    (U R * mat R) i j = if i = j then (if i ∈ t R then 48/7 else 7) else 0 := by
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ i)]
  have hii : U R i i = 1 := by simp [U]
  rw [hii,one_mul]
  by_cases h : i ∈ t R
  · have h' := h
    simp only [t,mem_filter,mem_univ,true_and] at h'
    obtain ⟨k,hk,hik⟩ := h'
    rw [sum_eq_single_of_mem k (mem_erase.mpr ⟨hik.ne',mem_univ k⟩)]
    · rcases hij.eq_or_lt with rfl | hij
      · simp [mat,U,hik.ne,hik.ne',hk,hik,h,(hs i k).mp hk]; norm_num
      · by_cases hj : j = k
        · subst j; simp [mat,U,hik.ne,hk,hik]
        · have h1 : ¬ R i j := fun h => hj (hu i j k h hk)
          have h2 : ¬ R k j := fun h => hij.ne (hu k i j ((hs i k).mp hk) h)
          simp [mat,U,hik.ne,hij.ne,Ne.symm hj,hk,hik,h1,h2]
    · intro l hl hlk
      simp [U,(mem_erase.mp hl).1.symm, show ¬ R i l from fun h => hlk (hu i l k h hk)]
  · have hn : ∀ k, ¬(R i k ∧ i < k) := fun k hk => h (mem_filter.mpr ⟨mem_univ _,k,hk⟩)
    rw [sum_eq_zero (fun k hk => by simp [U,(mem_erase.mp hk).1.symm, hn k]),add_zero]
    rcases hij.eq_or_lt with rfl|hij
    · simp [mat,h]
    · simp [mat,hij.ne,show ¬ R i j from fun hj => hn j ⟨hj,hij⟩]

include hs hn hu in
theorem determinant : (mat R).det = 48^((Fintype.card H - (iso R).card)/2) * 7^(iso R).card := by
  have ut : (U R).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [U,h.ne',h.not_gt]
  have du : (U R).det = 1 := by rw [det_of_isUpperTriangular ut]; simp [U]
  have lt : (U R * mat R).IsLowerTriangular := by
    intro i j h
    change i < j at h
    rw [product R hs hu i j h.le, ite_eq_right h.ne]
  rw [← one_mul (mat R).det,← du, ← det_mul,det_of_isLowerTriangular _ lt]
  simp_rw [fun i => product R hs hu i i le_rfl, ite_true]
  rw [prod_ite]
  have tc := t_card R hs hn hu
  have c1 : (univ.filter fun i => i ∈ t R) = t R := by ext; simp
  have c2 : (univ.filter fun i => i ∉ t R).card = (t R).card + (iso R).card := by
    have := card_filter_add_card_filter_not (s:=univ) (fun i => i ∈ t R)
    rw [c1,card_univ] at this; omega
  rw [prod_const, prod_const,c1,c2,show (Fintype.card H - (iso R).card)/2 = (t R).card by omega,
      pow_add,← mul_assoc,← mul_pow]
  norm_num

include hs hn hu in
theorem inverse : mat R * inv R = 1 := by
  ext i j
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ i),Matrix.one_apply]
  by_cases h : ∃ k, R i k
  · obtain ⟨k,hk⟩ := h
    have hik : i ≠ k := fun h => hn i (h ▸ hk)
    have hki := (hs i k).mp hk
    have hi : i ∉ iso R := fun h => (mem_filter.mp h).2 k hk
    have hkn : k ∉ iso R := fun h => (mem_filter.mp h).2 i hki
    rw [sum_eq_single_of_mem k (mem_erase.mpr ⟨hik.symm,mem_univ _⟩)]
    · rcases eq_or_ne i j with rfl | hij
      · simp [mat,inv,hik,hik.symm,hki,hi,hk,hn]; norm_num
      rcases eq_or_ne k j with rfl | hkj
      · simp [mat,inv,hik,hkn,hk,hn]; norm_num
      · have h1 : ¬ R i j := fun h => hkj (hu i k j hk h)
        have h2 : ¬ R k j := fun h => hij (hu k i j hki h)
        simp [mat,inv,hik,hk,hij,hkj,h1,h2]
    · intro l hl hlk
      simp [mat,(mem_erase.mp hl).1.symm,show ¬ R i l from fun h => hlk (hu i l k h hk)]
  · push Not at h
    have hi : i ∈ iso R := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [sum_eq_zero (fun k hk => by simp [mat,(mem_erase.mp hk).1.symm, h]),add_zero]
    rcases eq_or_ne i j with rfl|hij
    · simp [mat,inv,h,hi]; norm_num
    · simp [mat,inv,h,hij]

end Matching
end P58
open Finset Matrix
namespace P58.Design
variable (P : Design)
local instance (priority := high) : DecidableEq ↥P.high := LinearOrder.toDecidableEq
private def adj58 (x y : ↥P.high) : Prop := y.val ∈ P.gap x.val
private instance : DecidableRel P.adj58 := fun _ _ => inferInstanceAs (Decidable (_ ∈ P.gap _))
private lemma sg58 (x y : Pt) : x ∈ P.gap y ↔ y ∈ P.gap x := by
  simp [gap, ne_comm, disjoint_comm]
private lemma hsym58 (x y : ↥P.high) : P.adj58 x y ↔ P.adj58 y x := P.sg58 _ _
private lemma hn58 (x : ↥P.high) : ¬ P.adj58 x x := by simp [adj58,gap]
private lemma hu58 (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) (x y z : ↥P.high)
    (hy : P.adj58 x y) (hz : P.adj58 x z) : y = z := Subtype.ext
  (card_le_one.mp (h x x.property) _ (mem_inter.mpr ⟨hy,y.property⟩) _ (mem_inter.mpr ⟨hz,z.property⟩))
private lemma mi58 (x : ↥P.high) : x ∈ Matching.iso P.adj58 ↔ x.val ∈ P.iso := by
  simp only [Matching.iso,iso,mem_filter,true_and,x.property,adj58]
  constructor
  · intro h y hy
    by_contra hyl
    exact (mem_filter.mp h).2 ⟨y,mem_sdiff.mpr ⟨mem_univ _,hyl⟩⟩ hy
  · intro h; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩; intro y hy
    exact (mem_sdiff.mp y.property).2 (h hy)
private lemma ic58 : (Matching.iso P.adj58).card = P.iso.card := by
  apply card_bij (fun i _ => i.val)
  · exact fun i h => (P.mi58 i).mp h
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro i hi
    exact ⟨⟨i,(mem_filter.mp hi).1⟩, (P.mi58 _).mpr hi, rfl⟩
private lemma hd58 (x : ↥P.high) : P.d x.val = 0 := by
  have := x.property; simp [high,low] at this; exact this
private lemma dn58 (x : ↥P.high) (i : Pt) (hi : i ∈ P.low) : x.val ≠ i := by
  rintro rfl; exact (mem_sdiff.mp x.property).2 hi
private lemma off58 (x : ↥P.high) (i : Pt) (hi : i ∈ P.low) :
    P.M i x = if x.val ∈ P.gap i then -1 else 0 := by
  simp [M,P.hd58 x,(P.dn58 x i hi).symm]
private lemma off'58 (x : ↥P.high) (i : Pt) (hi : i ∈ P.low) :
    P.M x i = if x.val ∈ P.gap i then -1 else 0 := by
  simp [M,P.hd58 x,P.dn58 x i hi,P.sg58 i]

def s (i j : Pt) : ℚ := P.M i j - ↑(P.high ∩ P.gap i ∩ P.gap j).card * (49/336) +
    ↑(P.iso ∩ P.gap i ∩ P.gap j).card/336 -
    ↑(∑ x ∈ P.high ∩ P.gap i, (P.high ∩ P.gap j ∩ P.gap x).card)/48
private lemma prod58 (x : ↥P.high) (j : Pt) (hj : j ∈ P.low) :
    (∑ y : ↥P.high, Matching.inv P.adj58 x y * P.M y.val j) =
    - ((if x.val ∈ P.gap j then 49 - (if x.val ∈ P.iso then 1 else 0) else 0) +
        ↑(P.high ∩ P.gap j ∩ P.gap x.val).card * 7) / 336 := by
  have q (y : ↥P.high) : Matching.inv P.adj58 x y * P.M y.val j =
      - ((if x = y then if x.val ∈ P.gap j then 49 - (if x.val ∈ P.iso then 1 else 0) else 0 else 0) +
        (if y.val ∈ P.gap j then (if y.val ∈ P.gap x.val then 1 else 0) else 0) * 7) / 336 := by
    rw [P.off'58 y j hj]
    simp only [Matching.inv,of_apply,P.mi58,adj58]
    rcases eq_or_ne x y with rfl|h
    · by_cases a : x.val ∈ P.gap j <;> by_cases b : x.val ∈ P.iso <;> by_cases c : x.val ∈ P.gap x.val <;> norm_num [a,b,c]
    · by_cases a : y.val ∈ P.gap j <;> by_cases c : y.val ∈ P.gap x.val <;> norm_num [h,a,c]
  simp_rw [q]
  rw [← sum_div,sum_neg_distrib,sum_add_distrib,← sum_mul]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [sum_coe_sort P.high (fun y => if y ∈ P.gap j then (if y ∈ P.gap x.val then (1:ℚ) else 0) else 0),
    sum_ite_mem,sum_ite_mem]
  simp
private lemma sform58 (i j : Pt) (hi : i ∈ P.low) (hj : j ∈ P.low) :
    P.M i j - (∑ x : ↥P.high, P.M i x.val * (∑ y : ↥P.high, Matching.inv P.adj58 x y * P.M y.val j)) = P.s i j := by
  have q (x : ↥P.high) : P.M i x.val * (∑ y : ↥P.high, Matching.inv P.adj58 x y * P.M y.val j) =
      if x.val ∈ P.gap i then ((if x.val ∈ P.gap j then (49:ℚ) - (if x.val ∈ P.iso then 1 else 0) else 0) +
        ↑(P.high ∩ P.gap j ∩ P.gap x.val).card * 7) / 336 else 0 := by
    rw [P.off58 x i hi, P.prod58 x j hj]
    by_cases h : x.val ∈ P.gap i <;> simp [h]; ring
  simp_rw [q]
  rw [sum_coe_sort P.high (fun x => if x ∈ P.gap i then ((if x ∈ P.gap j then (49:ℚ) - (if x ∈ P.iso then 1 else 0) else 0) +
        ↑(P.high ∩ P.gap j ∩ P.gap x).card * 7) / 336 else 0),sum_ite_mem,
    ← sum_div,sum_add_distrib,sum_ite_mem,sum_sub_distrib,sum_ite_mem,sum_const,sum_const,← sum_mul]
  have eq : P.high ∩ P.gap i ∩ P.gap j ∩ P.iso = P.iso ∩ P.gap i ∩ P.gap j := by
    ext; simp only [mem_inter,iso,mem_filter]; tauto
  rw [eq]
  simp only [nsmul_eq_mul,Nat.cast_sum,s]; ring
private def idx58 {L : Type} (f : L → Pt) : ↥P.high ⊕ L → Pt := Sum.elim Subtype.val f
private lemma det58 {L : Type} [Fintype L] [DecidableEq L] (f : L → Pt) (hf : ∀ i, f i ∈ P.low)
    (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) :
    (P.M.submatrix (P.idx58 f) (P.idx58 f)).det = 48^((P.high.card-P.iso.card)/2) * 7^P.iso.card *
      (Matrix.of (fun i j => P.s (f i) (f j))).det := by
  let A := Matching.mat P.adj58
  let B := P.M.submatrix (Subtype.val : ↥P.high → Pt) f
  let C := P.M.submatrix f (Subtype.val : ↥P.high → Pt)
  let D := P.M.submatrix f f
  have e : P.M.submatrix (P.idx58 f) (P.idx58 f) = fromBlocks A B C D := by
    ext (i|i) (j|j)
    · change P.M i.val j.val = Matching.mat P.adj58 i j
      rcases eq_or_ne i j with rfl|ne
      · simp [M,P.hd58 i,Matching.mat]
      · simp [M,P.hd58 i,Matching.mat,adj58,ne,show i.val ≠ j.val from fun h => ne (Subtype.ext h)]; rfl
    all_goals rfl
  have hX : A * Matching.inv P.adj58 = 1 := Matching.inverse _ P.hsym58 P.hn58 (P.hu58 h)
  let ai : Invertible A := ⟨Matching.inv P.adj58,mul_eq_one_comm.mp hX,hX⟩
  have ea : A.det = 48^((P.high.card-P.iso.card)/2) * 7^P.iso.card := by
    unfold A; rw [Matching.determinant P.adj58 P.hsym58 P.hn58 (P.hu58 h), P.ic58,Fintype.card_coe]
  rw [e,det_fromBlocks₁₁,ea, Matrix.mul_assoc]
  congr 1; apply congrArg Matrix.det
  ext i j
  exact P.sform58 _ _ (hf i) (hf j)

def W {m : ℕ} (f : Fin m ≃ ↥P.low) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => P.s (f i) (f j)

theorem schur (hd : P.M.det = 0) (hs : ∀ f : Fin 58 → Pt, IsSquare (6 * (P.M.submatrix f f).det))
    (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) {m : ℕ} (f : Fin m ≃ ↥P.low) :
    (P.W f).det = 0 ∧ ∀ i : Fin m, IsSquare (6*48^((P.high.card-P.iso.card)/2)*7^P.iso.card *
       ((P.W f).submatrix (Subtype.val : {j : Fin m // j ≠ i} → Fin m)
         (Subtype.val : {j : Fin m // j ≠ i} → Fin m)).det) := by
  let g := fun i => (f i).val
  have hm : m = P.low.card := by simpa using Fintype.card_congr f
  have hu : P.high.card + m = 59 := by rw [hm,high,card_sdiff_add_card_eq_card (subset_univ _)]; simp [Pt]
  constructor
  · have bi : Function.Bijective (P.idx58 g) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · rintro (i|i) (j|j) e
        · exact congrArg Sum.inl (Subtype.ext e)
        · exact (P.dn58 i _ (f j).property e).elim
        · exact (P.dn58 j _ (f i).property e.symm).elim
        · exact congrArg Sum.inr (f.injective (Subtype.ext e))
      · simpa [Pt] using hu
    have e := det_submatrix_equiv_self (Equiv.ofBijective _ bi) P.M
    change (P.M.submatrix (P.idx58 g) (P.idx58 g)).det = P.M.det at e
    rw [hd,P.det58 g (fun i => (f i).property) h] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  · intro i
    let K := {j : Fin m // j ≠ i}
    have ck : Fintype.card K = m-1 := by
      change Fintype.card {j : Fin m // ¬ j = i} = _
      rw [Fintype.card_subtype_compl]; simp
    have c : Fintype.card (↥P.high ⊕ K) = 58 := by
      rw [Fintype.card_sum, Fintype.card_coe, ck]; have := i.isLt; omega
    let e := (Fintype.equivFinOfCardEq c).symm
    let k := fun j : K => g j.val
    let u := P.idx58 k
    have hs' := hs (u ∘ e)
    have rw' := det_submatrix_equiv_self e (P.M.submatrix u u)
    rw [submatrix_submatrix] at rw'
    rw [rw',P.det58 k (fun j => (f j.val).property) h,← mul_assoc,← mul_assoc] at hs'
    exact hs'
end P58.Design
