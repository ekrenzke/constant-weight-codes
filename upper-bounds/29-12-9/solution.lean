import CWBounds
open CWBounds Finset
namespace Tight29
abbrev I := Fin 29
abbrev W := Finset I
abbrev Fam := Finset W
variable {C A B : Fam} {X Y Z : W}

def hit (X : W) (i : I) : ℤ := if i ∈ X then 1 else 0
def o (X Y : W) : ℤ := (X ∩ Y).card
def s (A : Fam) (i : I) : ℤ := ∑ X ∈ A, hit X i

lemma symm_o (X Y : W) : o X Y = o Y X := by unfold o; rw [inter_comm]
lemma bound (hc : IsCode 29 12 9 C) (hx : X ∈ C) (hy : Y ∈ C) (hne : Y ≠ X) : o X Y ≤ 3 := by
  have hh := (hc.2 X hx Y hy (Ne.symm hne)).trans (card_union_le _ _)
  have a := card_sdiff_add_card_inter X Y
  have b := card_sdiff_add_card_inter Y X
  rw [inter_comm] at b
  have := hc.1 X hx
  have := hc.1 Y hy
  unfold o; omega
lemma inc (A : Fam) (X : W) : ∑ i ∈ X, s A i = ∑ Y ∈ A, o X Y := by
  unfold s; rw [sum_comm]
  exact sum_congr rfl fun Y _ => by simp [hit,o]
lemma expand (A : Fam) (U : W) (f : I → ℤ) :
    ∑ i ∈ U, s A i * f i = ∑ X ∈ A, ∑ i ∈ U ∩ X, f i := by
  simp only [s,sum_mul,hit,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_mem]
lemma on (A : Fam) (U : W) (ha : ∀ X ∈ A, X ⊆ U) (f : I → ℤ) :
    ∑ i ∈ U, s A i * f i = ∑ X ∈ A, ∑ i ∈ X, f i := by
  rw [expand]; exact sum_congr rfl fun X hx => by rw [inter_eq_right.mpr (ha X hx)]
lemma total (hc : IsCode 29 12 9 C) (ha : A ⊆ C) (U : W) (hu : ∀ X ∈ A, X ⊆ U) :
    ∑ i ∈ U, s A i = (A.card:ℤ)*9 := by
  have h := on A U hu (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_congr (s₂:=A) (g:= fun _ => (9:ℤ)) rfl (fun X hx => by simp [hc.1 X (ha hx)])]
  simp
lemma row (hc : IsCode 29 12 9 C) (ha : A ⊆ C) (hx : X ∈ A) (Y : W) (hy : Y ∈ A) :
    o X Y ≤ 3 + if Y = X then 6 else 0 := by
  split
  · subst Y; simp [o,hc.1 X (ha hx)]
  · simpa using bound hc (ha hx) (ha hy) (by assumption)
lemma diag (A : Fam) (X : W) (hx : X ∈ A) :
    ∑ Y ∈ A, (3 + if Y = X then 6 else 0 : ℤ) = (A.card:ℤ)*3+6 := by
  simp [sum_add_distrib,hx]
lemma per (hc : IsCode 29 12 9 C) (ha : A ⊆ C) (X : W) (hx : X ∈ A) :
    ∑ i ∈ X, s A i ≤ (A.card:ℤ)*3+6 := by
  rw [inc,← diag A X hx]; exact sum_le_sum (row hc ha hx)
lemma sq_tot (hc : IsCode 29 12 9 C) (ha : A ⊆ C) (U : W) (hu : ∀ X ∈ A, X ⊆ U) :
    ∑ i ∈ U, s A i * s A i ≤ (A.card:ℤ)*((A.card:ℤ)*3+6) := by
  rw [on A U hu]
  simpa [nsmul_eq_mul] using sum_le_sum (s:=A) (per hc ha)
lemma sat {α : Type} {R : Finset α} {f g : α → ℤ} (hh : ∀ x ∈ R, f x ≤ g x)
    (he : ∑ x ∈ R, g x ≤ ∑ x ∈ R, f x) : ∀ x ∈ R, f x = g x := by
  intro x hx
  exact le_antisymm (hh x hx) (le_of_not_gt (fun h => (not_lt.mpr he) (sum_lt_sum hh ⟨x,hx,h⟩)))
lemma gap (k : ℤ) : 0 ≤ k*k-5*k+6 := by
  rcases le_or_gt k 2 with h|h
  · nlinarith
  · have : 3 ≤ k := by omega
    nlinarith
lemma positive (k : ℤ) : k ≤ k*k := by
  rcases le_or_gt k 0 with h|h
  · nlinarith
  · have : 1 ≤ k := by omega
    nlinarith

variable {U V : W}
lemma packed (hc : IsCode 29 12 9 C) (ha : A ⊆ C) (hu : ∀ X ∈ A, X ⊆ U)
    (h20 : U.card = 20) : 5*((A.card:ℤ)*9)-120 ≤ ∑ i ∈ U, s A i * s A i := by
  have h := sum_nonneg (s:=U) (fun i _ => gap (s A i))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,h20,nsmul_eq_mul,total hc ha U hu] at h
  omega
lemma profile (hc : IsCode 29 12 9 C) (ha : A ⊆ C) (hu : ∀ X ∈ A, X ⊆ U)
    (h20 : U.card = 20) (ka : A.card = 5) (hy : Y ∈ A) :
    (∀ i ∈ U, s A i * s A i - 5 * s A i + 6 = 0) ∧
    (∑ i ∈ Y, s A i = 21) ∧ (∀ X ∈ A, o Y X ≠ 0) := by
  have h := packed hc ha hu h20
  have h' := sq_tot hc ha U hu
  rw [ka] at h h'
  norm_num at h h'
  have m : ∑ i ∈ Y, s A i = 21 := by
    rw [on A U hu] at h
    refine sat (f:=fun X => ∑ i ∈ X, s A i) (g:=fun _ => 21) (R:=A) ?_ ?_ Y hy
    · simpa [ka] using per hc ha
    · simpa [ka,nsmul_eq_mul] using h
  refine ⟨?_,m,?_⟩
  · apply (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ U) => gap (s A i))).mp
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,h20,nsmul_eq_mul,total hc ha U hu,ka]
    omega
  · have k := sat (row hc ha hy) (by rw [diag A Y hy, ← inc, m, ka]; norm_num)
    intro X hx; rw [k X hx]; split <;> norm_num
lemma s_nn (B : Fam) (i : I) : 0 ≤ s B i := by
  exact sum_nonneg fun _ _ => by unfold hit; split <;> norm_num
lemma restr (hc : IsCode 29 12 9 C) (hb : B ⊆ C) (kb : B.card = 3)
    (hx : X ∈ C) (hxb : X ∉ B) : ∑ i ∈ V ∩ X, s B i ≤ 9 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun i _ _ => s_nn B i)) ?_
  rw [inc]
  have h := sum_le_sum (s:=B) (fun Y hy => bound hc hx (hb hy) (by rintro rfl; contradiction))
  simpa [kb] using h
lemma moment (hc : IsCode 29 12 9 C) (hb : B ⊆ C) (kb : B.card = 3) (V : W) :
    ∑ i ∈ V, s B i * s B i ≤ (∑ i ∈ V, s B i)+18 := by
  have l := sum_le_sum_of_subset_of_nonneg (subset_univ V)
    (f:=fun i => s B i*s B i - s B i) (fun i _ _ => sub_nonneg.mpr (positive _))
  rw [sum_sub_distrib, sum_sub_distrib, total hc hb _ (fun X _ => subset_univ X),kb] at l
  have k := sq_tot hc hb univ (fun X _ => subset_univ X)
  rw [kb] at k
  omega

lemma rigidity (hc : IsCode 29 12 9 C) (hb : B ⊆ C) (kb : B.card = 3)
    (h11 : V.card = 11) (hp : ∀ i ∈ V, s A i*s A i - 5*s A i + 6 = 0)
    (ht : ∑ i ∈ V, s A i = 24) (ht' : 18 ≤ ∑ i ∈ V, s B i)
    (hm : ∑ i ∈ V, s A i * s B i ≤ 36) :
    (∑ i ∈ V, s A i * s B i = 36) ∧ (∀ i ∈ V, s B i = 2*(3-s A i)) := by
  let f := fun i => s B i*s B i - 12*s B i + 4*(s A i*s B i) - 4*s A i + 12
  have eq : ∀ i ∈ V, f i = (s B i - 2*(3-s A i))^2 := by
    intro i hi
    unfold f; linear_combination -4 * hp i hi
  have hn : ∀ i ∈ V, 0 ≤ f i := by
    intro i hi; rw [eq i hi]; exact sq_nonneg _
  have g := sum_nonneg hn
  have h1 := moment hc hb kb V
  have hf : (∑ i ∈ V, f i) = 0 ∧ ∑ i ∈ V, s A i * s B i = 36 := by
    simp only [f,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,h11,ht] at g ⊢
    omega
  refine ⟨hf.2,fun i hi => ?_⟩
  have he := (sum_eq_zero_iff_of_nonneg hn).mp hf.1 i hi
  rw [eq i hi] at he
  nlinarith

lemma impossible (hc : IsCode 29 12 9 C) (ha : A ⊆ C) (ka : A.card = 5)
    (hb : B ⊆ C) (kb : B.card = 3) (h20 : U.card = 20) (hu : ∀ X ∈ A, X ⊆ U)
    (hy : Y ∈ A) (hby : ∀ X ∈ B, o Y X = 0) (hs : 18 ≤ ∑ i ∈ U, s B i) : False := by
  let V := U \ Y
  have sub := hu Y hy
  have h11 : V.card = 11 := by rw [card_sdiff_of_subset sub,h20,hc.1 Y (ha hy)]
  obtain ⟨hp,ht,hp'⟩ := profile hc ha hu h20 ka hy
  have ha' : ∑ i ∈ V, s A i = 24 := by
    have g := sum_sdiff (f:=s A) sub
    rw [total hc ha U hu,ka,ht] at g
    unfold V; omega
  have hb' : 18 ≤ ∑ i ∈ V, s B i := by
    have g := sum_sdiff (f:=s B) sub
    rw [inc B Y,sum_eq_zero hby] at g
    unfold V; omega
  have hsum : ∑ i ∈ V, s A i*s B i = ∑ X ∈ A.erase Y, ∑ i ∈ V ∩ X, s B i := by
    rw [expand, ← add_sum_erase A _ hy]
    have z : V ∩ Y = ∅ := by ext i; simp [V]
    rw [z,sum_empty,zero_add]
  have h9 : ∀ X ∈ A.erase Y, ∑ i ∈ V ∩ X, s B i ≤ 9 := by
    intro X hx
    have a := (mem_erase.mp hx).2
    exact restr hc hb kb (ha a) fun b => hp' X a (hby X b)
  have k : (A.erase Y).card = 4 := by rw [card_erase_of_mem hy,ka]
  have hm : ∑ i ∈ V, s A i*s B i ≤ 36 := by
    rw [hsum]; simpa [k] using sum_le_sum h9
  obtain ⟨he,hr⟩ := rigidity hc hb kb h11 (fun i hi => hp i (mem_sdiff.mp hi).1) ha' hb' hm
  rw [hsum] at he
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < (A.erase Y).card by omega)
  have ho := sat h9 (by simp [he,k]) X hx
  have ee : ∑ i ∈ V ∩ X, s B i = ∑ i ∈ V ∩ X, 2*(3-s A i) :=
    sum_congr rfl fun i hi => hr i (mem_inter.mp hi).1
  rw [← mul_sum,ho] at ee
  omega

def N (C : Fam) (Z : W) : Fam := C.filter fun X => o Z X = 0
def deg (C : Fam) (Z : W) : ℤ := (N C Z).card
lemma inside (X : W) (hx : X ∈ N C Z) : X ⊆ univ \ Z := by
  have h := (mem_filter.mp hx).2
  have he : Z ∩ X = ∅ := card_eq_zero.mp (by unfold o at h; omega)
  intro i hi; exact mem_sdiff.mpr ⟨mem_univ _, fun hz => by
    have : i ∈ Z ∩ X := mem_inter.mpr ⟨hz,hi⟩; simp [he] at this⟩
lemma degree (hc : IsCode 29 12 9 C) (hz : Z ∈ C) : deg C Z ≤ 5 := by
  by_contra! h
  unfold deg at h
  obtain ⟨A,hA,ka⟩ := exists_subset_card_eq (show 6 ≤ (N C Z).card by omega)
  have ha : A ⊆ C := hA.trans (filter_subset _ _)
  have hu := fun X (hx : X ∈ A) => inside X (hA hx)
  have h20 : (univ \ Z).card = 20 := by simp [card_sdiff_of_subset,hc.1 Z hz,I]
  have l := packed hc ha hu h20
  have u := sq_tot hc ha _ hu
  rw [ka] at l u; omega
lemma edge (hc : IsCode 29 12 9 C) (hz : Z ∈ C) (hy : Y ∈ N C Z) (hd : deg C Z = 5) :
    deg C Y ≤ 3 := by
  by_contra! h
  have hy' : Y ∈ C := (mem_filter.mp hy).1
  have hz' : Z ∈ N C Y := mem_filter.mpr ⟨hz, by rw [symm_o]; exact (mem_filter.mp hy).2⟩
  unfold deg at h hd
  obtain ⟨B,hB,kb⟩ := exists_subset_card_eq (show 3 ≤ ((N C Y).erase Z).card by
    rw [card_erase_of_mem hz']; omega)
  have hb : B ⊆ C := hB.trans ((erase_subset _ _).trans (filter_subset _ _))
  have h20 : (univ \ Z).card = 20 := by simp [card_sdiff_of_subset,hc.1 Z hz,I]
  apply impossible hc (A:=N C Z) (filter_subset _ _) (by omega) hb kb h20 inside hy
    (fun X hx => (mem_filter.mp (mem_erase.mp (hB hx)).2).2)
  have h1 := sum_sdiff (f:=s B) (subset_univ Z)
  rw [total hc hb _ (fun X _ => subset_univ X), kb, inc B Z] at h1
  have h2 := sum_le_sum (s:=B) (fun X hx => bound hc hz (hb hx) (mem_erase.mp (hB hx)).1)
  simp only [sum_const,nsmul_eq_mul,kb] at h2
  omega

def e (X Y : W) : ℤ := if o X Y = 0 then 1 else 0
lemma e_sum (C : Fam) (X : W) : ∑ Y ∈ C, e X Y = deg C X := by simp [e,deg,N]
lemma global (hc : IsCode 29 12 9 C) (k : C.card = 59) : ∑ X ∈ C, ∑ Y ∈ C, e X Y ≤ 236 := by
  let f := fun X Y => e X Y * (deg C X - 4)
  have h0 : ∀ X ∈ C, ∀ Y ∈ C, f X Y + f Y X ≤ 0 := by
    intro X hx Y hy
    unfold f e
    rw [symm_o Y X]
    by_cases hz : o X Y = 0
    · simp [hz]
      have dx := degree hc hx
      have dy := degree hc hy
      have := edge hc hx (show Y ∈ N C X from mem_filter.mpr ⟨hy,hz⟩)
      have := edge hc hy (show X ∈ N C Y from mem_filter.mpr ⟨hx,by rw [symm_o]; exact hz⟩)
      omega
    · simp [hz]
  have h1 := sum_nonpos (s:=C) fun X hx => sum_nonpos (s:=C) (h0 X hx)
  simp only [sum_add_distrib] at h1
  rw [sum_comm (f:=fun X Y => f Y X)] at h1
  have h2 : ∑ X ∈ C, ∑ Y ∈ C, f X Y ≤ 0 := by omega
  have h3 : ∑ X ∈ C, 4*((∑ Y ∈ C, e X Y)-4) ≤ ∑ X ∈ C, ∑ Y ∈ C, f X Y := by
    apply sum_le_sum; intro X _
    unfold f; rw [← sum_mul, e_sum]; nlinarith [sq_nonneg (deg C X - 4)]
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,k] at h3
  omega

/- Off-diagonal ordered pairs. -/
def K (a b c : ℤ) (X : W) (i j : I) : ℤ :=
  a*hit X i*hit X j + b*hit X i + b*hit X j + c -
    (if j = i then (a+2*b)*hit X i+c else 0)
lemma self (a b c : ℤ) (X : W) (i : I) : K a b c X i i = 0 := by
  unfold K hit; by_cases h : i ∈ X <;> simp [h]; ring
lemma swap (a b c : ℤ) (X : W) (i j : I) : K a b c X i j = K a b c X j i := by
  by_cases h : i = j
  · rw [h]
  · simp [K,h,Ne.symm h]; ring
lemma hit_sum (X Y : W) : ∑ i ∈ Y, hit X i = o X Y := by
  rw [symm_o]; simp [hit,o]
lemma Krow (a b c : ℤ) (X Y : W) (i : I) (hi : i ∈ Y) :
    ∑ j ∈ Y, K a b c X i j = a*hit X i*o X Y + Y.card*(b*hit X i) + b*o X Y + Y.card*c -
      ((a+2*b)*hit X i+c) := by
  simp only [K,sum_sub_distrib,sum_add_distrib,← mul_sum,hit_sum,sum_const,nsmul_eq_mul,
    sum_ite_eq',ite_eq_left hi]
  ring
lemma Ksum (a b c : ℤ) (X Y : W) :
    ∑ i ∈ Y, ∑ j ∈ Y, K a b c X i j =
    a*o X Y*(o X Y-1)+2*b*((Y.card:ℤ)-1)*o X Y+c*Y.card*((Y.card:ℤ)-1) := by
  rw [sum_congr rfl (Krow a b c X Y)]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hit_sum,sum_const,nsmul_eq_mul]
  ring
lemma Kdot (a b c : ℤ) (X Y : W) (h : ∀ i, b*(∑ j, K a b c X i j) = 0)
    (h' : ∀ i, c*(∑ j, K a b c X i j) = 0) :
    ∑ i, ∑ j, K a b c X i j * K a b c Y i j =
    a*(∑ i ∈ Y, ∑ j ∈ Y, K a b c X i j) := by
  have eq : ∀ i j,
      K a b c X i j * K a b c Y i j =
      a*(if i ∈ Y then if j ∈ Y then K a b c X i j else 0 else 0) +
      (b*(if i ∈ Y then K a b c X i j else 0) + b*(if j ∈ Y then K a b c X j i else 0)) +
      c*K a b c X i j := by
    intro i j
    by_cases he : j = i
    · subst j; simp [self]
    rw [swap a b c X j i]
    unfold K hit
    by_cases hi : i ∈ Y <;> by_cases hj : j ∈ Y <;> simp [hi,hj,he] <;> ring
  simp only [eq,sum_add_distrib]
  have p : ∑ i, ∑ j, c*K a b c X i j = 0 := by simp only [← mul_sum,h',sum_const_zero]
  have r : ∑ i, ∑ j, b*(if i ∈ Y then K a b c X i j else 0) = 0 := by
    apply sum_eq_zero; intro i _; by_cases hi : i ∈ Y
    · simp only [ite_eq_left hi,← mul_sum,h]
    · simp [hi]
  rw [p,r,sum_comm (f:=fun i j => b*(if j ∈ Y then K a b c X j i else 0)),r]
  simp only [add_zero,← mul_sum]
  congr 1
  have aux : ∀ i, ∑ j, (if i ∈ Y then if j ∈ Y then K a b c X i j else 0 else 0) =
      if i ∈ Y then ∑ j ∈ Y, K a b c X i j else 0 := by
    intro i; by_cases hi : i ∈ Y <;> simp [hi,sum_ite_mem]
  simp only [aux,sum_ite_mem,univ_inter]

def P (v : ℤ) := v*(v-1)
def Q (v : ℤ) := 189*P v-896*v+1296
lemma commute (C : Fam) (f : W → W → I → I → ℤ) :
    ∑ X ∈ C, ∑ Y ∈ C, ∑ i, ∑ j, f X Y i j = ∑ i, ∑ j, ∑ X ∈ C, ∑ Y ∈ C, f X Y i j := by
  simp_rw [sum_comm (s:=C) (t:=(univ : W))]
lemma grams (C : Fam) (a b c : ℤ) :
    ∑ i, ∑ j, (∑ X ∈ C, K a b c X i j)^2 =
    ∑ X ∈ C, ∑ Y ∈ C, ∑ i, ∑ j, K a b c X i j * K a b c Y i j := by
  rw [commute]; simp only [sq,sum_mul_sum]
lemma delsarte (hc : IsCode 29 12 9 C) : 0 ≤ ∑ X ∈ C, ∑ Y ∈ C, Q (o X Y) := by
  have h : ∀ X ∈ C, ∀ i, ∑ j, K 189 (-56) 18 X i j = 0 := by
    intro X hx i; rw [Krow _ _ _ _ _ _ (mem_univ i)]
    simp [o,hc.1 X hx,I]; ring
  have h1 : ∀ X ∈ C, ∀ Y ∈ C, ∑ i, ∑ j, K 189 (-56) 18 X i j * K 189 (-56) 18 Y i j =
      189*Q (o X Y) := by
    intro X hx Y hy
    rw [Kdot _ _ _ _ _ (by simp [h X hx]) (by simp [h X hx]), Ksum, hc.1 Y hy]
    unfold Q P; push_cast; ring
  have h2 : 0 ≤ ∑ i, ∑ j, (∑ X ∈ C, K 189 (-56) 18 X i j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  rw [grams, sum_congr rfl (fun X hx => sum_congr rfl (h1 X hx))] at h2
  simp only [← mul_sum] at h2; omega
lemma rounds (hc : IsCode 29 12 9 C) (k : C.card = 59) :
    22368 ≤ ∑ X ∈ C, ∑ Y ∈ C, P (o X Y) := by
  let r := fun i j => ∑ X ∈ C, K 1 0 0 X i j
  have m : ∑ i, ∑ j, r i j = 59*72 := by
    have u : ∀ X ∈ C, ∑ i, ∑ j, K 1 0 0 X i j = 72 := by
      intro X hx; rw [Ksum]; norm_num [o,hc.1 X hx]
    unfold r
    simp_rw [sum_comm (t:=C) (s:=(univ : W))]
    rw [sum_congr rfl u]; simp [k]
  have v : ∀ X ∈ C, ∀ Y ∈ C, ∑ i, ∑ j, K 1 0 0 X i j * K 1 0 0 Y i j = P (o X Y) := by
    intro X hx Y hy; rw [Kdot _ _ _ _ _ (by simp) (by simp), Ksum]; simp [P]
  have mm : ∑ i, ∑ j, r i j ^ 2 = ∑ X ∈ C, ∑ Y ∈ C, P (o X Y) := by
    unfold r; rw [grams, sum_congr rfl (fun X hx => sum_congr rfl (v X hx))]
  have w : ∀ i j, 0 ≤ r i j ^ 2 - 11 * r i j + (if j = i then 0 else 30) := by
    intro i j
    by_cases h : j = i
    · subst j; simp [r,self]
    · simp only [ite_eq_right h]; nlinarith [positive (r i j-5)]
  have g := sum_nonneg (s:=univ) fun i _ => sum_nonneg (s:=univ) fun j _ => w i j
  have co : ∀ i : I, ∑ j : I, (if j = i then 0 else 30 : ℤ) = 840 := by
    intro i
    rw [← add_sum_erase univ _ (mem_univ i)]
    simp only [ite_true,zero_add]
    rw [sum_congr rfl (g:=fun _ => (30:ℤ)) (fun j hj => ite_eq_right (mem_erase.mp hj).1)]
    norm_num [card_erase_of_mem,I]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,m,mm,co,sum_const,nsmul_eq_mul] at g
  norm_num [I] at g
  omega

lemma lp (hc : IsCode 29 12 9 C) (X : W) (hx : X ∈ C) (Y : W) (hy : Y ∈ C) :
    3*Q (o X Y) + 329*P (o X Y) ≤ 1200 + 2688*e X Y + if Y = X then 43008 else 0 := by
  by_cases h : Y = X
  · subst Y; norm_num [Q,P,e,o,hc.1 X hx]
  have h3 := bound hc hx hy h
  have h0 : 0 ≤ o X Y := Int.natCast_nonneg _
  interval_cases v : o X Y <;> norm_num [v,Q,P,e,h]
lemma contra (hc : IsCode 29 12 9 C) (k : C.card = 59) : False := by
  have h := sum_le_sum (s:=C) fun X hx => sum_le_sum (s:=C) (lp hc X hx)
  have he : ∀ X ∈ C, ∑ Y ∈ C, (if Y = X then 43008 else 0 : ℤ) = 43008 :=
    fun X hx => by simp [hx]
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_congr rfl he] at h
  simp only [sum_const,nsmul_eq_mul,k] at h
  have := global hc k
  have := delsarte hc
  have := rounds hc k
  omega
end Tight29

theorem solution : CWBounds.UpperBound 29 12 9 58 := by
  intro C hc
  by_contra! h
  obtain ⟨A,ha,k⟩ := exists_subset_card_eq (show 59 ≤ C.card by omega)
  apply Tight29.contra (C:=A) _ k
  exact ⟨fun X hx => hc.1 X (ha hx),fun X hx Y hy => hc.2 X (ha hx) Y (ha hy)⟩
#print axioms solution
