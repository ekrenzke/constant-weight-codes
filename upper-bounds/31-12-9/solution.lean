import CWBounds
open CWBounds Finset
namespace Tight31
abbrev I := Fin 31
abbrev W := Finset I
abbrev Fam := Finset W
variable {C A B : Fam} {X Y Z : W}

def hit (X : W) (i : I) : ℤ := if i ∈ X then 1 else 0
def o (X Y : W) : ℤ := (X ∩ Y).card
def s (A : Fam) (i : I) : ℤ := ∑ X ∈ A, hit X i

lemma symm_o (X Y : W) : o X Y = o Y X := by unfold o; rw [inter_comm]
lemma bound (hc : IsCode 31 12 9 C) (hx : X ∈ C) (hy : Y ∈ C) (hne : Y ≠ X) : o X Y ≤ 3 := by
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
lemma total (hc : IsCode 31 12 9 C) (ha : A ⊆ C) (U : W) (hu : ∀ X ∈ A, X ⊆ U) :
    ∑ i ∈ U, s A i = (A.card:ℤ)*9 := by
  have h := on A U hu (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_congr (s₂:=A) (g:= fun _ => (9:ℤ)) rfl (fun X hx => by simp [hc.1 X (ha hx)])]
  simp
lemma row (hc : IsCode 31 12 9 C) (ha : A ⊆ C) (hx : X ∈ A) (Y : W) (hy : Y ∈ A) :
    o X Y ≤ 3 + if Y = X then 6 else 0 := by
  split
  · subst Y; simp [o,hc.1 X (ha hx)]
  · simpa using bound hc (ha hx) (ha hy) (by assumption)
lemma diag (A : Fam) (X : W) (hx : X ∈ A) :
    ∑ Y ∈ A, (3 + if Y = X then 6 else 0 : ℤ) = (A.card:ℤ)*3+6 := by
  simp [sum_add_distrib,hx]
lemma per (hc : IsCode 31 12 9 C) (ha : A ⊆ C) (X : W) (hx : X ∈ A) :
    ∑ i ∈ X, s A i ≤ (A.card:ℤ)*3+6 := by
  rw [inc,← diag A X hx]; exact sum_le_sum (row hc ha hx)
lemma sq_tot (hc : IsCode 31 12 9 C) (ha : A ⊆ C) (U : W) (hu : ∀ X ∈ A, X ⊆ U) :
    ∑ i ∈ U, s A i * s A i ≤ (A.card:ℤ)*((A.card:ℤ)*3+6) := by
  rw [on A U hu]
  simpa [nsmul_eq_mul] using sum_le_sum (s:=A) (per hc ha)
lemma positive (k : ℤ) : k ≤ k*k := by
  rcases le_or_gt k 0 with h|h
  · nlinarith
  · have : 1 ≤ k := by omega
    nlinarith

def N (C : Fam) (Z : W) : Fam := C.filter fun X => o Z X = 0
def deg (C : Fam) (Z : W) : ℤ := (N C Z).card
lemma inside (X : W) (hx : X ∈ N C Z) : X ⊆ univ \ Z := by
  have h := (mem_filter.mp hx).2
  have he : Z ∩ X = ∅ := card_eq_zero.mp (by unfold o at h; omega)
  intro i hi; exact mem_sdiff.mpr ⟨mem_univ _, fun hz => by
    have : i ∈ Z ∩ X := mem_inter.mpr ⟨hz,hi⟩; simp [he] at this⟩
lemma degree (hc : IsCode 31 12 9 C) (hz : Z ∈ C) : deg C Z ≤ 8 := by
  by_contra! h
  unfold deg at h
  obtain ⟨A,hA,ka⟩ := exists_subset_card_eq (show 9 ≤ (N C Z).card by omega)
  have ha : A ⊆ C := hA.trans (filter_subset _ _)
  have hu := fun X (hx : X ∈ A) => inside X (hA hx)
  have h22 : (univ \ Z).card = 22 := by simp [card_sdiff_of_subset,hc.1 Z hz,I]
  have l := sum_nonneg (s:=univ \ Z) (fun i _ => show 0 ≤ s A i * s A i - 7 * s A i + 12 by
    linarith [positive (s A i-3)])
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,h22,nsmul_eq_mul,total hc ha _ hu,ka] at l
  have u := sq_tot hc ha _ hu
  rw [ka] at u; omega

def singles (C : Fam) (Z : W) : Fam := C.filter fun X => o Z X = 1
lemma singles_cap (hc : IsCode 31 12 9 C) (hz : Z ∈ C) (hd : deg C Z = 8) :
    (singles C Z).card ≤ 4 := by
  by_contra! h
  obtain ⟨B,hB,kb⟩ := exists_subset_card_eq (show 5 ≤ (singles C Z).card by omega)
  have hb : B ⊆ C := hB.trans (filter_subset _ _)
  let A := N C Z
  have ka : A.card = 8 := by unfold deg at hd; unfold A; omega
  have ha : A ⊆ C := filter_subset _ _
  let U := univ \ Z
  have hu : ∀ X ∈ A, X ⊆ U := fun X hx => inside X hx
  have h22 : U.card = 22 := by simp [U,card_sdiff_of_subset,hc.1 Z hz,I]
  have sa := total hc ha U hu
  have aa := sq_tot hc ha U hu
  have sb : ∑ i ∈ U, s B i = 40 := by
    have b := total hc hb univ (fun X _ => subset_univ X)
    have b' : ∑ i ∈ Z, s B i = 5 := by
      rw [inc,sum_congr (s₂:=B) (g:=fun _ => (1:ℤ)) rfl (fun X hx => (mem_filter.mp (hB hx)).2)]
      simp [kb]
    have := sum_sdiff (f:=s B) (subset_univ Z)
    rw [kb] at b
    unfold U; omega
  have bb : ∑ i ∈ U, s B i * s B i ≤ 100 := by
    have l := sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (f:=fun i => s B i*s B i - s B i) (fun i _ _ => sub_nonneg.mpr (positive _))
    rw [sum_sub_distrib, sum_sub_distrib, total hc hb _ (fun X _ => subset_univ X),kb,sb] at l
    have k := sq_tot hc hb univ (fun X _ => subset_univ X)
    rw [kb] at k; omega
  have ab : ∑ i ∈ U, s A i * s B i ≤ 120 := by
    rw [on A U hu]
    have l : ∀ X ∈ A, ∑ i ∈ X, s B i ≤ 15 := by
      intro X hx; rw [inc]
      have k := sum_le_sum (s:=B) (fun Y hy => bound hc (ha hx) (hb hy) (by
        rintro rfl; have := (mem_filter.mp hx).2; have := (mem_filter.mp (hB hy)).2; omega))
      simpa [kb] using k
    simpa [ka] using sum_le_sum l
  have l := sum_nonneg (s:=U) (fun i _ => show 0 ≤ 4 * (s A i * s A i) + 4 * (s A i * s B i) +
      s B i * s B i - 34 * s A i - 17 * s B i + 72 by linarith [positive (2*s A i+s B i-8)])
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,h22,nsmul_eq_mul] at l
  rw [ka] at aa sa; omega

def Q (x : ℤ) : ℤ := x*x-4*x
def t (C : Fam) (X : W) := ∑ i ∈ X, (s C i - 27)
lemma qBound (hc : IsCode 31 12 9 C) (k : C.card = 93) (hx : X ∈ C) :
    100 * (∑ Y ∈ C, Q (o X Y)) ≤ -21000 + 3 * (t C X * t C X) := by
  have l : ∀ Y ∈ C, Q (o X Y) ≤ -3 + (if o X Y = 0 then 3 else 0) + (if Y = X then 48 else 0) := by
    intro Y hy; by_cases e : Y = X
    · subst Y; norm_num [Q,o,hc.1 X hx]
    have := bound hc hx hy e
    have : 0 ≤ o X Y := by unfold o; omega
    rw [ite_eq_right e]; interval_cases o X Y <;> norm_num [Q]
  have u := sum_le_sum l
  simp only [sum_add_distrib,sum_const,k,nsmul_eq_mul, sum_ite_eq',hx,ite_true] at u
  have e0 : (∑ Y ∈ C, (if o X Y = 0 then 3 else 0 : ℤ)) = deg C X * 3 := by
    simp [deg,N,← sum_filter]
  rw [e0] at u
  have d := degree hc hx
  by_cases e : deg C X = 8
  · have l' : ∀ Y ∈ C, Q (o X Y) = o X Y - 6 + (if o X Y = 0 then 6 else 0) +
        (if o X Y = 1 then 2 else 0) + (if Y = X then 42 else 0) := by
      intro Y hy; by_cases e' : Y = X
      · subst Y; norm_num [Q,o,hc.1 X hx]
      have := bound hc hx hy e'
      have : 0 ≤ o X Y := by unfold o; omega
      rw [ite_eq_right e']; interval_cases o X Y <;> norm_num [Q]
    have v := sum_congr rfl l'
    have e0' : (∑ Y ∈ C, (if o X Y = 0 then 6 else 0 : ℤ)) = deg C X * 6 := by
      simp [deg,N,← sum_filter]
    have e1 : (∑ Y ∈ C, (if o X Y = 1 then 2 else 0 : ℤ)) = ((singles C X).card:ℤ)*2 := by
      simp [singles,← sum_filter]
    have z : t C X = (∑ Y ∈ C, o X Y) - 243 := by
      simp [t,sum_sub_distrib,inc,hc.1 X hx]
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,k,nsmul_eq_mul,e0',e1,sum_ite_eq',hx,ite_true] at v
    have := singles_cap hc hx e
    have w : ∑ Y ∈ C, Q (o X Y) ≤ -217 + t C X := by omega
    have w' : ∑ Y ∈ C, Q (o X Y) ≤ -207 := by omega
    linarith [sq_nonneg (t C X - 10)]
  · have : ∑ Y ∈ C, Q (o X Y) ≤ -210 := by omega
    linarith [mul_self_nonneg (t C X)]

def star (C : Fam) (i : I) := C.filter (fun X => i ∈ X)
def p (C : Fam) (i j : I) := s (star C i) j
lemma pcount (C : Fam) (i j : I) : p C i j = ((star (star C i) j).card:ℤ) := by
  simp [p,star,s,hit]
lemma psymm (C : Fam) (i j : I) : p C i j = p C j i := by
  simp [pcount,star,filter_filter,and_comm]
lemma pdiag (C : Fam) (i : I) : p C i i = s C i := by
  simp [pcount,star,filter_filter,s,hit]
lemma prow (hc : IsCode 31 12 9 C) (i : I) : ∑ j, p C i j = 9 * s C i := by
  rw [show (∑ j, p C i j) = (star C i).card * (9:ℤ) from
     total hc (A:=star C i) (filter_subset _ _) _ (fun X _ => subset_univ X)]
  simp [s,hit,star,mul_comm]
lemma pbound (hc : IsCode 31 12 9 C) (h : j ≠ i) : p C i j ≤ 8 := by
  by_contra! u; rw [pcount] at u
  obtain ⟨A,hA,k⟩ := exists_subset_card_eq (show 9 ≤ (star (star C i) j).card by omega)
  have ha : A ⊆ C := hA.trans ((filter_subset _ _).trans (filter_subset _ _))
  have w := sq_tot hc ha univ (fun X _ => subset_univ X)
  have z := total hc ha univ (fun X _ => subset_univ X)
  have si : s A i = 9 := by
    rw [s,sum_congr (f:=fun X => hit X i) (s₂:=A) (g:=fun _ => (1:ℤ)) rfl (fun X hx => ite_eq_left (mem_filter.mp (mem_filter.mp (hA hx)).1).2)]
    simp [k]
  have sj : s A j = 9 := by
    rw [s,sum_congr (f:=fun X => hit X j) (s₂:=A) (g:=fun _ => (1:ℤ)) rfl (fun X hx => ite_eq_left (mem_filter.mp (hA hx)).2)]
    simp [k]
  have l : ∀ x ∈ (univ : W), (if x=i then (42:ℤ) else 0) + (if x=j then 42 else 0) ≤
      s A x * s A x - 5 * s A x + 6 := by
    intro x _; by_cases e : x=i
    · subst x; norm_num [si,Ne.symm h]
    by_cases e' : x=j
    · subst x; norm_num [sj,h]
    simp [e,e']; linarith [positive (s A x-2)]
  have q := sum_le_sum l
  simp [sum_add_distrib,sum_sub_distrib,← mul_sum,show (univ:W).card = 31 from rfl] at q
  rw [k] at z w; omega
lemma rbound (hc : IsCode 31 12 9 C) (i : I) : s C i ≤ 30 := by
  have l : ∀ j ∈ (univ:W), p C i j ≤ 8 + if j = i then s C i - 8 else 0 := by
    intro j _; split
    · subst j; rw [pdiag]; omega
    · simpa using pbound hc (by assumption : j ≠ i)
  have h := sum_le_sum l
  simp [prow hc,sum_add_distrib,I] at h; omega
lemma heat (C : Fam) (f : I → I → ℤ) :
    ∑ i, ∑ j, p C i j * f i j = ∑ X ∈ C, ∑ i ∈ X, ∑ j ∈ X, f i j := by
  simp only [p, on (U:=univ) (ha:=fun X _ => subset_univ X),star,sum_filter]
  rw [sum_comm]; simp
lemma gram1 (C : Fam) :
    ∑ i, s C i * s C i = ∑ X ∈ C, ∑ Y ∈ C, o X Y := by
  rw [on C univ (fun X _ => subset_univ X)]; simp_rw [inc]
lemma gram2 (C : Fam) :
    ∑ i, ∑ j, p C i j * p C i j = ∑ X ∈ C, ∑ Y ∈ C, o X Y * o X Y := by
  rw [heat]; apply sum_congr rfl; intro X _
  simp only [p,inc,star,sum_filter]
  rw [sum_comm]; apply sum_congr rfl; intro Y _
  simp [o]
lemma gram3 (C : Fam) :
    ∑ i, ∑ j, p C i j * ((s C i - 27)*(s C j - 27)) = ∑ X ∈ C, t C X * t C X := by
  rw [heat]; simp only [t,sum_mul_sum]
set_option maxHeartbeats 4000000
def a (r : ℤ) : ℤ := ([-358700, -152703, -148366, -143467, -218700, -135596, -131333, -260000, -121698, -237200, -109637, -105451, -100897, -95844, -90070, -83154, -75939, -71551, -66783, -61245, -53986, -46790, -48199, -37480, -33754, -26596, -22006, -4937, 4342, 10857, 71652] : List ℤ).getD r.toNat 0
def b (r : ℤ) : ℤ := ([6022, 41809, 39821, 37973, 17775, 33644, 31537, 17049, 28254, 19433, 25711, 24229, 22807, 21462, 20227, 19154, 18083, 16705, 15348, 13942, 12445, 11074, 9442, 7860, 6927, 4327, 2527, -1279, -4847, -8832, -19391] : List ℤ).getD r.toNat 0
def F (r u p : ℤ) :=
  100*(300*(r-27)^2+3*r*(r-27)^2+90*p*(r-27)*(u-27)) +
  a r * (30*p-8*r)+b r*(30*(u-27)+(r-27)) - 300000 * (p-7)*(p-8)
lemma pairCheck :
    (List.range 31).all (fun r => (List.range 31).all (fun u => (List.range 9).all
      fun p => decide (F r u p + F u r p ≤ 59999))) = true := by
  decide +kernel
lemma pair (r u p : ℤ) (hr : 0 ≤ r) (hr' : r ≤ 30) (hu : 0 ≤ u) (hu' : u ≤ 30)
    (hp : 0 ≤ p) (hp' : p ≤ 8) : F r u p + F u r p ≤ 59999 := by
  have h := pairCheck
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  simpa only [Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hp]
    using h r.toNat (by omega) u.toNat (by omega) p.toNat (by omega)

def L (C : Fam) (i j : I) : ℤ := F (s C i) (s C j) (p C i j)
lemma objective (hc : IsCode 31 12 9 C) (k : C.card = 93) (i : I) :
    (∑ j, L C i j) - L C i i = 300000 * (4 * (s C i * s C i) - 42 * s C i + 507 -
      ∑ j, p C i j * p C i j) + 9000 * ∑ j, p C i j * ((s C i - 27)*(s C j - 27)) := by
  have m := total hc (Subset.refl C) univ (fun X _ => subset_univ X)
  rw [k] at m
  have h (r u v : ℤ) : F r u v = 100*(300*(r-27)^2+3*r*(r-27)^2) +
      9000*(v*((r-27)*(u-27))) + a r*(30*v-8*r) + b r*(30*(u-27)+(r-27)) -
      300000*(v*v-15*v+56) := by unfold F; ring
  simp only [L,h,pdiag,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      show (univ:W).card = 31 from rfl,prow hc,m]
  ring
lemma totalBound (hc : IsCode 31 12 9 C) :
    2 * (∑ i, ((∑ j, L C i j) - L C i i)) ≤ 59999 * 930 := by
  have h (i : I) : (∑ j, (L C i j + L C j i)) - (L C i i + L C i i) ≤ 59999 * 30 := by
    have z : ∀ j ∈ (univ:W).erase i, L C i j + L C j i ≤ 59999 := by
      intro j hj
      have nn (D : Fam) (v : I) : 0 ≤ s D v := by
        exact sum_nonneg fun _ _ => by unfold hit; split <;> norm_num
      unfold L; rw [psymm C j i]
      exact pair _ _ _ (nn _ _) (rbound hc _) (nn _ _) (rbound hc _)
        (nn (star C i) _) (pbound hc (mem_erase.mp hj).1)
    rw [← sum_erase_eq_sub (mem_univ i)]
    simpa [card_erase_of_mem,show (univ:W).card = 31 from rfl] using sum_le_sum z
  have u := sum_le_sum (s:=univ) (fun i _ => h i)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,show (univ:W).card = 31 from rfl] at u
  rw [sum_comm (f:=fun i j => L C j i)] at u
  rw [sum_sub_distrib]; omega
lemma contra (hc : IsCode 31 12 9 C) (k : C.card = 93) : False := by
  have h := totalBound hc
  have w := sum_le_sum (s:=C) (fun X hx => qBound hc k hx)
  have m := total hc (Subset.refl C) univ (fun X _ => subset_univ X)
  rw [k] at m
  simp only [objective hc k,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    show (univ : W).card = 31 from rfl,gram1,gram2,gram3,m] at h
  simp only [Q,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,k] at w
  omega
end Tight31

theorem solution : CWBounds.UpperBound 31 12 9 92 := by
  intro C hc
  by_contra! h
  obtain ⟨A,ha,k⟩ := exists_subset_card_eq (show 93 ≤ C.card by omega)
  apply Tight31.contra (C:=A) _ k
  exact ⟨fun X hx => hc.1 X (ha hx),fun X hx Y hy => hc.2 X (ha hx) Y (ha hy)⟩
#print axioms solution
