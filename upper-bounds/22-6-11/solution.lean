import CWBounds


/- A sum-of-squares form of the Johnson scheme inequalities. -/
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))}

def H : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, z =>
     2 * ((a:ℤ)*z * H k (a-1) b c (z-1) - (b:ℤ)*c * H k a (b-1) (c-1) z)

def J (s X Y : Finset (Fin n)) (i j : Bool) :=
  s.filter fun a => decide (a ∈ X) = i ∧ decide (a ∈ Y) = j

def E (k : ℕ) (s X Y : Finset (Fin n)) : ℤ :=
  H k (J s X Y true true).card (J s X Y true false).card
    (J s X Y false true).card (J s X Y false false).card

def φ (p : Fin n × Fin n) (X : Finset (Fin n)) : ℤ :=
  (if p.1 ∈ X then 1 else 0) - (if p.2 ∈ X then 1 else 0)

variable {s X Y : Finset (Fin n)} {a b : Fin n} {i j : Bool}

lemma rem (ha : a ∈ J s X Y i j) (hb : b ∈ J s X Y (!i) (!j)) (u v : Bool) :
    (J ((s.erase a).erase b) X Y u v).card =
    (J s X Y u v).card - if (i = u ∧ j = v) ∨ ((!i) = u ∧ (!j) = v) then 1 else 0 := by
  obtain ⟨ha₁, ha₂, ha₃⟩ := mem_filter.mp ha
  obtain ⟨hb₁, hb₂, hb₃⟩ := mem_filter.mp hb
  have ma : a ∈ J s X Y u v ↔ i = u ∧ j = v := by
    rw [J, mem_filter, ha₂, ha₃, and_iff_right ha₁]
  have mb : b ∈ J s X Y u v ↔ (!i) = u ∧ (!j) = v := by
    rw [J, mem_filter, hb₂, hb₃, and_iff_right hb₁]
  have ef : J ((s.erase a).erase b) X Y u v = ((J s X Y u v).erase a).erase b := by
    ext; simp [J]; tauto
  rw [ef]
  by_cases h : i = u ∧ j = v
  · have h' : b ∉ J s X Y u v := by simp [mb,h.1]
    rw [erase_eq_of_notMem (fun hb => h' (mem_of_mem_erase hb)),
      card_erase_of_mem (ma.mpr h), ite_eq_left (Or.inl h)]
  · rw [erase_eq_of_notMem (mt ma.mp h)]
    by_cases h' : (!i) = u ∧ (!j) = v
    · rw [card_erase_of_mem (mb.mpr h'), ite_eq_left (Or.inr h')]
    · rw [erase_eq_of_notMem (mt mb.mp h'), ite_eq_right (not_or.mpr ⟨h,h'⟩), Nat.sub_zero]

def part (_s X Y : Finset (Fin n)) (i j : Bool) (p : Fin n × Fin n) :=
  (decide (p.1 ∈ X) = i ∧ decide (p.1 ∈ Y) = j) ∧
  (decide (p.2 ∈ X) = (!i) ∧ decide (p.2 ∈ Y) = (!j))

instance (s X Y : Finset (Fin n)) (i j : Bool) (p : Fin n × Fin n) :
    Decidable (part s X Y i j p) := by unfold part; infer_instance

def r (s X Y : Finset (Fin n)) (i j u v : Bool) : ℕ :=
  (J s X Y u v).card - if (i = u ∧ j = v) ∨ ((!i) = u ∧ (!j) = v) then 1 else 0

lemma part_eq (k : ℕ) (s X Y : Finset (Fin n)) (i j : Bool) :
    (∑ p ∈ s ×ˢ s, if part s X Y i j p then E k ((s.erase p.1).erase p.2) X Y else 0) =
    (J s X Y i j).card * (J s X Y (!i) (!j)).card *
      H k (r s X Y i j true true) (r s X Y i j true false)
          (r s X Y i j false true) (r s X Y i j false false) := by
  have e : (s ×ˢ s).filter (part s X Y i j) = J s X Y i j ×ˢ J s X Y (!i) (!j) := by
    ext; simp [part,J]; tauto
  rw [← sum_filter, e]
  rw [← Nat.cast_mul, ← card_product, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro p hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  simp only [E,rem ha hb,r]

lemma step (k : ℕ) (s X Y : Finset (Fin n)) :
    E (k+1) s X Y = ∑ p ∈ s ×ˢ s, φ p X * φ p Y * E k ((s.erase p.1).erase p.2) X Y := by
  have ex (p : Fin n × Fin n) (v : ℤ) : φ p X * φ p Y * v =
    (if part s X Y true true p then v else 0) + (if part s X Y false false p then v else 0) -
    ((if part s X Y true false p then v else 0) + (if part s X Y false true p then v else 0)) := by
    by_cases h : p.1 ∈ X <;> by_cases h' : p.2 ∈ X <;>
      by_cases g : p.1 ∈ Y <;> by_cases g' : p.2 ∈ Y <;> simp [φ,part,h,h',g,g']
  simp only [ex,sum_sub_distrib,sum_add_distrib,part_eq]
  simp [E,r,H]
  ring

lemma pos (k : ℕ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℤ) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, f X * f Y * E k s X Y := by
  induction k generalizing s f with
  | zero =>
    simp only [E,H,mul_one,← mul_sum,← sum_mul]; exact mul_self_nonneg _
  | succ k ih =>
    have h := sum_nonneg (s:=s ×ˢ s) (fun p _ =>
      ih ((s.erase p.1).erase p.2) (fun X => f X * φ p X))
    rw [sum_comm] at h
    refine h.trans (le_of_eq ?_)
    refine sum_congr rfl fun X _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    rw [step,mul_sum]
    exact sum_congr rfl fun p _ => by ring
end MomentCuts


/- Double counts on column subsets, and their integer rounding. -/
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y : Finset (Fin n)}

def bin : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, r+1 => (n+1) * bin n r / (r+1)

lemma bin_eq (n r : ℕ) : bin n r = Nat.choose n r := by
  induction r generalizing n with
  | zero => simp [bin]
  | succ r ih =>
    cases n with
    | zero => simp [bin]
    | succ n =>
      rw [bin,ih]
      exact (Nat.eq_div_of_mul_eq_left (Nat.succ_ne_zero _) (Nat.add_one_mul_choose_eq n r).symm).symm

def D (X Y : Finset (Fin n)) := (X \ Y).card

lemma Dinter (hx : X.card = w) : w - D X Y = (X ∩ Y).card := by
  have := card_sdiff_add_card_inter X Y
  unfold D; omega

lemma flip (hx : X.card = w) (hy : Y.card = w) : D X Y = D Y X := by
  have := card_sdiff_add_card_inter X Y
  have e := card_sdiff_add_card_inter Y X
  rw [inter_comm] at e
  unfold D; omega

lemma Dun (hx : X.card = w) (hy : Y.card = w) : (X ∪ Y).card = w + D X Y := by
  have := card_sdiff_add_card_inter X Y
  have e := card_union_add_card_inter X Y
  unfold D; omega

lemma Dbound (hC : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) (hne : X ≠ Y) :
    d ≤ 2 * D X Y ∧ D X Y ≤ w := by
  have hu := hC.2 X hx Y hy hne
  rw [card_union_of_disjoint (by rw [disjoint_left]; simp; tauto)] at hu
  change d ≤ D X Y + D Y X at hu
  rw [← flip (hC.1 X hx) (hC.1 Y hy)] at hu
  have := card_sdiff_add_card_inter X Y
  have := hC.1 X hx
  unfold D at *; omega

def h (n w k i : ℕ) := H k (w-i) i i (n-w-i)

lemma h_eq (k : ℕ) (hx : X.card = w) (hy : Y.card = w) :
    h n w k (D X Y) = E k univ X Y := by
  have a : J univ X Y true true = X ∩ Y := by ext; simp [J]
  have b : J univ X Y true false = X \ Y := by ext; simp [J]
  have c : J univ X Y false true = Y \ X := by ext; simp [J,and_comm]
  have z : J univ X Y false false = univ \ (X ∪ Y) := by ext; simp [J]
  rw [h,E,a,b,c,z,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    Dun hx hy,← Nat.sub_sub, Dinter hx]
  change H _ _ (D X Y) (D X Y) _ = H _ _ (D X Y) (D Y X) _
  rw [flip hx hy]

def ind (S X : Finset (Fin n)) : ℤ := if S ⊆ X then 1 else 0

def subs (n r : ℕ) := (univ : Finset (Fin n)).powersetCard r

lemma count_ind (X : Finset (Fin n)) (r : ℕ) :
    ∑ S ∈ subs n r, ind S X = ↑(bin X.card r) := by
  have ef : (subs n r).filter (· ⊆ X) = X.powersetCard r := by
    ext; simp [subs,and_comm]
  simp only [ind,sum_boole,ef,card_powersetCard,bin_eq]

lemma int_sq (q v : ℤ) : (2*q+1)*v - q*(q+1) ≤ v*v := by
  have : 0 ≤ (v-q)*(v-q-1) := by
    by_cases h : v ≤ q
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

def L (n w m r : ℕ) (q : ℤ) :=
  (2*q+1)*m*bin w r - q*(q+1)*bin n r

lemma cut (hC : IsCode n d w C) (r : ℕ) (q : ℤ) :
    L n w C.card r q ≤ ∑ X ∈ C, ∑ Y ∈ C, (bin (w - D X Y) r : ℤ) := by
  have p := sum_le_sum (s := subs n r) (fun S _ => int_sq q (∑ X ∈ C, ind S X))
  rw [sum_sub_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at p
  have e : ∑ X ∈ C, ∑ S ∈ subs n r, ind S X = C.card * (bin w r : ℤ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun X hx => by rw [count_ind,hC.1 X hx]
  rw [e,show (subs n r).card = bin n r by simp [subs,bin_eq]] at p
  refine le_trans (le_of_eq (by unfold L; ring)) (p.trans (le_of_eq ?_))
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y hy => ?_
  rw [Dinter (hC.1 X hx),← count_ind]
  refine sum_congr rfl fun S _ => ?_
  by_cases a : S ⊆ X <;> by_cases b : S ⊆ Y <;> simp [ind,subset_inter_iff,a,b]

end MomentCuts


/- Counts on pairs of disjoint column subsets, including signed combinations. -/
namespace MomentCuts
open CWBounds Finset
variable {n d w s t : ℕ} {C : Finset (Finset (Fin n))} {X Y : Finset (Fin n)}

abbrev Duo (n : ℕ) := Finset (Fin n) × Finset (Fin n)

def marks (n s t : ℕ) := ((subs n s) ×ˢ (subs n t)).filter fun p => Disjoint p.1 p.2

lemma card_marks (n s t : ℕ) : (marks n s t).card = bin n s * bin (n-s) t := by
  have B {α : Type} (U : Finset α) (P : α → Prop) [DecidablePred P] : (U.filter P).card = ∑ p ∈ U, if P p then (1 : ℕ) else 0 := by simp
  rw [marks,B,sum_product]
  have c : ∑ S ∈ subs n s, bin (n-s) t = bin n s * bin (n-s) t := by
    rw [sum_const,smul_eq_mul]; simp [subs,bin_eq]
  refine Eq.trans ?_ c
  refine sum_congr rfl fun S hs => ?_
  have h : (subs n t).filter (Disjoint S) = (univ \ S).powersetCard t := by
    ext T; simp [subs,subset_iff,disjoint_left]; tauto
  change (∑ T ∈ subs n t, if Disjoint S T then (1 : ℕ) else 0) = _
  rw [← B,h,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,(mem_powersetCard.mp hs).2,bin_eq]

def g (A B : Finset (Fin n)) (p : Duo n) := ind p.1 A * ind p.2 B

lemma gsum {A B : Finset (Fin n)} (h : Disjoint A B) :
    ∑ p ∈ marks n s t, g A B p = (bin A.card s : ℤ) * bin B.card t := by
  rw [marks,sum_filter]
  refine Eq.trans (b:=∑ p ∈ (subs n s) ×ˢ (subs n t), g A B p) ?_ ?_
  · refine sum_congr rfl fun p _ => ?_
    split
    · rfl
    · rename_i h'
      by_cases a : p.1 ⊆ A
      · have b : ¬ p.2 ⊆ B := fun b => h' (h.mono a b)
        simp [g,ind,b]
      simp [g,ind,a]
  rw [sum_product,← count_ind,← count_ind,sum_mul_sum]
  rfl

lemma prod (A B U V : Finset (Fin n)) (p : Duo n) :
    g A B p * g U V p = g (A ∩ U) (B ∩ V) p := by
  have e (Z W T : Finset (Fin n)) : ind T Z * ind T W = ind T (Z ∩ W) := by
    by_cases a : T ⊆ Z <;> by_cases b : T ⊆ W <;> simp [ind,subset_inter_iff,a,b]
  unfold g
  rw [mul_mul_mul_comm,e,e]

structure Mix where
  s : ℕ
  t : ℕ
  a : ℤ
  b : ℤ
  q : ℤ

def test (z : Mix) (X : Finset (Fin n)) (p : Duo n) :=
  z.a * g X (univ \ X) p + z.b * g (univ \ X) X p

def f1 (z : Mix) (n w : ℕ) :=
  z.a * (bin w z.s * (bin (n-w) z.t : ℤ)) + z.b * (bin (n-w) z.s * (bin w z.t : ℤ))

def f2 (z : Mix) (n w i : ℕ) :=
  z.a^2 * (bin (w-i) z.s * (bin (n-w-i) z.t : ℤ)) +
  z.b^2 * (bin (n-w-i) z.s * (bin (w-i) z.t : ℤ)) +
  2*z.a*z.b * (bin i z.s * (bin i z.t : ℤ))

def fl (z : Mix) (n w m : ℕ) :=
  (2*z.q+1)*m*f1 z n w - z.q*(z.q+1)*bin n z.s*bin (n-z.s) z.t

lemma countOne (z : Mix) (hx : X.card = w) :
    ∑ p ∈ marks n z.s z.t, test z X p = f1 z n w := by
  have h : Disjoint X (univ \ X) := disjoint_left.mpr (by simp)
  simp only [test,sum_add_distrib,← mul_sum,gsum h,gsum h.symm,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hx,f1]

lemma countTwo (z : Mix) (hx : X.card = w) (hy : Y.card = w) :
    ∑ p ∈ marks n z.s z.t, test z X p * test z Y p = f2 z n w (D X Y) := by
  have x : Disjoint X (univ \ X) := disjoint_left.mpr (by simp)
  have a : X ∩ (univ \ Y) = X \ Y := by ext; simp
  have b : (univ \ X) ∩ Y = Y \ X := by ext; simp [and_comm]
  have c : (univ \ X) ∩ (univ \ Y) = univ \ (X ∪ Y) := by ext; simp
  have u (U V : Finset (Fin n)) : Disjoint (X ∩ U) ((univ \ X) ∩ V) :=
    x.mono inter_subset_left inter_subset_left
  have v (U V : Finset (Fin n)) : Disjoint ((univ \ X) ∩ U) (X ∩ V) :=
    x.symm.mono inter_subset_left inter_subset_left
  have e (p : Duo n) : test z X p * test z Y p =
      z.a^2 * (g X (univ \ X) p * g Y (univ \ Y) p) +
      z.b^2 * (g (univ \ X) X p * g (univ \ Y) Y p) +
      z.a*z.b * (g X (univ \ X) p * g (univ \ Y) Y p) +
      z.a*z.b * (g (univ \ X) X p * g Y (univ \ Y) p) := by unfold test; ring
  simp only [e,prod,sum_add_distrib,← mul_sum,gsum (u _ _),gsum (v _ _)]
  rw [a,b,c,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,Dun hx hy,
    ← Nat.sub_sub,← Dinter hx, show (Y \ X).card = D X Y from flip hy hx]
  unfold f2 D; ring

end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y : Finset (Fin n)}

lemma split_sum (A B : Finset (Fin n)) (dis : Disjoint A B) (t : ℕ)
    (F : Finset (Fin n) → ℤ) :
    ∑ S ∈ (A ∪ B).powersetCard t, F S =
    ∑ j ∈ range (t+1), ∑ U ∈ A.powersetCard j, ∑ V ∈ B.powersetCard (t-j), F (U ∪ V) := by
  have split (S : Finset (Fin n)) (h : S ⊆ A ∪ B) : (S ∩ A) ∪ (S ∩ B) = S := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨by tauto, fun hx => (mem_union.mp (h hx)).elim (fun l => .inl ⟨hx,l⟩) (fun r => .inr ⟨hx,r⟩)⟩
  simp_rw [← sum_product']
  rw [sum_sigma']
  refine sum_bij' (fun S _ => ⟨(S ∩ A).card, S ∩ A, S ∩ B⟩)
    (fun p _ => p.2.1 ∪ p.2.2) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    obtain ⟨h,rfl⟩ := mem_powersetCard.mp hs
    have hd : Disjoint (S ∩ A) (S ∩ B) := dis.mono inter_subset_right inter_subset_right
    have hc := card_union_of_disjoint hd
    rw [split S h] at hc
    simp only [mem_sigma,mem_range,mem_product,mem_powersetCard]
    exact ⟨by omega,⟨inter_subset_right,trivial⟩,⟨inter_subset_right,by omega⟩⟩
  · rintro ⟨j,U,V⟩ hp
    simp only [mem_sigma,mem_range,mem_product,mem_powersetCard] at hp
    obtain ⟨hj,⟨hu,hcu⟩,hv,hcv⟩ := hp
    exact mem_powersetCard.mpr ⟨union_subset_union hu hv,by rw [card_union_of_disjoint (dis.mono hu hv),hcu,hcv];omega⟩
  · intro S hs
    exact split S (mem_powersetCard.mp hs).1
  · rintro ⟨j,U,V⟩ hp
    simp only [mem_sigma,mem_range,mem_product,mem_powersetCard] at hp
    obtain ⟨hj,⟨hu,hcu⟩,hv,hcv⟩ := hp
    have e : (U ∪ V) ∩ A = U := by
      rw [union_inter_distrib_right,inter_eq_left.mpr hu,disjoint_iff_inter_eq_empty.mp (dis.symm.mono_left hv),union_empty]
    have e' : (U ∪ V) ∩ B = V := by
      rw [union_inter_distrib_right,inter_eq_left.mpr hv,disjoint_iff_inter_eq_empty.mp (dis.mono_left hu),empty_union]
    simp only [e,e',hcu]
  · intro S hs
    rw [split S (mem_powersetCard.mp hs).1]

def sigma (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | k+1 => sigma f k + f (k+1)

lemma sigma_eq (t : ℕ) (f : ℕ → ℤ) : sigma f t = ∑ j ∈ range (t+1), f j := by
  induction t with
  | zero => simp [sigma]
  | succ t ih => rw [sigma,ih,sum_range_succ _ (t+1)]

def oneSum (a b t : ℕ) (f : ℕ → ℤ) :=
  sigma (fun j => bin a j * bin b (t-j) * f j) t

lemma oneSum_eq (A X : Finset (Fin n)) (t : ℕ) (f : ℕ → ℤ) :
    ∑ S ∈ A.powersetCard t, f (S ∩ X).card =
    oneSum (A ∩ X).card (A \ X).card t f := by
  have e : A ∩ X ∪ (A \ X) = A := by ext; simp
  have d : Disjoint (A ∩ X) (A \ X) := by rw [disjoint_left]; simp; tauto
  have h := split_sum _ _ d t (fun S => f (S ∩ X).card)
  rw [e] at h
  rw [h,oneSum,sigma_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [bin_eq,bin_eq,← card_powersetCard,← card_powersetCard,← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const,sum_product]
  refine sum_congr rfl fun U hu => sum_congr rfl fun V hv => ?_
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  have v := (mem_powersetCard.mp hv).1
  have hd : Disjoint V X := by
    exact Disjoint.mono_left v (by rw [disjoint_left];simp)
  rw [union_inter_distrib_right,inter_eq_left.mpr (u.trans inter_subset_right),
    disjoint_iff_inter_eq_empty.mp hd,union_empty,cu]

structure Sym where
  t : ℕ
  f : ℕ → ℤ
  q : ℤ

def g1 (s : Sym) (n w : ℕ) := oneSum w (n-w) s.t s.f

def g2 (s : Sym) (n w i : ℕ) :=
  sigma (fun j => oneSum (w-i) i j (fun a =>
    oneSum i (n-w-i) (s.t-j) (fun b => s.f j * s.f (a+b)))) s.t

def gl (s : Sym) (n w m : ℕ) :=
  (2*s.q+1)*m*g1 s n w - s.q*(s.q+1)*bin n s.t

lemma g1_eq (s : Sym) (hx : X.card = w) :
    ∑ S ∈ subs n s.t, s.f (S ∩ X).card = g1 s n w := by
  rw [subs,oneSum_eq,univ_inter,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hx,g1]

lemma g2_eq (s : Sym) (hx : X.card = w) (hy : Y.card = w) :
    ∑ S ∈ subs n s.t, s.f (S ∩ X).card * s.f (S ∩ Y).card = g2 s n w (D X Y) := by
  have d : Disjoint X (univ \ X) := disjoint_left.mpr (by simp)
  have h := split_sum _ _ d s.t (fun S => s.f (S ∩ X).card * s.f (S ∩ Y).card)
  have e : X ∪ (univ \ X) = univ := by ext;simp
  rw [e] at h
  rw [subs,h,g2,sigma_eq]
  have h1 : ((univ \ X) ∩ Y).card = D X Y := by
    rw [show (univ \ X) ∩ Y = Y \ X by ext; simp [and_comm],flip hx hy]; rfl
  have h2 : ((univ \ X) \ Y).card = n-w-D X Y := by
    rw [show (univ \ X) \ Y = univ \ (X ∪ Y) by ext; simp,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,Dun hx hy,← Nat.sub_sub]
  refine sum_congr rfl fun j _ => ?_
  have h3 := oneSum_eq X Y j (fun a =>
    oneSum (D X Y) (n-w-D X Y) (s.t-j) (fun b => s.f j * s.f (a+b)))
  rw [← Dinter hx] at h3
  refine Eq.trans ?_ h3
  refine sum_congr rfl fun U hu => ?_
  have h4 := oneSum_eq (univ \ X) Y (s.t-j) (fun b => s.f j * s.f ((U ∩ Y).card+b))
  rw [h1,h2] at h4
  refine Eq.trans ?_ h4
  refine sum_congr rfl fun V hv => ?_
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  have v := (mem_powersetCard.mp hv).1
  rw [union_inter_distrib_right,inter_eq_left.mpr u,
    disjoint_iff_inter_eq_empty.mp (d.symm.mono_left v),union_empty,cu,
    union_inter_distrib_right,card_union_of_disjoint
      ((d.mono u v).mono inter_subset_left inter_subset_left)]

lemma sym_cut (hC : IsCode n d w C) (s : Sym) :
    gl s n w C.card ≤ ∑ X ∈ C, ∑ Y ∈ C, g2 s n w (D X Y) := by
  have p := sum_le_sum (s := subs n s.t) (fun S _ => int_sq s.q (∑ X ∈ C, s.f (S ∩ X).card))
  rw [sum_sub_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at p
  have e : ∑ X ∈ C, ∑ S ∈ subs n s.t, s.f (S ∩ X).card = C.card * g1 s n w := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun X hx => g1_eq s (hC.1 X hx)
  rw [e,show (subs n s.t).card = bin n s.t by simp [subs,bin_eq]] at p
  refine le_trans (le_of_eq (by unfold gl; ring)) (p.trans (le_of_eq ?_))
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun Y hy => g2_eq s (hC.1 X hx) (hC.1 Y hy)
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))}

lemma mixed (hC : IsCode n d w C) (z : Mix) :
    fl z n w C.card ≤ ∑ X ∈ C, ∑ Y ∈ C, f2 z n w (D X Y) := by
  have p := sum_le_sum (s := marks n z.s z.t) (fun S _ => int_sq z.q (∑ X ∈ C, test z X S))
  rw [sum_sub_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at p
  have e : ∑ X ∈ C, ∑ S ∈ marks n z.s z.t, test z X S = C.card * f1 z n w := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun X hx => countOne z (hC.1 X hx)
  rw [e,card_marks,Nat.cast_mul] at p
  refine le_trans (le_of_eq (by unfold fl; ring)) (p.trans (le_of_eq ?_))
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun Y hy => countTwo z (hC.1 X hx) (hC.1 Y hy)

end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

lemma pp (k j : ℕ) (s r : Finset (Fin n)) (f : Finset (Fin n) → ℤ) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, f X * f Y * E k s X Y * E j r X Y := by
  induction k generalizing s f with
  | zero => simp only [show ∀ X Y, E 0 s X Y = 1 from fun _ _ => rfl,mul_one]; exact pos j r f
  | succ k ih =>
    have h := sum_nonneg (s:=s ×ˢ s) (fun p _ =>
      ih ((s.erase p.1).erase p.2) (fun X => f X * φ p X))
    rw [sum_comm] at h
    refine h.trans (le_of_eq ?_)
    refine sum_congr rfl fun X _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    rw [step,mul_sum,sum_mul]
    exact sum_congr rfl fun p _ => by ring

def I (X Y : Finset (Fin n)) := (X ∩ Y).card

def mult (x : ℕ) (y : ℤ) := if x = 0 then (0 : ℤ) else (x:ℤ) * y

lemma mult_eq (a b : ℕ) (y : ℤ) : mult (a*b) y = (a:ℤ)*b*y := by
  unfold mult; split
  · rename_i h; rw [← Nat.cast_mul,h]; simp
  · rw [Nat.cast_mul]

def Hf : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, z => 2 * (mult (a*z) (Hf k (a-1) b c (z-1)) - mult (b*c) (Hf k a (b-1) (c-1) z))

lemma Hf_eq (k a b c z : ℕ) : Hf k a b c z = H k a b c z := by
  induction k generalizing a b c z with
  | zero => rfl
  | succ k ih => rw [Hf,H,mult_eq,mult_eq,ih,ih]

def evalH (m k a b t : ℕ) := Hf k t (a-t) (b-t) (m+t-a-b)

lemma compute (s X Y : Finset (Fin n)) (k : ℕ) :
    E k s X Y = evalH s.card k (I s X) (I s Y) (I s (X ∩ Y)) ∧
    I s (X ∩ Y) ≤ I s X ∧ I s (X ∩ Y) ≤ I s Y ∧
    I s X + I s Y ≤ s.card + I s (X ∩ Y) := by
  have e : s ∩ (X ∩ Y) = (s ∩ X) ∩ (s ∩ Y) := by ext; simp; tauto
  have a : J s X Y true true = s ∩ (X ∩ Y) := by ext; simp [J]
  have b : J s X Y true false = (s ∩ X) \ (s ∩ Y) := by ext; simp [J]; tauto
  have c : J s X Y false true = (s ∩ Y) \ (s ∩ X) := by ext; simp [J]; tauto
  have z : J s X Y false false = s \ ((s ∩ X) ∪ (s ∩ Y)) := by ext; simp [J]; tauto
  have h := card_sdiff_add_card_inter (s ∩ X) (s ∩ Y)
  have g := card_sdiff_add_card_inter (s ∩ Y) (s ∩ X)
  rw [inter_comm (s ∩ Y) (s ∩ X)] at g
  have f := card_union_add_card_inter (s ∩ X) (s ∩ Y)
  have u : (s ∩ X) ∪ (s ∩ Y) ⊆ s := union_subset inter_subset_left inter_subset_left
  have := card_le_card u
  simp only [E,evalH,Hf_eq,I,a,b,c,z,e,card_sdiff_of_subset u]
  refine ⟨?_, by omega, by omega, by omega⟩
  congr 1 <;> omega

lemma diff (s X : Finset (Fin n)) : I (univ \ s) X = X.card - I s X := by
  have a : (univ \ s) ∩ X = X \ s := by ext; simp [and_comm]
  have h := card_sdiff_add_card_inter X s
  rw [inter_comm] at h
  unfold I; rw [a]; omega

def valid (n w a b c t : ℕ) : Prop :=
  t ≤ min a (min b c) ∧ a+b ≤ w+t ∧ b+c ≤ w+t ∧ c+a ≤ w+t ∧ 3*w+t ≤ n+a+b+c

lemma region (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    valid n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) := by
  obtain ⟨_,p,q,r⟩ := compute Z X Y 0
  obtain ⟨_,h,g,f⟩ := compute (univ \ Z) X Y 0
  simp only [diff,card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin,hx,hy,hz] at h g f
  have t : I Z (X ∩ Y) ≤ (X ∩ Y).card := card_le_card inter_subset_right
  have l := card_le_univ Z
  rw [Fintype.card_fin] at l
  unfold valid; change _ ≤ min _ (min _ (X ∩ Y).card) ∧ _
  unfold I at *; omega

lemma evalpp (k j : ℕ) (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    E k Z X Y * E j (univ \ Z) X Y =
      evalH w k (I Z X) (I Z Y) (I Z (X ∩ Y)) *
      evalH (n-w) j (w-I Z X) (w-I Z Y) (I X Y-I Z (X ∩ Y)) := by
  rw [(compute Z X Y k).1, (compute (univ \ Z) X Y j).1,
    card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin,hz,diff,diff,diff,hx,hy]; rfl
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def lp (n w a : ℕ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (k,v)::rs => (v:ℤ)*Hf k (w-(w-a)) (w-a) (w-a) (n-w-(w-a)) + lp n w a rs

lemma dist (hx : X.card = w) : w-I X Y = D X Y := by
  have := card_sdiff_add_card_inter X Y
  unfold D I; omega

lemma lp_nn (hc : IsCode n d w C) (rs : List (ℕ × ℕ)) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, lp n w (I X Y) rs := by
  induction rs with
  | nil => simp [lp]
  | cons kv rs ih =>
    obtain ⟨k,v⟩ := kv
    simp only [lp,sum_add_distrib,← mul_sum]
    refine add_nonneg (mul_nonneg (Int.natCast_nonneg v) ?_) ih
    refine le_trans (pos k univ (C:=C) (fun _ => 1)) (le_of_eq ?_)
    exact sum_congr rfl fun X hx => sum_congr rfl fun Y hy => by
      rw [Hf_eq,← h.eq_def,dist (hc.1 X hx),h_eq k (hc.1 X hx) (hc.1 Y hy),one_mul,one_mul]

def ll (n w m : ℕ) : List (ℕ × Mix) → ℤ
  | [] => 0
  | (v,z)::rs => v*fl z n w m + ll n w m rs

def mm (n w i : ℕ) : List (ℕ × Mix) → ℤ
  | [] => 0
  | (v,z)::rs => v*f2 z n w i + mm n w i rs

lemma mm_nn (hc : IsCode n d w C) (rs : List (ℕ × Mix)) :
    ll n w C.card rs ≤ ∑ X ∈ C, ∑ Y ∈ C, mm n w (w-I X Y) rs := by
  induction rs with
  | nil => simp [mm,ll]
  | cons vz rs ih =>
    obtain ⟨v,z⟩ := vz
    simp only [mm,ll,sum_add_distrib,← mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg v)) ih
    refine le_trans (mixed hc z) (le_of_eq ?_)
    exact sum_congr rfl fun X hx => sum_congr rfl fun Y _ => by rw [dist (hc.1 X hx)]

def gls (n w m : ℕ) : List (ℕ × Sym) → ℤ
  | [] => 0
  | (v,z)::rs => v*gl z n w m + gls n w m rs

def gm (n w i : ℕ) : List (ℕ × Sym) → ℤ
  | [] => 0
  | (v,z)::rs => v*g2 z n w i + gm n w i rs

lemma gm_nn (hc : IsCode n d w C) (rs : List (ℕ × Sym)) :
    gls n w C.card rs ≤ ∑ X ∈ C, ∑ Y ∈ C, gm n w (w-I X Y) rs := by
  induction rs with
  | nil => simp [gm,gls]
  | cons vz rs ih =>
    obtain ⟨v,z⟩ := vz
    simp only [gm,gls,sum_add_distrib,← mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg v)) ih
    refine le_trans (sym_cut hc z) (le_of_eq ?_)
    exact sum_congr rfl fun X hx => sum_congr rfl fun Y _ => by rw [dist (hc.1 X hx)]

structure Pair where
  K : ℤ
  slack : ℤ
  ms : List (ℕ × Mix)
  rs : List (ℕ × ℕ)
  ss : List (ℕ × Sym)

def cost (n w m : ℕ) (p : Pair) :=
  p.K*m + ll n w m p.ms + gls n w m p.ss - p.slack*m*m - 1

def val (n w m : ℕ) (p : Pair) (a : ℕ) : ℤ :=
  p.K + m*mm n w (w-a) p.ms + m*gm n w (w-a) p.ss + lp n w a p.rs -
    if a = w then cost n w m p else 0

lemma diag (hx : X.card = w) (hy : Y.card = w) : I X Y = w ↔ X = Y := by
  constructor
  · intro e
    have h : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by change _ ≤ I X Y; omega)
    have g : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by change _ ≤ I X Y; omega)
    exact h.symm.trans g
  · rintro rfl; simp [I,hx]

lemma pair_pos (hc : IsCode n d w C) (hne : 0 < C.card) (p : Pair) :
    p.slack*C.card*C.card*C.card < ∑ X ∈ C, ∑ Y ∈ C, val n w C.card p (I X Y) := by
  have e (X) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then cost n w C.card p else 0) = cost n w C.card p := by
    calc
      _ = ∑ Y ∈ C, (if X = Y then cost n w C.card p else 0) :=
        sum_congr rfl fun Y hy => by simp only [diag (hc.1 X hx) (hc.1 Y hy)]
      _ = _ := by simp [hx]
  have f := mm_nn hc p.ms
  simp only [val,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [sum_congr rfl e]
  simp only [sum_const,nsmul_eq_mul,cost]
  have h : (0:ℤ) < C.card := by omega
  linarith only [h, mul_le_mul_of_nonneg_left f (show (0:ℤ) ≤ C.card by positivity),mul_le_mul_of_nonneg_left (gm_nn hc p.ss) (show (0:ℤ) ≤ C.card by positivity),lp_nn hc p.rs]
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

abbrev Vec := List ℤ
def atV : Vec → ℕ → ℤ
  | [], _ => 0
  | v::_,0 => v
  | _::vs,k+1 => atV vs k

def gram (a b : ℕ) : List Vec → ℤ
  | [] => 0
  | v::vs => atV v a * atV v b + gram a b vs

abbrev Blocks := List (ℕ × ℕ × List Vec)

def term (x y z : ℤ) := if x = 0 then (0:ℤ) else x*y*z
lemma term_eq (x y z : ℤ) : term x y z = x*y*z := by
  unfold term; split
  · rename_i h; simp [h]
  · rfl

def tri (n w a b c t : ℕ) : Blocks → ℤ
  | [] => 0
  | (k,j,vs)::bs => term (gram a b vs) (evalH w k a b t) (evalH (n-w) j (w-a) (w-b) (c-t)) +
                    tri n w a b c t bs

lemma Hflip (k a b c z : ℕ) : H k a b c z = H k a c b z := by
  induction k generalizing a b c z with
  | zero => rfl
  | succ k ih => rw [H,H,ih (a-1) b c,ih a (b-1) (c-1)]; ring

lemma tri_sw (n w a b c t : ℕ) (B : Blocks) : tri n w a b c t B = tri n w b a c t B := by
  have eg (vs : List Vec) : gram a b vs = gram b a vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => rw [gram,gram,ih,mul_comm]
  have ef (m k a b u : ℕ) : evalH m k a b u = evalH m k b a u := by
    unfold evalH; rw [Hf_eq,Hf_eq,Hflip,show m+u-a-b=m+u-b-a by omega]
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨k,j,vs⟩ := z
    rw [tri,tri,ih,eg,ef w,ef (n-w) j (w-a) (w-b)]

lemma gram_nn (hc : IsCode n d w C) (hz : Z ∈ C) (k j : ℕ) (vs : List Vec) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, gram (I Z X) (I Z Y) vs *
      evalH w k (I Z X) (I Z Y) (I Z (X ∩ Y)) *
      evalH (n-w) j (w-I Z X) (w-I Z Y) (I X Y-I Z (X ∩ Y)) := by
  induction vs with
  | nil => simp [gram]
  | cons v vs ih =>
    simp only [gram,add_mul,sum_add_distrib]
    refine add_nonneg (le_trans (pp k j Z (univ \ Z) (C:=C) (fun X => atV v (I Z X))) (le_of_eq ?_)) ih
    refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
    rw [mul_assoc _ (E ..), evalpp k j (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy),← mul_assoc]

lemma tri_nn (hc : IsCode n d w C) (hz : Z ∈ C) (B : Blocks) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, tri n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) B := by
  induction B with
  | nil => simp [tri]
  | cons z B ih =>
    obtain ⟨k,j,vs⟩ := z
    simp only [tri,term_eq,sum_add_distrib]
    exact add_nonneg (gram_nn hc hz k j vs) ih

end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

structure Loc where
  s : ℕ
  r : ℕ
  q : ℤ
  e : Vec
  g : Vec
  comp : Bool

def picks (l : Loc) (Z : Finset (Fin n)) :=
  Z.powersetCard l.s ×ˢ (univ \ Z).powersetCard l.r

def hit (P : Finset (Fin n) × Finset (Fin n)) (X : Finset (Fin n)) :=
  ind P.1 X * ind P.2 X

lemma hit_mul (P : Finset (Fin n) × Finset (Fin n)) (X Y : Finset (Fin n)) :
    hit P X * hit P Y = hit P (X ∩ Y) := by
  simp only [hit,ind,subset_inter_iff]
  split_ifs <;> simp_all

lemma hits (l : Loc) (Z X : Finset (Fin n)) :
    ∑ P ∈ picks l Z, hit P X = (bin (I Z X) l.s : ℤ)*bin (X.card-I Z X) l.r := by
  have E (A : Finset (Fin n)) (r : ℕ) :
      ∑ S ∈ A.powersetCard r, ind S X = ↑(bin (I A X) r) := by
    have ef : (A.powersetCard r).filter (· ⊆ X) = (A ∩ X).powersetCard r := by
      ext; simp [subset_inter_iff,and_left_comm,and_comm]
    simp only [ind,sum_boole,ef,card_powersetCard,bin_eq,I]
  rw [picks,sum_product,← diff Z X,← E,← E,sum_mul_sum]
  rfl

def W (l : Loc) (X : Finset (Fin n)) := if l.comp then univ \ X else X

def pw (l : Loc) (n w : ℕ) := if l.comp then n-w else w
def pa (l : Loc) (w a : ℕ) := if l.comp then w-a else a
def pc (l : Loc) (n w c : ℕ) := if l.comp then n+c-2*w else c
def pt (l : Loc) (w a b t : ℕ) := if l.comp then w+t-(a+b) else t

lemma eva (l : Loc) (hz : Z.card = w) (hx : X.card = w) :
    I Z (W l X) = pa l w (I Z X) ∧ (W l X).card = pw l n w := by
  have aux : I Z (univ \ X) = Z.card - I Z X := by
    rw [show I Z (univ \ X) = I (univ \ X) Z from congrArg card (inter_comm ..), diff]
    exact congrArg (Z.card - ·) (congrArg card (inter_comm ..))
  unfold pa pw W
  split <;> simp [card_sdiff_of_subset (subset_univ _),hx,aux,hz]

lemma evb (l : Loc) (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    I Z (W l X ∩ W l Y) = pt l w (I Z X) (I Z Y) (I Z (X ∩ Y)) ∧
    (W l X ∩ W l Y).card = pc l n w (I X Y) := by
  have e (R : Finset (Fin n)) : R ∩ ((univ \ X) ∩ (univ \ Y)) =
      R \ ((R ∩ X) ∪ (R ∩ Y)) := by ext; simp; tauto
  have p (R : Finset (Fin n)) : (R ∩ ((univ \ X) ∩ (univ \ Y))).card =
      R.card + (R ∩ (X ∩ Y)).card - ((R ∩ X).card + (R ∩ Y).card) := by
    have h := card_union_add_card_inter (R ∩ X) (R ∩ Y)
    rw [show (R ∩ X) ∩ (R ∩ Y) = R ∩ (X ∩ Y) by ext; simp; tauto] at h
    rw [e,card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left)]
    omega
  have a := p Z
  have b := p univ
  simp only [univ_inter,card_univ,Fintype.card_fin,hx,hy] at b
  unfold W pt pc I
  split
  · rw [hz] at a; rw [a,b]; omega
  · simp

def oneL (l : Loc) (n w a : ℕ) : ℤ :=
  atV l.e a * (bin (pa l w a) l.s : ℤ)*bin (pw l n w-pa l w a) l.r

def numL (l : Loc) (n w : ℕ) := (bin w l.s : ℤ)*bin (n-w) l.r

def inL (l : Loc) (n w a : ℕ) : ℤ := oneL l n w a + atV l.g a * numL l n w

def bothL (l : Loc) (n w a b c t : ℕ) : ℤ :=
  atV l.e a * atV l.e b * (bin (pt l w a b t) l.s : ℤ) *
    bin (pc l n w c-pt l w a b t) l.r +
  oneL l n w a * atV l.g b + oneL l n w b * atV l.g a +
  atV l.g a * atV l.g b * numL l n w

def extraL (l : Loc) (n w a : ℕ) : ℤ :=
  (if a=w then l.q*(l.q+1)*bin w l.s*bin (n-w) l.r else 0) - (2*l.q+1)*inL l n w a

def offL (l : Loc) (n w a b c t : ℕ) :=
  bothL l n w a b c t + if c=w then extraL l n w a else 0

lemma offL_nn (hc : IsCode n d w C) (hz : Z ∈ C) (l : Loc) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, offL l n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) := by
  let h (P : Finset (Fin n) × Finset (Fin n)) (X : Finset (Fin n)) :=
    atV l.e (I Z X)*hit P (W l X) + atV l.g (I Z X)
  have a := sum_le_sum (s:=picks l Z) fun P _ => int_sq l.q (∑ X ∈ C, h P X)
  rw [sum_sub_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at a
  have z : (picks l Z).card = bin w l.s * bin (n-w) l.r := by
    simp [picks,card_sdiff_of_subset (subset_univ Z),hc.1 Z hz,bin_eq]
  have b : ∑ X ∈ C, ∑ P ∈ picks l Z, h P X = ∑ X ∈ C, inL l n w (I Z X) := by
    refine sum_congr rfl fun X hx => ?_
    have ex := eva l (hc.1 Z hz) (hc.1 X hx)
    simp only [h,sum_add_distrib,sum_const,nsmul_eq_mul,z,Nat.cast_mul,← mul_sum,hits,ex.1,ex.2,inL,oneL,numL]
    ring
  rw [b,z,Nat.cast_mul] at a
  simp only [sum_mul_sum] at a
  have c : ∑ P ∈ picks l Z, ∑ X ∈ C, ∑ Y ∈ C, h P X*h P Y =
      ∑ X ∈ C, ∑ Y ∈ C, bothL l n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) := by
    rw [sum_comm]
    refine sum_congr rfl fun X hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Y hy => ?_
    have f (P) : h P X*h P Y =
        atV l.e (I Z X)*atV l.e (I Z Y)*hit P (W l X ∩ W l Y) +
        atV l.e (I Z X)*atV l.g (I Z Y)*hit P (W l X) +
        atV l.e (I Z Y)*atV l.g (I Z X)*hit P (W l Y) +
        atV l.g (I Z X)*atV l.g (I Z Y) := by
      rw [← hit_mul]; unfold h; ring
    have ex := eva l (hc.1 Z hz) (hc.1 X hx)
    have ey := eva l (hc.1 Z hz) (hc.1 Y hy)
    have eb := evb l (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy)
    simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,z,Nat.cast_mul,← mul_sum,hits,ex.1,ex.2,
      ey.1,ey.2,eb.1,eb.2,bothL,oneL,numL]
    ring
  rw [c] at a
  have g (X) (hx : X ∈ C) :
      (∑ Y ∈ C, if I X Y=w then extraL l n w (I Z X) else 0) = extraL l n w (I Z X) := by
    rw [sum_eq_single_of_mem X hx]
    · simp [I,hc.1 X hx]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [offL,sum_add_distrib]
  rw [sum_congr rfl g]
  simp only [extraL,sum_sub_distrib,← mul_sum]
  rw [sum_eq_single_of_mem Z hz (fun X hx ne => ite_eq_right (by rw [diag (hc.1 Z hz) (hc.1 X hx)]; exact Ne.symm ne))]
  simp only [diag (hc.1 Z hz) (hc.1 Z hz),↓reduceIte]
  linarith only [a]
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}
abbrev Ls := List (ℕ × Loc)
def loc (n w a b c t : ℕ) : Ls → ℤ
  | [] => 0
  | (v,l)::ls => v * offL l n w a b c t + loc n w a b c t ls
lemma loc_nn (hc : IsCode n d w C) (hz : Z ∈ C) (ls : Ls) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, loc n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) ls := by
  induction ls with
  | nil => simp [loc]
  | cons kv ls ih =>
    obtain ⟨v,l⟩ := kv
    simp only [loc,sum_add_distrib,← mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg v) (offL_nn hc hz l)) ih
lemma loc_sw (ls : Ls) {a b c t : ℕ} (g : valid n w a b c t) :
    loc n w a b c t ls = loc n w b a c t ls := by
  induction ls with
  | nil => rfl
  | cons kv ls ih =>
    obtain ⟨v,l⟩ := kv
    rw [loc,loc,ih]
    unfold offL bothL
    split
    · have : a=b := by unfold valid at g; omega
      rw [this]
    · unfold pt; rw [Nat.add_comm a b]; ring
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}
structure Cert where
  p : Pair
  blocks : Blocks
  ls : Ls

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  tri n w a b c t s.blocks + loc n w a b c t s.ls + if c=w then val n w m s.p a else 0

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) :
    s.p.slack*C.card*C.card*C.card < ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by
  simp only [Fword,F,sum_add_distrib]
  refine lt_add_of_nonneg_of_lt (add_nonneg (sum_nonneg fun Z hz => tri_nn hc hz s.blocks) (sum_nonneg fun Z hz => loc_nn hc hz s.ls)) ?_
  refine lt_of_lt_of_eq (pair_pos hc hne s.p) ?_
  refine sum_congr rfl fun Z _ => sum_congr rfl fun X hx => ?_
  rw [sum_eq_single_of_mem X hx]
  · simp [I,hc.1 X hx]
  · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w m : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def sym (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  F n w m s a b c t + F n w m s a c b t + F n w m s b c a t

def allowed (w d : ℕ) := w :: List.range (w - d/2 + 1)

lemma mem_allowed (hc : IsCode n d w C) (hx : X ∈ C) (hy : Y ∈ C) : I X Y ∈ allowed w d := by
  by_cases h : X = Y
  · simp [allowed,(diag (hc.1 X hx) (hc.1 Y hy)).mpr h]
  have b := Dbound hc hx hy h
  rw [← dist (hc.1 X hx)] at b
  have le : I X Y ≤ w := (card_le_card inter_subset_left).trans_eq (hc.1 X hx)
  simp [allowed];omega

lemma sym_sorted (s : Cert) (ck : ∀ a ∈ allowed w d, ∀ b ∈ allowed w d, ∀ c ∈ allowed w d,
    a ≤ b → b ≤ c → ∀ t, valid n w a b c t → sym n w m s a b c t ≤ s.p.slack*3)
    {a b c t : ℕ} (ha : a ∈ allowed w d) (hb : b ∈ allowed w d) (hc : c ∈ allowed w d)
    (v : valid n w a b c t) : sym n w m s a b c t ≤ s.p.slack*3 := by
  have sw (i j l : ℕ) (g : valid n w i j l t) :
      F n w m s i j l t = F n w m s j i l t := by
    unfold F; rw [tri_sw,loc_sw _ g]; split
    · have : i = j := by unfold valid at g; omega
      rw [this]
    · rfl
  have ab (i j l : ℕ) (g : valid n w i j l t) :
      sym n w m s i j l t = sym n w m s j i l t := by unfold sym;rw [sw i j l g];ring
  have bc (i j l : ℕ) (g : valid n w i j l t) :
      sym n w m s i j l t = sym n w m s i l j t := by
    unfold sym;rw [sw j l i (by unfold valid at *; omega)];ring
  unfold valid at v
  rcases le_total a b with e|e
  · rcases le_total b c with f|f
    · exact ck a ha b hb c hc e f t v
    rw [bc a b c v]
    rcases le_total a c with u|u
    · exact ck a ha c hc b hb u f t (by unfold valid; omega)
    rw [ab a c b (by unfold valid; omega)]
    exact ck c hc a ha b hb u e t (by unfold valid;omega)
  rw [ab a b c v]
  rcases le_total a c with f|f
  · exact ck b hb a ha c hc e f t (by unfold valid;omega)
  rw [bc b a c (by unfold valid; omega)]
  rcases le_total b c with u|u
  · exact ck b hb c hc a ha u f t (by unfold valid;omega)
  rw [ab b c a (by unfold valid; omega)]
  exact ck c hc b hb a ha u e t (by unfold valid;omega)

lemma reject (s : Cert) (hc : IsCode n d w C) (hne : 0 < C.card)
    (ck : ∀ a ∈ allowed w d, ∀ b ∈ allowed w d, ∀ c ∈ allowed w d,
    a ≤ b → b ≤ c → ∀ t, valid n w a b c t → sym n w C.card s a b c t ≤ s.p.slack*3) : False := by
  have h (Z X Y) (hz : Z ∈ C) (hx : X ∈ C) (hy : Y ∈ C) :
      Fword w C.card s Z X Y + Fword w C.card s X Z Y + Fword w C.card s Y Z X ≤ s.p.slack*3 := by
    have e := sym_sorted s ck (mem_allowed hc hz hx) (mem_allowed hc hz hy) (mem_allowed hc hx hy)
      (region (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy))
    simpa only [Fword,sym,I,inter_assoc,inter_left_comm,inter_comm] using e
  have g := sum_le_sum (s:=C) fun Z hz => sum_le_sum (s:=C) fun X hx =>
    sum_le_sum (s:=C) fun Y hy => h Z X Y hz hx hy
  simp only [sum_add_distrib] at g
  have p := posF hc hne s
  have q : s.p.slack*C.card*C.card*C.card < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : s.p.slack*C.card*C.card*C.card < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  simp only [sum_const,nsmul_eq_mul] at g
  linarith only [p,q,u,g]
end MomentCuts
namespace MomentCuts
open CWBounds Finset

def check (n d w m : ℕ) (s : Cert) : Bool :=
  (allowed w d).all fun a => (allowed w d).all fun b =>
    if a ≤ b then (allowed w d).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ w+t ∧ 3*w+t ≤ n+a+b+c then decide (sym n w m s a b c t ≤ s.p.slack*3)
        else true
      else true
    else true

theorem proof {n d w : ℕ} (u : ℕ) (s : Cert) (ck : check n d w (u+1) s) :
    UpperBound n d w u := by
  intro C₀ h₀
  by_contra! hbad
  obtain ⟨C,sub,hm⟩ := exists_subset_card_eq hbad
  have hc : IsCode n d w C :=
    ⟨fun x hx => h₀.1 x (sub hx),fun x hx y hy => h₀.2 x (sub hx) y (sub hy)⟩
  change C.card = u + 1 at hm
  apply reject s hc (by omega)
  intro a ha b hb c h ab bc t v
  rw [hm]
  unfold valid at v
  unfold check at ck
  have p := List.all_eq_true.mp (List.all_eq_true.mp ck a ha) b hb
  simp only [ab,↓reduceIte] at p
  have q := List.all_eq_true.mp p c h
  simp only [bc,↓reduceIte] at q
  have f := List.all_eq_true.mp q t (List.mem_range.mpr (by omega))
  simp [show b+c ≤ w+t by omega,show 3*w+t ≤ n+a+b+c by omega] at f
  exact f
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def both (w a b t r : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :=
  sigma (fun j => oneSum t (a-t) j (fun x =>
    oneSum (b-t) (w+t-a-b) (r-j) (fun y => f j (x+y) x))) r

lemma both_eq (S X Y : Finset (Fin n)) (r : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    ∑ T ∈ S.powersetCard r, f (I T X) (I T Y) (I T (X ∩ Y)) =
      both S.card (I S X) (I S Y) (I S (X ∩ Y)) r f := by
  have e : S ∩ X ∪ (S \ X) = S := by ext;simp
  have d : Disjoint (S ∩ X) (S \ X) := by rw [disjoint_left];simp;tauto
  have h := split_sum _ _ d r (fun T => f (I T X) (I T Y) (I T (X ∩ Y)))
  rw [e] at h
  rw [h,both,sigma_eq]
  have b1 := card_sdiff_add_card_inter (S ∩ X) Y
  have b2 := card_sdiff_add_card_inter (S ∩ Y) X
  have b3 := card_sdiff_add_card_inter (S \ X) Y
  have b4 := card_sdiff_add_card_inter S X
  have h1 : ((S ∩ X) \ Y).card = I S X - I S (X ∩ Y) := by
    rw [inter_assoc] at b1;unfold I;omega
  have h2 : ((S \ X) ∩ Y).card = I S Y - I S (X ∩ Y) := by
    rw [inter_assoc,inter_comm Y] at b2
    rw [show (S \ X) ∩ Y = (S ∩ Y) \ X by ext;simp;tauto];unfold I;omega
  have h3 : ((S \ X) \ Y).card = S.card+I S (X ∩ Y)-I S X-I S Y := by
    rw [h2] at b3
    have le : I S (X ∩ Y) ≤ I S Y := card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)
    unfold I at *;omega
  refine sum_congr rfl fun j _ => ?_
  have h4 := oneSum_eq (S ∩ X) Y j (fun x =>
    oneSum (I S Y-I S (X ∩ Y)) (S.card+I S (X ∩ Y)-I S X-I S Y) (r-j) (fun y => f j (x+y) x))
  rw [h1,inter_assoc] at h4
  refine Eq.trans ?_ h4
  refine sum_congr rfl fun U hu => ?_
  have h5 := oneSum_eq (S \ X) Y (r-j) (fun y => f j ((U ∩ Y).card+y) (U ∩ Y).card)
  rw [h2,h3] at h5
  refine Eq.trans ?_ h5
  refine sum_congr rfl fun V hv => ?_
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  have v := (mem_powersetCard.mp hv).1
  have hd : Disjoint V X := Disjoint.mono_left v (by rw [disjoint_left];simp)
  unfold I
  rw [union_inter_distrib_right,inter_eq_left.mpr (u.trans inter_subset_right),
    disjoint_iff_inter_eq_empty.mp hd,union_empty,cu,
    union_inter_distrib_right,card_union_of_disjoint
      ((d.mono u v).mono inter_subset_left inter_subset_left),← inter_assoc,union_inter_distrib_right,inter_eq_left.mpr (u.trans inter_subset_right),disjoint_iff_inter_eq_empty.mp hd,union_empty]

def bMarks (Z : Finset (Fin n)) (j l : ℕ) := (subs n j).filter (fun J => I J Z = l)

lemma sum_bMarks (Z : Finset (Fin n)) {j l : ℕ} (hl : l ≤ Z.card) (hj : l ≤ j)
    (F : Finset (Fin n) → ℤ) :
    ∑ J ∈ bMarks Z j l, F J =
    ∑ R ∈ Z.powersetCard (Z.card-l), ∑ T ∈ (univ \ Z).powersetCard (j-l), F ((Z \ R) ∪ T) := by
  have d : Disjoint Z (univ \ Z) := disjoint_left.mpr (by simp)
  have e (R T : Finset (Fin n)) (ht : T ⊆ univ \ Z) : ((Z \ R) ∪ T) ∩ Z = Z \ R := by
    rw [union_inter_distrib_right,inter_eq_left.mpr sdiff_subset,
      disjoint_iff_inter_eq_empty.mp (d.symm.mono_left ht),union_empty]
  rw [← sum_product']
  refine sum_bij' (fun J _ => (Z \ J, J \ Z)) (fun p _ => (Z \ p.1) ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rw [bMarks,Finset.mem_filter,subs,mem_powersetCard] at hJ; unfold I at hJ
    have b := card_sdiff_add_card_inter J Z
    have a := card_sdiff_add_card_inter Z J
    rw [inter_comm] at a
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,by dsimp;omega⟩,
      mem_powersetCard.mpr ⟨by intro x; simp,by dsimp;omega⟩⟩
  · rintro ⟨R,T⟩ hp
    simp only [mem_product,mem_powersetCard] at hp
    obtain ⟨⟨hr,hcr⟩,ht,hct⟩ := hp
    rw [bMarks,Finset.mem_filter,subs,mem_powersetCard]
    simp only [I,e R T ht,
      card_union_of_disjoint (d.mono sdiff_subset ht),card_sdiff_of_subset hr]
    exact ⟨⟨subset_univ _,by omega⟩,by omega⟩
  · intro J _; ext;simp;tauto
  · rintro ⟨R,T⟩ hp
    simp only [mem_product,mem_powersetCard] at hp
    obtain ⟨⟨hr,_⟩,ht,_⟩ := hp
    apply Prod.ext
    · ext x; have a := @hr x;have b := @ht x;simp at *;tauto
    · ext x; have b := @ht x;simp at *;tauto
  · intro J _;congr 1;ext;simp;tauto
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w j : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def hg (n w j c a b t : ℕ) : Blocks → ℤ
  | [] => 0
  | (k,l,vs)::bs => term (gram a b vs) (evalH j k a b t) (evalH (n-j) l (w-a) (w-b) (c-t)) +
                    hg n w j c a b t bs

def GramJ (w j : ℕ) (vs : Blocks) (J X Y : Finset (Fin n)) :=
  hg n w j (I X Y) (I J X) (I J Y) (I J (X ∩ Y)) vs

def tripMark (n w j l a b c t : ℕ) (vs : Blocks) :=
  both w a b t (w-l) fun r s z =>
    both (n-w) (w-a) (w-b) (c-t) (j-l) fun u v y => hg n w j c (a-r+u) (b-s+v) (t-z+y) vs

lemma tripMark_eq {l : ℕ} (hl : l ≤ w) (hj : l ≤ j) (vs : Blocks)
    (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    tripMark n w j l (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) vs =
      ∑ J ∈ bMarks Z j l, GramJ w j vs J X Y := by
  rw [sum_bMarks Z (hl.trans_eq hz.symm) hj,hz]
  have h := both_eq Z X Y (w-l) (fun r s z =>
    both (n-w) (w-I Z X) (w-I Z Y) (I X Y-I Z (X ∩ Y)) (j-l)
      fun u v y => hg n w j (I X Y) (I Z X-r+u) (I Z Y-s+v) (I Z (X ∩ Y)-z+y) vs)
  rw [hz] at h
  refine Eq.trans h.symm ?_
  refine sum_congr rfl fun R hr => ?_
  have hr' := (mem_powersetCard.mp hr).1
  have h' := both_eq (univ \ Z) X Y (j-l) (fun u v y => hg n w j (I X Y) (I Z X-I R X+u) (I Z Y-I R Y+v) (I Z (X ∩ Y)-I R (X ∩ Y)+y) vs)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hz,diff,diff,diff,hx,hy] at h'
  refine Eq.trans h'.symm ?_
  refine sum_congr rfl fun T ht => ?_
  have hd : Disjoint Z T := Disjoint.mono_right (mem_powersetCard.mp ht).1 (by rw [disjoint_left];simp)
  have p (S : Finset (Fin n)) : I ((Z \ R) ∪ T) S = I Z S - I R S + I T S := by
    have e : (Z \ R) ∩ S = (Z ∩ S) \ (R ∩ S) := by ext;simp;tauto
    unfold I
    rw [union_inter_distrib_right, card_union_of_disjoint
      (hd.mono (inter_subset_left.trans sdiff_subset) inter_subset_left),e,
      card_sdiff_of_subset (inter_subset_inter hr' (Subset.refl _))]
  rw [GramJ,p X,p Y,p (X ∩ Y)]

def nearSum (n w j a b c t : ℕ) (vs : Blocks) : List ℕ → ℤ
  | [] => 0
  | l::ls => tripMark n w j l a b c t vs + nearSum n w j a b c t vs ls

lemma nearSum_eq (ls : List ℕ) (nod : ls.Nodup) (ok : ∀ l ∈ ls, l ≤ w ∧ l ≤ j) (vs : Blocks)
    (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    nearSum n w j (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) vs ls =
      ∑ J ∈ subs n j, if I J Z ∈ ls then GramJ w j vs J X Y else 0 := by
  induction ls with
  | nil => simp [nearSum]
  | cons l ls ih =>
    have h := ok l (List.mem_cons_self ..)
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nod
    rw [nearSum,tripMark_eq h.1 h.2 vs hz hx hy,ih nd (fun a ha => ok a (List.mem_cons_of_mem _ ha)),
      bMarks,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    by_cases e : I J Z = l
    · simp [e,out,GramJ]
    simp [e]

lemma hg_sw (n w j c a b t : ℕ) (B : Blocks) : hg n w j c a b t B = hg n w j c b a t B := by
  have eg (vs : List Vec) : gram a b vs = gram b a vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => rw [gram,gram,ih,mul_comm]
  have ef (m k a b u : ℕ) : evalH m k a b u = evalH m k b a u := by
    unfold evalH; rw [Hf_eq,Hf_eq,Hflip,show m+u-a-b=m+u-b-a by omega]
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨k,l,vs⟩ := z
    rw [hg,hg,ih,eg,ef j,ef (n-j) l (w-a) (w-b)]

lemma sumGram_nn (hc : IsCode n d w C) (vs : Blocks) (J : Finset (Fin n)) (hj : J.card = j) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, GramJ w j vs J X Y := by
  unfold GramJ
  induction vs with
  | nil => simp [hg]
  | cons z vs ih =>
    obtain ⟨k,l,us⟩ := z
    simp only [hg,term_eq,sum_add_distrib]
    refine add_nonneg ?_ ih
    clear ih
    induction us with
    | nil => simp [gram]
    | cons v us iv =>
      simp only [gram,add_mul,sum_add_distrib]
      refine add_nonneg (le_trans (pp k l J (univ \ J) (C:=C) (fun X => atV v (I J X))) (le_of_eq ?_)) iv
      refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
      rw [(compute J X Y k).1, (compute (univ \ J) X Y l).1,
        card_sdiff_of_subset (subset_univ J),card_univ,Fintype.card_fin,hj,diff,diff,diff,hc.1 X hx,hc.1 Y hy];rfl

lemma near_nn (hc : IsCode n d w C) (ls : List ℕ) (ok : ∀ l ∈ ls, w+j < 2*l + d/2)
    (vs : Blocks) (J : Finset (Fin n)) (hj : J ∈ subs n j) :
    (∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, if I J Z ∈ ls then GramJ w j vs J X Y else 0) ≤
      ∑ X ∈ C, ∑ Y ∈ C, GramJ w j vs J X Y := by
  have hh := (mem_powersetCard.mp hj).2
  by_cases e : ∃ Z ∈ C, I J Z ∈ ls
  · obtain ⟨Z,hz,z⟩ := e
    rw [sum_eq_single_of_mem Z hz]
    · simp [z]
    intro W hw hne
    have hn : I J W ∉ ls := by
      intro he
      have f := ok _ z
      have g := ok _ he
      have b := Dbound hc hw hz hne
      rw [← dist (hc.1 W hw)] at b
      have a := (compute J W Z 0).2.2.2
      have u : I J (W ∩ Z) ≤ I W Z := card_le_card inter_subset_right
      have v : I W Z ≤ w := (card_le_card inter_subset_left).trans_eq (hc.1 W hw)
      omega
    simp [hn]
  push Not at e
  refine le_trans (le_of_eq ?_) (sumGram_nn hc vs J hh)
  exact sum_eq_zero fun Z hz => by simp [e Z hz]
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w j : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

lemma packMarks (S : Finset (Fin n)) (B : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Finset (Fin n)) (r : ℕ)
    (sb : ∀ Z ∈ B, f Z ⊆ S) (cr : ∀ Z ∈ B, (f Z).card = r)
    (ds : ∀ Z ∈ B, ∀ X ∈ B, Z ≠ X → Disjoint (f Z) (f X)) :
    B.card * r ≤ S.card := by
  have e : B.biUnion f ⊆ S := by
    intro x hx
    obtain ⟨Y,hy,h⟩ := mem_biUnion.mp hx
    exact sb Y hy h
  have b := card_le_card e
  rw [card_biUnion (show Set.PairwiseDisjoint (B : Set _) f from
    fun Z hz X hx ne => ds Z hz X hx ne),sum_congr rfl cr,sum_const,smul_eq_mul] at b
  exact b

lemma outside {C : Finset (Finset (Fin 22))} (hc : IsCode 22 6 11 C) (J : Finset (Fin 22)) (hj : J.card = 11) :
    (C.filter (fun Z => I J Z = 9)).card ≤ 27 := by
  let B := C.filter (fun Z => I J Z = 9)
  have step (i : Fin 22) (hi : i ∈ J) :
      (B.filter (fun X => i ∉ X)).card ≤ 5 := by
    let D := B.filter (fun X => i ∉ X)
    have sz (X) (hx : X ∈ D) : (X \ J).card = 2 := by
      obtain ⟨ax,_⟩ := mem_filter.mp hx
      obtain ⟨ux,ex⟩ := mem_filter.mp ax
      have e := card_sdiff_add_card_inter X J
      rw [hc.1 X ux,inter_comm X J,show (J ∩ X).card = 9 from ex] at e
      omega
    have ds (X) (hx : X ∈ D) (Y) (hy : Y ∈ D) (ne : X ≠ Y) : Disjoint (X \ J) (Y \ J) := by
      obtain ⟨ax,nx⟩ := mem_filter.mp hx
      obtain ⟨ux,ex⟩ := mem_filter.mp ax
      obtain ⟨ay,ny⟩ := mem_filter.mp hy
      obtain ⟨uy,ey⟩ := mem_filter.mp ay
      have a := Dbound hc ux uy ne
      rw [← dist (hc.1 X ux)] at a
      have b := (compute (J.erase i) X Y 0).2.2.2
      have m (Z : Finset (Fin 22)) (nz : i ∉ Z) : I (J.erase i) Z = I J Z := by
        unfold I;congr 1;ext u;simp;by_cases h : u = i <;> simp [h,nz]
      rw [card_erase_of_mem hi,hj,m X nx,m Y ny,m _ (fun h => nx (mem_inter.mp h).1)] at b
      have u : I J (X ∩ Y) ≤ I X Y := card_le_card inter_subset_right
      have e : I J (X ∩ Y) = I X Y := by omega
      have g := eq_of_subset_of_card_le inter_subset_right e.ge
      rw [disjoint_left];intro z hz h'
      have r := mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp h').1⟩
      rw [← g] at r
      exact (mem_sdiff.mp hz).2 (mem_inter.mp r).1
    have p := packMarks (univ \ J) D (fun X => X \ J) 2 (fun _ _ => by intro z;simp) sz ds
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hj] at p
    change D.card ≤ 5;omega
  have h := sum_le_sum step
  simp only [card_filter] at h
  rw [sum_comm] at h
  have t (X) (hx : X ∈ B) : (∑ i ∈ J, if i ∉ X then 1 else 0 : ℕ) = 2 := by
    rw [← card_filter,← sdiff_eq_filter]
    have e := card_sdiff_add_card_inter J X
    have z : (J ∩ X).card = 9 := (mem_filter.mp hx).2
    omega
  rw [sum_congr rfl t,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hj] at h
  change B.card ≤ 27;omega
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w j : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

structure Hole where
  j : ℕ
  l : ℕ
  q : ℕ
  ls : List ℕ
  vs : Blocks

def Hole.good (n w d : ℕ) (h : Hole) := h.ls.Nodup ∧
  (∀ l ∈ h.ls, l ≤ w ∧ l ≤ h.j ∧ h.l+1 < l) ∧
  h.l ≤ w ∧ h.l ≤ h.j ∧ n = 22 ∧ d = 6 ∧ w = 11 ∧ h.j = 11 ∧ h.l = 9 ∧ h.q = 27

def score (h : Hole) (i : ℕ) : ℤ := (if i = h.l then 1 else 0) + (if i ∈ h.ls then h.q else 0 : ℤ)

lemma sumScore (hc : IsCode n d w C) (h : Hole) (ok : h.good n w d)
    (J : Finset (Fin n)) (hj : J ∈ subs n h.j) :
    (∑ Z ∈ C, score h (I J Z)) ≤ h.q := by
  have hh := (mem_powersetCard.mp hj).2
  obtain ⟨_,ls,_,_,en,ed,ew,ej,el,eq⟩ := ok
  subst n d w
  by_cases k : ∃ Z ∈ C, I J Z ∈ h.ls
  · obtain ⟨Z,hz,z⟩ := k
    have l := (ls _ z).2.2
    rw [sum_eq_single_of_mem Z hz]
    · simp [score,z,(show I J Z ≠ h.l by omega)]
    intro W hw ne
    have lt : I J W < h.l := by
      have b := Dbound hc hw hz ne
      rw [← dist (hc.1 W hw)] at b
      have a := (compute J W Z 0).2.2.2
      have u : I J (W ∩ Z) ≤ I W Z := card_le_card inter_subset_right
      have v : I W Z ≤ 11 := (card_le_card inter_subset_left).trans_eq (hc.1 W hw)
      omega
    have nf : I J W ∉ h.ls := by intro a;have := (ls _ a).2.2;omega
    simp [score,lt.ne,nf]
  push Not at k
  have u (Z) (hz : Z ∈ C) : score h (I J Z) = if I J Z = h.l then (1:ℤ) else 0 := by
    simp [score,k Z hz]
  rw [sum_congr rfl u,← sum_filter]
  rw [el,eq]
  simpa using (Int.ofNat_le.mpr (outside hc J (hh.trans ej)))

lemma near_nn2 (hc : IsCode n d w C) (h : Hole) (ok : h.good n w d)
    (J : Finset (Fin n)) (hj : J ∈ subs n h.j) :
    (∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, score h (I J Z) * GramJ w h.j h.vs J X Y) ≤
      ∑ X ∈ C, ∑ Y ∈ C, h.q * GramJ w h.j h.vs J X Y := by
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_right (sumScore hc h ok J hj) (sumGram_nn hc h.vs J (mem_powersetCard.mp hj).2)
end MomentCuts

namespace MomentCuts
open CWBounds Finset
variable {n d w j : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def near (n w a b c t : ℕ) (h : Hole) :=
  tripMark n w h.j h.l (min a b) (max a b) c t h.vs +
    (h.q:ℤ) * nearSum n w h.j (min a b) (max a b) c t h.vs h.ls

lemma evalNear (h : Hole) (ok : h.good n w d)
    (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    tripMark n w h.j h.l (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) h.vs +
      (h.q:ℤ) * nearSum n w h.j (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) h.vs h.ls =
      ∑ J ∈ subs n h.j, score h (I J Z) * GramJ w h.j h.vs J X Y := by
  have p : ∀ l ∈ h.ls, l ≤ w ∧ l ≤ h.j := fun l hl => ⟨(ok.2.1 l hl).1,(ok.2.1 l hl).2.1⟩
  rw [tripMark_eq ok.2.2.1 ok.2.2.2.1 _ hz hx hy,bMarks,sum_filter,
    nearSum_eq _ ok.1 p _ hz hx hy,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  simp [score,add_mul,ite_mul,mul_ite]

lemma near_eq (h : Hole) (ok : h.good n w d)
    (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    near n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) h =
      ∑ J ∈ subs n h.j, score h (I J Z) * GramJ w h.j h.vs J X Y := by
  rw [near]
  rcases le_total (I Z X) (I Z Y) with b|b
  · rw [min_eq_left b,max_eq_right b]; exact evalNear h ok hz hx hy
  rw [min_eq_right b,max_eq_left b]
  have e : I X Y = I Y X := by rw [I,I,inter_comm]
  rw [e,inter_comm X Y,evalNear h ok hz hy hx]
  exact sum_congr rfl fun J _ => by rw [GramJ,GramJ,hg_sw,e,inter_comm X Y]

def farPair (n w j a : ℕ) (vs : Blocks) := both n w w a j (fun x y t => hg n w j a x y t vs)

def holeOff (n w a b c t : ℕ) (h : Hole) :=
  (if c=w then (h.q:ℤ) * farPair n w h.j a h.vs else 0) - near n w a b c t h

lemma hole_nn (hc : IsCode n d w C) (h : Hole) (ok : h.good n w d) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C,
      holeOff n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) h := by
  have p (Z X) (hz : Z ∈ C) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then (h.q:ℤ) * farPair n w h.j (I Z X) h.vs else 0) =
      ∑ J ∈ subs n h.j, (h.q:ℤ) * GramJ w h.j h.vs J Z X := by
    rw [sum_eq_single_of_mem X hx]
    · rw [ite_eq_left ((diag (hc.1 X hx) (hc.1 X hx)).mpr rfl)]
      have e := both_eq univ Z X h.j (fun a b t => hg n w h.j (I Z X) a b t h.vs)
      simp only [I,univ_inter,card_univ,Fintype.card_fin,hc.1 Z hz,hc.1 X hx] at e
      rw [← mul_sum]
      exact congrArg ((h.q:ℤ) * ·) e.symm
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [holeOff,sum_sub_distrib]
  rw [sub_nonneg]
  have u := sum_le_sum (s:=subs n h.j) (fun J hj => near_nn2 hc h ok J hj)
  refine le_trans (le_of_eq ?_) (le_trans u (le_of_eq ?_))
  · rw [sum_comm (s:=subs n h.j)]
    refine sum_congr rfl fun Z hz => ?_
    rw [sum_comm (s:=subs n h.j)]
    refine sum_congr rfl fun X hx => ?_
    rw [sum_comm (s:=subs n h.j)]
    exact sum_congr rfl fun Y hy => near_eq _ ok (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy)
  · rw [sum_comm (s:=subs n h.j)]
    refine sum_congr rfl fun Z hz => ?_
    rw [sum_comm (s:=subs n h.j)]
    exact sum_congr rfl fun X hx => (p _ _ hz hx).symm

def holes (n w a b c t : ℕ) : List Hole → ℤ
  | [] => 0
  | h::hs => holeOff n w a b c t h + holes n w a b c t hs

lemma holes_nn (hc : IsCode n d w C) (hs : List Hole) (ok : ∀ h ∈ hs, h.good n w d) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C,
      holes n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) hs := by
  induction hs with
  | nil => simp [holes]
  | cons h hs ih =>
    simp only [holes,sum_add_distrib]
    exact add_nonneg (hole_nn hc h (ok _ (List.mem_cons_self ..)))
      (ih (fun g hg => ok _ (List.mem_cons_of_mem _ hg)))

lemma holes_sw {a b c t : ℕ} (hs : List Hole) (g : valid n w a b c t) :
    holes n w a b c t hs = holes n w b a c t hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [holes,holeOff,near,ih,min_comm a b,max_comm a b]
    split
    · have : a = b := by unfold valid at g;omega
      rw [this]
    · rfl
end MomentCuts

open MomentCuts
namespace Sphere
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}
structure Cert where
  s : MomentCuts.Cert
  hs : List Hole
  ee : Vec

abbrev Cert.p (s : Cert) := s.s.p

def adjust (w m a c : ℕ) (e : Vec) := atV e c - if c=w then (m:ℤ) * atV e a else 0

lemma adjust_zero (hc : IsCode n d w C) (e : Vec) :
    ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, adjust w C.card (I Z X) (I X Y) e = 0 := by
  have eq (Z X) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then (C.card:ℤ) * atV e (I Z X) else 0) = C.card * atV e (I Z X) := by
    rw [sum_eq_single_of_mem X hx]
    · simp [I,hc.1 X hx]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [adjust,sum_sub_distrib]
  have b (Z) := sum_congr (s₁:=C) rfl (eq Z)
  simp only [b,sum_const,nsmul_eq_mul,←mul_sum,sub_self]

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  MomentCuts.F n w m s.s a b c t + holes n w a b c t s.hs + adjust w m a c s.ee

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (ok : ∀ h ∈ s.hs, h.good n w d) :
    s.p.slack*C.card*C.card*C.card < ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by
  simp only [Fword,F,sum_add_distrib,adjust_zero hc,add_zero]
  exact lt_add_of_lt_of_nonneg (MomentCuts.posF hc hne s.s) (holes_nn hc s.hs ok)
end Sphere
namespace Sphere
open CWBounds Finset
variable {n d w m : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def sym (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  F n w m s a b c t + F n w m s a c b t + F n w m s b c a t

lemma sym_sorted (s : Cert) (ck : ∀ a ∈ allowed w d, ∀ b ∈ allowed w d, ∀ c ∈ allowed w d,
    a ≤ b → b ≤ c → ∀ t, valid n w a b c t → sym n w m s a b c t ≤ s.p.slack*3)
    {a b c t : ℕ} (ha : a ∈ allowed w d) (hb : b ∈ allowed w d) (hc : c ∈ allowed w d)
    (v : valid n w a b c t) : sym n w m s a b c t ≤ s.p.slack*3 := by
  have sw (i j l : ℕ) (g : valid n w i j l t) :
      F n w m s i j l t = F n w m s j i l t := by
    unfold F MomentCuts.F adjust; rw [tri_sw,loc_sw _ g,holes_sw _ g]; split
    · have : i = j := by unfold valid at g; omega
      rw [this]
    · rfl
  have ab (i j l : ℕ) (g : valid n w i j l t) :
      sym n w m s i j l t = sym n w m s j i l t := by unfold sym;rw [sw i j l g];ring
  have bc (i j l : ℕ) (g : valid n w i j l t) :
      sym n w m s i j l t = sym n w m s i l j t := by
    unfold sym;rw [sw j l i (by unfold valid at *; omega)];ring
  unfold valid at v
  rcases le_total a b with e|e
  · rcases le_total b c with f|f
    · exact ck a ha b hb c hc e f t v
    rw [bc a b c v]
    rcases le_total a c with u|u
    · exact ck a ha c hc b hb u f t (by unfold valid; omega)
    rw [ab a c b (by unfold valid; omega)]
    exact ck c hc a ha b hb u e t (by unfold valid;omega)
  rw [ab a b c v]
  rcases le_total a c with f|f
  · exact ck b hb a ha c hc e f t (by unfold valid;omega)
  rw [bc b a c (by unfold valid; omega)]
  rcases le_total b c with u|u
  · exact ck b hb c hc a ha u f t (by unfold valid;omega)
  rw [ab b c a (by unfold valid; omega)]
  exact ck c hc b hb a ha u e t (by unfold valid;omega)

lemma reject (s : Cert) (ok : ∀ h ∈ s.hs, h.good n w d) (hc : IsCode n d w C) (hne : 0 < C.card)
    (ck : ∀ a ∈ allowed w d, ∀ b ∈ allowed w d, ∀ c ∈ allowed w d,
    a ≤ b → b ≤ c → ∀ t, valid n w a b c t → sym n w C.card s a b c t ≤ s.p.slack*3) : False := by
  have h (Z X Y) (hz : Z ∈ C) (hx : X ∈ C) (hy : Y ∈ C) :
      Fword w C.card s Z X Y + Fword w C.card s X Z Y + Fword w C.card s Y Z X ≤ s.p.slack*3 := by
    have e := sym_sorted s ck (mem_allowed hc hz hx) (mem_allowed hc hz hy) (mem_allowed hc hx hy)
      (region (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy))
    simpa only [Fword,sym,I,inter_assoc,inter_left_comm,inter_comm] using e
  have g := sum_le_sum (s:=C) fun Z hz => sum_le_sum (s:=C) fun X hx =>
    sum_le_sum (s:=C) fun Y hy => h Z X Y hz hx hy
  simp only [sum_add_distrib] at g
  have p := posF hc hne s ok
  have q : s.p.slack*C.card*C.card*C.card < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : s.p.slack*C.card*C.card*C.card < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  simp only [sum_const,nsmul_eq_mul] at g
  linarith only [p,q,u,g]
end Sphere
namespace Sphere
open CWBounds Finset

def check (n d w m : ℕ) (s : Cert) : Bool :=
  (allowed w d).all fun a => (allowed w d).all fun b =>
    if a ≤ b then (allowed w d).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ w+t ∧ 3*w+t ≤ n+a+b+c then decide (sym n w m s a b c t ≤ s.p.slack*3)
        else true
      else true
    else true

theorem proof {n d w : ℕ} (u : ℕ) (s : Cert) (ok : ∀ h ∈ s.hs, h.good n w d) (ck : check n d w (u+1) s) :
    UpperBound n d w u := by
  intro C₀ h₀
  by_contra! hbad
  obtain ⟨C,sub,hm⟩ := exists_subset_card_eq hbad
  have hc : IsCode n d w C :=
    ⟨fun x hx => h₀.1 x (sub hx),fun x hx y hy => h₀.2 x (sub hx) y (sub hy)⟩
  change C.card = u + 1 at hm
  apply reject s ok hc (by omega)
  intro a ha b hb c h ab bc t v
  rw [hm]
  unfold valid at v
  unfold check at ck
  have p := List.all_eq_true.mp (List.all_eq_true.mp ck a ha) b hb
  simp only [ab,↓reduceIte] at p
  have q := List.all_eq_true.mp p c h
  simp only [bc,↓reduceIte] at q
  have f := List.all_eq_true.mp q t (List.mem_range.mpr (by omega))
  simp [show b+c ≤ w+t by omega,show 3*w+t ≤ n+a+b+c by omega] at f
  exact f
end Sphere

open MomentCuts
set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

def bk0 : List Vec := [[-5103635408185, 128556863584204, 28893059140090556, 47186684408181720, 136571772637660064, -77937863858123200, -72135615363832080, 134015501023986816, 47797376497761880, 27220244248222560, 146091873981404, 0], [28444483707817, -269985138660273, 7672342386281045, 164937941517931584, 342500824155770240, 272222161236427552, -272654843717624608, -356205337262661440, -106896076570631840, -14172448762160652, -46430973954335, 0], [-408153878132585, -688025018562830, -103012830813990528, -287301945621664192, 618957230483873536, -655482190134910848, 656902529300480256, -557632859165318208, 40543949622554160, 40189917355704336, -397216433248542, 0], [-9848539493331988, -16968208863885766, -3476402092468466688, 1518304542544424704, -115924614643834800, -254151262663485184, 27881073035569132, 62310104322195880, 919957328906566016, -936214285523853184, -3957034045839316, 0], [2232335353559970, -3426590138625696, -682612485650490624, -1815109348062297856, 345409294181276288, 526021295131045440, -622439489274012160, 147679669146034432, 683120385302698880, 68089545516607184, -1187309367829104, 0], [298446201670786944, -270701264273387648, 3190833380759925760, -1778244639421318656, 1524005101429817344, -648856887956700288, -277603123934260192, 1282351952278082048, -799817652253085056, -15451823513668839424, -15464832062121222, 0], [169261050296169824, -1525528787609383424, -40252032239166398464, -22293104327417769984, 16255447498245711872, -6259149971903454208, -1708401334918462208, 34492449688855375872, -112363332619283988480, 4859496644131838976, -579983154779670656, 0], [-9007189517920959987712, -2660046113926962741248, 54195778976106520576, -27615455673961877504, 10243253011115786240, 738807482866047616, -5327904761078283264, 8811368699407657984, -1275153123786957312, -112916701658796556288, 1788032835235309158400, 0], [-1239189503265545125888, 4052779743629955039232, -11934705393054664704, -19914867248304414720, 15621930592406317056, -5703394501073350656, -4328712711619585536, 17890570681361604608, -43260711633387266048, -89306860733182345216, -218906915965351002112, 0], [-1739615149416465301504, -1092384827276479561728, 38481047388534652928, 9420313497824702464, -4311203176371378688, 4953923081366390784, 1073508249030188928, -7950118699405944832, 46786219278628093952, -936084696757793664, -10389402319712482754560, 0]]
def bk1 : List Vec := [[2362212524370591, -460712665867793, -14705398433886318, 3105376126096015360, -1009460369080861952, -46885166838601560, -226562842743124704, -1045493727642404480, 3114892353680078848, 0, 0, 768005813216214], [-7093334193757303, 18949592025322984, 2819626008910417920, -1844388088252550656, 8351999089978361856, -3694814424168251904, -2315419239178771968, 4795317999524582400, 5944241626077441024, 0, 0, 2833307165199230], [-109006507955931888, 102426362249428288, -1319020115218771200, -6707898825643129856, -2256666486222215424, -11308920753201084416, 14780653191223425024, -5613078268551531520, 4970807588630597632, 0, 0, -1365851479168222], [696500734380004608, -655767246390790144, -2307483343668512256, -22832808951313420288, -35697247406337536000, 7540766355176207360, -5537557798372354048, 31343931240637014016, 21414047365910958080, 0, 0, -306655557691932], [218226311143421216, -218352044040566240, -18950027761158377472, -45049107487167807488, 14826515711534882816, 38087998804370677760, -20872920336879173632, -51610520574214455296, 31359087376286208000, 0, 0, -5084555033707654], [23095551437931319296, -21596066755699494912, -487731788039612071936, 57172188358033760256, 79466895844329259008, -68950173737053290496, -16875957643788048384, 108490317965416464384, 581056405126348160, 0, 0, 716404819053927296], [3387976348860184264704, -3340838927682250997760, 283698352145818746880, -6155045713708091392, 2233695334971275776, 1309149518608806144, 42153799921398906880, -101461140244115734528, -25823048378318614528, 0, 0, -40281053567326699520], [108687953545423570862080, 110126253080175695626240, 232815012934992035840, -37531536975402409984, -79923009100660948992, 16146605754034907136, 23394341593624768512, -142448909422135820288, -101851521643221762048, 0, 0, 9988192877320148615168], [30075025802143838765056, 39583807878267580448768, -1270914620670835949568, 248896792213797928960, 304761906776908169216, 17771814499826845696, 55457473627852734464, 470914004017737367552, 178324796310097166336, 0, 0, -763661284755068130689024]]
def bk2 : List Vec := [[0, 1669761012368515, 35661347515754816, -255133419665535328, 1473112168281268736, -44974364669115040, -414718772485356288, -635461181996119424, -109966710737699152], [0, -1352862065681563, -15165858112127268, -254450418219921760, -718962295480257408, -1555450044065625856, -1488325285252852480, -422305929278952960, -356340172881830144], [0, -10138132754112474, -3346818125091799, -2439937488926804480, -647848575402060160, 769272998535508608, -603793219422476544, -711856819725442944, 3057142362771778048], [0, -146673128467762784, 62235796948834280, -6479230797700595712, 1776385707881802496, -612817805587209600, -570231441291473024, 7652229255869842432, -2971714398350891520], [0, -198621720208868000, 5238044005045609472, 7089272746006561792, 3996781661449785856, -3766920061194678272, -3524383993128908800, 7794858893126692864, 8576906096758770688], [0, 5643276012511681536, -156955276102754795520, 24649527543681622016, 18317913265088315392, -13132119856026880000, -12989329132223109120, 27879860976340746240, 30632605973171331072], [0, 5623600340730804961280, 203622676940113248256, -52004445945160876032, 1399586745877167616, -5208420995779906560, -7564031773195816960, 57224149143789846528, -9195382942306343936]]
def bk3 : List Vec := [[0, 0, 34043193479928256, -666792580727360512, 163214580195909184, 551950130559844480, -685244199470936832, 277607695161840096, 259980369310185920], [0, 0, 42105212564135264, 468475680775704064, -944916257260942336, 251258441210444640, -199504712758404224, 897279162345449472, -228157050489211552], [0, 0, -422018163638674304, -38571800655919904, -1059311758060244736, 620691660380316160, 251758073759130432, -945158589949039104, 976422929559422208], [0, 0, -46979374207503960, 3709421374996731392, 1295380656199112960, 3525119391064729600, -2681948194323679232, -2862981761178075648, -2789075251806146560], [0, 0, 6967814280229278720, -14434473857292390400, -9088416708815187968, 3720565360733460992, 5843396956470828032, -6599346332609761280, -17678365335254573056], [0, 0, 170108714005937127424, 27131247847588110336, -4446754714438103040, 4211235651278999552, -1472834730777590272, -14831121309719355392, 53116456552404860928]]
def bk4 : List Vec := [[0, 0, 0, -2341506386714789, 32447499085135292, 20439174314956308, -14693884806917784, -36894415689661016, 3427499306944157], [0, 0, 0, 49366667789368896, -118547622305315152, 43819385846299688, 52972386328476032, -99080821192118224, 55251741953375264], [0, 0, 0, -29857753630390888, -82798356171127056, -162502729083915168, -169109341405763776, -96697529280211024, -33366294746874000], [0, 0, 0, -1794629945884587776, -592432526286376960, 590464228174021248, 627819544169430528, -478284572005323392, -1595538373026306816], [0, 0, 0, -5150934860305671168, -366778205950810304, 48222538691905448, -470240079890761536, 733264250214759808, 5542863920828522496]]
def bk5 : List Vec := [[0, 0, 0, 0, -6866776493727036, 25505655589639316, -16997806422870266, 1177043784325545], [0, 0, 0, 0, -204789142350782752, -15367986099512548, 52499978670951040, -103552845929637392], [0, 0, 0, 0, 128299386932319296, 171683261810117792, 193234538764981984, -181240197339604512], [0, 0, 0, 0, -205722914988513920, 249055710713978528, 499989006480997504, 623370089142392576]]
def bk6 : List Vec := [[0, 1669789938492507, 35661590268412928, -255132982184990656, 1473121341419912704, -44969188579277512, -414715321435079232, -635463538844958592, -109965344510555184], [0, -1352834771337851, -15165259451328078, -254447685338942304, -718952076417320192, -1555454062705654016, -1488329146817839104, -422310167315685376, -356345045273022912], [0, -10137926235326134, -3346046889135078, -2439909629030159360, -647847954049864576, 769258828877641472, -603794905956961152, -711859457119193984, 3057120438171585024], [0, -146672385934281088, 62219453790932560, -6479264331806306304, 1776371649018286848, -612803494040385792, -570229370815736896, 7652185588819786752, -2971716703430132736], [0, -198622199115047616, 5238030611556570112, 7089218464802318336, 3996787301791488000, -3766912331101238784, -3524372807714662400, 7794898196485314560, 8576855475175575552], [0, 5643276473186174976, -156955289531846688768, 24649529634579562496, 18317911000217569280, -13132121101139968000, -12989326835840446464, 27879861340288552960, 30632594563624624128], [0, 5623600366281102983168, 203622677040876978176, -52004444579249332224, 1399586192887259904, -5208421430551129088, -7564031281623487488, 57224149942983843840, -9195384008157020160]]
def bk7 : List Vec := [[0, -191383718097085, -18268698610809232, 8686864451210801, 44802632304502864, 117362260961724272, 56695755967491448, -429669467269537920, -70582985007051344], [0, -611250469660753, -9717070694120072, 37212041171447064, -248494886284208800, 250729555092988512, -199032000882503648, 21896313905697596, -26898744078429972], [0, 3698299000427464, 288373340301495744, -55972196247156808, 749484768777692928, 185511238981799168, -578367038374179200, 193426797563232128, -939387486780961152], [0, 329057531109045376, -1435382573008506880, -7101708618854781952, -245512133024194592, 640848299211504640, -141264550985109120, 46302881475804064, 10991258022915762], [0, -284190032318335008, 3649765531732742656, -832254667241385216, -4993686836692990976, -1740877669416648448, 4546633881161492992, 397207226875654016, -5876605922690989056], [0, -4393152371053351424, 25813603522233536512, -5184103438237048832, 2004242219720250880, 2664825714303203840, -3245083813719861248, -2629752010977034240, 11797647758957119488], [0, 1231170771537479860224, 186553549469969580032, 20146197057177124864, -6786863311230056448, 6100235594002399232, -2152647214273628672, -16377245757732915200, 54657865092344766464]]
def bk8 : List Vec := [[0, 0, -290315035513290, -15463203096059630, 18060736130966512, -103030649347110000, -96819524144586192, 30640072334553980, -14958417628424094], [0, 0, 18933946447880680, -49849017067501144, -106546522194632384, -13284255777279718, -55172931761297632, -180038977349506752, 2347524460803959], [0, 0, 14717518637347828, -332999710886344128, 145343710945368896, 95070934138409808, 4930064383309165, -3054232991420143, -173557437363077984], [0, 0, 59925848173480152, 968213132337944064, 2399323351216911360, 784747083006994944, -1075835876438925952, -1402329803970633984, 580669822375054464], [0, 0, -6199586039352723456, 4573312167208427008, -280709423630660512, -232559003209503904, 346927859471891328, -1966686533218475264, -9618406640144912384], [0, 0, -44333518685398409216, -13315503840968226816, -223110739812036160, 1078127559238886912, -2323137610779928576, 77312088865046448, 22125015812373598208]]
def bk9 : List Vec := [[0, 0, 0, -3712175681168766, 5667464146905216, 8670199642550155, 8503885324836446, 3579071009620650, -3098685167003460], [0, 0, 0, 1009893660792296, -3037629832078968, -11307322459576648, 11991207252253884, 3259165694830690, -1731272096936712], [0, 0, 0, 81910615917099664, 38284054871186952, 823024747283880, 3549824547507214, -21830780145423676, -41276833157910832], [0, 0, 0, -83734304585525968, 161350130531567360, -74500865887941824, 39848377912965296, -184625623588414016, 83074902262466768], [0, 0, 0, -833392025785009920, -398920143367175360, -168049150625189088, -238688281328005824, -707395163261994240, -1673543034925815040]]
def bk10 : List Vec := [[0, 0, 34043640558281232, -666798671691855360, 163223755844019520, 551950532216132736, -685246640973050496, 277603622173990336, 259981566829832224], [0, 0, 42106391713613672, 468468299962961536, -944911598208189440, 251262928008021536, -199512371451792160, 897283291219407360, -228156082031753152], [0, 0, -422018401232088320, -38572335020608528, -1059315704814558592, 620695630931569536, 251755000956900736, -945155905419432192, 976423982073391488], [0, 0, -46979028028848384, 3709426158637491712, 1295382314356418048, 3525118281061084160, -2681947283329547776, -2862983429064452608, -2789078900381202944], [0, 0, -6967814550187239424, 14434473460595582976, 9088416104293560320, -3720565119260559872, -5843396907351530496, 6599346193796551680, 17678366726744399872], [0, 0, -170108715191080353792, -27131246767300829184, 4446755094816726528, -4211235663765263872, 1472834555323328512, 14831121102385928192, -53116456784005292032]]
def bk11 : List Vec := [[0, 0, -290315070991591, -15462899270389772, 18060493070133976, -103030371172877328, -96819221690888032, 30639853679317288, -14958218189533912], [0, 0, 18933942518436228, -49848651050459440, -106546763798729456, -13284223269900520, -55172841088334864, -180039133421319296, 2347743141802714], [0, 0, 14717541277252636, -332998943140511424, 145342956986611616, 95069903724491344, 4929202763288380, -3054711755222246, -173556975381896416], [0, 0, 59925859677236400, 968213177745019648, 2399323457358230016, 784747230832260224, -1075835714580829312, -1402329669915969792, 580669872018187264], [0, 0, -6199586002970489856, 4573312246871933952, -280709325890722240, -232558924251742592, 346927833738860480, -1966686641658096896, -9618406541511772160], [0, 0, -44333518769274945536, -13315503788236873728, -223110691901456672, 1078127585304983936, -2323137618781406208, 77312066302707344, 22125015854637121536]]
def bk12 : List Vec := [[0, 0, -596087723812306, -588769494963820, 11407238841470336, 693016781291276, -16474857961727166, -20327082114684932, 4907544899375946], [0, 0, -331248998837840, 5491137473389386, 5471513093883776, -18964538169433396, 12617469900975696, -8272043766315957, -1326944792723978], [0, 0, -1030341020336212, -99625560507332240, -22415224697953800, -33170631166954756, 10214335685377168, -1179851684715234, 74112362953304192], [0, 0, 10170261249056160, 82614516823447728, -261693533169484800, -196968207933921120, -213973971507448640, 10773154287293878, -26448624329327972], [0, 0, -13557025681316227072, 187817891173074784, -337176425930994560, -17719052033988532, -125212432090687024, 298005628465736640, -23909239359867316], [0, 0, 40433390875745208, 2385708809725587456, 601996722088922624, -15998501638745648, -160123182322675200, 1223431275734648576, 3424009952298041856]]
def bk13 : List Vec := [[0, 0, 0, -2341516588976612, 32447494552387936, 20439142664193048, -14693877042904996, -36894342102449168, 3427480936222554], [0, 0, 0, 49366433800667432, -118547375723571232, 43818841863977032, 52971687927565664, -99080886311605648, 55251494823205528], [0, 0, 0, -29857977746082792, -82797457415238112, -162502707078338784, -169109386844967264, -96696770918594272, -33366537752742420], [0, 0, 0, -1794629732886207488, -592432825095451008, 590463966838091392, 627819297551928576, -478284838670523520, -1595538146132896256], [0, 0, 0, -5150934799123935232, -366778142283162560, 48222641836165480, -470239959835114624, 733264350254709376, 5542863995309676544]]
def bk14 : List Vec := [[0, 0, 0, -3712172127969280, 5667462772246900, 8670166815993791, 8503948566433413, 3579088768307728, -3098700078496009], [0, 0, 0, 1009910549966665, -3037668742538242, -11307389676582464, 11991177942618434, 3259151579804838, -1731254278610877], [0, 0, 0, 81910392568657872, 38283922346946904, 822968063061581, 3549816706134158, -21830723293442824, -41276708242427184], [0, 0, 0, -83734321695695040, 161350142682170720, -74500859745516544, 39848373797583264, -184625636455904864, 83074913060681040], [0, 0, 0, -833392039163347072, -398920165598052480, -168049172613737440, -238688297285915680, -707395175776733312, -1673543049847625216]]
def bk15 : List Vec := [[0, 0, 0, 0, -6866775340489510, 25505659128560008, -16997807954179048, 1177043918313842], [0, 0, 0, 0, -204789290449443104, -15368017027273998, 52499968055898456, -103552866094353568], [0, 0, 0, 0, 128299267210485232, 171683203942124960, 193234527313057632, -181240177074050976], [0, 0, 0, 0, -205722913316953664, 249055684248704032, 499988965740743104, 623370116303408640]]

def data : Sphere.Cert := ⟨⟨⟨218175197339550563560200168566544427721992276, 1565439959303780795448812782093275616, [], [(1, 1575524674711964540631072883523547299840), (2, 169814701708380906435712342225321984), (3, 551405132608005416598949474981499633664), (4, 6248265646815912137477648952590336), (5, 218608556263410821337246249529638912), (6, 3223607024734964746805118500864), (7, 17422192668997205427077775360), (8, 65727864080528362700800), (9, 20957966664759058859294720), (10, 1974390274383366848512), (11, 5657264206857189534273110016)], []⟩, [(0,0,bk1), (0,1,bk2), (0,2,bk3), (0,3,bk4), (0,4,bk5), (1,0,bk6), (1,1,bk7), (1,2,bk8), (1,3,bk9), (2,0,bk10), (2,1,bk11), (2,2,bk12), (3,0,bk13), (3,1,bk14), (4,0,bk15)], []⟩, [⟨11, 9, 27, [11], [(0,0,bk0)]⟩], [-5812061831060453606666224897067973674532864, -9023634890547075890110722463720024594972672, -129415337388640584906819858368916476657664, -97759402437078756112581627018368465764352, -46210944894146078694092504714145913896960, 20715509569397528274102812576308531298304, 13382798611553284327438238611674343931904, -87186575410549263358101055417495721082880, -324494774316237558831914009533504506822656, 0, 0, 0]⟩

def sliceA (a : ℕ) :=
(allowed 11 6).all fun b =>
    if a ≤ b then (allowed 11 6).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ 11+t ∧ 3*11+t ≤ 22+a+b+c then decide (Sphere.sym 22 11 5030 data a b c t ≤ data.p.slack*3)
        else true
      else true
    else true

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch0 : [11, 0, 1].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch1 : [2, 3].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch2 : [4, 5].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch3 : [6, 7].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch4 : [8].all sliceA = true := by decide +kernel

open MomentCuts

theorem solution : CWBounds.UpperBound 22 6 11 5029 := by
  apply Sphere.proof 5029 data
  · simp [data,Hole.good]
  change ([11, 0, 1] ++ [2, 3] ++ [4, 5] ++ [6, 7] ++ [8]).all sliceA = true
  rw [List.all_append, List.all_append, List.all_append, List.all_append, ch0, ch1, ch2, ch3, ch4]
  rfl
#print axioms solution
