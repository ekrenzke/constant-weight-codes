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

lemma boundary (hc : IsCode n d w C) (J : Finset (Fin n)) (hj : J.card = j)
    (l q : ℕ) (distJ : w+j = 2*l+d/2)
    (cap : j < (q+1)*(j-l) ∨ n-j < (q+1)*(w-l)) :
    (C.filter (fun Z => I J Z = l)).card ≤ q := by
  let B := C.filter (fun Z => I J Z = l)
  have pair (X) (hx : X ∈ B) (Y) (hy : Y ∈ B) (ne : X ≠ Y) :
      Disjoint (J \ X) (J \ Y) ∧ Disjoint (X \ J) (Y \ J) := by
    obtain ⟨ux,ex⟩ := mem_filter.mp hx
    obtain ⟨uy,ey⟩ := mem_filter.mp hy
    have h := Dbound hc ux uy ne
    rw [← dist (hc.1 X ux)] at h
    have a := (compute J X Y 0).2.2.2
    have u : I J (X ∩ Y) ≤ I X Y := card_le_card inter_subset_right
    have v : I X Y ≤ w := (card_le_card inter_subset_left).trans_eq (hc.1 X ux)
    have e1 : I J (X ∩ Y) = I X Y := by omega
    have e2 : (J ∩ X ∪ J ∩ Y).card = J.card := by
      have p := card_union_add_card_inter (J ∩ X) (J ∩ Y)
      rw [show (J ∩ X) ∩ (J ∩ Y) = J ∩ (X ∩ Y) by ext;simp;tauto] at p
      unfold I at *;omega
    have k := eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) e2.ge
    have t := eq_of_subset_of_card_le inter_subset_right e1.ge
    constructor
    · rw [disjoint_left]; intro z hz h'
      have m := (mem_sdiff.mp hz).1
      rw [← k] at m
      simp only [mem_union,mem_inter,mem_sdiff] at *;tauto
    · rw [disjoint_left];intro z hz h'
      have m := mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp h').1⟩
      rw [← t] at m
      exact (mem_sdiff.mp hz).2 (mem_inter.mp m).1
  by_contra! b
  rcases cap with c | c
  · have a := packMarks J B (fun X => J \ X) (j-l) (fun _ _ => sdiff_subset)
      (fun X hx => by
        have z := card_sdiff_add_card_inter J X
        have y := (mem_filter.mp hx).2;unfold I at y;omega)
      (fun X hx Y hy h => (pair X hx Y hy h).1)
    rw [hj] at a
    exact c.not_ge ((Nat.mul_le_mul_right _ b).trans a)
  · have a := packMarks (univ \ J) B (fun X => X \ J) (w-l)
      (fun X _ => by intro x; simp)
      (fun X hx => by
        have z := card_sdiff_add_card_inter X J
        rw [inter_comm,hc.1 X (mem_filter.mp hx).1] at z
        have y := (mem_filter.mp hx).2;unfold I at y;omega)
      (fun X hx Y hy h => (pair X hx Y hy h).2)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hj] at a
    exact c.not_ge ((Nat.mul_le_mul_right _ b).trans a)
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
  (∀ l ∈ h.ls, l ≤ w ∧ l ≤ h.j ∧ h.l < l) ∧
  h.l ≤ w ∧ h.l ≤ h.j ∧ w+h.j = 2*h.l+d/2 ∧
  (h.j < (h.q+1)*(h.j-h.l) ∨ n-h.j < (h.q+1)*(w-h.l))

def score (h : Hole) (i : ℕ) : ℤ := (if i = h.l then 1 else 0) + (if i ∈ h.ls then h.q else 0 : ℤ)

lemma sumScore (hc : IsCode n d w C) (h : Hole) (ok : h.good n w d)
    (J : Finset (Fin n)) (hj : J ∈ subs n h.j) :
    (∑ Z ∈ C, score h (I J Z)) ≤ h.q := by
  have hh := (mem_powersetCard.mp hj).2
  obtain ⟨_,ls,_,_,e,p⟩ := ok
  by_cases k : ∃ Z ∈ C, I J Z ∈ h.ls
  · obtain ⟨Z,hz,z⟩ := k
    have l := (ls _ z).2.2
    rw [sum_eq_single_of_mem Z hz]
    · simp [score,z,l.ne']
    intro W hw ne
    have lt : I J W < h.l := by
      have b := Dbound hc hw hz ne
      rw [← dist (hc.1 W hw)] at b
      have a := (compute J W Z 0).2.2.2
      have u : I J (W ∩ Z) ≤ I W Z := card_le_card inter_subset_right
      have v : I W Z ≤ w := (card_le_card inter_subset_left).trans_eq (hc.1 W hw)
      omega
    have nf : I J W ∉ h.ls := fun a => lt.asymm (ls _ a).2.2
    simp [score,lt.ne,nf]
  push Not at k
  have u (Z) (hz : Z ∈ C) : score h (I J Z) = if I J Z = h.l then (1:ℤ) else 0 := by
    simp [score,k Z hz]
  rw [sum_congr rfl u,← sum_filter]
  simpa using (Int.ofNat_le.mpr (boundary hc J hh h.l h.q e p))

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

def bk0 : List Vec := [[749286753527982080, 2874534238057820672, 2133400178385661952, -3257216852769154048, -1706861376368670464, -1309054644529201152, 15739926615230412, 0, 0, 0, 0], [62635591746873648, 574714977566481792, -117751583208844640, -3806165172403144704, 9354420999002429440, -1609863709414324480, 891766605917849728, 0, 0, 0, 0], [799371471517328256, -679145898601518336, -5735212698040416256, 9730886603072198656, -2004792764157969152, -31924398522057781248, 4555028640800846848, 0, 0, 0, 0], [181097365777323196416, 488686895595463507968, -406242291271779942400, 143644151515492417536, 47450788029855080448, 94253964730004881408, -95809526019326967808, 0, 0, 0, 0], [2822283843832229920768, -875816052238832369664, 206896718841324077056, -23962261257348308992, 34033768351420723200, 44863916463185149952, 15234781923515807744, 0, 0, 0, 0], [-232893666992259465216, -811781517795450028032, 522962318157938032640, -201893490768644571136, 523060733339227389952, -1341389390408140718080, -8161456441581534969856, 0, 0, 0, 0]]
def bk1 : List Vec := [[25591482266355736, -857055146274212864, 26324442569181540352, 26050868245682892800, 0, -59945144121763610624, -10224535879607007232, 0, 0, 0, -23347672995628456], [91975225046836330496, -404225333229119668224, 817990000865891581952, 682759123378007048192, 0, 947788621372279750656, -1677033572438054535168, 0, 0, 0, -1697015975721975808], [74626892635872048447488, 13216777525328665903104, 429513158134721609728, -1447174879484746137600, 0, -627028681011195412480, 172555832247297867776, 0, 0, 0, 507943896411777204224], [-2918191488417678229504, 16421797205293605584896, 2067392196903780483072, -611930543615627886592, 0, 892780642990136885248, -2854488268629643624448, 0, 0, 0, 21926977065080459264], [-36958773273883972730880, -15129611775855078408192, -4313734711801386893312, -854863908950030548992, 0, -2906364348716843794432, -8368348591391069175808, 0, 0, 0, 5824108608538389491220480]]
def bk2 : List Vec := [[7632912465246, 246220557032740384, 178989364995815488, 2440755495745063424, 3249843669366504960, 364743971159263168, 861957597483314560], [-21570848210360803000320, -3439402757204668317696, -261224606943161319424, 282195837898262183936, 31703301282887860224, 14822153973153257472, 112029444876369461248], [8956361099814710272, -31819305907990007808, -414268208652140150784, -295709861753693208576, 79472127333085003776, 442749284952345804800, 445471391496558739456], [-573361465906144542720, 3547232450538822959104, 630378222786242019328, -278449431651021783040, -291920832990457200640, -46542493411710181376, 764622269304671174656], [-47365894800819986432, 302699895723013570560, -571340616900946100224, -158198502836372701184, 338166796540184690688, 211597462232568856576, -884394939821577732096]]
def bk3 : List Vec := [[-30602837638178, -151241777561776288, 508529019447262976, -602223984900843904, -295925169558494464, 921185665678939776, -197707403511849280], [148389072206852, 102154377679998176, 137674515709257088, 803348427877692416, 1061117764488473216, 766619217332875392, -187383167800808640], [-1881636916161840676864, -643773146218292969472, -41427722926594777088, 75634406045376806912, 28072177370035949568, -23699163848336539648, 3380408633880821248], [-11028793179431335936, 32681199543191187456, -98760313548396003328, -45672149020984745984, 18471144352569536512, 38002243997801701376, 9514053851596681216], [-144376525681774477312, 411691439510024159232, 147636412817013407744, 1715401427306771968, -39942443187843334144, -9546545990719195136, 74906909203639304192], [-11059088631059349504, 32219872729026961408, -13422686208120492032, -9706003355538573312, -1955821315218476288, -32234702346965078016, -176870760458964959232]]
def bk4 : List Vec := [[81106823028822, 146770171992019232, 556607370027155328, 631971778078695040, 584918711479270528, 527826684320931328, -33974991785090920], [7966389715135883264, -20131716812106600448, -10221361527925557248, -3380157131567873024, 6648264881229252608, 14568749368248145920, 23515258678377213952], [-177711848299154243584, -24143896660481163264, -11166939659298516992, -3302860993899744768, 7343688608694538240, 15772377470384957440, 22357892782927327232], [-1875400978244372224, 63961454761410568192, 6934900235493013504, -6778634720376870912, -6140050818261185536, -6125027114140916736, 62964223807231008768]]
def bk5 : List Vec := [[1696480238158, 2377938351259231, 6408755792658177, 14033496101663832, 26216851884983200, 29616581145093836, 50884771218152736], [-42187645393002, 149715266873537088, 139080056328141792, 86105349956174208, 35845354250647652, 35543432823197544, -87415743687695536], [-27414069889334726656, 1106943357191770240, -172368526644445664, -32131310482709568, -55388315157110200, -1590249095703386368, 933868705330322432], [378129694330312640, 2468716571350897664, -377238257564821888, -68366994705454328, -122142950204825360, -3536598622355404800, 2072331656517620480]]
def bk6 : List Vec := [[-422891850012, 2981642222397455, 3350797058540767, 2966426533100887, 3160861692968620, 3742558646197354], [-7326473725751828480, -259178242702846304, -24524554593589732, -63175400812676768, 143368548733676464, 156602040978725440], [-47000120587119704, 762978629248611584, 72128351421497808, 185984089238654944, -422141103299736576, -463323436726755840]]
def bk7 : List Vec := [[0, 328894073261565888, -78470174018953712, -2763117623907482, -14651973963768532]]
def bk8 : List Vec := [[0, -8606983483606465249280, -772464287190978527232, 429727160200580235264, 108984886587548385280, 122140383489626308608, 136216622951407140864], [0, -1064504272174585088, -72520014271179128832, -2069637749963575040, -194762306224146677760, -577120927921191452672, 201326434691960700928], [0, -80301334372418355200, 1229356125455779102720, 755559503213747896320, -5512952543286423552, -246180144859452407808, -260861182734110425088], [0, -45063950629520367616, 596502706005167177728, -315078490903973986304, -457734771027433947136, 565176622130667454464, 1388710295457509146624]]
def bk9 : List Vec := [[0, -51229063082726616, -48691811972388304, -562864636490836864, -399304950007795776, -1018584597549894912, -9733617226762406], [0, -1382465457988146432, 1119760611045064704, 3056502396813120000, 8908699876152222720, -5117064662632573952, -5056967106474152960], [0, -9947038051407351808, -206435573691481784320, -91885094118352699392, -19592348891996659712, 70780198975495356416, -204664809435132067840], [0, -1315511403227155267584, -227093867612537487360, 43515557107918716928, 2496287586740715008, 49220048770631450624, 290241202867661307904], [0, -43957260654692769792, 104725119282489606144, 82158369189765693440, -120942867955986956288, 445610511148487616, -128648299760305799168]]
def bk10 : List Vec := [[0, -46721213304857344, 130275015109686304, 183044106348564928, 229440954117407968, 121240610513239840, -18099066730646888], [0, 8470228655898271744, -12903194834841729024, 15300082230407645184, -8851853797379429376, 10265700389156741120, -3451635507052594688], [0, -109298480309358493696, -58852586380277080064, 3707052075852258304, 4529286482951930368, 850945713857588992, -40860501489776771072], [0, -13622517072423127040, -14533305173776171008, -9245070832148463616, 2484082983479854080, 28191689411254579200, 57395570009151692800]]
def bk11 : List Vec := [[0, -22189011738248720, -51042800872884072, -35968688128482728, -35856949441642412, -34468081656894532, -17119323725145718], [0, 8389159959929268224, 90041759249128112, 354799155401893312, -1975998319372431872, -3072115036992836096, -1563241003098433024], [0, -4085636302507912192, 9061154496123208704, 154924937216262848, -621624518967980288, -3357999626772963840, -13983587147205419008]]
def bk12 : List Vec := [[0, 446860167162747, 3205988505932614, 2698396412074204, 2524561628167774, 3213809890821265, 1860015951414368], [0, 2190582896188883200, -728591945739372672, 38546173138351632, 216320800228665728, -577738469298294656, 1378260612465481216]]
def bk13 : List Vec := [[0, 282068869484430912, 2359422009589828, -27979925298687112, 31633090128839556, -73785095347567744]]
def bk14 : List Vec := [[0, 0, -4898388657381028, 2354147469780151]]
def bk15 : List Vec := [[0, 0, -391530139735782656, -375530548446555776, -1565521731322676224, -1852136611349010176, 654611506207493888], [0, 0, -135589502052404969472, 58382960576632602624, 43105863653136433152, -30861458135421939712, -31834548397341589504], [0, 0, -133323090538976165888, -230214803012058841088, -49083511686090326016, 107501886262185934848, -25031372360426184704], [0, 0, -77004664482456584192, 42478521230775779328, 43362485426416926720, 100711448341958819840, 366963621884566896640]]
def bk16 : List Vec := [[0, 0, -246929392873638976, 150685945700269600, 171221120581826720, -157640447134218816, 120696488876685760], [0, 0, -86846312640234704, -425741634241884160, -661487603740379264, -909513611788972416, 104335179670043344], [0, 0, -46341331541662670848, -36068622716885856256, -10299799057535934464, 29130041814086238208, 2880064017657873920], [0, 0, -34319604392129896448, 12333269268937228288, 8653972197301406720, -23547451497343344640, -128642872415782830080]]
def bk17 : List Vec := [[0, 0, 41081324433444704, 27261467748092972, 12890145601876884, -3864575326282356, -16458198485858398], [0, 0, 3587965559386579968, -138116082950211296, 5722976217625424896, 1693251176081292032, 12811817177105594368]]
def bk18 : List Vec := [[0, 0, -4561932375496813, -2670028219549452, -3487032106445896, -3173171289517504, -2647362301050440]]
def bk19 : List Vec := [[0, 0, 10776185259644736, 2831789851319838, -5010255020962824]]
def bk20 : List Vec := [[0, 0, 0, -191918715728380992, -735531227153447936, -622696563200906752, 267704781514870816], [0, 0, 0, -119508553162901012480, -3169556593648268800, 41929176758969262080, 3144950824000905728], [0, 0, 0, -17102208972473233408, -6433912604256164864, -40006468355767721984, -122995442143177998336]]
def bk21 : List Vec := [[0, 0, 0, -3058816884413609472, 1436482753037318656, 14354537049888466944, 19607353808177889280], [0, 0, 0, -6800235509209356288, -5499053269410099200, -1153002172385304832, 186125696705037344]]
def bk22 : List Vec := [[0, 0, 0, -11509869293603320, -4974405118281996, -3103144953914398, 1780488061099576], [0, 0, 0, 155044211479702528, -485089304363258752, -533028668594260544, -1281984070939307776]]
def bk23 : List Vec := [[0, 0, 0, 34442545495186792, -22122739617460720, 14465044685845284, 114960599590313264]]
def bk24 : List Vec := [[0, 0, 0, 0, -11304479427610849280, 20036986103664181248, 63687068034812624896]]
def bk25 : List Vec := [[0, 0, 0, 0, -793628071627649664, -3864982438367065600, -3692136398204272128]]
def bk26 : List Vec := [[0, 0, 0, 0, -211872388587081, 694594813635842, -1877067171210656]]
def bk27 : List Vec := [[0, 0, 0, 0, 0, 13667109848445751296]]

def data : Sphere.Cert := ⟨⟨⟨6463605494326745649637515222895039680430428672, 1380465051663848784462786666526849705984, [(101104800057605982072756192870758931759104, ⟨4, 1, 1, 0, 27⟩)], [(1, 4668072476473366897778202821757717446656), (2, 165378746247842603405224517709925974016), (3, 17866124932605277829649130946827915362304), (4, 28844098621176989511205587190284288), (5, 33651263891330668607006876631040), (6, 5423846826464438773788704768), (7, 22756711741916210480021504), (8, 719523269924771264987136), (9, 292096522268391151501312), (10, 2015369341173702590464)], []⟩, [(0,0,bk1), (0,1,bk2), (0,2,bk3), (0,3,bk4), (0,4,bk5), (0,5,bk6), (0,6,bk7), (1,0,bk8), (1,1,bk9), (1,2,bk10), (1,3,bk11), (1,4,bk12), (1,5,bk13), (1,7,bk14), (2,0,bk15), (2,1,bk16), (2,2,bk17), (2,3,bk18), (2,6,bk19), (3,0,bk20), (3,1,bk21), (3,2,bk22), (3,4,bk23), (4,0,bk24), (4,1,bk25), (4,3,bk26), (5,0,bk27)], []⟩, [⟨6, 6, 4, [], [(0,0,bk0)]⟩], [-160138639641277941149464058399538369905295360, -69396571726752401084936430124566140323627008, -15149775613881393053530133918178282028662784, 402348955583270296241958264872249849806848, 2956230011188455638666939494210647927816192, -7975638316656789443856041108003589036441600, -15435945490815625581626215812132056640520192, 0, 0, 0, 0]⟩

def sliceA (a : ℕ) :=
(allowed 10 8).all fun b =>
    if a ≤ b then (allowed 10 8).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ 10+t ∧ 3*10+t ≤ 25+a+b+c then decide (Sphere.sym 25 10 2329 data a b c t ≤ data.p.slack*3)
        else true
      else true
    else true

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch0 : [10, 0, 1].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch1 : [2, 3].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch2 : [4, 5].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch3 : [6].all sliceA = true := by decide +kernel

open MomentCuts

theorem solution : CWBounds.UpperBound 25 8 10 2328 := by
  apply Sphere.proof 2328 data
  · simp [data,Hole.good]
  change ([10, 0, 1] ++ [2, 3] ++ [4, 5] ++ [6]).all sliceA = true
  rw [List.all_append, List.all_append, List.all_append, ch0, ch1, ch2, ch3]
  rfl
#print axioms solution
