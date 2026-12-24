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

structure Hole where
  j : ℕ
  ls : List ℕ
  vs : Blocks

def Hole.good (w d : ℕ) (h : Hole) := h.ls.Nodup ∧
  ∀ l ∈ h.ls, l ≤ w ∧ l ≤ h.j ∧ w+h.j < 2*l+d/2

def near (n w a b c t : ℕ) (h : Hole) :=
  nearSum n w h.j (min a b) (max a b) c t h.vs h.ls

lemma near_eq (h : Hole) (ok : h.good w d)
    (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) :
    near n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) h =
      ∑ J ∈ subs n h.j, if I J Z ∈ h.ls then GramJ w h.j h.vs J X Y else 0 := by
  have p : ∀ l ∈ h.ls, l ≤ w ∧ l ≤ h.j := fun l hl => ⟨(ok.2 l hl).1,(ok.2 l hl).2.1⟩
  rw [near]
  rcases le_total (I Z X) (I Z Y) with b|b
  · rw [min_eq_left b,max_eq_right b]; exact nearSum_eq _ ok.1 p _ hz hx hy
  rw [min_eq_right b,max_eq_left b]
  have e : I X Y = I Y X := by rw [I,I,inter_comm]
  rw [e,inter_comm X Y,nearSum_eq _ ok.1 p _ hz hy hx]
  exact sum_congr rfl fun J _ => by rw [GramJ,GramJ,hg_sw,e,inter_comm X Y]

def farPair (n w j a : ℕ) (vs : Blocks) := both n w w a j (fun x y t => hg n w j a x y t vs)

def holeOff (n w a b c t : ℕ) (h : Hole) :=
  (if c=w then farPair n w h.j a h.vs else 0) - near n w a b c t h

lemma hole_nn (hc : IsCode n d w C) (h : Hole) (ok : h.good w d) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C,
      holeOff n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) h := by
  have p (Z X) (hz : Z ∈ C) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then farPair n w h.j (I Z X) h.vs else 0) =
      ∑ J ∈ subs n h.j, GramJ w h.j h.vs J Z X := by
    rw [sum_eq_single_of_mem X hx]
    · rw [ite_eq_left ((diag (hc.1 X hx) (hc.1 X hx)).mpr rfl)]
      have e := both_eq univ Z X h.j (fun a b t => hg n w h.j (I Z X) a b t h.vs)
      simp only [I,univ_inter,card_univ,Fintype.card_fin,hc.1 Z hz,hc.1 X hx] at e
      exact e.symm
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [holeOff,sum_sub_distrib]
  rw [sub_nonneg]
  have u := sum_le_sum (s:=subs n h.j) (fun J hj => near_nn hc h.ls (fun l hl => (ok.2 l hl).2.2) h.vs J hj)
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

lemma holes_nn (hc : IsCode n d w C) (hs : List Hole) (ok : ∀ h ∈ hs, h.good w d) :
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

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (ok : ∀ h ∈ s.hs, h.good w d) :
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

lemma reject (s : Cert) (ok : ∀ h ∈ s.hs, h.good w d) (hc : IsCode n d w C) (hne : 0 < C.card)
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

theorem proof {n d w : ℕ} (u : ℕ) (s : Cert) (ok : ∀ h ∈ s.hs, h.good w d) (ck : check n d w (u+1) s) :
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

def bk0 : List Vec := [[-129156342794093376, -65703751070514376, 51006070847412024, 154092659827116576, -650930200800897280, 1322209233352097024, -302826258028012480, 60869232228813648, 51135849287365856, 51006070847412024], [-190377044677085184, 351243994013389312, -144704683307556288, 271475873513513920, -472921781669028736, -299916302223169920, -71052852240384624, -172133494849776512, -145065588721337728, -144704683307556288], [-369676239522952448, -606931699046108928, -243936260248398112, 499167179919097216, 137414079740841952, -97906033231755616, -76064869203185312, -261663347998766976, -244169511396540256, -243936260248398112], [-2298593704106701568, 2442095897898031616, -1167489457580322304, -1199019833144954368, 2869898478119795200, 323469976056694784, -4410385519605794816, 46634463189792512, -1151514154345005056, -1167489457580322304], [-112227062990260502528, 903738223125088256, 13202227368067538944, -4654898734435551232, 1197903505746960384, -9346501439018209280, 18774272538972282880, 14940395740636526592, 13225091947636557824, 13202227368067538944], [133791968800273399808, -39929166508784508928, 40276785084878856192, 43786966220826984448, -198572357091088531456, 84368822335702925312, 733717422437923291136, -3450166568095217876992, 487077680703286018048000, 40276785084878856192], [245327298645256208384, -69546061808509779968, 73788900341365735424, 77234170343587594240, -363186705380562042880, 160246159065008898048, 1362012489420939198464, 5447083712029096148992, 110184752590539358208, 73788900341365735424], [-59167417670298877952, 197017912376645091328, -20238198365770625024, -168614020481657372672, 130532669126436896768, 235348094409565044736, 500774940641897545728, -129856962817662763008, -21670493013169963008, -20238198365770625024]]
def bk1 : List Vec := [[-19646752285407048, 6054595428106440, -55277471567865352, -77121644888176160, -66503245620722944, 9079732530228146, -2778712117975224, 0, 0, 0], [32328966092432920, 190733864501584256, 127855367213207024, -58026880903475704, -48926739450443632, -129883776540228048, 626654591471313, 0, 0, 0], [598360197676225664, -375685742739561408, -178600324236024576, 53700734806899056, -195653458635348352, -529015907441078656, -32787615410797568, 0, 0, 0], [1573129830693160704, 777115689464326784, -290512293342093120, -137799777998025344, 174239304809495040, 1243025399741095680, 65936466072782488, 0, 0, 0], [4828199964028320768, -30298008890575421440, 21512929378941272064, -28584041665999269888, -5964205995042875392, -5210730130655803392, 390934471865962397696, 0, 0, 0]]
def bk2 : List Vec := [[7555636901531180, -10033254927073870, 1962685185151522, -4452286814821434, 9480396510064298, -1190109345779392, -1617050840056942, 0, 0, 0], [662491554011214, -339985618826477, -3579507053383676, 4471679555916842, 1673534776130382, -3672820485710794, 1062980718268479, 0, 0, 0], [-18112890821022084, 1143016375319968, 24491782059576984, 11928781152145438, 13542026857131772, -9084431763208872, -8761658288915085, 0, 0, 0], [1057397509128656256, 850649330554149248, 584961290686891776, 350588475528435712, 140263109730881728, 81718539758813712, 169568176807076320, 0, 0, 0], [-2541901685564870656, -2512195653891270144, 4730049449159438336, -2192403513010992640, 87849947203422528, -2335966199391874048, 17722094635252711424, 0, 0, 0], [-1610472353891113984, -82188738718966448, -1722833094212035328, 3435886524519872512, 4472367331426972672, 8105928367553817600, 1688518027640378112, 0, 0, 0]]
def bk3 : List Vec := [[0, 60148004804317360, 31165914398130996, 5492654020750700, -145727595157053696, 418448417004014016, -170489177124384448, 0, 0, 0], [0, 11933226539573574, 65167092801297680, 68196295466574168, 38008369971103560, 7060904520145063, 3161997940184528, 0, 0, 0], [0, 56496877515098736, -197716957430016160, 102411230563378384, 131643026906959984, 41794922575935976, -22853933945554416, 0, 0, 0], [0, 748557024861309184, -39841356096664752, 214820033440672416, -470699213686207104, -350962356023781440, -195339827786141472, 0, 0, 0], [0, 39122919518030503936, 12481787109729054720, -37400919896756871168, 30274521965645201408, 10419252853337505792, 14574697179306160128, 0, 0, 0], [0, -35673860555827216384, 52111351301858951168, -88311757208147148800, 130592517813108129792, -103880405673648832512, -372494052115192610816, 0, 0, 0]]
def bk4 : List Vec := [[0, -1694238312132108, 7243447034092390, -7352957729476694, -71759698488962, 2829634538680202, -730531166370218, 0, 0, 0], [0, 52153208987587008, 17380821492432640, 5631958908340477, -43653940477188440, 8706466795800379, 32708052984735972, 0, 0, 0], [0, -24594814875269512, -11404867583198752, -9205649256126148, -35235526844245516, -9720851749977698, 2422492333262356, 0, 0, 0], [0, 134399199552028416, 83653726389763632, -34003974235452376, -49800559927844632, -286084650758482112, -243212740662387456, 0, 0, 0], [0, 5675257544394339328, -6904545593126646784, 9063646071045936128, -16199111538525290496, 34471613564778962944, -37736985167661973504, 0, 0, 0]]
def bk5 : List Vec := [[0, 0, 30390597149431248, -65286693037745856, -31786682159087616, 27398765519963784, -2704834764414544, 0, 0, 0], [0, 0, 24690959231906612, 31727668413725196, 154378267630680000, 220079502155273952, -73308656792406320, 0, 0, 0], [0, 0, -365327938860195584, -161394694902063456, -60869319587978792, -116071271910292944, -669535967541311104, 0, 0, 0], [0, 0, -10806923498901428224, -3908343981685432832, 295978041433777344, 3627835325014714880, 6183019031108101120, 0, 0, 0]]
def bk6 : List Vec := [[543898259595885888, -22803054559124271104, 2042359266123391232, 0, 4108056297668176384, 15455871198192320512, 0, 0, 0, 16235005167824638], [4903083578469273042944, -715101699984991191040, 798833701781625503744, 0, 923313224109870022656, -1578553043872557301760, 0, 0, 0, 6325997099921115136], [808892015704607424512, 849915429427109036032, -1630442568655571255296, 0, 162862253301027176448, 1397628234294834757632, 0, 0, 0, 3274329555094482432], [-6885037153100492701696, -1112533845268183515136, -463667948862892474368, 0, -1103659203260523741184, -5346971396251409448960, 0, 0, 0, 4095998796302855148929024]]
def bk7 : List Vec := [[1082464044264609152, 2744435417690419712, 758345531004408960, 455135025139654592, -3702250937493051904, -2839668872554752512], [-284617581714902752, -43284888103059996672, -47946910691741147136, 72085488574328307712, -67360882565720391680, 44630037255658741760], [-18188004743187492864, 123115553402445152256, -187621015224896225280, 34420920969741479936, 72993824115689971712, -27701124647449325568], [-232626272652461965312, 329584012323705651200, 54671730136014667776, -229061550010194919424, -191653026626861858816, 457611871084184207360], [-1802134299214316568576, -243635329211672887296, 109990102089251258368, 229924524800851738624, -126271725826098069504, -691573656786884231168]]
def bk8 : List Vec := [[83015856467163808, -79333145262608752, -99130514362127472, -44631074045339376, -4313335371235610, 7943130424481759], [324473483895371392, 290037714068799232, -246653112862740960, 418599247158979328, 225775544444122528, -1097968925165872000], [-8573827349036507136, 21304714796003262464, -25092690509336399872, 2870084086581541888, 13233568205097732096, 12546450232714614784], [-52901698131962560512, -62691730681496141824, -11765418718099464192, 33522499691243130880, 44331346526498349056, -7654825359389702144]]
def bk9 : List Vec := [[-3244559298538124, 5254752721284736, -13431760399893936, -1498028431805518, 10587142637806184, 1853793723532880], [1495196101789520, -40733940702106032, -43417763346827744, -49624731021888272, -40007709345343072, -8118966287906886], [542971413577849472, 251130352821513632, -58611318092939888, -98736764476486928, -29312118659084164, -98585422066230880], [6174151277742891008, -5468083908537134080, 868015973752370560, -1018212538554139648, 2067488277454612480, 19964846262285541376]]
def bk10 : List Vec := [[1053159497629070, 1462514737289190, 1122192542890361, -622069772069382, -3800063372422270, -3218328146110964], [626031229590660224, -62925738107990312, 414561212351252608, 56549856756174640, -769390506755908864, 1218350946915750400]]
def bk11 : List Vec := [[0, -319436678650781632, -7019990376800351232, 1431986041176664576, 4958150987822265344, 91771221015464768], [0, 30582801747253727232, 15078698843745325056, -26393977670220554240, 29787711255123771392, 62388044298812325888], [0, 248064039011583983616, -397563259245636681728, 150529188357688164352, -596359145610341384192, 322906121328673357824], [0, -1368191609595455078400, -14467189925704769536, 47366523307380523008, -136366063360768114688, 759336240778748493824]]
def bk12 : List Vec := [[0, -143991677431043632, -16803953917283650, -473348072167161792, -237496998102353120, -6025952670562630], [0, -117685568813971088, -2595323046958651392, -2678756444173593600, 5531586183111579648, 2457124636626826240], [0, -7663830917853289472, 16358371344656504832, -5876786140083809280, 15840176623091441664, -25155600211774390272], [0, -2416801589074563072, 61568993295357640704, -5069065594474733568, 6050739946080266240, 45768139442723078144], [0, -197080765655917494272, -24927494155498074112, 60395857934564851712, 122264160815613152, 29799471999218184192]]
def bk13 : List Vec := [[0, -112887335733925808, -147336228429878272, -167591239481940384, -190451610895195712, -168545359576328352], [0, 18676766070374674432, 3361549995938903552, -4535813008185394688, -10136003037397710848, 515779081305590336]]
def bk14 : List Vec := [[0, 1176182489307011072, 552234109440953408, -112709380161937040, -3044529149007789056, -6247910437167321088]]
def bk15 : List Vec := [[0, 0, -2785108608807092224, 668584523371249408, 5005385211708331008, 2228799695674719744], [0, 0, -129111355642943422464, -118572630010403995648, -171500144199498104832, 259382197479827603456]]
def bk16 : List Vec := [[0, 0, -5373564745436126, -387300060779333248, -381220331956667584, 45877847698984168], [0, 0, 51684312021518680064, 3107642527247126528, 2465323392868202496, 52773847516773957632]]
def bk17 : List Vec := [[0, 0, 5110679010365967360, 4570554021940402176, 883941001808853888, 7736732686967359488]]
def bk18 : List Vec := [[0, 0, 0, -315939511619005056, -21253310377185388, 253344711426728384], [0, 0, 0, -42494543241095053312, -53534985728210362368, -57484921724904931328]]
def bk19 : List Vec := [[0, 0, 0, -6710885300426664960, -11950268631947239424, -10581994342176557056], [0, 0, 0, 13903163410463946752, 2566593001919581696, -11715562000293761024]]
def bk20 : List Vec := [[0, 0, 0, 1284115516120308480, 2260049006317227008, 3208171948690522112]]
def bk21 : List Vec := [[0, 0, 0, 0, -14192239905557071872, 43663695075801161728]]
def bk22 : List Vec := [[0, 0, 0, 0, -4536169895234520576, -168636694256142464]]
def bk23 : List Vec := [[0, 0, 0, 0, -83706948136476800, 243209075970716480]]

def data : Sphere.Cert := ⟨⟨⟨2748524807355032441497607385868311069649451378, 319236528389621724915723570565193684192, [(6196213870170566727902949053664406987079680, ⟨5, 0, 1, 0, 4⟩)], [(1, 345430999840133882792099110731800117248), (2, 18611938386253107292244569210050576384), (3, 36607645732690512778464299001938182144), (4, 128694562069836729313845089140736), (5, 1076565272213579576586706878464), (6, 663407911545678886709755904), (7, 1850750441302584452972544), (8, 345184100952048706519040), (9, 3762909300559705538560)], []⟩, [(0,0,bk6), (0,1,bk7), (0,2,bk8), (0,3,bk9), (0,4,bk10), (1,0,bk11), (1,1,bk12), (1,2,bk13), (1,3,bk14), (2,0,bk15), (2,1,bk16), (2,2,bk17), (3,0,bk18), (3,1,bk19), (3,2,bk20), (4,0,bk21), (4,1,bk22), (4,3,bk23)], []⟩, [⟨8, [7, 8], [(0,0,bk0), (0,1,bk1), (0,2,bk2), (1,0,bk3), (1,1,bk4), (2,0,bk5)]⟩], [-16258203313953105476918362114371904816021504, -1822059701136290481629063444388100593156096, -722783082379496032621322443810601636462592, -252758547632286826494238737840841833840640, -2319516622172765426970877508686786078965760, 610635104161551330159412404362435822092288, 0, 0, 0, 0]⟩

def sliceA (a : ℕ) :=
(allowed 9 8).all fun b =>
    if a ≤ b then (allowed 9 8).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ 9+t ∧ 3*9+t ≤ 28+a+b+c then decide (Sphere.sym 28 9 3753 data a b c t ≤ data.p.slack*3)
        else true
      else true
    else true

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch0 : [9, 0, 1].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch1 : [2, 3].all sliceA = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 600000000

theorem ch2 : [4, 5].all sliceA = true := by decide +kernel

open MomentCuts

theorem solution : CWBounds.UpperBound 28 8 9 3752 := by
  apply Sphere.proof 3752 data
  · simp [data,Hole.good]
  change ([9, 0, 1] ++ [2, 3] ++ [4, 5]).all sliceA = true
  rw [List.all_append, List.all_append, ch0, ch1, ch2]
  rfl
#print axioms solution
