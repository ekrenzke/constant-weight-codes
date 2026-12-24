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
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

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

end MomentCuts
namespace Residual
open Finset MomentCuts CWBounds
abbrev Set25 := Finset (Fin 25)
variable {S X Y : Set25} {B C : Finset Set25}

def cnt {α : Type} (A : Finset α) (f : α → Prop) [DecidablePred f] : ℤ := (A.filter f).card
lemma cnt_eq {α : Type} (A : Finset α) (f : α → Prop) [DecidablePred f] :
    cnt A f = ∑ i ∈ A, if f i then (1:ℤ) else 0 := by simp [cnt]

def R (B : Finset Set25) (i : Fin 25) := cnt B (fun X => i ∈ X)
def Q (B : Finset Set25) (i j : Fin 25) := if i = j then (0:ℤ) else cnt B (fun X => i ∈ X ∧ j ∈ X)
lemma qsym (i j : Fin 25) : Q B i j = Q B j i := by
  simp only [Q,cnt,eq_comm (a:=i), and_comm (a:=i ∈ _)]

lemma rows (sz : ∀ X ∈ B, (X ∩ S).card = 4) (i : Fin 25) (hi : i ∈ S) :
    ∑ j ∈ S, Q B i j = 3*R B i := by
  have ite_zero_sum (p : Prop) [Decidable p] (f : Set25 → ℤ) : (∑ X ∈ B, if p then 0 else f X) = if p then 0 else (∑ X ∈ B, f X) := by by_cases hp : p <;> simp [hp]
  simp only [Q,R,cnt_eq, ← ite_zero_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun X hx => ?_
  by_cases hx' : i ∈ X
  · have eq : S.filter (fun j => j ∈ X ∧ i ≠ j) = (X ∩ S).erase i := by
      ext j; simp [eq_comm];tauto
    have := card_erase_of_mem (mem_inter.mpr ⟨hx',hi⟩)
    rw [sz X hx] at this
    simp only [hx',true_and,ite_true]
    rw [show (∑ j ∈ S, if i = j then (0:ℤ) else if j ∈ X then 1 else 0) =
        cnt S (fun j => j ∈ X ∧ i ≠ j) from by
          rw [cnt_eq];refine sum_congr rfl fun j _ => ?_;split_ifs <;> simp_all]
    simp [cnt,eq,this]
  · simp [hx']

lemma rsum (sz : ∀ X ∈ B, (X ∩ S).card = 4) :
    ∑ i ∈ S, R B i = 4*(B.card:ℤ) := by
  simp only [R,cnt_eq]
  rw [sum_comm]
  have eq : ∀ X ∈ B, (∑ i ∈ S, if i ∈ X then (1:ℤ) else 0) = 4 := by
    intro X hx
    have f : S.filter (fun i => i ∈ X) = X ∩ S := by ext;simp [and_comm]
    rw [←cnt_eq,cnt,f,sz X hx]; rfl
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_comm]

lemma rsq (S : Set25) (B : Finset Set25) :
    ∑ i ∈ S, R B i * R B i = ∑ X ∈ B, ∑ Y ∈ B, (I S (X ∩ Y):ℤ) := by
  simp only [R,cnt_eq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  have f : S.filter (fun i => i ∈ X ∧ i ∈ Y) = S ∩ (X ∩ Y) := by ext;simp
  simp [mul_ite,←ite_and,f,I]

lemma q01 (sep : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → I S (X ∩ Y) ≤ 1)
    (i : Fin 25) (hi : i ∈ S) (j : Fin 25) (hj : j ∈ S) :
    0 ≤ Q B i j ∧ Q B i j ≤ (if i = j then 0 else 1) := by
  unfold Q; split
  · simp
  next ne =>
    refine ⟨by unfold cnt; positivity, ?_⟩
    unfold cnt; norm_cast
    apply card_le_one.mpr
    intro X hx Y hy
    obtain ⟨hx,hix,hjx⟩ := mem_filter.mp hx
    obtain ⟨hy,hiy,hjy⟩ := mem_filter.mp hy
    by_contra n
    have h := card_le_one.mp (sep X hx Y hy n)
    exact ne (h i (mem_inter.mpr ⟨hi,mem_inter.mpr ⟨hix,hiy⟩⟩)
      j (mem_inter.mpr ⟨hj,mem_inter.mpr ⟨hjx,hjy⟩⟩))

lemma alg (m t : ℤ) (m0 : 0 ≤ m) (m1 : m ≤ 30) (t0 : 0 ≤ t)
    (a : m*(21-m) ≤ t) (b : (4*m-t)*(114-4*m) ≤ 18*t)
    (c : (120-4*m)*(4*m-114) ≤ t) : m*(30-m) ≤ 5*t := by
  by_cases h : m ≤ 15
  · nlinarith [mul_nonneg m0 (show 0 ≤ 15-m by omega)]
  by_cases k : m ≤ 28
  · have z := mul_nonneg (mul_nonneg m0 (show 0 ≤ m-15 by omega)) (show 0 ≤ 28-m by omega)
    apply le_of_mul_le_mul_left _ (show 0 < 132-4*m by omega)
    linarith
  interval_cases m <;> norm_num at * <;> omega

def load (B : Finset Set25) (S : Set25) := ∑ i ∈ S, R B i*(6-R B i)
lemma bound (sz : ∀ X ∈ B, (X ∩ S).card = 4) (cs : S.card = 20)
    (sep : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → I S (X ∩ Y) ≤ 1) :
    (B.card:ℤ)*(30-B.card) ≤ 5*load B S := by
  let m : ℤ := B.card
  let t := load B S
  let g := fun i => 6-R B i
  have rg (i) (hi : i ∈ S) : 0 ≤ R B i ∧ R B i ≤ 6 := by
    have h := sum_le_sum (fun j hj => (q01 sep i hi j hj).2)
    rw [rows sz i hi] at h
    have z := sum_le_sum (s:=S) (fun j _ => show (if i = j then (0:ℤ) else 1) ≤ 1 by split <;> decide)
    rw [sum_const,cs] at z
    exact ⟨by unfold R cnt; positivity, by norm_num at z;omega⟩
  have gp (i) (hi : i ∈ S) : 0 ≤ g i := sub_nonneg.mpr (rg i hi).2
  have gs : ∑ i ∈ S, g i = 120-4*m := by
    simp [g,sum_sub_distrib,rsum sz,cs,m]
  have mm : 0 ≤ 120-4*m := gs ▸ sum_nonneg gp
  refine alg m t (by unfold m;positivity) (by omega)
    (sum_nonneg fun i hi => mul_nonneg (rg i hi).1 (gp i hi)) ?_ ?_ ?_
  · have e : t = 6*(4*m)-∑ X ∈ B, ∑ Y ∈ B, (I S (X ∩ Y):ℤ) := by
      unfold t load; rw [← rsq,← show ∑ i ∈ S, R B i = 4*m from rsum sz,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have l (X) (hx : X ∈ B) : (∑ Y ∈ B, (I S (X ∩ Y):ℤ)) ≤ m+3 := by
      have h (Y) (hy : Y ∈ B) : (I S (X ∩ Y):ℤ) ≤ 1+(if X = Y then 3 else 0) := by
        split
        next eq => subst Y; simp [I,inter_comm S,sz X hx]
        next ne => exact_mod_cast sep X hx Y hy ne
      have z := sum_le_sum h
      simpa [sum_add_distrib,hx,m] using z
    have u := sum_le_sum l
    rw [sum_const,nsmul_eq_mul] at u
    dsimp [m] at *; linarith
  · let F := fun i => if R B i = 6 then (1:ℤ) else 0
    have f1 : 4*m-t ≤ 6*(∑ i ∈ S, F i) := by
      unfold t load;rw [← show ∑ i ∈ S, R B i = 4*m from rsum sz,← sum_sub_distrib,mul_sum]
      refine sum_le_sum fun i hi => ?_
      unfold F;have a := rg i hi; split
      next e => rw [e];norm_num
      next e => nlinarith [mul_nonneg a.1 (show 0 ≤ 5-R B i by omega)]
    have f2 (i) (hi : i ∈ S) : F i*(114-4*m) ≤ ∑ j ∈ S, Q B i j*g j := by
      unfold F;split
      next eq =>
        have l (j) (hj : j ∈ S) : g j - 6*(1-Q B i j) + (if i = j then 6 else 0) ≤ Q B i j*g j + (if i = j then g j else 0) := by
          by_cases e : i = j
          · subst j;simp [Q]
          · have b := (q01 sep i hi j hj).2; rw [ite_eq_right e] at b
            rw [ite_eq_right e,ite_eq_right e];unfold g
            nlinarith [mul_nonneg (rg j hj).1 (sub_nonneg.mpr b)]
        have u := sum_le_sum l
        simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,gs,rows sz i hi,eq,sum_const,cs,
          sum_ite_eq,ite_eq_left hi,g] at u
        norm_num at u;unfold g;linarith
      next => rw [zero_mul];exact sum_nonneg fun j hj => mul_nonneg (q01 sep i hi j hj).1 (gp j hj)
    have f3 := sum_le_sum f2
    rw [← sum_mul,sum_comm (s:=S) (t:=S)] at f3
    have k (j) (hj : j ∈ S) : ∑ i ∈ S, Q B i j*g j = 3*(R B j*g j) := by
      rw [← sum_mul,sum_congr rfl (fun i _ => qsym (B:=B) i j),rows sz j hj,mul_assoc]
    rw [sum_congr rfl k,← mul_sum] at f3
    change _ ≤ 3*t at f3
    by_cases h : 0 ≤ 114-4*m
    · linarith [mul_le_mul_of_nonneg_right f1 h]
    · have t0 : 0 ≤ t := sum_nonneg fun i hi => mul_nonneg (rg i hi).1 (gp i hi)
      nlinarith [mul_nonneg (show 0 ≤ m by unfold m; positivity) (show 0 ≤ 4*m-114 by omega)]
  · rw [←gs,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have z := single_le_sum gp hi
    rw [gs] at z
    rw [mul_comm];exact mul_le_mul_of_nonneg_right (by unfold g at z;omega) (gp i hi)
end Residual
namespace Residual
open CWBounds MomentCuts Finset
variable {C : Finset (Finset (Fin 25))} {J X Y : Finset (Fin 25)}
lemma apart (hc : IsCode 25 6 9 C) (hx : X ∈ C) (hy : Y ∈ C) (ne : X ≠ Y) :
    I X Y ≤ 6 := by
  have a := Dbound hc hx hy ne
  rw [← dist (hc.1 X hx)] at a
  omega

lemma cap (hc : IsCode 25 6 9 C) (hj : J.card = 9) :
    (C.filter (fun X => I J X = 7)).card ≤ 32 := by
  let B := C.filter (fun X => I J X = 7)
  have step (i : Fin 25) (hi : i ∈ univ \ J) :
      (B.filter (fun X => i ∈ X)).card ≤ 4 := by
    let D := B.filter (fun X => i ∈ X)
    have sz (X) (hx : X ∈ D) : (J \ X).card = 2 := by
      obtain ⟨ax,_⟩ := mem_filter.mp hx
      obtain ⟨_,ex⟩ := mem_filter.mp ax
      have e := card_sdiff_add_card_inter J X
      unfold I at ex;omega
    have ds (X) (hx : X ∈ D) (Y) (hy : Y ∈ D) (ne : X ≠ Y) : Disjoint (J \ X) (J \ Y) := by
      obtain ⟨ax,nx⟩ := mem_filter.mp hx
      obtain ⟨ux,ex⟩ := mem_filter.mp ax
      obtain ⟨ay,ny⟩ := mem_filter.mp hy
      obtain ⟨uy,ey⟩ := mem_filter.mp ay
      have a := apart hc ux uy ne
      have b := (compute J X Y 0).2.2.2
      have u : I J (X ∩ Y) < I X Y := by
        apply card_lt_card
        refine ⟨inter_subset_right,fun h => ?_⟩
        exact (mem_sdiff.mp hi).2 (mem_inter.mp (h (mem_inter.mpr ⟨nx,ny⟩))).1
      rw [disjoint_left]; intro z hz h'
      have b' := (compute (J.erase z) X Y 0).2.2.2
      have m (Z : Finset (Fin 25)) (nz : z ∉ Z) : I (J.erase z) Z = I J Z := by
        unfold I;congr 1;ext v;simp;by_cases h : v = z <;> simp [h,nz]
      rw [card_erase_of_mem (mem_sdiff.mp hz).1,m X (mem_sdiff.mp hz).2,
        m Y (mem_sdiff.mp h').2,m _ (fun h => (mem_sdiff.mp hz).2 (mem_inter.mp h).1)] at b'
      omega
    have p := packMarks J D (fun X => J \ X) 2 (fun _ _ => sdiff_subset) sz ds
    change D.card ≤ 4;omega
  have h := sum_le_sum step
  simp only [card_filter] at h
  rw [sum_comm] at h
  have t (X) (hx : X ∈ B) : (∑ i ∈ univ \ J, if i ∈ X then 1 else 0 : ℕ) = 2 := by
    have e := card_sdiff_add_card_inter X J
    obtain ⟨ux,ex⟩ := mem_filter.mp hx
    have f : (univ \ J).filter (fun i => i ∈ X) = X \ J := by ext;simp [and_comm]
    rw [← card_filter,f];unfold I at ex
    rw [hc.1 X ux,inter_comm] at e;omega
  rw [sum_congr rfl t,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hj] at h
  change B.card ≤ 32;omega

def near (a : ℕ) : ℤ := if 8 ≤ a then 1 else 0
def far (a : ℕ) : ℤ := if a = 7 then 1 else 0
lemma localCap (hc : IsCode 25 6 9 C) (hj : J.card = 9) :
    (∑ X ∈ C, (32*near (I J X) + far (I J X))) ≤
    32 + ∑ X ∈ C, ∑ Y ∈ C, near (I J X)*far (I J Y) := by
  have one : (C.filter (fun X => 8 ≤ I J X)).card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    by_contra ne
    have a := apart hc hx hy ne
    have b := (compute J X Y 0).2.2.2
    have u : I J (X ∩ Y) ≤ I X Y := card_le_card inter_subset_right
    omega
  simp only [near,far,sum_add_distrib,← mul_sum,← sum_mul,sum_boole]
  have c := cap hc hj
  rcases Nat.eq_zero_or_pos (C.filter (fun X => 8 ≤ I J X)).card with h|h
  · rw [h];norm_num;omega
  · rw [le_antisymm one h];norm_num

lemma total (hc : IsCode 25 6 9 C) :
    8960*(C.card:ℤ) ≤ 32*2042975 + ∑ X ∈ C, ∑ Y ∈ C,
      both 25 9 9 (I X Y) 9 (fun x y _ => near x*far y) := by
  have e (T) (ht : T ∈ subs 25 9) := localCap hc (J:=T) (mem_powersetCard.mp ht).2
  have k := sum_le_sum e
  rw [sum_comm,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm (s:=subs 25 9) (t:=C)] at k
  have eq (X) (hx : X ∈ C) : ∑ T ∈ subs 25 9, (32*near (I T X)+far (I T X)) = 8960 := by
    unfold I;rw [subs,oneSum_eq _ _ _ (fun x => 32*near x+far x),univ_inter,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hc.1 X hx]
    decide +kernel
  have eq2 (X) (hx : X ∈ C) : ∑ T ∈ subs 25 9, ∑ Y ∈ C, near (I T X)*far (I T Y) =
      ∑ Y ∈ C, both 25 9 9 (I X Y) 9 (fun x y _ => near x*far y) := by
    rw [sum_comm];refine sum_congr rfl fun Y hy => ?_
    rw [subs,both_eq _ _ _ _ (fun x y _ => near x*far y),card_univ,Fintype.card_fin]
    simp [I,hc.1 X hx,hc.1 Y hy]
  have size : (subs 25 9).card = 2042975 := by
    rw [subs,card_powersetCard,card_univ,Fintype.card_fin,← bin_eq];decide +kernel
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,sum_congr rfl eq2,size] at k
  norm_num at k; linarith
end Residual
namespace Residual
open CWBounds MomentCuts Finset
variable {C : Finset Set25} {T : Set25}
def F (a : ℕ) : ℤ := 1-5*((a:ℤ)-5)
lemma short (hc : IsCode 25 6 9 C) (ht : T.card = 5) :
    0 ≤ 90*(∑ X ∈ C, ind T X) + ∑ X ∈ C, ∑ Y ∈ C, ind T (X ∩ Y)*F (I X Y) := by
  let B := C.filter (fun X => T ⊆ X)
  let S := univ \ T
  have rm (X : Set25) (hx : T ⊆ X) : I S X = X.card-5 := by
    have f : S ∩ X = X \ T := by ext;simp [S,and_comm]
    rw [I,f,card_sdiff_of_subset hx,ht]
  have sz (X) (hx : X ∈ B) : (X ∩ S).card = 4 := by
    obtain ⟨hx,s⟩ := mem_filter.mp hx
    rw [inter_comm];change I S X = 4;rw [rm X s,hc.1 X hx]
  have cs : S.card = 20 := by
    rw [show S = univ \ T from rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ht]
  have sep (X) (hx : X ∈ B) (Y) (hy : Y ∈ B) (ne : X ≠ Y) : I S (X ∩ Y) ≤ 1 := by
    obtain ⟨hx,s⟩ := mem_filter.mp hx
    obtain ⟨hy,u⟩ := mem_filter.mp hy
    rw [rm _ (subset_inter s u)]
    have z := apart hc hx hy ne; unfold I at z;omega
  have e : load B S = 6*(4*(B.card:ℤ))-∑ X ∈ B, ∑ Y ∈ B, (I S (X ∩ Y):ℤ) := by
    unfold load; rw [← rsq,← rsum sz,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have eq : ∑ X ∈ C, ∑ Y ∈ C, ind T (X ∩ Y)*F (I X Y) =
      (B.card:ℤ)*B.card-5*∑ X ∈ B, ∑ Y ∈ B, (I S (X ∩ Y):ℤ) := by
    calc
      _ = ∑ X ∈ B, ∑ Y ∈ B, F (I X Y) := by
        simp only [B,sum_filter,ind,subset_inter_iff,ite_mul,one_mul,zero_mul]
        apply sum_congr rfl;intro X _;by_cases s : T ⊆ X <;> simp [s]
      _ = ∑ X ∈ B, ∑ Y ∈ B, (1 - 5*(I S (X ∩ Y):ℤ)) := by
        refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
        have u := subset_inter (mem_filter.mp hx).2 (mem_filter.mp hy).2
        rw [rm _ u,Nat.cast_sub (show 5 ≤ (X ∩ Y).card from ht ▸ card_le_card u)]
        rfl
      _ = _ := by simp [sum_sub_distrib,←mul_sum]
  have k : ∑ X ∈ C, ind T X = (B.card:ℤ) := by simp [B,ind]
  rw [k,eq]
  have h := bound sz cs sep
  rw [e] at h;linarith

lemma avg (hc : IsCode 25 6 9 C) :
    0 ≤ 11340*(C.card:ℤ) + ∑ X ∈ C, ∑ Y ∈ C, (bin (I X Y) 5:ℤ)*F (I X Y) := by
  have k := sum_nonneg (fun T ht => short hc (T:=T) (mem_powersetCard.mp (show T ∈ subs 25 5 from ht)).2)
  rw [sum_add_distrib,←mul_sum,sum_comm,sum_comm (s:=subs 25 5) (t:=C)] at k
  have e (X) (hx : X ∈ C) : ∑ T ∈ subs 25 5, ind T X = 126 := by
    rw [count_ind,hc.1 X hx];decide +kernel
  have f (X) (_ : X ∈ C) : (∑ T ∈ subs 25 5, ∑ Y ∈ C, ind T (X ∩ Y)*F (I X Y)) =
      ∑ Y ∈ C, (bin (I X Y) 5:ℤ)*F (I X Y) := by
    rw [sum_comm];simp only [←sum_mul,count_ind,I]
  rw [sum_congr rfl e,sum_congr rfl f,sum_const,nsmul_eq_mul] at k
  linarith
end Residual
open CWBounds MomentCuts Finset Residual
namespace Residual

def mults : List (ℕ × ℕ) := [(2,485565696000),(3,16220160000),(4,312984000),(5,4145152),(6,33649)]

def offset (a : ℕ) : ℤ := lp 25 9 a mults +
  7287813911347200*((bin a 5:ℤ)*F a) +
  19484780249088000*both 25 9 9 a 9 (fun x y _ => near x*far y)

set_option maxHeartbeats 3000000 in
lemma test (a : ℕ) (ha : a ≤ 6 ∨ a = 9) :
    offset a = 453688020172800 + if a = 9 then
      67913315886366720000-7287813911347200*11340 else 0 := by
  rcases ha with h|h
  · interval_cases a <;> decide +kernel
  · subst a;decide +kernel

lemma reduce (C : Finset Set25) (hc : IsCode 25 6 9 C) :
    ∑ X ∈ C, ∑ Y ∈ C, offset (I X Y) =
      C.card*(453688020172800*(C.card:ℤ) + (67913315886366720000-7287813911347200*11340)) := by
  have e (X) (hx : X ∈ C) (Y) (hy : Y ∈ C) :
      offset (I X Y) = 453688020172800 + if X = Y then
      67913315886366720000-7287813911347200*11340 else 0 := by
    by_cases ne : X = Y
    · subst Y; have t : I X X = 9 := by simp [I,hc.1 X hx]
      rw [t,test _ (Or.inr rfl)];simp
    · have l := apart hc hx hy ne
      rw [test _ (Or.inl l),ite_eq_right (show I X Y ≠ 9 by omega),ite_eq_right ne]
  have z (X) (hx : X ∈ C) : ∑ Y ∈ C, offset (I X Y) =
      453688020172800*(C.card:ℤ) + (67913315886366720000-7287813911347200*11340) := by
    rw [sum_congr rfl (e X hx)];simp [sum_add_distrib,hx,mul_comm]
  rw [sum_congr rfl z,sum_const,nsmul_eq_mul]
end Residual

theorem solution : CWBounds.UpperBound 25 6 9 12618 := by
  intro A ha
  by_contra h
  obtain ⟨C,u,s⟩ := exists_subset_card_eq (show 12619 ≤ A.card by omega)
  have hc : IsCode 25 6 9 C := ⟨fun X hx => ha.1 X (u hx),fun X hx Y hy => ha.2 X (u hx) Y (u hy)⟩
  have k := Residual.reduce C hc
  simp only [offset,sum_add_distrib,←mul_sum] at k
  have a := avg hc
  have b := total hc
  rw [s] at k a b
  norm_num at k a b
  linarith only [k,a,b,lp_nn hc mults]
#print axioms solution
