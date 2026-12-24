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

structure Cert where
  u : Mix
  v : Mix
  a : ℕ
  b : ℕ
  B : ℤ
  coeff : List (ℕ × ℕ)

def A (n w i : ℕ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (k,a) :: as => a * h n w k i + A n w i as

def F (p : Cert) (n w i : ℕ) :=
  A n w i p.coeff + (p.a * f2 p.u n w i + p.b * f2 p.v n w i)

def rhs (p : Cert) (n w m : ℕ) := (m:ℤ) * (((m:ℤ)-1)*p.B + F p n w 0)

def lhs (p : Cert) (n w m : ℕ) := p.a * fl p.u n w m + p.b * fl p.v n w m

lemma nonneg (hC : IsCode n d w C) (as : List (ℕ × ℕ)) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, A n w (D X Y) as := by
  induction as with
  | nil => simp [A]
  | cons a as ih =>
    obtain ⟨k,v⟩ := a
    simp only [A,sum_add_distrib,← mul_sum]
    refine add_nonneg (mul_nonneg (Int.natCast_nonneg _) ?_) ih
    refine (pos (C:=C) k univ (fun _ => 1)).trans (le_of_eq ?_)
    refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
    rw [h_eq k (hC.1 X hx) (hC.1 Y hy),one_mul,one_mul]

lemma proof (m : ℕ) (p : Cert)
    (hf : ∀ i : Fin (w+1), d ≤ 2*i.val → F p n w i.val ≤ p.B)
    (gap : rhs p n w (m+1) < lhs p n w (m+1)) :
    UpperBound n d w m := by
  intro C₀ h₀
  by_contra! hbad
  obtain ⟨C,sub,hm⟩ := exists_subset_card_eq hbad
  have hC : IsCode n d w C :=
    ⟨fun x hx => h₀.1 x (sub hx),fun x hx y hy => h₀.2 x (sub hx) y (sub hy)⟩
  change C.card = m + 1 at hm
  rw [← hm] at gap
  apply (not_le_of_gt gap)
  refine le_trans (b:=∑ X ∈ C, ∑ Y ∈ C, F p n w (D X Y)) ?_ ?_
  · simp only [F,sum_add_distrib,← mul_sum,lhs]
    exact le_add_of_nonneg_of_le (nonneg hC p.coeff) (add_le_add
      (mul_le_mul_of_nonneg_left (mixed hC _) (Int.natCast_nonneg _))
      (mul_le_mul_of_nonneg_left (mixed hC _) (Int.natCast_nonneg _)))
  · rw [rhs,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun X hx => ?_
    rw [← sum_erase_add _ _ hx, show D X X = 0 by simp [D]]
    refine add_le_add_left ?_ _
    refine le_trans (b:=∑ _Y ∈ C.erase X, p.B) ?_ ?_
    · refine sum_le_sum fun Y hy => ?_
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      obtain ⟨a,b⟩ := Dbound hC hx hy hne.symm
      exact hf ⟨_,Nat.lt_succ_of_le b⟩ a
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,
      Nat.cast_sub (card_pos.mpr ⟨X,hx⟩),Nat.cast_one]

end MomentCuts

set_option maxHeartbeats 8000000 in
theorem solution : CWBounds.UpperBound 30 12 10 155 := by
  apply MomentCuts.proof 155 ⟨⟨2, 0, 2, 1, 100⟩, ⟨3, 0, 1, 0, 4⟩, 1161216, 5733504, 219801600, [(3, 17)]⟩ <;> decide +kernel

#print axioms solution
