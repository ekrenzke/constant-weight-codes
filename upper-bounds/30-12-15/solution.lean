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
def Hf : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, z =>
     2 * ((if a*z = 0 then 0 else ((a*z:ℕ):ℤ) * Hf k (a-1) b c (z-1)) -
          (if b*c = 0 then 0 else ((b*c:ℕ):ℤ) * Hf k a (b-1) (c-1) z))

lemma Hf_eq (k a b c z : ℕ) : Hf k a b c z = H k a b c z := by
  induction k generalizing a b c z with
  | zero => rfl
  | succ k ih =>
    have eq (u v : ℕ) (r : ℤ) : (if u*v = 0 then 0 else ((u*v:ℕ):ℤ) * r) = u*(v:ℤ)*r := by
      rw [←Nat.cast_mul]; split_ifs with h
      · simp [h]
      · rfl
    rw [Hf, H, eq, eq, ih, ih]

def normN (n : ℕ) (f : ℕ → ℤ) : ℤ := match n with
  | 0 => f 0
  | x+1 => f (x+1)
lemma normN_eq (n : ℕ) (f : ℕ → ℤ) : normN n f = f n := by cases n <;> rfl

def mul0 (a b c : ℤ) := if a = 0 then 0 else a * b * c
lemma mul0_eq (a b c : ℤ) : mul0 a b c = a * b * c := by unfold mul0; split_ifs with h; simp [h]; rfl

def evalH (m k a b t : ℕ) := normN t fun t => Hf k t (a-t) (b-t) (m+t-a-b)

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
  simp only [E,evalH,normN_eq,Hf_eq,I,a,b,c,z,e,card_sdiff_of_subset u]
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
  | (k,v)::rs => (v:ℤ)*h n w k (w-a) + lp n w a rs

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
      rw [dist (hc.1 X hx),h_eq k (hc.1 X hx) (hc.1 Y hy),one_mul,one_mul]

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
lemma diag (hx : X.card = w) (hy : Y.card = w) : I X Y = w ↔ X = Y := by
  constructor
  · intro e
    have h : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by change _ ≤ I X Y; omega)
    have g : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by change _ ≤ I X Y; omega)
    exact h.symm.trans g
  · rintro rfl; simp [I,hx]

structure Pair where
  K : ℤ
  rs : List (ℕ × ℕ)
  scores : List (ℕ × Sym)

def sy (n w m a : ℕ) : List (ℕ × Sym) → ℤ
  | [] => 0
  | (b,s)::r => b*((m:ℤ)*g2 s n w (w-a) - if a=w then gl s n w m else 0) + sy n w m a r

lemma ds (hc : IsCode n d w C) (b : ℤ) :
    ∑ X ∈ C, ∑ Y ∈ C, (if I X Y = w then b else 0) = C.card * b := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun X hx => ?_
  calc
    _ = ∑ Y ∈ C, (if X = Y then b else 0) :=
      sum_congr rfl fun Y hy => by simp only [diag (hc.1 X hx) (hc.1 Y hy)]
    _ = _ := by simp [hx]

lemma sy_nn (hc : IsCode n d w C) (r : List (ℕ × Sym)) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, sy n w C.card (I X Y) r := by
  induction r with
  | nil => simp [sy]
  | cons bs r ih =>
    obtain ⟨b,s⟩ := bs
    simp only [sy,sum_add_distrib,←mul_sum,sum_sub_distrib]
    rw [ds hc]
    refine add_nonneg (mul_nonneg (Int.natCast_nonneg b) (sub_nonneg.mpr ?_)) ih
    refine mul_le_mul_of_nonneg_left (le_trans (sym_cut hc s) (le_of_eq ?_)) (Int.natCast_nonneg _)
    exact sum_congr rfl fun X hx => sum_congr rfl fun Y hy => by rw [dist (hc.1 X hx)]

def val (n w m : ℕ) (p : Pair) (a : ℕ) : ℤ :=
  p.K + lp n w a p.rs + sy n w m a p.scores - if a = w then p.K*m-1 else 0

lemma pair_pos (hc : IsCode n d w C) (hne : 0 < C.card) (p : Pair) :
    0 < ∑ X ∈ C, ∑ Y ∈ C, val n w C.card p (I X Y) := by
  simp only [val,sum_sub_distrib,sum_add_distrib]
  rw [ds hc]
  simp only [sum_const,nsmul_eq_mul]
  have h : (0:ℤ) < C.card := by omega
  linarith only [h, sy_nn hc p.scores,lp_nn hc p.rs]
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

def tri (n w a b c t : ℕ) : Blocks → ℤ
  | [] => 0
  | (k,j,vs)::bs => mul0 (gram a b vs) (evalH w k a b t) (evalH (n-w) j (w-a) (w-b) (c-t)) +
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
    unfold evalH; simp only [normN_eq,Hf_eq]; rw [Hflip,show m+u-a-b=m+u-b-a by omega]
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
    simp only [tri,mul0_eq,sum_add_distrib]
    exact add_nonneg (gram_nn hc hz k j vs) ih

abbrev Mark := ℕ × ℕ × ℤ × Vec × ℕ

def marked (n i j : ℕ) := subs n i ×ˢ subs n j

def accept (Z X : Finset (Fin n)) (p : Finset (Fin n) × Finset (Fin n)) :=
  ind p.1 (Z ∩ X) * ind p.2 ((univ \ Z) ∩ X)

def countM (i j a w : ℕ) : ℤ := bin a i * (bin (w-a) j : ℤ)

lemma total (i j : ℕ) : ∑ p ∈ marked n i j, accept Z X p = countM i j (I Z X) X.card := by
  unfold countM
  rw [← diff]
  unfold I
  rw [←count_ind,←count_ind,sum_mul_sum,marked,sum_product]
  rfl

lemma overlap (p : Finset (Fin n) × Finset (Fin n)) :
    accept Z X p * accept Z Y p = accept Z (X ∩ Y) p := by
  simp only [accept,ind,subset_inter_iff]
  split_ifs <;> first | ring1 | tauto

def entry (i j : ℕ) (q : ℤ) (v : Vec) (n w a b c t : ℕ) : ℤ :=
  atV v a * atV v b * countM i j t c -
  if c = w then (2*q+1)*atV v a * countM i j a w -
    (if a = w then q*(q+1)*countM i j w n else 0) else 0

lemma entry_nn (hc : IsCode n d w C) (hz : Z ∈ C) (i j : ℕ) (q : ℤ) (v : Vec) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, entry i j q v n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) := by
  let f (X : Finset (Fin n)) p := atV v (I Z X) * accept Z X p
  have kp (p) : (2*q+1)*(∑ X ∈ C, f X p) - q*(q+1)*accept Z univ p ≤
        (∑ X ∈ C, f X p)*(∑ X ∈ C, f X p) := by
    by_cases h : accept Z univ p = 1
    · rw [h,mul_one];exact int_sq _ _
    have u (X) : accept Z X p = 0 := by
      simp only [accept,ind,subset_inter_iff,subset_univ,and_true] at h ⊢
      split_ifs at * <;> first | rfl | contradiction | tauto
    simp [f,u]
  have k := sum_le_sum (s:=marked n i j) (fun p _ => kp p)
  rw [sum_sub_distrib,← mul_sum,←mul_sum,total,show I Z univ = w by simp [I,hc.1 Z hz],
    card_univ,Fintype.card_fin,sum_comm] at k
  have g : ∑ X ∈ C, ∑ p ∈ marked n i j, f X p =
      ∑ X ∈ C, atV v (I Z X) * countM i j (I Z X) w := by
    exact sum_congr rfl fun X hx => by unfold f; rw [←mul_sum,total,hc.1 X hx]
  have e (X) (hx : X ∈ C) : ∑ Y ∈ C,
      (if I X Y = w then (2*q+1)*atV v (I Z X) * countM i j (I Z X) w -
       (if I Z X = w then q*(q+1)*countM i j w n else 0) else 0) =
      (2*q+1)*atV v (I Z X) * countM i j (I Z X) w -
       (if Z = X then q*(q+1)*countM i j w n else 0) := by
    rw [sum_eq_single_of_mem X hx]
    · simp [diag (hc.1 X hx) (hc.1 X hx),diag (hc.1 Z hz) (hc.1 X hx)]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [entry,sum_sub_distrib]
  rw [sub_nonneg,sum_congr rfl e,sum_sub_distrib,sum_ite_eq]
  simp only [hz,↓reduceIte]
  rw [g, mul_sum] at k
  simp only [←mul_assoc (2*q+1)] at k
  refine k.trans (le_of_eq ?_)
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  change _ = _ * countM i j _ (X ∩ Y).card
  rw [←total,mul_sum]
  exact sum_congr rfl fun p _ => by unfold f;rw [mul_mul_mul_comm,overlap]

def terms (n w a b c t : ℕ) : List Mark → ℤ
  | [] => 0
  | (i,j,q,v,W)::r => W * entry i j q v n w a b c t + terms n w a b c t r

lemma terms_nn (hc : IsCode n d w C) (hz : Z ∈ C) (ms : List Mark) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, terms n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) ms := by
  induction ms with
  | nil => simp [terms]
  | cons m r ih =>
    obtain ⟨i,j,q,v,W⟩ := m
    simp only [terms,sum_add_distrib,←mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (entry_nn hc hz i j q v)) ih

lemma terms_sw (n w a b c t : ℕ) (g : valid n w a b c t) (ms : List Mark) :
    terms n w a b c t ms = terms n w b a c t ms := by
  induction ms with
  | nil => rfl
  | cons m r ih =>
    obtain ⟨i,j,q,v,W⟩ := m
    rw [terms,terms,ih,entry,entry,mul_comm (atV v a)]
    split
    · have : a = b := by unfold valid at g;omega
      rw [this]
    · rfl
structure Cert where
  p : Pair
  blocks : Blocks
  ms : List Mark

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  tri n w a b c t s.blocks + terms n w a b c t s.ms + if c=w then val n w m s.p a else 0

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) :
    0 < ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by
  simp only [Fword,F,sum_add_distrib]
  refine add_pos_of_nonneg_of_pos (add_nonneg (sum_nonneg fun Z hz => tri_nn hc hz s.blocks) (sum_nonneg fun Z hz => terms_nn hc hz s.ms)) ?_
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
    a ≤ b → b ≤ c → ∀ t, valid n w a b c t → sym n w m s a b c t ≤ 0)
    {a b c t : ℕ} (ha : a ∈ allowed w d) (hb : b ∈ allowed w d) (hc : c ∈ allowed w d)
    (v : valid n w a b c t) : sym n w m s a b c t ≤ 0 := by
  have sw (i j l : ℕ) (g : valid n w i j l t) :
      F n w m s i j l t = F n w m s j i l t := by
    unfold F; rw [tri_sw,terms_sw _ _ _ _ _ _ g]; split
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
    a ≤ b → b ≤ c → ∀ t, valid n w a b c t → sym n w C.card s a b c t ≤ 0) : False := by
  have h (Z X Y) (hz : Z ∈ C) (hx : X ∈ C) (hy : Y ∈ C) :
      Fword w C.card s Z X Y + Fword w C.card s X Z Y + Fword w C.card s Y Z X ≤ 0 := by
    have e := sym_sorted s ck (mem_allowed hc hz hx) (mem_allowed hc hz hy) (mem_allowed hc hx hy)
      (region (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy))
    simpa only [Fword,sym,I,inter_assoc,inter_left_comm,inter_comm] using e
  have g := sum_nonpos (s:=C) fun Z hz => sum_nonpos (s:=C) fun X hx =>
    sum_nonpos (s:=C) fun Y hy => h Z X Y hz hx hy
  simp only [sum_add_distrib] at g
  have p := posF hc hne s
  have q : 0 < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : 0 < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  exact (not_lt_of_ge g) (add_pos (add_pos p q) u)
end MomentCuts
namespace MomentCuts
open CWBounds Finset

def check (n d w m : ℕ) (s : Cert) : Bool :=
  (allowed w d).all fun a => (allowed w d).all fun b =>
    if a ≤ b then (allowed w d).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ w+t ∧ 3*w+t ≤ n+a+b+c then decide (sym n w m s a b c t ≤ 0)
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
open MomentCuts
set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

def data : Cert := ⟨⟨-314632488299208851062193758338965945250923163296278377676926263920277092980019076, [], [(4896361221281599399876271446085788690704175931252145354049373928192737280, ⟨4, fun j => ([0, 1, 0, 1, 0] : List ℤ)[j]?.getD 0, 445⟩), (404712891835424471271108632363580305065206038259245863086435301261836288, ⟨4, fun j => ([0, 2, 1, 1, 2] : List ℤ)[j]?.getD 0, 1116⟩), (404712998732000663362705459739764859186598048489663490415439698945114112, ⟨4, fun j => ([0, 1, 1, 0, 2] : List ℤ)[j]?.getD 0, 671⟩), (1776140571632862861836381554335132619199671454250998788273156176734060544, ⟨5, fun j => ([0, 1, 1, 1, 1, 0] : List ℤ)[j]?.getD 0, 856⟩), (461037844216914221239168336443984090757059661305773054581947396373086208, ⟨5, fun j => ([0, 1, 1, 1, 1, 1] : List ℤ)[j]?.getD 0, 875⟩), (461022212862137397197239745301275933643444965685385158674563472765747200, ⟨5, fun j => ([0, 0, 0, 0, 0, 1] : List ℤ)[j]?.getD 0, 18⟩)]⟩, [(0, 0, [[-4706010637443890323876734828544, 460720831686348408305810931712, 6019792523418531024800317440, 4974380784594355807516744482816, 40982827547301367543743865946112, 110262380020754183140908768165888, -1789341138100331744216748348407808, 3484041037649212072374801272930304, -2806336032333499755234952101232640, 1288681637660158276174351257567232, 0, 0, 0, 0, 0, -805493207231756951909744771072], [-34774204741745117571681322270720, 2547078177686027855471023489024, 22855226266826812698969243648, 123051415618812281736208056320000, 938699405125574271457349030903808, 2083234748986491935185548794134528, -5339964907221475396656720016048128, 7904432845680792968479523670589440, 13598804982889224357322757934940160, 620395789527690063942937777012736, 0, 0, 0, 0, 0, 16689766972045026711029315272704], [-531380035029133872160624961650688, -92534811654842583481772811485184, -1157828947744216118982137085952, 1187015625884600982561852365996032, 13577074184690786878892639610994688, 15948263595690490656545764844503040, 53990400099546158590276204423544832, 46149675023826873635823202227716096, -6060140097665611033176373102379008, -64802779457659086148094745011814400, 0, 0, 0, 0, 0, 47618669929781015825090005172224], [-1654144604932641679227051191566336, -3961555220757662690567623435878400, -78185391074364155326940701523968, -17273932533958423634312356436115456, 235460645241329780974722627634462720, -325433833241833047153356991950225408, 257035179147810986702061128646656, 27420113449045187247144872792031232, 18511132761417586853746994403344384, -13045165691820717192087622240960512, 0, 0, 0, 0, 0, 146775244832416262086756298391552], [-32390057548026281248472425912336384, 55448578967894300668929969791959040, 618487564403912897002045718921216, -332060626586552764656272581473599488, 1078863662623294752177336322552233984, 765481910628199643781485030319063040, -89510834576025893555977687299784704, -228946047822665788418669045719498752, -99117152366695372235222844077768704, 180176589962336347974907939782656000, 0, 0, 0, 0, 0, -975209684375474316886628276109312], [-119840024733396380449580251875377152, 3848329547800255154830182670208598016, 11990658546303051262565179876664410112, -49186792161193396973878764439747952640, -10832832688703568190945794366835261440, -4936331392654591454863836339287097344, 996916116772507042139974835286048768, 2410246353584097402347415545623609344, 1027649241439940351527458062938931200, -1939628982548897760964037108266172416, 0, 0, 0, 0, 0, -540788076470876458468327087709093888], [-24371935960224844030256334333211049984, 114118542562602273760606680224817479680, -161418172720408591078584160262666846208, -27345161033681170700975103970207858688, -9500644888267336528464330657670103040, -6340180132732555965726642579053740032, 952677174360414219563404148070154240, 2212633078662171163292923931184332800, 966384939647762730033514931816497152, -1737698693575351128608704716391579648, 0, 0, 0, 0, 0, -6546917469230201818492469851090583552], [827673825103937178535858440209459838976, -740382750684060519148502646258000723968, -621009570402902478457982114771597524992, -212628943098679484629618256746477780992, -8038286252491229341121774530072674304, 11120754108228451778962577111002382336, 635527658546108819122979688868216832, 4153392874991261448069466185940336640, 828673283709463963715006596466606080, -4991581976049969412822811406447411200, 0, 0, 0, 0, 0, 216639399145513313004267717910440443904], [1510693056568456758608801721374849630208, 1647367038638467189994983110765468188672, 788977043064513473324871435375725248512, 280189945080084411359502730570290429952, 51342140792479114968805350335238373376, -4928746177867666434215520384655032320, -4869516149254327520445261256073412608, -3140433972196975327393764645697224704, -4609340279312582871808331009782448128, -4178774764049323527213526055028523008, 0, 0, 0, 0, 0, 2397192941735183840616949797010496552960], [6207371959471693369659623098783323127808, 3388648259345212061349995789207035969536, 1610045863786593234989617419290562002944, 672670770895389119828360896201432760320, 192802018423226955470383165290483548160, 27594050021650272032719506460093972480, 817581220432310637650049384446951424, 1801964854004964374351942778628341760, -736106312944361525559307614329765888, 736923686003700758976239530739236864, 0, 0, 0, 0, 0, -6853140283161356015481281499560662794240]]), (0, 1, [[0, 48462495637531672261955682304, 1646148137947843711943573504, 199774295962119358671537307648, -736979763013403894911760072704, -4393261968272823958062543929344, 236009534816099342313204167475200, -594672478546640887017522040143872, 570435671394954973602221349928960, -342655960344548272740077022478336], [0, 187269258859773932573862920192, 111555993152204868958333960192, 16300329108210959915153241407488, -60398417635659764685108240449536, -291248493159247415871434072784896, 765308097054604983302120936570880, -3076748339521189908515876381917184, -2918751052989393173812722991628288, 1011642000899845675124651353702400], [0, 1835807085853465369425322442752, 256418559303732773247518769152, -6555319110821672478038796200312832, 22232726233523661335692700398125056, -32463783468240777681739654495207424, 21642533392042973213125769955377152, 5035668595249074029538554907983872, 12702691697696543036383688537407488, 27678685384780658342189440409010176], [0, -3947844121680209495239786573594624, -101433207223847023269683579060224, 1241328295619200324907635486752768, -4119869784507294435754348845727744, 82503388264804572976633856395313152, 15403522729933962367382600443494400, -8384671929486277906604846244429824, 30955276998071758854129327561244672, 75644794920687519759388348868722688], [0, -2523526274690009963661731945250816, 9502002816592114335473977620692992, 32003640019012746329741673491333120, -130818704493768639044162175520210944, 65683606525524685805791674825179136, 401348536153383823063519632092561408, 140893115039405296383455866709344256, -85292052752854760194016142482735104, -110614371497434974860987193442172928], [0, -186867053974336159811299279764455424, 149713080632268476514469064719990784, -656645278331741292434785523636109312, 1602774060856185046216814964858945536, 726760627248245517265887916346834944, 187570655894713052533370731053973504, 76320251011025607620333456572022784, -345926607018774482266238575194406912, -592314279391303553881455333566578688], [0, -3739483537890645437165029961746087936, 18923309650896016373590109648901373952, -22101096871095692540869397704102379520, -9775271039005233949059381537579991040, -1591287400402171516148330311184285696, -1003382799884656273912340657297424384, -352515112730801160684779520231735296, 777504609070492790744053724789866496, 1243139927810929023813179716581457920], [0, -68174718473685848227405797672018247680, 49557356743758496771592989283150987264, 49924735021357258912117256846338686976, 9986815067341137961853704149277868032, -3732567488803262362357592369020272640, -1416356018150863539364515727372451840, -276452207645092992303245736940666880, 487742284686770170140968630280519680, 362287580771354969347611641748914176], [0, -251293501854864166544211075649677295616, -216471942845796527836284287751565606912, -118912011480865406243896282813170712576, -51817373505621920451567080172597280768, -12674772184670100129912243900706193408, -1828342965929852742588602086345146368, 287657930567600005907405803572166656, 743863799247484653782557141447475200, -352132937663237938435367758540570624]]), (0, 2, [[0, 0, 70317449721367729268588544, 26790244512812192311386570752, 58225570006640771811564847104, 37841614205445148396004311040, -23022609931291471598801106501632, 70131127131780863865678563639296, -99794688539727453679478135324672, 46332260535788225819968469467136], [0, 0, 2132488705140061902089486336, 1462879940682927516217258278912, 46065313790622664835966619877376, 37386760045687844996618741874688, -122065195713556040017397254455296, -921342750934208470605072317808640, -487210367715692673349145138823168, 284454136558990399824017949196288], [0, 0, 113509203585073311258192642048, 878798413404051602650375804420096, -6070417204283714694104469209088, -3005543425200460182681897012297728, -4807493903040760919643237161893888, 51814021644646954721412208656384, 2180112370935544795953694446190592, 2230397266701029180762927925297152], [0, 0, 2030627318045751038631676477440, 1166018823830065359935792767565824, -5944794917726706932089334729277440, 13890933995930523234988378761986048, -7855705166194685560505615964438528, 234905056667864859056913644519424, 1778340363745880602909314685861888, -433279610892440235880376396939264], [0, 0, 4214141438307621764446257741299712, -8644719368262924321053881814482944, 20475223744256687474030164949598208, -20411663172970314824324368851533824, -56067357418186678720645208586846208, -4336932417153991443471372421955584, -39437870888345484531915165483925504, -106244361909569842850869437467197440], [0, 0, 61875666261001264322424303234580480, 397294831436579780001858332146008064, -625053833236906218326711724027150336, -228212464751748787741089705400205312, 109799727115864480699859220882784256, -35453057095319514431947652030529536, -107698748323505609202824307737100288, -123005909266859267684460419746889728], [0, 0, -4353638735684933980890755605978939392, 3060328113722923487437780546503049216, 1442055895629099651522819070984454144, 433977025088757772809594144032817152, 121118828503171613015290956553912320, 55586581050562688255375641266880512, -105128875255595268186930093525827584, -254320617735063726131432360540897280], [0, 0, -7049766641919565087008717385177759744, -7482364561161881410338733217726595072, -4876980021690358553260274769486413824, -1662401979180513639484846365642588160, -388252059732249036194945636805640192, -232411939542745476842417742873100288, -98068535268528655272342575554494464, -40536773824708872256111465581248512]]), (1, 0, [[0, -2662604340073523330139815936, 198534843189208251075919872, 33762407098231348764937814016, 79413467654074787599464005632, -899620620776224949980658401280, -173202585087809195996349204529152, 504455289219378463000791472930816, -520929484179738940331620648878080, 292270433191852150886095785033728], [0, 965569474300399768513265270784, 52604627413696685217910095872, -19508470452638952930660526850048, -34121949220051155481244985196544, 470569762911020943653729852194816, -3540569887656241128273284719181824, -4357555376579102899304863040012288, -3571784004001540963284805450989568, -941815735605997784650534008913920], [0, 10576250066157217072797752229888, 220983644248170084987903672320, 820028583769185899645300012744704, -2592910055762216258910918612615168, 53399406214908349756950924230656, 12454626916542587324857345932001280, -7949323572327249643505746337333248, -5567806795711099039363881184002048, 11178152491883425595258021045338112], [0, -2377045081419685348255450741604352, -46915362182593039509157624938496, 2197115840477875103279151419752448, -8776730189775808322930358758670336, 70292015735445920767920544346537984, -34844936483191405961048483826761728, -4407924052693472378184110608220160, 35804132455240967675529027242688512, 50992665433430486459319626609197056], [0, 22551605731800005491248185680592896, -84119463199567661104337972164034560, -122746647219956351936880838059229184, 697246005697678433206266830402879488, -812919260452809879226197888953483264, -425691474278084089393265513385164800, -185245920651496392816584148656324608, 352252614264076749962528042589880320, 692624712116862380869799432446541824], [0, 511351421489083142632771124293795840, -751361949096892126654932421498109952, 2241376435963574109183635886731952128, -4334468683488858012636145976373936128, -2245307088945180246889183303149027328, -1335374585853130090858588860338667520, -5894035049431563580473660619620352, 865280251951076040658094779923431424, 755064639281820853672333404574580736], [0, -3899535121283004705186396719416344576, 14414542122496641267880323709835149312, -13148408825592057138059608232879456256, -7170918181167839596560368403698679808, -3094596796900463406966467639176593408, -1582729306732411142732771220032323584, -216740105691926208075633579463278592, 1166946236932639116425688300247842816, 1509956937293429081770670731842027520], [0, -64367600384626135914846872925202546688, 48295243759586621058023420593688281088, 62908957787540463528384655428662853632, 17387384915757422267556082984184446976, -1658615170559688216877362777006538752, -267225388875163523304343887027372032, -109074742683006476018366053508710400, -238209049208960273498096506375241728, -412387806817748647029434430762516480], [0, -281791979710628276201933116461839024128, -208453382551442228772276434145896300544, -114811903411754544222364618917924569088, -49983654659119496649652725115384758272, -12156231967187857320679813933881622528, -1127719241106330884686105040446816256, 494400098789706538112224678979305472, 233440124237345675237697295002632192, -1118553102460018083308975845971853312]]), (1, 1, [[0, -5549841476964500540286304256, 89083654256131432192671744, 1050797667362069447132053504, -144363625447635769527954833408, -111393376373047549932425183232, -51107858930269615560317940531200, 137556506232147091962262525575168, -166030616509000406191207398506496, 75676698065338011983788176834560], [0, -666723049951790423706297171968, -19383280757164612616420589568, 14126811447625197086694245924864, 18133685311798118974467839361024, 112645386508641564503867473788928, -464879814420017994064228335484928, -1023500319694295297750403477667840, -468448028067132078685191636254720, 518898808785217316723463997620224], [0, -12301090192859318247747854794752, -85814331129017417169746526208, -36163338734910119524161189576704, 420911288280315464970418486509568, -1681493235120954063717961673211904, 2590070483920239954255408483270656, -595900456110010750796140501794816, -1033430016267650080962632315043840, 563388029553128821194829795950592], [0, -68728570592490680124948640432128, 155360430314325000509735305216, -1833876422606998501661899338285056, 282515553835316960377185425686528, 6609387467475733232959472690790400, 3348250282994890796473401527500800, -1053667058115472722524069559271424, -3609275898213123389556626624086016, -3731810119052132156516570346029056], [0, -479110720093841253058231706583040, -13867347114728871136167743979520, 3387684737721937218012347499544576, -8979329295961147606332081201741824, 6981317135618486913937869241319424, 5771428884959602751831992864604160, 1465994849693810900003957470396416, 4291881162204019884141025865760768, 10642206993237942265584998997295104], [0, -23569639547553600078662555454668800, 48250196142656321694779873744125952, 121577114814386510640362535694368768, -264159793383342391077496086268477440, -85399277524321296140060678714032128, -23115785720876030985251082161094656, -36666135771590926590555961824378880, -92166311633060302554011619295232000, -151804630166864412951135277706903552], [0, -619044909390918792257286742076293120, 2303933411596246270028782658822078464, -2090304579690902609752364349361487872, -612718344174129072954629534890590208, -264314651939230596293591415608311808, -86881549765180476280733469205594112, 28288474674855613657680500284719104, 173967200008300142959046664675917824, 270003141790574680258741460698923008], [0, 5029934804209916847305187285104852992, 8806307379408351452799610714796851200, 6883843442467003917484442915291791360, 3801220596604373658926890163644661760, 1526548763404039857096638109220601856, 499642865179766171447068063887785984, 122713716487682452762782974674468864, -61425938843814190706359866662846464, -10627799977979834269273610367533056], [0, -20818469685128125364630384976192339968, 3135048165088413837841533294778253312, 7804379021306379914244451076774297600, 5462305304016899013367193332239826944, 1615680585363100261218124526612643840, 260498597462807938258847309993345024, 215410490460954704441863427321757696, 63505173224933621343901307063238656, -65135913242763440348018032108371968]]), (1, 2, [[0, 0, -2708882403621854095867904, -5957213036386554851297853440, 7363093219358678080255164416, -5553616722649634010904395776, -4359824827642241586135688019968, 12637208876281310770486386360320, -11718544544074301898125907853312, 4255927585429716695732350615552], [0, 0, -56335854251173870986854400, -11208030906186496210475417600, 260506861504900878550846930944, 807468886716636472430521483264, -39878730893320485270576376578048, 27365483089827863509108615282688, 31341528100252223485914919206912, -35810763036017277075018550870016], [0, 0, 1926245536480679211451809792, -961167787386978752451561127936, 155771783526092547253108599685120, -51640512034310717150940111044608, -311227391920106784222262992044032, -250148982309509956288651527716864, -142798898645967275982363591442432, 30417175203876995060485058461696], [0, 0, -26754954294019105364778156032, 235976040065427534467911580123136, 119884114786014833672396816252928, 2562010352786380758144444792832, -257557767924501912369893147148288, 159705929529767717742836233273344, 611016204598664226036012355158016, 944474232382324144959005178986496], [0, 0, -56834548279076520413895373881344, -4859893751328284933490249874538496, 14261999080560877356900811481808896, -12812205688258699899500747949080576, 5094017719919289356548762010386432, 3945557770787736171081930796695552, 1972146931626516085489942728278016, -1115206750816866004575175319748608], [0, 0, -38383753994611691519249921945370624, 18689324080985206963853434449559552, -94912091827983921965977466870693888, -123451973370488727947002982816546816, -17329646441058164854040512757235712, -10107600549684473530045668333191168, -2233326164725749824859038864637952, 6139855026449521040523991074209792], [0, 0, 46050699711990921099798975631851520, 233005482788325944211648865045053440, 47848103259444368378090008466161664, -21979068715546988115835878358646784, 27454051167439172430232685222297600, 5549988115458859651921133338361856, -20450466013659487552520417729052672, -44450330422740379353033773420642304], [0, 0, -669595758206460234243269257148235776, 107107411053935480419103477778612224, 125670419842945263849436278538895360, 120717221660930977753619077160501248, 32875340381253466512514215997079552, 13394137660090819552720558858698752, -8926754447024847534315481052741632, -30583466271835393922920986777223168]]), (2, 0, [[0, 0, 578257196967707576216059904, 1324310503607338607236593221632, 20996860199812583347872023445504, 1920075926570995242568647704576, -31338611502854724665838953037824, -682689154240809124266621852975104, 4180709263803106383896990711808, 192236255786894910754681335578624], [0, 0, 26039149136240153136767959040, 187158939858201071363200691208192, -31466954764852509869708748521472, -486900298277882205041862666878976, -1600739840471874900706731002691584, 857358586076040765324828942008320, -3592335519513158245023230952734720, 2868921309280374102152150572335104], [0, 0, -1073112217297891314265986433024, -2337358549435749168452796378251264, 1337979782930190562996827562442752, 6155235567806530219226998725672960, 2578983835824278156374846533009408, -1575329983418288321807137942536192, -6662280460415768098891919997796352, -5220671640581930156842104114905088], [0, 0, -2999387891563417407853796308025344, 14906936580558221011081950750834688, -6058746672328436246719347529089024, -71981233984842830341637477620514816, 107730252233034582838043250700320768, -4072471498990532164208871176404992, -34298565895374879564158164680048640, 5123701248724571085082365955932160], [0, 0, -3938625039952182649022063006711808, -20918938995109052745139811333963776, -10990037166458384226311761920262144, 126206850381980727610489576217378816, 97450051992454104457749344844513280, 32396974045989381630059847459274752, 49977829516091997063319650186559488, 129934929504408588837584277054947328], [0, 0, -100208495606403997369850783252611072, 379170314233183671574299462542032896, -575741815839553580571866272691650560, 134666255585276964195352237293174784, -14175100904160714648085873586864128, -38427268156907571591756574609113088, -59054242479147840546313212295905280, -78565298716747755338290286322253824], [0, 0, -4848130773358098431190619297710866432, 2554814588905810925657600566803562496, 2627162959126113920461811437912719360, 472265476811428760889262869099577344, -3167255605293409806962728296775680, 83984674155198693246096825957482496, 57311541791232929148340591097020416, -12760118452210920688868793633472512], [0, 0, -7045747196174432986988827390532124672, -8272283406031028359723357673562832896, -4640078788366053830506762411259723776, -1760355271658281856108945379180937216, -462589942910588940961515259612364800, -112418438884628585172505054911922176, 110840163568322264089199969963081728, 104345985216192816764309405029105664]]), (2, 1, [[0, 0, -2676260076558377742761984, 2038574527845627252680163328, -4748010014239558484344438784, 3542639742581011702012182528, -3655109460712963618624250052608, 10926681612926634842111036358656, -9901474828918391716637384376320, 3717712389454661191856574955520], [0, 0, 2919192908254391653996953600, -4895927373478514129635645587456, -170899998298996714289898096427008, 87454382765416870534552985010176, -102425504866890317459558468943872, 243316373445547655790965678931968, 155648647378912914782949986009088, -401584880347612269942844063481856], [0, 0, -18219213121265725445916065792, -91118386858640993651803327299584, -314170657039915143159837196550144, 116486983151708589146041695076352, 632603232288256014263551090753536, -159439302448612160356051629113344, -521969625337923522308004789616640, -300080006597191431714894103183360], [0, 0, -581378488968822969491517341696, -927001820195958779827903262621696, 1684854737466686406252155096793088, -1353020227737139916587295855083520, -32461960528891349185701808701440, -41107205938164574894652217360384, -487684182987881039786444712837120, -1206009537384788707003630840971264], [0, 0, 152602811332002888105088423821312, -1049628470322320947257845097693184, 1765428105037816359938785508589568, -3948199878946006278083738756710400, 11960659420196659888116800470122496, 9469253403859218597549705147711488, 7537563985538231114525290725900288, 4009861531484242356515483013873664], [0, 0, 25803912096445870487000816319201280, -62064163785527016347982243926376448, 43996870244856901479875848028815360, 89217712080865122259448577036124160, 6274153925376606743769179874131968, 5994247426451746488403008161841152, 6564061095526095047360099414704128, 6038335525497796713827370128113664], [0, 0, -15888680313803448326906228760379392, -298616853517673448774289590069493760, -191469064427635845250016842969251840, -110307632590315891077680509019488256, -62373400150854436457114057211641856, -20099731279374670300425579231444992, 29465140284721809008805362775621632, 76251325473007347363909818468270080], [0, 0, -868916520645867048165351897616613376, -71657424471894806985630088104509440, 90320871325892009454361088419168256, 153278046170091078685296815987752960, 21301573820469538276137084529934336, 15695927588919645292612090725400576, 11015184016799534061840822203056128, 4156141016948616533403516029370368]]), (3, 0, [[0, 0, 0, -2803531570454275558566002688, 126776637925528404633803816960, -15423905453936939359606407168, 7695151582563836433830755958784, -18934119482503520723553663057920, 12816047772380762581549967212544, -3387839129953838522633855959040], [0, 0, 0, -28259724878583331785275342848, -90099664931187552623246966784, 11116620666064944975428190208, 13081313398505432969288739717120, -9286619566596745150473453961216, -17664420085467699011418899611648, 14787327729364003763085679525888], [0, 0, 0, -17257319608114532559726680473600, -419719012132306197268471681646592, 22816548128841539596249750044672, 516470374395132745429211179646976, 190523153742450403672920057446400, -167035683626379477693876710408192, -539376774780360131941790568677376], [0, 0, 0, 37390975375674849264410417954816, -336106864887351530132192895172608, 548920993917851779730713295716352, -732399259809644852518005287944192, -620916692009372658202173050454016, -593402090238073248773315328212992, -453287123865010125952830232592384], [0, 0, 0, -3315884002461828091735646257807360, 4127973577521589787635714552233984, -2499233870264716470116860370616320, 46718077116449116744885878128640, -765185271012600926920286419288064, -1951944024731005746462149314609152, -2832903430519266957683213260029952], [0, 0, 0, -71213172113025806758289803602558976, 21090110937137379785945242000162816, 96756706372192261238472684412600320, 22107164050295090010437254962479104, 18416039847527519984683681331544064, 17088224837912431402025662160044032, 12341495350652105394395058758746112], [0, 0, 0, -202667526379132707837453644718931968, -172984125217857025464278429724573696, -107708731922789205655793284350476288, -57224994169648326063845132187205632, -19308986465863030437309991899627520, 25118914330689397212346618606518272, 67142499394920930700204473845809152]])], []⟩
theorem solution : CWBounds.UpperBound 30 12 15 893 := by
  apply MomentCuts.proof 893 data
  decide +kernel
