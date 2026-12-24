import CWBounds
noncomputable section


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
  sigma (fun j => if bin a j * bin b (t-j) = 0 then 0 else bin a j * bin b (t-j) * f j) t

lemma oneSum_eq (A X : Finset (Fin n)) (t : ℕ) (f : ℕ → ℤ) :
    ∑ S ∈ A.powersetCard t, f (S ∩ X).card =
    oneSum (A ∩ X).card (A \ X).card t f := by
  have e : A ∩ X ∪ (A \ X) = A := by ext; simp
  have d : Disjoint (A ∩ X) (A \ X) := by rw [disjoint_left]; simp; tauto
  have h := split_sum _ _ d t (fun S => f (S ∩ X).card)
  rw [e] at h
  rw [h,oneSum,sigma_eq]
  refine sum_congr rfl fun j _ => ?_
  have hh (a b : ℕ) (z : ℤ) : (if a*b = 0 then 0 else a * (b:ℤ) * z) = a*(b:ℤ)*z := by
    rw [←Nat.cast_mul];split_ifs with h
    · simp [h]
    · rfl
  rw [hh]
  rw [bin_eq,bin_eq,← card_powersetCard,← card_powersetCard,← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const,sum_product]
  refine sum_congr rfl fun U hu => sum_congr rfl fun V hv => ?_
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  have v := (mem_powersetCard.mp hv).1
  have hd : Disjoint V X := by
    exact Disjoint.mono_left v (by rw [disjoint_left];simp)
  rw [union_inter_distrib_right,inter_eq_left.mpr (u.trans inter_subset_right),
    disjoint_iff_inter_eq_empty.mp hd,union_empty,cu]

def raw (m a b i r : ℕ) (f : ℕ → ℕ → ℤ) :=
  sigma (fun j => oneSum i (a-i) j (fun u =>
    oneSum (b-i) (m+i-a-b) (r-j) (fun v => f j (u+v)))) r


lemma raw_eq (Z X Y : Finset (Fin n)) (r : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ S ∈ Z.powersetCard r, f (S ∩ X).card (S ∩ Y).card =
      raw Z.card (I Z X) (I Z Y) (I Z (X ∩ Y)) r f := by
  have d : Disjoint (Z ∩ X) (Z \ X) := disjoint_left.mpr (by simp;tauto)
  have h := split_sum _ _ d r (fun S => f (S ∩ X).card (S ∩ Y).card)
  have e : Z ∩ X ∪ (Z \ X) = Z := by ext;simp
  rw [e] at h
  rw [h,raw,sigma_eq]
  have h1 : ((Z \ X) ∩ Y).card = I Z Y - I Z (X ∩ Y) := by
    rw [show (Z \ X) ∩ Y = (Z ∩ Y) \ (Z ∩ (X ∩ Y)) by ext;simp;tauto,
      card_sdiff_of_subset (by intro x;simp;tauto)];rfl
  have h2 : ((Z \ X) \ Y).card = Z.card + I Z (X ∩ Y) - I Z X - I Z Y := by
    have e1 := card_sdiff_add_card_inter Z X
    have e2 := card_sdiff_add_card_inter (Z \ X) Y
    rw [h1] at e2
    have hl : I Z (X ∩ Y) ≤ I Z Y := (compute Z X Y 0).2.2.1
    unfold I at *;omega
  refine sum_congr rfl fun j _ => ?_
  have h3 := oneSum_eq (Z ∩ X) Y j (fun u =>
    oneSum (I Z Y - I Z (X ∩ Y)) (Z.card + I Z (X ∩ Y) - I Z X - I Z Y) (r-j) (fun v => f j (u+v)))
  have e3 : ((Z ∩ X) \ Y).card = I Z X - I Z (X ∩ Y) := by
    have e4 := card_sdiff_add_card_inter (Z ∩ X) Y
    rw [inter_assoc] at e4; unfold I;omega
  rw [e3,inter_assoc] at h3
  refine Eq.trans ?_ h3
  refine sum_congr rfl fun U hu => ?_
  have h4 := oneSum_eq (Z \ X) Y (r-j) (fun v => f j ((U ∩ Y).card+v))
  rw [h1,h2] at h4
  refine Eq.trans ?_ h4
  refine sum_congr rfl fun V hv => ?_
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  have v := (mem_powersetCard.mp hv).1
  have hd : Disjoint V X := Disjoint.mono_left v (by rw [disjoint_left];simp)
  rw [union_inter_distrib_right,inter_eq_left.mpr (u.trans inter_subset_right),
    disjoint_iff_inter_eq_empty.mp hd,union_empty,cu,
    union_inter_distrib_right,card_union_of_disjoint
      ((d.mono u v).mono inter_subset_left inter_subset_left)]

def ball (Z : Finset (Fin n)) (r e : ℕ) := {S ∈ subs n r | (S \ Z).card ≤ e}

def inner (w a b t k : ℕ) (f : ℕ → ℕ → ℤ) :=
  if k > w then 0 else raw w a b t (w-k) (fun u v => f (a-u) (b-v))

lemma inner_eq (Z X Y : Finset (Fin n)) (k : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ S ∈ Z.powersetCard k, f (S ∩ X).card (S ∩ Y).card =
      inner Z.card (I Z X) (I Z Y) (I Z (X ∩ Y)) k f := by
  unfold inner
  split
  · rename_i h
    refine sum_eq_zero fun S hs => ?_
    obtain ⟨u,c⟩ := mem_powersetCard.mp hs
    have := card_le_card u
    omega
  · rename_i h
    rw [←raw_eq]
    have mem (j l : ℕ) (hj : Z.card-j=l) (S) (hs : S ∈ Z.powersetCard j) :
        Z \ S ∈ Z.powersetCard l := by
      obtain ⟨u,c⟩ := mem_powersetCard.mp hs
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset u,c,hj]⟩
    have inv (j : ℕ) (S) (hs : S ∈ Z.powersetCard j) : Z \ (Z \ S) = S := by
      rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hs).1]
    refine sum_bij' (fun S _ => Z \ S) (fun S _ => Z \ S) (mem _ _ rfl)
      (mem _ _ (by omega)) (inv _) (inv _) ?_
    intro S hs
    have hh (W : Finset (Fin n)) : I Z W - ((Z \ S) ∩ W).card = (S ∩ W).card := by
      have g := inter_subset_inter (mem_powersetCard.mp hs).1 (Subset.refl W)
      rw [show (Z \ S) ∩ W = (Z ∩ W) \ (S ∩ W) by ext;simp;tauto,card_sdiff_of_subset g]
      have := card_le_card g
      unfold I;omega
    rw [hh,hh]

def product (n w a b c t r e : ℕ) (f : ℕ → ℤ) :=
  sigma (fun j => raw (n-w) (w-a) (w-b) (c-t) j (fun x y =>
    inner w a b t (r-j) (fun u v => f (x+u) * f (y+v)))) (min r e)

lemma ball_sum (Z : Finset (Fin n)) (r e : ℕ) (F : Finset (Fin n) → ℤ) :
    ∑ S ∈ ball Z r e, F S =
    ∑ j ∈ range (min r e+1), ∑ U ∈ (univ \ Z).powersetCard j,
      ∑ V ∈ Z.powersetCard (r-j), F (U ∪ V) := by
  have d : Disjoint (univ \ Z) Z := disjoint_left.mpr (by simp)
  have h := split_sum _ _ d r (fun S => if (S \ Z).card ≤ e then F S else 0)
  rw [show univ \ Z ∪ Z = univ by ext; simp] at h
  have hg : range (min r e+1) = (range (r+1)).filter (· ≤ e) := by ext; simp
  rw [ball,subs,sum_filter,h,hg,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_sum_zero]
  refine sum_congr rfl fun U hu => sum_congr rfl fun V hv => ?_
  obtain ⟨u,cu⟩ := mem_powersetCard.mp hu
  have v := (mem_powersetCard.mp hv).1
  have h : (U ∪ V) \ Z = U := by
    ext x
    specialize u (x:=x)
    specialize v (x:=x)
    simp only [mem_union,mem_sdiff,mem_univ] at u v ⊢
    tauto
  rw [h,cu]

lemma product_eq (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) (r e : ℕ) (f : ℕ → ℤ) :
    ∑ S ∈ ball Z r e, f (S ∩ X).card * f (S ∩ Y).card =
      product n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) r e f := by
  rw [ball_sum,product,sigma_eq]
  refine sum_congr rfl fun j _ => ?_
  have h1 := raw_eq (univ \ Z) X Y j (fun x y =>
    inner w (I Z X) (I Z Y) (I Z (X ∩ Y)) (r-j) (fun u v => f (x+u) * f (y+v)))
  rw [card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin,hz,diff,diff,diff,hx,hy] at h1
  refine Eq.trans ?_ h1
  refine sum_congr rfl fun U hu => ?_
  have h2 := inner_eq Z X Y (r-j) (fun u v => f ((U ∩ X).card+u) * f ((U ∩ Y).card+v))
  rw [hz] at h2
  refine Eq.trans ?_ h2
  refine sum_congr rfl fun V hv => ?_
  have d : Disjoint (univ \ Z) Z := disjoint_left.mpr (by simp)
  have hd := d.mono (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1
  rw [union_inter_distrib_right,union_inter_distrib_right,
    card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),
    card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]

def mix (n w a b c t r e : ℕ) (f : ℕ → ℤ) := product n w (min a b) (max a b) c t r e f

def glob (n w a r : ℕ) (f : ℕ → ℤ) := raw n w w a r (fun x y => f x * f y)

lemma mix_eq (hz : Z.card = w) (hx : X.card = w) (hy : Y.card = w) (r e : ℕ) (f : ℕ → ℤ) :
    ∑ S ∈ ball Z r e, f (S ∩ X).card * f (S ∩ Y).card =
      mix n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) r e f := by
  rcases le_total (I Z X) (I Z Y) with g|g
  · rw [mix,min_eq_left g,max_eq_right g,product_eq hz hx hy]
  rw [mix,min_eq_right g,max_eq_left g,show I X Y = I Y X by unfold I;rw [inter_comm],inter_comm X Y,
    ←product_eq hz hy hx]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma hole (hc : IsCode n d w C) {r e : ℕ} (hr : w+2*e < r+d/2) (f : ℕ → ℤ) :
    ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, mix n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) r e f ≤
    ∑ X ∈ C, ∑ Y ∈ C, glob n w (I X Y) r f := by
  let H (S : Finset (Fin n)) := (∑ X ∈ C, f (S ∩ X).card)*(∑ X ∈ C, f (S ∩ X).card)
  have hg (Z) (hz : Z ∈ C) : ∑ S ∈ ball Z r e, H S =
      ∑ X ∈ C, ∑ Y ∈ C, mix n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) r e f := by
    simp only [H,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun X hx => ?_
    rw [sum_comm]
    exact sum_congr rfl fun Y hy => mix_eq (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy) r e f
  have h : ∑ S ∈ subs n r, H S = ∑ X ∈ C, ∑ Y ∈ C, glob n w (I X Y) r f := by
    simp only [H,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun X hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Y hy => ?_
    have g := raw_eq univ X Y r (fun x y => f x * f y)
    simp only [card_univ,Fintype.card_fin,I,univ_inter,hc.1 X hx,hc.1 Y hy] at g
    exact g
  rw [←h,←sum_congr rfl hg,←sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => mul_self_nonneg _)
    intro S hs
    obtain ⟨Z,_,g⟩ := mem_biUnion.mp hs
    exact (mem_filter.mp g).1
  · intro X hx Y hy ne
    apply disjoint_left.mpr
    intro S hs ht
    obtain ⟨u,cu⟩ := mem_filter.mp hs
    have v := (mem_filter.mp ht).2
    have z : S.card = r := (mem_powersetCard.mp u).2
    have a := card_union_le (S \ X) (S \ Y)
    rw [show S \ X ∪ S \ Y = S \ (X ∩ Y) by ext;simp;tauto] at a
    have l := card_sdiff_add_card_inter S (X ∩ Y)
    have g : (S ∩ (X ∩ Y)).card ≤ I X Y := card_le_card inter_subset_right
    have b := Dbound hc hx hy ne
    rw [←dist (hc.1 X hx)] at b
    have hl : I X Y ≤ w := (card_le_card inter_subset_left).trans_eq (hc.1 X hx)
    omega
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

abbrev Vec := List ℤ
def atV : Vec → ℕ → ℤ
  | [], _ => 0
  | v::_,0 => v
  | _::vs,k+1 => atV vs k

def gram (a b : ℕ) : List Vec → ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun v _ s => atV v a * atV v b + s)

lemma gram_nil (a b : ℕ) : gram a b [] = 0 := rfl
lemma gram_cons (a b : ℕ) (v : Vec) (vs : List Vec) :
    gram a b (v::vs) = atV v a * atV v b + gram a b vs := rfl

abbrev Blocks := List (ℕ × ℕ × List Vec)
abbrev Strips := List (ℕ × ℕ × ℤ)

def strips (a b : ℕ) : Blocks → Strips :=
  List.rec (motive := fun _ => Strips) [] fun p _ s =>
    let g := gram a b p.2.2
    if g = 0 then s else (p.1, p.2.1, g)::s

def accumulate (n w a b c t : ℕ) : Strips → ℤ :=
  List.rec (motive := fun _ => ℤ) 0 fun p _ s =>
    p.2.2 * evalH w p.1 a b t * evalH (n-w) p.2.1 (w-a) (w-b) (c-t) + s

def tri (n w a b c t : ℕ) (B : Blocks) : ℤ := accumulate n w a b c t (strips a b B)

lemma tri_nil (n w a b c t : ℕ) : tri n w a b c t [] = 0 := rfl
lemma tri_cons (n w a b c t k j : ℕ) (vs : List Vec) (bs : Blocks) :
    tri n w a b c t ((k,j,vs)::bs) = gram a b vs * evalH w k a b t * evalH (n-w) j (w-a) (w-b) (c-t) +
                    tri n w a b c t bs := by
  change accumulate n w a b c t (if gram a b vs = 0 then strips a b bs else (k,j,gram a b vs)::strips a b bs) = _
  split
  · rename_i h; simp [h,tri]
  · rfl

lemma Hflip (k a b c z : ℕ) : H k a b c z = H k a c b z := by
  induction k generalizing a b c z with
  | zero => rfl
  | succ k ih => rw [H,H,ih (a-1) b c,ih a (b-1) (c-1)]; ring

lemma tri_sw (n w a b c t : ℕ) (B : Blocks) : tri n w a b c t B = tri n w b a c t B := by
  have eg (vs : List Vec) : gram a b vs = gram b a vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => rw [gram_cons,gram_cons,ih,mul_comm]
  have ef (m k a b u : ℕ) : evalH m k a b u = evalH m k b a u := by
    unfold evalH; simp only [normN_eq,Hf_eq]; rw [Hflip,show m+u-a-b=m+u-b-a by omega]
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨k,j,vs⟩ := z
    rw [tri_cons,tri_cons,ih,eg,ef w,ef (n-w) j (w-a) (w-b)]

lemma gram_nn (hc : IsCode n d w C) (hz : Z ∈ C) (k j : ℕ) (vs : List Vec) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, gram (I Z X) (I Z Y) vs *
      evalH w k (I Z X) (I Z Y) (I Z (X ∩ Y)) *
      evalH (n-w) j (w-I Z X) (w-I Z Y) (I X Y-I Z (X ∩ Y)) := by
  induction vs with
  | nil => simp [gram_nil]
  | cons v vs ih =>
    simp only [gram_cons,add_mul,sum_add_distrib]
    refine add_nonneg (le_trans (pp k j Z (univ \ Z) (C:=C) (fun X => atV v (I Z X))) (le_of_eq ?_)) ih
    refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
    rw [mul_assoc _ (E ..), evalpp k j (hc.1 Z hz) (hc.1 X hx) (hc.1 Y hy),← mul_assoc]

lemma tri_nn (hc : IsCode n d w C) (hz : Z ∈ C) (B : Blocks) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, tri n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) B := by
  induction B with
  | nil => simp [tri_nil]
  | cons z B ih =>
    obtain ⟨k,j,vs⟩ := z
    simp only [tri_cons,sum_add_distrib]
    exact add_nonneg (gram_nn hc hz k j vs) ih

lemma diag (hx : X.card = w) (hy : Y.card = w) : I X Y = w ↔ X = Y := by
  constructor
  · intro e
    have h : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by change _ ≤ I X Y; omega)
    have g : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by change _ ≤ I X Y; omega)
    exact h.symm.trans g
  · rintro rfl; simp [I,hx]

lemma ds (hc : IsCode n d w C) (b : ℤ) :
    ∑ X ∈ C, ∑ Y ∈ C, (if I X Y = w then b else 0) = C.card * b := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun X hx => ?_
  calc
    _ = ∑ Y ∈ C, (if X = Y then b else 0) :=
      sum_congr rfl fun Y hy => by simp only [diag (hc.1 X hx) (hc.1 Y hy)]
    _ = _ := by simp [hx]

structure Pair where
  K : ℤ
  rs : List (ℕ × ℕ)
  r : ℕ
  e : ℕ
  res : List (ℕ × Vec)

def val (n w m : ℕ) (p : Pair) (a : ℕ) : ℤ :=
  p.K + lp n w a p.rs - if a = w then p.K*m-1 else 0

lemma pair_pos (hc : IsCode n d w C) (hne : 0 < C.card) (p : Pair) :
    0 < ∑ X ∈ C, ∑ Y ∈ C, val n w C.card p (I X Y) := by
  simp only [val,sum_sub_distrib,sum_add_distrib]
  rw [ds hc]
  simp only [sum_const,nsmul_eq_mul]
  have h : (0:ℤ) < C.card := by omega
  linarith only [h,lp_nn hc p.rs]

def residual (n w a b c t r e : ℕ) : List (ℕ × Vec) → ℤ
  | [] => 0
  | (V,v)::rs => V*((if c=w then glob n w a r (atV v) else 0) - mix n w a b c t r e (atV v)) +
      residual n w a b c t r e rs

lemma res_nn (hc : IsCode n d w C) {r e : ℕ} (hr : w+2*e < r+d/2) (rs : List (ℕ × Vec)) :
    0 ≤ ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C,
      residual n w (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) r e rs := by
  induction rs with
  | nil => simp [residual]
  | cons s rs ih =>
    obtain ⟨V,v⟩ := s
    simp only [residual,sum_add_distrib,←mul_sum,sum_sub_distrib]
    refine add_nonneg (mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr ?_)) ih
    refine (hole hc hr (atV v)).trans (le_of_eq ?_)
    refine sum_congr rfl fun Z _ => sum_congr rfl fun X hx => ?_
    rw [sum_eq_single_of_mem X hx]
    · simp [I,hc.1 X hx]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]

lemma res_sw (n w a b c t r e : ℕ) (g : valid n w a b c t) (rs : List (ℕ × Vec)) :
    residual n w a b c t r e rs = residual n w b a c t r e rs := by
  induction rs with
  | nil => rfl
  | cons s rs ih =>
    obtain ⟨V,v⟩ := s
    rw [residual,residual,ih]
    split
    · have : a = b := by unfold valid at g;omega
      rw [this]
    · simp only [mix,min_comm a b,max_comm a b]
def flux (w m : ℕ) (v : Vec) (a b c : ℕ) : ℤ :=
  atV v a + atV v b - (if c=w then 2*m*atV v a else 0)

lemma flux_sw (v : Vec) {m a b c t : ℕ} (g : valid n w a b c t) :
    flux w m v a b c = flux w m v b a c := by
  unfold flux
  rw [add_comm]
  split
  · have : a = b := by unfold valid at g; omega
    rw [this]
  · rfl

lemma flux_zero (hc : IsCode n d w C) (v : Vec) (Z : Finset (Fin n)) :
    ∑ X ∈ C, ∑ Y ∈ C, flux w C.card v (I Z X) (I Z Y) (I X Y) = 0 := by
  have red (X) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then 2*(C.card:ℤ)*atV v (I Z X) else 0) =
          2*(C.card:ℤ)*atV v (I Z X) := by
    rw [sum_eq_single_of_mem X hx]
    · simp [I,hc.1 X hx]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [flux,sum_sub_distrib,sum_add_distrib]
  rw [sum_congr rfl red]
  simp only [sum_const,nsmul_eq_mul,←mul_sum]
  ring
structure Cert where
  p : Pair
  blocks : Blocks
  ms : List ℕ
  v : Vec

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  flux w m s.v a b c + (tri n w a b c t s.blocks + residual n w a b c t s.p.r s.p.e s.p.res + if c=w then val n w m s.p a else 0)

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (hr : w+2*s.p.e < s.p.r + d/2) :
    0 < ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by
  simp only [Fword,F,sum_add_distrib]
  simp only [flux_zero hc, sum_const_zero,zero_add]
  refine add_pos_of_nonneg_of_pos (add_nonneg (sum_nonneg fun Z hz => tri_nn hc hz s.blocks) (res_nn hc hr s.p.res)) ?_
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
    unfold F; rw [flux_sw _ g,tri_sw,res_sw _ _ _ _ _ _ _ _ g]; split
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

lemma reject (s : Cert) (hr : w+2*s.p.e < s.p.r + d/2) (hc : IsCode n d w C) (hne : 0 < C.card)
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
  have p := posF hc hne s hr
  have q : 0 < ∑ X ∈ C, ∑ Z ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by rw [sum_comm];exact p
  have u : 0 < ∑ X ∈ C, ∑ Y ∈ C, ∑ Z ∈ C, Fword w C.card s Z X Y := by
    refine lt_of_lt_of_eq q (sum_congr rfl fun X _ => sum_comm)
  exact (not_lt_of_ge g) (add_pos (add_pos p q) u)
end MomentCuts
namespace MomentCuts
open CWBounds Finset

def checkRow (n d w m : ℕ) (s : Cert) (a : ℕ) : Bool :=
  (allowed w d).all fun b =>
    if a ≤ b then (allowed w d).all fun c =>
      if b ≤ c then (List.range (a+1)).all fun t =>
        if b+c ≤ w+t ∧ 3*w+t ≤ n+a+b+c then decide (sym n w m s a b c t ≤ 0)
        else true
      else true
    else true

def check (n d w m : ℕ) (s : Cert) : Bool :=
  (allowed w d).all (checkRow n d w m s)

theorem proof {n d w : ℕ} (u : ℕ) (s : Cert) (hr : w+2*s.p.e < s.p.r + d/2) (ck : check n d w (u+1) s) :
    UpperBound n d w u := by
  intro C₀ h₀
  by_contra! hbad
  obtain ⟨C,sub,hm⟩ := exists_subset_card_eq hbad
  have hc : IsCode n d w C :=
    ⟨fun x hx => h₀.1 x (sub hx),fun x hx y hy => h₀.2 x (sub hx) y (sub hy)⟩
  change C.card = u + 1 at hm
  apply reject s hr hc (by omega)
  intro a ha b hb c h ab bc t v
  rw [hm]
  unfold valid at v
  unfold check checkRow at ck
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

def gram_0_0 : List Vec := [[777850471933006410520515837952, 644191952999229070702698037248, 5923398322927449302193118642176, 579642487946438981144618729472, 8552199429551966751501058048, 1316497429457644522352884362248192, 1112341312972648775667742565990400, 8435674010953634500711530102784, 0, 0, 0, 0, 0, 0, 10088060070444819712885848539136], [757554066669590271888457728000000, 148178773503628736303575848714240, 19751539858758548114796653314048, 213152653951949805963746180333568, 157554731185272332059238465536, -19017228248052344210797987043999744, 22471138188844398267929168460120064, 4719496244308763727607229401006080, 0, 0, 0, 0, 0, 0, -17907713907914161602211763716096], [-1220052353816287898702865351311360, 3028350499639683349293501173989376, -685817226358881272315021895925760, -246318586522835797906624018907136, 6008414279712867642224970563584, 6629703613643619180483241211592704, -8349220562883208876484340033257472, 66582939378760945428508259970449408, 0, 0, 0, 0, 0, 0, 72015799922189671383362936242176], [-122418466222377381332754045515857920, -51024818421743988548123046682034176, 519763459791643191465680646904479744, 196327593669690677169526694477824000, 641998162610764672543780931371008, -1732446770004437280338667242520576, -646218461155896026946291319701504, 6261554103854403382251409612210176, 0, 0, 0, 0, 0, 0, -11669388336840437744768797877731328], [519408174816368314808112191908085760, -1399176659925644133137156155805532160, 309227833390175938303277736329740288, -856507760055222546382611366964887552, 6175944871659902587451677108862976, 6601758255439174073835903346802688, -9745319569511060376461576622833664, 71215867547854488649584794314735616, 0, 0, 0, 0, 0, 0, 70402261357349070083633326233485312], [122934852175394557478155640211767296, -1651133908543287853016935013290082304, -1042396420019275515791114462616879104, 2413971737404635948212594748724084736, -14868152614876435591551265382858752, 16473262214706659573259446324822016, -16237522547399520710369451744165888, 71706286286859255675353897707241472, 0, 0, 0, 0, 0, 0, 149999796336843968043856102269386752], [-3129050224245077053670577409190002688, -837584107586437340131623796025065472, -644467842360987268856462465984102400, -536153646261631347691779582840537088, 28163953859246952036316611018152214528, -57435819587839568466804159199313920, 71475106308818074352570806202007552, -16055254043840126131567583471599616, 0, 0, 0, 0, 0, 0, 307857375252999842978337350829998080], [725441091766009168460137608198911688704, 197812892899024068615943005428655325184, 128653822929575363030799628565894660096, 158605132760515872779886693647548153856, 93289927161930871020843384611471884288, 13432057564904652058191451573863841792, -16666226811000789643396164106701504512, 2848700331422248726076152816387227648, 0, 0, 0, 0, 0, 0, -70903767604652114974832763470386036736], [-1117131562304825671582711160414629003264, -1336172910418598250614026184254025629696, -722187249845680727096231894915005546496, -128970835754946019517222269627427454976, 332679424656861897732893701138546688, 65723523843228097716371493627336065024, 79272859792075338098931884866670690304, 53910296824863953300464930740592705536, 0, 0, 0, 0, 0, 0, -16759994054626344962146379475611153334272]]
def gram_0_1 : List Vec := [[-16287271873029767902667443535872, -3540523685857363228544867500032, -32682656580609968038468848189440, -633759900951620076009936650240, -4120267311988992607451611136, 1030995369104194061334866401689600, -1476671852443091230096595059998720, -9878971108757551400505021825024, 610820492427751249855189388099584], [-110763621486829152253737852469248, 120826831583546799131127630004224, 585451708634102903674964876984320, 123310723968671644488082458148864, 141766260511729162968333549568, -26824129218230210453692361998336, -2658600633726516002654486949527552, 585138807187606593565821602103296, -6343285184784600917229385220620288], [-38339644380624861332308517453824, 2075413987113115186007482071777280, -3177666929219829921227021756661760, -1959741498302402405227587568664576, -1843270370913713512893422501888, 17807285426185160296792700779233280, 10766495780599262680499893190000640, 9063205625366576910494547291668480, -4042898743777371678843053656768512], [3017087992672524964990426032373760, 5797376917047572148897103331983360, -45206431210477981962260852183662592, 17157003454516863159863581123543040, 826512937488670773039389999104, -13907986258791089659652702705025024, -8127575564231350779691164640477184, 24389156435851220014612577802780672, 1933989099802026214465132168216576], [12598832118291553877512377369362432, -34617032191580923505850281879404544, 163325217065319846019970449578917888, -206186101908413824218710901526626304, 8189021410215790035475293158768640, -120065384591761086612073203980304384, -61067907611274228363350748558262272, 360115993676336601466556318908153856, 69508264194862809713346188178096128], [-74720121078746381543584377191006208, 315575838926586037991741593915228160, -678285273369552678093255958828417024, -1252195115205664759842573508822433792, 4238317763060270140559808894395744256, -43404514655949827481617412837605376, -53286414421662549045256988980674560, -476767267671185828943369036621676544, -100996350663645584298117898004594688], [2431279653662482044755358398883561472, 2696223177729729480876332231669317632, -8152047818380334473205210776669782016, -16064043261874029974063373470668947456, -6848369188009157090585071312766500864, -653538395069724368159201943179231232, -770550640475607687144358384999858176, -5283992817278748467539165987553148928, -1217625132977668005428444984460181504], [-31268728255774758903588720021380005888, 139907726132479757964163810649624805376, 24027853553273054317589212603258765312, 7475340293544528945815059110324862976, -4536299639414353812120865150850826240, -8885373450152143277701380167585234944, -3676095575805912126609398944103399424, 3008763765331047806691552260400349184, 7429666929881397140702317986055192576], [-766753683063916509513249127404759154688, -153300558781335696877612752269593280512, -93657045951882470822352588365157629952, -78855008259864584302033135391687573504, -39808190560641556299146480602016907264, -13285654592128133042358740611055484928, 1697980645675971204073070554163183616, 6141483396245158914641821196340953088, 201843155378463467134338799088173056]]
def gram_0_2 : List Vec := [[0, -474550247167836525585670078464, -3780407487692240729104827023360, -544494440116370656948245233664, -2818891165376078885666422784, 151876312138639659603301844910080, -288336578467279185274587437858816, -2721492931105658433365923069952, 147546939883331392263076492345344], [0, 49259815437395067208812898287616, 266253445028447939510703115730944, 19363533567180426574151664271360, 4428725420238497425534222336, -1376537141683265544257579016781824, -761812854825224261631969582907392, 195634274953498130193511077642240, -61148296122507681612675082616832], [0, -115544547585519961588026530856960, 474864710743293124375390644600832, 153648305471240233358415829663744, -57003202669839967550164697088, -540406599307818282063140296327168, 757450092455472550762896833904640, -849789624125458794749179925102592, 2033162084287940965333511780171776], [0, -143249046461902362506664286879744, 430916083161487013295684289822720, 461892644437682056534450044403712, 1999943468218093874502405455872, 212768268372857024654983101939712, 882184745744651136270952327806976, 4838398349526195330118459446001664, 1606484698688942829494157717798912], [0, -1190357909857477399250543942041600, 9634844214228690147856407787995136, -8497112366376547915516098216198144, -4584373151088290721535839174656, 1692343782069141070158720927793152, 167082704010968659929247860654080, 211351723428581794362801455628288, -1199913573321458429504700446408704], [0, -25604591335817668308002350229880832, 126153577566813211222204650969104384, 157564925335298230804189416639168512, -342290273348019666734179356942270464, 28918809955463596452197067969789952, -6345244491717740872049895401324544, -14157915516135390790024494713929728, -38703543119264206937780038790021120], [0, -1451981355471364148699105555627638784, 2200685075531927377447850272373080064, 2890338867321365063758051979430985728, 2389069124960604290950748330516283392, 491882150541572383884640665129189376, -148734984983655710014942898521374720, -264895239276824310571143766634135552, -739432062172625028801285259905728512], [0, -34101553399234492123974208180457570304, -9203086556542322984983211886275198976, -6245916408374562718819424663502848000, -3997520153841254618217012785187913728, -2552686464584253316560904643093200896, -882782836562473644060586260389953536, 500812664314766518350135556273340416, 543084991106115501099625961094119424]]
def gram_0_3 : List Vec := [[0, 0, 82873368560724921989705236480, 5515765367903788582307889152, -8407910964466199484694528, 15596096306019535755200700612608, -23400364591041803171623520436224, 2207734298754019424110379008, 9040844868188913275227009449984], [0, 0, 3195903163391139607500568920064, -1060958216934311434634164961280, -6554681956497729199271837696, 55049434891205134772216935743488, 79553703067318402336201570779136, -15447510593128169731996650569728, 110919331488112315044900125016064], [0, 0, 27301063864617827782060926828544, 2776437088825451227397731909632, 4453759596788508878576812032, -158410117183014211362423291510784, -58794088874362725161736391884800, 5826139301961994493783158292480, 120838885753535084527010795487232], [0, 0, 708997285547115900739615100764160, -2569474974652721302365105769414656, -18663004823174705410211840000, 60422624394767245585469660987392, 30564430648539604845864702443520, 479240698808172458422082989981696, -30172031592915197110720898531328], [0, 0, 48891015842509163886786771943424, -3165631497795148413876080484548608, 242231570730230495797128114208768, -1060893399101950269821784583831552, -1117956656560362888169713720885248, -16906570123452305481275107610460160, -1057872522791217121653408676184064], [0, 0, -8032716332471128690435036878471168, -1987148885280896640431336011595776, 71993762240683114229428068032708608, -667178352099159033073835914035200, -146916194269755371474005346222080, 1379044227660326562948933352423424, 845242352442781131809187711418368], [0, 0, 1741253890577401938087930080578764800, 471331935441289353415849391215869952, 212428488129512128577088211273121792, 158780482290367069855109045825830912, 46642307586087968890930093579304960, -82621819274217687507643995816722432, -169412024148081665254152142432763904]]
def gram_1_0 : List Vec := [[0, -38173562958025127792267182997504, -230472814855533866502860658704384, 5570288045790731814376742846464, 18478957917695542041612648448, 1629432816684379315726440755888128, -2743219024168710344838244152115200, -149632957985340716238406678478848, 2546870261694083871108312640520192], [0, -458836350688025304709650727305216, 1407177535160839972236961979039744, -674559298948316786446756267163648, -1319945985822149333265281974272, -197905439316147491664790277849088, 9454855512713695223696427386404864, -4254086681830423692712614488440832, 10182387462047815827834267970306048], [0, 4233947824813593260073998891352064, -5052602496409146729431412856848384, -7422731816833575104181864067235840, -1505552292377263167324263809024, 30536735150869532369966142138089472, 14031159038717628645775155470008320, 20155071598167109068798462561091584, -3617250938815312118086722121629696], [0, -24251089594785042980175711928582144, 87699070491346822738258594099101696, -38456937604415900648747390958829568, 74683374639191278277256470855680, -20789507982691116296315746287353856, -8976037397304100580414759492386816, 53250727316650114378893330953011200, 14417950680876973483072358436569088], [0, 421719762621111946397096587443568640, -1079381970679067102300188448579911680, -1312451666888154081566743781066145792, 3471827926515562069512062924606144512, -843231928691432246755961476470538240, -90654582775899694562874422462513152, 567812927547959188176864554195615744, 386688268429553755864259165331390464], [0, -89600435292388393570334568808972288, 3261378499228015084301294588290662400, -5282791883892828353816881172483932160, 1424498475980813358557315371263590400, 3777892637031917155684222093462863872, -565031054232324225428964606885232640, -7001569978913654205651188340530085888, -3131628987919755247177910084517756928], [0, -21636665057667643168462717105880432640, 15843626178508690867645186459981316096, 34555968119283838897038767933481811968, 25317323236232486381339967873053884416, 14339913892961288830255378200644288512, 3127215726965159574002933418965336064, -3552088092923474313885230062695874560, -4981084532133306751467512335832186880], [0, -230752135997191379115474437707510317056, -98733682000444527206594038809082462208, -73411028882629811640364471699378274304, -32116528794681692396806971743444926464, -6697395781460204501230478408412037120, 3728291215532083995482105840052207616, 3567916662452366310340045943139729408, -3722291277297221315846002584477237248]]
def gram_1_1 : List Vec := [[0, -22533861085782224204013340983296, -121584481319682725557478149324800, -6870628824547682910880514703360, 24161547376974562230697721856, 944475649436594777810927171403776, 2298235001613564239873631584256, -104034283705102504803996499181568, 466285317434141380320119599661056], [0, -116134350229033019393111884824576, 508951196835543117453691963047936, 131970119356177139363665862983680, -25247356325407619239542521856, -890630082115055523355582022025216, 870168061693491185393178949713920, -511034425600946469341041623302144, 1814733968124917999086440489680896], [0, 204723005237001348929786929479680, 197156006612465238319911281885184, -308208198858918339880474239827968, 216000489704964772635388936192, -1043499414305749433114379174281216, -6107598743456143185916524138332160, -3354326105827234201034164164100096, 1452111542829968415044502537895936], [0, 1065710472763023051622676097400832, -7837466597130605513772931519348736, 9353872464341622526672011521949696, -2247991568310118871443754188800, -1704687313281990571224701245325312, -1436574928419610749929709476249600, 2862555377488103456444328110456832, 2244352125156261243186833898078208], [0, -11820862581621955377183800013357056, 67916734289974042183445829583372288, -11396722759920057203966897454841856, -22910733768086453500694287479734272, -1815968977169816140217136032251904, -66861206890251671246138362258522112, 150213564888151716595838101439381504, 54493811115201458088948631779409920], [0, 14633057305383756227294328845762560, -111114939738237495499699828188774400, -140375453441938294630286173325492224, 420378214516635328131437635884285952, -34148302755039308848202066882985984, -18580141599934415985237034587389952, 75915756109058250252263695820259328, 55841444346385427798653651623346176], [0, -2327215045876697078170035137095401472, 4502186366423387755741871567489990656, 4826873814811561695077030516416839680, 3315197146111432477331401407660556288, 1135838486531909381262928824726716416, -191129362941617909637267146753966080, -920266074316338134446004187938422784, -1372621693805243254431272428193710080], [0, -47832741885578811516914650168908840960, -13346364445096387727976518390646833152, -6678714188268050590224583622211403776, -4507689966945671138091916965504352256, -3052400331577641171385917555775373312, -1271912639080491174349261993853059072, 337127559105035287854409271054696448, 374381401782943199475951041580630016]]
def gram_1_2 : List Vec := [[0, -14021591410796184570720944128, -220293175605704829669342183424, -11197498101194794672681123840, -14297605569228108227149824, -17436944010973046985323127504896, 23985706599672507460566288171008, 37924049822304135663396585472, -12239644368282648109366567239680], [0, 31876229622247034957382811648, 14345103219227499914871009443840, 808481534757821618086360383488, 1465507456750755333760090112, -86810615598606659665463131242496, -21726266434637823219382043541504, -508632600934808538277910413312, 80835933142783920228392973107200], [0, -19009787865519337566723708551168, 1760085087877804278098891374592, -87249545984108698937450643324928, -12037289471773592069899026432, -277611218442285422370984581660672, -410692500676539903120514194866176, -412272345739468619257510944047104, -410537892062942726077999631826944], [0, -24938652661224573180426359668736, -353814503136735443226884741005312, 1213721664244866789344720373940224, -121670421665052070903766056960, 210602005274314450694034740477952, 335962837930688919425927216103424, -1092443379988044092263371672387584, 360249254828475960485249927872512], [0, 26120687980945138522318377582592, -429484931379298693173955274997760, 1879930540355824729459424480985088, 1152639067982499504669740498944, -584704077895766374856853129527296, -830544720431691872306019801497600, 1600568053180023271757863796604928, -783670962248749844346691454500864], [0, 5732540005991251287556115922944000, -2066893612197510416587164024307712, -532818286110153488927219083378688, 1098682838605991193706556817408, -195872653712083536687451944779776, -89239161023490857476801041530880, -74087103321110167138604230377472, 135057512261762023119612983377920], [0, 1765741848788139467129605639372800, 4504972544962491418379921295147008, 1191618318030151043593241047859200, -54669153791376654271129135010021376, 347456004666508020620250283245568, 83095174411396505355732090093568, -214317624415013370654884729192448, -416951407215666985429306655637504], [0, 914391584270821356939152853854846976, 2348678288140940596686555514287423488, 614360763634651125911203407821012992, 239807139931427484962321460134674432, 183831449818044430188912107017207808, 47019443962386538616615480942657536, -119684227460950425846363295869566976, -214001706117494535691445345905016832]]
def gram_1_3 : List Vec := [[0, 0, 275545269151774378395959296, 22983696411954507879022592, -121111449917264989519872, -1067915172835619350373136859136, -750315091882389676671996264448, 2725460051393492907188027392, 1957142262087695264115127746560], [0, 0, 1116462909901855398882705408, 169604620827483784077115392, -256788970679112579416064, 2105344643710462179298619949056, -2315280329858560289031384465408, 2368754109987408337537335296, 261162899630565298015699992576], [0, 0, -590400981000505486278769246208, 22432044730658901544826568704, 56466026357485652349550592, -10067470130170531801729542914048, -10216282143022956169098545856512, 51850692664516719910104072192, -9409951584015573182873346244608], [0, 0, -611091056378973073958965870592, 371834554761473967941557944320, 27033592292188606324914782208, -256338548865056119899300036608, -396139533849901606114921807872, -149971839212495149836621823606784, -82812170885722188148713193472], [0, 0, -246324429521070274452156399484928, -5274843768621295200534014197760, -7148679316129581158235111424, 5018874335451376734939937505280, 4973358135063087454035933921280, 966321242076267438420313243648, 4678596437604481000232666005504], [0, 0, 7331228655204889451885045481472, -343645791373980644391231049170944, 2077326582563194202673381376, -403823743993191904399109128192, -432841953600044549911252828160, -879850191899466688092266561536, -382057659303626406298879262720], [0, 0, 226931837278414849044373307392, -39921460711384142212122017792, -8031673057896501214436832439173120, -23022376276568022876183068672, -23693348257846452346461093888, -1448682229919168433648463511552, -20156652357616850162342166528]]
def gram_2_0 : List Vec := [[0, 0, -901481256201883943830082813952, -69435817770545114723458744320, -7150063480849388862963712, 126994983429537609290323849117696, -242152567894060948965376774897664, -1918646511910600605431238754304, 121948562030441226781307244118016], [0, 0, 401851300229386155644938964959232, 38399560721197129907251164741632, 18069527155104533386442571776, -1950563923006074107519477693284352, -900087438710077670607955467173888, -4820129030905400823901186949120, 246899410394652578169775508684800], [0, 0, 543488659045179259542933981888512, -1267317771032748179291748303896576, 1289688879116222394797742096384, 530150223789491218649909351677952, -2454285673545588781731982033813504, 6376387458852531809701614680276992, -5321932502647756337898329034719232], [0, 0, 3345232519001872700766615137943552, -9683122656528183025275789348175872, -10446743341647774703186004148224, 1008485175489434000985469002711040, -3026593058898802547287694984085504, -9459216144218160512730647760994304, -7189715138879260998956576042647552], [0, 0, -36597724807682240403486038640558080, -209460283293285252441509425173233664, 462735474411305012033096352794673152, -20017602016496251275536590291599360, 51907829111585794541854097359765504, 87286560043942752836883294220976128, 124902565881152109005176075314003968], [0, 0, -983398610331041113508774872235376640, 1511212732322593869263031499004837888, 1142052581093380587702334603099373568, -41544083005926392383070293685436416, -600821238980929014804544701484498944, -819616420708552605224516973636878336, -1169088363991080157636699204326785024], [0, 0, -14472613903279870147944800825154469888, -5952336831810602197769881246515593216, -4122169384161048375265604924602318848, -2574425582105395307090025680069459968, -948396362233774754824014503765606400, 480367645154892180315223667769344000, 694916355947074996196736771335127040]]
def gram_2_1 : List Vec := [[0, 0, 65421300510272115894917267456, 916111539950871051520442368, -61913092009701985417691136, 11754770327138257897281623687168, -20641715569127146390720012615680, 50857165618588773496406409216, 6489398450644128296482564472832], [0, 0, 9603007452150691331322201243648, 501328399502732429394974867456, 7068665998318437091707453440, 19313489617980211917237056962560, 53083133323131850323493646237696, -13670438001188364179611299348480, 133874942518141944141437504323584], [0, 0, 20184557461429316734680551129088, 2769027823378177298185918087168, -4201311241863741661199204352, -168846000165563868428770895462400, -78560111630782016999141251481600, 15490256621018807353187829284864, 55632220527401558805183899631616], [0, 0, 71341365508768352429196762415104, -20955355719792474160460191498240, -92248586089544206045522427904, 88575460163778779422593613037568, 71685568136173789371609238208512, 1028658547027343383092356395827200, 58798393820832596547288009015296], [0, 0, -732643477534278858750033920000000, 2330612993985127049224206768144384, 424629330439950972134367428608, -23143837307863954671947420270592, 2471137879326216794843404828672, 96904907025298246358463980503040, 56080101273425147325442814902272], [0, 0, 4926366193539357362117721915916288, 1589246306227850483956060954558464, -64247268232648012441154954909974528, 388730523332757843145059184148480, 85723500523266209060236096962560, -327092120996277430144647466844160, -479404355905501335917257423847424], [0, 0, 1856295329096767080536890649109069824, 594323174416320449492229653581004800, 159934414153642751398234726653231104, 146015630388782659634676187927674880, 31734357532138446691627709432332288, -121035457777199092880112772123197440, -181395690975242749948737378760785920]]
def gram_3_0 : List Vec := [[0, 0, 0, -44209948422778958518931161088, -91377538517951019011276800, 8860509779772143429884311502848, -12904039277242524964919483301888, 218869486577449542948269064192, 4973720887300883076499973865472], [0, 0, 0, 53166309751118513759897989939200, -32116944802055481626091061248, -178224676041353145372947295240192, 52463627768394848174430492819456, -243566731955104206601877352087552, 464805736638996719017518008631296], [0, 0, 0, -299817740415425629512311448272896, 567367007277996069174997155840, -194110064467522647626226339938304, -381320883648831007837948269821952, -1142709354719727099709017443794944, -595895159307921904303680417431552], [0, 0, 0, 1890640908668783390636323182215168, 93758015193527839848354505818112, -9241979064138566109934593576534016, -6674114040579975466261125638651904, 3824000688847440655115210096377856, -1002820084643370308285929709633536], [0, 0, 0, -3646410466963234233474827694374912, 112283475921594994346032879470903296, 202212911099487949430287373434880, 428439888807003664998689629274112, 469966973473652364779139018784768, 700298005138093805053621949169664], [0, 0, 0, -464573569924441390880198573747601408, -15836956147276789968758273032060928, -60053407669927075463369603281846272, -7357474012709723195181740740050944, 92993423315676405642458961874518016, 79672550547681169412394315124047872]]
def gram_3_1 : List Vec := [[0, 0, 0, 68210430055349172454817792, 3327239145360826172440576, 1370436284695295526846211293184, 1375287284440103774294284173312, -6856831263428310500819075072, -3209370991035263928473917325312], [0, 0, 0, 27874364545350667604066304, -3193355177535572111523840, -3535267954196356917098195189760, 3301919088969781228911806382080, -4379719858425520774161891328, -94642255818568803269860130816], [0, 0, 0, -37474030928733997436099362816, -189130080745914738927468544, -12885716624796417907797771943936, -14128037187664005469934800863232, -344791742360441251355556839424, -11555785229180072187232249708544], [0, 0, 0, -594995095104560725427185082433536, -24125723546777356111901097984, 487603666549563711216095854592, 552192596617883306729028976640, 10053075598579582365222825885696, 410714754671419641823852756992], [0, 0, 0, -53343080593530164692936252456960, 169041828487170119538140493381632, 28162781136995951162770786877440, 26828896671747225243373640089600, -3160801289334250737888899503226880, 30274699576334667646465447297024], [0, 0, 0, -9930509745071919561567008456704, -11528053363773420826917023489458176, 5555742967527650729874876792832, 5290320389139441822450428411904, -616209300503798816480119314448384, 5943753903169030858402907029504]]
def gram_4_0 : List Vec := [[0, 0, 0, 0, -6292941188487935114084352, -1905653288658824414107208253440, -1915649525723509141830335725568, -2382951964426467985655332864, 3526580338442079531304648441856], [0, 0, 0, 0, 1194994150502969947411447808, 40759341397343189256441883000832, -26442143186146954059531434328064, 6375277018451054816984999919616, 7665920896648878552792256479232], [0, 0, 0, 0, 2241481331995787278084472832, 19800624580744382075501543424000, 65230797873092496839251555516416, 88415005279646264278733975191552, 46192953356774028753639831502848], [0, 0, 0, 0, 11457556485152186076474229391360, 983113200558306880054547416350720, 1422838128160226299014779819261952, -1950574443536860850617475217227776, 1302815644372567758020357092540416], [0, 0, 0, 0, -30275041373538885673241195904499712, 40862779798796611831832850202624, 58045205504937447719832700059648, -79161683120025698590243732586496, 53503787083321888996807453704192]]
def data : Cert := ⟨⟨624792464775775408412067451126037477422452869767897782137705509023610832876813, [], 13, 2, [(58252611659747547673058252871348318595129313168000397869056, [-70540289, -71804843, -19232360, 483150, 3156498, 114341, -2218240, -957770, 3191670, 6078241, 136157, -2218240, -2218240, -2218240])]⟩, [(0,0,gram_0_0), (0,1,gram_0_1), (0,2,gram_0_2), (0,3,gram_0_3), (1,0,gram_1_0), (1,1,gram_1_1), (1,2,gram_1_2), (1,3,gram_1_3), (2,0,gram_2_0), (2,1,gram_2_1), (3,0,gram_3_0), (3,1,gram_3_1), (4,0,gram_4_0)], [], [68619680412041554958614709934408686146155421611900654490924482567312718692352, 62663441046588113237186850682390877368819631227188771059839797251109950586880, 32282668718506063784580262990131637431626175618774347056305776717526802104320, 7861621674242206699715657970010637054366663294903297024842584472055766319104, 1318890108430446485386441960247042324937355657801482146041715020975434629120, -1760488995161964351915231220673771608183157050727831592339164685811761283072, -2408466497537746852732185560288706114854189875035693443189812281746527354880, -1261575379119900451488762929525696877534541171721380635519901780100727701504, 1050654790972500104900972024609877948268985540990578471348245906137028755456, 0, 0, 0, 0, 0, 0]⟩
theorem Row291214r14 : checkRow 29 12 14 491 data 14 = true := by decide +kernel
theorem Row291214r0 : checkRow 29 12 14 491 data 0 = true := by decide +kernel
theorem Row291214r1 : checkRow 29 12 14 491 data 1 = true := by decide +kernel
theorem Row291214r2 : checkRow 29 12 14 491 data 2 = true := by decide +kernel
theorem Row291214r3 : checkRow 29 12 14 491 data 3 = true := by decide +kernel
theorem Row291214r4 : checkRow 29 12 14 491 data 4 = true := by decide +kernel
theorem Row291214r5 : checkRow 29 12 14 491 data 5 = true := by decide +kernel
theorem Row291214r6 : checkRow 29 12 14 491 data 6 = true := by decide +kernel
theorem Row291214r7 : checkRow 29 12 14 491 data 7 = true := by decide +kernel
theorem Row291214r8 : checkRow 29 12 14 491 data 8 = true := by decide +kernel
theorem allYes (p : ℕ → Bool) (h14 : p 14 = true) (h0 : p 0 = true) (h1 : p 1 = true) (h2 : p 2 = true) (h3 : p 3 = true) (h4 : p 4 = true) (h5 : p 5 = true) (h6 : p 6 = true) (h7 : p 7 = true) (h8 : p 8 = true) :
    (allowed 14 12).all p = true := by
  change List.all [14, 0, 1, 2, 3, 4, 5, 6, 7, 8] p = true
  simp only [List.all_cons, List.all_nil, h14, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  rfl
theorem solution : CWBounds.UpperBound 29 12 14 490 := by
  apply MomentCuts.proof 490 data
  · decide +kernel
  unfold check
  exact allYes _ Row291214r14 Row291214r0 Row291214r1 Row291214r2 Row291214r3 Row291214r4 Row291214r5 Row291214r6 Row291214r7 Row291214r8
