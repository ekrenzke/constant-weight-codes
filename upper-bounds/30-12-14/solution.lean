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

def gram_0_0 : List Vec := [[9110625035407577866776136908800, 138219224380785870382301184, 335303557545617752972066816, 4481594349564945047811522560, 243368608240869775750951923089408, 1839900662506672413509756901130240, 2064376555562916063604022643261440, 37181632556407107283818913988608, 0, 0, 0, 0, 0, 0, 9087093895931986470417909940224], [32236686883595078778632712224768, -3201415982386876145087807488, -861093785815760951255760896, 252719397949655186672520790016, -1206666146531343243326712402935808, 9044217554037705133269789098115072, -8071281704500434439585136405118976, 8471100126381678958415332400693248, 0, 0, 0, 0, 0, 0, 11498234081684925731204038131712], [-71122275827404282057732441243648000, 26886308469327119208214934589538304, 79631623433073258716946337212923904, 1427603117835463952831869190070599680, -1555780845937402365721810544535535616, -1085113931116696024327450222733033472, 1114835972956492870721356543884787712, 1999362193776019100001281565209395200, 0, 0, 0, 0, 0, 0, -1012019211457662556026108798566400], [3971840687457037403968970113941504, 72153776235493090035320948319584256, 259993315660302636282325907288358912, -1806031358652571531112623766318874624, 3970107653658212751359451221358280704, -1553139556482403669908368653815906304, 861341033898631286683726363699970048, 3044456960539532074017284309863366656, 0, 0, 0, 0, 0, 0, 7111045025106098117911122244796416], [1679694013805302714816688168594571264, 5736008584208615290305750804002242560, -33481986318072975178653950933454553088, 36508094714156665662087318425290407936, 22968739633714249987933997884621455360, 2073285013910409813111214258499092480, -4504939111959936496244036289001684992, -3241637195001722952076120349831331840, 0, 0, 0, 0, 0, 0, 50086273357614461781366757971197952], [16980855228658552708790952187133952000, -84791297985367561118349105555828637696, 94088387170494282131096016693785264128, 70487799913201393548500082474203742208, 40826239073544143449609319202137571328, 6505122392655549406706556889752141824, -10485623565261406970998533732943527936, -11187593755205648588180072489396731904, 0, 0, 0, 0, 0, 0, 286400136314677502711076629321351168], [-154732565309685825216000173917134127104, 306218110895058865485341445629004480512, 198338821040772009732604109516332597248, 99712457113007690770293706779076329472, 56744215999462111396678238677745270784, 15178460123276284368801333937090592768, -19063645434472657534223783829583167488, -25697717745780381862721097594577092608, 0, 0, 0, 0, 0, 0, -1919120626172556631437982843709423616], [4314131093239924260235292155333234917376, 1708962626001959681448625915335003865088, 658295589712468618211775317148730130432, 142425669082992456561624540077323452416, -10467438448262089684015744740577247232, -13341295389579947542252062609651007488, -5989323027092699528039273304684494848, -9449991378489240735824012440271585280, 0, 0, 0, 0, 0, 0, 55481139312630869199118806889107816448], [353937102499824865520177837110147940352, -1436737606634574498411591951720644608, 2811801789438803083007816491188879360, 4697127927900558719692400386931425280, 40763624248895211548190526976477364224, 63307401631675489359129320771245047808, 57685274980208956397635193590886957056, 29143399422656804452749133051311685632, 0, 0, 0, 0, 0, 0, -27488684284068820565039049160267957010432]]
def gram_0_1 : List Vec := [[-62339289996986267808672788774912, 235542331372063973529616384, -98151846154669017421316096, -2373953952123677029420761088, 947700654577868831359138118238208, -1405223486903443633146461115383808, 659058492062330994466475451875328, -12984933642616363004152153899008, -118344129866861339017761158856704], [-260308993502861322555848564670464, -5291032159838246089951019008, 2838265500528653380182081536, 38523468881912365401157664768, 1863263181199592520558763336269824, -524412624408769474384577647607808, -3821988469142374146162493258465280, 2298762981920651941882781455351808, -251834130709039129137484396494848], [-395454007911960057240804965482496, 2210657570814648252861775872, -3053739733422684151289479168, -10349112195445324476705669120, 1523811936136254909580061924392960, -49707394263846916372849414373376, -1511452683855507746294836068614144, -3262829204335787457623693035831296, 4941958541123998934032107566006272], [-54632117635797195809900759003168768, 209745559162137706004715167578849280, 17605783131487504735868762896465920, -764238267156900597554929516012371968, 200636199296910756990207213252378624, -90525001139888428998696424534179840, -762796655291265697270744787741310976, -1606833179418620982694329598722703360, -1361322161326793481615744981817884672], [-195149065998004607544316670817337344, 658540378391592787104226482986156032, 56681691500423324598820233382199296, -2518000895110843626486435722247012352, 3256274575487813074824693003124211712, 2967561114119084204257698141523935232, 1642103234552326499606814300875784192, 746326689726687951073011249618878464, 5151338845258887541273048029069312], [-444893145453566353142088055524425728, -1748760883427746128032142486411411456, -2965666264389078791527069017366855680, 14534659359795031912213865914970406912, 6971685037165415162028265672091369472, 5506049312816204766618051074745958400, 856606066800416662853460325568610304, -3477367207726146855548672077872496640, -4163727928382426399317032635797078016], [-6457691142072890292155732672523534336, 22700666144905257035147894589472374784, -34546115425922820843584517943165190144, -1101308534945697178582678800766599168, -3514600945301141618898648229031706624, -2266910115047814059948167418179747840, -65428118909982010403532805639241728, 1669884253370192243729933154404794368, 1626617725238530256293912861602742272], [-67080842746585411092107740577271906304, 8317348183909788973866732354602532864, 18289722510687685639773101813019967488, 4351438593169212567031451013441650688, -5199250728053712032236590684344156160, 940818278751219688638497882451738624, 2787235596727792387382570372690870272, 1238365406425374569586307068915089408, -2085106553061865958990596743301693440], [-52132157612395134663875934543927050240, -173931251671730374527333741340936634368, -103134523760938663508614776872192966656, -43913584333050478866909870537293430784, -2676523784128191171968392591287779328, 1721157324648834596928464617992093696, 2076106537023204073421996845862748160, -198526853059450514151977486236254208, -2825196679458610866147307512251023360]]
def gram_0_2 : List Vec := [[-874206593136419171279325626368, -700519329569739687067648, -787191796934669932429312, 12190880774938925507543040, -8124677085258918645268861681664, 56869210100902754613288388001792, -66657238321048763889641356001280, 470638705714904934335800934400, 17325836996711243382745982828544], [-13206508791404962029404820602880, -63680211197440939660410880, -216294647012843113710354432, -715657114683405706171777024, 347505208873358517055524224106496, -294658459157946464156791095689216, -263487094685505566888815912550400, 34340689625916025209094060113920, 114818815970621364300105453142016], [-6605925358872217737713487446016, -3070786648601070064600350720, 10365892188100081318268764160, 53371604307436997291481759744, 285747810699992299231191240802304, 307911524289826272525947162853376, 658927037243837174291072219611136, -814045280945401856857896766144512, 1680180089364272117675307145625600], [-473566644247761659662753121435648, -5821510233421177952830536810496, 38055146398081360932450477277184, -1108059605406739979931048522809344, -10235434561252225462723862989897728, -11608548965269964433320471208919040, -12555052255821941814559632361783296, -46541023576355210152110031865118720, -13758970225200567065723055279964160], [3023417950201393854355328812974080, 34252089266984796067038129580670976, 476581809226448545454735772090368, 160791516383593433573183614682660864, -393915144962242974088178180074504192, -261346935526550507581532346511261696, -117761073502820077970571793698652160, 115552056902787208228370268360278016, 217062551076221943775560938794516480], [-31769248964907707971692411895152640, -43631104266507543408582192038674432, 768135870865327789414082798654849024, -688960620649635669442354922425155584, -145473702617081025685240530356666368, -94424847624699812718812874154180608, -39713262705672775453075789932658688, 58269531654966859828404734291607552, 85743356181598942957248914112118784], [-522331021691444658855710731012145152, 1430177340962552507730718789417828352, 1346981582211366598618110133857681408, 1294827115224518120855985020255338496, 326253679507150177511387747347070976, 222929256813201382654308657506811904, 104838005405798784475214447409889280, -121558523900436124246149670757203968, -198450547478792045131449827709681664], [-215765861408884354806982529037369344, 3196785540693005478892024762659241984, -1579124600624753594891741333207121920, -1848808853305605870053444228667670528, -245628024223811115112624657683972096, -155457133785673537876813717195194368, -60915524349018406899725901517291520, 110338567627810024507741938022088704, 146837661880344161566396290395275264], [39216136444070210654182907931191672832, 6794425341121279113572020181782233088, 4859918799271133902540907762591727616, 2735245002745421269152715333512986624, 1571199429425493412776471581339680768, 343144465670688068324366695352238080, -496998687109868337094860795885387776, -667997676828844727672172909049151488, -304750691492748188308769989728403456]]
def gram_0_3 : List Vec := [[0, -95471704952277544468480, -422574159496071654408192, 3252048794372723252920320, 153639983342746787923940605952, -6956565795230465689049114869760, 10729469297140992361204862156800, 45655467305945084449731379200, -3967672614284275678938230947840], [0, -66309873655437061693374464, -12112869465495819798970368, 6620295579456814892749684736, -77179945381367430869727204868096, 81192701211786427339296460505088, 45745144944065701024040644247552, -20590566686608133758932005945344, -21876612761493908137359072821248], [0, -80897697874583150600912896, -832006593358061093158649856, -2332229374151320436801011712, 71559357863633973243049932750848, 7164848344312309718781089808384, 91939780363117496454374485917696, -285971489031910018519861469118464, 235543760561887246114937639010304], [0, 16555737769305505100009633218560, -687427697476469123247283411877888, -24411759761265385469068160029163520, 14083231699957218462864740787945472, 8541299539045247551494224070311936, 1394634448866670623821339480293376, -4636560726968819389629316701618176, -10712184399864001541550649538248704], [0, 2318385103784716456347120762355712, 6904168983980291588219432259813376, -8708083194980045195050026063101952, -34825346230952279432463573705555968, -35854950262841248639625385792765952, -36289054286045636365122209073594368, -51932122654685351602239154298028032, -37214904038565008591510943830114304], [0, -1156117138340691491073296399597568, 141207281348198755306783887014756352, -87648336883510729408201714785320960, -60408688546300757510561188955553792, -31382688919448821560312313564626944, 5707681246221182581304063187484672, 42442246121794894650545821817241600, 68607554990786716340910357097742336], [0, -82312118714496627471766447867297792, 350429242723175146758536979139264512, 226433539157233262516617669899190272, 188969456429504156178260793988481024, 109522552611467665537307113380904960, 7437876017523966428555005319446528, -83948198854983235754822179821191168, -165561849164020055226743421824663552], [0, -660349243815200763252346169826738176, -75882647403628903836317016007901184, -48264455712748187287808181377433600, -45551042240256614260587035266908160, -29540277502970852091686314506715136, -8788705982765744059198770172133376, 6732241263322814590200652991823872, 26340271392617341524680709666504704]]
def gram_0_4 : List Vec := [[0, 0, 94355840845444401856512, 1613273457994616746803200, 816356134252644706327948427264, 900467561205236922670079016960, -2922405003629018054136996823040, -90876101749727844545182302208, 2089711454072564594362401423360], [0, 0, -366883313091108178755584, 27175228415831942191120384, 92597032730042132104524857344, -7339153233619852946619582382080, 318077143256534885673486778368, -285643793099137238764974243840, 3558706291223430335376423649280], [0, 0, 983971173510117781929984, 20529596858342538360127488, -9322647808969684093091337732096, 2488034234700519337166137982976, 1862776559040723414386571476992, -878249049268192622376342519808, 5136681560835273603702853730304], [0, 0, 146843472095723763445792768, -128639031726787440354000896, 9026778396464904061019746205696, 3782714191815068012346966278144, 7182520049986747630291366445056, -55359736019642553324668532555776, 2480762681347700817468021800960], [0, 0, 4399215245228547828885615542272, -504322397943285919860031041306624, -1541117409282770604860157456285696, -927958066784320899933806989934592, -1948646578284290928748965618778112, -645997472269568474661308805939200, -1751314821194995794997226921525248], [0, 0, -14320275825742786439336601583616, 7687105058738734854057480450736128, -568039712744194303754239177916416, -342023360333217102611646813044736, -718267010189325960879744451870720, -238129082620509342395613321363456, -645551374822938040465257849159680], [0, 0, -57027126749028572417065413404262400, -115472690720005597862716728410112, -28207073229574185703721603694592, -16982736757484619182033529208832, -35672220507548425728083351306240, -11975988747433022346060109971456, -32067594212963483580317892083712]]
def gram_0_5 : List Vec := [[0, 0, 0, 41466371376841674981376, -51197743422491468030254514176, -198923479369205043462074793984, -36913482946438627651666051072, 2305610846960508592057221120, 397740803558686925827919052800], [0, 0, 0, 447062311040758421913600, -57836288460478323856332816384, 395357250236207510600980365312, 513046016661099247430147244032, -11900902778288295036453912576, 237970320731820113507926409216], [0, 0, 0, 2955070934245000731426816, 2372852311266862952530688606208, -551420856780210488350355750912, 649671534857640118717882826752, -39832492942105897347602972672, 90178340803213724215937073152], [0, 0, 0, 45320737760281880160108544, 684504691291432959229011427328, 1348346692731829885271883644928, -1137777344765562382062412890112, 4975211893864547520460298911744, 628028811005310587015490699264], [0, 0, 0, 2742289644296344725356862767104, 58327003165835428114457939673088, 125458668615990432533015607377920, -119535142478999412165661259988992, -76886295079771512432568276353024, 59605896421731291715799563108352], [0, 0, 0, -2116935366319704076044400611819520, 7898254350001275856415046500352, 16983792333231468042121612623872, -16179633043861240965379072720896, -10388965405398690712597005598720, 8069682364246161400855867162624]]
def gram_1_0 : List Vec := [[0, 1125760374858830834623840256, -136616835760997543173947392, 107024013591536883247985197056, -777282211438810569797806141210624, 1741755236087748295825864139997184, -2011980642720847502435979091771392, 223642542414265191723093523955712, 442153705531736404625572327587840], [0, 12393810918950369525422358528, 27869775970864418667737645056, 2256383479655964813596985131008, -1852687455790864448557430691856384, 1471659237334036375114639613100032, 2349649659777472339184664772083712, -6470627664023890028053840506388480, 4910567978237935796231248629727232], [0, 7253222382467654839820066226176, 92562136876801606247250776817664, 1336356581131897065546022201065472, -73056028907451749722611262056038400, -11522240569698583036698416545529856, -19366368972010823451352013733888000, -85725858145205298261853061574033408, -127804385218099567034455362184937472], [0, -387964258252060568997100370828197888, -137801917318833851337255726524399616, 881408933211781884118842245738659840, 488100130512118419180542006585720832, -2944417278760148024859140344701255680, -2616223430180587762457588056136351744, -968603473298133181491852727679975424, 1041678236333092125046232107985141760], [0, 166832486941154152063051938612117504, 1699177054161466341390880658635620352, -4280441476965468358629939148503384064, 4332937800108761823960538911013339136, 917722330212308022838265160528822272, -1327350902311619692497641766033293312, -2212137243135914876053661553317117952, -918120471508007087934379569990074368], [0, 167942688110126568039565620334821376, -5749965452625199755973921098925342720, 11789689115466612493441449635998597120, 9888419073921710954003824984671125504, 5668568843569317523900512201689006080, -89947873929291269099012395985010688, -4073691858680215279840532988099035136, -3298293177506811817809116393273032704], [0, -26136650371087136647734605817168527360, 23023409125547263101755852416769589248, 9178818487759727422168519418438483968, 916011125008847572395427156423868416, 2985536243102087528454041856659947520, 2004975296540606822778185547534827520, 265210802265605735710862057117057024, -1163317058962512915642075073508016128], [0, -103126612368723725108730741808861020160, -99131484440750130460239471058721177600, -45944869209935641596080247650759213056, -1835589709662670494023249887278137344, 1669319434072793217926561309822812160, 2115999119744346504600299496083030016, 1108117376398505370599663503952314368, -723210619067516826300404875715936256]]
def gram_1_1 : List Vec := [[0, -66149912837939209919528960, -114137954776455270392397824, -792604398218586409467379712, -81781469164778337065170848710656, 224216532818266799011682769174528, -145074735823243979175366561366016, 5239535919171850196961122582528, 40108327401442479722466889433088], [0, 1378037646645206831169798144, 5324169541512809779325566976, 80318982740000678904057561088, -353257403805169963362357803483136, 209597402963929428184234842914816, 711537160994558630275522995683328, -1803648933141495318888728657657856, 917296706735937305039145726377984], [0, 5234577990477707164623952741924864, 11012463504305300026012607038095360, 50439697821446019993485034244800512, -139991192854639305359259299928342528, -142712669292532801040575735812587520, -152623199350409417906029464750391296, -65225109193936940644427467214290944, -31168713497579671325927879701692416], [0, 43750804826552773466786563042050048, 66770871060765321947223070823415808, 42023835505819113529616681400270848, -420133487915903537538580251234271232, 118096543646144258433419081458647040, 333072388599839512671004446873878528, 64401414794163415087754033510744064, -320515294218526250554036156041789440], [0, 85507470613247769694106680429641728, -438485779592208315331403158132883456, 70261861511923123775427865382748160, 342776439473944642459277976865341440, 169050972937362205418674204396486656, -140738807238289912823463753807822848, -456732017606160578969066149792186368, -695512233589272358223961408065765376], [0, 76921463952634267717231262555963392, 754503104957844667618481647342583808, -1125811677057733102319503612458303488, 79306059011038807166754091236851712, -23935537520901139094241495855661056, -184346281673204232295960121083691008, -262483363247661713123805992438464512, -337012033245698426386611517494657024], [0, -3582242310979345016780157652484227072, 1820790865017271595757187951782526976, 1354945182752338653253224734675435520, 603021397999078531148777708603834368, 332640533608318085902669125397774336, -50035716232709684988788941361512448, -479683525412686741501762939977203712, -748275673902700023792540699949268992], [0, -4463569025981317446012036847016869888, -4736983139696746744627148974245019648, -3925819386707375975115783067658092544, -1906615375687593310924383597367394304, -662208980738653273618260127228362752, 208620484199075806589111823207759872, 626255966204187784623111159186194432, 486999080214533445150018417385799680]]
def gram_1_2 : List Vec := [[0, -1707653020459780032954368, -5648746298530363995062272, -130388110260501830638239744, 3101740717412427423061020508160, 6060197630587293886798872182784, -16069795941282257594429302898688, 48652792723860211528930164736, 6783064839829453402925504135168], [0, -52464300972290279645118464, -264825503234428289901658112, -10214058886093201617467736064, 57851341893715793848335761145856, -67763422137261966429371376861184, -3579925827543995524884186791936, -8962880060575760865411945463808, 25670882109874479733873697619968], [0, -139099955137557335841439744, 57466723108950092476841984, -17267267832783106122132226048, -6057817896801126663645418225664, 54860160597974071373145741197312, 69592631246506766203541010776064, -139039939053364049780944133947392, 119625928183241161635285216264192], [0, 7608915029383080064689324949504, 306072495466702280906046779162624, 15534398125248416151074480444145664, -12496135239325630527652755893387264, -9503859044378512869989342594990080, -5962330720136684063343483818082304, -6085142082687699861285442737405952, 123791229519194661575485860872192], [0, -3584781271767691517417390019182592, 17787001131600656471394987011997696, 27847774785983427142741511821590528, -13102749917223447341975285362851840, 2680609950219374406790983997980672, 26071342702445847449782358389030912, 70475867763555498310024506533478400, 64857457797671509055766065888362496], [0, 2885019415432576403849792926515200, 112347995613012653121702565240635392, -94805636202660109829323443335593984, -64770543032222097563539694514339840, -45720230574532131939154184514830336, -21899234020106367008709057479442432, -10116443850264637640210418717687808, 18655182560405363354782773754724352], [0, -595870714192127449606819722867769344, 77491801358241363900670238114447360, 33127798752756784568247495155515392, 37498372003294634724583012856496128, 21577785666854174483870925612646400, 171401056671818570019217212440576, -23879791348476703122802589403447296, -35847502624082336304260997407834112], [0, -122063335716389110203657484272402432, -523195811649044320112523124997619712, -312970567188229910607748679619051520, -275303366140681218854376192209846272, -176480951836628672023598435227664384, -47444695214636491341729027535667200, 65506197698376120355595076524572672, 170685601916662848604060168509980672]]
def gram_1_3 : List Vec := [[0, 7570779104098863022080, 26398824066386677989376, 594826345465568156450816, 144854191963231496223145852928, 51923996057732507032593891328, -1483757961199064681035448975360, -13491840730985676537293963264, 1356913891119193976628569964544], [0, -52660065704639847202816, 1707277391787788337152, -277430888885244640886784, 30690468007279007381864841216, -3757382393202747114904640028672, 1212953370608218684478824906752, 238012875271288670999602528256, 1469211223117470726408128954368], [0, -17100029668487587692544, -26987505309214016798720, -3473625948113776588881920, -4803792296080198164102214844416, 1646825433848869739881555820544, 2013270594537723402214516457472, -8298653438791574026429923328, 2651188130803691362767639412736], [0, 1907389825454036284866560, 1343956529912407803297792, 177548172939624729924337664, -11170524520058695464707600416768, -6435867611733158642568736538624, -9557166033702312812165585698816, 3932604715231877537942302883840, -8972706318848599386884405198848], [0, -944124735345955717513216, 6614968437931998462345216, 207302777989336985531056128, -3414434428520629594835986153472, -3389804412521657315904484016128, -2372255522342430165771405492224, -26401250607816511565301609922560, -2362306978776718371974012731392], [0, -512109977599616525303118036992, 18247346201547201183542069428224, -5122319899835554241285200925425664, -31269230515746097520699244544, -21933469456550065267049234432, -30209949947526830746819887104, -28235012508795432260652236800, -26892222694837147488625885184], [0, 285176723617158817861221744640, 35653909186743465590601115259371520, 127010630043774298383500544311296, 3231552263168162761510223872, 2553150331655226997327527936, 3201339009683021430024830976, 8682858145372879697108533248, 2394929876639953145277972480], [0, -139247530822408374921731187325009920, 1064161086379256218060282920960, 13925227218366080406159248850944, -7358541715470525119900680192, -2711805103542059845107580928, -7685962008264249280403865600, 7676284685666105716182614016, -6668010169480962868527497216]]
def gram_1_4 : List Vec := [[0, 0, -147406737552708337664, -9983663435124563771392, -8030565328952359988330758144, -169632617818699765702622969856, -35200427660709037461838233600, -253797059148310418561171456, 175499145736583376234786848768], [0, 0, 2491462322141312581632, 32818337875240605974528, -30404872919716112947570802688, 283996060714543498167226204160, 50716754892865334031109062656, 2668170746855307391369478144, 283287735321573817410239070208], [0, 0, -2642843626783333416960, 68391161451572415692800, 135264383745032210164893089792, -124206730207453889149777477632, 667018528047497935295352930304, -27746703422735118734368702464, 19880621487183563332553539584], [0, 0, 425703780094374182912, 52960617914716265644032, -1370037156608367971859754385408, -93006603910625992228730830848, 261560581508825262112605470720, -46540405387984533701657624576, -100193616333260238178339520512], [0, 0, -116466019331388901163008, -2383697763673397750923264, 74994043925754621603170222080, 45657620950839549191694319616, -136020959414305803108123410432, -3097352265256876868173031276544, 15801623901688114048145555456], [0, 0, 694907497682588200480618315776, 995265813143797914474804349501440, 40763109061889972122943488, -52737622051749342287495168, -151003127145766243876732928, -759255712657971214379122688, -23876129071404223817580544], [0, 0, -8466575423747494430321121748320256, 5911472758532423609211087224832, -20000734751563182300463104, 40543698281286278328614912, -10353154387466259252903936, 314529515781297697296744448, 29876473435030888103542784]]
def gram_2_0 : List Vec := [[0, 0, 11411185612656624403480576, 285333559566974881787543552, 21724556410913026130789001068544, -92971084176995431015737332858880, 97847762905070351931446216622080, 297895170245866317563583004672, -23501728679284348551650781167616], [0, 0, -16885059653802955576203804672, -255175598415157612180586627072, -53668616108621130184929784627200, 900872579987841447010280742584320, 406124465155692460564454620266496, 3069942173877381065084282872004608, -1883611912085950771580832552321024], [0, 0, -49279770967128079464776335360, -984973915023196942704169713664, 76700777233486194983567661989888, 2768225498408160813194116115464192, 2675539740218343330122793666740224, -1013650835880197806313565597990912, 246576785115919691166619520729088], [0, 0, -9675714629750246105451886171652096, -122080671275742300199912192832700416, -366958958094813813697297065554477056, -39102345500170232899677295774531584, 57969167241470442533430489023250432, 32499043225120397944751744803143680, 57236920044847762516100509228597248], [0, 0, -17689625312447119848489337529303040, 543846102468345014377952172348276736, -244269871922544842574962005934866432, -9031392991558800029165011523862528, -23668129991249139412887809411776512, -176897809058277231837165749006237696, -290847192831825500402638998797811712], [0, 0, -19022328085883926239873693388898304, -745630853945330441817984698360528896, 1319565346827423723933199694299136, 51797371528269486304897176092803072, -191709680875725399204126978675310592, -609326835932437958070305042106155008, -1009588827847980650932894876668264448], [0, 0, -3431722262746728628721446878909038592, -19915132384417737472969914353451008, 108201319316390762318483930440794112, 7608270968149049197655970858139648, -2806357792275650618636470918840320, 36021139509629516818634288354295808, 58692121441465572713190038043623424]]
def gram_2_1 : List Vec := [[0, 0, -22992187703166918448906240, -710658006957144694702735360, 19794565067590881796696024547328, -151449529783468772306131615744, -39993840681794398565017973686272, 421502659405830038133393063936, 19884592557252741597956971429888], [0, 0, 435840932656003166653906944, 987713732645917213608378368, 114373712376573308801470078910464, -125039244794078868163834853457920, 165995089051435096522815560482816, -260149809467593391507049466036224, 224571861021739567425105638195200], [0, 0, -10448703281581811533907864059904, -940329725342500627195944859860992, -5144906377507771346880086474227712, 10885645333166179936148738719875072, -826806040162574466957372960014336, -4875208817611853923990491386347520, 3644877593460713793848043961843712], [0, 0, 446210619769050252235532809535488, 31104891640711297329067988317372416, -21636969640884255949328655310651392, -11630337744827372893219099089305600, -7402587823014098369466352613195776, -2927067596135107704282360628379648, 6624775328389614638923323317157888], [0, 0, 10891718800225009813509600427638784, -2091552776497882701206836385677312, -8607855770867939292365644523110400, 11762157188487437407104469783543808, 42687911623310730305716781179731968, 97604760954330070993839745033830400, 92447545166713710391327486891786240], [0, 0, -123702062454453540960528490785931264, 131513051871545623675906508592250880, 115428604629946877325447375574007808, 85381483610727493658680053509128192, 45446910510479482266912762760265728, 18647501932414577959958355401244672, -23239143308104134550083540908769280], [0, 0, -605997168630642742923651755804721152, -237218742644189139861429224485158912, -221988167920758011705293826938634240, -155731447711327358991631663799205888, -66375904005069779821733816838389760, 9217423761937632784463397319081984, 86090713780961339683127611235500032]]
def gram_2_2 : List Vec := [[0, 0, 24635518658624087916544, 294099311603504266608640, 285926200384300695077078958080, 583420980924170667874641248256, -2009272006256325137965024018432, -30863653334732635030893363200, 909891894599021692611710681088], [0, 0, 24331255778487195140096, 302698181739444323745792, 137916728220860838503381991424, -2080338887434639979797981167616, 338700282577950645372367929344, -10458035463484019877930336256, 2038151545709981583686621986816], [0, 0, 229915706582814966153216, 3750970018189283191422976, -8029061627302803630405745377280, 1409186345431708899128083742720, 157497204328157909060859985920, -410058513864495704672231751680, 1953384829824051930912929087488], [0, 0, 6250323008330909922361344, 76085773732704003932815360, 4483002335526628516588133810176, 10007872213775730280508191408128, 7585282074775082578359699374080, -9493324576605196624503490215936, 8602434917906404630194540249088], [0, 0, 24259214972649996539658240, 532890204594473278476648448, 3782801377739154802092126765056, 13640021580898090613892794286080, 9516718315817127930052325933056, 34882628643634611342975631884288, 12263879183933056964957176856576], [0, 0, -8492300091197063217045976383488, 6113375128261277379619812599136256, -11043636736813101362798657536, -40620361129956999989546713088, -28455227885000155543925424128, -55470902776004229695656689664, -37177627268994335861572108288], [0, 0, -46649996919015044778368313128386560, -64803118094222298242980719362048, 5379984646301658823325122560, 18341785269570706637217333248, 12897395522260720467117604864, 16229675930379195448660328448, 16863901590127417641293316096]]
def gram_2_3 : List Vec := [[0, 0, -12949040140417259520, -7751063724959317622784, -6385595796708019184833921024, -88980098290807727772103868416, -29731537542804690927534211072, 436277166837155652316430336, 165559959733876694740203732992], [0, 0, 412566427620957356032, 353437675986084364288, 6489957133193829206154280960, -87657156464066871472169156608, 263238582280988531505806442496, -1967790506023795295969607680, 417046119755863374214201344], [0, 0, -1751075701222500204544, -29622253460882211209216, 28082897961073793175843241984, -318300659565133910631906279424, -106359538720220828588998393856, 3451234696048393192069922816, -189096665055180621534252236800], [0, 0, 6527518713809531305984, 31174742964453672747008, -1125932715050866763153178361856, -58552370829690385616506716160, 8365266735565587558481002496, -1659954783934024618176675840, -73389184808613285921560723456], [0, 0, -106298097540682764779520, -727730140357067876073472, 4791437371466219521593835520, -15669149680972093698277900288, -24466971199056460543353159680, -2560483442290091755839802048512, -5883104277180423701631336448], [0, 0, 439847659457877522723651977216, 882262319510899226846188598722560, 28418613665557624339300352, -72464492429838340591714304, -27883679438923423291539456, -250006119216254295203643392, -893352617920473767870464], [0, 0, -7588942532557391658698538479517696, 3783431001154295093583704752128, -46378108083844477798580224, 24375835102282394793672704, 23470080011321261061832704, 313485484609962454600908800, 14284271718319257282412544]]
def gram_2_4 : List Vec := [[0, 0, 25627391546563088384, 268270357593436651520, 506475044668882723018899456, 6768214348210690685493313536, 22396527221656988718561492992, 86490043659507770410926080, 13863494203232539618886811648], [0, 0, -47204031848263507968, -1908293346104960876544, 261290572167520125519396864, 17809521874550501245190144000, -19423994996246166995843678208, 18293028108132396900024320, 22675196258122551185519935488], [0, 0, -59472743334008545280, 2776473966993681678336, -1087930993249833997014401024, 39188418822096214162726191104, 4722122755031038360865996800, 168009205987726017781825536, -26721855628665323268459200512], [0, 0, -166923766415135244288, -3228760848046144618496, -171928886746004160084399095808, -1767846879705834290908495872, 1526665399556740741070848000, 69136825813352022403973120, 4677383164302302485611020288], [0, 0, 3636378309135264382976, 12946407570051084320768, -149096843790804761379340288, 1406588214221422110418403328, 952486292146909879107321856, -355834625163981143616190939136, -58398497292056080154624], [0, 0, -10334058021790260812861931520, 147826698548216049745109735964672, -2541044413563918140571648, -3331390408326767645294592, -6576103487571021323567104, 5348596631664200039530496, 9449029371152038056951808], [0, 0, -1827592503106750588748030225154048, -127760730319127138971311669248, 1832548351498010463567872, -2621441628667182395162624, 2618295350943734843834368, -18685473425633985064599552, 480429113356406952558592]]
def gram_3_0 : List Vec := [[0, 0, 0, -1274733920844377087526567936, 71882455865907877779442126290944, -52591315259821800719421267771392, -43395713532517675348440867930112, 1852598269395771826571065688064, 22668619215675871657069339738112], [0, 0, 0, 1571674051733432248569954304, 19895160856300564856510741479424, 71328718008019562938962878136320, -83684601799070763868939272323072, 41775555408110441336685826408448, -61220678664173823082161420369920], [0, 0, 0, -12655897205442121288141242368, -187437031677037526227260587114496, -109799248527243605109736810217472, -105793293292978141989009218338816, 237314532132285979415904568475648, 117710006071348507569044152385536], [0, 0, 0, 7362735107190143709660080766976, 1934153649338187744097798969098240, -5646971218297457150643041573273600, 5435798339047385992528842528391168, 5958580228960067863109523203948544, -9315161828996568942978645832499200], [0, 0, 0, -128411011381324021733269227356291072, 11758083519681256749746478949335040, 11745978047232156878869069423443968, 11739333105619985997344981861269504, 14363892135427777190106048283803648, 11257811397691885134132483710779392], [0, 0, 0, -50774874844530696187174647461052416, -102514048621261953020992212458012672, -102742921736085911414545284333568000, -102192654114624512396162063291908096, -125107172283489423898914289264623616, -98702013010870407145579044904370176]]
def gram_3_1 : List Vec := [[0, 0, 0, -497367920391381674098688, 47066956263541714061285654528, 1718108756528116517602804629504, -2616690567751878587689140748288, -38215972023196867514129711104, 1426492667981336348366984970240], [0, 0, 0, -3076478794026221465239552, -253957785777651522715221229568, 3407712554864972975414026698752, 589045159050180796119844388864, -1828858051991373799634239488, -3015500070013523727448050499584], [0, 0, 0, -16878618041441036972064768, -6335678871926289573320417345536, 2956161261209505260636628582400, 4412302283378737823959645945856, -224543259713212255355589885952, 4736262128413246074296607965184], [0, 0, 0, -20649126502604806689914880, -5193789756700177985151946457088, -1632973911679410283759756378112, -2684216087898736805281540341760, 31147516269799509657785081004032, -1951182588581952852913704402944], [0, 0, 0, -2354403097976328965509219587457024, 4302428571263643185775826970869760, 1889619190796694596349351184826368, 2537303637521012279027522324135936, 1177219642058675952347978097754112, 2267976902188704785919665858674688], [0, 0, 0, -17246576432771111134096849362747392, -4984471554822361427578583720656896, -2189204520703280384822358453518336, -2939560318876154959550537510420480, -1363857565199270307070686825283584, -2627531289014783636395449487720448]]
def gram_4_0 : List Vec := [[0, 0, 0, 0, 155971632949444828683674058752, 993656998265717164677061935104, -3763920612513855965080076681216, -34418768504921268263975911424, 3031136558713753562367949537280], [0, 0, 0, 0, 874581472784375819389884170240, 5752603838157159615985377869824, -2017905272184089852867965353984, -188874440782290388846318190592, -4438685217775114597358769274880], [0, 0, 0, 0, -31074806885312023787795168362496, 26256448014226752151748809326592, 20975095030488673378190355333120, -12379204337648724931395683614720, 18897004312198063512521615081472], [0, 0, 0, 0, -40344568859280168294410570694656, 13292599513677057353832000913408, 2455133589357281800075106844672, 137177163837640137816251213807616, 2324778375030111207921142464512], [0, 0, 0, 0, 9514223716067145961879272069005312, 4357004681652733682280768812875776, 5494662475589744764620164888002560, 2194096365388636713102047335940096, 4930056417271962562077919599919104]]
def data : Cert := ⟨⟨958440045983571819852200265801433001839240505367042374900835072506564153831429, [], 13, 2, [(521441586513171203311032598057776580658363122159758344192, [12197884, 39560309, -40145240, -31940013, -9959266, 8396227, 12086571, -505401, -21267373, -31997180, -6987808, 12086571, 12086571, 12086571])]⟩, [(0,0,gram_0_0), (0,1,gram_0_1), (0,2,gram_0_2), (0,3,gram_0_3), (0,4,gram_0_4), (0,5,gram_0_5), (1,0,gram_1_0), (1,1,gram_1_1), (1,2,gram_1_2), (1,3,gram_1_3), (1,4,gram_1_4), (2,0,gram_2_0), (2,1,gram_2_1), (2,2,gram_2_2), (2,3,gram_2_3), (2,4,gram_2_4), (3,0,gram_3_0), (3,1,gram_3_1), (4,0,gram_4_0)], [], [5526539908800144504021927615994265211194459044360285413379895223241525952512, 6848319827282941470571778879814173279398113982276710102693343502563763290112, 3585588123404126109185556773822654795965798660863402327423670599860397015040, 1616710180317543985898230753704105461604882772520026805361504667579216560128, -444666898301904978287560393802717259578528329429115564286376356508713615360, -1579971952344439263975531737385553231959046853445243782181676781680329752576, -1538341522723739724309707775850340049397985121078453199377780567560828223488, -483474704408620925145864530261013813542303233391327941254267367638440083456, 771491229304350356450230382034621197669628164301070691730592458770856542208, 0, 0, 0, 0, 0, 0]⟩
theorem Row301214r14 : checkRow 30 12 14 801 data 14 = true := by decide +kernel
theorem Row301214r0 : checkRow 30 12 14 801 data 0 = true := by decide +kernel
theorem Row301214r1 : checkRow 30 12 14 801 data 1 = true := by decide +kernel
theorem Row301214r2 : checkRow 30 12 14 801 data 2 = true := by decide +kernel
theorem Row301214r3 : checkRow 30 12 14 801 data 3 = true := by decide +kernel
theorem Row301214r4 : checkRow 30 12 14 801 data 4 = true := by decide +kernel
theorem Row301214r5 : checkRow 30 12 14 801 data 5 = true := by decide +kernel
theorem Row301214r6 : checkRow 30 12 14 801 data 6 = true := by decide +kernel
theorem Row301214r7 : checkRow 30 12 14 801 data 7 = true := by decide +kernel
theorem Row301214r8 : checkRow 30 12 14 801 data 8 = true := by decide +kernel
theorem allYes (p : ℕ → Bool) (h14 : p 14 = true) (h0 : p 0 = true) (h1 : p 1 = true) (h2 : p 2 = true) (h3 : p 3 = true) (h4 : p 4 = true) (h5 : p 5 = true) (h6 : p 6 = true) (h7 : p 7 = true) (h8 : p 8 = true) :
    (allowed 14 12).all p = true := by
  change List.all [14, 0, 1, 2, 3, 4, 5, 6, 7, 8] p = true
  simp only [List.all_cons, List.all_nil, h14, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  rfl
theorem solution : CWBounds.UpperBound 30 12 14 800 := by
  apply MomentCuts.proof 800 data
  · decide +kernel
  unfold check
  exact allYes _ Row301214r14 Row301214r0 Row301214r1 Row301214r2 Row301214r3 Row301214r4 Row301214r5 Row301214r6 Row301214r7 Row301214r8
