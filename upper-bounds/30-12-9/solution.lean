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

def evalH (m k a b t : ℕ) := H k t (a-t) (b-t) (m+t-a-b)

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
  simp only [E,evalH,I,a,b,c,z,e,card_sdiff_of_subset u]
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

structure Pair where
  K : ℤ
  v : ℕ
  r : ℕ
  q : ℤ
  rs : List (ℕ × ℕ)

def cost (n w m : ℕ) (p : Pair) :=
  p.K*m + p.v*L n w m p.r p.q - 1

def val (n w m : ℕ) (p : Pair) (a : ℕ) : ℤ :=
  p.K + p.v*m*(bin a p.r : ℤ) + lp n w a p.rs -
    if a = w then cost n w m p else 0

lemma diag (hx : X.card = w) (hy : Y.card = w) : I X Y = w ↔ X = Y := by
  constructor
  · intro e
    have h : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by change _ ≤ I X Y; omega)
    have g : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by change _ ≤ I X Y; omega)
    exact h.symm.trans g
  · rintro rfl; simp [I,hx]

lemma pair_pos (hc : IsCode n d w C) (hne : 0 < C.card) (p : Pair) :
    0 < ∑ X ∈ C, ∑ Y ∈ C, val n w C.card p (I X Y) := by
  have e (X) (hx : X ∈ C) :
      ∑ Y ∈ C, (if I X Y = w then cost n w C.card p else 0) = cost n w C.card p := by
    calc
      _ = ∑ Y ∈ C, (if X = Y then cost n w C.card p else 0) :=
        sum_congr rfl fun Y hy => by simp only [diag (hc.1 X hx) (hc.1 Y hy)]
      _ = _ := by simp [hx]
  have f := cut hc p.r p.q
  have g : ∑ X ∈ C, ∑ Y ∈ C, (bin (w - D X Y) p.r : ℤ) =
      ∑ X ∈ C, ∑ Y ∈ C, (bin (I X Y) p.r : ℤ) :=
    sum_congr rfl fun X hx => sum_congr rfl fun Y _ => by rw [Dinter (hc.1 X hx)]; rfl
  rw [g] at f
  simp only [val,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [sum_congr rfl e]
  simp only [sum_const,nsmul_eq_mul,cost]
  have h : (0:ℤ) < C.card := by omega
  linarith only [h, mul_le_mul_of_nonneg_left f (show (0:ℤ) ≤ p.v*C.card by positivity),lp_nn hc p.rs]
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
  | (k,j,vs)::bs => gram a b vs * evalH w k a b t * evalH (n-w) j (w-a) (w-b) (c-t) +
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
    unfold evalH; rw [Hflip,show m+u-a-b=m+u-b-a by omega]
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
    simp only [tri,sum_add_distrib]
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
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {C : Finset (Finset (Fin 30))} {X Y Z : Finset (Fin 30)}

def oneAt (i j : ℕ) : ℤ := if i = j then 1 else 0

def ct (C : Finset (Finset (Fin 30))) (Z : Finset (Fin 30)) (i : ℕ) :=
  (C.filter (fun X => I Z X = i)).card

lemma totalS (C : Finset (Finset (Fin 30))) (Z : Finset (Fin 30)) (i : ℕ) :
    ∑ X ∈ C, oneAt (I Z X) i = (ct C Z i : ℤ) := by
  simp [ct,oneAt]

lemma nine (hc : IsCode 30 12 9 C) (hz : Z ∈ C) : (ct C Z 9 : ℤ) = 1 := by
  rw [←totalS,sum_eq_single_of_mem Z hz]
  · simp [oneAt,I,hc.1 Z hz]
  · exact fun X hx ne => by simp [oneAt,diag (hc.1 Z hz) (hc.1 X hx),Ne.symm ne]

def wt (i : ℕ) : ℤ := 2 * oneAt i 0 + oneAt i 1

def rest (q : ℤ) (a : ℕ) := 24*oneAt a 0 + 5*oneAt a 1 -
  (2*q+1)*(18*oneAt a 0+8*oneAt a 1) + q*(q+1)*21*oneAt a 9

lemma major (hc : IsCode 30 12 9 C) (hx : X ∈ C) (hy : Y ∈ C) (Z : Finset (Fin 30)) (q : ℤ) :
    entry 0 1 q [2,1] 30 9 (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y)) ≤
    3*wt (I Z X)*wt (I Z Y) + if I X Y = 9 then rest q (I Z X) else 0 := by
  have e (a : ℕ) : atV [2,1] a = wt a := by
    match a with
    | 0 | 1 | (_+2) => rfl
  have wp (a : ℕ) : 0 ≤ wt a := by simp only [wt,oneAt];split_ifs <;> norm_num
  have f (c t : ℕ) : countM 0 1 t c = ((c-t:ℕ):ℤ) := by simp [countM,bin_eq]
  simp only [entry,e,f]
  by_cases h : X = Y
  · subst Y
    rw [(diag (hc.1 X hx) (hc.1 X hx)).mpr rfl,inter_self]
    generalize I Z X = a
    simp only [↓reduceIte,rest,wt,oneAt]
    split_ifs <;> first | omega | (subst_vars;norm_num <;> ring_nf <;> omega)
  simp only [ite_eq_right ((diag (hc.1 X hx) (hc.1 Y hy)).not.mpr h)]
  have d := Dbound hc hx hy h
  rw [←dist (hc.1 X hx)] at d
  have b : ((I X Y - I Z (X ∩ Y) : ℕ):ℤ) ≤ 3 := by omega
  rw [sub_zero,add_zero,mul_assoc 3,mul_comm 3]
  exact mul_le_mul_of_nonneg_left b (mul_nonneg (wp _) (wp _))

def quota (x y : ℕ) : ℤ := ((18*x+8*y)/21:ℕ)

def admiss (x y : ℕ) : Prop :=
  0 ≤ 3*(2*(x:ℤ)+y)*(2*(x:ℤ)+y) + (24*x + 5*y - (2*quota x y+1)*(18*x+8*y) + quota x y*(quota x y+1)*21)

instance (x y : ℕ) : Decidable (admiss x y) := by unfold admiss; infer_instance

lemma prof_ok (hc : IsCode 30 12 9 C) (hz : Z ∈ C) : admiss (ct C Z 0) (ct C Z 1) := by
  let q := quota (ct C Z 0) (ct C Z 1)
  have b := (entry_nn hc hz 0 1 q [2,1]).trans
    (sum_le_sum fun X hx => sum_le_sum fun Y hy => major hc hx hy Z q)
  have r (X) (hx : X ∈ C) : ∑ Y ∈ C, (if I X Y = 9 then rest q (I Z X) else 0) = rest q (I Z X) := by
    rw [sum_eq_single_of_mem X hx]
    · simp [I,hc.1 X hx]
    · exact fun Y hy ne => by simp [diag (hc.1 X hx) (hc.1 Y hy),Ne.symm ne]
  simp only [sum_add_distrib] at b
  rw [sum_congr rfl r] at b
  simp only [←mul_sum,←sum_mul] at b
  simp only [wt,rest,sum_add_distrib,sum_sub_distrib,←mul_sum,totalS,nine hc hz,mul_one] at b
  exact b

structure Poly where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  t : ℤ
  u : ℤ

def testXY (P : Poly) (x y : ℤ) := 2*P.p*x*x + P.q*x*y + P.q*y*x + 2*P.r*y*y +
  P.s*x + P.s*x + P.t*y + P.t*y + 2*P.u

def passes (P : Poly) := (List.range 75).all fun x => (List.range 75).all fun y =>
    if admiss x y then decide (0 ≤ testXY P x y) else true

def poly (P : Poly) (a b : ℕ) : ℤ :=
  2*P.p*oneAt a 0*oneAt b 0 + P.q*oneAt a 0*oneAt b 1 + P.q*oneAt a 1*oneAt b 0 +
  2*P.r*oneAt a 1*oneAt b 1 + P.s*oneAt a 0*oneAt b 9 + P.s*oneAt a 9*oneAt b 0 +
  P.t*oneAt a 1*oneAt b 9 + P.t*oneAt a 9*oneAt b 1 + 2*P.u*oneAt a 9*oneAt b 9

lemma poly_sw (P : Poly) (a b : ℕ) : poly P a b = poly P b a := by unfold poly; ring

lemma poly_nn (hc : IsCode 30 12 9 C) (hz : Z ∈ C) (hm : C.card = 74) (P : Poly) (hp : passes P) :
    0 ≤ ∑ X ∈ C, ∑ Y ∈ C, poly P (I Z X) (I Z Y) := by
  have c (i : ℕ) : ct C Z i ∈ List.range 75 := List.mem_range.mpr
    ((card_filter_le _ _).trans_lt (by omega : C.card < 75))
  unfold passes at hp
  have e := List.all_eq_true.mp (List.all_eq_true.mp hp _ (c 0)) _ (c 1)
  rw [ite_eq_left (prof_ok hc hz),decide_eq_true_eq] at e
  simp only [poly,sum_add_distrib,←mul_sum,←sum_mul,totalS,nine hc hz,mul_one]
  exact e
end MomentCuts
namespace MomentCuts
open CWBounds Finset
variable {n d w : ℕ} {C : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}
structure Cert where
  p : Pair
  blocks : Blocks
  ms : List Mark
  v : Vec
  P : Poly

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  poly s.P a b + flux w m s.v a b c + (tri n w a b c t s.blocks + terms n w a b c t s.ms + if c=w then val n w m s.p a else 0)

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) (hn : n=30) (hd : d=12) (hw : w=9) (hm : C.card=74) (hp : passes s.P) :
    0 < ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by
  simp only [Fword,F,sum_add_distrib]
  simp only [add_assoc (∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, poly s.P (I Z X) (I Z Y))]
  subst n d w
  refine add_pos_of_nonneg_of_pos (sum_nonneg fun Z hz => poly_nn hc hz hm s.P hp) ?_
  simp only [flux_zero hc, sum_const_zero,zero_add]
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
    unfold F; rw [poly_sw s.P i j,flux_sw _ g,tri_sw,terms_sw _ _ _ _ _ _ g]; split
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

lemma reject (s : Cert) (hc : IsCode n d w C) (hne : 0 < C.card) (hn : n=30) (hd : d=12) (hw : w=9) (hm : C.card=74) (hp : passes s.P)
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
  have p := posF hc hne s hn hd hw hm hp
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

theorem proof {n d w : ℕ} (u : ℕ) (s : Cert) (hn : n=30) (hd : d=12) (hw : w=9) (hu : u=73) (hp : passes s.P) (ck : check n d w (u+1) s) :
    UpperBound n d w u := by
  intro C₀ h₀
  by_contra! hbad
  obtain ⟨C,sub,hm⟩ := exists_subset_card_eq hbad
  have hc : IsCode n d w C :=
    ⟨fun x hx => h₀.1 x (sub hx),fun x hx y hy => h₀.2 x (sub hx) y (sub hy)⟩
  change C.card = u + 1 at hm
  apply reject s hc (by omega) hn hd hw (by omega) hp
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

def data : Cert := ⟨⟨4090713714294320126808420784103658074519512984542667862927169421146638375884855, 0, 0, 0, []⟩, [(0, 0, [[-1107628732287806070259575399907328, -1486495429935026225565179813298176, -82124895643369116365433602048, 0, 0, 0, 0, 0, 0, -214590905853642404456353325121536], [-3855434371991890726790757485641728, 2939487739007750225205410387722240, -1814177996678357660671143837696, 0, 0, 0, 0, 0, 0, -462018905849148179086074261274624], [-245897594471487839133222232391680, -15265622314964802843219375161344, 163621769648119359546617833847783424, 0, 0, 0, 0, 0, 0, 1312348707256526561047147307859968], [63904503050023838557824467297370112, 15307842965154527808239516189196288, 3593567681102561660353163506483200, 0, 0, 0, 0, 0, 0, -435888916447427886475465979720630272]]), (0, 1, [[100889272528180114034840964169728, -183518255421653696794544759111680, -426360649007884221687206510592, 227223501216918036169538725216256], [-3397900933113849896119895035215872, 13098206162362493708995509249638400, -16854269958632767988150814224941056, 12055908324558999363855954745491456], [-9737902108509709707893863322254049280, -19112003425116259437211707709054779392, -20866175532681928235525708279820845056, -11151347325800303956748392364777668608], [-47072482244544808484792817157656281088, -5063369242747747549825983874112421888, 17603756009546489196832042389325479936, 16844179092841605304596057064847966208]]), (1, 0, [[0, -155069376224842807109381934546944, -28932603612912117089044529152, 733658545951026504347674442989568], [0, -94825594156671061879725686905634816, 103551230218872664813118253053247488, -20038681223661359640082440158969856], [0, -80248490209711105523206415778878324736, -76769355254107279641418733760653819904, -16964709980985236102793176822977658880]]), (1, 1, [[0, 60198244134447146862027105894400, 2854773327697075919715827712, -55556424867346894106227791364096], [0, 3712470500392080920806140638396416, -5307836080125709984386777524207616, 4022380010759283504288554547150848], [0, 7322440571616560600954129603924852736, 11134703039649385966083418419483377664, 7934813179501407656589062884590354432]]), (2, 0, [[0, 0, 16865713071753712112067338500571136, -24736498517598413635983000918294528], [0, 0, -23198949772755254119718858647547150336, -15817389439938522842663320747063115776]])], [(0, 2, 6, [1, 1, 1, 1], 2078583073576941248376626332012778797519797077090438305154940741791357337600), (1, 1, 6, [0, 2, 2, 1], 6958160168881598597044143355149298992815349700823504483350543771525583994880), (1, 1, 6, [0, 2, 1, 1], 2525060639778460320501458750631392301106923463097710846651051393679360000000), (0, 0, 4643, [60, 63, 1, 64], 7416106235766928291423978869558529588870753051259983392267040929435615232)], [-50818800015306234608140815056423761767100292513549416636613787212829081731072, -34538839184904582560538196466950204850640020273571051521665408917004278038528, 14604593628927582545968411580517910559600511963019888578249990120739631529984, -14148509647632108528486555714265322786829221782604056047575596984747700518912, 0, 0, 0, 0, 0, 0], ⟨38527892511336080972445611866561146267228496545392740864727326936507120353280, 55813839249831451590811664878325695607788537045246734612660583817629394796544, 38459225415232802374953173440924231674288375371880098457675624795959208181760, -3490561777569374645896347150629644615850629707544204835874403601019798026190848, -1413486530132946858406425277589982136488984780843448408191071815338329840287744, 22546159680319758139505369622475755248775421843251000010690681238789816320000000⟩⟩
theorem solution : CWBounds.UpperBound 30 12 9 73 := by
  apply MomentCuts.proof 73 data <;> decide +kernel
#print axioms solution
