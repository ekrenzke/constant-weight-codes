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

structure Cert where
  p : Pair
  blocks : Blocks

def F (n w m : ℕ) (s : Cert) (a b c t : ℕ) :=
  tri n w a b c t s.blocks + if c=w then val n w m s.p a else 0

def Fword (w m : ℕ) (s : Cert) (Z X Y : Finset (Fin n)) :=
  F n w m s (I Z X) (I Z Y) (I X Y) (I Z (X ∩ Y))

lemma posF (hc : IsCode n d w C) (hne : C.card > 0) (s : Cert) :
    0 < ∑ Z ∈ C, ∑ X ∈ C, ∑ Y ∈ C, Fword w C.card s Z X Y := by
  simp only [Fword,F,sum_add_distrib]
  refine add_pos_of_nonneg_of_pos (sum_nonneg fun Z hz => tri_nn hc hz s.blocks) ?_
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
    unfold F; rw [tri_sw]; split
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

def data : Cert := ⟨⟨-104276638439350997859652366975266655955887133897477818618328686724010670311783, 21542564707640347972007899283308769525554119395813029759226059000001855488, 4, 16, [(1, 5199204826247310102963434297595626558166336271364189295353242000031744), (2, 151730229648310181945840664564996122373367435494459604102074588987392), (3, 49237414728333465479956793252131930934751330461038343356293650340380672), (4, 370392048910158647569621172344048146996975773016628889974775079763968), (5, 97790348003842869210323756603606587758040133802329762693120), (6, 119740294063503417767238164165694630417480104129438154752), (7, 1022450718268930128718863447197628309844705104116056064), (8, 10044132657281536115028168345536696127668639731023872), (9, 72184205468337122244930673691562803613749500444672), (10, 972951945163692276042655759618245082674551062528), (11, 24717720692298893838746109740974528579806167040), (12, 1168488228449692670506952159514828180916535296)]⟩, [(0, 0, [[-6249891382890792062197879013376, -29883904234927640821599031001088, -2923594410432379554860367872, -458937573798722961895244578160640, -578020866896802452331529469165568, -1864941126650237175117905920, -584714386104819149604290364964864, 0, 0, 0, 0, 0, -1209333275091124044527879323648], [-716749358579893340997166024359936, 12472692617605494365436956096069632, 1457808740295066004069650792448, 17815142294551817613884457148743680, 41395661614008487466603939987718144, 30485158082358904528505791315968, -55534267710554767996875720794046464, 0, 0, 0, 0, 0, -134246277297710844195041269776384], [-19747313094846052321613322001580032, 254489894767049247048093472139509760, -5616270281383999113322228088832, 47654618816640648884058841008832512, -70877382919265768010149651854393344, -28351244911533057716881668964352, 19866848952164995057736867668557824, 0, 0, 0, 0, 0, -44837333372456791877029084528640], [-40255876010302005465954856655126528, 265768239246939989922153648107814912, -688291877590253307054449510859145216, -801961097820051970073788210462326784, 469777734352692540975459779479601152, -2171215830002189192576866815269928960, 151912504425575090547048357042323456, 0, 0, 0, 0, 0, -1005341956819722575247059676299264], [-46281168454224317403810037319598080, 840445716658935191673380658156142592, 2133953918231482671048400916866662400, -2517778318341364789847920880641900544, 1471545957524231774713916245447540736, 709127698279660408398190989956612096, 479007981944340894422281791412895744, 0, 0, 0, 0, 0, 1518441262335215877852326287900672], [821713564088899852481361643936153600, -2707750327235715747986832770516123648, 17923706912400583698682615451938193408, 8263345215834854071827026620245344256, -4834730338794158423144241395035799552, -10237179742279756587124698405807325184, -1576885063511726178081234391010377728, 0, 0, 0, 0, 0, -6598900010136204362360424740421632], [478989322919937645319661501426354356224, 38169747051796492141144598145847525376, -12342179028794420305041144544801849344, -6770177614064632762378955320587190272, -1138359523867089802941212985456066560, 1909939017734301143058545510809862144, -645534713226349259170159592124448768, 0, 0, 0, 0, 0, 6845172588602058580535131956366540800], [120135522682015239069340919239838531584, 6551099740936390181065148441051529216, -2141591166807631439317666722643705856, -2484396635000253530089941202049695744, -1006525758676623423347821811748306944, 5180912586997734779309754700301074432, 18800967053701545925144912435274055680, 0, 0, 0, 0, 0, -8449143069218164960779327988084559052800]]), (0, 1, [[87500419180890668197182701568000, -396394883541911076385054775050240, 33275753676257549020855009280, 1131281555192538194659857005543424, -1158854232559173999906188295143424, 29542053083761437952100532224, 336111090555057443512886746939392], [138031283726875907587981646495744, -347960932655228042846531124985856, -1025265199747869536804776443904, 3017124374758795782141857708900352, 4771524565918113232917660602204160, -655072305737066495585560821760, 5850079525034945882122177017282560], [3062224404882637837497014285238272, -12439016714117039446959677773971456, 62333767921150892376776863907840, 27864322605453014923897847926489088, 22064215569439622473049969308729344, 50388434210505835079489762099200, -33179198746243100951733248957874176], [-244019818641969789434833541007409152, 1157031725682385044045002391278321664, -1458547477079676550092203098573373440, 427499964491982286585120372094402560, -31753216959931221547075761808080896, 622129126199075600731379668044742656, -120188615642626045383247538581143552], [-25224450540470004165606969220005888, 89198751017325715958039580048883712, -920657914544009177916338813494362112, 35634811896870665759049744730030080, -1178947352996541343083409291870208, -2361070798489282548981958902116515840, -11941791515113306072052318389403648], [1905970954582072697103014350590836736, -7466535845763488823010990478141161472, -6235927516201616556745869715629408256, -2778552984768181082162972848566566912, 209334695636801543943717783877976064, 2083203187601459348008972595142590464, 772334640901851529683706690863628288], [84041795035880103759960622702943797248, 19989940262455764206893344707777134592, 1496249331523493014331147196829794304, -82236437669877306678460562590924800, -639053013198445915423171879884554240, -725854202330198768800977571566059520, -230124276932418433834821594157940736]]), (0, 2, [[-98483467150611944422438011404288, 117518380148119190897281023868928, -72793579008806283573052047360, 249788540749917486873623188733952, -273611139630940896904831049924608, 48999725555216692206198849536, 100232858572408918893130149789696], [207440260547513887958730937466880, -395529223209333766421697360035840, 263381517774487215585412251648, 574492694028363489336694138732544, 329329624262954711914492528164864, -81725194631758974173518495744, 134865703359773039138309681446912], [-40432789084995742491416468610088960, 60072183959132031998299683952787456, -47970905229646378911382015920046080, 13748566047177209697428226682388480, 62705671972413220935676674395078656, -55098976078354427798257862357024768, 26741699397516131677341344528859136], [23397057506453920697263890257412096, -42872277149533785796460244887404544, 103598220412136773172435769943392256, -45169287025431527053053796271783936, -30081897507216343574055046078267392, -149209290929877520719850073755746304, 103852016091580570737801745007640576], [-124536348382302494285443349295923200, 95298268354847206633791503573450752, 262361264537541032296715914624106496, 18288397818739424890314443253088256, 129992132837255230218655916747653120, 155909690823293511904678166986227712, 75289208476865618612291656858206208], [-108041071899082526960734980001497088, 70024414211366647595691222593699840, 325759065848671671091564750366048256, 238944466808278301330532891856207872, 26323613679840344241016952886132736, -383699894915921345055308089596575744, -711443906601077966478739472889413632], [-2299509511561869566236582187712380928, -1678031972498431516650512117288402944, -358743702663953067310770457000542208, -242638984338268469398256990570938368, -128116190767194590451698836973813760, -54152184215496281492588781107150848, -37244374577477175539914321287970816]]), (0, 3, [[-1409274295195896621584909074432, -1034113937369731468710811533312, 22621649302011297394589696, 11368514936197736908699021082624, -11302240680191404332951671930880, -128859331148167816385921024, 2296970325977764909923178643456], [5287550705748743635746814951424, 10301253331543599032066906259456, 192450261484421717377941504, -18175823903574089280544837730304, -16116382759169044588409487622144, -356004517755465933606879232, 18539711676768340905619605159936], [-61480272002373953515390289051648, 73660856775125475702458434977792, -604180778682747847973011456, 3966058901619591806400105283584, 1155520599737377762875453472768, 1518987280209077147875147776, -18501360512396976707753375432704], [-36034235904715120324327990362112, -118840577365266670773333682814976, 579814539676029071807299452928, -236250700340581776209337374474240, -308298488562144486270945120485376, 216388335361972473156060839936, -423305820533121206189583797059584], [-13547567744047118354462012283551744, -9658327491969654233041558493462528, 2385337146529807439600935730413568, -3607324906750557715970968394924032, 123245465877540647120553629450240, 18896239359039341608255191504650240, 5801210312021243968605448694661120], [7137346006151052856374723575021568, 5085754785449823145520768298778624, -22873495029044607689783721056010240, 1895178270701983161900187095400448, -72224301806437492281888837992448, 11907390481818248583640635355955200, -3065724818882107563224879444525056], [-27639180862317355825229790187618304, -19713308247018019197545995177033728, -31321193997726654098324470884204544, -7383003667420574705484011501780992, 219878585644095581362665023340544, -30968025838319982763360745903095808, 11788847219628312461113592509366272]]), (1, 0, [[0, 244473563998917565688496644947968, 3547746300463770103277313589248, 1694934757854974957297965381713920, 7274510178994179374200678854426624, -12506603337529514362746095796224, 2749065706469319621628017361551360], [0, 889528782956775127588687918923776, -2636333829183991539113991864320, -5614940678664670811800851185664000, 3939787919219722445981069734838272, 5521449177394410561364113227776, -7042558866654159122530243568467968], [0, -256442366929723411205500798029004800, 488655460970738072822040859689091072, -1436635359767825702880835451280687104, -65736546345904548946731793077239808, -1545482357614702751857030939541504000, 1074850773189436023118564495957426176], [0, -625291434884275583075295439446081536, 2207280581079654035951590987704303616, -1877590458959206942932795283384303616, -60380979662315181789021678069612544, 3513619226406991154935234349680820224, 1386149180851836207629950155027906560], [0, -2114468486775944970253435020626624512, 8212560995561045105615644995975380992, 3588967390157720011070288757922988032, 339101089245193024382450527486607360, -2450449788942033370281807474033950720, -2943804187814353220062008099727212544], [0, -32391097682166709008344926695347716096, -9012765617961584022550482925937229824, -273365509531040704295852617718824960, 2163019149845560253966129787907866624, 837662897121120090547252128382976000, -2659212432189367218132006571201265664]]), (1, 1, [[0, -42737311943104910710843786657792, 184035307026155238892503040, 197097793288982795786738636685312, -195646447068401622343352580046848, -1239606320992732777457647616, 38259013775447893528932010426368], [0, 418995456937529778420191674236928, 210093912443245483470459240448, -2046597481435485595609548525142016, -2199176074129086025615549149478912, 1215537378490228054581795880960, -234569481537975737776407480107008], [0, -66320066101873335708345297025368064, 129825164762832320595919991249829888, 20543283944271564377554153793126400, -8020199390030604351635880362901504, 284235298769681511158129770360733696, -220919765548498158022798381940736000], [0, 224263923952703048572247712915783680, -337199506348793096240483016162410496, 55815547141940372700190402802614272, -3371428697775622440175265376108544, 160039364522692654141351121809047552, -54262546164119456529539127503224832], [0, -18879037536773403149116153043877888, -154142192046477621605250565358485504, 139062511145758868886054254885732352, -35410719246694664244167084758532096, -659020991221756883418095941255692288, -918594597509852332092243061350858752], [0, -3229674102350300643845130664634482688, -2120245207436107470375661898328702976, -694115070311750284569850846176608256, 22001987582426501975090136952602624, 328342453777444676451140230208028672, 80670322365844984489268916558757888]]), (1, 2, [[0, 20269876081969810053029521522688, 86570304159027655759364096, -42405681731401465436093731045376, 14622595756879440400270399373312, 227514050574164776842166272, 6458473885792224445114519388160], [0, -211033357710218119364003844063232, 63561467948123553255934394368, 3407261897649038658153849290752, 439846144170851374985965549387776, 417469831179807086092635602944, -311154805902475769594399657295872], [0, -172404446774668035078237026516992, 125493364191227949931336564736, -374798107767918125602198674997248, -552689293485462460878893699039232, -1989544702808545500920945836032, -668455120543790442425901528383488], [0, 18178910169338738889155137777958912, -32940209597487826452431058377900032, 7635055499076289160307526261014528, 1445930743060424712446040772444160, 8648681995234830190870588079210496, -10196975463219527842028450842935296], [0, -2819681923438263088703773798825984, -15970955855478714275097202695077888, -1146223757838433299324506241761280, -136301216793887516111899581218816, -51940325757035793450861685488222208, 1634206603013463512645228575064064], [0, -175191401201128969807001357608026112, -130458395434399766691392753177198592, -73695908298876161772427241838346240, -14166971967735506245790036249280512, 54372732653145687673272762487537664, 98032383406123118502670355639828480]]), (2, 0, [[0, 0, -167566583548757252016376381440, -498738051506484705313211916746752, 3535611941739290276348823517265920, -750050394967020886326924804096, 445222928223414374510910332993536], [0, 0, -19900141161170518508126999809097728, -50268714314903278305054477776846848, -11568007008807988077517364243988480, -306083184126133384034248780083625984, 35029980921546792418151099839545344], [0, 0, -102843979327961512352793801516908544, 393637736424393746347613687239409664, -5783122979484588139203470401994752, -2026646201244999069814806127050752, 486835311681733485355089391408644096], [0, 0, -380279916301072319260993289684254720, 680185672283124221741738955492032512, 175091344748768143740764918195945472, -165578716772373020877649288141733888, -628917491373204747014162179438936064], [0, 0, -3665054608414163458008157366578577408, -1469602576973919724494319695970697216, -259393523523257444808588706778710016, 536731340695971225393690847846858752, 413178515443160944632131348659699712]]), (2, 1, [[0, 0, -991493305458537797779456, 13940561958329589654203916091392, -21276978651621232848333545930752, -19296335291407239311523840, 7348615723983526229853937336320], [0, 0, 24125536137446467163563940856725504, -23456353753355039623642047410339840, -610957613527834468672900461232128, -19607068935360598589533763095494656, 42728464527818130042829442681667584], [0, 0, 22376118918744183302624529824612352, -44531437499256346851687812302897152, -38199335283520671957954143071502336, 25067270460370581182552768560234496, -26123650916044103486446189898891264], [0, 0, -15380136922629269855790096543907840, -15135009076576892325741324031492096, -25895264370105794557030667380588544, -100833916529073386164363343486255104, -46265096605023615889304714710351872], [0, 0, -396741830383217570415192926322688000, -190105480467857969116610239756500992, -76500654635689332459573813046149120, 44855376550134199321485886808391680, 139138436971478278784965202090655744]]), (3, 0, [[0, 0, 0, -33689576589286893451332741496832, 51672670585439707132534263382016, 300577532303847859471515648, -17379792990747916826326914301952], [0, 0, 0, 7330871276599845937287883269341184, 18835204067217389239772477099343872, -2280051269196979503967038781521920, 41789373491968418483537055263490048], [0, 0, 0, 4918833673964627919178346470047744, 4537349353355157058572303349055488, 125832552063506674132261243216461824, 3957547546888621242487472778117120], [0, 0, 0, -300887643048963487191461273125519360, -154717989003441703415175162892386304, 13464331793119327668615894215426048, 123251736316278856817609490997182464]])]⟩
theorem solution : CWBounds.UpperBound 33 12 12 1372 := by
  apply MomentCuts.proof 1372 data
  decide +kernel
