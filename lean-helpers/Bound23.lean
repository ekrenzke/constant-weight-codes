import Link23
import Gauss23

-- Pivot
namespace Rook
open Finset
set_option maxHeartbeats 2000000
lemma nonsing {k : ℕ} (M : Fin k → Fin k → ℤ) (hv : piv k M = true)
    (v : Fin k → ℚ) (h : ∀ i, (∑ j, (M i j : ℚ)*v j) = 0) : ∀ i, v i = 0 := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    simp only [piv,Bool.and_eq_true,bne_iff_ne] at hv
    simp_rw [Fin.sum_univ_succ] at h
    have tail := ih _ hv.2 (fun j => v j.succ) (by
      intro i
      simp only [Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      linear_combination (M 0 0 : ℚ)*(h i.succ) - (M i.succ 0 : ℚ)*(h 0))
    intro i
    refine Fin.cases ?_ tail i
    have hz : (M 0 0 : ℚ) ≠ 0 := by exact_mod_cast hv.1
    simpa [tail,hz] using h 0

lemma classify {k : ℕ} (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ)
    (hd : (∑ i, d i) = 5) (hp : ∀ i, 1 ≤ d i)
    (hg : (∑ i, ∑ j, G i j) + 2 = 2*k) (hb : ∀ i j, G i j ≤ 1)
    (hs : ∀ i j, G i j = G j i) (hz : ∀ i, G i i = 0)
    (v : Fin k → ℚ) (hn : ∃ i, v i ≠ 0) (hv : ∀ i, (∑ j, (N d G i j : ℚ)*v j) = 0) : nice d G := by
  have hk : k ≤ 5 := by
    have := sum_le_sum (s:=univ) (fun i _ => hp i)
    simpa [hd] using this
  have bd (i) : d i - 1 < 6-k := by
    have q := sum_le_sum (s:=univ.erase i) (fun j _ => hp j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id,mul_one] at q
    have t := add_sum_erase univ d (mem_univ i)
    have := hp i
    omega
  by_cases small : k ≤ 2
  · refine ⟨by omega, fun i => ?_⟩
    have t := sum_le_sum (s:=univ.erase i) (fun j _ => hb i j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id,mul_one] at t
    have q := add_sum_erase univ (G i) (mem_univ i)
    rw [hz] at q
    have := hp i
    unfold H
    omega
  suffices test d G by
    rcases this hd hg with he|he
    · obtain ⟨i,u⟩ := hn; exact (u (nonsing _ he v hv i)).elim
    exact he
  let b : Fin k → Fin (6-k) := fun i => ⟨d i-1, bd i⟩
  let a : Fin k → Fin k → Fin 2 := fun i j => ⟨G i j, Nat.lt_succ_of_le (hb i j)⟩
  have u (i) : (b i).val+1=d i := Nat.sub_add_cancel (hp i)
  have l (i j) : (a i j).val = G i j := rfl
  have : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl|rfl|rfl
  · have chk := check3 (b 0) (b 1) (b 2) (a 0 1) (a 0 2) (a 1 2)
    simp only [u,l] at chk
    convert chk using 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _
  · have chk := check4 (b 0) (b 1) (b 2) (b 3) (a 0 1) (a 0 2) (a 0 3) (a 1 2) (a 1 3) (a 2 3)
    simp only [u,l] at chk
    convert chk using 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _
  · have chk := check5 (b 0) (b 1) (b 2) (b 3) (b 4) (a 0 1) (a 0 2) (a 0 3) (a 0 4) (a 1 2) (a 1 3) (a 1 4) (a 2 3) (a 2 4) (a 3 4)
    simp only [u,l] at chk
    convert chk using 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _
end Rook

-- Sat
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y} {v : Y → ℚ}
set_option maxHeartbeats 2500000
lemma mulN {k : ℕ} (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) (w : Fin k → ℚ) (i : Fin k) :
    (∑ j, (N d G i j : ℚ)*w j) =
      ((16-4*(d i : ℚ)-H d G i)*w i - 4*∑ j, (G i j : ℚ)*w j) * (26-k) +
      (4+(H d G i : ℚ))*(∑ j, (4+(H d G j : ℚ))*w j) := by
  let diag := (16-4*(d i : ℚ)-H d G i)*w i
  have e : (16-4*(d i : ℚ)-H d G i)*w i = ∑ j, if i = j then diag else 0 := by simp [diag]
  rw [e,mul_sum,← sum_sub_distrib,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro j _
  unfold N
  by_cases b : i = j
  · subst j; simp [diag];push_cast;ring
  simp [b]; push_cast;ring

lemma overL {M : Type} [AddCommMonoid M] {k : ℕ} (e : Fin k ≃ L C x) (f : Y → M) :
    (∑ i, f (e i).val) = ∑ y ∈ L C x, f y := by
  conv_rhs => rw [← sum_coe_sort]
  exact e.sum_comp (fun j => f j.val)
lemma saturated (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    (L C x).card ≤ 4 ∧ ∀ y ∈ L C x, h C x y + 1 ≥ 4*D C x y ∧
      (2 ≤ D C x y → h C x y ≥ 8) ∧ ((L C x).card = 4 → 2 ≤ D C x y → h C x y ≥ 9) := by
  obtain ⟨v,hn,kv⟩ := kernel hc a
  let k := (L C x).card
  let e : Fin k ≃ L C x := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let f := fun i => (e i).val
  let d := fun i => D C x (f i)
  let G := fun i j => U C x (f i) (f j)
  let w := fun i => v (f i)
  have mem (i) : f i ∈ L C x := (e i).property
  have onto (y) (m : y ∈ L C x) : ∃ i, f i = y := by
    obtain ⟨i,q⟩ := e.surjective ⟨y,m⟩;exact ⟨i,congrArg Subtype.val q⟩
  have hEq (i) : H d G i = h C x (f i) := by
    have b := splitU hc (neqL (mem i))
    rw [H,show (∑ j, G i j) = ∑ y ∈ L C x, U C x (f i) y from overL e (U C x (f i))]
    unfold d;omega
  have t : nice d G := by
    refine classify d G ?_ ?_ ?_ ?_ ?_ ?_ w ?_ ?_
    rotate_left 6
    · obtain ⟨i,m,r⟩ := lowNZ hc a kv hn
      obtain ⟨j,rfl⟩ := onto i m
      exact ⟨j,r⟩
    · intro i
      rw [mulN]
      simp_rw [hEq]
      rw [show (∑ j, (4 + (h C x (f j) : ℚ)) * w j) =
          ∑ y ∈ L C x, (4 + (h C x y : ℚ))*v y from overL e (fun y => (4+(h C x y : ℚ))*v y),
        totalEq hc a kv,
        show (∑ j, (G i j : ℚ)*w j) = (∑ y ∈ L C x, (U C x (f i) y : ℚ)*v y) from
          overL e (fun y => (U C x (f i) y : ℚ)*v y)]
      unfold d w k
      linear_combination (26-((L C x).card : ℚ))*(lowEq hc a kv (mem i))
    · rw [show (∑ i, d i) = ∑ y ∈ L C x, D C x y from overL e (D C x),LsumD]
      have := totalD hc x;omega
    · exact fun i => inL.mp (mem i)
    · have r (i) : (∑ j, G i j) = ∑ y ∈ L C x, U C x (f i) y := overL e (U C x (f i))
      simp_rw [r]
      rw [show (∑ i, ∑ y ∈ L C x, U C x (f i) y) = ∑ z ∈ L C x, ∑ y ∈ L C x, U C x z y from
        overL e (fun z => ∑ y ∈ L C x, U C x z y)]
      exact sumLL hc a
    · exact fun i j => leU
    · exact fun i j => flipU
    · intro i;simp [G,U]
  refine ⟨t.1,?_⟩
  intro y m;obtain ⟨i,rfl⟩ := onto y m
  rw [← hEq];exact t.2 i
end Rook

-- Income
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
def I (C : Code) (x y : Y) := ∑ z ∈ F C x ∩ F C y, U C x y z
def income (C : Code) (y : Y) := ∑ x, I C x y
lemma cyc (f : Y → Y → Y → ℕ) :
    ∑ x, ∑ y, ∑ z, f y z x = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
lemma I_sum (C : Code) : ∑ y, income C y = ∑ z, iScore C z := by
  unfold income I iScore h
  rw [sum_comm]
  have u (x y) : (∑ z ∈ F C x ∩ F C y, U C x y z) =
      ∑ z, if x ∈ F C z then (if y ∈ F C z then U C z x y else 0) else 0 := by
    rw [show F C x ∩ F C y = univ.filter (fun z => x ∈ F C z ∧ y ∈ F C z) by
      ext z; simp only [mem_inter,mem_filter,mem_univ,true_and];rw [swapF,swapF (x:=y)],sum_filter]
    apply sum_congr rfl;intro z _
    rw [rot (x:=z)]
    split_ifs <;> tauto
  simp_rw [u]
  rw [←cyc (fun x y z => if x ∈ F C z then (if y ∈ F C z then U C z x y else 0) else 0)]
  apply sum_congr rfl;intro z _
  conv_rhs => rw [show F C z = univ.filter (fun x => x ∈ F C z) by ext;simp,sum_filter]
  apply sum_congr rfl;intro x _
  by_cases n : x ∈ F C z
  · simp [n,← sum_filter]
  simp [n]
lemma h_add (hc : IsCode 23 8 6 C) (e : x ≠ y) :
    h C x y + h C y x ≤ 1 + 4*D C x y + I C x y := by
  unfold h I
  simp_rw [swapU (x:=y) (y:=x)]
  rw [← sum_union_inter, ← totalU hc e]
  exact Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ _)) _
lemma h_bnd (hc : IsCode 23 8 6 C) (m : y ∈ L C x) :
    h C x y + 1 ≤ (L C y).card + I C x y := by
  let S := F C x \ F C y
  have t : S ⊆ (L C y).erase x := by
    intro z n
    obtain ⟨p,q⟩ := mem_sdiff.mp n
    refine mem_erase.mpr ⟨(inF.mp p).1.symm,?_⟩
    have r : z ∈ L C y ∪ F C y := by
      rw [partition hc,inV]; rintro rfl;exact disjoint_left.mp disj m p
    exact (mem_union.mp r).resolve_right q
  have u := card_le_card t
  rw [card_erase_of_mem (swapL.mp m)] at u
  have v : 0 < (L C y).card := card_pos.mpr ⟨x,swapL.mp m⟩
  have w : ∑ z ∈ S, U C x y z ≤ ∑ _z ∈ S, 1 := sum_le_sum fun z _ => leU
  rw [sum_const,smul_eq_mul,mul_one] at w
  have r : (∑ z ∈ S, U C x y z) + I C x y = h C x y := by
    unfold I h
    rw [← sum_union (by unfold S; exact disjoint_left.mpr fun z a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2)]
    congr 1;ext z;simp [S]
  omega

def A (C : Code) (x : Y) := 20-deg C {x}
def ns (C : Code) (x : Y) : ℕ := if deg C {x} = 21 then 0 else 1
lemma T1 (hc : IsCode 23 8 6 C) (x : Y) : ns C x + A C x + deg C {x} = 21 := by
  have := cap1 hc x; unfold ns A;split <;> omega
lemma eqD (hc : IsCode 23 8 6 C) (x : Y) :
    (∑ y, D C x y) = 5 + 5*ns C x + 5*A C x := by
  have := totalD hc x; have := T1 hc x; omega
lemma satI (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (b : deg C {y} = 21) :
    D C x y ≤ I C x y := by
  by_cases m : y ∈ L C x
  · have t := h_add hc (neqL m)
    have u := ((saturated hc a).2 y m).1
    have v := ((saturated hc b).2 x (swapL.mp m)).1
    rw [swapD] at v
    have := inL.mp m;omega
  rw [inL] at m;omega
end Rook

-- Boot
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
lemma D_transfer (hc : IsCode 23 8 6 C) (x y : Y) :
    D C x y ≤ ns C x * D C x y + ns C y * D C y x + I C x y := by
  unfold ns;rw [swapD (x:=y)]
  split_ifs with a b
  · simpa using satI hc a b
  all_goals omega
lemma D_used (hc : IsCode 23 8 6 C) (x : Y) :
    (∑ y, ns C x * D C x y) ≤ 10*ns C x + 5*A C x := by
  rw [←mul_sum,eqD hc];unfold ns; split <;> omega
lemma budget (hc : IsCode 23 8 6 C) (q : 79 ≤ C.card) :
    (∑ x, ns C x) + (∑ x, A C x) ≤ 9 := by
  have s := SmallLeave.count hc (A:=∅) (h:=0) (by simp)
  simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg]] at s
  have b := sum_congr (s₁:=univ) rfl fun x _ => T1 hc x
  rw [sum_add_distrib,sum_add_distrib,s,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
  omega
lemma A_total (hc : IsCode 23 8 6 C) (q : 79 ≤ C.card) : (∑ x, A C x) ≤ 2 := by
  have t := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => D_transfer hc x y))
  simp only [sum_add_distrib] at t
  rw [sum_comm (f:=fun _x y => ns C y * D C y _x),sum_comm (f:=I C),show (∑ y, ∑ x, I C x y) = _ from I_sum C] at t
  simp_rw [eqD hc] at t
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←mul_sum,←mul_sum] at t
  have u := sum_le_sum (s:=univ) fun x _ => D_used hc x
  rw [sum_add_distrib,← mul_sum,← mul_sum] at u
  have v : (∑ x, iScore C x) ≤ ∑ x, 3*A C x := sum_le_sum fun x _ => iScore_lim hc x
  rw [← mul_sum] at v
  have := budget hc q
  omega
lemma A_lim (hc : IsCode 23 8 6 C) (q : 79 ≤ C.card) (x : Y) : A C x ≤ 2 :=
  (single_le_sum (f:=A C) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans (A_total hc q)
end Rook

-- Pay
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
def pay (C : Code) (x y : Y) : ℕ :=
  if deg C {x} = 21 ∧ 2 ≤ D C x y then if h C x y = 8 then 1 else 2 else 0
lemma paid (hc : IsCode 23 8 6 C) (x : Y) : 2 ≤ 2*ns C x + ∑ y, pay C x y := by
  unfold ns
  split
  next a =>
    simp only [mul_zero,zero_add]
    by_contra! t
    obtain ⟨k,b⟩ := saturated hc a
    have s : (∑ y ∈ L C x, pay C x y) ≤ ∑ y, pay C x y := sum_le_sum_of_subset (subset_univ _)
    have l : ∑ y ∈ L C x, D C x y ≤ ∑ y ∈ L C x,
        (1 + (if (L C x).card = 4 then 0 else pay C x y)) := by
      apply sum_le_sum
      intro y m
      have := single_le_sum (f:=pay C x) (fun _ _ => Nat.zero_le _) (mem_univ y)
      obtain ⟨r,_,v⟩ := b y m
      unfold pay at *
      split_ifs at * <;> omega
    rw [LsumD,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at l
    have := totalD hc x
    by_cases e : (L C x).card = 4
    · simp [e] at l; omega
    simp only [e,ite_false] at l; omega
  omega
lemma p_hi (hc : IsCode 23 8 6 C) (p : pay C x y ≠ 0) :
    deg C {x} = 21 ∧ 2 ≤ D C x y ∧ y ∈ L C x ∧ pay C x y + 7 ≤ h C x y ∧ pay C x y ≤ 2 := by
  unfold pay at p ⊢
  split at p
  next u =>
    have m : y ∈ L C x := inL.mpr (by omega)
    have := ((saturated hc u.1).2 y m).2.1 u.2
    refine ⟨u.1,u.2,m,?_⟩
    split_ifs at * <;> omega
  contradiction
lemma rec_card (hc : IsCode 23 8 6 C) (y : Y) :
    (∑ x, pay C x y) ≤ 2*(L C y).card ∧
    (∑ x, pay C x y) + 2*(L C y).card ≤ 2*(5 + 5*ns C y + 5*A C y) := by
  have e : (∑ x ∈ L C y, pay C x y) = ∑ x, pay C x y := by
    apply sum_subset (subset_univ _)
    intro x _ m;by_contra t;exact m (swapL.mp (p_hi hc t).2.2.1)
  have u : (∑ x ∈ L C y, pay C x y) ≤ ∑ _x ∈ L C y, 2 := by
    apply sum_le_sum
    intro x _; unfold pay;split_ifs <;> omega
  have v : (∑ x ∈ L C y, (pay C x y+2)) ≤ ∑ x ∈ L C y, 2*D C y x := by
    apply sum_le_sum
    intro x m
    have := inL.mp m
    rw [swapD] at this ⊢
    unfold pay;split_ifs <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,LsumD,eqD hc,e] at v
  rw [sum_const,smul_eq_mul,e] at u
  omega
end Rook

-- Rec
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
lemma rec_low (hc : IsCode 23 8 6 C) (b : (L C y).card ≤ 8) :
    (∑ x, pay C x y) ≤ 2*income C y := by
  rw [income,mul_sum]
  apply sum_le_sum;intro x _
  by_cases p : pay C x y = 0
  · omega
  obtain ⟨_,_,m,w,_⟩ := p_hi hc p
  have := h_bnd hc m; omega
lemma rec_nine (hc : IsCode 23 8 6 C) (b : (L C y).card = 9) :
    (∑ x, pay C x y) + (L C y).card ≤ 5 + 5*ns C y + 5*A C y + income C y := by
  have e : (∑ x ∈ L C y, pay C x y) = ∑ x, pay C x y := by
    apply sum_subset (subset_univ _)
    intro x _ m;by_contra t;exact m (swapL.mp (p_hi hc t).2.2.1)
  have v : (∑ x ∈ L C y, (pay C x y+1)) ≤ ∑ x ∈ L C y, (D C y x+I C x y) := by
    apply sum_le_sum
    intro x m
    have := inL.mp m
    by_cases p : pay C x y = 0
    · omega
    obtain ⟨_,d,n,w,_⟩ := p_hi hc p
    have := h_bnd hc n
    rw [swapD];omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_add_distrib,LsumD,eqD hc,e] at v
  exact v.trans (Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _)
lemma receive (hc : IsCode 23 8 6 C) (q : 79 ≤ C.card) (y : Y) :
    (∑ x, pay C x y) + 2*iScore C y ≤ ns C y + 11*A C y + 2*income C y := by
  obtain ⟨u,v⟩ := rec_card hc y
  have b := A_lim hc q y
  have l := iScore_lim hc y
  change _ ≤ 3*A C y at l
  have a := T1 hc y
  by_cases r : iScore C y ≠ 0
  · obtain ⟨d,f⟩ := iScore_pos hc r
    have := sizes hc y
    have t : ns C y ≤ 1 := by unfold ns; split <;> omega
    omega
  by_cases e : (L C y).card ≤ 8
  · have := rec_low hc e;omega
  have t : ns C y ≤ 1 := by unfold ns; split <;> omega
  by_cases g : (L C y).card = 9
  · have := rec_nine hc g;omega
  omega

theorem bound : UpperBound 23 8 6 78 := by
  intro C hc
  by_contra! q
  have t := budget hc q
  have u := sum_le_sum (s:=univ) fun x _ => paid hc x
  have v := sum_le_sum (s:=univ) fun y _ => receive hc q y
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,←mul_sum,sum_comm (f:=pay C)] at u
  simp only [sum_add_distrib,← mul_sum,I_sum] at v
  have g : (∑ x, A C x) ≤ 2 := A_total hc q
  omega
end Rook
