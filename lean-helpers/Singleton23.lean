import Bound23

open CWBounds Finset SmallLeave
namespace Rook
namespace Single
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000

def B (C : Code) (y : Y) := C.filter ({y} ⊆ ·)
def l (C : Code) (y : Y) (W : Word) := (L C y ∩ W).card
def s (C : Code) (y x : Y) := ∑ W ∈ B C y, if x ∈ W then (if l C y W = 1 then 1 else 0) else 0
def q (C : Code) (y x : Y) := ∑ W ∈ B C y, if x ∈ W then l C y W else 0
lemma incid (C : Code) (y x : Y) : (∑ W ∈ B C y, if x ∈ W then 1 else 0) = deg C {y,x} := by
  rw [← card_filter,B,filter_filter,deg]
  congr 1;ext;simp [insert_subset_iff]
lemma incid3 (C : Code) (y x z : Y) :
    (∑ W ∈ B C y, if x ∈ W then (if z ∈ W then 1 else 0) else 0) = deg C {y,x,z} := by
  simp_rw [← ite_and]
  rw [← card_filter,B,filter_filter,deg]
  congr 1;ext;simp [insert_subset_iff]
lemma cross (C : Code) (y : Y) (f : Word → ℕ) :
    (∑ x ∈ L C y, ∑ W ∈ B C y, if x ∈ W then f W else 0) =
      ∑ W ∈ B C y, l C y W * f W := by
  rw [sum_comm]
  apply sum_congr rfl;intro W _
  rw [← sum_filter,sum_const,smul_eq_mul,l,show (L C y).filter (· ∈ W) = L C y ∩ W by ext;simp]
lemma lin (hc : IsCode 23 8 6 C) (y : Y) :
    (∑ W ∈ B C y, l C y W) + (∑ x, D C y x) = 5 * (L C y).card := by
  have t := cross C y (fun _ => 1)
  simp_rw [incid,mul_one] at t
  rw [← t,← LsumD,← sum_add_distrib,mul_comm]
  suffices (∑ x ∈ L C y, (deg C {y,x} + D C y x)) = ∑ _x ∈ L C y, 5 by simpa using this
  apply sum_congr rfl;intro x m
  rw [D,ite_eq_right (neqL m)];have := two hc (neqL m);omega
lemma wall (hc : IsCode 23 8 6 C) (m : x ∈ L C y) :
    q C y x + (∑ z ∈ L C y, U C y x z) + 1 = (L C y).card + deg C {y,x} := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have p : (∑ z ∈ L C y, deg C {y,x,z}) = q C y x := by
    simp_rw [← incid3];rw [sum_comm,q]
    apply sum_congr rfl;intro W _
    by_cases k : x ∈ W
    · simp only [k,ite_true];rw [← card_filter,l,show (L C y).filter (· ∈ W) = L C y ∩ W by ext;simp]
    simp [k]
  have eq := sum_congr (s₁:=L C y) rfl (fun z n => show
      deg C {y,x,z} + U C y x z + (if z=x then 1 else 0) = 1 + (if z=x then deg C {y,x} else 0) by
    by_cases a : z=x
    · subst z;simp [U,add_comm]
    have t := neqL m; have w := neqL n
    have v := h3 {y,x,z} (by simp [t,w,(Ne.symm a)])
    simp [U,t,w,(Ne.symm a),a];omega)
  simp only [sum_add_distrib,p,sum_ite_eq',m,ite_true,sum_const,smul_eq_mul,mul_one] at eq
  exact eq
lemma holes (hc : IsCode 23 8 6 C) (y : Y) :
    (∑ x ∈ L C y, ∑ z ∈ L C y, U C y x z) + 22 =
      2 * (L C y).card + 4 * (∑ x, D C y x) + iScore C y := by
  have c := sum_congr (s₁:=F C y) rfl fun z n => splitU hc (inF.mp n).1
  have t : (∑ z ∈ F C y, ∑ x ∈ L C y, U C y z x) = ∑ x ∈ L C y, h C y x := by
    rw [sum_comm];exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => flipU
  have v : (∑ z ∈ F C y, (1 + 4*D C y z)) = (F C y).card := by
    rw [sum_congr rfl (show ∀ z ∈ F C y, 1 + 4*D C y z = 1 by intro z n;rw [fullD n])];simp
  rw [sum_add_distrib,t,v] at c
  have b := sum_congr (s₁:=L C y) rfl fun x n => splitU hc (neqL n)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,LsumD] at b
  have := sizes hc y;unfold iScore;omega
lemma upper (hc : IsCode 23 8 6 C) (hy : deg C {y} ≠ 21) :
    2 * (∑ x ∈ L C y, s C y x) + 23 * (L C y).card + 6 * A C y + iScore C y ≤
      (L C y).card^2 + 142 := by
  have e := sum_congr (s₁:=L C y) rfl fun x m => wall hc m
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_add_distrib,sum_const,smul_eq_mul] at e
  have n := cross C y (fun _ => 1)
  simp_rw [incid,mul_one] at n
  rw [n] at e
  have b : 2 * (∑ x ∈ L C y, s C y x) + 5 * (∑ W ∈ B C y, l C y W) ≤
      (∑ x ∈ L C y, q C y x) + 6 * deg C {y} := by
    unfold s q
    rw [cross,cross,show 6 * deg C {y} = ∑ _W ∈ B C y, 6 by simp [deg,B,Nat.mul_comm],
      mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum;intro W _
    generalize l C y W = t
    split
    · subst t;decide
    have : t ≤ 2 ∨ 3 ≤ t := by omega
    rcases this with g|g
    · interval_cases t <;> first | contradiction | decide
    nlinarith
  have t := T1 hc y;rw [ns,ite_eq_right hy] at t
  have h1 := lin hc y;have h2 := holes hc y;rw [pow_two];omega
lemma lower (hc : IsCode 23 8 6 C) (m : x ∈ L C y) :
    6 + h C x y ≤ D C x y + (L C y).card + I C x y + s C y x := by
  have a := wall hc m
  have n := splitU hc (neqL m)
  have r := h_add hc (neqL m).symm
  rw [swapD] at n
  have d := two hc (neqL m)
  have t : 2 * deg C {y,x} ≤ q C y x + s C y x := by
    rw [← incid,q,s,mul_sum,← sum_add_distrib]
    apply sum_le_sum;intro W _
    by_cases i : x ∈ W
    · have : 0 < l C y W := card_pos.mpr ⟨x,mem_inter.mpr ⟨m,i⟩⟩
      simp only [i,ite_true];split <;> omega
    simp [i]
  rw [swapD (x:=x) (y:=y),D,ite_eq_right (neqL m)] at r n ⊢
  omega
lemma nod (hc : IsCode 23 8 6 C) (hy : deg C {y} ≠ 21) (m : x ∈ L C y) (d : D C x y ≤ A C y) :
    s C y x = 0 := by
  unfold s;apply sum_eq_zero;intro W n
  split_ifs with p e
  · obtain ⟨c,a⟩ := mem_filter.mp n
    have wy : y ∈ W := singleton_subset_iff.mp a
    let Z := W.erase y
    have sz : Z.card = 5 := by rw [show Z = W.erase y by rfl, card_erase_of_mem wy,hc.1 W c]
    have mx : x ∈ Z := mem_erase.mpr ⟨(neqL m).symm,p⟩
    have r : (∑ z ∈ Z, deg C {y,z}) = ∑ T ∈ B C y, (Z ∩ T).card := by
      simp_rw [← incid];rw [sum_comm]
      apply sum_congr rfl;intro T _
      rw [← card_filter,show Z.filter (· ∈ T) = Z ∩ T by ext;simp]
    have k : (∑ z ∈ Z, deg C {y,z}) + D C y x = 25 := by
      have g := sum_congr (s₁:=Z) rfl fun z b => show deg C {y,z} + (if z=x then D C y x else 0) = 5 by
        have u := (mem_erase.mp b).1.symm
        have w := two hc u
        by_cases f : z=x
        · subst z;rw [ite_eq_left rfl,D,ite_eq_right u];omega
        have lz : z ∉ L C y := by
          intro j
          have h1 : (L C y ∩ W).card ≤ 1 := e.le
          exact f (card_le_one.mp h1 z (mem_inter.mpr ⟨j,(mem_erase.mp b).2⟩) x (mem_inter.mpr ⟨m,p⟩))
        rw [inL,D,ite_eq_right u] at lz
        rw [ite_eq_right f];omega
      simpa only [sum_add_distrib,sum_ite_eq',mx,ite_true,sum_const,smul_eq_mul,sz] using g
    have h : (∑ T ∈ B C y, (Z ∩ T).card) ≤ ∑ T ∈ B C y, (1 + if T=W then 4 else 0) := by
      apply sum_le_sum;intro T b
      by_cases a : T=W
      · rw [ite_eq_left a];exact (card_le_card inter_subset_left).trans sz.le
      rw [ite_eq_right a]
      obtain ⟨b,t⟩ := mem_filter.mp b
      have l1 := pk hc c b (Ne.symm a)
      have l2 : y ∈ W ∩ T := mem_inter.mpr ⟨wy,singleton_subset_iff.mp t⟩
      rw [show Z ∩ T = (W ∩ T).erase y by ext;simp [Z],card_erase_of_mem l2];omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq',ite_eq_left n,← r] at h
    change _ ≤ deg C {y} + 4 at h
    rw [swapD] at d;unfold A at d;have := cap1 hc y;omega
  all_goals rfl
end Single
open Single

theorem singles {C : Code} (hc : IsCode 23 8 6 C) (y : Y) (hy : deg C {y} ≠ 21) :
    ∃ s : Y → ℕ, (2 * (∑ x, s x) + 23 * (L C y).card + 6 * A C y + iScore C y ≤ (L C y).card^2 + 142) ∧
    (∀ x, D C x y ≤ A C y → s x = 0) ∧
    ∀ x, 2 ≤ D C x y → 6 + h C x y ≤ D C x y + (L C y).card + I C x y + s x := by
  refine ⟨fun x => if x ∈ L C y then s C y x else 0, ?_, ?_, ?_⟩
  · rw [← sum_filter,show (univ.filter fun x => x ∈ L C y) = L C y by ext;simp]
    exact upper hc hy
  · intro x d;dsimp only;split;next m => exact nod hc hy m d
    rfl
  · intro x d
    have m := swapL.mp (show y ∈ L C x from inL.mpr (by omega))
    dsimp only;rw [ite_eq_left m];exact lower hc m
end Rook
#print axioms Rook.singles
