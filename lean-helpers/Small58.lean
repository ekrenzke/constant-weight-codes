import Plan58
open Finset Matrix
namespace P58.Plan
namespace Tiny

-- Symmetric entries after multiplication by 336.
def diagZ (d g a b : ℕ) : ℤ := 2240 - 728*(d:ℤ) + 56*d*d + 56*g + 8*a + 7*b
def offZ (d e g a b : ℕ) : ℤ := 56*(d:ℤ)*e - 336*g - 48*a - 7*b
def coeff (m x : ℕ) : ℤ := 6 * 48^((59-m-x)/2) * 7^x
def reject (v : ℤ) := !(v.natAbs.sqrt * v.natAbs.sqrt == v.natAbs)

theorem not_square {v : ℤ} (h : reject v) (hs : IsSquare (v:ℚ)) : False := by
  obtain ⟨w,rfl⟩ := Rat.isSquare_intCast_iff.mp hs
  simp [reject, Int.natAbs_mul, Nat.sqrt_eq] at h

-- Universal check over an inclusive interval.
def test (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec (p 0) (fun i r => r && p (i+1)) n

theorem checked {n : ℕ} {p : ℕ → Bool} (h : test n p) {i : ℕ} (hi : i ≤ n) : p i := by
  induction n with
  | zero => cases hi; exact h
  | succ n ih =>
    change (test n p && p (n+1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl|lt
    · exact h.2
    · exact ih h.1 (Nat.le_of_lt_succ lt)

def ok2 (d e x : ℕ) :=
  let A := diagZ d 1 1 x
  let B := diagZ e 1 1 x
  let R := offZ d e 1 1 x
  !(A * B == R * R) || reject (coeff 2 1 * 336 * A)

def ok3 (d e f g h i a b c x y z : ℕ) :=
  let A := diagZ d (g+h) (a+b) (x+y)
  let B := diagZ e (g+i) (a+c) (x+z)
  let C := diagZ f (h+i) (b+c) (y+z)
  let R := offZ d e g a x
  let S := offZ d f h b y
  let T := offZ e f i c z
  !(A*B*C + 2*R*S*T == A*T*T + B*S*S + C*R*R) || reject (coeff 3 (a+b+c) * (A*B-R*R))

def bound (d g h a b : ℕ) := 2 + 7*d - (g+h+a+b)
-- Determinant affine in the last matching count z. Only test the
-- candidate from exact division (or all candidates if identically zero).
def byDiv (t s : ℤ) (n : ℕ) (p : ℕ → Bool) :=
  if s.natAbs == 0 then !(t.natAbs == 0) || test n p else
  !(t.natAbs % s.natAbs == 0) || decide (n < t.natAbs / s.natAbs) || p (t.natAbs / s.natAbs)

theorem byDiv_ok {t s : ℤ} {n : ℕ} {p : ℕ → Bool} (h : byDiv t s n p)
    {z : ℕ} (hz : z ≤ n) (he : t + s*z = 0) : p z := by
  have ht : t.natAbs = z * s.natAbs := by
    rw [eq_neg_of_add_eq_zero_left he, Int.natAbs_neg, Int.natAbs_mul, mul_comm, Int.natAbs_natCast]
  unfold byDiv at h
  by_cases hs : s.natAbs = 0
  · simp [ht,hs] at h
    exact checked h hz
  · have hm := Nat.mul_div_cancel z (Nat.pos_of_ne_zero hs)
    simpa [ht,hs,hm,not_lt_of_ge hz] using h

def sweep (d e f g h i a b c x y n : ℕ) :=
  let A := diagZ d (g+h) (a+b) (x+y)
  let B := diagZ e (g+i) (a+c) x
  let C := diagZ f (h+i) (b+c) y
  let R := offZ d e g a x
  let S := offZ d f h b y
  let T := offZ e f i c 0
  byDiv (A*B*C + 2*R*S*T - (A*T*T + B*S*S + C*R*R))
    (7*(A*(B+C+2*T)-(R+S)*(R+S))) n (ok3 d e f g h i a b c x y)

theorem sweep_ok {d e f g h i a b c x y z n : ℕ}
    (hs : sweep d e f g h i a b c x y n) (hz : z ≤ n) :
    ok3 d e f g h i a b c x y z := by
  by_cases ht : diagZ d (g+h) (a+b) (x+y) * diagZ e (g+i) (a+c) (x+z) * diagZ f (h+i) (b+c) (y+z) +
      2*offZ d e g a x*offZ d f h b y*offZ e f i c z =
      diagZ d (g+h) (a+b) (x+y)*offZ e f i c z*offZ e f i c z +
      diagZ e (g+i) (a+c) (x+z)*offZ d f h b y*offZ d f h b y +
      diagZ f (h+i) (b+c) (y+z)*offZ d e g a x*offZ d e g a x
  · apply byDiv_ok hs hz
    simp only [diagZ,offZ,Nat.cast_add,Nat.cast_zero] at ht ⊢
    linear_combination ht
  · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (by simpa using ht))

def calc3 (d e f g h i a b c : ℕ) :=
  let D := bound d g h a b
  let E := bound e g i a c
  let F := bound f h i b c
  test D fun x => test (D-x) fun y => sweep d e f g h i a b c x y (min (E-x) (F-y))

def scan (d e f : ℕ) :=
  test 1 fun g => test 1 fun h => test 1 fun i =>
  test 2 fun a => test 2 fun b => test 2 fun c =>
    !(2*(g+h+i)+a+b+c == 6 && a+b+c ≤ 2) || calc3 d e f g h i a b c

set_option maxHeartbeats 4000000
theorem checked3 (d e f g h i a b c x y z : ℕ)
    (hp : 0 < d) (hle : d ≤ e) (hle' : e ≤ f) (ht : d + e + f = 8)
    (hg : g ≤ 1) (hh : h ≤ 1) (hi : i ≤ 1)
    (ha : a+b+c ≤ 2) (hc : 2*(g+h+i)+a+b+c = 6)
    (hx : x+y ≤ bound d g h a b) (hy : x+z ≤ bound e g i a c)
    (hz : y+z ≤ bound f h i b c) : ok3 d e f g h i a b c x y z := by
  have hs : scan d e f := by
    have hd : (d=1 ∧ e=1 ∧ f=6) ∨ (d=1 ∧ e=2 ∧ f=5) ∨ (d=1 ∧ e=3 ∧ f=4) ∨
        (d=2 ∧ e=2 ∧ f=4) ∨ (d=2 ∧ e=3 ∧ f=3) := by omega
    rcases hd with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      decide +kernel
  unfold scan at hs
  have hh := checked (checked (checked (checked (checked (checked hs hg) hh) hi)
    (show a ≤ 2 by omega)) (show b ≤ 2 by omega)) (show c ≤ 2 by omega)
  have hcal : calc3 d e f g h i a b c := by simpa only [beq_iff_eq.mpr hc, decide_eq_true ha, Bool.true_and, Bool.not_true, Bool.false_or] using hh
  unfold calc3 at hcal
  exact sweep_ok (checked (checked hcal (show x ≤ _ by omega)) (show y ≤ _ by omega)) (by omega)

-- Restrict an (n+1)-by-(n+1) matrix to its first n indices.
theorem remove_last {n : ℕ} (M : Matrix (Fin (n+2)) (Fin (n+2)) ℚ) :
    (M.submatrix (Subtype.val : {j // j ≠ Fin.last (n+1)} → _) Subtype.val).det =
      (M.submatrix Fin.castSucc Fin.castSucc).det := by
  let e : Fin (n+1) ≃ {j // j ≠ Fin.last (n+1)} :=
    (Fin.succAboveOrderIso (Fin.last (n+1))).toEquiv.trans
      (Equiv.subtypeEquivRight (fun x => by simp))
  rw [← Matrix.det_submatrix_equiv_self e,Matrix.submatrix_submatrix]
  change (M.submatrix (Fin.last (n+1)).succAbove (Fin.last (n+1)).succAbove).det = _
  rw [Fin.succAbove_last]

theorem diagS {m} (Z : Plan m) (i : Fin m) :
    Z.S i i = (diagZ (Z.d i) (∑ t, Z.g i t) (∑ t, Z.a i t) (∑ t, Z.b i t) : ℚ) / 336 := by
  simp [S,diagZ]; ring

theorem offS {m} (Z : Plan m) (i j : Fin m) (ne : i ≠ j) :
    Z.S i j = (offZ (Z.d i) (Z.d j) (Z.g i j) (Z.a i j) (Z.b i j) : ℚ) / 336 := by
  simp [S,offZ,ne]; ring

theorem symS {m} (Z : Plan m) (i j : Fin m) : Z.S j i = Z.S i j := by
  by_cases h : i = j
  · rw [h]
  rw [offS Z i j h,offS Z j i (Ne.symm h),Z.gs j i,Z.asy j i,Z.bs j i]
  unfold offZ; ring_nf

theorem square (m x : ℕ) (v : ℤ) (t : ℚ)
    (h : IsSquare (6 * (48:ℚ)^((59-m-x)/2) * 7^x * t))
    (e : t * (336 * 336) = (v:ℚ)) : IsSquare ((coeff m x * v : ℤ) : ℚ) := by
  rw [Int.cast_mul, ← e, ← mul_assoc]
  simp only [coeff, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
  exact h.mul (show IsSquare (336 * 336 : ℚ) from ⟨336,rfl⟩)

theorem blocked2 (Z : Plan 2) (A B R : ℤ)
    (ha : Z.S 0 0 = (A:ℚ) / 336) (hb : Z.S 1 1 = (B:ℚ) / 336)
    (hr : Z.S 0 1 = (R:ℚ) / 336)
    (ok : (!(A*B == R*R) || reject (coeff 2 Z.X * 336 * A)) = true) : ¬ Z.Valid := by
  rintro ⟨hd,hs⟩
  rw [Matrix.det_fin_two,ha,hb,hr,symS Z 0 1,hr] at hd
  have he : A*B = R*R := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 112896 * hd
  simp only [he,beq_self_eq_true,Bool.not_true,Bool.false_or] at ok
  have ht := hs (Fin.last 1)
  rw [remove_last,Matrix.det_fin_one] at ht
  change IsSquare (_ * Z.S 0 0) at ht
  rw [ha] at ht
  rw [mul_assoc] at ok
  exact not_square ok (square 2 Z.X _ _ ht (by push_cast; ring))

theorem blocked3 (Z : Plan 3) (A B C R S T : ℤ)
    (ha : Z.S 0 0 = (A:ℚ) / 336) (hb : Z.S 1 1 = (B:ℚ) / 336)
    (hc : Z.S 2 2 = (C:ℚ) / 336) (hr : Z.S 0 1 = (R:ℚ) / 336)
    (hs : Z.S 0 2 = (S:ℚ) / 336) (ht : Z.S 1 2 = (T:ℚ) / 336)
    (ok : (!(A*B*C + 2*R*S*T == A*T*T + B*S*S + C*R*R) ||
      reject (coeff 3 Z.X * (A*B-R*R))) = true) : ¬ Z.Valid := by
  rintro ⟨hd,hq⟩
  rw [Matrix.det_fin_three,symS Z 0 1,symS Z 0 2,symS Z 1 2,ha,hb,hc,hr,hs,ht] at hd
  have he : A*B*C + 2*R*S*T = A*T*T + B*S*S + C*R*R := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 37933056 * hd
  simp only [he,beq_self_eq_true,Bool.not_true,Bool.false_or] at ok
  have hh := hq (Fin.last 2)
  rw [remove_last,Matrix.det_fin_two] at hh
  change IsSquare (_ * (Z.S 0 0 * Z.S 1 1 - Z.S 0 1 * Z.S 1 0)) at hh
  rw [symS Z 0 1,ha,hb,hr] at hh
  exact not_square ok (square 3 Z.X _ _ hh (by push_cast; ring))

end Tiny
open Tiny

-- Two low vertices force one leave edge and one isolated high vertex.
theorem small2 (Z : Plan 2) : ¬ Z.Valid := by
  have hg := Z.gg 0 1
  have hc := Z.count
  have hb := Z.bound
  obtain ⟨k,hk⟩ := Z.rem 0
  have h := Z.tot
  simp only [Fin.sum_univ_two,Z.gd,Z.ad,Z.bd,Z.gs 1 0,Z.asy 1 0] at hc hb hk h
  have ha : Z.a 0 1 = 1 := by omega
  have he : Z.g 0 1 = 1 := by omega
  have hx : Z.X = 1 := by simp [X,Fin.sum_univ_two,Z.ad,Z.asy 1 0,ha]
  have hd := Z.sorted (show (0 : Fin 2) ≤ 1 by decide)
  have hp := Z.pos 0
  have ck : test 4 (fun d => d == 0 || test (7*d) (ok2 d (8-d))) := by decide +kernel
  have ok' := checked ck (show Z.d 0 ≤ 4 by omega)
  rw [beq_eq_false_iff_ne.mpr hp.ne',Bool.false_or] at ok'
  have ok := checked ok' (show Z.b 0 1 ≤ _ by omega)
  rw [show 8 - Z.d 0 = Z.d 1 by omega] at ok
  refine blocked2 Z (diagZ (Z.d 0) 1 1 (Z.b 0 1)) (diagZ (Z.d 1) 1 1 (Z.b 0 1))
    (offZ (Z.d 0) (Z.d 1) 1 1 (Z.b 0 1)) ?_ ?_ ?_ (by rw [hx]; exact ok)
  · simp [diagS,Fin.sum_univ_two,Z.gd,Z.ad,Z.bd,he,ha]
  · simp [diagS,Fin.sum_univ_two,Z.gd,Z.ad,Z.bd,Z.gs 1 0,Z.asy 1 0,Z.bs 1 0,he,ha]
  · rw [offS Z 0 1 (by decide),ha,he]

theorem small3 (Z : Plan 3) : ¬ Z.Valid := by
  have hc := Z.count
  have hb := Z.bound
  obtain ⟨k,hk⟩ := Z.rem 0
  obtain ⟨l,hl⟩ := Z.rem 1
  obtain ⟨m,hm⟩ := Z.rem 2
  have h := Z.tot
  simp only [Fin.sum_univ_three,Z.gd,Z.ad,Z.bd,Z.gs 1 0,Z.asy 1 0,Z.bs 1 0,
    Z.gs 2 0,Z.asy 2 0,Z.bs 2 0,Z.gs 2 1,Z.asy 2 1,Z.bs 2 1] at hc hb hk hl hm h
  have hx : Z.X = Z.a 0 1 + Z.a 0 2 + Z.a 1 2 := by
    simp only [X,Fin.sum_univ_three,Z.ad,Z.asy 1 0,Z.asy 2 0,Z.asy 2 1]
    omega
  have ok := checked3 (Z.d 0) (Z.d 1) (Z.d 2) (Z.g 0 1) (Z.g 0 2) (Z.g 1 2)
    (Z.a 0 1) (Z.a 0 2) (Z.a 1 2) (Z.b 0 1) (Z.b 0 2) (Z.b 1 2) (Z.pos 0)
    (Z.sorted (by decide)) (Z.sorted (by decide)) (by omega) (Z.gg _ _) (Z.gg _ _)
    (Z.gg _ _) (by omega) (by omega) (by unfold Tiny.bound; omega) (by unfold Tiny.bound; omega)
    (by unfold Tiny.bound; omega)
  refine blocked3 Z _ _ _ _ _ _ (diagS Z 0) (diagS Z 1) (diagS Z 2)
    (offS Z 0 1 (by decide)) (offS Z 0 2 (by decide)) (offS Z 1 2 (by decide)) ?_
  simp only [hx,Fin.sum_univ_three,Z.gd,Z.ad,Z.bd,Z.gs 1 0,Z.asy 1 0,Z.bs 1 0,
    Z.gs 2 0,Z.asy 2 0,Z.bs 2 0,Z.gs 2 1,Z.asy 2 1,Z.bs 2 1,add_zero,zero_add]
  exact ok

end P58.Plan
