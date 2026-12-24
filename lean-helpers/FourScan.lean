import FourResults
import Small58
namespace P58.Four
set_option maxHeartbeats 5000000

theorem ran {n : ℕ} {f : ℕ → Bool} (h : run n f) (k : ℕ) (hk : k ≤ n) : f k := by
  induction n with
  | zero => cases hk; exact h
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    rcases hk.eq_or_lt with rfl|lt
    · exact h.1
    · exact ih h.2 (Nat.le_of_lt_succ lt)

theorem passed {d e f j : ℕ} (G A : Edges) (hd : 0 < d) (he : d ≤ e) (hf : e ≤ f)
    (hj : f ≤ j) (ht : d+e+f+j = 8) (hg : G.u ≤ 1 ∧ G.v ≤ 1 ∧ G.w ≤ 1 ∧ G.l ≤ 1 ∧ G.m ≤ 1 ∧ G.n ≤ 1)
    (ha : A.sum ≤ 4) (hc : 2*G.sum+A.sum = 9) : trial d e f G A := by
  have H : solve d e f := by
    have : (d=1 ∧ e=1 ∧ f=1) ∨ (d=1 ∧ e=1 ∧ f=2) ∨ (d=1 ∧ e=1 ∧ f=3) ∨
        (d=1 ∧ e=2 ∧ f=2) ∨ (d=2 ∧ e=2 ∧ f=2) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact solves111
    · exact solves112
    · exact solves113
    · exact solves122
    · exact solves222
  obtain ⟨hu,hv,hw,hl,hm,hn⟩ := hg
  unfold solve at H
  have hs := ran (ran (ran H _ hu) _ hv) _ hw
  unfold segment at hs
  have HH : (G.sum != 4 || ass d e f G 1) && (G.sum != 3 || ass d e f G 3) :=
    ran (ran (ran hs _ hl) _ hm) _ hn
  have hh : ass d e f G A.sum := by
    rcases (show (G.sum=4 ∧ A.sum=1) ∨ (G.sum=3 ∧ A.sum=3) by omega) with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h']; simpa [h] using (Bool.and_eq_true _ _ |>.mp HH).1
    · rw [h']; simpa [h] using (Bool.and_eq_true _ _ |>.mp HH).2
  unfold ass Edges.sum at hh
  have h1 := ran hh A.u (by omega)
  have h2 := ran h1 A.v (by omega)
  have h3 := ran h2 A.w (by omega)
  have h4 := ran h3 A.l (by omega)
  have h5 := ran h4 A.m (by omega)
  rw [show A.u+A.v+A.w+A.l+A.m+A.n-A.u-A.v-A.w-A.l-A.m = A.n by omega] at h5
  exact h5

def D (p q r g h i : ℤ) := p*q*r - (p*g*g + q*h*h + r*i*i + 2*g*h*i)

theorem inc (p q r g h i s : ℤ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hs : 0 ≤ s) (hd : 0 < D p q r g h i) :
    0 < D (p+s) q r g h i ∧ 0 < D (p+s) (q+s) r g h (i+s) := by
  unfold D at hd ⊢
  have pq : 0 < p*q-i*i := pos_of_mul_pos_left (b := r) (by
    linarith only [hd, show 0 ≤ p*g*g + q*h*h + 2*g*h*i by positivity]) hr.le
  have qr : 0 < q*r-g*g := pos_of_mul_pos_left (b := p) (by
    linarith only [hd, show 0 ≤ r*i*i + q*h*h + 2*g*h*i by positivity]) hp.le
  have t : 0 < p+q-2*i := pos_of_mul_pos_left (b := p) (by
    linarith only [pq, sq_nonneg (p-i)]) hp.le
  have z : 0 < r*(p+q-2*i)-(g+h)^2 := pos_of_mul_pos_left (b := p*q-i*i) (by
    linarith only [mul_pos hd t, sq_nonneg ((p-i)*g-(q-i)*h)]) pq.le
  constructor
  · linarith only [hd, mul_nonneg hs qr.le]
  · linarith only [hd, mul_nonneg hs z.le]

theorem cycle {p q r g h i : ℤ} (hd : 0 < D p q r g h i) : 0 < D q r p h i g := by
  unfold D at *; linear_combination hd

theorem grow {p q r g h i : ℕ} (a b c u v w : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hd : p*q*r > small p q r g h i) :
    0 < D (p+w+v+a) (q+w+u+b) (r+u+v+c) (g+u) (h+v) (i+w) := by
  have A : 0 < D p q r g h i := by
    unfold D; apply sub_pos.mpr; unfold small at hd; exact_mod_cast hd
  have B := (inc _ _ _ _ _ _ w (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) A).2
  have C := (inc _ _ _ _ _ _ u (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle B)).2
  have E := (inc _ _ _ _ _ _ v (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle C)).2
  have F := (inc _ _ _ _ _ _ a (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle E)).1
  have J := (inc _ _ _ _ _ _ b (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle F)).1
  have K := (inc _ _ _ _ _ _ c (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (cycle J)).1
  exact cycle K

theorem testOK {W : Raw} {p q r g h i : ℕ} (ho : test W p q r g h i)
    (hd : p*q*r = small p q r g h i) :
    i*i ≤ p*q ∧ g*g ≤ q*r ∧ h*h ≤ p*r ∧ ¬ IsSquare ((W.factor*W.t*minor W p q r g h i : ℕ) : ℚ) := by
  simp [test,hd,and_assoc] at ho
  refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
  intro H
  have H' : IsSquare (((W.factor*W.t*minor W p q r g h i : ℕ) : ℤ) : ℚ) := by simpa using H
  obtain ⟨k,hk⟩ := Rat.isSquare_intCast_iff.mp H'
  have he := congrArg Int.natAbs hk
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at he
  have hn := ho.2.2.2
  unfold nonsq at hn
  rw [he] at hn
  have hb := ran hn (k.natAbs%101) (by omega)
  simp [Nat.mul_mod] at hb

variable (W : Raw) (B : Edges)
def P := W.d+7*W.t*(B.v+B.w)+7*W.t*B.l
def Q := W.e+7*W.t*(B.u+B.w)+7*W.t*B.m
def R := W.f+7*W.t*(B.u+B.v)+7*W.t*B.n
def U := W.g+7*W.t*B.u
def V := W.h+7*W.t*B.v
def Y := W.i+7*W.t*B.w

theorem scanned (ho : outer W) (hp : W.d > 0) (hq : W.e > 0) (hr : W.f > 0)
    (ha : ∃ k, B.x + 2*k = W.a) (hb : ∃ k, B.y + 2*k = W.b) (hc : ∃ k, B.z + 2*k = W.c)
    (hd : P W B * Q W B * R W B = small (P W B) (Q W B) (R W B) (U W B) (V W B) (Y W B)) :
    test W (P W B) (Q W B) (R W B) (U W B) (V W B) (Y W B) := by
  unfold outer at ho
  rw [Bool.or_eq_true] at ho
  rcases ho with ht|ht
  · simp at ht
    have hh := grow (7*W.t*B.l) (7*W.t*B.m) (7*W.t*B.n) (7*W.t*B.u) (7*W.t*B.v) (7*W.t*B.w) hp hq hr ht.2
    have hn : D (P W B) (Q W B) (R W B) (U W B) (V W B) (Y W B) = 0 := by
      unfold D; apply sub_eq_zero.mpr; unfold small at hd; exact_mod_cast hd
    simp only [P,Q,R,U,V,Y,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,D] at hn hh
    exfalso; apply (ne_of_gt hh); linear_combination hn
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  unfold Edges.x at ha
  unfold Edges.y at hb
  unfold Edges.z at hc
  have h1 := ran ht B.w (by omega)
  have h2 := ran h1 B.v (by omega)
  have h3 := ran h2 B.u (by omega)
  unfold inner at h3
  have h4 := ran h3 a (by omega)
  dsimp only at h4
  have h5 := ran h4 b (by omega)
  rw [show W.a-B.w-B.v-2*a = B.l by omega, show W.b-B.w-B.u-2*b = B.m by omega, Bool.or_eq_true] at h5
  rcases h5 with h5|h5
  · have eq : (P W B * (U W B) * (U W B) + Q W B * (V W B) * (V W B) + 2*U W B*V W B*Y W B) =
        (P W B*Q W B-Y W B*Y W B)*R W B := by
      rw [Nat.sub_mul]; unfold small at hd
      rw [hd, show Y W B * Y W B * R W B = R W B * Y W B * Y W B by ring]; omega
    exfalso
    unfold P Q U V Y at eq
    simp [eq] at h5
  have h6 := ran h5 c (by omega)
  rw [show W.c-B.v-B.u-2*c = B.n by omega] at h6
  exact h6
