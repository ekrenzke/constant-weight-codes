import FourScan
open Matrix Finset
namespace P58.Four
set_option maxHeartbeats 5000000

def cubic (p q r g h i : ℚ) := p*q*r - (p*g*g + q*h*h + r*i*i + 2*g*h*i)
def adj (p q r g h i x y z : ℚ) :=
  x*x*(q*r-g*g) + y*y*(p*r-h*h) + z*z*(p*q-i*i) +
  2*x*y*(r*i+g*h) + 2*x*z*(q*h+i*g) + 2*y*z*(p*g+i*h)

theorem expand4 (M : Matrix (Fin 4) (Fin 4) ℚ) : M.det =
  M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
  M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
  M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
  M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three, Fin.succAbove]
  ring

open Plan.Tiny

theorem transform (Z : Plan 4) (x y z t : ℚ)
    (hx : 336 * (∑ j, Z.S 0 j) = x) (hy : 336 * (∑ j, Z.S 1 j) = y)
    (hz : 336 * (∑ j, Z.S 2 j) = z) (ht : 336 * (∑ i, ∑ j, Z.S i j) = t)
    (hd : Z.S.det = 0) :
    cubic (336*t*Z.S 0 0-x*x) (336*t*Z.S 1 1-y*y) (336*t*Z.S 2 2-z*z)
      (y*z-336*t*Z.S 1 2) (x*z-336*t*Z.S 0 2) (x*y-336*t*Z.S 0 1) = 0 := by
  simp only [Fin.sum_univ_four, symS Z 0 1, symS Z 0 2, symS Z 0 3, symS Z 1 2,
    symS Z 1 3, symS Z 2 3, expand4] at hx hy hz ht hd
  have ha : Z.S 0 3 = x/336-Z.S 0 0-Z.S 0 1-Z.S 0 2 := by linarith only [hx]
  have hb : Z.S 1 3 = y/336-Z.S 0 1-Z.S 1 1-Z.S 1 2 := by linarith only [hy]
  have hc : Z.S 2 3 = z/336-Z.S 0 2-Z.S 1 2-Z.S 2 2 := by linarith only [hz]
  have he : Z.S 3 3 = (t-2*(x+y+z))/336 + Z.S 0 0 + Z.S 1 1 + Z.S 2 2 +
      2*(Z.S 0 1+Z.S 0 2+Z.S 1 2) := by linarith only [hx,hy,hz,ht]
  rw [ha,hb,hc,he] at hd
  unfold cubic
  linear_combination 336^4*t^2*hd

theorem factorSquare (X : ℕ) (f t v : ℚ) (hx : X=1 ∨ X=3) (hf : f = if X=1 then 6 else 2)
    (hs : IsSquare (6 * (48:ℚ)^((59-4-X)/2) * 7^X * v)) :
    IsSquare (f*t*((336*t)^3*v)) := by
  rcases hx with rfl|rfl
  · have h := hs.mul (show IsSquare ((t^2*7/48^12)^2) from ⟨_,sq _⟩)
    convert h using 1; rw [hf]; norm_num; ring
  · have h := hs.mul (show IsSquare ((t^2/(12*48^11))^2) from ⟨_,sq _⟩)
    convert h using 1; rw [hf]; norm_num; ring

theorem minorSquare (Z : Plan 4) (x y z t f : ℚ) (hx : Z.X=1 ∨ Z.X=3)
    (hf : f = if Z.X=1 then 6 else 2) (hv : Z.Valid)
    (hd : cubic (336*t*Z.S 0 0-x*x) (336*t*Z.S 1 1-y*y) (336*t*Z.S 2 2-z*z)
      (y*z-336*t*Z.S 1 2) (x*z-336*t*Z.S 0 2) (x*y-336*t*Z.S 0 1) = 0) :
    IsSquare (f*t*adj (336*t*Z.S 0 0-x*x) (336*t*Z.S 1 1-y*y) (336*t*Z.S 2 2-z*z)
      (y*z-336*t*Z.S 1 2) (x*z-336*t*Z.S 0 2) (x*y-336*t*Z.S 0 1) x y z) := by
  have hs := hv.2 (Fin.last 3)
  rw [remove_last,det_fin_three] at hs
  have h := factorSquare _ _ t _ hx hf hs
  convert h using 1
  congr 1
  simp only [submatrix_apply, show (0 : Fin 3).castSucc = 0 by rfl,
    show (1 : Fin 3).castSucc = 1 by rfl, show (2 : Fin 3).castSucc = 2 by rfl,
    symS Z 0 1,symS Z 0 2,symS Z 1 2]
  unfold cubic at hd
  unfold adj
  linear_combination -hd

variable (Z : Plan 4) (W : Raw) (B : Edges)

theorem blocked (hp : W.d > 0) (hq : W.e > 0) (hr : W.f > 0) (ho : outer W)
    (ha : ∃ k, B.x + 2*k = W.a) (hb : ∃ k, B.y + 2*k = W.b) (hc : ∃ k, B.z + 2*k = W.c)
    (hX : Z.X=1 ∨ Z.X=3) (hf : (W.factor:ℚ) = if Z.X=1 then 6 else 2)
    (hx : 336 * (∑ j, Z.S 0 j) = W.x) (hy : 336 * (∑ j, Z.S 1 j) = W.y)
    (hz : 336 * (∑ j, Z.S 2 j) = W.z) (ht : 336 * (∑ i, ∑ j, Z.S i j) = W.t)
    (hP : 336*W.t*Z.S 0 0-(W.x:ℚ)*W.x = P W B)
    (hQ : 336*W.t*Z.S 1 1-(W.y:ℚ)*W.y = Q W B)
    (hR : 336*W.t*Z.S 2 2-(W.z:ℚ)*W.z = R W B)
    (hU : (W.y:ℚ)*W.z-336*W.t*Z.S 1 2 = U W B)
    (hV : (W.x:ℚ)*W.z-336*W.t*Z.S 0 2 = V W B)
    (hY : (W.x:ℚ)*W.y-336*W.t*Z.S 0 1 = Y W B) : ¬ Z.Valid := by
  intro hv
  have hd := transform Z _ _ _ _ hx hy hz ht hv.1
  have hs := minorSquare Z _ _ _ _ _ hX hf hv hd
  rw [hP,hQ,hR,hU,hV,hY] at hd hs
  have he : P W B * Q W B * R W B = small (P W B) (Q W B) (R W B) (U W B) (V W B) (Y W B) := by
    unfold cubic at hd
    unfold small
    exact_mod_cast sub_eq_zero.mp hd
  obtain ⟨hi,hg,hh,hn⟩ := testOK (scanned W B ho hp hq hr ha hb hc he) he
  apply hn
  rw [Nat.cast_mul,Nat.cast_mul]
  unfold minor
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hi,Nat.cast_sub hg,Nat.cast_sub hh,Nat.cast_ofNat]
  exact hs
