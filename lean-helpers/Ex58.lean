import Small58
open Finset Matrix
namespace P58.Plan
open Tiny
namespace Ex

-- Quotient by the constant eigenvalue of 48S on the first four rows.
def poly (a b c d e f : ℕ) :=
  let v := a*(b+c+d+e+f)+b*(c+d+e+f)+c*(d+e+f)+d*(e+f)+e*f
  let t := a*f*(b+c+d+e)+b*e*(a+c+d+f)+c*d*(a+b+e+f)+a*b*c+a*d*e+b*d*f+c*e*f
  288^3 + 2*(a+b+c+d+e+f)*288^2 + (3*v+a*f+b*e+c*d)*288 + 4*t

def sweep := test 6 fun a => test (6-a) fun b => test (6-(a+b)) fun c =>
  !( (a+b+c)%2 == 0 ) || test (min (6-a) (6-b)) fun d =>
    test (min (6-(a+d)) (6-c)) fun e => !( (a+d+e)%2 == 0 ) ||
    test (min (6-(b+d)) (6-(c+e))) fun f =>
      !( (b+d+f)%2 == 0 && (c+e+f)%2 == 0 ) || reject (poly a b c d e f)

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

theorem impossible {a b c d e f i j k l : ℕ}
    (hi : a+b+c+2*i = 6) (hj : a+d+e+2*j = 6) (hk : b+d+f+2*k = 6)
    (hl : c+e+f+2*l = 6) : reject (poly a b c d e f) := by
  have h : sweep := by decide +kernel
  unfold sweep at h
  have t := checked (checked (checked h (i:=a) (by omega)) (i:=b) (by omega)) (i:=c) (by omega)
  simp only [show (a+b+c)%2 = 0 by omega,beq_self_eq_true,Bool.not_true,Bool.false_or] at t
  have u := checked (checked t (i:=d) (by omega)) (i:=e) (by omega)
  simp only [show (a+d+e)%2 = 0 by omega,beq_self_eq_true,Bool.not_true,Bool.false_or] at u
  have v := checked u (i:=f) (by omega)
  simpa only [show (b+d+f)%2 = 0 by omega,show (c+e+f)%2 = 0 by omega,
    beq_self_eq_true,Bool.true_and,Bool.not_true,Bool.false_or] using v

theorem formula (a b c d e f : ℕ) (M : Matrix (Fin 4) (Fin 4) ℚ)
    (h00 : M 0 0 = (248 + (a:ℚ) + (b:ℚ) + (c:ℚ)) / 48)
    (h01 : M 0 1 = (-40 - (a:ℚ)) / 48)
    (h02 : M 0 2 = (-40 - (b:ℚ)) / 48)
    (h03 : M 0 3 = (-40 - (c:ℚ)) / 48)
    (h10 : M 1 0 = (-40 - (a:ℚ)) / 48)
    (h11 : M 1 1 = (248 + (a:ℚ) + (d:ℚ) + (e:ℚ)) / 48)
    (h12 : M 1 2 = (-40 - (d:ℚ)) / 48)
    (h13 : M 1 3 = (-40 - (e:ℚ)) / 48)
    (h20 : M 2 0 = (-40 - (b:ℚ)) / 48)
    (h21 : M 2 1 = (-40 - (d:ℚ)) / 48)
    (h22 : M 2 2 = (248 + (b:ℚ) + (d:ℚ) + (f:ℚ)) / 48)
    (h23 : M 2 3 = (-40 - (f:ℚ)) / 48)
    (h30 : M 3 0 = (-40 - (c:ℚ)) / 48)
    (h31 : M 3 1 = (-40 - (e:ℚ)) / 48)
    (h32 : M 3 2 = (-40 - (f:ℚ)) / 48)
    (h33 : M 3 3 = (248 + (c:ℚ) + (e:ℚ) + (f:ℚ)) / 48)
    : M.det = 128 * (poly a b c d e f : ℚ) / 48^4 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  erw [h00]
  erw [h01]
  erw [h02]
  erw [h03]
  erw [h10]
  erw [h11]
  erw [h12]
  erw [h13]
  erw [h20]
  erw [h21]
  erw [h22]
  erw [h23]
  erw [h30]
  erw [h31]
  erw [h32]
  erw [h33]
  norm_num [poly]
  ring

end Ex
open Ex

set_option maxHeartbeats 8000000
theorem except5 (Z : Plan 5) (hd : Z.d = ![1,1,1,1,4]) (ha : ∀ i j, Z.a i j = 0)
    (hg : ∀ i j, Z.g i j = if i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 then 1 else 0)
    (hb : ∀ i, Z.b i 4 = 0) : ¬ Z.Valid := by
  rintro ⟨_,hs⟩
  have ht := hs (Fin.last 4)
  rw [remove_last,show Z.X = 0 by simp [X,ha]] at ht

  obtain ⟨i,hi⟩ := Z.rem 0
  obtain ⟨j,hj⟩ := Z.rem 1
  obtain ⟨k,hk⟩ := Z.rem 2
  obtain ⟨l,hl⟩ := Z.rem 3
  norm_num [Fin.sum_univ_five,hg,ha,hb,hd,Z.bd,Z.bs 1 0,Z.bs 2 0,Z.bs 3 0,Z.bs 2 1,Z.bs 3 1,Z.bs 3 2] at hi hj hk hl
  have hn : reject (poly (Z.b 0 1) (Z.b 0 2) (Z.b 0 3) (Z.b 1 2) (Z.b 1 3) (Z.b 2 3)) :=
    impossible (i:=i) (j:=j) (k:=k) (l:=l) (by omega) (by omega) (by omega) (by omega)
  have hm := formula (Z.b 0 1) (Z.b 0 2) (Z.b 0 3) (Z.b 1 2) (Z.b 1 3) (Z.b 2 3) (Z.S.submatrix Fin.castSucc Fin.castSucc)
    (show Z.S 0 0 = (248 + (Z.b 0 1:ℚ) + (Z.b 0 2:ℚ) + (Z.b 0 3:ℚ)) / 48 by
      simp only [S,Fin.sum_univ_five]; norm_num [hg,ha,hb,hd,Z.bd] <;> ring)
    (show Z.S 0 1 = (-40 - (Z.b 0 1:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 0 2 = (-40 - (Z.b 0 2:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 0 3 = (-40 - (Z.b 0 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 1 0 = (-40 - (Z.b 0 1:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 1 0] <;> ring)
    (show Z.S 1 1 = (248 + (Z.b 0 1:ℚ) + (Z.b 1 2:ℚ) + (Z.b 1 3:ℚ)) / 48 by
      simp only [S,Fin.sum_univ_five]; norm_num [hg,ha,hb,hd,Z.bd,Z.bs 1 0] <;> ring)
    (show Z.S 1 2 = (-40 - (Z.b 1 2:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 1 3 = (-40 - (Z.b 1 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 2 0 = (-40 - (Z.b 0 2:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 2 0] <;> ring)
    (show Z.S 2 1 = (-40 - (Z.b 1 2:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 2 1] <;> ring)
    (show Z.S 2 2 = (248 + (Z.b 0 2:ℚ) + (Z.b 1 2:ℚ) + (Z.b 2 3:ℚ)) / 48 by
      simp only [S,Fin.sum_univ_five]; norm_num [hg,ha,hb,hd,Z.bd,Z.bs 2 0,Z.bs 2 1] <;> ring)
    (show Z.S 2 3 = (-40 - (Z.b 2 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd] <;> ring)
    (show Z.S 3 0 = (-40 - (Z.b 0 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 3 0] <;> ring)
    (show Z.S 3 1 = (-40 - (Z.b 1 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 3 1] <;> ring)
    (show Z.S 3 2 = (-40 - (Z.b 2 3:ℚ)) / 48 by
      norm_num [S,hg,ha,hd,Z.bs 3 2] <;> ring)
    (show Z.S 3 3 = (248 + (Z.b 0 3:ℚ) + (Z.b 1 3:ℚ) + (Z.b 2 3:ℚ)) / 48 by
      simp only [S,Fin.sum_univ_five]; norm_num [hg,ha,hb,hd,Z.bd,Z.bs 3 0,Z.bs 3 1,Z.bs 3 2] <;> ring)
  rw [hm] at ht
  apply not_square hn
  have hu := ht.div (show IsSquare ((192 * 48^11 : ℚ) * (192 * 48^11)) from ⟨_,rfl⟩)
  norm_num at hu
  rw [Int.cast_natCast]
  convert hu using 1
  ring

end P58.Plan
