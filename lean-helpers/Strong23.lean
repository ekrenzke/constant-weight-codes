import Bound23
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y} {v : Y → ℚ} {k : ℕ}
set_option maxHeartbeats 5000000
def niceS (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) :=
 k ≤ 4 ∧ ∀ i, H d G i + 1 ≥ 4*d i ∧ (2 ≤ d i → H d G i ≥ 4*d i) ∧ (2 ≤ d i → H d G i ≥ 8) ∧ (k = 4 → 2 ≤ d i → H d G i ≥ 9)

def testS (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) : Prop :=
 (∑ i, d i) = 5 → (∑ i, ∑ j, G i j) + 2 = 2*k → piv k (N d G) = true ∨ niceS d G
instance (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) : Decidable (testS d G) := by unfold testS niceS; infer_instance
lemma check3S : ∀ (b0 b1 b2 : Fin 3) (a01 a02 a12 : Fin 2), testS (k:=3)
  ![b0.val + 1, b1.val + 1, b2.val + 1]
  ![![0, a01.val, a02.val],
    ![a01.val, 0, a12.val],
    ![a02.val, a12.val, 0]] := by decide +kernel
lemma classifyS {k : ℕ} (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ)
    (hd : (∑ i, d i) = 5) (hp : ∀ i, 1 ≤ d i)
    (hg : (∑ i, ∑ j, G i j) + 2 = 2*k) (hb : ∀ i j, G i j ≤ 1)
    (hs : ∀ i j, G i j = G j i) (hz : ∀ i, G i i = 0)
    (v : Fin k → ℚ) (hn : ∃ i, v i ≠ 0) (hv : ∀ i, (∑ j, (N d G i j : ℚ)*v j) = 0) : niceS d G := by
  by_cases hk : k ≤ 3
  swap
  · have hh := Rook.classify d G hd hp hg hb hs hz v hn hv
    refine ⟨hh.1, fun i => ?_⟩
    have := hh.2 i
    have q := sum_le_sum (s:=univ.erase i) (fun j _ => hp j)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id,mul_one] at q
    have z := add_sum_erase univ d (mem_univ i)
    have lk := hh.1
    have tt := this.2.2 (by omega)
    omega
  have hk5 : k ≤ 5 := by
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
  suffices testS d G by
    rcases this hd hg with he|he
    · obtain ⟨i,u⟩ := hn; exact (u (nonsing _ he v hv i)).elim
    exact he
  let b : Fin k → Fin (6-k) := fun i => ⟨d i-1, bd i⟩
  let a : Fin k → Fin k → Fin 2 := fun i j => ⟨G i j, Nat.lt_succ_of_le (hb i j)⟩
  have u (i) : (b i).val+1=d i := Nat.sub_add_cancel (hp i)
  have l (i j) : (a i j).val = G i j := rfl
  have : k = 3 := by omega
  subst k
  · have chk := check3S (b 0) (b 1) (b 2) (a 0 1) (a 0 2) (a 1 2)
    simp only [u,l] at chk
    convert chk using 1
    · funext i; fin_cases i <;> rfl
    · funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _
lemma satStrong (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    (L C x).card ≤ 4 ∧ ∀ y ∈ L C x, h C x y + 1 ≥ 4*D C x y ∧
      (2 ≤ D C x y → h C x y ≥ 4*D C x y) ∧ (2 ≤ D C x y → h C x y ≥ 8) ∧ ((L C x).card = 4 → 2 ≤ D C x y → h C x y ≥ 9) := by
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
  have t : niceS d G := by
    refine classifyS d G ?_ ?_ ?_ ?_ ?_ ?_ w ?_ ?_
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

