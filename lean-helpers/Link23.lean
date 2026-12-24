import Grid23

-- Split
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}

def U (C : Code) (x y z : Y) : ℕ :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 - deg C {x,y,z} else 0

lemma rot : U C x y z = U C y z x := by
  unfold U
  rw [show ({x,y,z} : Word) = {y,z,x} by ext; simp;tauto]
  have e : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (y ≠ z ∧ y ≠ x ∧ z ≠ x) := by grind
  simp [e]

lemma Urow (hc : IsCode 23 8 6 C) (e : x ≠ y) :
    (∑ z, U C x y z) + deg C {x,y} * 4 = 21 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have q := deficit hc h3 (A:={x,y}) (h:=2) (by simp [e])
  have eq : (∑ z, U C x y z) = ∑ z ∈ univ \ ({x,y}:Word), (1 - deg C (insert z {x,y})) := by
    rw [sdiff_eq_filter,sum_filter]
    apply sum_congr rfl
    intro z _
    rw [show (insert z {x,y} : Word) = {x,y,z} by ext;simp;tauto]
    unfold U
    simp [e,ne_comm (a:=z)]
  rw [eq]; exact q

lemma cap1 (hc : IsCode 23 8 6 C) (x : Y) : deg C {x} ≤ 21 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  have t := deficit hc h2 (A:={x}) (h:=1) (by simp)
  by_contra! h
  have full (y) (e : x ≠ y) : deg C {x,y} = 5 := by
    have b := single_le_sum (f:=fun y => 5 - deg C {y,x}) (fun _ _ => Nat.zero_le _)
      (show y ∈ univ \ ({x}:Word) by simp [e.symm])
    have u := h2 {x,y} (by simp [e])
    rw [Finset.pair_comm y x] at b
    omega
  obtain ⟨y,e⟩ := exists_ne x
  obtain ⟨z,_,k⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ z, U C x y z) ≠ 0 by
    have u := Urow hc e.symm;rw [full _ e.symm] at u;omega)
  unfold U at k
  split at k
  next p =>
    have hole : Hole C x y z := by
      intro W w i j l
      have : 0 < deg C {x,y,z} := card_pos.mpr ⟨W,mem_filter.mpr ⟨w,by simp [insert_subset_iff,i,j,l]⟩⟩
      omega
    have := low hc p.1 p.2.1 p.2.2 hole (full _ p.1) (full _ p.2.1)
    omega
  contradiction
set_option maxHeartbeats 1500000
lemma flipU : U C x y z = U C x z y := by
  unfold U
  rw [show ({x,y,z} : Word) = {x,z,y} by ext; simp;tauto]
  have e : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (x ≠ z ∧ x ≠ y ∧ z ≠ y) := by grind
  simp [e]
lemma swapU : U C x y z = U C y x z := rot.trans flipU
lemma leU : U C x y z ≤ 1 := by unfold U; split <;> omega
lemma two (hc : IsCode 23 8 6 C) (h : x ≠ y) : deg C {x,y} ≤ 5 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  exact h2 _ (by simp [h])

def V (x : Y) : Word := univ \ {x}
def D (C : Code) (x y : Y) := if x = y then 0 else 5 - deg C {x,y}
def L (C : Code) (x : Y) := univ.filter fun y => 0 < D C x y
def F (C : Code) (x : Y) := univ.filter fun y => x ≠ y ∧ deg C {x,y} = 5
def h (C : Code) (x y : Y) := ∑ z ∈ F C x, U C x y z
def iScore (C : Code) (x : Y) := ∑ y ∈ F C x, h C x y

lemma swapD : D C x y = D C y x := by simp [D,eq_comm (a:=y), Finset.pair_comm y x]
lemma inV : y ∈ V x ↔ x ≠ y := by simp [V,ne_comm]
lemma cardV : (V x).card = 22 := by simp [V,card_sdiff_of_subset]
lemma inF : y ∈ F C x ↔ x ≠ y ∧ deg C {x,y} = 5 := by simp [F]
lemma inL : y ∈ L C x ↔ 0 < D C x y := by simp [L]
lemma neqL (a : y ∈ L C x) : x ≠ y := by
  have t := inL.mp a; intro e; simp [D,e] at t
lemma swapF : y ∈ F C x ↔ x ∈ F C y := by rw [inF,inF,Finset.pair_comm,ne_comm]
lemma swapL : y ∈ L C x ↔ x ∈ L C y := by rw [inL,inL,swapD]
lemma disj : Disjoint (L C x) (F C x) := by
  refine disjoint_left.mpr fun y m n => ?_
  have t := inL.mp m; simp [D,(inF.mp n).2] at t
lemma partition (hc : IsCode 23 8 6 C) : L C x ∪ F C x = V x := by
  ext y; rw [mem_union,inV]
  constructor
  · rintro (a|a); exact neqL a; exact (inF.mp a).1
  · intro a; rw [inL,inF,D,ite_eq_right a]; by_cases t : deg C {x,y} = 5
    · exact .inr ⟨a,t⟩
    left;have := two hc a; omega
lemma sizes (hc : IsCode 23 8 6 C) (x : Y) : (L C x).card + (F C x).card = 22 := by
  rw [← card_union_of_disjoint disj,partition hc,cardV]
lemma both {M : Type} [AddCommMonoid M] (hc : IsCode 23 8 6 C) (x : Y) (f : Y → M) :
    (∑ y ∈ L C x, f y) + (∑ y ∈ F C x, f y) = ∑ y ∈ V x, f y := by
  rw [← sum_union disj,partition hc]
lemma overV {M : Type} [AddCommMonoid M] (x : Y) (f : Y → M) (e : f x = 0) :
    (∑ y ∈ V x, f y) = ∑ y, f y := by
  exact (sum_subset (subset_univ _) (by intro y _ n; rw [inV,not_not] at n; exact n ▸ e))
lemma totalD (hc : IsCode 23 8 6 C) (x : Y) : (∑ y, D C x y) + 5 * deg C {x} = 110 := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  have t := deficit hc h2 (A:={x}) (h:=1) (by simp)
  simp_rw [Finset.pair_comm _ x] at t
  rw [← overV x _ (by simp [D])]
  have e : (∑ y ∈ V x, D C x y) = ∑ y ∈ V x, (5 - deg C {x,y}) :=
    sum_congr rfl (fun y a => ite_eq_right (inV.mp a))
  rw [e,Nat.mul_comm 5]; exact t
lemma LsumD (C : Code) (x : Y) : (∑ y ∈ L C x, D C x y) = ∑ y, D C x y := by
  apply sum_subset (subset_univ _)
  intro y _ n; rw [inL] at n;omega
lemma totalU (hc : IsCode 23 8 6 C) (e : x ≠ y) :
    (∑ z, U C x y z) = 1 + 4 * D C x y := by
  have := Urow hc e; rw [D,ite_eq_right e];omega
lemma splitU (hc : IsCode 23 8 6 C) (e : x ≠ y) :
    (∑ z ∈ L C x, U C x y z) + h C x y = 1 + 4 * D C x y := by
  rw [h,both hc,overV x _ (by simp [U]),totalU hc e]
end Rook

-- Local
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1000000
lemma fullLimit (hc : IsCode 23 8 6 C) (x : Y) : (F C x).card ≤ deg C {x} := by
  have b : ∑ y ∈ L C x, D C x y ≤ ∑ _y ∈ L C x, 5 := by
    apply sum_le_sum
    intro y _; unfold D; split <;> omega
  have t := totalD hc x
  have s := sizes hc x
  rw [sum_const,smul_eq_mul,LsumD] at b
  omega
lemma fullD (m : y ∈ F C x) : D C x y = 0 := by simp [D,(inF.mp m).2]
lemma fullU (hc : IsCode 23 8 6 C) (m : y ∈ F C x) : (∑ z, U C x y z) = 1 := by
  rw [totalU hc (inF.mp m).1,fullD m]
lemma iScore_le (hc : IsCode 23 8 6 C) (x : Y) : iScore C x ≤ (F C x).card := by
  unfold iScore
  suffices (∑ y ∈ F C x, h C x y) ≤ ∑ _y ∈ F C x, 1 by simpa using this
  apply sum_le_sum
  intro y m
  have t := splitU hc (inF.mp m).1
  rw [fullD m] at t
  omega
lemma iScore_pos (hc : IsCode 23 8 6 C) (u : iScore C x ≠ 0) :
    deg C {x} ≤ 18 ∧ (16 ≤ deg C {x} → (F C x).card ≤ 6) := by
  obtain ⟨y,m,r⟩ := exists_ne_zero_of_sum_ne_zero u
  obtain ⟨z,n,p⟩ := exists_ne_zero_of_sum_ne_zero r
  unfold U at p
  split at p
  next d =>
    have hole : Hole C x y z := by
      intro W w i j k
      have : 0 < deg C {x,y,z} := card_pos.mpr ⟨W,mem_filter.mpr ⟨w,by simp [insert_subset_iff,i,j,k]⟩⟩
      omega
    exact low hc d.1 d.2.1 d.2.2 hole (inF.mp m).2 (inF.mp n).2
  contradiction
lemma iScore_lim (hc : IsCode 23 8 6 C) (x : Y) : iScore C x ≤ 3*(20-deg C {x}) := by
  by_cases e : iScore C x = 0
  · omega
  have r := iScore_pos hc e
  have s := iScore_le hc x
  have t := fullLimit hc x
  omega
lemma fullUlow (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (m : y ∈ F C x) :
    ∑ z ∈ L C x, U C x y z = 1 := by
  have t := splitU hc (inF.mp m).1
  rw [fullD m] at t
  have p := single_le_sum (f:=h C x) (fun _ _ => Nat.zero_le _) m
  change h C x y ≤ iScore C x at p
  have := iScore_lim hc x
  omega
lemma h_total (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    ∑ y ∈ L C x, h C x y = (F C x).card := by
  unfold h
  rw [sum_comm]
  suffices (∑ z ∈ F C x, ∑ y ∈ L C x, U C x y z) = ∑ _z ∈ F C x, 1 by simpa using this
  apply sum_congr rfl
  intro z m
  simp_rw [flipU (y:=_) (z:=z)]
  exact fullUlow hc a m
lemma sumLL (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    (∑ y ∈ L C x, ∑ z ∈ L C x, U C x y z) + 2 = 2*(L C x).card := by
  have t := sum_congr (s₁:=L C x) rfl fun y m => splitU hc (neqL m)
  rw [sum_add_distrib,h_total hc a,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,LsumD] at t
  have := totalD hc x
  have := sizes hc x
  omega
end Rook

-- Kernel
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y}
set_option maxHeartbeats 1500000
lemma nullInc (a : deg C {x} = 21) :
    ∃ v : Y → ℚ, (∃ i ∈ V x, v i ≠ 0) ∧
      ∀ W ∈ C, x ∈ W → ∑ j ∈ V x, (if j ∈ W then v j else 0) = 0 := by
  let B := C.filter ({x} ⊆ ·)
  let A : (V x → ℚ) →ₗ[ℚ] (B → ℚ) := {
    toFun := fun v W => ∑ j, (if j.val ∈ W.val then v j else 0)
    map_add' := by
      intro v w; funext W; simp only [Pi.add_apply,← sum_add_distrib];
      apply sum_congr rfl; intro j _; split <;> simp
    map_smul' := by
      intro r v; funext W; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum];
      apply sum_congr rfl; intro j _; split <;> simp }
  have k : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe,Fintype.card_coe,cardV]
    change deg C {x} < 22;omega)
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  let v := fun j => if m : j ∈ V x then u ⟨j,m⟩ else 0
  refine ⟨v,?_,?_⟩
  · by_contra! eq
    apply nu; funext i; simpa [v,i.property] using eq _ i.property
  intro W w m
  let l : B := ⟨W,mem_filter.mpr ⟨w,by simp [m]⟩⟩
  rw [← sum_coe_sort]
  have h := congrFun (LinearMap.mem_ker.mp hu) l
  change (∑ j : V x, (if j.val ∈ W then u j else 0)) = 0 at h
  simpa [v] using h
lemma gramInc {v : Y → ℚ} (t : ∀ W ∈ C, x ∈ W → ∑ j ∈ V x, (if j ∈ W then v j else 0) = 0)
    (y : Y) : ∑ z ∈ V x, (deg C {x,y,z} : ℚ) * v z = 0 := by
  let B := C.filter ({x,y} ⊆ ·)
  have aux : (∑ W ∈ B, ∑ j ∈ V x, (if j ∈ W then v j else 0)) = 0 := by
    apply sum_eq_zero;intro W m
    obtain ⟨w,p⟩ := mem_filter.mp m
    exact t W w (p (by simp))
  rw [sum_comm] at aux
  refine Eq.trans (sum_congr rfl ?_) aux
  intro z _
  have e : B.filter (z ∈ ·) = C.filter ({x,y,z} ⊆ ·) := by
    ext; simp [B,insert_subset_iff]; tauto
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]; rfl

lemma gramEntry (hc : IsCode 23 8 6 C) (p : y ∈ V x) (q : z ∈ V x) :
    (deg C {x,y,z} : ℚ) = 1 + (if z = y then 4 - (D C x y : ℚ) else 0) - U C x y z := by
  have e := inV.mp p
  have f := inV.mp q
  by_cases t : z = y
  · subst z
    have d : deg C {x,y} + D C x y = 5 := by
      rw [D,ite_eq_right e];have := two hc e;omega
    have d' : (deg C {x,y} : ℚ) + D C x y = 5 := by exact_mod_cast d
    simp [U]; linarith
  have h3 : Cap C 3 1 := pack hc (by decide)
  have u := h3 {x,y,z} (by simp [e,f,Ne.symm t])
  have d : deg C {x,y,z} + U C x y z = 1 := by simp [U,e,f,Ne.symm t]; omega
  have d' : (deg C {x,y,z} : ℚ) + U C x y z = 1 := by exact_mod_cast d
  rw [ite_eq_right t];linarith

lemma kernel (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) :
    ∃ v : Y → ℚ, (∃ i ∈ V x, v i ≠ 0) ∧
      ∀ y ∈ V x, (∑ z ∈ V x, (U C x y z : ℚ)*v z) =
        (4-(D C x y : ℚ))*v y + ∑ z ∈ V x, v z := by
  obtain ⟨v,hn,t⟩ := nullInc a
  refine ⟨v,hn,?_⟩
  intro y m
  have aux := gramInc t y
  have e : (∑ z ∈ V x, (deg C {x,y,z} : ℚ) * v z) =
      ∑ z ∈ V x, (v z + (if z = y then (4 - (D C x y : ℚ))*v y else 0) - (U C x y z : ℚ)*v z) := by
    apply sum_congr rfl
    intro z n; rw [gramEntry hc m n]; by_cases b : z = y
    · subst z; simp; ring
    simp [b]; ring
  rw [e,sum_sub_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left m] at aux
  linarith
end Rook

-- Reduce
open CWBounds Finset Function SmallLeave
namespace Rook
variable {C : Code} {x y z : Y} {v : Y → ℚ}
set_option maxHeartbeats 1500000

def Ker (C : Code) (x : Y) (v : Y → ℚ) := ∀ y ∈ V x,
    (∑ z ∈ V x, (U C x y z : ℚ)*v z) = (4-(D C x y : ℚ))*v y + ∑ z ∈ V x, v z

lemma fullEq (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v)
    (m : y ∈ F C x) : (∑ z ∈ L C x, (U C x y z : ℚ)*v z) = 4*v y + ∑ z ∈ V x, v z := by
  have aux := kv y (inV.mpr (inF.mp m).1)
  rw [← both hc,fullD m,Nat.cast_zero,sub_zero] at aux
  have hz : (∑ z ∈ F C x, (U C x y z : ℚ)*v z) = 0 := by
    apply sum_eq_zero
    intro z n
    have t := splitU hc (inF.mp m).1
    rw [fullD m,fullUlow hc a m] at t
    have u := single_le_sum (f:=U C x y) (fun _ _ => Nat.zero_le _) n
    unfold h at t
    rw [show U C x y z = 0 by omega,Nat.cast_zero,zero_mul]
  rw [hz,add_zero] at aux
  exact aux
lemma totalEq (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v) :
    (∑ z ∈ L C x, (4 + (h C x z : ℚ))*v z) = (26-(L C x).card : ℚ)*(∑ z ∈ V x, v z) := by
  have t := sum_congr (s₁:=F C x) rfl fun y m => fullEq hc a kv m
  rw [sum_comm,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at t
  have e : (∑ z ∈ L C x, (4 + (h C x z : ℚ))*v z) = 4*(∑ z ∈ L C x, v z) +
      ∑ z ∈ L C x, ∑ y ∈ F C x, (U C x y z : ℚ)*v z := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro z _
    simp_rw [← sum_mul,flipU (z:=z)]
    simp [h,add_mul]
  have s : ((L C x).card : ℚ) + (F C x).card = 22 := by exact_mod_cast sizes hc x
  rw [e,t]
  linear_combination 4*(both hc x v) + (∑ z ∈ V x, v z)*s

lemma fullVal (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v)
    (m : y ∈ L C x) (n : z ∈ F C x) (u : U C x y z ≠ 0) :
    v y = 4*v z + ∑ j ∈ V x, v j := by
  rw [flipU] at u
  have t := fullEq hc a kv n
  rw [sum_eq_single_of_mem y m] at t
  · have := leU (C:=C) (x:=x) (y:=z) (z:=y)
    rw [show U C x z y = 1 by omega,Nat.cast_one,one_mul] at t; exact t
  intro j p e
  have r := add_sum_erase _ (U C x z) m
  rw [fullUlow hc a n] at r
  have b := single_le_sum (f:=U C x z) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨e,p⟩)
  rw [show U C x z j = 0 by omega,Nat.cast_zero,zero_mul]
lemma lowEq (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v)
    (m : y ∈ L C x) : (16-4*(D C x y : ℚ)-h C x y)*v y -
      4*(∑ z ∈ L C x, (U C x y z : ℚ)*v z) + (4+(h C x y : ℚ))*(∑ z ∈ V x, v z) = 0 := by
  have e : 4*(∑ z ∈ F C x, (U C x y z : ℚ)*v z) =
      (h C x y : ℚ)*(v y - ∑ j ∈ V x, v j) := by
    rw [mul_sum,h,Nat.cast_sum,sum_mul]
    apply sum_congr rfl; intro z n
    by_cases u : U C x y z = 0
    · simp [u]
    rw [fullVal hc a kv m n u]; ring
  have t := kv y (inV.mpr (neqL m))
  rw [← both hc] at t
  linear_combination e - 4*t
lemma lowNZ (hc : IsCode 23 8 6 C) (a : deg C {x} = 21) (kv : Ker C x v)
    (hn : ∃ i ∈ V x, v i ≠ 0) : ∃ i ∈ L C x, v i ≠ 0 := by
  by_contra! hz
  have t := totalEq hc a kv
  rw [sum_eq_zero (fun i m => by rw [hz i m,mul_zero])] at t
  have pos : 0 < 26-((L C x).card : ℚ) := by
    have s := sizes hc x
    have : (L C x).card < 26 := by omega
    exact sub_pos.mpr (by exact_mod_cast this)
  have r := (mul_eq_zero.mp t.symm).resolve_left pos.ne'
  obtain ⟨i,m,u⟩ := hn
  rw [← partition hc] at m
  rcases mem_union.mp m with m|m
  · exact u (hz i m)
  have b := fullEq hc a kv m
  rw [sum_eq_zero (fun j p => by rw [hz j p,mul_zero]),r] at b
  apply u;linarith
end Rook
