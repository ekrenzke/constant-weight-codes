import Base29
namespace P29
namespace Cube
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

-- Column for a ternary digit's equality to d in a length 3^n truth table.
def dig (i d : ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => let x := dig i d n
         let lane := fun t => if i = n then (if d = t then 2^(3^n)-1 else 0) else x
         lane 0 + 2^(3^n) * (lane 1 + 2^(3^n) * lane 2)

def digit (i d : ℕ) := dig i d 8

def cond (i j k : ℕ) :=
  (digit i 0 &&& ((digit j 0 &&& digit k 0) ||| (digit j 1 &&& digit k 2) ||| (digit j 2 &&& digit k 1))) |||
  (digit i 1 &&& ((digit j 0 &&& digit k 2) ||| (digit j 1 &&& digit k 1) ||| (digit j 2 &&& digit k 0))) |||
  (digit i 2 &&& ((digit j 0 &&& digit k 1) ||| (digit j 1 &&& digit k 0) ||| (digit j 2 &&& digit k 2)))

def row (i j k : ℕ) := 2^i ||| 2^j ||| 2^k

def triples := (List.range 8).flatMap fun i => (List.range i).flatMap fun j =>
  (List.range j).map fun k => (row i j k, cond i j k)

def opts (i p : ℕ) := triples.filter fun z => !(z.1.testBit i) && (z.1 >>> i == p)

-- Rows (in increasing order) already chosen for indices i+1,...,7.
def column (i : ℕ) : List ℕ → ℕ
| [] => 0
| x :: xs => (if x.testBit i then 1 else 0) + 2 * column i xs

def small (m : ℕ) := (List.range 8).any fun i => (m &&& digit i 0) == 1

def test : ℕ → List ℕ → ℕ → Bool
| 0, _, m => small m
| n+1, xs, m => (opts n (2 * column n xs)).all fun z => test n (z.1 :: xs) (m &&& z.2)

theorem checked : test 7 [row 2 1 0] (digit 7 0 &&& cond 2 1 0) = true := by decide +kernel

def atN (v : F → K) (n : ℕ) := v ⟨n % 8, Nat.mod_lt _ (by decide)⟩
@[simp] theorem at_val (v : F → K) (i : F) : atN v i.val = v i := by simp [atN,Nat.mod_eq_of_lt i.isLt]

def encode (v : F → K) : ℕ → ℕ
| 0 => 0
| n+1 => 3^n * (atN v n).val + encode v n

theorem enc_lt (v : F → K) (n : ℕ) : encode v n < 3^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,pow_succ]
    have hv : (atN v n).val < 3 := ZMod.val_lt _
    exact lt_of_lt_of_le (Nat.add_lt_add_left ih _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv)

theorem packed_lt (x y z m : ℕ) (hx : x < 2^m) (hy : y < 2^m) (hz : z < 2^m) :
    x + 2^m*(y+2^m*z) < 2^(m*3) := by
  rw [show m * 3 = m + (m + m) by omega, pow_add,pow_add]
  have t : y+2^m*z < 2^m*2^m := by
    rw [add_comm]; exact lt_of_lt_of_le (Nat.add_lt_add_left hy _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hz)
  rw [add_comm]; exact lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ t)

theorem packed_bit (u : ℕ → ℕ) (m j t : ℕ) (hu : ∀ a, u a < 2^m) (hj : j < m) (ht : t < 3) :
    (u 0 + 2^m*(u 1+2^m*u 2)).testBit (m*t+j) = (u t).testBit j := by
  rw [add_comm,add_comm (u 1),Nat.testBit_two_pow_mul_add _ (hu _)]
  interval_cases t
  · simp [hj]
  · rw [ite_eq_right (by omega), Nat.testBit_two_pow_mul_add _ (hu _),ite_eq_left (by omega), show m*1+j-m=j by omega]
  · rw [ite_eq_right (by omega), Nat.testBit_two_pow_mul_add _ (hu _),ite_eq_right (by omega), show m*2+j-m-m=j by omega]

theorem dig_lt (i d n : ℕ) : dig i d n < 2^(3^n) := by
  induction n with
  | zero => simp [dig]
  | succ n ih =>
    rw [dig,pow_succ]
    apply packed_lt <;> dsimp <;> split_ifs <;> first | assumption | exact Nat.sub_one_lt (by positivity) | positivity

theorem dig_bit (v : F → K) (i d n : ℕ) (hi : i < n) :
    (dig i d n).testBit (encode v n) = true ↔ (atN v i).val = d := by
  induction n with
  | zero => omega
  | succ n ih =>
    let lane := fun t => if i = n then (if d = t then 2^(3^n)-1 else 0) else dig i d n
    have hl (t) : lane t < 2^(3^n) := by
      dsimp [lane]; split_ifs <;> first | exact dig_lt _ _ _ | exact Nat.sub_one_lt (by positivity) | positivity
    rw [encode,dig]
    rw [packed_bit lane _ _ _ hl (enc_lt _ _) (ZMod.val_lt _)]
    by_cases h : i = n
    · subst i; dsimp [lane]; split_ifs with h <;> simp_all only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq,enc_lt,Nat.zero_testBit,Bool.false_eq_true] <;> grind
    · simp [lane,h,ih (by omega)]

theorem d_bit (v : F → K) (i : F) (d : ℕ) :
    (digit i.val d).testBit (encode v 8) = true ↔ (v i).val = d := by
  rw [digit,dig_bit _ _ _ _ i.isLt,at_val]

theorem zero_enc {v : F → K} (h : encode v 8 = 0) : v = 0 := by
  ext i; apply (ZMod.val_injective 3)
  change (v i).val = 0
  rw [← d_bit]; have : encode 0 8 = 0 := by decide +kernel
  rw [h,← this,d_bit]; rfl

theorem cond_bit {v : F → K} {i j k : F} (h : v i + v j + v k = 0) :
    (cond i.val j.val k.val).testBit (encode v 8) = true := by
  simp only [cond,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,d_bit]
  revert h
  generalize v i = a, v j = b, v k = c
  revert a b c; decide +kernel

theorem row_bit (a b c : F) (t : ℕ) :
    (row a.val b.val c.val).testBit t = true ↔ ∃ j ∈ ({a,b,c} : Finset F), j.val = t := by
  simp only [row,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  simp; grind

theorem sorted (s : Finset F) (h : s.card = 3) :
    ∃ a b c : F, c.val < b.val ∧ b.val < a.val ∧ s = {a,b,c} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne ab with h|h <;> rcases lt_or_gt_of_ne ac with g|g <;> rcases lt_or_gt_of_ne bc with k|k
  all_goals first | (refine ⟨a,b,c, by omega, by omega,rfl⟩) | (refine ⟨a,c,b,by omega,by omega,?_⟩) |
    (refine ⟨b,a,c,by omega,by omega,?_⟩) | (refine ⟨b,c,a,by omega,by omega,?_⟩) |
    (refine ⟨c,a,b,by omega,by omega,?_⟩) | (refine ⟨c,b,a,by omega,by omega,?_⟩)
  all_goals ext; simp; tauto

def good (N : F → Finset F) (v : F → K) := v 7 = 0 ∧ ∀ i, ∑ j ∈ N i, v j = 0

def prev (N : F → Finset F) (n : ℕ) (xs : List ℕ) := ∀ i : F, ∀ t : ℕ,
    (column i.val xs).testBit t = true ↔ ∃ j : F, j.val = n+t ∧ i ∈ N j

theorem put {N : F → Finset F} {n : ℕ} {xs : List ℕ} (hn : n < 8)
    (h : prev N (n+1) xs) (r : ℕ)
    (hr : ∀ t, r.testBit t = true ↔ ∃ i ∈ N ⟨n, hn⟩, i.val = t) : prev N n (r :: xs) := by
  intro i t
  cases t with
  | zero =>
    have b : r.testBit i.val = true ↔ i ∈ N ⟨n, hn⟩ := by simp [hr, Fin.val_inj]
    rw [column]; split <;> simp [Nat.testBit_zero] <;> grind [Fin.ext]
  | succ t =>
    rw [column,Nat.testBit_succ,show ((if r.testBit i.val then 1 else 0)+2*column i.val xs)/2=column i.val xs by split <;> omega,h]
    rw [show n+t.succ=n+1+t by omega]

theorem choose {N : F → Finset F} {n : ℕ} {xs : List ℕ} (hn : n < 8)
    (h : prev N (n+1) xs) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (r : ℕ) (hr : ∀ t, r.testBit t = true ↔ ∃ i ∈ N ⟨n, hn⟩, i.val = t) :
    r >>> n = 2 * column n xs := by
  apply Nat.eq_of_testBit_eq
  intro t; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_shiftRight,hr]
  cases t with
  | zero => simp [Nat.testBit_zero]; grind [Fin.ext]
  | succ t =>
    rw [Nat.testBit_succ,show 2*column n xs/2=column n xs by omega,show n+t.succ=n+1+t by omega]
    rw [show column n xs = column (⟨n, hn⟩ : F).val xs from rfl, h ⟨n,hn⟩]
    exact exists_congr fun j => by rw [sym j,and_comm]


theorem valid (N : F → Finset F) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) (n : ℕ) (hn : n ≤ 8) (xs : List ℕ) (m : ℕ)
    (hp : prev N n xs) (hm : ∀ v, good N v → m.testBit (encode v 8) = true) (hc : test n xs m = true) :
    ∃ i : F, ∀ v, good N v → v i = 0 → v = 0 := by
  induction n generalizing xs m with
  | zero =>
    rw [test,small,List.any_eq_true] at hc
    obtain ⟨i,hi,h⟩ := hc
    refine ⟨⟨i, List.mem_range.mp hi⟩, ?_⟩
    intro v hv vi
    have hd := (d_bit v ⟨i, List.mem_range.mp hi⟩ 0).mpr (by simp [vi])
    have hh : (m &&& digit i 0).testBit (encode v 8) = true := by
      rw [Nat.testBit_and, hm v hv]; exact hd
    rw [beq_iff_eq.mp h,show (1:ℕ) = 2^0 from rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hh
    apply zero_enc; omega
  | succ n ih =>
    let i : F := ⟨n,hn⟩
    obtain ⟨a,b,c,cb,ba,eq⟩ := sorted _ (deg i)
    let r := row a.val b.val c.val
    have hr : ∀ t, r.testBit t = true ↔ ∃ j ∈ N i, j.val = t := by intro t; rw [eq]; exact row_bit a b c t
    have hx : (r,cond a.val b.val c.val) ∈ opts n (2 * column n xs) := by
      rw [opts,List.mem_filter]
      constructor
      · refine List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt, List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr ba, List.mem_map.mpr ⟨c.val,List.mem_range.mpr cb,rfl⟩⟩⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
        refine ⟨?_, choose hn hp ir sym r hr⟩
        have : r.testBit n ≠ true := by
          rw [ne_eq,hr]; rintro ⟨j,hj,h⟩; have : j = i := Fin.ext h
          exact ir i (this ▸ hj)
        exact Bool.eq_false_iff.mpr this
    rw [test,List.all_eq_true] at hc
    refine ih (by omega) _ _ (put hn hp r hr) ?_ (hc _ hx)
    intro v hv
    rw [Nat.testBit_and, Bool.and_eq_true]; refine ⟨hm v hv, cond_bit ?_⟩
    have h := hv.2 i
    rw [eq] at h
    have ab : a ≠ b := by intro he; subst_vars; omega
    have ac : a ≠ c := by intro he; subst_vars; omega
    have bc : b ≠ c := by intro he; subst_vars; omega
    simpa [ab,ac,bc,add_assoc] using h

theorem canon (N : F → Finset F) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) (h7 : N 7 = {2,1,0}) :
    ∃ i : F, ∀ v, good N v → v i = 0 → v = 0 := by
  refine valid N ir sym deg 7 (by decide) _ _ ?_ ?_ checked
  · apply put (n:=7) (xs:=[]) (by decide)
    · intro i t; simp [column]; omega
    · intro t; rw [show (⟨7,_⟩ : F) = 7 by rfl,h7]; exact row_bit 2 1 0 t
  · intro v hv
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨(d_bit v 7 0).mpr (by simp [hv.1]), cond_bit (i:=2) (j:=1) (k:=0) ?_⟩
    have h := hv.2 7; rw [h7] at h
    rw [sum_insert (by decide),sum_insert (by decide),sum_singleton,← add_assoc] at h
    exact h


theorem perm (s : Finset F) (h : 7 ∉ s) (d : s.card = 3) :
    ∃ p : Equiv.Perm F, p 7 = 7 ∧ ({2,1,0} : Finset F).image p = s := by
  let t : Finset F := {2,1,0}
  have ht : t.card = 3 := by decide
  let f := equivOfCardEq (ht.trans d.symm)
  let g : {i // i ∉ t} ≃ {i // i ∉ s} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]; simp [ht,d])
  let e := (Equiv.sumCompl (· ∈ t)).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl (· ∈ s)))
  have he (i) (hi : i ∈ t) : e i ∈ s := by
    simp only [e,Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,Equiv.sumCongr_apply,Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact (f ⟨i,hi⟩).property
  let p := (Equiv.swap 7 (e.symm 7)).trans e
  refine ⟨p, by simp [p], eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h1 : i ≠ 7 := by intro hi7; subst i; exact (show 7 ∉ t by decide) hi
    have h2 : i ≠ e.symm 7 := by
      intro eq; have := he i hi; rw [eq,e.apply_symm_apply] at this; contradiction
    rw [show p i = e i by simp [p,Equiv.swap_apply_of_ne_of_ne h1 h2]]
    exact he i hi
  · rw [card_image_of_injective _ p.injective,d]; decide

theorem unique (N : F → Finset F) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) : ∃ i : F, ∀ v, good N v → v i = 0 → v = 0 := by
  obtain ⟨p,p7,hp⟩ := perm (N 7) (ir 7) (deg 7)
  let L := fun i => (N (p i)).image p.symm
  have mem (i j) : j ∈ L i ↔ p j ∈ N (p i) := by
    simp only [L,mem_image,Equiv.symm_apply_eq]; simp
  have irr (i) : i ∉ L i := by rw [mem]; exact ir _
  have sy (i j) : i ∈ L j ↔ j ∈ L i := by rw [mem,mem,sym]
  have de (i) : (L i).card = 3 := by rw [show L i = _ from rfl,card_image_of_injective _ p.symm.injective,deg]
  have h7 : L 7 = {2,1,0} := by ext; rw [mem,p7,← hp]; simp [mem_image,p.injective.eq_iff]
  obtain ⟨i,hi⟩ := canon L irr sy de h7
  refine ⟨p i, fun v hv h => ?_⟩
  have vg : good L (fun j => v (p j)) := by
    refine ⟨by simp [p7,hv.1],fun j => ?_⟩
    simp only [L,sum_image p.symm.injective.injOn, Equiv.apply_symm_apply,hv.2]
  funext j; simpa using congrFun (hi _ vg h) (p.symm j)

theorem kernel (N : F → Finset F) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) (v : F → K) (hv : (cubicMat N).mulVecLin v = 0) :
    (∑ i, v i) = 0 ∧ ∀ i, ∑ j ∈ N i, v j = 0 := by
  have he (i) : ∑ j ∈ N i, v j = ∑ j, v j := by
    have h := congrFun hv i
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,cubicMat,Matrix.of_apply,Pi.zero_apply] at h
    have t (j) : (if j ∈ N i then (0:K) else -1) * v j = (if j ∈ N i then v j else 0) - v j := by split <;> simp
    simp_rw [t] at h
    rw [sum_sub_distrib,sum_ite_mem,univ_inter] at h
    exact sub_eq_zero.mp h
  have hsum : (8 : K) * (∑ i, v i) = 0 := calc
    _ = ∑ i, ∑ j ∈ N i, v j := by simp [he,F]
    _ = ∑ i, ∑ j, if j ∈ N i then v j else 0 := by simp [sum_ite_mem]
    _ = ∑ j, ∑ i, if i ∈ N j then v j else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => if_congr (sym j i) rfl rfl
    _ = 0 := by simp [sum_ite_mem,deg,show (3 : K) = 0 by decide]
  have h := (mul_eq_zero.mp hsum).resolve_left (by decide)
  exact ⟨h,fun i => (he i).trans h⟩

end Cube

open Finset in
theorem cubic (N : F → Finset F) (ir : ∀ i, i ∉ N i) (sym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (deg : ∀ i, (N i).card = 3) : 7 ≤ (cubicMat N).rank := by
  obtain ⟨i,hi⟩ := Cube.unique N ir sym deg
  let A := (cubicMat N).mulVecLin
  let f : A.ker →ₗ[K] K := {
    toFun := fun v => v.val i - v.val 7
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v h
    obtain ⟨hs,hv⟩ := Cube.kernel N sym deg v.val v.property
    have ht : Cube.good N (fun j => v.val j - v.val 7) := by
      refine ⟨sub_self _, fun j => ?_⟩
      simp [sum_sub_distrib, hv,deg,show (3:K) = 0 by decide]
    have eq (j) : v.val j = v.val 7 := sub_eq_zero.mp (congrFun (hi _ ht h) j)
    have hc : (8:K) * v.val 7 = 0 := by
      calc
        _ = ∑ _j : F, v.val 7 := by simp [F]
        _ = ∑ j, v.val j := sum_congr rfl fun j _ => (eq j).symm
        _ = 0 := hs
    have hz := (mul_eq_zero.mp hc).resolve_left (by decide)
    exact Subtype.ext (funext fun j => (eq j).trans hz)
  have hl := LinearMap.finrank_le_finrank_of_injective hinj
  have ha := LinearMap.finrank_range_add_finrank_ker A
  rw [Module.finrank_self] at hl
  rw [Module.finrank_pi,Fintype.card_fin] at ha
  change 7 ≤ Module.finrank K A.range
  omega

#print axioms cubic
