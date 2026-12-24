import Base4
open CWBounds Finset SmallLeave
namespace Rook
variable {C : Code} {x : Y}
set_option maxHeartbeats 1600000

private def cut4 (C : Code) (x : Y) : Code :=
  (C.filter (x ∈ ·)).image (·.erase x)

private lemma mem4 {W : Word} : W ∈ cut4 C x ↔ x ∉ W ∧ insert x W ∈ C := by
  constructor
  · intro h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨t,p⟩ := mem_filter.mp ht
    exact ⟨notMem_erase _ _, by rwa [insert_erase p]⟩
  · rintro ⟨h,t⟩
    exact mem_image.mpr ⟨insert x W,mem_filter.mpr ⟨t,mem_insert_self ..⟩,erase_insert h⟩

private lemma erase4 (S : Code) (m : ∀ W ∈ S, x ∈ W) :
    (S.image (·.erase x)).card = S.card := by
  apply card_image_of_injOn
  intro W hw T ht e
  simpa [insert_erase (m W hw),insert_erase (m T ht)] using congrArg (insert x) e

private lemma count4 {y : Y} (hy : x ≠ y) :
    ((cut4 C x).filter (y ∈ ·)).card = deg C {x,y} := by
  unfold cut4 deg
  rw [filter_image]
  have e : ((C.filter (x ∈ ·)).filter (fun W => y ∈ W.erase x)) = C.filter ({x,y} ⊆ ·) := by
    ext; simp [insert_subset_iff,hy.symm,and_assoc]
  rw [e]
  exact erase4 _ fun _ m => (mem_filter.mp m).2 (mem_insert_self ..)

private lemma cover4 {y z : Y} (hy : x ≠ y) (hz : x ≠ z) (e : y ≠ z) :
    (∃ W ∈ cut4 C x, y ∈ W ∧ z ∈ W) ↔ U C x y z = 0 := by
  rw [U, ite_eq_left ⟨hy,hz,e⟩,Nat.sub_eq_zero_iff_le,deg,Nat.one_le_iff_ne_zero,← Nat.pos_iff_ne_zero]
  simp only [card_pos,Finset.Nonempty,mem_filter,insert_subset_iff,singleton_subset_iff]
  constructor
  · rintro ⟨W,m,p,q⟩
    exact ⟨insert x W,(mem4.mp m).2,mem_insert_self ..,mem_insert_of_mem p,mem_insert_of_mem q⟩
  · rintro ⟨W,m,r,p,q⟩
    exact ⟨W.erase x,mem_image.mpr ⟨W,mem_filter.mpr ⟨m,r⟩,rfl⟩,
      mem_erase.mpr ⟨hy.symm,p⟩,mem_erase.mpr ⟨hz.symm,q⟩⟩

private lemma find4 (hc : IsCode 23 8 6 C) (a : deg C {x}=21) :
    ∃ miss : Y → Y, ∀ z ∈ F C x, miss z ∈ L C x ∧
      ∀ y, U C x z y = if miss z = y then 1 else 0 := by
  classical
  suffices ∀ z, ∃ i, z ∈ F C x → i ∈ L C x ∧
      ∀ y, U C x z y = if i = y then 1 else 0 by
    choose m hm using this
    exact ⟨m,hm⟩
  intro z
  by_cases hz : z ∈ F C x
  · have t := fullUlow hc a hz
    obtain ⟨i,hi,p⟩ : ∃ i ∈ L C x, U C x z i ≠ 0 := by
      by_contra! e
      rw [sum_eq_zero e] at t
      contradiction
    refine ⟨i,fun _ => ⟨hi,?_⟩⟩
    have r := leU (C:=C) (x:=x) (y:=z) (z:=i)
    intro y; symm
    exact (sum_eq_sum_iff_of_le (s:=univ) (f:=fun y => if i = y then 1 else 0)
      (g:=U C x z) (by
        intro y _; split
        · subst y; omega
        · omega)).mp (by simp [fullU hc hz]) y (mem_univ y)
  · exact ⟨x,fun h => (hz h).elim⟩

private lemma deficits4 (hc : IsCode 23 8 6 C) (a : deg C {x}=21) (hk : (L C x).card=4) :
    ∃ b ∈ L C x, D C x b = 2 ∧ h C x b = 9 ∧
      ∀ i ∈ (L C x).erase b, D C x i = 1 ∧ h C x i = 3 := by
  have t := totalD hc x
  rw [← LsumD] at t
  obtain ⟨b,hb,p⟩ : ∃ b ∈ L C x, 2 ≤ D C x b := by
    by_contra! n
    have := sum_le_sum (s:=L C x) (f:=D C x) (g:=fun _ => 1) fun y m => Nat.le_of_lt_succ (n y m)
    simp [hk] at this; omega
  let A := (L C x).erase b
  have ca : A.card = 3 := by simp [A, card_erase_of_mem hb,hk]
  rw [← add_sum_erase _ _ hb] at t
  have d : ∀ i ∈ A, 1 ≤ D C x i := fun _ m => inL.mp (mem_of_mem_erase m)
  have d1 := sum_le_sum d
  rw [sum_const,smul_eq_mul,ca] at d1
  have db : D C x b = 2 := by unfold A at d1; omega
  have da : ∀ i ∈ A, 1 = D C x i := (sum_eq_sum_iff_of_le d).mp (by
    rw [sum_const,smul_eq_mul,ca]; unfold A; omega)
  have r := h_total hc a
  rw [← add_sum_erase _ _ hb] at r
  have := sizes hc x
  have := ((saturated hc a).2 b hb).2.2 hk p
  have m : ∀ i ∈ A, 3 ≤ h C x i := by
    intro i hi
    have := ((saturated hc a).2 i (mem_of_mem_erase hi)).1
    have := da i hi
    omega
  have m1 := sum_le_sum m
  rw [sum_const,smul_eq_mul,ca] at m1
  unfold A at m1
  have ma := (sum_eq_sum_iff_of_le m).mp (by rw [sum_const,smul_eq_mul,ca]; unfold A; omega)
  exact ⟨b,hb,db,by omega,fun i hi => ⟨(da i hi).symm,(ma i hi).symm⟩⟩

/-- Delete the common point and identify the exceptional low point, the
three ordinary low points and the missing neighbour of each full point. -/
theorem extract4 (hc : IsCode 23 8 6 C) (a : deg C {x}=21) (hk : (L C x).card=4) :
    ∃ P : Base4, x ∉ insert P.b (P.A ∪ P.H) ∧ ∀ W ∈ P.line, insert x W ∈ C := by
  obtain ⟨b,hb,db,ub,da⟩ := deficits4 hc a hk
  obtain ⟨miss,hm⟩ := find4 hc a
  let A := (L C x).erase b
  have ba : b ∉ A := notMem_erase _ _
  have al : ∀ {i}, i ∈ A → i ∈ L C x := fun h => mem_of_mem_erase h
  have ca : A.card = 3 := by simp [A,card_erase_of_mem hb,hk]
  have eq : insert b A = L C x := insert_erase hb
  have eq' : insert b (A ∪ F C x) = V x := by rw [← insert_union,eq,partition hc]
  have ne : ∀ {W}, W ∈ cut4 C x → ∀ {i}, i ∈ W → x ≠ i := by
    rintro W m i p rfl; exact (mem4.mp m).1 p
  have bx := neqL hb
  have bz : ∀ i ∈ L C x, U C x b i = 0 := by
    have t := splitU hc bx
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (by omega)
  have low : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → U C x i j = 1 := by
    intro i hi j hj e
    have t := splitU hc (neqL (al hi))
    have z : U C x i b = 0 := flipU.trans (bz i (al hi))
    rw [← add_sum_erase _ _ hb,z,zero_add,← add_sum_erase _ _ hi,
      show U C x i i = 0 by simp [U],zero_add,(da i hi).1,(da i hi).2] at t
    have s := (sum_eq_sum_iff_of_le (s:=A.erase i) (f:=U C x i) (g:=fun _ => 1)
      (fun _ _ => leU)).mp (by
        rw [sum_const,smul_eq_mul,card_erase_of_mem hi,ca]; unfold A at *; omega)
    exact s j (mem_erase.mpr ⟨e.symm,hj⟩)
  have counts (i : Y) : ((F C x).filter (miss · = i)).card = h C x i := by
    rw [card_filter,h]
    exact sum_congr rfl fun z hz => ((hm z hz).2 i).symm.trans flipU
  have degrees (i : Y) (hi : i ∈ F C x) : ((cut4 C x).filter (i ∈ ·)).card = 5 :=
    (count4 (inF.mp hi).1).trans (inF.mp hi).2
  have lh {i j} (p : i ∈ L C x) (q : j ∈ F C x) : i ≠ j :=
    fun e => disjoint_left.mp disj p (e.symm ▸ q)
  refine ⟨{ b := b, A := A, H := F C x, line := cut4 C x, miss := miss,
            a3 := ca, h18 := by have := sizes hc x; omega
            ba := ba, bh := disjoint_left.mp disj hb
            ah := disjoint_left.mpr fun _ hi => disjoint_left.mp disj (al hi)
            l21 := ?_, size := ?_, sub := ?_, uniq := ?_, db := ?_, da := ?_, dh := degrees
            aa := ?_, both := ?_, hh := ?_, ml := ?_, mb := (counts b).trans ub
            ma := fun i hi => (counts i).trans (da i hi).2, hit := ?_ }, ?_, ?_⟩
  · unfold cut4
    rw [erase4 _ (fun _ m => (mem_filter.mp m).2)]
    simpa [deg] using a
  · intro W m
    obtain ⟨p,q⟩ := mem4.mp m
    have t := hc.1 _ q
    rw [card_insert_of_notMem p] at t
    omega
  · intro W m; rw [eq']; exact fun _ hi => inV.mpr (ne m hi)
  · intro W T i j p q u v w z e
    have t := no3 hc (mem4.mp p).2 (mem4.mp q).2 (ne p u) (ne p w) e
      (by simp) (by simp [u,v]) (by simp [w,z])
    simpa [erase_insert (mem4.mp p).1,erase_insert (mem4.mp q).1] using congrArg (·.erase x) t
  · rw [count4 bx]; simp [D,bx] at db; omega
  · intro i hi
    have e := neqL (al hi)
    have d := (da i hi).1
    rw [count4 e]; simp [D,e] at d; omega
  · intro W i j m p q hi hj
    by_contra e
    have := (cover4 (ne m p) (ne m q) e).mp ⟨W,m,p,q⟩
    rw [low i hi j hj e] at this; contradiction
  · intro i hi
    exact (cover4 bx (neqL (al hi)) (mem_erase.mp hi).1.symm).mpr (bz i (al hi))
  · intro i hi j hj
    by_cases e : i = j
    · subst j
      obtain ⟨W,m⟩ := card_pos.mp (show 0 < _ by rw [degrees i hi]; decide)
      exact ⟨W,(mem_filter.mp m).1,(mem_filter.mp m).2,(mem_filter.mp m).2⟩
    · rw [cover4 (inF.mp hi).1 (inF.mp hj).1 e,(hm i hi).2 j,ite_eq_right (lh (hm i hi).1 hj)]
  · intro z hz; rw [eq]; exact (hm z hz).1
  · intro z hz i hi
    rw [eq] at hi
    rw [cover4 (neqL hi) (inF.mp hz).1 (lh hi hz),flipU,(hm z hz).2 i]
    simp
  · change x ∉ insert b (A ∪ F C x)
    rw [eq',inV]; simp
  · exact fun _ m => (mem4.mp m).2

#print axioms extract4
end Rook
