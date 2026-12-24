import Singleton23
open CWBounds Finset SmallLeave
namespace Rook.OA
set_option maxHeartbeats 1500000
structure Array4 where
  G : Code
  f : Word → Word
  p : Y → Word
  w : Word → Y
  count : G.card = 16
  size : ∀ R ∈ G, (f R).card = 4
  reg : ∀ R ∈ G, ∀ z ∈ f R, (G.filter (fun T => z ∈ f T)).card = 4
  linear : ∀ R ∈ G, ∀ T ∈ G, R ≠ T → (f R ∩ f T).card ≤ 1
  own : ∀ T ∈ G, ∀ z ∈ f T, z ∈ p z ∧ ∀ x ∈ p z, p x = p z
  grp : ∀ R ∈ G, ∀ z ∈ f R, (p z).card = 4 ∧ ∀ T ∈ G, (f T ∩ p z).card = 1
  unq : ∀ R ∈ G, ∀ T ∈ G, R ≠ T → w R = w T → Disjoint (f R) (f T)
  small : ∃ R ∈ G, (G.filter fun T => w T = w R).card = 3
  big : ∀ R ∈ G, 3 ≤ (G.filter fun T => w T = w R).card
namespace Array4
variable (D : Array4) {R T : Word} {x : Y}
lemma other (a : R ∈ D.G) (b : T ∈ D.G) (_e : Disjoint (D.f R) (D.f T))
    (m : x ∈ D.f R) (Z : Word) (z : Z.card = 4)
    (g : ∀ U ∈ D.G, (D.f U ∩ Z).card = 1) (l : x ∉ Z) :
    ∃ U ∈ D.G, x ∈ D.f U ∧ (D.f T ∩ Z) ⊆ D.f U := by
  let S := D.G.filter (fun U => x ∈ D.f U)
  have h : Z ⊆ S.biUnion D.f := by
    have t : S.biUnion (fun U => D.f U ∩ Z) = Z := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro y c;obtain ⟨U,_,u⟩ := mem_biUnion.mp c; exact (mem_inter.mp u).2
      rw [card_biUnion]
      · rw [sum_congr rfl (show ∀ U ∈ S, (D.f U ∩ Z).card = 1 from fun U u => g U (mem_filter.mp u).1),sum_const,smul_eq_mul,mul_one,z]
        exact (D.reg R a x m).ge
      intro U u V v n
      obtain ⟨u,i⟩ := mem_filter.mp u;obtain ⟨v,j⟩ := mem_filter.mp v
      apply disjoint_left.mpr;intro y c d
      obtain ⟨c,k⟩ := mem_inter.mp c
      have := card_le_one.mp (D.linear U u V v n) x (mem_inter.mpr ⟨i,j⟩) y (mem_inter.mpr ⟨c,(mem_inter.mp d).1⟩)
      exact l (this.symm ▸ k)
    conv => lhs;rw [← t]
    intro y c;obtain ⟨U,u,i⟩ := mem_biUnion.mp c;exact mem_biUnion.mpr ⟨U,u,(mem_inter.mp i).1⟩
  obtain ⟨y,c⟩ := card_eq_one.mp (g T b)
  obtain ⟨U,u,i⟩ := mem_biUnion.mp (h (mem_inter.mp (show y ∈ D.f T ∩ Z by rw [c];simp)).2)
  exact ⟨U,(mem_filter.mp u).1,(mem_filter.mp u).2,by rw [c];exact singleton_subset_iff.mpr i⟩
lemma close (a : R ∈ D.G) (b : T ∈ D.G) {U : Word} (c : U ∈ D.G) (r : R ≠ U)
    (e : Disjoint (D.f R) (D.f T)) (f : Disjoint (D.f U) (D.f T)) : Disjoint (D.f R) (D.f U) := by
  apply disjoint_left.mpr;intro x m n
  let S := (D.G.filter fun V => x ∈ D.f V) \ {R,U}
  have sz : S.card = 2 := by
    have h : {R,U} ⊆ D.G.filter fun V => x ∈ D.f V := by
      simp [insert_subset_iff,a,c,m,n]
    rw [show S = _ from rfl,card_sdiff_of_subset h,D.reg R a x m];simp [r]
  have t : (D.f T \ D.p x) ⊆ S.biUnion (fun V => D.f V ∩ D.f T) := by
    intro z l
    obtain ⟨k,g⟩ := mem_sdiff.mp l
    obtain ⟨i,j⟩ := D.grp T b z k
    obtain ⟨V,v,u,h⟩ := D.other a b e m (D.p z) i j (by
      intro h;apply g;rw [(D.own T b z k).2 x h];exact (D.own T b z k).1)
    have w := h (mem_inter.mpr ⟨k,(D.own T b z k).1⟩)
    refine mem_biUnion.mpr ⟨V,mem_sdiff.mpr ⟨mem_filter.mpr ⟨v,u⟩,?_⟩,mem_inter.mpr ⟨w,k⟩⟩
    simp only [mem_insert,mem_singleton];rintro (rfl|rfl)
    · exact disjoint_left.mp e w k
    · exact disjoint_left.mp f w k
  have z := (card_le_card t).trans card_biUnion_le
  have p : (∑ V ∈ S, (D.f V ∩ D.f T).card) ≤ ∑ _V ∈ S, 1 := by
    apply sum_le_sum;intro V v
    obtain ⟨u,i⟩ := mem_filter.mp (mem_sdiff.mp v).1
    apply D.linear V u T b;intro h;subst V;exact disjoint_left.mp e m i
  have w := z.trans p
  rw [sum_const,smul_eq_mul,sz,card_sdiff,D.size T b,inter_comm,(D.grp R a x m).2 T b] at w
  omega
def cl (R : Word) := D.G.filter (fun T => R = T ∨ Disjoint (D.f R) (D.f T))
lemma cl_card (a : R ∈ D.G) : (D.cl R).card = 4 := by
  have s := sum_congr (s₁:=D.f R) rfl (fun x m => D.reg R a x m)
  simp_rw [card_filter] at s
  rw [sum_comm,sum_const,smul_eq_mul,D.size R a] at s
  have p : (∑ T ∈ D.G, ∑ x ∈ D.f R, if x ∈ D.f T then 1 else 0) + (D.cl R).card = D.G.card + 4 := by
    rw [cl,card_filter,← sum_add_distrib,show D.G.card + 4 = ∑ T ∈ D.G, (1 + if T = R then 4 else 0) by simp [sum_add_distrib,a]]
    apply sum_congr rfl;intro T b
    rw [← card_filter,show (D.f R).filter (· ∈ D.f T) = D.f R ∩ D.f T by ext;simp]
    by_cases r : R=T
    · subst T;simp [D.size R a]
    have h := D.linear R a T b r
    simp only [r,Ne.symm r,ite_false,false_or,disjoint_iff_inter_eq_empty,← card_eq_zero];split <;> omega
  rw [D.count,s] at p
  omega
lemma bad (D : Array4) : False := by
  obtain ⟨R,a,r⟩ := D.small
  have k := D.cl_card a
  let A := D.G.filter fun T => D.w T = D.w R
  have sm : A ⊆ D.cl R := by
    intro T b;obtain ⟨b,j⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨b,or_iff_not_imp_left.mpr fun n => D.unq R a T b n j.symm⟩
  obtain ⟨T,c⟩ := card_pos.mp (show 0 < (D.cl R \ A).card by rw [card_sdiff_of_subset sm,k];change A.card = 3 at r;omega)
  obtain ⟨u,v⟩ := mem_sdiff.mp c
  obtain ⟨b,l⟩ := mem_filter.mp u
  have w : D.w T ≠ D.w R := fun e => v (mem_filter.mpr ⟨b,e⟩)
  let B := D.G.filter fun U => D.w U = D.w T
  have n : B ⊆ D.cl R := by
    intro U m;obtain ⟨d,j⟩ := mem_filter.mp m
    by_cases p : T=U
    · exact p ▸ u
    exact mem_filter.mpr ⟨d,or_iff_not_imp_left.mpr fun h => D.close a b d h (l.resolve_left (fun e => w (congrArg D.w e.symm))) (D.unq U d T b (Ne.symm p) j)⟩
  have t := card_le_card (union_subset sm n)
  have d : Disjoint A B := disjoint_left.mpr fun U m y => w ((mem_filter.mp y).2.symm.trans (mem_filter.mp m).2)
  rw [card_union_of_disjoint d,k] at t
  have : 3 ≤ B.card := D.big T b
  change A.card = 3 at r
  omega
end Array4
end Rook.OA
open CWBounds Finset SmallLeave
namespace Rook.OA
open Single
set_option maxHeartbeats 1500000
def row (y : Y) (R : Word) := R.erase y
def foot (y x : Y) (R : Word) := (row y R).erase x
def hits (T : Code) (y : Y) (z : Y) := T.filter (fun R => z ∈ row y R)
variable {C : Code} {y x z u : Y} {R T : Word}
lemma hit (e : y ≠ z) : (hits (B C y) y z).card = deg C {y,z} := by
  rw [← incid];simp [hits,row,e.symm]
lemma len (hc : IsCode 23 8 6 C) (m : R ∈ B C y) : (row y R).card = 5 := by
  obtain ⟨r,g⟩ := mem_filter.mp m
  rw [row,card_erase_of_mem (singleton_subset_iff.mp g),hc.1 R r]
lemma straight (hc : IsCode 23 8 6 C) (m : R ∈ B C y) (n : T ∈ B C y) (e : R ≠ T) :
    (row y R ∩ row y T).card ≤ 1 := by
  obtain ⟨r,g⟩ := mem_filter.mp m;obtain ⟨t,f⟩ := mem_filter.mp n
  have h := pk hc r t e
  rw [show row y R ∩ row y T = (R ∩ T).erase y by ext;simp [row];tauto,card_erase_of_mem (mem_inter.mpr ⟨singleton_subset_iff.mp g,singleton_subset_iff.mp f⟩)]
  omega
lemma split (S T : Code) (k : T ⊆ S) (y z : Y) :
    (hits (S \ T) y z).card + (hits T y z).card = (hits S y z).card := by
  rw [show hits (S \ T) y z = hits S y z \ hits T y z by ext;simp [hits];tauto,
      hits,hits,card_sdiff_add_card_eq_card (filter_subset_filter _ k)]
lemma onecount {S : Code} {P : Word} (y : Y) (e : ∀ R ∈ S, (row y R ∩ P).card ≤ 1) :
    (S.filter (fun R => ¬Disjoint (row y R) P)).card = ∑ z ∈ P, (hits S y z).card := by
  simp only [hits,card_filter];rw [sum_comm (s:=P)];apply sum_congr rfl;intro R m
  rw [← card_filter,show P.filter (· ∈ row y R) = row y R ∩ P by ext;simp [and_comm]]
  have := e R m
  simp only [disjoint_iff_inter_eq_empty,← card_eq_zero];split <;> omega
lemma lower4 (hc : IsCode 23 8 6 C) (d : D C x y = 2) (a : deg C {y} = 20)
    (k : (L C y).card = 9) (e : y ≠ z) (g : x ≠ z) : 4 ≤ deg C {y,z} := by
  rw [swapD] at d
  have m : x ∈ L C y := inL.mpr (by omega)
  have l : D C y z ≤ 1 := by
    by_contra! p
    have n : z ∈ L C y := inL.mpr (by omega)
    have t : (∑ u ∈ L C y, (1 + (if u=x then 1 else 0) + (if u=z then 1 else 0))) ≤ ∑ u ∈ L C y, D C y u := by
      apply sum_le_sum;intro u b
      have := inL.mp b
      by_cases r : u=x
      · subst u;simp [d,g]
      by_cases s : u=z
      · subst u;simp [r];omega
      simp [r,s];omega
    simp only [sum_add_distrib,sum_ite_eq',m,n,ite_true,sum_const,smul_eq_mul,mul_one,LsumD] at t
    have := totalD hc y;omega
  rw [D,ite_eq_right e] at l;omega
lemma fourHigh (hc : IsCode 23 8 6 C) (d : D C x y = 2) (h8 : 8 ≤ h C x y)
    (i : I C x y = 0) (k : (L C y).card = 9) (m : R ∈ hits (B C y) y x) :
    foot y x R ⊆ F C y := by
  have b : x ∈ L C y := swapL.mp (inL.mpr (by omega))
  have p := neqL b
  have t := wall hc b;have n := splitU hc p;have u := h_add hc p.symm
  rw [swapD (x:=y)] at n
  have r : deg C {y,x} = 3 := by rw [swapD,D,ite_eq_right p] at d;omega
  have l : (∑ W ∈ B C y, if x ∈ W then (l C y W - 1) else 0) + deg C {y,x} = q C y x := by
    rw [← incid,← sum_add_distrib];apply sum_congr rfl;intro W _
    by_cases a : x ∈ W
    · have : 0 < Single.l C y W := card_pos.mpr ⟨x,mem_inter.mpr ⟨b,a⟩⟩
      simp only [a,ite_true];omega
    simp [a]
  obtain ⟨j,v⟩ := mem_filter.mp m
  have w := (mem_erase.mp v).2
  have hm := single_le_sum (f:=fun W => if x ∈ W then (Single.l C y W - 1) else 0) (fun _ _ => Nat.zero_le _) j
  rw [ite_eq_left w] at hm
  have le : (L C y ∩ R).card ≤ 1 := by unfold Single.l at hm l;omega
  intro z zf
  obtain ⟨f,c⟩ := mem_erase.mp zf
  obtain ⟨e,a⟩ := mem_erase.mp c
  have h : z ∈ L C y ∪ F C y := by rw [partition hc];exact inV.mpr e.symm
  exact (mem_union.mp h).resolve_left fun g => f (card_le_one.mp le z (mem_inter.mpr ⟨g,a⟩) x (mem_inter.mpr ⟨b,w⟩))
structure Setup (C : Code) (x y : Y) : Prop where
  hc : IsCode 23 8 6 C
  e : y ≠ x
  three : deg C {y,x} = 3
  twenty : deg C {y} = 20
  lows : ∀ z, y ≠ z → x ≠ z → 4 ≤ deg C {y,z}
  high : ∀ R ∈ hits (B C y) y x, foot y x R ⊆ F C y
  full : (F C y).card = 13
namespace Setup
variable (P : Setup C x y)
section
local notation "X" => hits (B C y) y x
local notation "S" => (B C y \ X)
include P
lemma fl (m : R ∈ X) : (foot y x R).card = 4 := by
  obtain ⟨r,w⟩ := mem_filter.mp m
  rw [foot,card_erase_of_mem w,len P.hc r]
lemma fd (m : R ∈ X) (n : T ∈ X) (e : R ≠ T) : Disjoint (foot y x R) (foot y x T) := by
  obtain ⟨r,a⟩ := mem_filter.mp m;obtain ⟨t,b⟩ := mem_filter.mp n
  apply disjoint_left.mpr;intro z u v
  exact (mem_erase.mp u).1 (card_le_one.mp (straight P.hc r t e) z (mem_inter.mpr ⟨(mem_erase.mp u).2,(mem_erase.mp v).2⟩) x (mem_inter.mpr ⟨a,b⟩))
lemma col (m : R ∈ X) (l : z ∈ foot y x R) : (hits S y z).card = 4 := by
  have w : hits X y z = {R} := by
    ext T;simp only [mem_singleton,hits,mem_filter]
    constructor
    · rintro ⟨n,b⟩;by_contra e
      exact disjoint_left.mp (P.fd (R:=T) (mem_filter.mpr n) m e) (mem_erase.mpr ⟨(mem_erase.mp l).1,b⟩) l
    rintro rfl;exact ⟨mem_filter.mp m,(mem_erase.mp l).2⟩
  have h := split (B C y) X (filter_subset _ _) y z
  obtain ⟨e,r⟩ := inF.mp (P.high R m l)
  rw [w,card_singleton,hit e,r] at h;omega
omit P in
lemma neq (n : T ∈ S) : x ∉ row y T := fun i => (mem_sdiff.mp n).2 (mem_filter.mpr ⟨(mem_sdiff.mp n).1,i⟩)
lemma st (m : R ∈ X) (n : T ∈ S) : (row y T ∩ foot y x R).card ≤ 1 := by
  exact (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _))).trans (straight P.hc (mem_sdiff.mp n).1 (mem_filter.mp m).1 (fun e => (mem_sdiff.mp n).2 (e.symm ▸ m)))
def draw (C : Code) (y x : Y) (R : Word) := (B C y \ hits (B C y) y x).filter fun T => ¬Disjoint (row y T) (foot y x R)
lemma draw16 (m : R ∈ X) : (draw C y x R).card = 16 := by
  rw [draw,onecount y (fun _ n => P.st m n),sum_congr rfl (fun z l => P.col m l),sum_const,smul_eq_mul,P.fl m]
lemma sat (m : R ∈ X) (u : z ∈ F C y) (g : z ∉ foot y x R) :
    (hits (draw C y x R) y z).card = 4 := by
  obtain ⟨e,f⟩ := inF.mp u
  have l : z ≠ x := by intro v;subst z;have := P.three;omega
  have k : z ∉ row y R := fun i => g (mem_erase.mpr ⟨l,i⟩)
  let J := hits (B C y) y z
  have s : hits (draw C y x R) y z = J.filter fun T => ¬Disjoint (row y T) (foot y x R) := by
    ext T
    simp only [draw,J,hits,mem_filter,mem_sdiff]
    constructor
    · tauto
    rintro ⟨⟨n,b⟩,j⟩
    refine ⟨⟨⟨n,?_⟩,j⟩,b⟩
    intro ni;have i := ni.2
    obtain ⟨v,h,d⟩ := not_disjoint_iff.mp j
    have r := (mem_erase.mp d).1
    exact disjoint_left.mp (P.fd (T:=R) (R:=T) (mem_filter.mpr ⟨n,i⟩) m (fun w => k (w ▸ b))) (mem_erase.mpr ⟨r,h⟩) d
  have t : ∀ T ∈ J, (row y T ∩ foot y x R).card ≤ 1 := by
    intro T j
    obtain ⟨n,b⟩ := mem_filter.mp j
    exact (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _))).trans (straight P.hc n (mem_filter.mp m).1 (fun w => k (w ▸ b)))
  have v : ∀ p ∈ foot y x R, (hits J y p).card = 1 := by
    intro p b
    have a := P.high R m b
    have o : U C y z p = 0 := by
      have h := (single_le_sum (f:=U C y z) (fun _ _ => Nat.zero_le _) a).trans (single_le_sum (f:=h C y) (fun _ _ => Nat.zero_le _) u)
      have j := h.trans (iScore_lim P.hc y);rw [P.twenty] at j;omega
    have n := (inF.mp a).1
    have i : z ≠ p := fun w => g (w.symm ▸ b)
    have w := gramEntry P.hc (inV.mpr e) (inV.mpr n)
    rw [ite_eq_right i.symm,o] at w
    have ww : deg C {y,z,p} = 1 := by exact_mod_cast (show (deg C {y,z,p} : ℚ) = 1 by simpa using w)
    rw [← ww,← incid3]
    simp [hits,J,row,e.symm,n.symm,filter_filter,← ite_and]
  rw [s,onecount y t,sum_congr rfl v,sum_const,smul_eq_mul,P.fl m]
lemma equal (m : R ∈ X) (n : T ∈ X) : draw C y x R = draw C y x T := by
  apply eq_of_subset_of_card_le _ (by rw [P.draw16 m,P.draw16 n])
  by_cases e : R=T
  · rw [e]
  intro V a
  obtain ⟨l,d⟩ := mem_filter.mp a
  obtain ⟨z,b,r⟩ := not_disjoint_iff.mp d
  have h : hits (draw C y x T) y z = hits S y z := by
    refine eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) ?_
    rw [P.col m r,P.sat n (P.high R m r) (disjoint_left.mp (P.fd m n e) r)]
  exact (mem_filter.mp (show V ∈ hits (draw C y x T) y z from h.symm ▸ mem_filter.mpr ⟨l,b⟩)).1
end
end Setup
end Rook.OA
open CWBounds Finset SmallLeave
namespace Rook.OA
open Single
set_option maxHeartbeats 2000000
variable {C : Code} {y x z u : Y} {R T W : Word} {G : Code}
local notation "X" => hits (B C y) y x
local notation "S" => (B C y \ X)
local notation "M" => (Finset.biUnion X (foot y x))
structure Grid (C : Code) (x y : Y) (G : Code) (W : Word) extends Setup C x y where
  draws : ∀ R ∈ hits (B C y) y x, G = Setup.draw C y x R
  size : G.card = 16
  rest : W ∈ B C y \ hits (B C y) y x
  tail : G = (B C y \ hits (B C y) y x) \ {W}
lemma grid (P : Setup C x y) : ∃ G W, Grid C x y G W := by
  have s : (X).card = 3 := (hit P.e).trans P.three
  obtain ⟨R,m⟩ := card_pos.mp (by omega : 0 < (X).card)
  let G := Setup.draw C y x R
  have k : G ⊆ S := filter_subset _ _
  have c : (S).card = 17 := by
    have v : (B C y).card = 20 := P.twenty
    rw [card_sdiff_of_subset (show X ⊆ B C y from filter_subset _ _),s,v]
  obtain ⟨W,w⟩ := card_eq_one.mp (show (S \ G).card = 1 by rw [card_sdiff_of_subset k,c,show G.card = 16 from P.draw16 m])
  exact ⟨G,W,P,fun _ n => P.equal m n,P.draw16 m,(mem_sdiff.mp (show W ∈ S \ G by rw [w];simp)).1,
    by rw [← w,Finset.sdiff_sdiff_eq_self k]⟩
namespace Grid
variable (P : Grid C x y G W)
include P
lemma sub : G ⊆ S := by rw [P.tail];apply sdiff_subset
lemma wb : W ∈ B C y := (mem_sdiff.mp P.rest).1
lemma gb (n : T ∈ G) : T ∈ B C y := (mem_sdiff.mp (P.sub n)).1
lemma nw (n : T ∈ G) : T ≠ W := by rw [P.tail] at n;simpa using (mem_sdiff.mp n).2
lemma highM : M ⊆ F C y := by
  intro z m;obtain ⟨R,r,t⟩ := mem_biUnion.mp m;exact P.high R r t
lemma twelve : (M).card = 12 := by
  rw [card_biUnion (fun _ m _ n e => P.fd m n e),sum_congr rfl (fun _ n => P.fl n),sum_const,smul_eq_mul,hit P.e,P.three]
lemma miss : Disjoint (row y W) M := by
  apply disjoint_left.mpr;intro z l u
  obtain ⟨R,r,v⟩ := mem_biUnion.mp u
  apply P.nw (T:=W) _ rfl
  rw [P.draws R r]
  exact mem_filter.mpr ⟨P.rest,fun d => disjoint_left.mp d l v⟩
lemma outs (e : y ≠ z) (g : x ≠ z) (h : z ∉ M) :
    (hits G y z).card + (if z ∈ row y W then 1 else 0) = deg C {y,z} := by
  have n : hits X y z = ∅ := by
    apply eq_empty_of_forall_notMem;intro R m
    obtain ⟨m,u⟩ := mem_filter.mp m
    exact h (mem_biUnion.mpr ⟨R,m,mem_erase.mpr ⟨g.symm,u⟩⟩)
  have a := OA.split (B C y) X (filter_subset _ _) y z
  rw [n,card_empty,add_zero,hit e] at a
  have b := OA.split S {W} (singleton_subset_iff.mpr P.rest) y z
  rw [← P.tail,a,show (hits {W} y z).card = _ from show (hits {W} y z).card = (if z ∈ row y W then 1 else 0) by rw [hits,card_filter,sum_singleton]] at b
  exact b
lemma wide : ∃ p ∈ row y W, p ∈ F C y := by
  obtain ⟨p,b⟩ := card_pos.mp (show 0 < (F C y \ M).card by rw [card_sdiff_of_subset P.highM,P.full,P.twelve];decide)
  obtain ⟨h,u⟩ := mem_sdiff.mp b
  obtain ⟨e,k⟩ := inF.mp h
  have g : x ≠ p := by intro z;subst p;have := P.three;omega
  have t := P.outs e g u
  obtain ⟨R,m⟩ := card_pos.mp (show 0 < (X).card by rw [hit P.e,P.three];decide)
  rw [P.draws R m,P.sat m h (fun v => u (mem_biUnion.mpr ⟨R,m,v⟩)),k] at t
  exact ⟨p,by split at t <;> first | assumption | omega,h⟩
lemma bound (m : z ∈ row y W) : 3 ≤ (hits G y z).card ∧ (z ∈ F C y → 4 ≤ (hits G y z).card) := by
  have e := (mem_erase.mp m).1.symm
  have g : x ≠ z := by intro a;exact Setup.neq P.rest (a.symm ▸ m)
  have t := P.outs e g (disjoint_left.mp P.miss m)
  rw [ite_eq_left m] at t
  have := P.lows z e g
  refine ⟨by omega,fun h => ?_⟩
  have := (inF.mp h).2;omega
lemma incl : (G.filter fun R => ¬Disjoint (row y R) (row y W)) = G := by
  obtain ⟨p,m,h⟩ := P.wide
  apply eq_of_subset_of_card_le (filter_subset _ _)
  rw [onecount y (fun R n => straight P.hc (P.gb n) P.wb (P.nw n)),P.size]
  have v : (∑ z ∈ row y W, (3 + if z=p then 1 else 0)) ≤ ∑ z ∈ row y W, (hits G y z).card := by
    apply sum_le_sum;intro z n
    by_cases a : z=p
    · subst z;rw [ite_eq_left rfl];exact (P.bound m).2 h
    rw [ite_eq_right a];exact (P.bound n).1
  rw [sum_add_distrib,sum_const,smul_eq_mul,len P.hc P.wb,sum_ite_eq',ite_eq_left m] at v;exact v
lemma touch (n : T ∈ G) : (row y T ∩ row y W).card = 1 := by
  have h := mem_filter.mp (show T ∈ G.filter fun R => ¬Disjoint (row y R) (row y W) by rw [P.incl];exact n)
  have := straight P.hc (P.gb n) P.wb (P.nw n)
  have v := h.2;rw [disjoint_iff_inter_eq_empty,← card_eq_zero] at v;omega
def v (y : Y) (W T : Word) := row y T \ row y W
lemma vs (n : T ∈ G) : (v y W T).card = 4 := by
  rw [v,card_sdiff,inter_comm,P.touch n,len P.hc (P.gb n)]
lemma touchF (n : T ∈ G) (m : R ∈ X) : (v y W T ∩ foot y x R).card = 1 := by
  rw [show v y W T ∩ foot y x R = row y T ∩ foot y x R by
    ext z;simp only [v,mem_inter,mem_sdiff];constructor
    · tauto
    rintro ⟨s,t⟩;exact ⟨⟨s,fun w => disjoint_left.mp P.miss w (mem_biUnion.mpr ⟨R,m,t⟩)⟩,t⟩]
  have h := (mem_filter.mp (show T ∈ Setup.draw C y x R from (P.draws R m) ▸ n)).2
  have := P.st m (P.sub n); rw [disjoint_iff_inter_eq_empty,← card_eq_zero] at h;omega
lemma mm (n : T ∈ G) : (v y W T ∩ M).card = 3 := by
  rw [show v y W T ∩ M = (X).biUnion (fun R => v y W T ∩ foot y x R) by ext;simp;grind]
  rw [card_biUnion (fun _ m _ l e => (P.fd m l e).mono inter_subset_right inter_subset_right),sum_congr rfl (fun _ m => P.touchF n m),sum_const,smul_eq_mul,hit P.e,P.three]
lemma reg (n : T ∈ G) (b : z ∈ v y W T) : (G.filter (fun R => z ∈ v y W R)).card = 4 := by
  obtain ⟨l,w⟩ := mem_sdiff.mp b
  rw [show G.filter (fun R => z ∈ v y W R) = hits G y z by ext;simp [v,w,hits]]
  by_cases m : z ∈ M
  · obtain ⟨R,r,m⟩ := mem_biUnion.mp m
    have t := P.col r m
    rw [P.tail,show hits (S \ {W}) y z = hits S y z by ext;simp [hits];grind]
    exact t
  have e := (mem_erase.mp l).1.symm
  have g : x ≠ z := by intro a;exact Setup.neq (P.sub n) (a.symm ▸ l)
  have f := P.outs e g m
  rw [ite_eq_right w] at f
  have t := two P.hc e;have := P.lows z e g
  by_contra k
  have h : z ∈ F C y := inF.mpr ⟨e,by omega⟩
  obtain ⟨R,r⟩ := card_pos.mp (show 0 < (X).card by rw [hit P.e,P.three];decide)
  rw [P.draws R r,P.sat r h (fun t => m (mem_biUnion.mpr ⟨R,r,t⟩))] at k;contradiction
lemma groups : ∃ p : Y → Word,
    (∀ T ∈ G, ∀ z ∈ v y W T, z ∈ p z ∧ ∀ x ∈ p z, p x = p z) ∧
    (∀ R ∈ G, ∀ z ∈ v y W R, (p z).card = 4 ∧ ∀ T ∈ G, (v y W T ∩ p z).card = 1) := by
  classical
  let U := (V y \ {x}) \ row y W
  let D := U \ M
  have su : M ⊆ U := by
    intro z h;refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inV.mpr (inF.mp (P.highM h)).1,?_⟩,disjoint_right.mp P.miss h⟩
    obtain ⟨R,_,b⟩ := mem_biUnion.mp h;exact fun k => (mem_erase.mp b).1 (mem_singleton.mp k)
  have sw : row y W ⊆ V y \ {x} := by
    intro z b
    exact mem_sdiff.mpr ⟨inV.mpr (mem_erase.mp b).1.symm,fun h => Setup.neq P.rest ((mem_singleton.mp h) ▸ b)⟩
  have c : D.card = 4 := by
    rw [show D = U \ M from rfl,card_sdiff_of_subset su,P.twelve,show U = _ from rfl,card_sdiff_of_subset sw,len P.hc P.wb,card_sdiff_of_subset (singleton_subset_iff.mpr (inV.mpr P.e)),cardV];simp
  have sv : ∀ T ∈ G, v y W T ⊆ U := by
    intro T n z b;obtain ⟨b,g⟩ := mem_sdiff.mp b
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inV.mpr (mem_erase.mp b).1.symm,fun h => Setup.neq (P.sub n) ((mem_singleton.mp h) ▸ b)⟩,g⟩
  let p := fun z => if z ∈ M then (X).biUnion (fun R => if z ∈ foot y x R then foot y x R else ∅) else D
  have j : ∀ R ∈ X, ∀ z ∈ foot y x R, p z = foot y x R := by
    intro R m z b
    dsimp only [p];rw [ite_eq_left (mem_biUnion.mpr ⟨R,m,b⟩)]
    ext u;constructor
    · intro t;obtain ⟨T,n,h⟩ := mem_biUnion.mp t
      split at h
      next e => have r : R=T := by by_contra r;exact disjoint_left.mp (P.fd m n r) b e
                exact r.symm ▸ h
      simp at h
    intro h;exact mem_biUnion.mpr ⟨R,m,by rw [ite_eq_left b];exact h⟩
  refine ⟨p,?_,?_⟩
  · intro T n z b
    by_cases h : z ∈ M
    · obtain ⟨R,m,t⟩ := mem_biUnion.mp h;rw [j R m z t];exact ⟨t,j R m⟩
    rw [show p z = D by simp only [p,h,ite_false]]
    exact ⟨mem_sdiff.mpr ⟨sv T n b,h⟩,fun q a => ite_eq_right (mem_sdiff.mp a).2⟩
  intro R n z b
  by_cases h : z ∈ M
  · obtain ⟨R,m,t⟩ := mem_biUnion.mp h;rw [j R m z t];exact ⟨P.fl m,fun _ g => P.touchF g m⟩
  rw [show p z = D by simp only [p,h,ite_false]]
  refine ⟨c,fun T g => ?_⟩
  rw [show v y W T ∩ D = v y W T \ M by ext u;have s : u ∈ v y W T → u ∈ U := fun b => sv T g b;simp [D];tauto,card_sdiff,inter_comm,P.mm g,P.vs g]
lemma bad : False := by
  classical
  obtain ⟨p,o,j⟩ := P.groups
  have someW : ∀ T, ∃ z : Y, T ∈ G → row y T ∩ row y W = {z} := by
    intro T;by_cases b : T ∈ G
    · obtain ⟨z,c⟩ := card_eq_one.mp (P.touch b);exact ⟨z,fun _ => c⟩
    exact ⟨y,fun n => False.elim (b n)⟩
  choose w e using someW
  have i : ∀ T ∈ G, w T ∈ row y T ∩ row y W := fun T n => by rw [e T n];simp
  have rep : ∀ z ∈ row y W, G.filter (fun T => w T = z) = hits G y z := by
    intro z b;ext T
    simp only [hits,mem_filter]
    constructor
    · rintro ⟨n,rfl⟩;exact ⟨n,(mem_inter.mp (i T n)).1⟩
    rintro ⟨n,l⟩;have g := mem_inter.mpr ⟨l,b⟩;rw [e T n,mem_singleton] at g;exact ⟨n,g.symm⟩
  refine Array4.bad ⟨G,v y W,p,w,P.size,fun _ m => P.vs m,fun _ m _ b => P.reg m b,?_,o,j,?_,?_,?_⟩
  · intro R m T n a;exact (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans (straight P.hc (P.gb m) (P.gb n) a)
  · intro R m T n a h;apply disjoint_left.mpr;intro z b c
    obtain ⟨b,d⟩ := mem_sdiff.mp b
    have r := mem_inter.mp (i R m);have t := mem_inter.mp (i T n)
    have q := card_le_one.mp (straight P.hc (P.gb m) (P.gb n) a) z (mem_inter.mpr ⟨b,(mem_sdiff.mp c).1⟩) (w R) (mem_inter.mpr ⟨r.1,by rw [h];exact t.1⟩)
    exact d (q.symm ▸ r.2)
  · have low : ∃ z ∈ row y W, (hits G y z).card = 3 := by
      by_contra! h
      have l : (∑ _z ∈ row y W, 4) ≤ ∑ z ∈ row y W, (hits G y z).card := by
        apply sum_le_sum;intro z n;have := (P.bound n).1;have := h z n;omega
      rw [sum_const,smul_eq_mul,len P.hc P.wb,← onecount y (fun R n => straight P.hc (P.gb n) P.wb (P.nw n)),P.incl,P.size] at l;omega
    obtain ⟨z,m,b⟩ := low
    rw [← rep z m] at b
    obtain ⟨R,n⟩ := card_pos.mp (by omega : 0 < (G.filter fun T => w T = z).card)
    obtain ⟨mn,rfl⟩ := mem_filter.mp n;exact ⟨R,mn,b⟩
  intro R m
  have a := (mem_inter.mp (i R m)).2
  rw [rep _ a];exact (P.bound a).1
end Grid
end Rook.OA
namespace Rook
open OA
theorem no9 {C : Code} {x y : Y} (hc : IsCode 23 8 6 C) (d : D C x y = 2) (h8 : 8 ≤ h C x y)
    (i : I C x y = 0) (a : deg C {y} = 20) (k : (L C y).card = 9) : False := by
  have e := (neqL (show y ∈ L C x from inL.mpr (by omega))).symm
  have r : deg C {y,x} = 3 := by rw [swapD,D,ite_eq_right e] at d;omega
  have p : Setup C x y := ⟨hc,e,r,a,fun _ => lower4 hc d a k,fun _ m => fourHigh hc d h8 i k m,by have := sizes hc y;omega⟩
  obtain ⟨_,_,q⟩ := OA.grid p;exact q.bad
end Rook
#print axioms Rook.no9
