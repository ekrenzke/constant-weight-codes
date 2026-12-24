import CWBounds
open Finset
namespace High
variable {P : Type} [DecidableEq P] [Fintype P]

structure Graph (N L : P → Finset P) (z : P) : Prop where
  ir : ∀ a, a ∉ N a
  sy : ∀ {a b}, a ∈ N b → b ∈ N a
  high : #(N z) = 10
  low : ∀ {a}, a ≠ z → #(N a) = 6
  com : ∀ {a b}, a ∈ N b → 3 ≤ #(N a ∩ N b)
  lsy : ∀ {a b}, b ∈ N z → a ∈ L b → b ∈ L a
  lsub : ∀ {a}, a ∈ N z → L a ⊆ N z ∩ N a
  lsize : ∀ {a}, a ∈ N z → #(L a) = 3
  extra : ∀ {a b}, a ∈ N z → b ∈ N z → a ∈ N b → a ∉ L b → 3 ≤ #((N a ∩ N b).erase z)

omit [Fintype P] in
theorem cross (A B : Finset P) (N : P → Finset P) (symm : ∀ {a b}, a ∈ N b → b ∈ N a) :
    (∑ a ∈ A, #(N a ∩ B)) = ∑ b ∈ B, #(N b ∩ A) := by
  have aux (a : P) (B : Finset P) : #(N a ∩ B) = ∑ b ∈ B, if b ∈ N a then 1 else 0 := by
    simp [inter_comm]
  simp only [aux]; rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp only [show a ∈ N b ↔ b ∈ N a from ⟨symm,symm⟩]

omit [Fintype P] in
theorem sub2 {A B S : Finset P} (a : A ⊆ S) (b : B ⊆ S) : #A + #B ≤ #S + #(A ∩ B) := by
  have := card_le_card (union_subset a b)
  have := card_union_add_card_inter A B
  omega

namespace Graph
variable {N L : P → Finset P} {z a b c x y : P} (g : Graph N L z)
include g
omit [Fintype P]

theorem ne (h : a ∈ N b) : a ≠ b := fun he => g.ir b (he ▸ h)

theorem two (hb : b ≠ z) (hx : x ∈ N b) (hy : y ∈ N b)
    (h : x ≠ y) (nh : x ∉ N y) : 3 ≤ #(N x ∩ N y) := by
  have S : (N x ∩ N b) ∪ (N y ∩ N b) ⊆ ((N b).erase x).erase y := by
    intro i hi
    have hi' := mem_union.mp hi
    simp only [mem_inter] at hi'
    have := g.ir x; have := g.ir y
    have ny : y ∉ N x := fun t => nh (g.sy t)
    simp only [mem_erase]; grind
  have su := card_le_card S
  rw [card_erase_of_mem (mem_erase.mpr ⟨h.symm,hy⟩),card_erase_of_mem hx,g.low hb] at su
  let A := (N x ∩ N b) ∩ (N y ∩ N b)
  have h1 := card_union_add_card_inter (N x ∩ N b) (N y ∩ N b)
  have h2 : insert b A ⊆ N x ∩ N y := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_inter.mpr ⟨g.sy hx,g.sy hy⟩
    simp [A] at hi; simp; tauto
  have h3 := card_le_card h2
  rw [card_insert_of_notMem (by simp [A,g.ir])] at h3
  unfold A at h3
  have := g.com hx; have := g.com hy
  omega

theorem three (hb : b ≠ z) (hc : c ≠ z) (hx : x ∈ N b) (hbc : b ∈ N c) (hy : y ∈ N c)
    (nh : x ∉ N y) : 0 < #(N x ∩ N y) := by
  by_contra! he
  have no : ∀ i ∈ N x, i ∉ N y := fun i hi hj => by
    have := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩; omega
  have aux {x b c : P} (hb : b ≠ z) (hx : x ∈ N b) (hc : c ∈ N b) (hn : c ∉ N x) (hne : c ≠ x) :
      #((N b ∩ N c) \ N x) ≤ 1 := by
    have sub : ((N b ∩ N c) \ N x) ∪ (N x ∩ N b) ⊆ ((N b).erase x).erase c := by
      intro i hi
      have hx' : x ∉ N c := fun t => hn (g.sy t)
      have := g.ir x; have := g.ir c
      simp only [mem_union,mem_inter,mem_sdiff,mem_erase] at *; grind
    have lt := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hc⟩),card_erase_of_mem hx,g.low hb] at lt
    have dis : Disjoint ((N b ∩ N c) \ N x) (N x ∩ N b) := disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).1)
    rw [card_union_of_disjoint dis] at lt
    have := g.com hx; omega
  have ax := aux hb hx (g.sy hbc) (fun h => no c h (g.sy hy)) (fun e => nh (e ▸ g.sy hy))
  have ay := aux hc hy hbc (no b (g.sy hx)) (by intro e; subst b; exact nh hx)
  rw [inter_comm (N c)] at ay
  have sub : N b ∩ N c ⊆ ((N b ∩ N c) \ N x) ∪ ((N b ∩ N c) \ N y) := by
    intro i hi
    by_cases h : i ∈ N x
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,no i h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := g.com hbc; omega

end Graph
end High
open Finset
namespace High.Graph
variable {P : Type} [DecidableEq P] [Fintype P]
variable {N L : P → Finset P} {z a b c x y : P} (g : Graph N L z)
include g

omit [Fintype P]
theorem evenLink (A : Finset P) (sub : A ⊆ N z) : 2 ∣ ∑ a ∈ A, #(L a ∩ A) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    obtain ⟨hz,hs⟩ := insert_subset_iff.mp sub
    have eq (b : P) (hb : b ∈ A) : #(L b ∩ insert a A) = #(L b ∩ A) + (if b ∈ L a then 1 else 0) := by
      by_cases h : b ∈ L a
      · have t := g.lsy hz h
        rw [ite_eq_left h, show L b ∩ insert a A = insert a (L b ∩ A) by ext; simp; grind,
          card_insert_of_notMem (by simp [ha])]
      · have t : a ∉ L b := fun u => h (g.lsy (hs hb) u)
        rw [ite_eq_right h, show L b ∩ insert a A = L b ∩ A by ext; simp; grind,add_zero]
    have hn : a ∉ L a := fun h => g.ir a (mem_inter.mp (g.lsub hz h)).2
    rw [sum_insert ha, sum_congr rfl eq, sum_add_distrib, sum_boole,filter_mem_eq_inter,
      show L a ∩ insert a A = L a ∩ A by ext; simp; grind,inter_comm A]
    simp only [Nat.cast_id]; have := ih hs; omega

theorem part (R : Finset P) (h : (N z ∩ R).Nonempty)
    (cl : ∀ {a b}, a ∈ R → a ≠ z → b ∈ N a → b ≠ z → b ∈ R) : 6 ≤ #(N z ∩ R) := by
  let A := N z ∩ R
  have conn {a b} (ha : a ∈ A) (hb : b ∈ N a) (hz : b ∈ N z) : b ∈ A :=
    mem_inter.mpr ⟨hz,cl (mem_inter.mp ha).2 (g.ne (mem_inter.mp ha).1) hb (g.ne hz)⟩
  have sub (a : P) (ha : a ∈ A) : L a ⊆ A.erase a := by
    intro b hb
    obtain ⟨hz,ht⟩ := mem_inter.mp (g.lsub (mem_inter.mp ha).1 hb)
    exact mem_erase.mpr ⟨g.ne ht,conn ha ht hz⟩
  have parity := g.evenLink A inter_subset_left
  have eq : ∑ a ∈ A, #(L a ∩ A) = ∑ _ ∈ A, 3 := by
    apply sum_congr rfl; intro a ha
    rw [inter_eq_left.mpr ((sub a ha).trans (erase_subset _ _)),g.lsize (mem_inter.mp ha).1]
  rw [eq,sum_const,smul_eq_mul] at parity
  obtain ⟨a,ha⟩ := h
  have le := card_le_card (sub a ha)
  rw [card_erase_of_mem ha,g.lsize (mem_inter.mp ha).1] at le
  change 6 ≤ #A
  by_contra! he
  change 3 ≤ #A - 1 at le
  have four : #A = 4 := by omega
  let X := R.filter fun x => x ≠ z ∧ x ∉ N z ∧ (N x ∩ A).Nonempty
  have deg (i : P) (hi : i ∈ A) : #(N i ∩ X) = 2 := by
    obtain ⟨hz,hr⟩ := mem_inter.mp hi
    have hi' := g.ne hz
    have all := eq_of_subset_of_card_le (sub i hi) (by rw [card_erase_of_mem hi,g.lsize hz,four])
    have hat : N i ∩ A = A.erase i := by
      apply Subset.antisymm
      · intro u hu; exact mem_erase.mpr ⟨g.ne (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩
      · intro u hu
        have tt := g.lsub hz (show u ∈ L i by rw [all]; exact hu)
        exact mem_inter.mpr ⟨(mem_inter.mp tt).2,(mem_erase.mp hu).2⟩
    have eq' : N i ∩ X = (N i).erase z \ A := by
      ext j
      simp only [mem_inter, X, mem_filter, mem_sdiff,mem_erase]
      constructor
      · rintro ⟨t,_,h1,h2,_⟩; exact ⟨⟨h1,t⟩,fun u => h2 (mem_inter.mp u).1⟩
      · rintro ⟨⟨h1,t⟩,h2⟩
        exact ⟨t,cl hr hi' t h1,h1,fun hz' => h2 (conn hi t hz'),⟨i,mem_inter.mpr ⟨g.sy t,hi⟩⟩⟩
    have nz : z ∉ A := fun h => g.ir z (mem_inter.mp h).1
    have hat' : (N i).erase z ∩ A = N i ∩ A := by ext; simp; grind
    rw [eq',card_sdiff,inter_comm A,hat',hat,card_erase_of_mem hi,card_erase_of_mem (g.sy hz),g.low hi',four]
  have dx (x : P) (hx : x ∈ X) : 3 ≤ #(N x ∩ A) := by
    obtain ⟨_,hne,nh,i,hi⟩ := mem_filter.mp hx
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    have nz := (mem_inter.mp hi').1
    have le := g.two (g.ne nz) (g.sy hi) (g.sy nz) hne nh
    exact le.trans (card_le_card (by
      intro u hu
      obtain ⟨hu,hz⟩ := mem_inter.mp hu
      exact mem_inter.mpr ⟨hu,mem_inter.mpr ⟨hz,cl (mem_filter.mp hx).1 hne hu (g.ne hz)⟩⟩))
  have le' := sum_le_sum (s := X) (f := fun _ => 3) (g := fun x => #(N x ∩ A)) dx
  rw [← cross A X N g.sy,sum_congr rfl deg,sum_const,sum_const,smul_eq_mul,smul_eq_mul,four] at le'
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(N a ∩ X) by rw [deg a ha]; decide)
  obtain ⟨hxa,hx⟩ := mem_inter.mp hx
  obtain ⟨hr,hn,nh,_⟩ := mem_filter.mp hx
  have sub' : N x ⊆ A ∪ X.erase x := by
    intro y hy
    have ny : y ≠ z := fun e => nh (e ▸ g.sy hy)
    have hyr := cl hr hn hy ny
    by_cases t : y ∈ N z
    · exact mem_union_left _ (mem_inter.mpr ⟨t,hyr⟩)
    have pos := g.three hn (g.ne (mem_inter.mp ha).1) hy (show x ∈ N a from hxa)
      (g.sy (mem_inter.mp ha).1) t
    obtain ⟨i,hi⟩ := card_pos.mp pos
    obtain ⟨u,v⟩ := mem_inter.mp hi
    exact mem_union_right _ (mem_erase.mpr ⟨g.ne hy,mem_filter.mpr ⟨hyr,ny,t,⟨i,mem_inter.mpr
      ⟨u,mem_inter.mpr ⟨v,cl hyr ny u (g.ne v)⟩⟩⟩⟩⟩)
  have := (card_le_card sub').trans (card_union_le _ _)
  rw [g.low hn,four,card_erase_of_mem hx] at this
  omega
end High.Graph
open Finset
namespace High.Graph
variable {P : Type} [DecidableEq P] [Fintype P]
variable {N L : P → Finset P} {z a b c x y : P} (g : Graph N L z)
include g

theorem closed (ha : a ∈ N z) (hx : x ∈ N a) (hz : x ≠ z) : x ∈ N z := by
  by_contra hn
  let B := (N x).biUnion N \ insert x (N x)
  let R := insert x (N x ∪ B)
  have nz {i} (hi : i ∈ N x) : i ≠ z := fun e => hn (e ▸ g.sy hi)
  have reach {i b} (hb : b ∈ N x) (hi : i ∈ N b) : i ∈ R := by
    have : i ∈ (N x).biUnion N := mem_biUnion.mpr ⟨b,hb,hi⟩
    simp [R,B]; tauto
  have cl {i j} (hi : i ∈ R) (hiz : i ≠ z) (hj : j ∈ N i) (_ : j ≠ z) : j ∈ R := by
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_insert_of_mem (mem_union_left _ hj)
    rcases mem_union.mp hi with hi|hi
    · exact reach hi hj
    obtain ⟨b,hb,hbi⟩ := mem_biUnion.mp (mem_sdiff.mp hi).1
    by_cases h : j ∈ N x
    · exact mem_insert_of_mem (mem_union_left _ h)
    obtain ⟨u,hu⟩ := card_pos.mp (g.three hiz (nz hb) hj hbi (g.sy hb) h)
    exact reach (mem_inter.mp hu).2 (g.sy (mem_inter.mp hu).1)
  have bnd : #B ≤ 4 := by
    have lb (i : P) (hi : i ∈ B) : 3 ≤ #(N i ∩ N x) := by
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      obtain ⟨b,hb,hbi⟩ := mem_biUnion.mp h1
      simp only [mem_insert,not_or] at h2
      exact g.two (nz hb) hbi (g.sy hb) h2.1 h2.2
    have ub (i : P) (hi : i ∈ N x) : #(N i ∩ B) ≤ 2 := by
      have sub : N i ∩ B ⊆ (N i).erase x \ (N i ∩ N x) := by
        intro y hy
        obtain ⟨u,v⟩ := mem_inter.mp hy
        have := (mem_sdiff.mp v).2
        simp only [mem_sdiff,mem_inter,mem_insert,mem_erase] at *; tauto
      have sub' : N i ∩ N x ⊆ (N i).erase x := fun j hj =>
        mem_erase.mpr ⟨g.ne (mem_inter.mp hj).2,(mem_inter.mp hj).1⟩
      have := card_le_card sub
      rw [card_sdiff_of_subset sub',card_erase_of_mem (g.sy hi),g.low (nz hi)] at this
      have := g.com hi; omega
    have le := (sum_le_sum (s := B) (f := fun _ => 3) (g := fun i => #(N i ∩ N x)) lb).trans
      ((cross B (N x) N g.sy).le.trans (sum_le_sum (g := fun _ => 2) ub))
    rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,g.low hz] at le; omega
  have inR : 6 ≤ #(N z ∩ R) := g.part R ⟨a,mem_inter.mpr ⟨ha,mem_insert_of_mem
    (mem_union_left _ (g.sy hx))⟩⟩ cl
  have out : (N z ∩ Rᶜ).Nonempty := by
    by_contra he
    have sub : insert x (N z) ⊆ R.erase z := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_erase.mpr ⟨hz,mem_insert_self _ _⟩
      exact mem_erase.mpr ⟨g.ne hi,by by_contra h; exact he ⟨i,mem_inter.mpr ⟨hi,mem_compl.mpr h⟩⟩⟩
    have lt := card_le_card sub
    rw [card_insert_of_notMem hn,g.high,card_erase_of_mem (reach (g.sy hx) (g.sy ha))] at lt
    have le := card_insert_le x (N x ∪ B)
    have := card_union_le (N x) B
    rw [g.low hz] at this; unfold R at lt; omega
  have outR : 6 ≤ #(N z ∩ Rᶜ) := g.part Rᶜ out (by
    intro i j h hi t hj
    exact mem_compl.mpr (fun h' => mem_compl.mp h (cl h' hj (g.sy t) hi)))
  have : N z ∩ Rᶜ = N z \ R := by ext; simp
  rw [this,card_sdiff,inter_comm R,g.high] at outR; omega
end High.Graph
open Finset
namespace High.Graph
variable {P : Type} [DecidableEq P] [Fintype P]
variable {N L : P → Finset P} {z i a b c : P} (g : Graph N L z)
include g

theorem erase (hi : i ∈ N z) : N i ∩ N z = (N i).erase z := by
  ext b
  exact ⟨fun h => mem_erase.mpr ⟨g.ne (mem_inter.mp h).2,(mem_inter.mp h).1⟩,
    fun h => mem_inter.mpr ⟨(mem_erase.mp h).2,g.closed hi (mem_erase.mp h).2 (mem_erase.mp h).1⟩⟩

theorem shape (hi : i ∈ N z) : #(N i ∩ N z) = 5 := by
  rw [g.erase hi,card_erase_of_mem (g.sy hi),g.low (g.ne hi)]

theorem splitH (hi : i ∈ N z) (hb : b ∈ N z) :
    #(N b ∩ (N i ∩ N z)) + #(N b ∩ (N z \ insert i (N i))) + (if b ∈ N i then 1 else 0) = 5 := by
  have eq : N b ∩ (N z \ insert i (N i)) = ((N b ∩ N z) \ (N b ∩ (N i ∩ N z))).erase i := by
    ext; simp; tauto
  have sub : N b ∩ (N i ∩ N z) ⊆ N b ∩ N z := by intro x; simp; tauto
  rw [eq]
  by_cases h : b ∈ N i
  · rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_inter.mpr ⟨g.sy h,hi⟩,by simp [g.ir]⟩),
      card_sdiff_of_subset sub,g.shape hb,ite_eq_left h]
    have le := card_le_card (show N b ∩ (N i ∩ N z) ⊆ (N b ∩ N z).erase i by
      intro x hx; exact mem_erase.mpr ⟨g.ne (mem_inter.mp (mem_inter.mp hx).2).1,sub hx⟩)
    rw [card_erase_of_mem (mem_inter.mpr ⟨g.sy h,hi⟩),g.shape hb] at le
    omega
  · have t : i ∉ N b := fun u => h (g.sy u)
    rw [erase_eq_of_notMem (by simp [t]),card_sdiff_of_subset sub,g.shape hb,ite_eq_right h]
    have le := card_le_card sub; rw [g.shape hb] at le; omega

theorem lower (hi : i ∈ N z) (hb : b ∈ N i ∩ N z) :
    3 ≤ #(N b ∩ (N i ∩ N z)) + (if b ∈ L i then 1 else 0) := by
  obtain ⟨h,hz⟩ := mem_inter.mp hb
  rw [g.erase hi,show N b ∩ (N i).erase z = (N b ∩ N i).erase z by ext; simp; tauto]
  split
  · rw [card_erase_of_mem (mem_inter.mpr ⟨g.sy hz,g.sy hi⟩)]; have := g.com h; omega
  · rename_i hn
    exact g.extra hz hi h hn

theorem four (hi : i ∈ N z) : #(N z \ insert i (N i)) = 4 := by
  rw [card_sdiff,show insert i (N i) ∩ N z = insert i (N i ∩ N z) by ext; simp; grind,
    card_insert_of_notMem (by simp [g.ir]),g.shape hi,g.high]

theorem cut (hi : i ∈ N z) :
    (∀ a ∈ N z \ insert i (N i), #(N a ∩ (N i ∩ N z)) = 2) ∧
    (∀ b ∈ N i ∩ N z, #(N b ∩ (N z \ insert i (N i))) = 1 + (if b ∈ L i then 1 else 0)) := by
  let B := N i ∩ N z
  let A := N z \ insert i (N i)
  have ac := g.four hi
  have bc := g.shape hi
  have lo (y : P) (hy : y ∈ A) : 2 ≤ #(N y ∩ B) := by
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hy
    have yz := g.shape hz
    have ni : i ∉ N y := fun u => hn (mem_insert_of_mem (g.sy u))
    have hi' : i ∈ (N z).erase y := mem_erase.mpr ⟨(show y ≠ i from fun e => hn (mem_insert.mpr (.inl e))).symm,hi⟩
    have sub : N y ∩ N z ⊆ ((N z).erase y).erase i := by
      intro t ht; obtain ⟨h1,h2⟩ := mem_inter.mp ht
      exact mem_erase.mpr ⟨fun e => ni (e ▸ h1),mem_erase.mpr ⟨g.ne h1,h2⟩⟩
    have sub' : B ⊆ ((N z).erase y).erase i := by
      intro t ht; obtain ⟨h1,h2⟩ := mem_inter.mp ht
      exact mem_erase.mpr ⟨g.ne h1,mem_erase.mpr ⟨fun e => hn (mem_insert_of_mem (e ▸ h1)),h2⟩⟩
    have le := sub2 sub sub'
    rw [card_erase_of_mem hi',card_erase_of_mem hz,g.high,yz,
      show N y ∩ N z ∩ B = N y ∩ B by ext; simp [B]] at le
    change #B = 5 at bc
    omega
  have up (y : P) (hy : y ∈ B) : #(N y ∩ A) ≤ 1 + (if y ∈ L i then 1 else 0) := by
    have := g.lower hi hy
    have h := g.splitH hi (mem_inter.mp hy).2
    rw [ite_eq_left (mem_inter.mp hy).1] at h
    unfold A; omega
  have h1 := sum_le_sum (s := A) (f := fun _ => 2) (g := fun y => #(N y ∩ B)) lo
  have h2 := sum_le_sum (s := B) (f := fun y => #(N y ∩ A))
    (g := fun y => 1 + if y ∈ L i then 1 else 0) up
  have eq : B ∩ L i = L i := inter_eq_right.mpr (by unfold B; rw [inter_comm]; exact g.lsub hi)
  rw [← cross A B N g.sy,sum_add_distrib,sum_const,sum_boole,filter_mem_eq_inter,eq,g.lsize hi,smul_eq_mul] at h2
  rw [sum_const,smul_eq_mul] at h1
  change #A = 4 at ac; change #B = 5 at bc
  simp only [Nat.cast_id] at h2
  constructor
  · have hs : ∑ y ∈ A, 2 = ∑ y ∈ A, #(N y ∩ B) := by rw [sum_const,smul_eq_mul]; omega
    exact fun y hy => ((sum_eq_sum_iff_of_le lo).mp hs y hy).symm
  · apply (sum_eq_sum_iff_of_le (f := fun y => #(N y ∩ A)) (g := fun y => 1 + if y ∈ L i then 1 else 0) up).mp
    rw [← cross A B N g.sy,sum_add_distrib,sum_const,sum_boole,filter_mem_eq_inter,eq,g.lsize hi,smul_eq_mul]
    simp only [Nat.cast_id]; omega

theorem clique (hi : i ∈ N z) (ha : a ∈ N z \ insert i (N i))
    (hb : b ∈ N z \ insert i (N i)) (ab : a ≠ b) : b ∈ N a := by
  let B := N i ∩ N z
  let A := N z \ insert i (N i)
  have ac := g.four hi
  have bc := g.shape hi
  change #A = 4 at ac
  have ar : #(N a ∩ B) = 2 := (g.cut hi).1 a ha
  obtain ⟨hz,hn⟩ := mem_sdiff.mp ha
  have s := g.splitH hi hz
  rw [ite_eq_right (show a ∉ N i from fun h => hn (mem_insert_of_mem h))] at s
  have eq' : N a ∩ A = A.erase a := eq_of_subset_of_card_le (by
    intro t ht; exact mem_erase.mpr ⟨g.ne (mem_inter.mp ht).1,(mem_inter.mp ht).2⟩) (by
      rw [card_erase_of_mem (show a ∈ A from mem_sdiff.mpr ⟨hz,hn⟩)]
      change #(N a ∩ B) + #(N a ∩ A) + 0 = 5 at s
      omega)
  exact (mem_inter.mp (eq'.symm ▸ (mem_erase.mpr ⟨ab.symm,hb⟩ : b ∈ A.erase a) : b ∈ N a ∩ A)).1

theorem impossible : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(N z) by rw [g.high]; decide)
  let B := N i ∩ N z
  let A := N z \ insert i (N i)
  have ac : #A = 4 := g.four hi
  have bc : #B = 5 := g.shape hi
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card (show #(L i) < #B by rw [bc,g.lsize hi]; decide)
  have bu : #(N b ∩ A) = 1 + (if b ∈ L i then 1 else 0) := (g.cut hi).2 b hb
  rw [ite_eq_right hb'] at bu
  have bl : #(N b ∩ B) + #(N b ∩ A) + (if b ∈ N i then 1 else 0) = 5 := g.splitH hi (mem_inter.mp hb).2
  rw [ite_eq_left (mem_inter.mp hb).1] at bl
  obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card (show #(insert b (N b ∩ B)) < #B by
    have := card_insert_le b (N b ∩ B); omega)
  have cu : #(N c ∩ A) = 1 + (if c ∈ L i then 1 else 0) := (g.cut hi).2 c hc
  obtain ⟨a,ha,h⟩ := exists_mem_notMem_of_card_lt_card (show #((N b ∩ A) ∪ (N c ∩ A)) < #A by
    have := card_union_le (N b ∩ A) (N c ∩ A); split at cu <;> omega)
  obtain ⟨ha',ha''⟩ := mem_sdiff.mp ha
  have aux {y : P} (hy : y ∈ B) (u : a ∉ N y ∩ A) : y ∈ N z \ insert a (N a) := by
    refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2,?_⟩
    intro h'
    rcases mem_insert.mp h' with he | he
    · exact ha'' (mem_insert_of_mem (he ▸ (mem_inter.mp hy).1))
    · exact u (mem_inter.mpr ⟨g.sy he,ha⟩)
  have q := g.clique ha' (aux hb (fun t => h (mem_union_left _ t)))
    (aux hc (fun t => h (mem_union_right _ t))) (fun t => hc' (mem_insert.mpr (.inl t.symm)))
  exact hc' (mem_insert_of_mem (mem_inter.mpr ⟨q,hc⟩))
end High.Graph

/-! Improved Johnson bound for triple packings with one high point in the leave. -/

open Finset
namespace Tri

variable {P : Type} [DecidableEq P] [Fintype P]
variable {n k r m : ℕ} {C : Finset (Finset P)}

structure Pack (C : Finset (Finset P)) (n k r m : ℕ) : Prop where
  points : Fintype.card P = n
  pk : 0 < k
  nr : n = r*k+2
  mr : (n-1)*r = m*(k+1)+6
  size : ∀ A ∈ C, #A = k+2
  linear : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → #(A ∩ B) ≤ 2

def row (C : Finset (Finset P)) (i : P) := C.filter (i ∈ ·)
def pair (C : Finset (Finset P)) (i j : P) := row (row C i) j
def unc (C : Finset (Finset P)) (i j : P) := ((univ.erase i).erase j).filter (fun a => a ∉ (pair C i j).biUnion id)

omit [Fintype P] in
theorem mem_pair {i j : P} {A : Finset P} : A ∈ pair C i j ↔ (A ∈ C ∧ i ∈ A) ∧ j ∈ A := by
  simp [pair, row]

omit [Fintype P] in
theorem pair_symm (C : Finset (Finset P)) (i j : P) : pair C i j = pair C j i := by
  ext; simp [mem_pair,and_comm,and_left_comm]

namespace Pack
variable (p : Pack C n k r m) {i j a : P}
include p

theorem unc_card (h : i ≠ j) : #(unc C i j) + #(pair C i j)*k = n-2 := by
  let U := (univ.erase i).erase j
  have hu : #U = n-2 := by
    rw [show #U = _ from card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ,p.points]; omega
  have cov (a : P) (ha : a ∈ U) :
      (if a ∉ (pair C i j).biUnion id then 1 else 0) + #{A ∈ pair C i j | a ∈ A} = 1 := by
    have one : #{A ∈ pair C i j | a ∈ A} ≤ 1 := by
      apply card_le_one.mpr
      intro A hA B hB
      obtain ⟨hA,aA⟩ := mem_filter.mp hA
      obtain ⟨hB,aB⟩ := mem_filter.mp hB
      obtain ⟨⟨cA,iA⟩,jA⟩ := mem_pair.mp hA
      obtain ⟨⟨cB,iB⟩,jB⟩ := mem_pair.mp hB
      by_contra hn
      have sub : ({a,i,j} : Finset P) ⊆ A ∩ B := by
        simp [insert_subset_iff,aA,aB,iA,iB,jA,jB]
      have le := (card_le_card sub).trans (p.linear A cA B cB hn)
      simp only [U, mem_erase] at ha
      simp [ha.1,ha.2.1,h] at le
    split
    · rename_i hx
      have : #{A ∈ pair C i j | a ∈ A} = 0 := by
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        exact fun A hA => hx (mem_biUnion.mpr ⟨A,(mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      omega
    · rename_i hx
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp (not_not.mp hx)
      have := card_pos.mpr (show {A ∈ pair C i j | a ∈ A}.Nonempty from ⟨A,mem_filter.mpr ⟨hA,ha⟩⟩)
      omega
  have tot : ∑ a ∈ U, #{A ∈ pair C i j | a ∈ A} = #(pair C i j)*k := by
    have aux (a : P) : #{A ∈ pair C i j | a ∈ A} = ∑ A ∈ pair C i j, if a ∈ A then 1 else 0 := by simp
    simp only [aux]
    rw [sum_comm]
    calc
      _ = ∑ _A ∈ pair C i j, k := by
        apply sum_congr rfl
        intro A hA
        obtain ⟨⟨cA,iA⟩,jA⟩ := mem_pair.mp hA
        have inter : U ∩ A = (A.erase i).erase j := by ext; simp [U]
        rw [sum_boole,filter_mem_eq_inter,inter,card_erase_of_mem (mem_erase.mpr ⟨h.symm,jA⟩),
          card_erase_of_mem iA,p.size A cA]; simp
      _ = _ := by simp
  have eq := sum_congr rfl cov
  rw [sum_add_distrib,tot,sum_boole,sum_const,hu] at eq
  simpa [unc,U] using eq

theorem pair_le (h : i ≠ j) : #(pair C i j) ≤ r := by
  have := p.unc_card h
  rw [p.nr] at this
  exact Nat.le_of_mul_le_mul_right (by omega) p.pk

end Pack
end Tri


open Finset
namespace Tri
variable {P : Type} [DecidableEq P] [Fintype P]
variable {n k r m : ℕ} {C : Finset (Finset P)}

def e (C : Finset (Finset P)) (r : ℕ) (i j : P) := r - #(pair C i j)
def d (C : Finset (Finset P)) (m : ℕ) (i : P) := m - #(row C i)
def N (C : Finset (Finset P)) (r : ℕ) (i : P) := (univ.erase i).filter (fun j => 0 < e C r i j)
def S (C : Finset (Finset P)) (m : ℕ) := univ.filter (fun i => 0 < d C m i)

theorem mem_N {i j : P} : j ∈ N C r i ↔ j ≠ i ∧ 0 < e C r i j := by simp [N]
theorem mem_S {i : P} : i ∈ S C m ↔ 0 < d C m i := by simp [S]
theorem n_symm {i j : P} : j ∈ N C r i → i ∈ N C r j := by
  simp [mem_N,e,pair_symm C i j,ne_comm]

namespace Pack
variable (p : Pack C n 3 r m) {i j a : P}
include p

theorem unc_eq (h : i ≠ j) : #(unc C i j) = e C r i j * 3 := by
  have := p.unc_card h
  rw [p.nr] at this
  rw [e, Nat.sub_mul]
  omega

theorem unc_sub (hij : i ≠ j) : unc C i j ⊆ (N C r i).erase j := by
  intro a ha
  have hn : a ≠ j ∧ a ≠ i := by simp [unc] at ha; tauto
  have h' : j ∈ unc C i a := by
    simp [unc,mem_pair] at ha ⊢
    grind
  have := card_pos.mpr ⟨j,h'⟩
  rw [p.unc_eq hn.2.symm] at this
  exact mem_erase.mpr ⟨hn.1,mem_N.mpr ⟨hn.2,(Nat.pos_of_mul_pos_right this)⟩⟩

theorem weighted (i : P) : (∑ j ∈ N C r i, e C r i j) + #(row C i)*(3+1) = m*(3+1)+6 := by
  have eq : ∑ j ∈ univ.erase i, #(pair C i j) = #(row C i)*(3+1) := by
    have aux (j : P) : #(pair C i j) = ∑ A ∈ row C i, if j ∈ A then 1 else 0 := by simp [pair,row]
    simp only [aux]
    rw [sum_comm]
    calc
      _ = ∑ _A ∈ row C i, (3+1) := by
        apply sum_congr rfl
        intro A hA
        obtain ⟨hc,hi⟩ := mem_filter.mp hA
        have he : univ.erase i ∩ A = A.erase i := by ext; simp
        simp [he,card_erase_of_mem hi,p.size A hc]
      _ = _ := by simp
  rw [← eq,← p.mr,N,sum_filter,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ univ.erase i, r := by
      apply sum_congr rfl
      intro j hj
      have := p.pair_le (mem_erase.mp hj).1.symm
      unfold e; split <;> omega
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,p.points,smul_eq_mul]

omit p in
theorem degree_le (i : P) : #(N C r i) ≤ ∑ j ∈ N C r i, e C r i j := by
  simpa using sum_le_sum (f := fun _ => 1) (g := e C r i) (s := N C r i) (fun j hj => (mem_N.mp hj).2 : ∀ j ∈ N C r i, 1 ≤ e C r i j)

theorem big (h : j ∈ N C r i) : 3 * e C r i j < #(N C r i) := by
  have le := card_le_card (p.unc_sub (mem_N.mp h).1.symm)
  rw [p.unc_eq (mem_N.mp h).1.symm,card_erase_of_mem h] at le
  have := (mem_N.mp h).2; omega

theorem row_le (i : P) : #(row C i) ≤ m := by
  have eq := p.weighted i
  by_cases h : (N C r i).Nonempty
  · obtain ⟨j,hj⟩ := h
    have := p.big hj; have := (mem_N.mp hj).2; have := degree_le (C := C) (r := r) i
    omega
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at eq; omega

theorem wt (i : P) : ∑ j ∈ N C r i, e C r i j = d C m i * 4 + 6 := by
  unfold d; have := p.weighted i; have := p.row_le i; omega

theorem total : (∑ i, d C m i) + #C*(3+2) = n*m := by
  have eq : ∑ i, #(row C i) = #C*(3+2) := by
    have aux (i : P) : #(row C i) = ∑ A ∈ C, if i ∈ A then 1 else 0 := by simp [row]
    simp only [aux]
    rw [sum_comm]
    calc
      _ = ∑ _A ∈ C, (3+2) := sum_congr rfl (fun A hA => by simp [p.size A hA])
      _ = _ := by simp
  rw [← eq,← sum_add_distrib]
  calc
    _ = ∑ _ : P, m := sum_congr rfl (fun i _ => Nat.sub_add_cancel (p.row_le i))
    _ = _ := by simp [p.points]

end Pack
end Tri
open Finset
namespace Tri
variable {P : Type} [DecidableEq P] [Fintype P]
variable {n r m : ℕ} {C : Finset (Finset P)}

theorem usym {a b c : P} (h : b ≠ c) : a ∈ unc C b c → b ∈ unc C a c := by
  simp [unc,mem_pair]; grind

theorem uswap {a b c : P} : a ∈ unc C b c ↔ a ∈ unc C c b := by
  simp [unc,mem_pair]; grind

namespace Pack
variable (p : Pack C n 3 r m) {i j a : P}
include p

theorem unc_both (h : i ≠ j) : unc C i j ⊆ N C r i ∩ N C r j := by
  intro x hx
  exact mem_inter.mpr ⟨(mem_erase.mp (p.unc_sub h hx)).2,
    (mem_erase.mp (p.unc_sub h.symm (uswap.mp hx))).2⟩

theorem not_one (h : ∑ i, d C m i = 1) : False := by
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, d C m i ≠ 0 by omega)
  have sum := sum_erase_add univ (d C m) (mem_univ z)
  have h0 (a : P) (ha : a ≠ z) : d C m a = 0 := by
    have := single_le_sum (f := d C m) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ha,mem_univ a⟩)
    omega
  have hz' : d C m z = 1 := by omega
  have one' (i j : P) (hij : j ∈ N C r i) (hi : i ≠ z) : e C r i j = 1 := by
    have := p.big hij; have := degree_le (C := C) (r := r) i
    have := p.wt i; have := (mem_N.mp hij).2; have := h0 i hi
    omega
  have one (i j : P) (hij : j ∈ N C r i) : e C r i j = 1 := by
    by_cases hi : i = z
    · subst i
      have := one' j z (n_symm hij) (mem_N.mp hij).1
      simpa [e,pair_symm C z j] using this
    exact one' i j hij hi
  have deg (i : P) : #(N C r i) = d C m i * 4 + 6 := by
    rw [← p.wt, sum_congr rfl (one i)]; simp
  have uc (i j : P) (hij : i ∈ N C r j) : #(unc C j i) = 3 := by
    rw [p.unc_eq (mem_N.mp hij).1.symm,one j i hij]
  have g : High.Graph (N C r) (unc C z) z := by
    refine ⟨fun a t => (mem_N.mp t).1 rfl,n_symm,by rw [deg,hz'],?_,?_,?_,?_,?_,?_⟩
    · intro a ha; rw [deg,h0 a ha]
    · intro a b hab
      rw [← uc b a (n_symm hab)]
      exact card_le_card (p.unc_both (mem_N.mp hab).1)
    · intro a b hb h
      exact uswap.mp (usym (mem_N.mp hb).1 (uswap.mp h))
    · intro a ha; exact p.unc_both (mem_N.mp ha).1.symm
    · intro a ha; exact uc a z ha
    · intro a b _ _ hab hn
      rw [← uc b a (n_symm hab)]
      apply card_le_card
      intro x hx
      exact mem_erase.mpr ⟨by intro he; subst x; exact hn (usym (mem_N.mp hab).1 hx),p.unc_both (mem_N.mp hab).1 hx⟩
  exact g.impossible
end Pack
end Tri
open Finset Tri

namespace LiftTri

def Bound (n w k b : ℕ) := ∀ {P : Type} [DecidableEq P] [Fintype P], Fintype.card P = n →
  ∀ C : Finset (Finset P), (∀ A ∈ C, #A = w) →
    (∀ A ∈ C, ∀ B ∈ C, A ≠ B → #(A ∩ B) + k ≤ w) → #C ≤ b

theorem cw {n w k b : ℕ} (h : Bound n w k b) : CWBounds.UpperBound n (2*k) w b := by
  intro C code
  apply h (Fintype.card_fin _) C code.1
  intro A ha B hb hn
  have := code.1 A ha; have := code.1 B hb; have := code.2 A ha B hb hn
  have := card_union_le (A \ B) (B \ A)
  have := card_sdiff_add_card_inter A B
  have he := card_sdiff_add_card_inter B A
  rw [inter_comm] at he
  omega

theorem step {n w k b : ℕ} (h : Bound n w k b) : Bound (n+1) (w+1) k ((n+1)*b/(w+1)) := by
  intro P d f hn C size linear
  have one (i : P) : #{A ∈ C | i ∈ A} ≤ b := by
    let Q := {j : P // j ≠ i}
    have hQ : Fintype.card Q = n := by
      simp [Q,Ne,Fintype.card_subtype_compl,hn]
    let S := C.filter (i ∈ ·)
    let r := Finset.subtype (fun j => j ≠ i)
    have hc (A : Finset P) (ha : i ∈ A) : #(r A) = #A - 1 := by
      have he : A.filter (fun j => j ≠ i) = A.erase i := by ext; simp [and_comm]
      rw [show #(r A) = _ from card_subtype _ _,he,card_erase_of_mem ha]
    have inj : Set.InjOn r ↑S := by
      intro A hA B hB he
      ext j
      by_cases hj : j = i
      · subst j; exact iff_of_true (mem_filter.mp hA).2 (mem_filter.mp hB).2
      simpa [r] using (show (⟨j,hj⟩ : Q) ∈ r A ↔ (⟨j,hj⟩ : Q) ∈ r B by rw [he])
    change #S ≤ b
    rw [← card_image_of_injOn inj]
    apply h hQ
    · intro a ha
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨hA,hi⟩ := mem_filter.mp hA
      rw [hc A hi,size A hA]; omega
    · intro a ha a' ha' hn
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha'
      obtain ⟨hA,hi⟩ := mem_filter.mp hA
      obtain ⟨hB,hj⟩ := mem_filter.mp hB
      have hi' := mem_inter.mpr ⟨hi,hj⟩
      have he : r A ∩ r B = r (A ∩ B) := by ext; simp [r]
      rw [he,hc _ hi']
      have := linear A hA B hB (fun he => hn (congrArg r he))
      have := card_pos.mpr ⟨i,hi'⟩
      omega
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  calc
    _ = ∑ A ∈ C, ∑ i : P, if i ∈ A then 1 else 0 := by simp [sum_congr rfl (fun A hA => size A hA)]
    _ = ∑ i : P, #{A ∈ C | i ∈ A} := by rw [sum_comm]; simp
    _ ≤ ∑ _ : P, b := sum_le_sum (fun i _ => one i)
    _ = _ := by simp [hn]

end LiftTri

open Finset Tri LiftTri

theorem base : Bound 23 5 3 169 := by
  intro P inst f hn C size linear
  have p : Pack C 23 3 7 37 := by
    refine ⟨hn, by decide, rfl, rfl, size, ?_⟩
    intro A ha B hb h
    have := linear A ha B hb h
    omega
  by_contra h
  have ht := p.total
  exact p.not_one (by omega)

theorem solution : CWBounds.UpperBound 27 6 9 23535 := cw (step (step (step (step base))))

#print axioms solution
