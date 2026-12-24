import Dis4
import Proto4
namespace Rook.Base4
open Finset
variable (P : Base4)

def fiber4 (i : Y) : Word := P.H.filter (P.miss · = i)

theorem fcard4 (i : Y) (hi : i ∈ P.A) : (P.fiber4 i).card = 3 := P.ma i hi

private theorem single4 (i : Y) (hi : i ∈ P.A) :
    ∃ W ∈ P.line, i ∈ W ∧ P.b ∉ W := by
  obtain ⟨W,hw,h⟩ := exists_mem_notMem_of_card_lt_card (lt_of_eq_of_lt
    P.db (show 3 < (P.line.filter (i ∈ ·)).card by rw [P.da i hi]; decide))
  obtain ⟨hw,hiw⟩ := mem_filter.mp hw
  exact ⟨W,hw,hiw,fun hb => h (mem_filter.mpr ⟨hw,hb⟩)⟩

/-- Take a line with only one low point i. A disjoint line must be
formed by b, another low point j, and exactly those highs missing i. -/
theorem paired4 (i : Y) (hi : i ∈ P.A) :
    ∃ j ∈ P.A, i ≠ j ∧ insert P.b (insert j (P.fiber4 i)) ∈ P.line := by
  obtain ⟨W,hw,hiw,hbw⟩ := P.single4 i hi
  have hp : 0 < (W ∩ P.A).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨hiw,hi⟩⟩
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (P.line.filter (Disjoint W ·)).card by
    rw [P.away4 W hw]; omega)
  obtain ⟨ht,hd⟩ := mem_filter.mp ht
  have sub : T ⊆ insert P.b ((T ∩ P.A) ∪ P.fiber4 i) := by
    intro z hz
    rcases mem_insert.mp (P.sub T ht hz) with e|g
    · exact mem_insert.mpr (.inl e)
    apply mem_insert_of_mem
    rcases mem_union.mp g with ha|hu
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hz,ha⟩))
    have hm := P.miss4 ht hw hd.symm hu hz
    have ha := (mem_insert.mp (P.ml z hu)).resolve_left (fun e => hbw (e ▸ hm))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hu,P.aa hw hm hiw ha hi⟩))
  have ht5 := P.size T ht
  have hc := card_le_card sub
  have hc' := P.fcard4 i hi
  obtain ⟨j,hj⟩ : (T ∩ P.A).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, empty_union] at hc
    have := card_insert_le P.b (P.fiber4 i)
    omega
  obtain ⟨hjt,hja⟩ := mem_inter.mp hj
  have eq : T ∩ P.A = {j} := by
    ext y
    exact ⟨fun hy => mem_singleton.mpr (P.aa ht (mem_inter.mp hy).1 hjt (mem_inter.mp hy).2 hja),
      fun hy => (mem_singleton.mp hy).symm ▸ mem_inter.mpr ⟨hjt,hja⟩⟩
  rw [eq,singleton_union] at sub
  have e := eq_of_subset_of_card_le sub (by
    have := card_insert_le P.b (insert j (P.fiber4 i))
    have := card_insert_le j (P.fiber4 i)
    omega)
  exact ⟨j,hja,fun h => disjoint_left.mp hd hiw (h.symm ▸ hjt),e ▸ ht⟩

theorem pair_inj4 {i j k : Y} (hi : i ∈ P.A) (hj : j ∈ P.A)
    (h : insert P.b (insert j (P.fiber4 i)) ∈ P.line)
    (g : insert P.b (insert j (P.fiber4 k)) ∈ P.line) : i = k := by
  have ne : P.b ≠ j := fun e => P.ba (e.symm ▸ hj)
  have e := P.uniq h g (mem_insert_self ..) (mem_insert_self ..)
    (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_of_mem (mem_insert_self ..)) ne
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (P.fiber4 i).card by rw [P.fcard4 i hi]; decide)
  have hm : z ∈ insert P.b (insert j (P.fiber4 k)) := by
    rw [← e]; exact mem_insert_of_mem (mem_insert_of_mem hz)
  obtain ⟨hu,he⟩ := mem_filter.mp hz
  have hn : z ≠ P.b := fun t => P.bh (t ▸ hu)
  have hn' : z ≠ j := fun t => disjoint_left.mp P.ah hj (t ▸ hu)
  simp only [mem_insert,hn,hn',false_or] at hm
  exact he.symm.trans (mem_filter.mp hm).2

/-- Orient the induced derangement of the three low points. -/
theorem orient4 : ∃ a : Fin 3 → Y, (∀ i, a i ∈ P.A) ∧ Function.Injective a ∧
    (∀ x ∈ P.A, ∀ i, x = a i ∨ x = a (i+1) ∨ x = a (i+2)) ∧
    ∀ i, insert P.b (insert (a (i+1)) (P.fiber4 (a (i+2)))) ∈ P.line := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.A.card by rw [P.a3]; decide)
  obtain ⟨y,hy,hxy,h1⟩ := P.paired4 x hx
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Word).card < P.A.card by simp [hxy,P.a3])
  simp only [mem_insert,mem_singleton,not_or] at hzn
  have hxz := Ne.symm hzn.1
  have hyz := Ne.symm hzn.2
  have all : P.A = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hx,hy,hz]
    · rw [P.a3,(card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩)]
  obtain ⟨v,hv,hzv,h2⟩ := P.paired4 z hz
  have ev : v = x := by
    rw [all,mem_insert,mem_insert,mem_singleton] at hv
    rcases hv with e|e|e
    · exact e
    · subst v; exact False.elim (hxz (P.pair_inj4 hx hy h1 h2))
    · exact False.elim (hzv e.symm)
  subst v
  obtain ⟨u,hu,hyu,h3⟩ := P.paired4 y hy
  have eu : u = z := by
    rw [all,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with e|e|e
    · subst u; exact False.elim (hyz (P.pair_inj4 hy hx h3 h2))
    · exact False.elim (hyu e.symm)
    · exact e
  subst u
  refine ⟨![x,z,y],?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact hx
    · exact hz
    · exact hy
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm]
  · intro t ht i
    rw [all,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  · intro i; fin_cases i
    · exact h3
    · exact h1
    · exact h2

/-- Every u missing z already meets b and y in their joint line.
The line through u and x can meet neither the remaining highs missing z,
nor those missing y (which already met x). -/
theorem apart4 {x y z u : Y} (hx : x ∈ P.A) (hy : y ∈ P.A)
    (hall : ∀ t ∈ P.A, t = x ∨ t = y ∨ t = z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (lx : insert P.b (insert x (P.fiber4 y)) ∈ P.line)
    (ly : insert P.b (insert y (P.fiber4 z)) ∈ P.line)
    (hu : u ∈ P.fiber4 z) :
    ∃ V : Word, insert x (insert u V) ∈ P.line ∧ V.card = 3 ∧ V ⊆ P.fiber4 P.b := by
  have hu' := mem_filter.mp hu
  have nub : u ≠ P.b := fun e => P.bh (e ▸ hu'.1)
  have nux : u ≠ x := fun e => disjoint_left.mp P.ah hx (e ▸ hu'.1)
  obtain ⟨T,ht,tx,tu⟩ := (P.hit u hu'.1 x (mem_insert_of_mem hx)).mpr
    (fun e => hxz (e.symm.trans hu'.2))
  have n1 : T ≠ insert P.b (insert x (P.fiber4 y)) := by
    intro e
    rw [e,mem_insert,mem_insert] at tu
    exact hyz ((mem_filter.mp ((tu.resolve_left nub).resolve_left nux)).2.symm.trans hu'.2)
  have n2 : T ≠ insert P.b (insert y (P.fiber4 z)) := by
    intro e
    exact hxy (P.aa ht tx (by rw [e]; simp) hx hy)
  have nb : P.b ∉ T := fun tb => n1 (P.uniq ht lx tx (by simp) tb (by simp)
    (fun e => P.ba (e ▸ hx)))
  refine ⟨(T.erase x).erase u, ?_, ?_, ?_⟩
  · rw [insert_erase (mem_erase.mpr ⟨nux,tu⟩),insert_erase tx]; exact ht
  · rw [card_erase_of_mem (mem_erase.mpr ⟨nux,tu⟩),card_erase_of_mem tx,P.size T ht]
  · intro v hv
    obtain ⟨nvu,hv⟩ := mem_erase.mp hv
    obtain ⟨nvx,tv⟩ := mem_erase.mp hv
    have vh : v ∈ P.H := by
      rcases mem_insert.mp (P.sub T ht tv) with e|h
      · exact False.elim (nb (e ▸ tv))
      exact (mem_union.mp h).resolve_left (fun ha => nvx (P.aa ht tv tx ha hx))
    refine mem_filter.mpr ⟨vh,?_⟩
    rcases mem_insert.mp (P.ml v vh) with e|ha
    · exact e
    rcases hall _ ha with e|e|e
    · exact False.elim (((P.hit v vh x (mem_insert_of_mem hx)).mp ⟨T,ht,tx,tv⟩) e)
    · exact False.elim (n1 (P.uniq ht lx tv
        (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨vh,e⟩))) tx (by simp) nvx))
    · exact False.elim (n2 (P.uniq ht ly tv
        (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨vh,e⟩))) tu
        (mem_insert_of_mem (mem_insert_of_mem hu)) nvu))

private theorem triples4 (x : Y) (hx : x ∈ P.A) :
    ∃ u : Fin 3 → Y, (∀ t, u t ∈ P.fiber4 x) ∧ Function.Injective u ∧
      P.fiber4 x = {u 0,u 1,u 2} := by
  obtain ⟨i,j,k,hij,hik,hjk,h⟩ := card_eq_three.mp (P.fcard4 x hx)
  refine ⟨![i,j,k], ?_, ?_, h⟩
  · intro t; fin_cases t <;> simp [h]
  · intro s t; fin_cases s <;> fin_cases t <;> simp [hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
end Rook.Base4

namespace Rook
open Finset

theorem proto4 (P : Base4) : Nonempty (Proto4 P) := by
  obtain ⟨a,am,ai,ha,hl⟩ := P.orient4
  choose u um ui ue using fun i : Fin 3 => P.triples4 _ (am (i+2))
  have aux (i t : Fin 3) : ∃ V : Word, insert (a i) (insert (u i t) V) ∈ P.line ∧
      V.card = 3 ∧ V ⊆ P.fiber4 P.b := by
    refine P.apart4 (am i) (am (i+1)) (fun z hz => ha z hz i)
      (ai.ne ?_) (ai.ne ?_) (ai.ne ?_) ?_ (hl i) (um i t)
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · have h := hl (i+2)
      rw [show i + 2 + 1 = i by fin_cases i <;> decide,
        show i + 2 + 2 = i + 1 by fin_cases i <;> decide] at h
      exact h
  choose part rowA pc ps using aux
  refine ⟨⟨a,u,P.fiber4 P.b,part,am,fun i t => (mem_filter.mp (um i t)).1,
    fun z hz => (mem_filter.mp hz).1,ai,?_,P.mb,?_,?_,rowA,pc,ps⟩⟩
  · intro i j k l h
    have hh := (mem_filter.mp (um i j)).2
    rw [h,(mem_filter.mp (um k l)).2] at hh
    have e : k = i := add_right_cancel (ai hh)
    subst k
    exact ⟨rfl,ui i h⟩
  · intro i j h
    have hh := (mem_filter.mp (um i j)).2
    rw [(mem_filter.mp h).2] at hh
    exact P.ba (hh.symm ▸ am (i+2))
  · intro i
    have h := hl i
    rw [ue i] at h
    exact h
end Rook
#print axioms Rook.proto4
