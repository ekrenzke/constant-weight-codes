import Seed4
open CWBounds Finset Function SmallLeave
namespace Rook
set_option maxHeartbeats 4000000

def act4 (e : Equiv.Perm Y) : Word ↪ Word := ⟨map e.toEmbedding,map_injective _⟩

lemma act4_mem (e : Equiv.Perm Y) (w : Word) (x : Y) :
    x ∈ act4 e w ↔ e.symm x ∈ w := by
  change x ∈ w.map e.toEmbedding ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨y,m,rfl⟩;simpa
  · intro h; exact ⟨_,h,e.apply_symm_apply _⟩

lemma act4_ins (e : Equiv.Perm Y) (w : Word) (x : Y) :
    act4 e (insert x w) = insert (e x) (act4 e w) := map_insert _ _ _

lemma act4_inv (e : Equiv.Perm Y) (w : Word) : act4 e.symm (act4 e w) = w := by
  ext; simp [act4_mem]

lemma act4_card (e : Equiv.Perm Y) (w : Word) : (act4 e w).card = w.card := card_map _

lemma act4_code {C : Code} (e : Equiv.Perm Y) (hc : IsCode 23 8 6 C) : IsCode 23 8 6 (C.map (act4 e)) := by
  constructor
  · intro w hw
    obtain ⟨u,m,rfl⟩ := mem_map.mp hw
    exact (act4_card _ _).trans (hc.1 u m)
  intro u hu v hv ne
  obtain ⟨w,p,rfl⟩ := mem_map.mp hu
  obtain ⟨z,q,rfl⟩ := mem_map.mp hv
  have h : act4 e ((w \ z) ∪ (z \ w)) =
      (act4 e w \ act4 e z) ∪ (act4 e z \ act4 e w) := by ext;simp [act4_mem]
  rw [← h,act4_card]
  exact hc.2 w p z q (fun f => ne (congrArg _ f))

lemma seed4_init {C : Code} {x : Y} (hc : IsCode 23 8 6 C) (q : C.card = 78)
    (e : Equiv.Perm Y) (he : e 22 = x) (hs : ∀ w ∈ model4, insert x (w.map e.toEmbedding) ∈ C) :
    Seed4 (C.map (act4 e.symm)) := by
  refine ⟨act4_code _ hc, (card_map _).trans q, ?_⟩
  intro w m
  refine mem_map.mpr ⟨_,hs w m,?_⟩
  change act4 e.symm (insert x (act4 e w)) = _
  rw [act4_ins,act4_inv,← he,e.symm_apply_apply]

def good4 (e : Equiv.Perm Y) : Prop :=
  e 22 = 22 ∧ e 0 = 0 ∧ ∀ a ∈ model4, act4 e.symm a ∈ model4
def good4b (e : Equiv.Perm Y) : Prop :=
  e 22 = 22 ∧ e 0 = 0 ∧ (model4.filter fun w => act4 e.symm w ∉ model4) = ∅
instance (e : Equiv.Perm Y) : Decidable (good4b e) := by unfold good4b;infer_instance
lemma good4_ok {e : Equiv.Perm Y} (h : good4b e) : good4 e := by
  refine ⟨h.1,h.2.1,?_⟩
  intro w m
  by_contra a
  have v : w ∈ model4.filter fun w => act4 e.symm w ∉ model4 := mem_filter.mpr ⟨m,a⟩
  rw [h.2.2] at v
  exact notMem_empty _ v

lemma Seed4.move {C : Code} (hc : Seed4 C) (e : Equiv.Perm Y) (he : good4 e) :
    Seed4 (C.map (act4 e)) := by
  refine ⟨act4_code _ hc.hc, (card_map _).trans hc.q, ?_⟩
  intro w m
  refine mem_map.mpr ⟨_,hc.line _ (he.2.2 _ m),?_⟩
  rw [act4_ins,he.1]
  exact congrArg _ (act4_inv e.symm w)

lemma maximal4 {C : Code} (hc : Seed4 C) : ∃ (D : Code) (w : Word), Seed4 D ∧
    w ∈ outer4 D ∧ 0 ∈ w ∧ ∀ e, good4 e → mask (act4 e w) ≤ mask w := by
  classical
  let s := univ.filter (fun w : Word => ∃ D, Seed4 D ∧ w ∈ outer4 D ∧ 0 ∈ w)
  have sn : s.Nonempty := by
    obtain ⟨w,m,h⟩ := hc.exists
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,C,hc,m,h⟩⟩
  obtain ⟨w,hw,mx⟩ := exists_max_image s mask sn
  obtain ⟨D,hs,m,h⟩ := (mem_filter.mp hw).2
  refine ⟨D,w,hs,m,h,?_⟩
  intro e he
  apply mx
  refine mem_filter.mpr ⟨mem_univ _,_,hs.move e he, mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_map.mpr ⟨_,(mem_filter.mp m).1,rfl⟩
  · rw [act4_mem,show e.symm 22 = 22 from (e.symm_apply_eq.mpr he.1.symm)]
    exact (mem_filter.mp m).2
  · rw [act4_mem,show e.symm 0 = 0 from (e.symm_apply_eq.mpr he.2.1.symm)]
    exact h
end Rook
