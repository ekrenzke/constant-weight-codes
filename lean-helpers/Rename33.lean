import Dual33
open Finset
namespace P33

def cellPerm (r c : Equiv.Perm F) := Equiv.prodCongr r c

def setPerm (r c : Equiv.Perm F) : Finset Cell ↪ Finset Cell :=
  ⟨map (cellPerm r c).toEmbedding, map_injective _⟩

def Dual.rename (D : Dual) (r c : Equiv.Perm F) : Dual where
  miss := D.miss.map (cellPerm r c).toEmbedding
  j := c D.j
  S := D.S.map (setPerm r c)
  B := D.B.map (setPerm r c)
  count := by simpa only [card_map] using D.count
  size := by simpa only [card_map] using D.size
  six := by simpa only [card_map] using D.six
  many := by simpa only [card_map] using D.many
  rows := by
    intro i
    obtain ⟨j,h⟩ := D.rows (r.symm i)
    exact ⟨c j, mem_map.mpr ⟨_,h,Prod.ext (r.apply_symm_apply i) rfl⟩⟩
  cols := by
    intro j
    obtain ⟨i,h⟩ := D.cols (c.symm j)
    exact ⟨r i, mem_map.mpr ⟨_,h,Prod.ext rfl (c.apply_symm_apply j)⟩⟩
  twice := by
    rw [card_map]
    intro h
    obtain ⟨i,j,hn,hi,hj⟩ := D.twice h
    exact ⟨r i,r j, r.injective.ne hn, mem_map.mpr ⟨_,hi,rfl⟩,mem_map.mpr ⟨_,hj,rfl⟩⟩
  full := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hs
    exact (card_map _).trans (D.full t ht)
  part := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hs
    refine ⟨(card_map _).trans (D.part t ht).1, ?_⟩
    intro x h
    obtain ⟨⟨u,v⟩,huv,h⟩ := mem_map.mp h
    have : v = D.j := c.injective (congrArg Prod.snd h)
    subst v
    exact (D.part t ht).2 u huv
  ok := by
    rw [← map_union]
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hs
    obtain ⟨hd,hx,hy⟩ := D.ok t ht
    refine ⟨(disjoint_map _).mpr hd, ?_, ?_⟩
    · intro x h y k e
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp k
      exact congrArg _ (hx hu hv (r.injective e))
    · intro x h y k e
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp k
      exact congrArg _ (hy hu hv (c.injective e))
  lin := by
    rw [← map_union]
    intro s hs t ht hn
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ht
    change ((u.map (cellPerm r c).toEmbedding) ∩ v.map (cellPerm r c).toEmbedding).card ≤ 1
    rw [← map_inter,card_map]
    exact D.lin u hu v hv (fun h => hn (h ▸ rfl))
  dis := by
    intro s hs t ht hn
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ht
    exact (disjoint_map _).mpr (D.dis u hu v hv (fun h => hn (h ▸ rfl)))

end P33
