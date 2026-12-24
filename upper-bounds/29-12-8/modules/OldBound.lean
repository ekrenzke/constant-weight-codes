import Two29
import Four29
import Double29
import Corner29
import Finish29
import Pick29
open Finset CWBounds
namespace K8

private theorem reverseDuo {C : Fam} {u v : Word} (a : Duo C u v) : Duo C v u := by
  refine ⟨a.hv,a.hu,?_⟩
  rw [show D v u = D u v from by simp [D,dot,cap,inter_comm v u,eq_comm (a := v)],a.d]

private theorem diff {C : Fam} {x : P} (o : One C x) {u v s t : Word} (a : Duo C u v)
    (b : Duo C s t) (su : s ≠ u) : t ≠ v := by
  rintro rfl
  have e := reverseDuo a
  have h := (splitLow o e.hu e.hv e.d).2.2.1 s b.hu su
  exact (by decide : (2:ℤ) ≠ 0) ((reverseDuo b).d.symm.trans h)

private theorem oneFull {C : Fam} {x : P} (o : One C x) : False := by
  obtain ⟨u,v,s,t,a,b,su,sv⟩ := double o
  have tv := diff o a b su
  have tu := diff o (reverseDuo a) b sv
  obtain ⟨y,y1,y2,hy,pos⟩ := pick o a b su sv (Core.bound o)
  have contradiction {i j k l : Word} (e : Duo C i j) (f : Duo C k l)
      (ki : k ≠ i) (yi : y ∈ i) (yk : y ∈ k) : False := by
    obtain ⟨h,g⟩ := Core.center o hy e f (diff o e f ki).symm yi yk pos
    have := finish o hy e f ki yi yk h g
    omega
  rcases mem_union.mp y1 with yu|yv <;> rcases mem_union.mp y2 with ys|yt
  · exact contradiction a b su yu ys
  · exact contradiction a (reverseDuo b) tu yu yt
  · exact contradiction (reverseDuo a) b sv yv ys
  · exact contradiction (reverseDuo a) (reverseDuo b) tv yv yt

private theorem exclude25 {C : Fam} (h : IsCode 29 12 8 C) (hc : C.card = 25) : False := by
  by_cases hf : ∃ x, loss C x = 0
  · obtain ⟨x,hx⟩ := hf
    refine oneFull (C := C) (x := x) ⟨h,hc,hx,?_⟩
    exact fun y ne hy => imposs h hc x y ne.symm hx hy
  push Not at hf
  obtain ⟨x,hx⟩ := noFull h hc hf
  exact loss4 h hc hf hx
end K8

theorem solution : CWBounds.UpperBound 29 12 8 24 := by
  intro C h
  by_contra! hc
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (show 25 ≤ C.card from hc)
  exact K8.exclude25 (C := S) ⟨fun u hu => h.1 u (sub hu),
    fun u hu v hv => h.2 u (sub hu) v (sub hv)⟩ size

#print axioms solution
