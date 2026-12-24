import Sym4
import Dual4_0
import Dual4_1
open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
lemma lp4_ok {s : ℕ} (h : s ∈ reps4) : ∃ d c, lpCheck arcs4 (lpCap4 s) 55 d c = true := by
  simp only [reps4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,check4_0⟩
  · exact ⟨_,_,check4_1⟩
  · exact ⟨_,_,check4_2⟩
  · exact ⟨_,_,check4_3⟩
  · exact ⟨_,_,check4_4⟩
  · exact ⟨_,_,check4_5⟩
  · exact ⟨_,_,check4_6⟩
  · exact ⟨_,_,check4_7⟩
theorem noSeed4 {C : Code} (hc : Seed4 C) : False := by
  obtain ⟨D,w,hd,m,s⟩ := seed4_rep hc
  obtain ⟨d,c,chk⟩ := lp4_ok s
  have t := lpSound (fun u hu => hd.arc (mem_of_mem_erase hu)) (hd.residual m) chk
  have := hd.large m
  omega

theorem noCanon4 {C : Code} {x : Y} (hc : IsCode 23 8 6 C) (q : C.card = 78)
    (h : ∃ e : Equiv.Perm Y, e 22 = x ∧ ∀ w ∈ model4, insert x (w.map e.toEmbedding) ∈ C) : False := by
  obtain ⟨e,h,r⟩ := h
  exact noSeed4 (seed4_init hc q e h r)
#print axioms noCanon4
end Rook
