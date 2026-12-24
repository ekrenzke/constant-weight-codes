import DualSplit24
import Cut85

namespace Rook
open Finset SmallLeave

namespace Cover24

/-- Each extra covering row has a guard mask, a weight and an explicit list
of arcs with bounded packing number. The guard may only lower the score. -/
abbrev Cuts85 := List (ℕ × ℕ × ℕ × List ℕ)

def valid85 (cs : Cuts85) := cs.all fun c => cutOK85 c.2.2.1 c.2.2.2

def bonus85 (a : ℕ) : Cuts85 → ℕ
  | [] => 0
  | (t,c,_k,q)::cs => (if t &&& a == t && q.contains a then c else 0) + bonus85 a cs

def extraCost85 : Cuts85 → ℕ
  | [] => 0
  | (_,c,k,_)::cs => k*c + extraCost85 cs

def GoodCuts85 (cs : Cuts85) : Prop := ∀ {L C : Code}, Arc85 L C →
  ∀ c ∈ cs, (C.filter fun w => c.2.2.2.contains (mask w)).card ≤ c.2.2.1

theorem goodOfValid85 {cs : Cuts85} (ok : valid85 cs = true) : GoodCuts85 cs := by
  intro L C h c hc
  exact cut85 h _ _ (List.all_eq_true.mp ok c hc)

private theorem bonus85_le {L C : Code} (h : Arc85 L C) (cs : Cuts85) (ok : GoodCuts85 cs) :
    (∑ w ∈ C, bonus85 (mask w) cs) ≤ extraCost85 cs := by
  induction cs with
  | nil => simp [bonus85, extraCost85]
  | cons x cs ih =>
    obtain ⟨t,c,k,q⟩ := x

    simp only [bonus85, extraCost85, sum_add_distrib]
    refine Nat.add_le_add ?_ (ih (fun h c hc => ok h c (List.mem_cons_of_mem _ hc)))
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right c ?_
    refine le_trans (card_le_card ?_) (ok h (t,c,k,q) (List.mem_cons_self ..))
    intro w hw
    obtain ⟨hw,ht⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw, (Bool.and_eq_true _ _ |>.mp ht).2⟩

theorem sound85 {L C : Code} {arcs : List ℕ} (h : Arc85 L C)
    (ha : ∀ w ∈ C, mask w ∈ arcs) (scale : ℕ) (d : Cover24) (cs : Cuts85)
    (cv : GoodCuts85 cs)
    (cost : lpCost (lpCap24 L) d.coeff + extraCost85 cs < scale * 63)
    (ok : arcs.all (fun a => decide (scale ≤ d.score a + bonus85 a cs)) = true) : False := by
  have hcap : ∀ t : ℕ, (C.filter fun w => t &&& mask w = t).card ≤ lpCap24 L t := by
    intro t
    have le : (C.filter fun w => t &&& mask w = t).card ≤ deg C (bits24 t) := by
      apply card_le_card
      intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hw,?_⟩
      intro x hx
      have b : t.testBit x.val = true := (mem_filter.mp hx).2
      rw [← he,Nat.testBit_and] at b
      exact (bit_mask _ _).mp (Bool.and_eq_true _ _ |>.mp b).2
    refine le.trans ?_
    unfold lpCap24
    generalize bits24 t = T
    dsimp only
    split
    · next hc => obtain ⟨x,rfl⟩ := card_eq_one.mp hc; have := h.one x; omega
    split
    · next hc => obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc; have := h.two x y hxy; omega
    split
    · exact h.three T (by assumption)
    · exact (card_filter_le ..).trans (by rw [h.card]; decide)
  simp only [List.all_eq_true, decide_eq_true_eq] at ok
  have lo : (∑ _w ∈ C, scale) ≤ ∑ w ∈ C, (lpScore (mask w) d.coeff + bonus85 (mask w) cs) :=
    sum_le_sum fun w hw => (ok _ (ha w hw)).trans (Nat.add_le_add_right (lower _ d) _)
  rw [sum_const, smul_eq_mul, h.card, Nat.mul_comm, sum_add_distrib] at lo
  exact cost.not_ge (lo.trans (Nat.add_le_add (lpCost_bound hcap d.coeff) (bonus85_le h cs cv)))

end Cover24
end Rook
