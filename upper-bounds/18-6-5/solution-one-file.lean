import CWBounds
import Mathlib

section
-- Global18

open Finset
namespace Count18
abbrev P := Fin 18
abbrev Code := Finset (Finset P)
def deg (C : Code) (a : P) := (C.filter fun x => a ∈ x).card
def pair (C : Code) (a b : P) := (C.filter fun x => a ∈ x ∧ b ∈ x).card
def tri (C : Code) (a b c : P) := (C.filter fun x => a ∈ x ∧ b ∈ x ∧ c ∈ x).card
variable (C : Code) (h : CWBounds.IsCode 18 6 5 C)

include h
theorem deg_sum : ∑ a, deg C a = 5 * C.card := by
  have eq (a : P) : deg C a = ∑ x ∈ C, if a ∈ x then 1 else 0 := by simp [deg]
  simp_rw [eq]
  rw [sum_comm]
  trans ∑ _x ∈ C, (5 : ℕ)
  · apply sum_congr rfl
    intro x hx
    simpa using h.1 x hx
  · simp [mul_comm]

theorem pair_sum (a : P) : ∑ b ∈ univ.erase a, pair C a b = 4 * deg C a := by
  have eq (b : P) : pair C a b = ∑ x ∈ C.filter (fun x => a ∈ x), if b ∈ x then 1 else 0 := by
    simp [pair, filter_filter]
  simp_rw [eq]
  rw [sum_comm]
  trans ∑ _x ∈ C.filter (fun x => a ∈ x), (4 : ℕ)
  · apply sum_congr rfl
    intro x hx
    obtain ⟨hx, ha⟩ := mem_filter.mp hx
    have eq' : ((univ.erase a).filter fun b => b ∈ x) = x.erase a := by ext; simp
    rw [sum_boole, eq', card_erase_of_mem ha, h.1 x hx]; rfl
  · simp [deg, mul_comm]

theorem tri_sum (a b : P) (hab : a ≠ b) :
    ∑ c ∈ (univ.erase a).erase b, tri C a b c = 3 * pair C a b := by
  have eq (c : P) : tri C a b c = ∑ x ∈ C.filter (fun x => a ∈ x ∧ b ∈ x), if c ∈ x then 1 else 0 := by
    simp [tri, filter_filter, and_assoc]
  simp_rw [eq]
  rw [sum_comm]
  trans ∑ _x ∈ C.filter (fun x => a ∈ x ∧ b ∈ x), (3 : ℕ)
  · apply sum_congr rfl
    intro x hx
    obtain ⟨hx, ha, hb⟩ := mem_filter.mp hx
    have eq' : (((univ.erase a).erase b).filter fun c => c ∈ x) = (x.erase a).erase b := by
      ext; simp [and_assoc]
    rw [sum_boole, eq', card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩),
      card_erase_of_mem ha, h.1 x hx]; rfl
  · simp [pair, mul_comm]

theorem tri_le (a b c : P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : tri C a b c ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, ax, bx, cx⟩ := mem_filter.mp hx
  obtain ⟨hy, ay, by', cy⟩ := mem_filter.mp hy
  by_contra hn
  have h1 : ({a,b,c} : Finset P) ⊆ x ∩ y := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl <;> simp_all
  have h2 : (x ∩ y).card ≥ 3 := by simpa [hab,hac,hbc] using card_le_card h1
  have q := h.2 x hx y hy hn
  have l := card_sdiff_add_card_inter x y
  have r := card_sdiff_add_card_inter y x
  rw [inter_comm y x] at r
  have := card_union_le (x \ y) (y \ x)
  rw [h.1 x hx] at l
  rw [h.1 y hy] at r
  omega

def miss (C : Code) (a b c : P) :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ tri C a b c = 0 then 1 else (0 : ℕ)
def mark (C : Code) (a b c : P) := if pair C a b = 5 then miss C a b c else 0

theorem miss_pair (a b : P) (hab : a ≠ b) :
    (∑ c, miss C a b c) + 3 * pair C a b = 16 := by
  rw [← tri_sum C h a b hab]
  have g : ∑ c, miss C a b c = ∑ c ∈ (univ.erase a).erase b, miss C a b c := by
    apply Eq.symm
    apply sum_subset (by exact subset_univ _)
    intro c _ hc
    simp at hc
    simp [miss]
    grind
  rw [g, ← sum_add_distrib]
  trans ∑ _c ∈ (univ.erase a).erase b, (1 : ℕ)
  · apply sum_congr rfl
    intro c hc
    simp at hc
    have hac := Ne.symm hc.2
    have hbc := Ne.symm hc.1
    have := tri_le C h a b c hab hac hbc
    simp [miss,hab,hac,hbc]
    split <;> omega
  · rw [sum_const, card_erase_of_mem (by simp [hab.symm]), card_erase_of_mem (mem_univ _)]
    simp [P]

theorem miss_deg (a : P) :
    (∑ b, ∑ c, miss C a b c) + 12 * deg C a = 272 := by
  have k := sum_congr (s₁ := univ.erase a) rfl
    (fun b hb => miss_pair C h a b (mem_erase.mp hb).1.symm)
  rw [sum_add_distrib, ← mul_sum, pair_sum C h, sum_const, card_erase_of_mem (mem_univ _)] at k
  have g : (∑ b ∈ univ.erase a, ∑ c, miss C a b c) = (∑ b, ∑ c, miss C a b c) := by
    simpa [miss] using sum_erase_add _ (fun b => ∑ c, miss C a b c) (mem_univ a)
  rw [g] at k
  norm_num [P] at k ⊢
  omega

theorem mark_deg (a : P) :
    4 * deg C a ≤ 68 + (∑ b, ∑ c, mark C a b c) := by
  have kp (b : P) (hb : b ∈ univ.erase a) : pair C a b ≤ 4 + (∑ c, mark C a b c) := by
    have ht := miss_pair C h a b (mem_erase.mp hb).1.symm
    by_cases h5 : pair C a b = 5
    · simp only [mark, ite_eq_left h5]; omega
    · omega
  have k := sum_le_sum kp
  rw [sum_add_distrib, pair_sum C h, sum_const, card_erase_of_mem (mem_univ _)] at k
  have g : (∑ b ∈ univ.erase a, ∑ c, mark C a b c) = (∑ b, ∑ c, mark C a b c) := by
    simpa [mark,miss] using sum_erase_add _ (fun b => ∑ c, mark C a b c) (mem_univ a)
  rw [g] at k
  simpa [P] using k

omit h in
theorem m12 (a b c : P) : miss C a b c = miss C b a c := by
  have ht : tri C a b c = tri C b a c := by simp [tri,and_left_comm]
  unfold miss
  rw [ht]
  grind

omit h in
theorem m23 (a b c : P) : miss C a b c = miss C a c b := by
  have ht : tri C a b c = tri C a c b := by simp [tri,and_comm]
  unfold miss
  rw [ht]
  grind

omit h in
theorem k12 (a b c : P) : mark C a b c = mark C b a c := by
  have hp : pair C a b = pair C b a := by simp [pair,and_comm]
  unfold mark
  rw [hp,m12]

omit h in
theorem local_bound (a : P) (_ha : 20 ≤ deg C a)
    (fail : ∀ b c : P, a ≠ b → a ≠ c → b ≠ c → pair C a b = 5 → pair C a c = 5 →
      tri C a b c ≠ 0) (b c : P) :
    mark C a b c + mark C a c b ≤ miss C a b c := by
  unfold mark
  rw [m23 C a c b]
  unfold miss
  specialize fail b c
  split_ifs <;> grind

theorem local_d (a : P) (ha : 20 ≤ deg C a)
    (fail : ∀ b c : P, a ≠ b → a ≠ c → b ≠ c → pair C a b = 5 → pair C a c = 5 →
      tri C a b c ≠ 0) : deg C a ≤ 20 := by
  have hk : (∑ b, ∑ c, (mark C a b c + mark C a c b)) ≤ (∑ b, ∑ c, miss C a b c) :=
    sum_le_sum (fun b _ => sum_le_sum fun c _ => local_bound C a ha fail b c)
  simp only [sum_add_distrib] at hk
  rw [sum_comm (f := fun b c => mark C a c b)] at hk
  have := miss_deg C h a
  have := mark_deg C h a
  omega

theorem regular (h72 : 72 ≤ C.card) (hd : ∀ a, deg C a ≤ 20) (a : P) : 20 ≤ deg C a := by
  by_contra! hn
  have hl : ∑ x, deg C x < ∑ _x : P, (20 : ℕ) :=
    sum_lt_sum (fun x _ => hd x) ⟨a,mem_univ _,hn⟩
  rw [deg_sum C h] at hl
  norm_num [P] at hl
  omega

omit h in
theorem no_marks (hh : ∀ a b c, mark C a b c + mark C a c b ≤ miss C a b c) (a b c : P) :
    mark C a b c + mark C a c b + mark C b c a ≤ miss C a b c := by
  have h1 := hh a b c
  have h2 := hh b a c
  have h3 := hh c a b
  rw [k12 C b a c,m12 C b a c] at h2
  rw [k12 C c a b,k12 C c b a,m12 C c a b,m23 C a c b] at h3
  have hm : miss C a b c ≤ 1 := by unfold miss; split <;> omega
  omega

theorem contradiction (hr : ∀ a, 20 ≤ deg C a)
    (hh : ∀ a b c, mark C a b c + mark C a c b ≤ miss C a b c) : False := by
  have hi : (∑ a, ∑ b, ∑ c, (mark C a b c + mark C a c b + mark C b c a)) ≤
      (∑ a, ∑ b, ∑ c, miss C a b c) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => no_marks C hh a b c
  simp only [sum_add_distrib] at hi
  have s1 (a : P) : (∑ b, ∑ c, mark C a c b) = (∑ b, ∑ c, mark C a b c) := sum_comm
  have s2 : (∑ a, ∑ b, ∑ c, mark C b c a) = (∑ a, ∑ b, ∑ c, mark C a b c) := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => s1 a
  simp_rw [s1,s2] at hi
  have lm (a : P) (_ha : a ∈ univ) : 12 ≤ (∑ b, ∑ c, mark C a b c) := by
    have := hr a
    have := mark_deg C h a
    omega
  have um (a : P) (_ha : a ∈ univ) : (∑ b, ∑ c, miss C a b c) ≤ 32 := by
    have := hr a
    have := miss_deg C h a
    omega
  have ll := sum_le_sum lm
  have uu := sum_le_sum um
  norm_num [P] at ll uu hi
  omega
end Count18

open Count18 in
theorem global18 (C : Finset (Finset (Fin 18))) (h : CWBounds.IsCode 18 6 5 C)
    (h72 : 72 ≤ C.card) :
    ∃ a b c : Fin 18, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (20 ≤ (C.filter (fun x => a ∈ x)).card) ∧
      (C.filter (fun x => a ∈ x ∧ b ∈ x)).card = 5 ∧
      (C.filter (fun x => a ∈ x ∧ c ∈ x)).card = 5 ∧ ∀ x ∈ C, a ∈ x → b ∈ x → c ∉ x := by
  by_contra hn
  have fail (a : P) (ha : 20 ≤ deg C a) (b c : P) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (pab : pair C a b = 5) (pac : pair C a c = 5) : tri C a b c ≠ 0 := by
    intro ht
    apply hn
    refine ⟨a,b,c,ab,ac,bc,ha,pab,pac,?_⟩
    intro x hx ax bx cx
    exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,ax,bx,cx⟩⟩) ht
  have hd (a : P) : deg C a ≤ 20 := by
    by_cases ha : 20 ≤ deg C a
    · exact local_d C h a ha (fail a ha)
    · omega
  have hr := regular C h h72 hd
  exact Count18.contradiction C h hr fun a => local_bound C a (hr a) (fail a (hr a))

end

section
-- Grid18

abbrev Ix18 := Fin 5
abbrev Sq18 := Ix18 × Ix18

def grid18 (s : ℕ) : Finset Sq18 := Finset.univ.filter fun p =>
  let i := p.1.val
  let j := p.2.val
  j ≠ i ∧ j ≠ (if i+1 = s then 0 else if i = 4 then s else i+1)

end

section
-- Reduce18


namespace Reduce18
open Finset
abbrev Pt := Fin 18
abbrev Block := Finset Pt
abbrev Code := Finset Block
variable {C : Code} {a b c : Pt}

lemma overlap (h : CWBounds.IsCode 18 6 5 C) {x y : Block}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) : (x ∩ y).card ≤ 2 := by
  have h₁ := h.2 x hx y hy hne
  have h₂ := card_union_le (x \ y) (y \ x)
  have h₃ := card_sdiff_add_card_inter x y
  have h₄ := card_sdiff_add_card_inter y x
  rw [inter_comm] at h₄
  rw [h.1 x hx] at h₃
  rw [h.1 y hy] at h₄
  omega

lemma triple (h : CWBounds.IsCode 18 6 5 C) {x y : Block}
    (hx : x ∈ C) (hy : y ∈ C) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (xa : a ∈ x) (xb : b ∈ x) (xc : c ∈ x) (ya : a ∈ y) (yb : b ∈ y) (yc : c ∈ y) : x = y := by
  by_contra hne
  have hsub : ({a,b,c} : Block) ⊆ x ∩ y := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> exact mem_inter.mpr (by constructor <;> assumption)
  have := (card_le_card hsub).trans (overlap h hx hy hne)
  simp [hab, hac, hbc] at this

def rest (a b c : Pt) : Block := univ \ {a,b,c}
@[simp] lemma rest_mem {z : Pt} : z ∈ rest a b c ↔ z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  simp [rest]

def pair (C : Code) (a b : Pt) := C.filter (fun x => a ∈ x ∧ b ∈ x)

/- Label points by their unique block through a,b. -/
lemma label (h : CWBounds.IsCode 18 6 5 C) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h5 : (pair C a b).card = 5) (miss : ∀ x ∈ C, a ∈ x → b ∈ x → c ∉ x) :
    ∃ f : Pt → Ix18,
      (∀ i, ((rest a b c).filter (fun z => f z = i)).card = 3) ∧
      ∀ z ∈ rest a b c, ∀ w ∈ rest a b c, f z = f w →
        ∃ x ∈ C, a ∈ x ∧ b ∈ x ∧ c ∉ x ∧ z ∈ x ∧ w ∈ x := by
  let P := pair C a b
  let t := fun x : Block => (x.erase a).erase b
  have desc : ∀ x ∈ P, x ∈ C ∧ a ∈ x ∧ b ∈ x := fun _ hx => (mem_filter.mp hx)
  have tc : ∀ x ∈ P, (t x).card = 3 := by
    intro x hx
    obtain ⟨hx,ha,hb⟩ := desc x hx
    unfold t
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩), card_erase_of_mem ha, h.1 x hx]
  have uniq : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ t x, z ∈ t y → x = y := by
    intro x hx y hy z hzx hzy
    obtain ⟨hx,ha,hb⟩ := desc x hx
    obtain ⟨hy,ha',hb'⟩ := desc y hy
    simp only [t, mem_erase] at hzx hzy
    exact triple h hx hy hab hzx.2.1.symm hzx.1.symm ha hb hzx.2.2 ha' hb' hzy.2.2
  have cov : P.biUnion t = rest a b c := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
      obtain ⟨hx,ha,hb⟩ := desc x hx
      simp only [t,mem_erase] at hz
      exact rest_mem.mpr ⟨hz.2.1,hz.1,fun he => miss x hx ha hb (he ▸ hz.2.2)⟩
    · have dis : (P : Set Block).PairwiseDisjoint t := by
        intro x hx y hy hne
        exact disjoint_left.mpr (fun _ hz hz' => hne (uniq x hx y hy _ hz hz'))
      have hr : (rest a b c).card = 15 := by
        simp [rest, card_sdiff_of_subset, hab, hac, hbc, Pt]
      rw [hr,card_biUnion dis, sum_congr rfl tc, sum_const]
      simp [P,h5]
  let e : P ≃ Ix18 := Fintype.equivFinOfCardEq (by simpa [P] using h5)
  have get : ∀ z : Pt, ∃ x : P, z ∈ rest a b c → z ∈ t x.val := by
    intro z
    by_cases hz : z ∈ rest a b c
    · rw [← cov] at hz
      obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
      exact ⟨⟨x,hx⟩, fun _ => hz⟩
    exact ⟨e.symm 0, fun hz' => (hz hz').elim⟩
  choose F hF using get
  refine ⟨fun z => e (F z), ?_, ?_⟩
  · intro i
    suffices (rest a b c).filter (fun z => e (F z) = i) = t (e.symm i).val by
      rw [this, tc _ (e.symm i).property]
    ext z
    rw [mem_filter]
    constructor
    · rintro ⟨hz,he⟩
      rw [← he, e.symm_apply_apply]
      exact hF z hz
    · intro hz
      have hr : z ∈ rest a b c := cov ▸ mem_biUnion.mpr ⟨_,(e.symm i).property,hz⟩
      have he : F z = e.symm i := Subtype.ext (uniq _ (F z).property _ (e.symm i).property z (hF z hr) hz)
      exact ⟨hr, by rw [he,e.apply_symm_apply]⟩
  · intro z hz w hw he
    have eq := e.injective he
    have hz' := hF z hz
    have hw' := hF w hw
    rw [← eq] at hw'
    obtain ⟨hx,ha,hb⟩ := desc _ (F z).property
    simp only [t,mem_erase] at hz' hw'
    exact ⟨_,hx,ha,hb,miss _ hx ha hb,hz'.2.2,hw'.2.2⟩

lemma proj_card (S : Block) (F : Pt → Sq18) (hF : Set.InjOn F S)
    (p : Sq18 → Ix18) (i : Ix18) :
    ((S.image F).filter (fun z => p z = i)).card = (S.filter (fun z => p (F z) = i)).card := by
  suffices ((S.image F).filter (fun z => p z = i)) = ((S.filter (fun z => p (F z) = i)).image F) by
    rw [this]
    exact card_image_iff.mpr (hF.mono (filter_subset _ _))
  ext z
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,⟨hx,hp⟩,rfl⟩
  · rintro ⟨x,⟨hx,hp⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hp⟩

lemma reduce (h : CWBounds.IsCode 18 6 5 C) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h20 : 20 ≤ (C.filter (fun x => a ∈ x)).card)
    (h5 : (pair C a b).card = 5) (h5' : (pair C a c).card = 5)
    (miss : ∀ x ∈ C, a ∈ x → b ∈ x → c ∉ x) :
    ∃ G : Finset Sq18, (∀ i : Ix18, (G.filter (fun p => p.1 = i)).card = 3) ∧
       (∀ j : Ix18, (G.filter (fun p => p.2 = j)).card = 3) ∧
       ∀ (s : ℕ) (f g : Equiv.Perm Ix18), (∀ p ∈ G, (f p.1, g p.2) ∈ grid18 s) →
        ∃ T : Finset (Finset Sq18), T.card = 10 ∧
          (∀ x ∈ T, x ⊆ grid18 s ∧ x.card = 4 ∧ (x.image Prod.fst).card = 4 ∧ (x.image Prod.snd).card = 4) ∧
          ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).card ≤ 1 := by
  obtain ⟨r,hr,hr'⟩ := label h hab hac hbc h5 miss
  obtain ⟨u,hu,hu'⟩ := label h hac hab hbc.symm h5' (fun x hx ha hc hb => miss x hx ha hb hc)
  let S := rest a b c
  have hS : rest a c b = S := by ext; simp [S, and_comm]
  rw [hS] at hu hu'
  let F : Pt → Sq18 := fun z => (r z, u z)
  have inj : Set.InjOn F S := by
    intro z hz w hw he
    by_contra hne
    obtain ⟨x,hx,ha,hb,hnc,hz',hw'⟩ := hr' z hz w hw (congrArg Prod.fst he)
    obtain ⟨y,hy,ha',hc,_,hz'',hw''⟩ := hu' z hz w hw (congrArg Prod.snd he)
    have heq := triple h hx hy (rest_mem.mp hz).1.symm (rest_mem.mp hw).1.symm hne ha hz' hw' ha' hz'' hw''
    exact hnc (heq.symm ▸ hc)
  refine ⟨S.image F, fun i => (proj_card S F inj Prod.fst i).trans (hr i),
    fun i => (proj_card S F inj Prod.snd i).trans (hu i), ?_⟩
  intro s f g hg
  let M : Pt → Sq18 := fun z => (f (r z),g (u z))
  have injM : Set.InjOn M S := by
    intro z hz w hw he
    exact inj hz hw (Prod.ext (f.injective (congrArg Prod.fst he)) (g.injective (congrArg Prod.snd he)))
  let D := (C.filter (fun x => a ∈ x)) \ (pair C a b ∪ pair C a c)
  have hD : 10 ≤ D.card := by
    have := card_union_le (pair C a b) (pair C a c)
    have h₁ := card_sdiff_add_card_inter (C.filter (fun x => a ∈ x)) (pair C a b ∪ pair C a c)
    have h₂ := card_le_card (inter_subset_right : (C.filter (fun x => a ∈ x)) ∩ (pair C a b ∪ pair C a c) ⊆ (pair C a b ∪ pair C a c))
    unfold D
    omega
  obtain ⟨E,hE,h10⟩ := le_card_iff_exists_subset_card.mp hD
  have desc : ∀ x ∈ E, x ∈ C ∧ a ∈ x ∧ b ∉ x ∧ c ∉ x := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp (hE hx)
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    exact ⟨hx,ha,fun hb => hn (mem_union_left _ (mem_filter.mpr ⟨hx,ha,hb⟩)),
      fun hc => hn (mem_union_right _ (mem_filter.mpr ⟨hx,ha,hc⟩))⟩
  let B : Block → Finset Sq18 := fun x => (x.erase a).image M
  have sub : ∀ x ∈ E, x.erase a ⊆ S := by
    intro x hx z hz
    obtain ⟨hz,hzx⟩ := mem_erase.mp hz
    obtain ⟨_,_,hb,hc⟩ := desc x hx
    exact rest_mem.mpr ⟨hz,fun he => hb (he ▸ hzx),fun he => hc (he ▸ hzx)⟩
  have erase4 : ∀ x ∈ E, (x.erase a).card = 4 := by
    intro x hx
    obtain ⟨hx,ha,_⟩ := desc x hx
    rw [card_erase_of_mem ha, h.1 x hx]
  have four : ∀ x ∈ E, (B x).card = 4 := by
    intro x hx
    exact (card_image_iff.mpr (injM.mono (sub x hx))).trans (erase4 x hx)
  have lin : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (B x ∩ B y).card ≤ 1 := by
    intro x hx y hy hne
    have hu : Set.InjOn M (↑(x.erase a) ∪ ↑(y.erase a) : Set Pt) :=
      injM.mono (Set.union_subset (sub x hx) (sub y hy))
    unfold B
    rw [← image_inter_of_injOn _ _ hu]
    apply card_image_le.trans
    have hs : (x.erase a ∩ y.erase a) ⊆ (x ∩ y).erase a := by
      intro z hz
      simp only [mem_erase,mem_inter] at hz ⊢
      exact ⟨hz.1.1,hz.1.2,hz.2.2⟩
    apply (card_le_card hs).trans
    have hd := overlap h (desc x hx).1 (desc y hy).1 hne
    rw [card_erase_of_mem (mem_inter.mpr ⟨(desc x hx).2.1,(desc y hy).2.1⟩)]
    omega
  have injB : Set.InjOn B E := by
    intro x hx y hy he
    by_contra hne
    have := lin x hx y hy hne
    rw [he, inter_self, four y hy] at this
    omega
  refine ⟨E.image B,(card_image_iff.mpr injB).trans h10,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨hxC,ha,hb,hc⟩ := desc x hx
    have force : ∀ z ∈ x.erase a, ∀ w ∈ x.erase a, ∀ y ∈ C, a ∈ y → z ∈ y → w ∈ y →
        (b ∈ y ∨ c ∈ y) → z = w := by
      intro z hz w hw y hy ha' hz' hw' hbc'
      by_contra hne
      obtain ⟨hz,hzx⟩ := mem_erase.mp hz
      obtain ⟨hw,hwx⟩ := mem_erase.mp hw
      have he := triple h hxC hy hz.symm hw.symm hne ha hzx hwx ha' hz' hw'
      exact hbc'.elim (fun h => hb (he.symm ▸ h)) (fun h => hc (he.symm ▸ h))
    refine ⟨?_,four x hx,?_,?_⟩
    · intro p hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      exact hg _ (mem_image_of_mem F (sub x hx hz))
    · unfold B
      rw [image_image,← erase4 x hx]
      apply card_image_iff.mpr
      intro z hz w hw he
      obtain ⟨y,hy,ha',hb',_,hz',hw'⟩ := hr' z (sub x hx hz) w (sub x hx hw) (f.injective he)
      exact force z hz w hw y hy ha' hz' hw' (.inl hb')
    · unfold B
      rw [image_image,← erase4 x hx]
      apply card_image_iff.mpr
      intro z hz w hw he
      obtain ⟨y,hy,ha',hc',_,hz',hw'⟩ := hu' z (sub x hx hz) w (sub x hx hw) (g.injective he)
      exact force z hz w hw y hy ha' hz' hw' (.inr hc')
  · intro v hv w hw hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact lin x hx y hy (fun he => hne (he ▸ rfl))

end Reduce18

end

section
-- Norm18

/- The holes split into two disjoint perfect matchings. After straightening one,
   the other is a derangement, of cycle shape 3+2 or 5. -/
open Finset Equiv Equiv.Perm
namespace Norm18

private theorem matching (R : Ix18 → Ix18 → Prop) [∀ i, DecidablePred (R i)]
    (d : ℕ) (hd : 0 < d)
    (hr : ∀ i, (univ.filter (R i)).card = d)
    (hc : ∀ j, (univ.filter (fun i => R i j)).card = d) :
    ∃ f : Perm Ix18, ∀ i, R i (f i) := by
  let N := fun i => univ.filter (R i)
  have hall : ∀ S : Finset Ix18, S.card ≤ (S.biUnion N).card := by
    intro S
    let T := S.biUnion N
    have bound : S.card * d ≤ T.card * d := by
      calc
        S.card * d = ∑ i ∈ S, ∑ j ∈ T, if R i j then 1 else 0 := by
          rw [← smul_eq_mul, ← sum_const]
          apply sum_congr rfl
          intro i hi
          rw [← card_filter, ← hr i]
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _,h⟩⟩, h⟩, And.right⟩
        _ = ∑ j ∈ T, ∑ i ∈ S, if R i j then 1 else 0 := sum_comm
        _ ≤ T.card * d := by
          rw [← smul_eq_mul, ← sum_const]
          apply sum_le_sum
          intro j _
          rw [← card_filter, ← hc j]
          exact card_le_card (filter_subset_filter _ (subset_univ _))
    exact Nat.le_of_mul_le_mul_right bound hd
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨ofBijective f (Finite.injective_iff_bijective.mp hf), fun i => (mem_filter.mp (hm i)).2⟩

private theorem splitHoles (G : Finset Sq18)
    (hr : ∀ i : Ix18, (G.filter (fun p => p.1 = i)).card = 3)
    (hc : ∀ j : Ix18, (G.filter (fun p => p.2 = j)).card = 3) :
    ∃ a b : Perm Ix18, (∀ i, b i ≠ a i) ∧ (∀ i, (i,a i) ∉ G) ∧ ∀ i, (i,b i) ∉ G := by
  have r (i : Ix18) : (univ.filter (fun j => (i,j) ∉ G)).card = 2 := by
    have h : (univ.filter (fun j => (i,j) ∈ G)).card = 3 := by
      rw [← hr i]
      apply card_bij (fun j _ => (i,j))
      · simp
      · simp
      · rintro ⟨x,y⟩ hxy; simp at hxy; rcases hxy with ⟨hxy, rfl⟩; exact ⟨y, by simp [hxy], rfl⟩
    have e := card_filter_add_card_filter_not (s := univ) (fun j => (i,j) ∈ G)
    rw [h, show (univ : Finset Ix18).card = 5 from by decide] at e; omega
  have c (j : Ix18) : (univ.filter (fun i => (i,j) ∉ G)).card = 2 := by
    have h : (univ.filter (fun i => (i,j) ∈ G)).card = 3 := by
      rw [← hc j]
      apply card_bij (fun i _ => (i,j))
      · simp
      · simp
      · rintro ⟨x,y⟩ hxy; simp at hxy; rcases hxy with ⟨hxy, rfl⟩; exact ⟨x, by simp [hxy], rfl⟩
    have e := card_filter_add_card_filter_not (s := univ) (fun i => (i,j) ∈ G)
    rw [h, show (univ : Finset Ix18).card = 5 from by decide] at e; omega
  obtain ⟨a, ha⟩ := matching (fun i j => (i,j) ∉ G) 2 (by decide) r c
  have m : ∃ b : Perm Ix18, ∀ i, b i ≠ a i ∧ (i,b i) ∉ G := by
    apply matching (fun i j => j ≠ a i ∧ (i,j) ∉ G) 1 (by decide)
    · intro i
      have e : (univ.filter fun j => j ≠ a i ∧ (i,j) ∉ G) =
          (univ.filter fun j => (i,j) ∉ G).erase (a i) := by ext; simp
      rw [e, card_erase_of_mem (by simp [ha]), r]
    · intro j
      have e : (univ.filter fun i => j ≠ a i ∧ (i,j) ∉ G) =
          (univ.filter fun i => (i,j) ∉ G).erase (a.symm j) := by
        ext; simp [a.eq_symm_apply, ne_comm]
      rw [e, card_erase_of_mem (by simpa using ha (a.symm j)), c]
  obtain ⟨b,hb⟩ := m
  exact ⟨a,b,fun i => (hb i).1,ha,fun i => (hb i).2⟩

private theorem shape (u : Perm Ix18) (hu : ∀ i, u i ≠ i) :
    u.cycleType = {5} ∨ u.cycleType = {3,2} := by
  have h := sum_cycleType u
  have us : u.support = univ := by ext; simp [hu]
  rw [us, show (univ : Finset Ix18).card = 5 by decide] at h
  have hh : ∀ a ∈ u.cycleType, 2 ≤ a := fun _ => two_le_of_mem_cycleType
  generalize u.cycleType = m at *
  induction m using Multiset.induction_on with
  | empty => simp at h
  | cons a t =>
    induction t using Multiset.induction_on with
    | empty => simp at h; simp [h]
    | cons b t =>
      have ha := hh a (by simp)
      have hb := hh b (by simp)
      induction t using Multiset.induction_on with
      | empty =>
        simp at h
        have hab : a = 3 ∧ b = 2 ∨ a = 2 ∧ b = 3 := by omega
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl,rfl⟩
        · right; rfl
        · right; exact Multiset.cons_swap _ _ _
      | cons c t =>
        have hc := hh c (by simp)
        simp only [Multiset.sum_cons] at h
        omega

private def small : Perm Ix18 := swap 0 1 * swap 1 2 * swap 3 4
private def large : Perm Ix18 := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

private theorem smallShape : small.cycleType = {3,2} := by
  rcases shape small (by decide) with h | h
  · have s := sign_of_cycleType small
    rw [h] at s
    norm_num [small, sign_swap] at s
  · exact h

private theorem largeShape : large.cycleType = {5} := by
  rcases shape large (by decide) with h | h
  · exact h
  · have s := sign_of_cycleType large
    rw [h] at s
    norm_num [large, sign_swap] at s

end Norm18
open Norm18

theorem norm18 (G : Finset Sq18)
    (hr : ∀ i : Ix18, (G.filter (fun p => p.1 = i)).card = 3)
    (hc : ∀ j : Ix18, (G.filter (fun p => p.2 = j)).card = 3) :
    ∃ (s : ℕ) (f g : Equiv.Perm Ix18), (s = 3 ∨ s = 5) ∧
      ∀ p ∈ G, (f p.1, g p.2) ∈ grid18 s := by
  obtain ⟨a,b,hab,ha,hb⟩ := splitHoles G hr hc
  let u := a⁻¹ * b
  have hu (i : Ix18) : u i ≠ i := by
    change a.symm (b i) ≠ i
    exact fun e => hab i (a.symm_apply_eq.mp e)
  have hv : ∃ (v : Perm Ix18) (s : ℕ), (s = 3 ∨ s = 5) ∧ u.cycleType = v.cycleType ∧
      ∀ i j : Ix18, j ≠ i → j ≠ v i → (i,j) ∈ grid18 s := by
    rcases shape u hu with h|h
    · exact ⟨large,5,Or.inr rfl,h.trans largeShape.symm,by decide⟩
    · exact ⟨small,3,Or.inl rfl,h.trans smallShape.symm,by decide⟩
  obtain ⟨v,s,hs,hv,hgrid⟩ := hv
  obtain ⟨f,hf⟩ := isConj_iff.mp (isConj_of_cycleType_eq hv)
  let g := f * a⁻¹
  have ga : g * a = f := by simp [g]
  have gb : g * b = v * f := by change f * a⁻¹ * b = v * f; rw [mul_assoc]; exact mul_inv_eq_iff_eq_mul.mp hf
  refine ⟨s,f,g,hs,?_⟩
  rintro ⟨i,j⟩ h
  apply hgrid
  · change g j ≠ f i
    rw [← ga]
    change g j ≠ g (a i)
    rw [Ne, g.injective.eq_iff]
    exact fun e => ha i (e ▸ h)
  · change g j ≠ (v*f) i
    rw [← gb]
    change g j ≠ g (b i)
    rw [Ne, g.injective.eq_iff]
    exact fun e => hb i (e ▸ h)

end

section
-- CliqueDFS18

namespace Check18
set_option maxHeartbeats 0
set_option maxRecDepth 50000
open Finset

def cut (z : Nat) := z % (2 ^ z.log2)

def trim (z n : Nat) : Nat := Nat.rec z (fun _ v => v &&& (v-1)) n

def dfs (A : Nat) : Nat → Nat → Nat → Bool
| 0, _, _ => false
| fuel+1, z, n =>
  if n == 0 then false else
  if trim z (n-1) == 0 then true else
  dfs A fuel (cut z &&& (A >>> (96*z.log2))) (n-1) && dfs A fuel (cut z) n

theorem pred_bit {x i j : Nat} (hj : x.testBit j) (lt : j < i) : (x-1).testBit i = x.testBit i := by
  induction j generalizing i x with
  | zero =>
    obtain _ | i := i
    · omega
    simp at hj
    rw [Nat.testBit_add_one, Nat.testBit_add_one, show (x-1)/2 = x/2 by omega]
  | succ j ih =>
    obtain _ | i := i
    · omega
    rw [Nat.testBit_add_one] at hj
    rw [Nat.testBit_add_one, Nat.testBit_add_one]
    by_cases h : x%2 = 1
    · rw [show (x-1)/2 = x/2 by omega]
    · rw [show (x-1)/2 = x/2-1 by omega, ih hj (by omega)]

theorem trim_ne {z : Nat} {s : Finset Nat} (h : ∀ i ∈ s, z.testBit i) {n : Nat} (hn : n < s.card) :
    trim z n ≠ 0 := by
  have aux : ∃ t : Finset Nat, t.card + n = s.card ∧ ∀ i ∈ t, (trim z n).testBit i := by
    induction n with
    | zero => exact ⟨s,by simp,h⟩
    | succ n ih =>
      obtain ⟨t,ht,hb⟩ := ih (by omega)
      let j := t.min' (card_pos.mp (by omega))
      have hj : j ∈ t := min'_mem _ _
      refine ⟨t.erase j,by rw [card_erase_of_mem hj]; omega,?_⟩
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have lt := lt_of_le_of_ne (show j ≤ i from min'_le _ _ hi) (Ne.symm hne)
      change ((trim z n) &&& ((trim z n)-1)).testBit i
      rw [Nat.testBit_and, pred_bit (hb _ hj) lt, hb i hi]; rfl
  obtain ⟨t,ht,hb⟩ := aux
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
  intro hz
  specialize hb i hi
  simp [hz] at hb

theorem cut_bit {z i : Nat} (hi : z.testBit i) (hne : i ≠ z.log2) : (cut z).testBit i := by
  have hz : z ≠ 0 := by rintro rfl; simp at hi
  have hl : i ≤ z.log2 := (Nat.le_log2 hz).mpr (le_of_not_gt (by intro h; simp [Nat.testBit_lt_two_pow h] at hi))
  simp [cut,Nat.testBit_mod_two_pow,hi,lt_of_le_of_ne hl hne]

theorem sound {A : Nat} (fuel z n : Nat) (s : Finset Nat)
    (h : ∀ i ∈ s, z.testBit i) (hn : n = s.card)
    (e : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A.testBit (96*i+j))
    (hs : dfs A fuel z n) : False := by
  induction fuel generalizing z n s with
  | zero => simp [dfs] at hs
  | succ k ih =>
    have hn0 : n ≠ 0 := by rintro rfl; simp [dfs] at hs
    have htrim := trim_ne h (show n-1 < s.card by omega)
    rw [dfs] at hs
    simp only [beq_iff_eq,hn0,htrim,↓reduceIte,Bool.and_eq_true] at hs
    by_cases hi : z.log2 ∈ s
    · apply ih _ _ (s.erase z.log2) _ _ _ hs.1
      · intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        rw [Nat.testBit_and, Nat.testBit_shiftRight, e _ hi _ hj hne.symm, cut_bit (h _ hj) hne]
        rfl
      · rw [card_erase_of_mem hi,hn]
      · exact fun x hx y hy => e _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)
    · exact ih _ _ s (fun i hi' => cut_bit (h i hi') (by rintro rfl; contradiction)) hn e hs.2
end Check18

end

section
-- CliqueSym18

namespace Check18
open Finset
set_option maxHeartbeats 0

def edge (A i j : Nat) := A.testBit (96*i+j)

def next (P i : Nat) := (P >>> (7*i)) % 128

def verify (A m P : Nat) := (List.range m).all fun i =>
  decide (next P i < m) && (List.range m).all fun j =>
    !edge A i j || (!(next P i == next P j) && edge A (next P i) (next P j))

def root (A i : Nat) := dfs A 96 ((2^i-1) &&& (A >>> (96*i))) 9

def roots (A m : Nat) (Ps : List Nat) := (List.range m).all fun i =>
  (Ps.any (fun P => decide (i < next P i))) || root A i

def Clique (A m : Nat) (s : Finset Nat) : Prop := s.card = 10 ∧
  (∀ i ∈ s, i < m) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → edge A i j)

theorem lift {A m P : Nat} {s : Finset Nat} (h : Clique A m s) (hv : verify A m P) :
    Clique A m (s.image (next P)) := by
  simp only [verify,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at hv
  have h' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → next P i ≠ next P j ∧ edge A (next P i) (next P j) := by
    intro i hi j hj hne
    simpa [h.2.2 i hi j hj hne] using (hv i (h.2.1 _ hi)).2 j (h.2.1 _ hj)
  refine ⟨(card_image_of_injOn ?_).trans h.1,?_,?_⟩
  · intro i hi j hj he
    exact by_contra (fun hne => (h' i hi j hj hne).1 he)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hv j (h.2.1 _ hj)).1
  · intro i hi j hj hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact (h' _ hx _ hy (fun he => hne (congrArg _ he))).2

theorem kill {A m : Nat} {Ps : List Nat} (hv : Ps.all (verify A m)) (hr : roots A m Ps)
    {s : Finset Nat} (h : Clique A m s) : False := by
  classical
  let R := (range m).filter (fun i => ∃ t, Clique A m t ∧ i ∈ t)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by rw [h.1];decide)
  have ne : R.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr (h.2.1 _ hj),s,h,hj⟩⟩
  let i := R.max' ne
  obtain ⟨hi,t,ht,hi'⟩ := mem_filter.mp (show i ∈ R from max'_mem R ne)
  have mx : ∀ u, Clique A m u → ∀ k ∈ u, k ≤ i := fun u hu k hk =>
    le_max' R k (mem_filter.mpr ⟨mem_range.mpr (hu.2.1 _ hk),u,hu,hk⟩)
  simp only [roots,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at hr
  rcases hr i hi with ⟨P,hP,hlt⟩ | hs
  · have hu := lift ht (List.all_eq_true.mp hv P hP)
    exact hlt.not_ge (mx _ hu _ (mem_image_of_mem _ hi'))
  · apply sound _ _ _ (t.erase i) _ _ _ hs
    · intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have lt := lt_of_le_of_ne (mx _ ht j hj) hne
      simp [Nat.testBit_and,Nat.testBit_shiftRight,lt,show A.testBit (96*i+j) from ht.2.2 i hi' j hj hne.symm]
    · rw [card_erase_of_mem hi',ht.1]
    · exact fun x hx y hy => ht.2.2 _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)
end Check18

end

section
-- CliqueG318

namespace Check18
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def adj3 : Nat := 48912437002565489717850692882265842357859685545711857542736058315851274660536431592766372506150149164906095107845485286115646955953674809733923718863645598731335573060059852420136522763366386783955439719205194934872995552467421955400183900361798880998545578933359700380582080608331656670151821449060777791377355648095166790455351135599974717665150219880996898339401014955827611323703464585213516351780973531590182403513754993469160706031303204605985861535797334815541680892576943628268104314343764021003872735909022951734063386910603904534987682628808231207398263224396053049165046066016476643707718949559838879371278962638041822023558344230084570358385725639339357231637033728054906602379509095201527405879709956245839417304116224001941599990720224855825516588356721517488259296703785684246506541034313849989313286332142363531671483276841000498482389429004645056736107328951484381088438143165852994069440976455492468830021394249441229317568731336518845446690998804819281146985497056882916294278305816041885424712206034659219009247911005029257737020116950387114850649626081767957390994204177610505572665332139488680283677522873344062590445177115280877647179117125101257441536851465039036574149861581952316761124791208496353552288161986225492903065339751975676482817342088937002066605830917880947133273474041595623307231101564657557701517549133345474419039457847955704581974148804255110082998342482334699370011277338383224037496626143681395639071768426855656166648423889720918434011178610150466155710224714498899794276866486185753582629585962014106345034179240551078181006646898172392656951343373689414754851377604305968877709923640110357030245505320814001020430547198328694518591549435003400723601175279405159645385003131552196881819288887879162214318123472582017542914512203554547896024006803028023686043041238051487209281983191017777841543868872130005574691517109339669345435690825099730559398508614766269090225219221448601017373036221890492981565420615523761619133029010013566927839539938148128566922301167286908255871105932229865858033804908841478360738202393066791609671053911510698048526439258132574744784010171161535061254159483360914687986696227217736021577459245193208238521651445940701821161259105391544749985003966027924485873274703150659801787017963815869275361366082421205218235745929285354583584135557034918761335648616941096182398587118828095412763512976459258998310597919329693172184095425008501293100123252646025563547479977833030470484722262848875338637222482588212682252010854642742350843344840163890725199888233699671499036896844124302057644436480426860737476468997806888640846398878777494807559375698190377373341587685452178534198673466276998141279951341167936514849665381924258696534605162028686450602531018838183694506537370796083426762274824687180630
def perm3 : List Nat := [14504929217580536619088959894373379293439721487757045559505385565142003549652019387886726159571970905885912615503684533763162250283844710843390375653602225958074290507814458266922331071388912331123671559, 11099926574048576004493335726062573101805063319545142244381418587670381407058923118708830030057564883667013453829154297928711352614008543983432039396711856090227005335912892068993651548094739791392932613, 14192750896649589554724318690141440508411883289329163110447677657573819375412446309191538403168864935636569277321471592037435224273544736603120727481969334786535878180565992747262075376896994010187531264]
theorem valid3 : perm3.all (verify adj3 96) := by decide +kernel
theorem no3 {t : Finset Nat} (h : Clique adj3 96 t) : False := by
  exact kill valid3 (by decide +kernel) h
end Check18
#print axioms Check18.no3

end

section
-- CliqueG518

namespace Check18
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def adj5 : Nat := 610987285035014885903009369691398307472994937146495873277500520152120652824656915945993588222655434285581727453327229691237991855570484667808868308243821053672689077804214564849863409766301406024184011975300859052375180909387695996204557242312390589905779213351415769472322028487837165594057323664908967238754046491714087132888189687367380111184961455738834179791211688196947568123680727896988352065974677615979547975360840873224980651831462769257694793652426880761911710268183667430943569240773002766693054059766273208410248030162808660706592133243395422252469120813970444342386368587639296141390344854898787839601600170136926853984989895401733112996466601476617395684573358018523228602554665993798089529166105681654330257001420787222036465545296651209104870180913448637954671435742214514389757179615434390846655784364898309526678721477060024565166471540973827650608710798663423380589136304853418631210193234864672882363052712409024018794252620649540822240684780267637214987031232394590195576060863371551563562085379585860003081437928846465392052023854329714493856162424529029141853464551310889458085619936049138871140215788142820608431023898185376847310682637480377868199498532280578519558028956645503456107369663733978445545954940579200069436352845285351440557550544421887702093893489534106696016263459716967562386389018831383756068059616068474917498089507661126980856064068491104871509408969114804879078203690128683202585066680238320492901250044564604092979639854745844503121705708837451527641514042420266244142047616154106762821037323806014201929359857212339512409109367755196130471192351830567775958014125531335845381631783025446177871312818233747559766560160911159710798312990822652022742535397306133533822600290744683114184662321862829159854095722458734340675267419778691621707454845900173354392193530200401034297704634640398110790802612931490007141323993952140849382414438534365680365691286707316281006099117847611870262286248331554424074110549028164675458045793590689435601576179967347994030792025577752905270223419482340693240405961557562674644908750649088905403978501060585052919994627718666790154945963368277668502253289469500686924782779502823858569526211181809461167072296739753967805627331343285648041727105373424520051688364553838136411870639848883608816325305742759396405286016965083748491535464546851567091500236755021332995296147168719363133905493432662198476480276727593962043342697760049995216784910835439425992755909517819846418651944688866309123816127798963016761773497382763944756562102804415164224149402835750636576887486600815384702919790145447689528510124674976895515838195618481079653105086801569298903461514365234940311068241471539368698150700857527714134046899425320813127896608851089943162827880497599902924615658
def perm5 : List Nat := [102546344739503776495682861211020259699356658189782541481270366238587731370863041204054917106298435029444284709133322425591550007770366660831284132007671971082086696378443056155168570088551914363961730, 110881372859682180480908029819926491079820712907892649305176665588343973393752806710275625539947784923419485434406058005499999429704142780103754633129155704157623639171473148025973682375758287512600960]
theorem valid5 : perm5.all (verify adj5 95) := by decide +kernel
theorem no5 {t : Finset Nat} (h : Clique adj5 95 t) : False := by
  exact kill valid5 (by decide +kernel) h
end Check18
#print axioms Check18.no5

end

section
-- CliqueMap18

namespace Check18
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 50000

-- All k-element partial transversals supported on L.
def ext (p : Sq18) (t : List Sq18) := t.all fun q => !(p.1 == q.1) && !(p.2 == q.2)

def gen : List Sq18 → Nat → List (List Sq18)
| [], k => if k == 0 then [[]] else []
| p::L, k => gen L k ++ (if k == 0 then [] else
    ((gen L (k-1)).filter (ext p)).map (List.cons p))

theorem complete {L : List Sq18} {x : Finset Sq18} (hx : ∀ p ∈ x, p ∈ L)
    (hr : Set.InjOn Prod.fst (x : Set Sq18)) (hc : Set.InjOn Prod.snd (x : Set Sq18)) :
    ∃ t ∈ gen L x.card, t.toFinset = x := by
  induction L generalizing x with
  | nil =>
    have : x = ∅ := eq_empty_of_forall_notMem (by intro p hp; simpa using hx p hp)
    subst x
    simp [gen]
  | cons p L ih =>
    rw [gen]
    by_cases h : p ∈ x
    · let y := x.erase p
      have hy : ∀ q ∈ y, q ∈ L := by
        intro q hq
        obtain ⟨hne,hq⟩ := mem_erase.mp hq
        exact (List.mem_cons.mp (hx q hq)).resolve_left hne
      have hy' : (y : Set Sq18) ⊆ ↑x := fun _ hk => mem_of_mem_erase hk
      obtain ⟨t,ht,he⟩ := ih hy (hr.mono hy') (hc.mono hy')
      refine ⟨p::t,List.mem_append.mpr (.inr ?_),?_⟩
      · have hn := ne_of_gt (card_pos.mpr ⟨p,h⟩)
        simp only [beq_iff_eq,hn,↓reduceIte]
        refine List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
        · simpa [y,card_erase_of_mem h] using ht
        · apply List.all_eq_true.mpr
          intro q hq
          have hq' := List.mem_toFinset.mpr hq
          rw [he] at hq'
          obtain ⟨hne,hq'⟩ := mem_erase.mp hq'
          have ha : p.1 ≠ q.1 := fun he => hne (hr hq' h he.symm)
          have hb : p.2 ≠ q.2 := fun he => hne (hc hq' h he.symm)
          simp [ha,hb]
      · rw [List.toFinset_cons,he,insert_erase h]
    · obtain ⟨t,ht,he⟩ := ih (x := x) (fun q hq => (List.mem_cons.mp (hx q hq)).resolve_left
          (by rintro rfl;contradiction)) hr hc
      exact ⟨t,List.mem_append.mpr (.inl ht),he⟩

def cells (s : Nat) : List Sq18 := ((List.finRange 5) ×ˢ (List.finRange 5)).filter fun p =>
  let i := p.1.val
  let j := p.2.val
  decide (j ≠ i ∧ j ≠ (if i+1 = s then 0 else if i = 4 then s else i+1))

def idp (p : Sq18) := 5*p.1.val+p.2.val

def enc : List Sq18 → Nat
| [] => 0
| p::l => (2^idp p) ||| enc l

def names (v : Nat) (x : Finset Sq18) : Prop := ∀ i, v.testBit i ↔ ∃ p ∈ x, idp p = i

theorem enc_spec (l : List Sq18) : names (enc l) l.toFinset := by
  intro i
  induction l with
  | nil => simp [enc]
  | cons p l ih => simp [enc,Nat.testBit_or,Nat.testBit_two_pow,ih]

theorem names_inj {x y : Finset Sq18} {v : Nat} (h : names v x) (g : names v y) : x = y := by
  have hi : Function.Injective idp := by
    intro a b he
    unfold idp at he
    apply Prod.ext <;> apply Fin.ext <;> omega
  ext p
  have hh := (h (idp p)).symm.trans (g (idp p))
  simpa [hi.eq_iff] using hh

def thin (v : Nat) := (v &&& (v-1)) == 0

theorem thin_spec {x y : Finset Sq18} {u v : Nat} (h : names u x) (g : names v y)
    (hp : (x ∩ y).card ≤ 1) : thin (u &&& v) := by
  have hi : Function.Injective idp := by
    intro a b he
    unfold idp at he
    apply Prod.ext <;> apply Fin.ext <;> omega
  by_cases hz : u &&& v = 0
  · rw [hz];rfl
  have aux (i : Nat) (he : (u &&& v).testBit i) : ∃ p ∈ x ∩ y, idp p = i := by
    rw [Nat.testBit_and,Bool.and_eq_true,h,g] at he
    obtain ⟨⟨p,hp,he⟩,q,hq,he'⟩ := he
    obtain rfl := hi (he.trans he'.symm)
    exact ⟨p,mem_inter.mpr ⟨hp,hq⟩,he⟩
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, (u &&& v).testBit i = false from fun h => hz
    (Nat.eq_of_testBit_eq (fun i => by simp [h])))
  have hi : (u &&& v).testBit i := by simpa using hi
  obtain ⟨p,hp',he⟩ := aux i hi
  have hv : u &&& v = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : i = j
    · subst j; simp [hi]
    · have hn : ¬ (u &&& v).testBit j := by
        intro h
        obtain ⟨q,hq,hj⟩ := aux j h
        obtain rfl := card_le_one.mp hp _ hp' _ hq
        exact e (he.symm.trans hj)
      simp [hn,e]
  rw [hv,thin,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  simp

def word (W i : Nat) := (W >>> (25*i)) % 33554432

def cover (s W m : Nat) := (gen (cells s) 4).all fun t =>
  (List.range m).any fun i => word W i == enc t

def incl (W m A : Nat) := (List.range m).all fun i => (List.range m).all fun j =>
  !(thin (word W i &&& word W j)) || edge A i j

theorem reduction {s W m A : Nat} (hcov : cover s W m) (hinc : incl W m A)
    (T : Finset (Finset Sq18)) (ht : T.card = 10)
    (hm : ∀ x ∈ T, x ⊆ grid18 s ∧ x.card = 4 ∧ (x.image Prod.fst).card = 4 ∧ (x.image Prod.snd).card = 4)
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).card ≤ 1) : ∃ t, Clique A m t := by
  have h : ∀ x ∈ T, ∃ i, i < m ∧ names (word W i) x := by
    intro x hx
    obtain ⟨hs,hn,hr,hc⟩ := hm x hx
    have hL : ∀ p ∈ x, p ∈ cells s := by
      rintro ⟨i,j⟩ hij
      have h := hs hij
      simpa [cells,grid18,List.mem_product] using h
    obtain ⟨t,ht',he⟩ := complete hL (card_image_iff.mp (hr.trans hn.symm))
      (card_image_iff.mp (hc.trans hn.symm))
    rw [hn] at ht'
    obtain ⟨i,hi,he'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov t ht')
    exact ⟨i,List.mem_range.mp hi,by rw [beq_iff_eq.mp he',← he];exact enc_spec t⟩
  choose! f hf using h
  refine ⟨T.image f,(card_image_of_injOn ?_).trans ht,?_,?_⟩
  · intro x hx y hy he
    apply names_inj (hf _ hx).2
    rw [he]
    exact (hf _ hy).2
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (hf _ hx).1
  · intro i hi j hj hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    have hthin := thin_spec (hf _ hx).2 (hf _ hy).2 (hp x hx y hy (fun h => hne (congrArg f h)))
    have h' := List.all_eq_true.mp (List.all_eq_true.mp hinc _ (List.mem_range.mpr (hf _ hx).1))
      _ (List.mem_range.mpr (hf _ hy).1)
    simpa [hthin] using h'
end Check18

end

section
-- Clique18



namespace Check18
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def pack3 : Nat := 436588352844475316268177145555225702020159412555524256972246400456785088353329762005106426192143413146375049752762717005530710464653953442304152949751188004859279808422528703582230984623824300520399132488666672924401992326959849078941561170635749350452330894140853369054051885466015608599821871626094403427665592215604617328028215319033338442176065213988963434144188434464793459910535618091606077565289362539873531616430413418425277775558731129893252016254612477387632191361795383591467137483321433834226218110435820469951654371279749382468054466783977978480827287661436260041839343174865842149485606157055108081987772426248655644248236020129543104750129614072659837018822759635419084865952348418714827026360306813239568
theorem cov3 : cover 3 pack3 96 := by decide +kernel
theorem inc3 : incl pack3 96 adj3 := by decide +kernel

def pack5 : Nat := 21580967764357404595789454139396198459993454387224932173473547194526824743944400584820835146180354764266920928533852103068249292647797359683076901302331584293343487779241909678848247256162813439572097059803688669323967637713155119149508373126827049779226774971186847764211360857128617444947912230594870271662800206250244325329971874836518948423950971203878777387569257704596163675843060201140644601266420537887198967420534107047797117213934322589159426566845789516922689408095761878203954895949078048525181474684158357181858118907196552767795317142341097537084589948058465686632529310212716124677279716709775459332510947388339550098874296866347601545251142324286167082903767372902033830084885593399716669741369348
theorem cov5 : cover 5 pack5 95 := by decide +kernel
theorem inc5 : incl pack5 95 adj5 := by decide +kernel

end Check18
open Check18 in
theorem clique18 (s : ℕ) (hs : s = 3 ∨ s = 5) (T : Finset (Finset Sq18)) (ht : T.card = 10)
    (hm : ∀ x ∈ T, x ⊆ grid18 s ∧ x.card = 4 ∧ (x.image Prod.fst).card = 4 ∧ (x.image Prod.snd).card = 4)
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).card ≤ 1) : False := by
  rcases hs with rfl|rfl
  · obtain ⟨_,h⟩ := reduction cov3 inc3 T ht hm hp
    exact no3 h
  · obtain ⟨_,h⟩ := reduction cov5 inc5 T ht hm hp
    exact no5 h
#print axioms clique18

end




theorem solution : CWBounds.UpperBound 18 6 5 71 := by
  intro C h
  by_contra! hn
  obtain ⟨a,b,c,hab,hac,hbc,h20,h5,h5',miss⟩ := global18 C h hn
  obtain ⟨G,hr,hc,red⟩ := Reduce18.reduce h hab hac hbc h20 h5 h5' miss
  obtain ⟨s,f,g,hs,hg⟩ := norm18 G hr hc
  obtain ⟨T,ht,hm,hp⟩ := red s f g hg
  exact clique18 s hs T ht hm hp

#print axioms solution
