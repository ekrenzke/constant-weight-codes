import Stats33
import Grid33

/-!
Two intersecting pure rows with different mates lead to a grid. The ordinary
cells index rows meeting both, the flags index their mates. External high
points that meet another row through the intersection are the grid points;
their rows through that intersection give the four groups.
-/
open Finset
namespace P33
namespace Build
variable {P : Design} {X Y : Row} {t : Pt}

lemma high {i : Pt} (hi : i ∈ P.high) : P.d i = 0 ∧ (P.T i).card = 6 := by
  have h : P.d i = 0 := by simpa [Design.high, Design.low] using hi
  have := P.col i
  exact ⟨h, by unfold Design.d at h; omega⟩

lemma clean (hx : X ∈ P.pure) : P.R X ⊆ P.high := (mem_filter.mp hx).2

lemma mate (hx : X ∈ P.pure) : ∃ B, P.away X = {B} := by
  rw [← card_eq_one, P.away_card, sum_eq_zero (fun i hi => (high (clean hx hi)).1)]
  rfl

lemma uniq {a b : Row} {u v : Pt} (h : u ≠ v)
    (hua : u ∈ P.R a) (hub : u ∈ P.R b) (hva : v ∈ P.R a) (hvb : v ∈ P.R b) : a = b := by
  by_contra hab
  exact h (card_le_one.mp (P.lin a b hab) _ (mem_inter.mpr ⟨hua,hub⟩)
    _ (mem_inter.mpr ⟨hva,hvb⟩))

/-- Rows not through t. -/
def rest (P : Design) (t : Pt) := univ \ P.T t
lemma outside {a} (ha : a ∈ rest P t) : t ∉ P.R a :=
  fun h => (mem_sdiff.mp ha).2 ((P.inc a t).mp h)

/-- Each axis gives labels 0..4 to one of the pure rows minus t. Label 5
is reserved for the unique row missing it. Label 0 is assigned so that
the other exceptional row has this label. -/
structure Axis (P : Design) (t : Pt) (X A B : Row) where
  c : Row → ℕ
  l : ℕ → Pt
  lmem : ∀ k, k < 5 → l k ∈ (P.R X).erase t
  flag : c A = 0
  maxc : ∀ a ∈ rest P t, c a ≤ 5
  miss : ∀ a ∈ rest P t, c a = 5 ↔ a = B
  hit : ∀ a ∈ rest P t, ∀ k, k < 5 → (c a = k ↔ l k ∈ P.R a)

variable {A B : Row}
lemma mkAxis (tx : t ∈ P.R X) (ha : A ∈ rest P t)
    (hab : A ≠ B) (hb : P.away X = {B}) : Nonempty (Axis P t X A B) := by
  classical
  let U := (P.R X).erase t
  have us : U.card = 5 := by rw [show U = _ from rfl, card_erase_of_mem tx, P.row]
  have ex : ∀ a ∈ rest P t, a ≠ B → ∃ u, u ∈ U ∧ u ∈ P.R a := by
    intro a h h'
    have hn : a ∉ P.away X := by simpa [hb] using h'
    have hn' : ¬Disjoint (P.R X) (P.R a) := by simpa [Design.away] using hn
    obtain ⟨u,hxu,hau⟩ := not_disjoint_iff.mp hn'
    exact ⟨u,mem_erase.mpr ⟨by intro e; subst u; exact outside h hau, hxu⟩, hau⟩
  obtain ⟨u,hu,hau⟩ := ex A ha hab
  let f := equivFinOfCardEq us
  let e := f.trans (Equiv.swap (f ⟨u, hu⟩) 0)
  let l : ℕ → Pt := fun k => if h : k < 5 then (e.symm ⟨k,h⟩).val else t
  have lm (k) (hk : k < 5) : l k ∈ U := by simp [l, hk]
  have l0 : l 0 = u := by
    have h : e ⟨u,hu⟩ = 0 := by simp [e]
    have h' := e.symm_apply_eq.mpr h.symm
    simpa [l] using congrArg Subtype.val h'
  have li (i j : ℕ) (hi : i < 5) (hj : j < 5) (h : l i = l j) : i = j := by
    simp only [l, dite_eq_left hi, dite_eq_left hj] at h
    exact congrArg Fin.val (e.symm.injective (Subtype.ext h))
  have allc : ∀ a : Row, ∃ k : ℕ, a ∈ rest P t → k ≤ 5 ∧ (k = 5 ↔ a = B) ∧
      ∀ j, j < 5 → (k = j ↔ l j ∈ P.R a) := by
    intro a
    by_cases h : a ∈ rest P t
    · by_cases h' : a = B
      · have hh : a ∈ P.away X := by simp [hb,h']
        refine ⟨5, fun _ => ⟨le_rfl, by simp [h'], ?_⟩⟩
        intro j hj
        exact iff_of_false (by omega) (disjoint_left.mp (mem_filter.mp hh).2
          (mem_erase.mp (lm j hj)).2)
      obtain ⟨v,hv,hav⟩ := ex a h h'
      let k := (e ⟨v,hv⟩).val
      have hk : k < 5 := (e ⟨v,hv⟩).isLt
      have hl : l k = v := by simp [l, k]
      refine ⟨k, fun _ => ⟨hk.le, iff_of_false (by omega) h', ?_⟩⟩
      intro j hj
      refine ⟨fun he => by rw [← he,hl]; exact hav, fun hj' => li k j hk hj ?_⟩
      rw [hl]
      by_contra hvj
      have hx' := uniq hvj (mem_erase.mp hv).2 hav (mem_erase.mp (lm j hj)).2 hj'
      exact outside h (hx' ▸ tx)
    · exact ⟨0, by simp [h]⟩
  choose c hc using allc
  exact ⟨⟨c,l,lm, ((hc A ha).2.2 0 (by decide)).mpr (l0.symm ▸ hau),
    fun a h => (hc a h).1, fun a h => (hc a h).2.1, fun a h => (hc a h).2.2⟩⟩

variable (x : Axis P t X A B) (y : Axis P t Y B A)

def fiber (x : Axis P t X A B) (k : ℕ) := (rest P t).filter (fun a => x.c a = k)

lemma extra (tx : t ∈ P.R X) {i} (h : i ∈ (P.R X).erase t) :
    rest P t ∩ P.T i = (P.T i).erase X := by
  ext a
  simp only [rest, mem_inter, mem_sdiff, mem_univ, true_and, mem_erase, ← P.inc]
  constructor
  · rintro ⟨ha, hi⟩
    exact ⟨fun e => ha (e.symm ▸ tx), hi⟩
  · rintro ⟨ha,hi⟩
    exact ⟨fun ht => ha (uniq (mem_erase.mp h).1 hi (mem_erase.mp h).2 ht tx), hi⟩

lemma fiber_card (tx : t ∈ P.R X) (hx : X ∈ P.pure) (k : ℕ) (hk : k < 5) :
    (fiber x k).card = 5 := by
  have hf : fiber x k = rest P t ∩ P.T (x.l k) := by
    ext a
    simp only [fiber, mem_filter, mem_inter, ← P.inc]
    exact and_congr_right fun ha => x.hit a ha k hk
  have hl := x.lmem k hk
  rw [hf, extra tx hl, card_erase_of_mem ((P.inc _ _).mp (mem_erase.mp hl).2),
    (high (clean hx (mem_erase.mp hl).2)).2]

lemma axes_ne (tx : t ∈ P.R X) (ty : t ∈ P.R Y) (hxy : X ≠ Y)
    {i j} (hi : i ∈ (P.R X).erase t) (hj : j ∈ (P.R Y).erase t) : i ≠ j := by
  intro e
  subst j
  exact hxy (uniq (mem_erase.mp hi).1 (mem_erase.mp hi).2 (mem_erase.mp hj).2 tx ty)

lemma pair_eq (tx : t ∈ P.R X) (ty : t ∈ P.R Y) (hxy : X ≠ Y)
    {a b} (ha : a ∈ rest P t) (hb : b ∈ rest P t) (hx : x.c a = x.c b)
    (hy : y.c a = y.c b) : a = b := by
  by_cases h : x.c a = 5
  · exact ((x.miss a ha).mp h).trans ((x.miss b hb).mp (hx.symm.trans h)).symm
  by_cases h' : y.c a = 5
  · exact ((y.miss a ha).mp h').trans ((y.miss b hb).mp (hy.symm.trans h')).symm
  have xc := lt_of_le_of_ne (x.maxc a ha) h
  have yc := lt_of_le_of_ne (y.maxc a ha) h'
  exact uniq (axes_ne tx ty hxy (x.lmem _ xc) (y.lmem _ yc))
    ((x.hit a ha _ xc).mp rfl) ((x.hit b hb _ xc).mp hx.symm)
    ((y.hit a ha _ yc).mp rfl) ((y.hit b hb _ yc).mp hy.symm)

lemma cross_image (tx : t ∈ P.R X) (ty : t ∈ P.R Y) (hxy : X ≠ Y)
    (hx : X ∈ P.pure) (k : ℕ) (hk : k < 5) : ((fiber x k).image y.c).card = 5 := by
  rw [← fiber_card x tx hx k hk, card_image_iff]
  intro a ha b hb hy
  obtain ⟨ha,ka⟩ := mem_filter.mp ha
  obtain ⟨hb,kb⟩ := mem_filter.mp hb
  exact pair_eq x y tx ty hxy ha hb (ka.trans kb.symm) hy

/-- Each nonzero x-fiber hits every y-label; y-fiber 0 also contains B,
so it cannot contain a row in x-fiber 0. -/
lemma no_origin (tx : t ∈ P.R X) (ty : t ∈ P.R Y) (hxy : X ≠ Y)
    (hx : X ∈ P.pure) (hy : Y ∈ P.pure) (hB : B ∈ rest P t)
    {a} (ha : a ∈ rest P t) (hx0 : x.c a = 0) (hy0 : y.c a = 0) : False := by
  have filled (k) (hk : k < 5) (hn : k ≠ 0) : (fiber x k).image y.c = range 5 := by
    apply eq_of_subset_of_card_le _ (by rw [cross_image x y tx ty hxy hx k hk,card_range])
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨hb,kb⟩ := mem_filter.mp hb
    apply mem_range.mpr
    apply lt_of_le_of_ne (y.maxc b hb)
    intro e
    obtain rfl := (y.miss b hb).mp e
    exact hn (kb.symm.trans x.flag)
  have big : range 6 ⊆ (fiber y 0).image x.c := by
    intro k hk
    have hk := mem_range.mp hk
    by_cases h : k = 5
    · exact mem_image.mpr ⟨B, mem_filter.mpr ⟨hB,y.flag⟩, h.symm ▸ (x.miss B hB).mpr rfl⟩
    by_cases h' : k = 0
    · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,hy0⟩, hx0.trans h'.symm⟩
    have h0 : 0 ∈ (fiber x k).image y.c := by rw [filled k (by omega) h']; decide
    obtain ⟨b,hb,kb⟩ := mem_image.mp h0
    obtain ⟨hb,bb⟩ := mem_filter.mp hb
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,kb⟩,bb⟩
  have := card_le_card big
  rw [card_range, cross_image y x ty tx hxy.symm hy 0 (by decide)] at this
  omega

/-- Explicit coordinates, with a default for rows through t. -/
def encode (x : Axis P t X A B) (y : Axis P t Y B A) (a : Row) : Fin 26 :=
  ⟨(if y.c a = 5 then 0 else 5 * x.c a + y.c a) % 26, Nat.mod_lt _ (by decide)⟩

lemma coords (tx : t ∈ P.R X) (ty : t ∈ P.R Y) (hxy : X ≠ Y)
    (hx : X ∈ P.pure) (hy : Y ∈ P.pure) (hB : B ∈ rest P t) {a} (ha : a ∈ rest P t) :
    gx (encode x y a) = x.c a ∧ gy (encode x y a) = y.c a := by
  have hxc := x.maxc a ha
  have hyc := y.maxc a ha
  have hx5 : x.c a = 5 → y.c a = 0 := fun he => ((x.miss a ha).mp he).symm ▸ y.flag
  have hy5 : y.c a = 5 → x.c a = 0 := fun he => ((y.miss a ha).mp he).symm ▸ x.flag
  have h0 := no_origin x y tx ty hxy hx hy hB ha
  simp only [gx, gy, encode, Fin.ext_iff, Fin.val_zero]
  by_cases h : y.c a = 5
  · simp [h,hy5 h]
  rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
  have nn : 5 * x.c a + y.c a ≠ 0 := fun hh => h0 (by omega) (by omega)
  rw [ite_eq_right nn]
  constructor <;> omega

lemma coord_same {i} (hi : i ∉ P.R X) {a b : Row}
    (ha : a ∈ rest P t ∩ P.T i) (hb : b ∈ rest P t ∩ P.T i)
    (he : x.c a = x.c b) : a = b := by
  obtain ⟨ha,hia⟩ := mem_inter.mp ha
  obtain ⟨hb,hib⟩ := mem_inter.mp hb
  by_cases h : x.c a = 5
  · exact ((x.miss a ha).mp h).trans ((x.miss b hb).mp (he.symm.trans h)).symm
  have xc := lt_of_le_of_ne (x.maxc a ha) h
  have ne : i ≠ x.l (x.c a) := fun e => hi (e.symm ▸ (mem_erase.mp (x.lmem _ xc)).2)
  exact uniq ne ((P.inc a i).mpr hia) ((P.inc b i).mpr hib)
    ((x.hit a ha _ xc).mp rfl) ((x.hit b hb _ xc).mp he.symm)

lemma labels {i} (hi : i ∉ P.R X) :
    ((rest P t ∩ P.T i).image x.c).card = (rest P t ∩ P.T i).card :=
  card_image_iff.mpr (fun _ ha _ hb h => coord_same x hi ha hb h)

include x
/-- Ungrouped high points hit both flags, hence there is at most one. -/
lemma must_flag {i} (hi : i ∉ P.R X) (h : (rest P t ∩ P.T i).card = 6) :
    B ∈ P.T i := by
  by_contra hn
  have hh : (rest P t ∩ P.T i).image x.c ⊆ range 5 := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    obtain ⟨ha,hi⟩ := mem_inter.mp ha
    exact mem_range.mpr (lt_of_le_of_ne (x.maxc a ha) (fun he => hn
      (((x.miss a ha).mp he) ▸ hi)))
  have := card_le_card hh
  rw [labels x hi, h, card_range] at this
  omega

/-- Each flag in the pattern of a grouped point costs a gap to the opposite axis. -/
lemma flag_gap (tx : t ∈ P.R X) {i} (hi : i ∉ P.R X) (h : (rest P t ∩ P.T i).card = 5)
    (hB : B ∈ rest P t) (hb : B ∈ P.T i) :
    1 ≤ (P.gap i ∩ (P.R X).erase t).card := by
  have hh : ¬range 6 ⊆ (rest P t ∩ P.T i).image x.c := by
    intro hh
    have := card_le_card hh
    rw [labels x hi,h,card_range] at this
    omega
  obtain ⟨k,hk,hn⟩ := not_subset.mp hh
  have hk' : k < 5 := by
    have := mem_range.mp hk
    by_contra! hn'
    have he : k = 5 := by omega
    exact hn (mem_image.mpr ⟨B,mem_inter.mpr ⟨hB,hb⟩,((x.miss B hB).mpr rfl).trans he.symm⟩)
  have hl := x.lmem k hk'
  apply card_pos.mpr
  refine ⟨x.l k, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hl⟩⟩
  · intro e; exact hi (e.symm ▸ (mem_erase.mp hl).2)
  apply disjoint_left.mpr
  intro a ha hla
  have hax : a ≠ X := by intro e; subst a; exact hi ((P.inc X i).mpr ha)
  have hur : a ∈ rest P t := mem_sdiff.mpr ⟨mem_univ _,fun h' =>
    hax (uniq (mem_erase.mp hl).1 ((P.inc a _).mpr hla) (mem_erase.mp hl).2
      ((P.inc a t).mpr h') tx)⟩
  exact hn (mem_image.mpr ⟨a,mem_inter.mpr ⟨hur,ha⟩,
    (x.hit a hur k hk').mpr ((P.inc _ _).mpr hla)⟩)
omit x

/-- Grouped high points are the neighbors of t outside X ∪ Y. -/
def out (P : Design) (X Y : Row) := P.high \ (P.R X ∪ P.R Y)
def S (P : Design) (X Y : Row) (t : Pt) := out P X Y \ P.gap t
lemma out_info {i} (hi : i ∈ out P X Y) : i ∈ P.high ∧ i ∉ P.R X ∧ i ∉ P.R Y := by
  simpa [out] using hi
lemma info {i} (hi : i ∈ S P X Y t) : i ∈ P.high ∧ i ∉ P.R X ∧ i ∉ P.R Y :=
  out_info (mem_sdiff.mp hi).1

lemma out_card (P : Design) (X Y : Row) (tx : t ∈ P.R X) (ty : t ∈ P.R Y) :
    16 ≤ (out P X Y).card := by
  have hc : 1 ≤ (P.R X ∩ P.R Y).card := card_pos.mpr ⟨t,mem_inter.mpr ⟨tx,ty⟩⟩
  have h := card_union_add_card_inter (P.R X) (P.R Y)
  rw [P.row, P.row] at h
  have hl := P.low_card
  have hf := card_sdiff_add_card_eq_card (subset_univ P.low)
  have hh := card_sdiff_add_card_inter P.high (P.R X ∪ P.R Y)
  have hk : (P.high ∩ (P.R X ∪ P.R Y)).card ≤ (P.R X ∪ P.R Y).card :=
    card_le_card inter_subset_right
  rw [card_univ, show Fintype.card Pt = 33 from Fintype.card_fin _] at hf
  unfold out Design.high at *
  omega

def groups (P : Design) (X Y : Row) (t : Pt) := P.T t \ {X,Y}

lemma group_exists (tx : t ∈ P.R X) {i} (hi : i ∈ S P X Y t) :
    ∃ a ∈ groups P X Y t, a ∈ P.T i := by
  obtain ⟨-,hx,hy⟩ := info hi
  have hn : ¬Disjoint (P.T t) (P.T i) := fun h => (mem_sdiff.mp hi).2
    (mem_filter.mpr ⟨mem_univ _, fun e => hx (e ▸ tx), h⟩)
  obtain ⟨a,ha,h⟩ := not_disjoint_iff.mp hn
  have hax : a ≠ X := fun e => hx ((P.inc X i).mpr (e ▸ h))
  have hay : a ≠ Y := fun e => hy ((P.inc Y i).mpr (e ▸ h))
  exact ⟨a,mem_sdiff.mpr ⟨ha, by simp [hax,hay]⟩,h⟩

lemma six {i} (hi : i ∈ out P X Y ∩ P.gap t) : (rest P t ∩ P.T i).card = 6 := by
  have hg := (mem_filter.mp (mem_inter.mp hi).2).2.2
  have h : rest P t ∩ P.T i = P.T i := by
    apply inter_eq_right.mpr
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _, disjoint_right.mp hg ha⟩
  rw [h]
  exact (high (out_info (mem_inter.mp hi).1).1).2

include x y in
lemma grouped_size (tx : t ∈ P.R X) (ty : t ∈ P.R Y) (hab : A ≠ B) : 15 ≤ (S P X Y t).card := by
  have h : (out P X Y ∩ P.gap t).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨-,hix,hiy⟩ := out_info (mem_inter.mp hi).1
    obtain ⟨-,hjx,hjy⟩ := out_info (mem_inter.mp hj).1
    by_contra hij
    exact hab (uniq hij ((P.inc _ _).mpr (must_flag y hiy (six hi)))
      ((P.inc _ _).mpr (must_flag x hix (six hi))) ((P.inc _ _).mpr (must_flag y hjy (six hj)))
      ((P.inc _ _).mpr (must_flag x hjx (six hj))))
  have := card_sdiff_add_card_inter (out P X Y) (P.gap t)
  have := out_card P X Y tx ty
  unfold S
  omega

structure Chart (P : Design) (X Y : Row) (t : Pt) where
  A : Row
  B : Row
  hA : A ∈ rest P t
  hB : B ∈ rest P t
  hab : A ≠ B
  tx : t ∈ P.R X
  ty : t ∈ P.R Y
  hxy : X ≠ Y
  hx : X ∈ P.pure
  hy : Y ∈ P.pure
  x : Axis P t X A B
  y : Axis P t Y B A
  Z : Fin 4 ≃ ↥(groups P X Y t)
  g : Pt → Fin 4
  gr : ∀ i ∈ S P X Y t, (Z (g i)).val ∈ P.T i

lemma chart (hx : X ∈ P.pure) (hy : Y ∈ P.pure) (tx : t ∈ P.R X) (ty : t ∈ P.R Y)
    (hne : P.away X ≠ P.away Y) : Nonempty (Chart P X Y t) := by
  classical
  have hxy : X ≠ Y := fun e => hne (congrArg P.away e)
  obtain ⟨A, hA⟩ := mate hy
  obtain ⟨B, hB⟩ := mate hx
  have hab : A ≠ B := fun e => hne (by rw [hA,hB,e])
  have hA' : A ∈ rest P t := mem_sdiff.mpr ⟨mem_univ _, fun h =>
    disjoint_left.mp (mem_filter.mp (show A ∈ P.away Y by simp [hA])).2 ty ((P.inc A t).mpr h)⟩
  have hB' : B ∈ rest P t := mem_sdiff.mpr ⟨mem_univ _, fun h =>
    disjoint_left.mp (mem_filter.mp (show B ∈ P.away X by simp [hB])).2 tx ((P.inc B t).mpr h)⟩
  obtain ⟨x⟩ := mkAxis tx hA' hab hB
  obtain ⟨y⟩ := mkAxis ty hB' hab.symm hA
  have h : (groups P X Y t).card = 4 := by
    have ht : ({X,Y} : Finset Row) ⊆ P.T t := by
      intro a ha; simp at ha; rcases ha with rfl|rfl <;> simp [← P.inc,tx,ty]
    rw [groups, card_sdiff_of_subset ht, (high (clean hx tx)).2]
    simp [hxy]
  let Z := (equivFinOfCardEq h).symm
  have gg (i) : ∃ j : Fin 4, i ∈ S P X Y t → (Z j).val ∈ P.T i := by
    by_cases hi : i ∈ S P X Y t
    · obtain ⟨a,ha,ha'⟩ := group_exists tx hi
      exact ⟨Z.symm ⟨a,ha⟩, fun _ => by simpa using ha'⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose g gr using gg
  exact ⟨⟨A,B,hA',hB',hab,tx,ty,hxy,hx,hy,x,y,Z,g,gr⟩⟩

namespace Chart
variable (C : Chart P X Y t)

def f := encode C.x C.y
def p (i : Pt) := (rest P t ∩ P.T i).image C.f
lemma xy {a} (ha : a ∈ rest P t) : gx (C.f a) = C.x.c a ∧ gy (C.f a) = C.y.c a :=
  coords C.x C.y C.tx C.ty C.hxy C.hx C.hy C.hB ha
lemma inj {a b} (ha : a ∈ rest P t) (hb : b ∈ rest P t) (he : C.f a = C.f b) : a = b := by
  apply pair_eq C.x C.y C.tx C.ty C.hxy ha hb
  · rw [← (C.xy ha).1, he, (C.xy hb).1]
  · rw [← (C.xy ha).2, he, (C.xy hb).2]
lemma group_mem (k) : (C.Z k).val ∈ P.T t := (mem_sdiff.mp (C.Z k).property).1
lemma sizeG (k) : ((S P X Y t).filter fun i => C.g i = k).card ≤ 5 := by
  have h : ((P.R (C.Z k).val).erase t).card = 5 := by
    rw [card_erase_of_mem ((P.inc _ _).mpr (C.group_mem k)), P.row]
  rw [← h]
  apply card_le_card
  intro i hit
  obtain ⟨hi,hg⟩ := mem_filter.mp hit
  subst k
  exact mem_erase.mpr ⟨fun e => (info hi).2.1 (e.symm ▸ C.tx), (P.inc _ _).mpr (C.gr i hi)⟩

lemma group_eq {i} (hi : i ∈ S P X Y t) {a} (ha : a ∈ P.T i) (ht : a ∈ P.T t) :
    a = (C.Z (C.g i)).val :=
  uniq (fun e => (info hi).2.1 (e.symm ▸ C.tx) : i ≠ t)
    ((P.inc _ _).mpr ha) ((P.inc _ _).mpr (C.gr i hi)) ((P.inc _ _).mpr ht)
    ((P.inc _ _).mpr (C.group_mem _))

include C in
lemma five {i} (hi : i ∈ S P X Y t) : (rest P t ∩ P.T i).card = 5 := by
  have h : rest P t ∩ P.T i = (P.T i).erase (C.Z (C.g i)).val := by
    ext a
    simp only [rest, mem_inter, mem_sdiff, mem_univ, true_and, mem_erase]
    exact ⟨fun ⟨ht,ha⟩ => ⟨fun e => ht (e.symm ▸ C.group_mem _),ha⟩,
      fun ⟨hne,ha⟩ => ⟨fun ht => hne (C.group_eq hi ha ht),ha⟩⟩
  rw [h, card_erase_of_mem (C.gr _ hi), (high (info hi).1).2]

lemma card {i} (hi : i ∈ S P X Y t) : (C.p i).card = 5 := by
  rw [p, ← C.five hi, card_image_iff]
  exact fun _ ha _ hb => C.inj (mem_inter.mp ha).1 (mem_inter.mp hb).1

lemma hor {i} (hi : i ∈ S P X Y t) (a b : Fin 26) (ha : a ∈ C.p i) (hb : b ∈ C.p i)
    (he : gx a = gx b) : a = b := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
  rw [(C.xy (mem_inter.mp hc).1).1, (C.xy (mem_inter.mp hd).1).1] at he
  exact congrArg C.f (coord_same C.x (info hi).2.1 hc hd he)
lemma ver {i} (hi : i ∈ S P X Y t) (a b : Fin 26) (ha : a ∈ C.p i) (hb : b ∈ C.p i)
    (he : gy a = gy b) : a = b := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
  rw [(C.xy (mem_inter.mp hc).1).2, (C.xy (mem_inter.mp hd).1).2] at he
  exact congrArg C.f (coord_same C.y (info hi).2.2 hc hd he)

lemma common {i j : Pt} {a} (hai : a ∈ C.p i) (haj : a ∈ C.p j) :
    ∃ u ∈ P.T i ∩ P.T j, u ∈ rest P t ∧ C.f u = a := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hai
  obtain ⟨d,hd,h⟩ := mem_image.mp haj
  obtain ⟨hc',hci⟩ := mem_inter.mp hc
  obtain ⟨hd',hdj⟩ := mem_inter.mp hd
  have e := C.inj hd' hc' h
  subst d
  exact ⟨c,mem_inter.mpr ⟨hci,hdj⟩,hc',rfl⟩

lemma lin {i j : Pt} (h : i ≠ j) : (C.p i ∩ C.p j).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨u,hu,_,rfl⟩ := C.common (mem_inter.mp ha).1 (mem_inter.mp ha).2
  obtain ⟨v,hv,_,rfl⟩ := C.common (mem_inter.mp hb).1 (mem_inter.mp hb).2
  exact congrArg C.f (card_le_one.mp (P.dualLin _ _ h) u hu v hv)

lemma same {i j} (hi : i ∈ S P X Y t) (hj : j ∈ S P X Y t) (h : i ≠ j)
    (he : C.g i = C.g j) : Disjoint (C.p i) (C.p j) := by
  apply disjoint_left.mpr
  intro a hai haj
  obtain ⟨u,hu,hr,rfl⟩ := C.common hai haj
  have hv : (C.Z (C.g i)).val ∈ P.T i ∩ P.T j :=
    mem_inter.mpr ⟨C.gr _ hi, by rw [he]; exact C.gr _ hj⟩
  have e := card_le_one.mp (P.dualLin _ _ h) _ hu _ hv
  exact (mem_sdiff.mp hr).2 (e.symm ▸ C.group_mem _)

def missed (i : Pt) := (S P X Y t).filter (fun j => C.g j ≠ C.g i ∧ Disjoint (C.p i) (C.p j))

lemma missed_gap {i} (hi : i ∈ S P X Y t) : C.missed i ⊆ P.gap i := by
  intro j hj
  obtain ⟨hj,hg,hd⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_univ _, fun e => hg (congrArg C.g e.symm), disjoint_left.mpr ?_⟩
  intro a ha hb
  by_cases ht : a ∈ P.T t
  · exact hg (C.Z.injective (Subtype.ext ((C.group_eq hj hb ht).symm.trans (C.group_eq hi ha ht))))
  · have hr : a ∈ rest P t := mem_sdiff.mpr ⟨mem_univ _,ht⟩
    exact disjoint_left.mp hd (mem_image_of_mem _ (mem_inter.mpr ⟨hr,ha⟩))
      (mem_image_of_mem _ (mem_inter.mpr ⟨hr,hb⟩))

lemma flag_card {i} (hi : i ∈ S P X Y t) :
    (C.p i ∩ {0,25}).card ≤ (P.gap i ∩ (P.R X).erase t).card + (P.gap i ∩ (P.R Y).erase t).card := by
  have hx : (C.p i ∩ {25}).card ≤ (P.gap i ∩ (P.R X).erase t).card := by
    by_cases h : 25 ∈ C.p i
    · obtain ⟨a,ha,hf⟩ := mem_image.mp h
      obtain ⟨ha,hi'⟩ := mem_inter.mp ha
      have hm := (C.x.miss _ ha).mp ((C.xy ha).1.symm.trans (by rw [hf]; decide))
      exact le_trans (card_le_one.mpr (fun b hb c hc => by
        simpa using (mem_singleton.mp (mem_inter.mp hb).2).trans (mem_singleton.mp (mem_inter.mp hc).2).symm))
        (flag_gap C.x C.tx (info hi).2.1 (C.five hi) C.hB (hm ▸ hi'))
    · simp [h]
  have hy : (C.p i ∩ {0}).card ≤ (P.gap i ∩ (P.R Y).erase t).card := by
    by_cases h : 0 ∈ C.p i
    · obtain ⟨a,ha,hf⟩ := mem_image.mp h
      obtain ⟨ha,hi'⟩ := mem_inter.mp ha
      have hm := (C.y.miss _ ha).mp ((C.xy ha).2.symm.trans (by rw [hf]; decide))
      exact le_trans (card_le_one.mpr (fun b hb c hc => by
        simpa using (mem_singleton.mp (mem_inter.mp hb).2).trans (mem_singleton.mp (mem_inter.mp hc).2).symm))
        (flag_gap C.y C.ty (info hi).2.2 (C.five hi) C.hA (hm ▸ hi'))
    · simp [h]
  have hf : C.p i ∩ {0,25} = C.p i ∩ {25} ∪ C.p i ∩ {0} := by
    ext a; simp; tauto
  rw [hf]
  exact (card_union_le _ _).trans (Nat.add_le_add hx hy)

lemma gap {i} (hi : i ∈ S P X Y t) : (C.missed i).card + (C.p i ∩ {0,25}).card ≤ 2 := by
  let L := P.gap i ∩ (P.R X).erase t
  let R := P.gap i ∩ (P.R Y).erase t
  have d1 : Disjoint L R := by
    apply disjoint_left.mpr
    intro a ha hb
    exact axes_ne C.tx C.ty C.hxy (mem_inter.mp ha).2 (mem_inter.mp hb).2 rfl
  have d2 : Disjoint (C.missed i) (L ∪ R) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨-,hx,hy⟩ := info (mem_filter.mp ha).1
    rcases mem_union.mp hb with hb|hb
    · exact hx (mem_erase.mp (mem_inter.mp hb).2).2
    · exact hy (mem_erase.mp (mem_inter.mp hb).2).2
  have hu : C.missed i ∪ (L ∪ R) ⊆ P.gap i := union_subset (C.missed_gap hi)
    (union_subset inter_subset_left inter_subset_left)
  have := card_le_card hu
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, P.gap_card, (high (info hi).1).1] at this
  exact le_trans (Nat.add_le_add_left (C.flag_card hi) _) this

end Chart
end Build
open Build

theorem gridOf (P : Design) (X Y : Row) (hx : X ∈ P.pure) (hy : Y ∈ P.pure)
    (ht : ¬Disjoint (P.R X) (P.R Y)) (hne : P.away X ≠ P.away Y) : Nonempty Grid := by
  obtain ⟨t,tx,ty⟩ := not_disjoint_iff.mp ht
  obtain ⟨C⟩ := chart hx hy tx ty hne
  have hs := grouped_size C.x C.y tx ty C.hab
  exact ⟨{
    S := S P X Y t, g := C.g, p := C.p, size := by omega
    sizeG := C.sizeG
    card := fun _ hi => C.card hi
    hor := fun _ hi _ _ ha hb e _ => C.hor hi _ _ ha hb e
    ver := fun _ hi _ _ ha hb e _ => C.ver hi _ _ ha hb e
    same := fun _ hi _ hj => C.same hi hj
    lin := fun _ _ _ _ h => C.lin h
    gap := fun _ hi => C.gap hi
  }⟩
end P33
#print axioms P33.gridOf
