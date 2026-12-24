import CWBounds
/-
  Singleton intersections vs the binary rank.  All counts of edges are ordered.
-/
open CWBounds Finset
namespace Singletons

abbrev W (n : ℕ) := Finset (Fin n)
variable {n : ℕ} {C R : Finset (W n)} {x y : W n}
variable {p : ℕ}

lemma odd_wt (p : ℕ) : (↑(7+2*p : ℕ) : ZMod 2) = 1 := by
  rw [Nat.cast_add,Nat.cast_mul,show (↑(2:ℕ):ZMod 2) = 0 by decide, zero_mul, add_zero]
  decide

def edge (x y : W n) := if (x ∩ y).card = 1 then 1 else 0
def deg (C : Finset (W n)) (x : W n) := ∑ y ∈ C, edge x y
def indep (R : Finset (W n)) := ∀ x ∈ R, ∀ y ∈ R, edge x y = 0
def alpha (C : Finset (W n)) (h : ℕ) := ∀ R ⊆ C, indep R → R.card ≤ h

lemma hit (hc : IsCode n (10+4*p) (7+2*p) C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    (x ∩ y).card ≤ 2 := by
  have h := (hc.2 x hx y hy hne).trans (card_union_le _ _)
  have h₁ := card_sdiff_add_card_inter x y
  have h₂ := card_sdiff_add_card_inter y x
  rw [inter_comm] at h₂
  rw [hc.1 x hx] at h₁
  rw [hc.1 y hy] at h₂
  omega

lemma diag (hc : IsCode n (10+4*p) (7+2*p) C) (hx : x ∈ C) : edge x x = 0 := by
  simp only [edge, inter_self, hc.1 x hx]; split <;> omega

def vec (x : W n) (i : Fin n) : ZMod 2 := if i ∈ x then 1 else 0

def dot (v w : Fin n → ZMod 2) := ∑ i, v i * w i

lemma dot_vec (x y : W n) : dot (vec x) (vec y) = ((x ∩ y).card : ZMod 2) := by
  have eq : univ.filter (fun i => i ∈ x ∧ i ∈ y) = x ∩ y := by ext; simp
  rw [← eq, ← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ x <;> simp [vec, hi]

lemma off (hc : IsCode n (10+4*p) (7+2*p) C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    dot (vec x) (vec y) = (edge x y : ZMod 2) := by
  rw [dot_vec]
  unfold edge
  have := hit hc hx hy hne
  interval_cases (x ∩ y).card <;> decide

lemma orth (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (f : ↥R → ZMod 2) (z : ↥R) :
    dot (∑ y : ↥R, f y • vec y.val) (vec z.val) = f z := by
  calc
    _ = ∑ y : ↥R, f y * dot (vec y.val) (vec z.val) := by
      simp only [dot, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have e := Finset.sum_apply (M:=fun _ : Fin n => ZMod 2) i (univ : Finset ↥R) (fun y => f y • vec y.val)
      exact (congrArg (· * vec z.val i) e).trans (by rw [sum_mul]; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
    _ = _ := by
      rw [sum_eq_single_of_mem z (mem_univ _)]
      · rw [dot_vec, inter_self, hc.1 _ (hr z.property), odd_wt p, mul_one]
      intro y _ h
      rw [off hc (hr y.property) (hr z.property) (fun he => h (Subtype.ext he)),
          hi _ y.property _ z.property, Nat.cast_zero, mul_zero]

lemma lin (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R) :
    LinearIndependent (ZMod 2) (fun z : ↥R => vec z.val) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f hf z
  rw [← orth hc hr hi f z, hf]
  simp [dot]

lemma rank (hc : IsCode n (10+4*p) (7+2*p) C) : alpha C n := by
  intro R hr hi
  simpa [Module.finrank_pi] using (lin hc hr hi).fintype_card_le_finrank

lemma rank' (hc : IsCode n (10+4*p) (7+2*p) C) (hx : x ∈ C) (hd : deg C x ≤ 2) :
    alpha (C.erase x) (n-1) := by
  intro R hr hi
  have hs : R ⊆ C := Subset.trans hr (erase_subset _ _)
  have hrank := rank hc R hs hi
  by_contra bad
  have he : R.card = n := by omega
  have hn : Nonempty ↥R := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
    exact ⟨⟨z,hz⟩⟩
  have ht := (lin hc hs hi).span_eq_top_of_card_eq_finrank (by simp [he])
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
    (Submodule.eq_top_iff'.mp ht (vec x))
  have hne (z : ↥R) : x ≠ z.val := Ne.symm (mem_erase.mp (hr z.property)).1
  have F (z : ↥R) : f z = (edge x z.val : ZMod 2) := by
    rw [← orth hc hs hi f z, hf, off hc hx (hs z.property) (hne z)]
  have odd (y : ↥R) : (∑ i, vec y.val i) = 1 := by
    simp [vec, hc.1 y.val (hs y.property)]; simpa using odd_wt p
  have eq : (↑(deg R x) : ZMod 2) = 1 := by
    calc
      _ = ∑ y : ↥R, f y := by
        simp_rw [F]
        unfold deg
        rw [Nat.cast_sum, ← Finset.sum_attach]
        rfl
      _ = ∑ i, (∑ y : ↥R, f y • vec y.val) i := by
        simp_rw [Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
        rw [sum_comm (s := (univ : Finset (Fin n)))]
        simp_rw [← mul_sum, odd, mul_one]
      _ = 1 := by rw [hf]; simp [vec,hc.1 x hx]; simpa using odd_wt p
  have dl : deg R x ≤ 2 := (sum_le_sum_of_subset hs).trans hd
  have done1 : deg R x ≤ 1 := by
    interval_cases deg R x <;> first | decide | exact False.elim ((by decide : (↑(2:ℕ) : ZMod 2) ≠ 1) eq)
  by_cases H : ∃ z : ↥R, edge x z.val = 1
  · obtain ⟨z,hz⟩ := H
    rw [sum_eq_single_of_mem z (mem_univ _), F, hz, Nat.cast_one, one_smul] at hf
    · apply hne z
      ext i
      have := congrFun hf i
      by_cases hi : i ∈ x <;> by_cases hj : i ∈ z.val <;> simp [vec,hi,hj] at this ⊢
    · intro y _ hy
      have hy' : y.val ∈ R.erase z.val := mem_erase.mpr ⟨fun e => hy (Subtype.ext e),y.property⟩
      have heq := sum_erase_add R (edge x) z.property
      have le := single_le_sum (f := edge x) (fun _ _ => Nat.zero_le _) hy'
      unfold deg at done1
      rw [F, show edge x y.val = 0 by omega, Nat.cast_zero, zero_smul]
  · push Not at H
    have hzero : f = 0 := by
      ext z
      rw [F, show edge x z.val = 0 by specialize H z; unfold edge at H ⊢; split at H <;> simp_all]
      simp
    have hz : vec x = 0 := by simpa [hzero] using hf.symm
    have : dot (vec x) (vec x) = 0 := by simp [hz, dot]
    rw [dot_vec, inter_self, hc.1 _ hx] at this
    rw [odd_wt] at this; exact one_ne_zero this

/- A deletion argument in the singleton graph. Charge A per directed edge,
   plus 2B per vertex incident to some edge, A ≥ B. -/
def cost (A B k : ℕ) := A * k + 2 * B * min 1 k
def budget (C : Finset (W n)) (A B : ℕ) := ∑ y ∈ C, cost A B (deg C y)


/- Split the budget over the links of the points. -/
def bit (x : W n) (i : Fin n) : ℕ := if i ∈ x then 1 else 0

def link (C : Finset (W n)) (i : Fin n) := C.filter (fun x => i ∈ x)

lemma overlaps (x y : W n) : (∑ i, bit x i * bit y i) = (x ∩ y).card := by
  have eq : univ.filter (fun i => i ∈ x ∧ i ∈ y) = x ∩ y := by ext; simp
  rw [← eq]
  conv => rhs; rw [card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ x <;> simp [bit,hi]

lemma split_deg (C : Finset (W n)) (x : W n) :
    deg C x = ∑ i, if i ∈ x then deg (link C i) x else 0 := by
  have e (i : Fin n) : (if i ∈ x then deg (link C i) x else 0) =
      ∑ y ∈ C, bit x i * bit y i * edge x y := by
    unfold deg link
    rw [sum_filter]
    by_cases hi : i ∈ x
    · simp only [hi, ite_true]
      apply sum_congr rfl
      intro y _
      by_cases hj : i ∈ y <;> simp [bit,hi,hj]
    simp [bit,hi]
  simp_rw [e]
  rw [sum_comm]
  unfold deg
  apply sum_congr rfl
  intro y _
  rw [← sum_mul, overlaps]
  by_cases h : (x ∩ y).card = 1 <;> simp [edge,h]

lemma split_cost (C : Finset (W n)) (A B : ℕ) :
    budget C A B ≤ ∑ i, budget (link C i) A B := by
  unfold budget
  simp only [link, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [split_deg]
  let g (i : Fin n) := if i ∈ x then deg (link C i) x else 0
  calc
    _ ≤ ∑ i, cost A B (g i) := by
      apply le_sum_of_subadditive_on_pred (cost A B) (fun _ => True)
        (by simp [cost]) _ (by intros; trivial) g (by intros; trivial)
      intro a b _ _
      have := Nat.mul_le_mul_left (2*B) (show min 1 (a+b) ≤ min 1 a + min 1 b by omega)
      unfold cost
      rw [mul_add A]
      rw [mul_add] at this
      omega
    _ = _ := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ x <;> simp [g, link, hi, cost]

lemma weights (hc : IsCode n (10+4*p) (7+2*p) C) : (∑ i, (link C i).card) = (7+2*p) * C.card := by
  unfold link
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_boole]
  simpa using hc.1 _ hx

/- For a link F at a position i, edge count E and size m,
   ∑ column-sums² (other than i) + E = m² + (5+2p)m. -/
variable {i : Fin n} {F : Finset (W n)}

def col (F : Finset (W n)) (j : Fin n) := ∑ x ∈ F, bit x j

def E (F : Finset (W n)) := ∑ x ∈ F, deg F x

lemma rest_sum (hc : IsCode n (10+4*p) (7+2*p) C) (hf : F ⊆ link C i) :
    (∑ j ∈ univ.erase i, col F j) = (6+2*p) * F.card := by
  unfold col
  rw [sum_comm, mul_comm]
  apply sum_const_nat
  intro x hx
  obtain ⟨hx,hi⟩ := mem_filter.mp (hf hx)
  have eq := sum_erase_add univ (bit x) (mem_univ i)
  have tot : (∑ j, bit x j) = (7+2*p) := by simp [bit, hc.1 _ hx]
  rw [tot, show bit x i = 1 by simp [bit,hi]] at eq
  omega

lemma rest_pairs (hc : IsCode n (10+4*p) (7+2*p) C) (hf : F ⊆ link C i) (hx : x ∈ F) (hy : y ∈ F) :
    (∑ j ∈ univ.erase i, bit x j * bit y j) + edge x y = 1 + if x = y then (5+2*p) else 0 := by
  obtain ⟨hx,hi⟩ := mem_filter.mp (hf hx)
  obtain ⟨hy,hj⟩ := mem_filter.mp (hf hy)
  have eq := sum_erase_add univ (fun j => bit x j * bit y j) (mem_univ i)
  rw [overlaps, show bit x i * bit y i = 1 by simp [bit,hi,hj]] at eq
  by_cases h : x = y
  · subst y
    rw [inter_self,hc.1 _ hx] at eq
    rw [diag hc hx, ite_eq_left rfl]
    omega
  have hh := hit hc hx hy h
  rw [ite_eq_right h]
  unfold edge
  split <;> omega

lemma second_moment (hc : IsCode n (10+4*p) (7+2*p) C) (hf : F ⊆ link C i) :
    (∑ j ∈ univ.erase i, col F j * col F j) + E F = F.card * F.card + (5+2*p) * F.card := by
  have eq : (∑ j ∈ univ.erase i, col F j * col F j) =
      ∑ x ∈ F, ∑ y ∈ F, ∑ j ∈ univ.erase i, bit x j * bit y j := by
    simp only [col, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_comm
  rw [eq, E, ← sum_add_distrib, mul_comm (5+2*p), ← mul_add]
  apply sum_const_nat
  intro x hx
  unfold deg
  rw [← sum_add_distrib]
  refine (sum_congr rfl (fun y hy => rest_pairs hc hf hx hy)).trans ?_
  simp [sum_add_distrib, hx]

lemma convex (q z : ℕ) : (2*q+1)*z ≤ z*z+q*(q+1) := by
  rcases le_or_gt z q with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ z from h)
    nlinarith

lemma count (hc : IsCode n (10+4*p) (7+2*p) C) (hf : F ⊆ link C i) (q : ℕ) :
    E F + (2*q+1)*((6+2*p)*F.card) ≤ F.card * F.card + (5+2*p) * F.card + (n-1)*(q*(q+1)) := by
  have h := sum_le_sum (s := univ.erase i) (fun j _ => convex q (col F j))
  rw [sum_add_distrib, ← mul_sum, rest_sum hc hf, sum_const, smul_eq_mul,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  have h' := second_moment hc hf
  omega
def inc (C R : Finset (W n)) := ∑ y ∈ C, deg R y

lemma symm_edge (x y : W n) : edge x y = edge y x := by
  simp only [edge, inter_comm x y]

lemma inc_comm (C R : Finset (W n)) : inc C R = inc R C := by
  unfold inc deg
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl (fun _ _ => symm_edge _ _)

lemma inc_sdiff (R : Finset (W n)) (hs : F ⊆ C) : inc (C \ F) R + inc F R = inc C R :=
  sum_sdiff hs

/- Private neighbours yield distinct nonzero even residual vectors in
   the orthogonal complement of R. -/
def priv (C R : Finset (W n)) := (C \ R).filter (fun y => deg R y = 1)

def pvec (R : Finset (W n)) (y : W n) := vec y + ∑ z ∈ R.filter (fun z => (y ∩ z).card = 1), vec z

lemma priv_data (hy : y ∈ priv C R) : y ∈ C ∧ y ∉ R ∧
    ∃ z ∈ R, (y ∩ z).card = 1 ∧ pvec R y = vec y + vec z := by
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  have h' : (R.filter (fun z => (y ∩ z).card = 1)).card = 1 := by rw [card_filter]; exact h
  obtain ⟨z,hz⟩ := card_eq_one.mp h'
  have hmem := mem_filter.mp (show z ∈ R.filter (fun z => (y ∩ z).card = 1) by simp [hz])
  exact ⟨(mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2,z,hmem.1,hmem.2,by simp [pvec,hz]⟩

lemma pv_inj (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) : Set.InjOn (pvec R) ↑(priv C R) := by
  intro x hx y hy eq
  obtain ⟨h1,h2,u,hu,_,hx'⟩ := priv_data hx
  obtain ⟨h3,h4,v,hv,_,hy'⟩ := priv_data hy
  rw [hx',hy'] at eq
  by_contra bad
  have cover : x ⊆ (x ∩ u) ∪ (x ∩ y) ∪ (x ∩ v) := by
    intro i hi
    have eqi := congrFun eq i
    by_cases h : i ∈ u
    · simp [h,hi]
    by_cases g : i ∈ y
    · simp [g,hi]
    by_cases e : i ∈ v
    · simp [e,hi]
    simp [vec,hi,h,g,e] at eqi
  have le := (card_le_card cover).trans (card_union_le _ _)
  have le' := card_union_le (x ∩ u) (x ∩ y)
  have hu' := hit hc h1 (hr hu) (fun h => h2 (h.symm ▸ hu))
  have hv' := hit hc h1 (hr hv) (fun h => h2 (h.symm ▸ hv))
  have hxy := hit hc h1 h3 bad
  have hh := hc.1 _ h1
  omega

lemma pv_ne (hy : y ∈ priv C R) : pvec R y ≠ 0 := by
  obtain ⟨_,hy,z,hz,_,e⟩ := priv_data hy
  rw [e]
  intro h
  have eq : y = z := by
    ext j
    have := congrFun h j
    by_cases a : j ∈ y <;> by_cases b : j ∈ z <;> simp [vec,a,b] at this ⊢
  exact hy (eq.symm ▸ hz)

lemma dot_add (f g h : Fin n → ZMod 2) : dot (f + g) h = dot f h + dot g h := by
  simp [dot, add_mul, sum_add_distrib]

lemma odd_vec (hc : IsCode n (10+4*p) (7+2*p) C) (hx : x ∈ C) : (∑ j, vec x j) = 1 := by
  simp [vec,hc.1 _ hx]; simpa using odd_wt p

lemma pv_ok (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    {v} (hv : v ∈ insert 0 ((priv C R).image (pvec R))) :
    (∑ j, v j) = 0 ∧ ∀ z ∈ R, dot v (vec z) = 0 := by
  rcases mem_insert.mp hv with rfl|hv
  · simp [dot]
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨hyc,hyr,x,hx,hxy,e⟩ := priv_data hy
  rw [e]
  constructor
  · simp only [Pi.add_apply,sum_add_distrib,odd_vec hc hyc,odd_vec hc (hr hx)]; decide
  intro z hz
  have hn : y ≠ z := fun h => hyr (h.symm ▸ hz)
  rw [dot_add, off hc hyc (hr hz) hn]
  by_cases h : x = z
  · subst z
    rw [dot_vec, inter_self, hc.1 _ (hr hx), edge, ite_eq_left hxy]
    rw [odd_wt]; decide
  have ez : edge y z = 0 := by
    have hsum : deg R y = 1 := (mem_filter.mp hy).2
    have hh := sum_erase_add R (edge y) hx
    have hz' := single_le_sum (f:=edge y) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hz⟩)
    rw [show edge y x = 1 by simp [edge,hxy]] at hh
    unfold deg at hsum
    omega
  rw [off hc (hr hx) (hr hz) h, hi x hx z hz,ez];simp

lemma packing (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (B : Finset (ZMod 2)) (hb : (n : ZMod 2) = R.card → ∀ b ∈ B, b = 0) :
    B.card * ((priv C R).card + 1) * 2^R.card ≤ 2^n := by
  let D := insert 0 ((priv C R).image (pvec R))
  have hd : D.card = (priv C R).card + 1 := by
    have hz : (0 : Fin n → ZMod 2) ∉ (priv C R).image (pvec R) := by
      intro h; obtain ⟨y,hy,e⟩ := mem_image.mp h; exact pv_ne hy e
    rw [show D = _ from rfl,card_insert_of_notMem hz, card_image_of_injOn (pv_inj hc hr)]
  let enc (b : ZMod 2) (v : ↥D) (f : ↥R → ZMod 2) : Fin n → ZMod 2 :=
    (fun _ => b) + v.val + ∑ y : ↥R, f y • vec y.val
  have dec1 b v f (z : ↥R) : dot (enc b v f) (vec z.val) = b + f z := by
    dsimp only [enc]
    rw [dot_add,dot_add,orth hc hr hi,(pv_ok hc hr hi v.property).2 _ z.property]
    simp only [dot,← mul_sum,odd_vec hc (hr z.property),mul_one,add_zero]
  have dec2 b v f : (∑ i, enc b v f i) = (n:ZMod 2)*b + ∑ y : ↥R, f y := by
    dsimp only [enc]
    simp only [Pi.add_apply,sum_add_distrib,(pv_ok hc hr hi v.property).1, add_zero,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    congr 1
    rw [sum_comm]
    simp only [← mul_sum, show ∀ y : ↥R, (∑ i, vec y.val i) = 1 from fun y => odd_vec hc (hr y.property),mul_one]
  let code (z : ↥B × ↥D × (↥R → ZMod 2)) := enc z.1.val z.2.1 z.2.2
  have inj : Function.Injective code := by
    rintro ⟨b,v,f⟩ ⟨c,w,g⟩ (e : enc b.val v f = enc c.val w g)
    have h1 (z : ↥R) : b.val + f z = c.val + g z := by rw [← dec1 b.val v f z,e,dec1]
    have h2 := dec2 b.val v f
    rw [e,dec2] at h2
    have h3 := sum_congr (s₁ := (univ : Finset ↥R)) rfl (fun z _ => h1 z)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h3
    have he : b = c := by
      apply Subtype.ext
      by_cases h : (n : ZMod 2) = R.card
      · exact (hb h b.val b.property).trans (hb h c.val c.property).symm
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((n:ZMod 2) - R.card)*(b.val - c.val) = 0 by
        linear_combination -h2 - h3)).resolve_left (sub_ne_zero.mpr h)
    subst c
    have hf : f = g := funext fun z => add_left_cancel (h1 z)
    subst g
    have hv : v = w := Subtype.ext (add_left_cancel (add_right_cancel e))
    subst w; rfl
  have H := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,ZMod.card,hd] at H
  rwa [mul_assoc]

lemma private_cap (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R) :
    ((priv C R).card+1)*2^R.card ≤ 2^n ∧
    ((n:ZMod 2) ≠ R.card → 2*((priv C R).card+1)*2^R.card ≤ 2^n) := by
  constructor
  · simpa using packing hc hr hi {0} (by simp)
  · intro h
    simpa [ZMod.card] using packing hc hr hi univ (fun hh => (h hh).elim)
/- Fourier cancellation on binary vectors. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

def signZ (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma signZ_add : ∀ a b, signZ a * signZ b = signZ (a+b) := by decide

lemma dot_comm (u v : V n) : dot u v = dot v u := by
  unfold dot; simp_rw [mul_comm]

lemma cancelZ (u w : V n) : (∑ v : V n, signZ (dot u v)*signZ (dot w v)) =
    if u = w then 2^n else 0 := by
  by_cases h : u = w
  · subst w
    have sq (a) : signZ a * signZ a = 1 := by unfold signZ; split <;> decide
    simp [sq,V,ZMod.card]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hh : signZ (u i) * signZ (w i) = -1 := by
    exact (show ∀ a b, a ≠ b → signZ a * signZ b = -1 by decide) _ _ hi
  let f := fun v => signZ (dot u v)*signZ (dot w v)
  let e : V n := fun j => if i = j then 1 else 0
  have eq : (∑ v, f v) = ∑ v, f (e+v) := Equiv.sum_comp (Equiv.addLeft e) f |>.symm
  have neg (v : V n) : f (e+v) = -(f v) := by
    have dotE (a : V n) : dot a (e+v) = a i + dot a v := by
      rw [dot_comm,dot_add,dot_comm v]; simp [dot,e]
    unfold f
    rw [dotE,dotE,← signZ_add,← signZ_add, mul_mul_mul_comm, hh, neg_one_mul]
  simp_rw [neg,sum_neg_distrib] at eq
  rw [ite_eq_right h]; exact (show (∑ v, f v) = 0 by omega)

def fourier (D : Finset (V n)) (v : V n) := ∑ u ∈ D, signZ (dot u v)

lemma parseval (D : Finset (V n)) : ∑ v, (fourier D v)^2 = (D.card:ℤ)*2^n := by
  simp only [fourier,sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ D, (2:ℤ)^n := by
      apply sum_congr rfl
      intro x hx
      rw [sum_comm]; simp_rw [cancelZ]; simp [hx]
    _ = _ := by simp
lemma packingF (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (B : Finset (ZMod 2)) (hb : (n : ZMod 2) = R.card → ∀ b ∈ B, b = 0) :
    let D := insert 0 ((priv C R).image (pvec R))
    (B.card:ℤ) * 2^R.card * (∑ v ∈ D, fourier D v ^ 2) ≤ D.card * 2^n := by
  intro D
  let enc (b : ZMod 2) (v : ↥D) (f : ↥R → ZMod 2) : Fin n → ZMod 2 :=
    (fun _ => b) + v.val + ∑ y : ↥R, f y • vec y.val
  have dec1 b v f (z : ↥R) : dot (enc b v f) (vec z.val) = b + f z := by
    dsimp only [enc]
    rw [dot_add,dot_add,orth hc hr hi,(pv_ok hc hr hi v.property).2 _ z.property]
    simp only [dot,← mul_sum,odd_vec hc (hr z.property),mul_one,add_zero]
  have dec2 b v f : (∑ i, enc b v f i) = (n:ZMod 2)*b + ∑ y : ↥R, f y := by
    dsimp only [enc]
    simp only [Pi.add_apply,sum_add_distrib,(pv_ok hc hr hi v.property).1, add_zero,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    congr 1
    rw [sum_comm]
    simp only [← mul_sum, show ∀ y : ↥R, (∑ i, vec y.val i) = 1 from fun y => odd_vec hc (hr y.property),mul_one]
  let code (z : ↥B × ↥D × (↥R → ZMod 2)) := enc z.1.val z.2.1 z.2.2
  have inj : Function.Injective code := by
    rintro ⟨b,v,f⟩ ⟨c,w,g⟩ (e : enc b.val v f = enc c.val w g)
    have h1 (z : ↥R) : b.val + f z = c.val + g z := by rw [← dec1 b.val v f z,e,dec1]
    have h2 := dec2 b.val v f
    rw [e,dec2] at h2
    have h3 := sum_congr (s₁ := (univ : Finset ↥R)) rfl (fun z _ => h1 z)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h3
    have he : b = c := by
      apply Subtype.ext
      by_cases h : (n : ZMod 2) = R.card
      · exact (hb h b.val b.property).trans (hb h c.val c.property).symm
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((n:ZMod 2) - R.card)*(b.val - c.val) = 0 by
        linear_combination -h2 - h3)).resolve_left (sub_ne_zero.mpr h)
    subst c
    have hf : f = g := funext fun z => add_left_cancel (h1 z)
    subst g
    have hv : v = w := Subtype.ext (add_left_cancel (add_right_cancel e))
    subst w; rfl
  have constf (z : ↥B × ↥D × (↥R → ZMod 2)) : fourier D (code z) = fourier D z.2.1.val := by
    apply sum_congr rfl
    intro u hu
    have hv : dot (∑ y : ↥R, z.2.2 y • vec y.val) u = 0 := by
      simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
      rw [sum_comm]
      apply sum_eq_zero
      intro y _
      rw [← mul_sum, show (∑ i, vec y.val i * u i) = 0 from (dot_comm _ _).trans
        ((pv_ok hc hr hi hu).2 _ y.property), mul_zero]
    unfold code enc
    rw [dot_comm,dot_add,dot_add,hv,add_zero]
    rw [show dot (fun _ => z.1.val) u = 0 by simp [dot,← mul_sum,(pv_ok hc hr hi hu).1],zero_add,dot_comm]
  have hpow : (∑ z, fourier D (code z)^2) ≤ (D.card:ℤ)*2^n := by
    rw [← parseval, ← sum_image (f:=fun v => fourier D v ^ 2) (s:=univ) (Set.injOn_of_injective inj)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [constf,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,ZMod.card,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat, ← mul_sum] at hpow
  rw [mul_assoc,← D.sum_attach]; exact hpow
def ampl (n r : ℕ) := 2^((n-r)/2)

def valid_amp (n r : ℕ) := 2^n ≤ (if (n:ZMod 2) = r then 1 else 2) * 2^r * ampl n r ^ 2
instance (n r) : Decidable (valid_amp n r) := by unfold valid_amp; infer_instance

lemma fourier_bound (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (hval : valid_amp n R.card) :
    let D := insert 0 ((priv C R).image (pvec R))
    ∑ v ∈ D, fourier D v ≤ D.card * (ampl n R.card : ℤ) := by
  intro D
  let a : ℤ := ampl n R.card
  let B : Finset (ZMod 2) := if (n:ZMod 2) = R.card then {0} else univ
  have hv : (2:ℤ)^n ≤ B.card * (2:ℤ)^R.card * a ^ 2 := by
    dsimp only [a]
    norm_cast
    unfold B; split <;> rename_i h <;> simpa [valid_amp,h,ZMod.card] using hval
  have hp := packingF hc hr hi B (fun h => by simp [B,h])
  let W := (B.card:ℤ) * (2:ℤ)^R.card
  have hw : 0 < W := by
    have hb : 0 < B.card := by unfold B; split <;> simp [ZMod.card]
    exact mul_pos (Int.natCast_pos.mpr hb) (pow_pos (by decide) _)
  have hle : (∑ v ∈ D, fourier D v^2) ≤ D.card * a^2 := by
    apply le_of_mul_le_mul_left _ hw
    rw [mul_left_comm W]
    exact hp.trans (mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg _))
  have hh := sum_nonneg (s:=D) fun v _ => sq_nonneg (a - fourier D v)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  have ha : 0 < a := by unfold a ampl; positivity
  change _ ≤ _ * a
  apply le_of_mul_le_mul_left _ ha
  nlinarith
lemma ins_indep (hi : indep R) (hx : edge x x = 0) (h : ∀ y ∈ R, edge x y = 0) :
    indep (insert x R) := by
  intro y hy z hz
  rcases mem_insert.mp hy with rfl|hy' <;> rcases mem_insert.mp hz with rfl|hz'
  · exact hx
  · exact h _ hz'
  · rw [symm_edge]; exact h _ hy'
  · exact hi _ hy' _ hz'

lemma maximal_ind (C : Finset (W n)) : ∃ R ⊆ C, indep R ∧ alpha C R.card := by
  classical
  obtain ⟨R,hr,hm⟩ := exists_max_image (C.powerset.filter (fun S => indep S)) Finset.card
    (by use ∅; exact mem_filter.mpr ⟨by simp,by simp [indep]⟩)
  exact ⟨R,mem_powerset.mp (mem_filter.mp hr).1,(mem_filter.mp hr).2,
    fun _ hs hi => hm _ (mem_filter.mpr ⟨mem_powerset.mpr hs,hi⟩)⟩

lemma dominated (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (hx : x ∈ C \ R) : 1 ≤ deg R x := by
  obtain ⟨hx,hxr⟩ := mem_sdiff.mp hx
  by_contra! bad
  have h := ha _ (insert_subset hx hr) (ins_indep hi (diag hc hx) (fun y hy => by
    have he : edge x y ≤ deg R x := single_le_sum (f:=edge x) (fun _ _ => Nat.zero_le _) hy
    omega))
  rw [card_insert_of_notMem hxr] at h
  omega
lemma priv_erase {u : W n} (hx : x ∈ priv C R) (hu : u ∈ R) (hxu : (x ∩ u).card = 1) :
    ∀ y ∈ R.erase u, edge x y = 0 := by
  intro y hy
  have he := sum_erase_add R (edge x) hu
  have hs : deg R x = 1 := (mem_filter.mp hx).2
  unfold deg at hs
  rw [show edge x u = 1 by simp [edge,hxu]] at he
  have := single_le_sum (f:=edge x) (fun _ _ => Nat.zero_le _) hy
  omega

def common (R : Finset (W n)) (x y : W n) := ∑ z ∈ R, edge x z * edge y z

lemma common_eq (hx : x ∈ priv C R) {u} (hu : u ∈ R) (hxu : (x ∩ u).card = 1) :
    common R x y = edge y u := by
  unfold common
  rw [sum_eq_single_of_mem u hu, show edge x u = 1 by simp [edge,hxu],one_mul]
  intro z hz hne
  rw [priv_erase hx hu hxu z (mem_erase.mpr ⟨hne,hz⟩),zero_mul]

lemma priv_fourier (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (hx : x ∈ priv C R) (hy : y ∈ priv C R) :
    1 + 2*(common R x y:ℤ) - (if x = y then 2 else 0) - 2*(edge x y : ℤ) ≤ signZ (dot (pvec R x) (pvec R y)) := by
  have pv {x} (h : x ∈ priv C R) := pv_ok hc hr hi (v:=pvec R x) (mem_insert_of_mem (mem_image_of_mem _ h))
  obtain ⟨hxc,hxr,u,hu,hxu,hu'⟩ := priv_data hx
  obtain ⟨hyc,hyr,v,hv,hyv,hv'⟩ := priv_data hy
  rw [common_eq hx hu hxu]
  by_cases hn : x = y
  · subst y
    have hh : ∀ a : ZMod 2, a*a=a := by decide
    have hp : dot (pvec R x) (pvec R x) = 0 := by simpa only [dot, hh] using (pv hx).1
    simp [show edge x u = 1 by simp [edge,hxu],diag hc hxc,hp,signZ]
  rw [ite_eq_right hn, hu', dot_add, dot_comm (vec u), (pv hy).2 _ hu, add_zero, hv',dot_comm,dot_add,
    off hc hyc hxc (Ne.symm hn), symm_edge y x,
    off hc (hr hv) hxc (fun h => hxr (h ▸ hv)),symm_edge v]
  by_cases hne : u = v
  swap
  · rw [priv_erase hy hv hyv u (mem_erase.mpr ⟨hne,hu⟩),priv_erase hx hu hxu v
      (mem_erase.mpr ⟨Ne.symm hne,hv⟩)]
    unfold edge;split <;> decide
  subst v
  have he : edge x y = 1 := by
    by_contra bad
    have he : edge x y = 0 := by unfold edge at bad ⊢; split <;> simp_all only [ite_true,ite_false,not_true_eq_false]
    have hj : indep (R.erase u) := fun _ h1 _ h2 => hi _ (mem_erase.mp h1).2 _ (mem_erase.mp h2).2
    have hk := ins_indep hj (diag hc hyc) (priv_erase hy hu hyv)
    have hl := ins_indep hk (diag hc hxc) (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz'
      · exact he
      · exact priv_erase hx hu hxu z hz')
    have hm := ha _ (insert_subset hxc (insert_subset hyc (Subset.trans (erase_subset _ _) hr))) hl
    rw [card_insert_of_notMem,card_insert_of_notMem] at hm
    · have := card_erase_add_one hu; omega
    · exact fun h => hyr (mem_erase.mp h).2
    · simp [hn,hxr]
  rw [he,show edge x u = 1 by simp [edge,hxu],show edge y u = 1 by simp [edge,hyv]]
  decide
lemma common_le (C R : Finset (W n)) :
    3 * (priv C R).card ≤ (∑ y ∈ priv C R, ∑ x ∈ priv C R, common R x y) + 2*R.card := by
  let P := priv C R
  have eq : (∑ y ∈ P, ∑ x ∈ P, common R x y) = ∑ z ∈ R, (deg P z)^2 := by
    unfold common
    simp only [sq,deg,sum_mul_sum]
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro x _
    rw [symm_edge z x,symm_edge z y,mul_comm]
  have hh := sum_le_sum (s:=R) fun z _ => convex 1 (deg P z)
  simp only [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul, ← sq] at hh
  have h1 : (∑ z ∈ R, deg P z) = P.card := by
    change inc R P = _
    rw [inc_comm]
    calc
      _ = ∑ _ ∈ P, 1 := sum_congr rfl fun _ hx => (mem_filter.mp hx).2
      _ = _ := by simp
  rw [h1] at hh
  rw [eq];change 3*P.card ≤ _;omega
lemma common_self (C R : Finset (W n)) :
    (priv C R).card ≤ (∑ y ∈ priv C R, ∑ x ∈ priv C R, common R x y) := by
  calc
    _ = ∑ _ ∈ priv C R, 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro y hy
      obtain ⟨_,_,u,hu,hyu,_⟩ := priv_data hy
      have h := single_le_sum (f:=fun x => common R x y) (fun _ _ => Nat.zero_le _) hy
      rw [common_eq hy hu hyu,show edge y u = 1 by simp [edge,hyu]] at h
      exact h

/- Double neighbours have odd residuals; any independent family of them
   has distinct residuals. -/
def doubles (C R : Finset (W n)) := (C \ R).filter (fun y => deg R y = 2)

lemma double_data (hy : y ∈ doubles C R) : y ∈ C ∧ y ∉ R ∧
    ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ edge y u = 1 ∧ edge y v = 1 ∧
    pvec R y = vec y + vec u + vec v := by
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  have h' : (R.filter (fun z => (y ∩ z).card = 1)).card = 2 := by rw [card_filter]; exact h
  obtain ⟨u,v,hne,e⟩ := card_eq_two.mp h'
  have hu := mem_filter.mp (show u ∈ R.filter (fun z => (y ∩ z).card = 1) by simp [e])
  have hv := mem_filter.mp (show v ∈ R.filter (fun z => (y ∩ z).card = 1) by simp [e])
  exact ⟨(mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2,u,hu.1,v,hv.1,hne,
    by simp [edge,hu.2],by simp [edge,hv.2],by simp [pvec,e,hne,add_assoc]⟩

lemma double_zero (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (hy : y ∈ doubles C R) {z} (hz : z ∈ R) : dot (pvec R y) (vec z) = 0 := by
  have hsum : deg R y = 2 := (mem_filter.mp hy).2
  obtain ⟨hyc,hyr,u,hu,v,hv,hn,eu,ev,e⟩ := double_data hy
  rw [e,dot_add,dot_add,off hc hyc (hr hz) (fun h => hyr (h.symm ▸ hz))]
  by_cases a : u = z
  · subst z
    rw [eu,dot_vec,inter_self,hc.1 _ (hr hu),off hc (hr hv) (hr hu) hn.symm,hi _ hv _ hu,odd_wt];decide
  rw [off hc (hr hu) (hr hz) a,hi _ hu _ hz]
  by_cases b : v = z
  · subst z
    rw [ev,dot_vec,inter_self,hc.1 _ (hr hv),odd_wt];decide
  rw [off hc (hr hv) (hr hz) b,hi _ hv _ hz]
  have hh := sum_erase_add R (edge y) hu
  have hj := sum_erase_add _ (edge y) (mem_erase.mpr ⟨hn.symm,hv⟩ : v ∈ R.erase u)
  have hz' := single_le_sum (f:=edge y) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm b,mem_erase.mpr ⟨Ne.symm a,hz⟩⟩)
  unfold deg at hsum
  rw [show edge y z = 0 by omega];simp

lemma no_four (hc : IsCode n (10+4*p) (7+2*p) C) {u v : W n} (h1 : x ∈ C) (h2 : x ∉ R)
    (h3 : y ∈ C) (hu : u ∈ R) (hv : v ∈ R) (hr : R ⊆ C) (bad : x ≠ y)
    (eq : vec x + vec u = vec y + vec v) : False := by
  have cover : x ⊆ (x ∩ u) ∪ (x ∩ y) ∪ (x ∩ v) := by
    intro i hi
    have eqi := congrFun eq i
    by_cases h : i ∈ u
    · simp [h,hi]
    by_cases g : i ∈ y
    · simp [g,hi]
    by_cases e : i ∈ v
    · simp [e,hi]
    simp [vec,hi,h,g,e] at eqi
  have le := (card_le_card cover).trans (card_union_le _ _)
  have le' := card_union_le (x ∩ u) (x ∩ y)
  have hu' := hit hc h1 (hr hu) (fun h => h2 (h.symm ▸ hu))
  have hv' := hit hc h1 (hr hv) (fun h => h2 (h.symm ▸ hv))
  have hxy := hit hc h1 h3 bad
  have hh := hc.1 _ h1
  omega

lemma double_inj (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (_hi : indep R)
    {D} (hs : D ⊆ doubles C R) (hd : indep D) : Set.InjOn (pvec R) ↑D := by
  intro x hx y hy eq
  by_contra bad
  have hxx := hs hx
  have hyy := hs hy
  obtain ⟨xc,xr,u,hu,v,hv,hn,eu,ev,ex⟩ := double_data hxx
  obtain ⟨yc,yr,w,hw,z,hz,_,_,_,ey⟩ := double_data hyy
  rw [ex,ey] at eq
  have nez (z) (hz : z ∈ R) : x ≠ z := fun h => xr (h.symm ▸ hz)
  have ez : edge x z = 0 := by
    by_contra h
    have eq' : z = u ∨ z = v := by
      have hsum : deg R x = 2 := (mem_filter.mp hxx).2
      have hh := sum_erase_add R (edge x) hu
      have hj := sum_erase_add _ (edge x) (mem_erase.mpr ⟨hn.symm,hv⟩ : v ∈ R.erase u)
      by_contra! h'
      have _ := single_le_sum (f:=edge x) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨h'.2,mem_erase.mpr ⟨h'.1,hz⟩⟩)
      unfold deg at hsum
      omega
    rcases eq' with rfl|rfl
    · rw [add_right_comm (vec x)] at eq
      exact no_four hc xc xr yc hv hw hr bad (add_right_cancel eq)
    exact no_four hc xc xr yc hu hw hr bad (add_right_cancel eq)
  by_cases a : edge x w = 0
  · have e := congrArg (fun t => dot t (vec x)) eq
    simp only [dot_add,dot_vec x x, inter_self, hc.1 _ xc, off hc (hr hu) xc (nez u hu).symm,
      off hc (hr hv) xc (nez v hv).symm,off hc (hr hw) xc (nez w hw).symm,
      off hc (hr hz) xc (nez z hz).symm,off hc yc xc (Ne.symm bad), hd _ hy _ hx,
      symm_edge u x,symm_edge v x,symm_edge w x,symm_edge z x,eu,ev,a,ez] at e
    rw [odd_wt] at e
    exact (by decide : (1:ZMod 2)+↑(1:ℕ)+↑(1:ℕ) ≠ ↑(0:ℕ)+↑(0:ℕ)+↑(0:ℕ)) e
  have eq' : w = u ∨ w = v := by
    have hsum : deg R x = 2 := (mem_filter.mp hxx).2
    have hh := sum_erase_add R (edge x) hu
    have hj := sum_erase_add _ (edge x) (mem_erase.mpr ⟨hn.symm,hv⟩ : v ∈ R.erase u)
    by_contra! h'
    have _ := single_le_sum (f:=edge x) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨h'.2,mem_erase.mpr ⟨h'.1,hw⟩⟩)
    unfold deg at hsum
    omega
  rw [add_right_comm (vec y)] at eq
  rcases eq' with rfl|rfl
  · rw [add_right_comm (vec x)] at eq
    exact no_four hc xc xr yc hv hz hr bad (add_right_cancel eq)
  exact no_four hc xc xr yc hu hz hr bad (add_right_cancel eq)

lemma dense (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R) (he : R.card = n)
    (hy : y ∈ C \ R) : 3 ≤ deg R y := by
  obtain ⟨hy,he'⟩ := mem_sdiff.mp hy
  have hn := card_le_univ y
  rw [hc.1 y hy, Fintype.card_fin] at hn
  have sub : insert y R ⊆ C := insert_subset hy hr
  have hc' : IsCode n (10+4*p) (7+2*p) (insert y R) := ⟨fun z hz => hc.1 z (sub hz),
    fun z hz u hu => hc.2 z (sub hz) u (sub hu)⟩
  by_contra! bad
  have hdeg : deg (insert y R) y ≤ 2 := by
    unfold deg; rw [sum_insert he',diag hc hy, zero_add];exact Nat.le_of_lt_succ bad
  have ha := rank' hc' (mem_insert_self ..) hdeg R (by simp [he']) hi
  omega

def pcap (n r : ℕ) := (2^n / 2^r / (if (n:ZMod 2) = r then 1 else 2)) - 1

/- Turán via closed neighborhoods of minimum-degree vertices. -/
lemma turan {h : ℕ} (ha : alpha C h) (hdiag : ∀ x ∈ C, edge x x = 0) (k : ℕ) :
    2*k*C.card ≤ k*(k+1)*h + E C := by
  induction C using Finset.strongInductionOn generalizing h with
  | _ C ih =>
    by_cases h0 : C = ∅
    · simp [h0]
    obtain ⟨x,hx,hd⟩ := exists_min_image C (deg C) (nonempty_iff_ne_empty.mpr h0)
    let N := insert x (C.filter (fun y => (x ∩ y).card = 1))
    have hxN : x ∈ N := mem_insert_self ..
    have hn : N ⊆ C := insert_subset hx (filter_subset _ _)
    have hN : N.card = deg C x + 1 := by
      unfold N
      have hh := hdiag x hx
      rw [card_insert_of_notMem, card_filter]
      · rfl
      intro h
      simp only [edge, (mem_filter.mp h).2, ite_true] at hh; omega
    have calcN (R) (hr : R ⊆ C \ N) (hi : indep R) : R.card + 1 ≤ h := by
      have hnr (y) (hy : y ∈ R) := mem_sdiff.mp (hr hy)
      have hxr : x ∉ R := fun h => (hnr x h).2 hxN
      have hip : indep (insert x R) := by
        have he (y) (hy : y ∈ R) : edge x y = 0 := by
          apply ite_eq_right
          intro H
          exact (hnr y hy).2 (mem_insert_of_mem (mem_filter.mpr ⟨(hnr _ hy).1,H⟩))
        intro y hy z hz
        rcases mem_insert.mp hy with rfl|hy1 <;> rcases mem_insert.mp hz with rfl|hz1
        · exact hdiag _ hx
        · exact he _ hz1
        · rw [show edge y z = edge z y by simp only [edge, inter_comm y z]]
          exact he _ hy1
        · exact hi _ hy1 _ hz1
      rw [← card_insert_of_notMem hxr]
      exact ha _ (insert_subset hx (Subset.trans hr sdiff_subset)) hip
    have hp : 1 ≤ h := calcN ∅ (empty_subset _) (by simp [indep])
    have recu := ih (C \ N) (sdiff_ssubset hn ⟨x,hxN⟩) (h := h-1)
      (fun R hR hi => Nat.le_sub_of_add_le (calcN R hR hi)) (fun y hy => hdiag y (mem_sdiff.mp hy).1)
    have drop : E (C \ N) + N.card * deg C x ≤ E C := by
      unfold E
      conv => rhs; rw [← sum_sdiff hn]
      apply Nat.add_le_add
      · exact sum_le_sum fun _ _ => sum_le_sum_of_subset sdiff_subset
      · rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun _ hy => hd _ (hn hy)
    have step : 2*k*N.card ≤ k*(k+1) + N.card*deg C x := by rw [hN]; nlinarith [convex k (deg C x + 1)]
    rw [← card_sdiff_add_card_eq_card hn, mul_add]
    have e := congrArg (k*(k+1)*·) (Nat.sub_add_cancel hp)
    rw [mul_add, mul_one] at e
    omega
def Gtur (W r : ℕ) :=
  let k := W/r
  2*k*W-k*(k+1)*r

def Gadd (f : ℕ → ℕ) (L U : ℕ) (W : ℕ) := if L ≤ W then U else f W

def Valid (p n : ℕ) (f : ℕ → ℕ) :=
  ∀ C : Finset (W n), IsCode n (10+4*p) (7+2*p) C → ∀ L ≤ C.card, f L ≤ E C

lemma start (p n : ℕ) : Valid p n (fun _ => 0) := fun _ _ _ _ => Nat.zero_le _

def testE (n L M r : ℕ) (f : ℕ → ℕ) :=
  let W := L-r
  let G := max (Gtur W r) (f W)
  let a := ampl n r
  let S := (4*W+4+G-M)/2
  r = 0 ∨ (M ≤ 2*W+G ∨ M + 2*pcap n r ≤ 4*W+G ∨ n = r ∧ M ≤ 6*W+G ∨
  M + 4*pcap n r + 2*(2^n / 2^r) ≤ 6*W ∨
  valid_amp n r ∧ a+4 ≤ 2*S ∧ 2*M+(a+4)*S ≤ 8*W+5+S*S+4*(S-(r+1)))

instance (n L M r) (f) : Decidable (testE n L M r f) := by unfold testE; dsimp; infer_instance

lemma quad (a S s : ℕ) (h : a+4 ≤ 2*S) (hS : S ≤ s) :
    s*(a+4) + S*S ≤ S*(a+4) + s*s := by
  nlinarith

lemma even_edges (C : Finset (W n)) (hd : ∀ x ∈ C, edge x x = 0) : 2 ∣ E C := by
  induction C using Finset.induction_on with
  | empty => simp [E]
  | @insert x C hx ih =>
    obtain ⟨m,hm⟩ := ih (fun y hy => hd y (mem_insert_of_mem hy))
    use m + deg C x
    have e (y) : deg (insert x C) y = edge x y + deg C y := by
      rw [symm_edge];exact sum_insert hx
    unfold E at *
    rw [sum_insert hx]; simp only [e,hd x (mem_insert_self ..),zero_add,sum_add_distrib,hm]
    unfold deg; ring

/- Tabulate a linear majorant of each link's budget. -/
def lhs (p n m : ℕ) := (2*(((6+2*p)*m)/(n-1))+1)*((6+2*p)*m)
def rhs (p n m : ℕ) :=
  let q := ((6+2*p)*m)/(n-1)
  m*m + (5+2*p)*m + (n-1)*(q*(q+1))

def cap (p n m A B : ℕ) :=
  let s := rhs p n m - lhs p n m
  A*s + 2*B*min 1 s * m

theorem local_bound (hc : IsCode n (10+4*p) (7+2*p) C) (hf : F ⊆ link C i) (A B : ℕ) :
    budget F A B ≤ cap p n F.card A B := by
  let s := rhs p n F.card - lhs p n F.card
  have h : E F + lhs p n F.card ≤ rhs p n F.card := count hc hf (((6+2*p)*F.card)/(n-1))
  have hs : E F ≤ s := Nat.le_sub_of_add_le h
  have L (x) (hx : x ∈ F) : deg F x ≤ s :=
    (single_le_sum (f := deg F) (fun _ _ => Nat.zero_le _) hx).trans hs
  calc
    _ ≤ ∑ x ∈ F, (A * deg F x + 2*B*min 1 s) :=
      sum_le_sum fun x hx => Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (min_le_min_left _ (L x hx))) _
    _ = A * E F + 2*B*min 1 s * F.card := by
      rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm F.card]
      rfl
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left A hs) _

theorem envelope (hc : IsCode n (10+4*p) (7+2*p) C) (M A B d e : ℕ)
    (hmax : rhs p n (M+1) < lhs p n (M+1))
    (hlin : ∀ m : Fin (M+1), cap p n m.val A B + d * m.val ≤ e) :
    budget C A B + d * ((7+2*p) * C.card) ≤ n * e := by
  have hM (j : Fin n) : (link C j).card < M+1 := by
    by_contra! bad
    obtain ⟨F,hf,hs⟩ := exists_subset_card_eq bad
    have h : E F + lhs p n F.card ≤ rhs p n F.card := count hc hf (((6+2*p)*F.card)/(n-1))
    rw [hs] at h
    omega
  refine (Nat.add_le_add_right (split_cost C A B) _).trans ?_
  rw [← weights hc, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin n, e := by
      apply sum_le_sum
      intro j _
      exact (Nat.add_le_add_right (local_bound hc (Subset.refl (link C j)) A B) _).trans
        (hlin ⟨_,hM j⟩)
    _ = _ := by simp

/- Full links with constant pair multiplicity. -/
def full (C : Finset (W n)) (M : ℕ) := univ.filter fun i => (link C i).card = M

variable {M u : ℕ}

lemma full_counts (hc : IsCode n (10+4*p) (7+2*p) C) (he : 2*u*((6+2*p)*M) = M*M+(5+2*p)*M+(n-1)*(u*u))
    (hi : i ∈ full C M) : E (link C i) = 0 ∧
    ∀ j, i ≠ j → col (link C i) j = u := by
  let F := link C i
  have hF : F.card = M := (mem_filter.mp hi).2
  let T := univ.erase i
  have le (j : Fin n) : 2*u*col F j ≤ col F j*col F j + u*u := by nlinarith [sq_nonneg ((col F j:ℤ)-u)]
  have ub : ∀ S : Finset (Fin n),
      (∑ j ∈ S, 2*u*col F j) ≤ ∑ j ∈ S, (col F j*col F j + u*u) :=
    fun _ => sum_le_sum fun j _ => le j
  have eq : (∑ j ∈ T, 2*u*col F j) = (∑ j ∈ T, (col F j*col F j + u*u)) + E F := by
    have hh := second_moment hc (i:=i) (Subset.refl F)
    unfold T
    rw [← mul_sum, rest_sum hc (i:=i) (Subset.refl F), sum_add_distrib, sum_const,
      smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hF, he]
    rw [hF] at hh
    omega
  constructor
  · change E F = 0
    have := ub T; omega
  intro j hj
  have hjT : j ∈ T := mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩
  rw [← sum_erase_add _ _ hjT, ← sum_erase_add T (fun j => col F j*col F j + u*u) hjT] at eq
  have := ub (T.erase j)
  have heq : col F j*col F j + u*u ≤ 2*u*col F j := by omega
  change col F j = u
  rcases lt_trichotomy (col F j) u with h|h|h
  · nlinarith [Nat.mul_pos (show 0 < u-col F j by omega) (show 0 < u-col F j by omega)]
  · exact h
  · nlinarith [Nat.mul_pos (show 0 < col F j-u by omega) (show 0 < col F j-u by omega)]

lemma symm_col (i j : Fin n) : col (link C i) j = col (link C j) i := by
  unfold col link
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : i ∈ x <;> simp [h,bit]

lemma count_part (hc : IsCode n (10+4*p) (7+2*p) C) (he : 2*u*((6+2*p)*M) = M*M+(5+2*p)*M+(n-1)*(u*u))
    (hi : i ∉ full C M) {t : ℕ} (ht : t ≤ (full C M).card) (q : ℕ) :
    let F := link C i
    E F + (2*q+1)*((6+2*p)*F.card) + t*(u*u) ≤
    F.card*F.card+(5+2*p)*F.card + (n-1-t)*(q*(q+1)) + (2*q+1)*(t*u) := by
  intro F
  obtain ⟨A,hA,hat⟩ := exists_subset_card_eq ht
  let T := univ.erase i
  have hs : A ⊆ T := fun j hj => mem_erase.mpr ⟨fun eq => hi (eq ▸ hA hj),mem_univ _⟩
  have hu (j) (hj : j ∈ A) : col F j = u := (symm_col i j).trans
    ((full_counts hc he (hA hj)).2 _ (mem_erase.mp (hs hj)).1)
  have hcT : T.card = n-1 := by simp [T]
  have ha : (∑ j ∈ A, col F j) = t*u := hat ▸ sum_const_nat hu
  have hb : (∑ j ∈ A, col F j*col F j) = t*(u*u) := by
    rw [← hat]; exact sum_const_nat fun j hj => by rw [hu j hj]
  have h1 := rest_sum hc (i:=i) (Subset.refl F)
  have h2 := second_moment hc (i:=i) (Subset.refl F)
  rw [← sum_sdiff hs, ha] at h1
  rw [← sum_sdiff hs, hb] at h2
  have H := sum_le_sum (s:=T \ A) fun j _ => convex q (col F j)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_sdiff_of_subset hs,hcT,hat] at H
  rw [← h1,mul_add]
  omega

def qpart (p n t u m : ℕ) := ((6+2*p)*m - t*u) / (n-1-t)

def valid (p n t u m z d e : ℕ) :=
  let q := qpart p n t u m
  decide (z*(m*m+(5+2*p)*m + (n-1-t)*(q*(q+1)) + (2*q+1)*(t*u)) + d*m ≤
    z*((2*q+1)*((6+2*p)*m) + t*(u*u)) + e)

theorem bound_full (hc : IsCode n (10+4*p) (7+2*p) C) (M u t z d e c : ℕ)
    (he : 2*u*((6+2*p)*M) = M*M+(5+2*p)*M+(n-1)*(u*u))
    (hmax : rhs p n (M+1) < lhs p n (M+1))
    (ht : t ≤ (full C M).card)
    (hlin : ∀ m : Fin M, valid p n t u m.val z d e = true)
    (hcost : d*M ≤ e+c) :
    z*E C + d*((7+2*p)*C.card) ≤ n*e + c*(full C M).card := by
  have hM (j : Fin n) : (link C j).card ≤ M := by
    by_contra! bad
    obtain ⟨F,hf,hs⟩ := exists_subset_card_eq (show M+1 ≤ (link C j).card from bad)
    have h : E F + lhs p n F.card ≤ rhs p n F.card := count hc hf (((6+2*p)*F.card)/(n-1))
    rw [hs] at h
    omega
  have split : E C ≤ ∑ i, E (link C i) := by
    simpa [budget,cost,E] using split_cost C 1 0
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left z split) _).trans ?_
  rw [← weights hc, mul_sum,mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ j : Fin n, (e + c*(if j ∈ full C M then 1 else 0)) := by
      apply sum_le_sum
      intro j _
      by_cases h : j ∈ full C M
      · rw [(full_counts hc he h).1,(mem_filter.mp h).2,ite_eq_left h,mul_one,mul_zero,zero_add]
        exact hcost
      rw [ite_eq_right h,mul_zero,add_zero]
      have hj := hM j
      have hne : (link C j).card ≠ M := fun eq => h (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have hl := of_decide_eq_true (hlin ⟨_,show (link C j).card < M by omega⟩)
      have hp := count_part hc he h ht (qpart p n t u (link C j).card)
      dsimp only at hl hp
      have HH := Nat.mul_le_mul_left z hp
      rw [add_assoc, mul_add] at HH
      omega
    _ = _ := by rw [sum_add_distrib, sum_const, ← mul_sum, sum_boole]; simp

/- Final link bounds: either a common majorant, or one for each number of full links. -/
def Majorant (p n L T M : ℕ) : Prop :=
  (∃ d e, (∀ m : Fin (M+1), cap p n m.val 1 0 + d*m.val ≤ e) ∧
      n*e < 2*((T+1)/2) + d*((7+2*p)*L)) ∨
  (∃ u, 2*u*((6+2*p)*M) = M*M+(5+2*p)*M+(n-1)*(u*u) ∧
    ∀ h : Fin (n+1), ∃ t z d e c : ℕ, t ≤ h.val ∧ d*M ≤ e+c ∧
      (∀ m : Fin M, valid p n t u m.val z d e = true) ∧
      n*e + c*h.val < z*(2*((T+1)/2)) + d*((7+2*p)*L))

end Singletons

open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)} {x y : W n}
section Weighted
variable {I : Type} (T : Finset I) (v : I → V n) (w : I → ℤ)

def fw (u : V n) := ∑ i ∈ T, w i * signZ (dot (v i) u)

lemma pw (hm : ∀ i ∈ T, ∑ j ∈ T.filter (fun j => v j = v i), w j = 2*w i) :
    (∑ u, fw T v w u ^ 2) = 2 * (∑ i ∈ T, w i ^ 2) * 2^n := by
  simp only [fw,sq,sum_mul_sum]
  rw [sum_comm, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have aux (j) : (∑ u, w i * signZ (dot (v i) u) * (w j * signZ (dot (v j) u))) =
      (if v j = v i then w j else 0) * (w i * 2^n) := by
    simp_rw [mul_mul_mul_comm (w i) _ (w j), ← mul_sum, cancelZ]
    by_cases h : v j = v i
    · simp [h]; ring
    simp [h, Ne.symm h]
  simp_rw [aux]
  rw [← sum_mul, ← sum_filter,hm i hi]; ring

lemma packingW (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ho : ∀ i ∈ T, (∑ j, v i j) = 0 ∧ ∀ z ∈ R, dot (v i) (vec z) = 0)
    (B : Finset (ZMod 2)) (hb : (n : ZMod 2) = R.card → ∀ b ∈ B, b = 0) :
    let D := T.image v
    (B.card:ℤ) * 2^R.card * (∑ u ∈ D, fw T v w u ^ 2) ≤ ∑ u, fw T v w u ^ 2 := by
  intro D
  have hd : ∀ u ∈ D, (∑ j, u j) = 0 ∧ ∀ z ∈ R, dot u (vec z) = 0 := by
    intro u hu; obtain ⟨i,hi,rfl⟩ := mem_image.mp hu; exact ho i hi
  let enc (b : ZMod 2) (v : ↥D) (f : ↥R → ZMod 2) : Fin n → ZMod 2 :=
    (fun _ => b) + v.val + ∑ y : ↥R, f y • vec y.val
  have dec1 b v f (z : ↥R) : dot (enc b v f) (vec z.val) = b + f z := by
    dsimp only [enc]
    rw [dot_add,dot_add,orth hc hr hi,(hd _ v.property).2 _ z.property]
    simp only [dot,← mul_sum,odd_vec hc (hr z.property),mul_one,add_zero]
  have dec2 b v f : (∑ i, enc b v f i) = (n:ZMod 2)*b + ∑ y : ↥R, f y := by
    dsimp only [enc]
    simp only [Pi.add_apply,sum_add_distrib,(hd _ v.property).1, add_zero,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    congr 1
    rw [sum_comm]
    simp only [← mul_sum, show ∀ y : ↥R, (∑ i, vec y.val i) = 1 from fun y => odd_vec hc (hr y.property),mul_one]
  let code (z : ↥B × ↥D × (↥R → ZMod 2)) := enc z.1.val z.2.1 z.2.2
  have inj : Function.Injective code := by
    rintro ⟨b,v,f⟩ ⟨c,w,g⟩ (e : enc b.val v f = enc c.val w g)
    have h1 (z : ↥R) : b.val + f z = c.val + g z := by rw [← dec1 b.val v f z,e,dec1]
    have h2 := dec2 b.val v f
    rw [e,dec2] at h2
    have h3 := sum_congr (s₁ := (univ : Finset ↥R)) rfl (fun z _ => h1 z)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h3
    have he : b = c := by
      apply Subtype.ext
      by_cases h : (n : ZMod 2) = R.card
      · exact (hb h b.val b.property).trans (hb h c.val c.property).symm
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((n:ZMod 2) - R.card)*(b.val - c.val) = 0 by
        linear_combination -h2 - h3)).resolve_left (sub_ne_zero.mpr h)
    subst c
    have hf : f = g := funext fun z => add_left_cancel (h1 z)
    subst g
    have hv : v = w := Subtype.ext (add_left_cancel (add_right_cancel e))
    subst w; rfl
  have constf (z : ↥B × ↥D × (↥R → ZMod 2)) : fw T v w (code z) = fw T v w z.2.1.val := by
    apply sum_congr rfl
    intro u hu
    have hv : dot (∑ y : ↥R, z.2.2 y • vec y.val) (v u) = 0 := by
      simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
      rw [sum_comm]
      apply sum_eq_zero
      intro y _
      rw [← mul_sum, show (∑ i, vec y.val i * v u i) = 0 from (dot_comm _ _).trans
        ((ho u hu).2 _ y.property), mul_zero]
    unfold code enc
    rw [dot_comm,dot_add,dot_add,hv,add_zero]
    rw [show dot (fun _ => z.1.val) (v u) = 0 by simp [dot,← mul_sum,(ho u hu).1],zero_add,dot_comm]
  have hpow : (∑ z, fw T v w (code z)^2) ≤ ∑ u, fw T v w u ^ 2 := by
    rw [← sum_image (f:=fun u => fw T v w u ^ 2) (s:=univ) (Set.injOn_of_injective inj)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [constf,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,ZMod.card,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat, ← mul_sum] at hpow
  rw [mul_assoc,← D.sum_attach]; exact hpow

lemma weighted (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ho : ∀ i ∈ T, (∑ j, v i j) = 0 ∧ ∀ z ∈ R, dot (v i) (vec z) = 0)
    (hm : ∀ i ∈ T, ((T.filter (fun j => v j = v i)).card = 2 ∧
        ∑ j ∈ T.filter (fun j => v j = v i), w j = 2*w i))
    (hval : valid_amp n R.card) :
    (∑ i ∈ T, w i * fw T v w (v i)) ≤ 2 * ampl n R.card * (∑ i ∈ T, w i ^ 2) := by
  let a : ℤ := ampl n R.card
  let B : Finset (ZMod 2) := if (n:ZMod 2) = R.card then {0} else univ
  have hv : (2:ℤ)^n ≤ B.card * (2:ℤ)^R.card * a ^ 2 := by
    dsimp only [a]
    norm_cast
    unfold B; split <;> rename_i h <;> simpa [valid_amp,h,ZMod.card] using hval
  have hp := packingW T v w hc hr hi ho B (fun h => by simp [B,h])
  let W := (B.card:ℤ) * (2:ℤ)^R.card
  have hw : 0 < W := by
    have hb : 0 < B.card := by unfold B; split <;> simp [ZMod.card]
    exact mul_pos (Int.natCast_pos.mpr hb) (pow_pos (by decide) _)
  have hle : (∑ u ∈ T.image v, fw T v w u ^ 2) ≤ (2 * ∑ i ∈ T, w i ^ 2) * a^2 := by
    apply le_of_mul_le_mul_left _ hw
    rw [mul_left_comm W]
    dsimp only at hp
    rw [pw T v w (fun i hi => (hm i hi).2)] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hf : (∑ i ∈ T, fw T v w (v i) ^ 2) = 2 * ∑ u ∈ T.image v, fw T v w u ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (t := T.image v) (g := v) (fun _ => mem_image_of_mem v), mul_sum]
    refine sum_congr rfl ?_
    intro u hu; obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [show (2 : ℤ) = ((T.filter (fun j => v j = v i)).card:ℤ) by simp [(hm i hi).1], ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  have hh := sum_nonneg (s:=T) fun i _ => sq_nonneg (2*a*w i - fw T v w (v i))
  simp only [sub_sq,mul_pow, sum_add_distrib,sum_sub_distrib, mul_assoc,← mul_sum] at hh
  have ha : 0 < a := by unfold a ampl; positivity
  apply le_of_mul_le_mul_left _ ha
  change _ ≤ a * (2*a * _)
  nlinarith

end Weighted
end Singletons

open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)} {x y u b : W n}

def friends (C R : Finset (W n)) (u : W n) := (priv C R).filter (fun x => (x ∩ u).card = 1)
def gang (C R : Finset (W n)) (u : W n) := insert u (friends C R u)
def pairs (C R : Finset (W n)) := R.sigma (fun u => (gang C R u).offDiag)
abbrev Pair (n : ℕ) := Σ _ : W n, W n × W n
def pv (i : Pair n) := vec i.2.1 + vec i.2.2

lemma sum_friends (C R : Finset (W n)) (f : W n → ℤ) :
    (∑ u ∈ R, ∑ x ∈ friends C R u, f x) = ∑ x ∈ priv C R, f x := by
  simp only [friends,sum_filter]
  rw [sum_comm]; apply sum_congr rfl
  intro x hx
  have h : (R.filter (fun u => (x ∩ u).card = 1)).card = 1 := by
    rw [card_filter]; exact (mem_filter.mp hx).2
  rw [← sum_filter, sum_const, h, one_smul]

lemma no_friend (hu : u ∈ R) : u ∉ friends C R u :=
  fun h => (priv_data (mem_filter.mp h).1).2.1 hu

lemma gang_unique (hu : u ∈ R) (hb : b ∈ R) (h : x ∈ gang C R u) (h' : x ∈ gang C R b) : u = b := by
  rcases mem_insert.mp h with h | h
  · subst x
    rcases mem_insert.mp h' with h' | h'
    · exact h'
    exact ((priv_data (mem_filter.mp h').1).2.1 hu).elim
  have ⟨hx,he⟩ := mem_filter.mp h
  rcases mem_insert.mp h' with h' | h'
  · subst x; exact ((priv_data hx).2.1 hb).elim
  by_contra bad
  have h0 := priv_erase hx hu he b (mem_erase.mpr ⟨Ne.symm bad,hb⟩)
  simp [edge,(mem_filter.mp h').2] at h0

lemma gang_subset (hr : R ⊆ C) (hu : u ∈ R) : gang C R u ⊆ C :=
  insert_subset (hr hu) (fun _ hx => (priv_data (mem_filter.mp hx).1).1)

lemma gang_res (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (hu : u ∈ R) (h : x ∈ gang C R u) :
    (∑ j, (vec x + vec u) j) = 0 ∧ ∀ z ∈ R, dot (vec x + vec u) (vec z) = 0 := by
  apply pv_ok hc hr hi
  rcases mem_insert.mp h with h|h
  · subst x; rw [show vec u + vec u = 0 by ext i; exact (show ∀ a : ZMod 2, a+a=0 by decide) _]; simp
  have ⟨hx,he⟩ := mem_filter.mp h
  obtain ⟨_,_,b,hb,hxb,hp⟩ := priv_data hx
  have := gang_unique hu hb (mem_insert_of_mem h) (mem_insert_of_mem (mem_filter.mpr ⟨hx,hxb⟩))
  subst b; exact mem_insert_of_mem (mem_image.mpr ⟨x,hx,hp⟩)

lemma pv_res (i : Pair n) : pv i = (vec i.2.1 + vec i.1) + (vec i.2.2 + vec i.1) := by
  rw [add_add_add_comm,show vec i.1 + vec i.1 = 0 by ext j; exact (show ∀ a : ZMod 2, a+a=0 by decide) _, add_zero]; rfl

lemma pv_ok' (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (i : Pair n) (h : i ∈ pairs C R) :
    (∑ j, (pv i) j) = 0 ∧ ∀ z ∈ R, dot (pv i) (vec z) = 0 := by
  obtain ⟨hu,hp⟩ := mem_sigma.mp h
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
  have h1 := gang_res hc hr hi hu hx
  have h2 := gang_res hc hr hi hu hy
  rw [pv_res]
  constructor
  · rw [show (∑ j, ((vec i.2.1 + vec i.1) + (vec i.2.2 + vec i.1)) j) =
        (∑ j, (vec i.2.1 + vec i.1) j) + ∑ j, (vec i.2.2 + vec i.1) j from sum_add_distrib,
        h1.1,h2.1,zero_add]
  intro z hz; rw [dot_add,h1.2 _ hz,h2.2 _ hz,zero_add]

lemma recover (hc : IsCode n (10+4*p) (7+2*p) C)
    (hx : x ∈ C) (hy : y ∈ C) (hu : u ∈ C) (hb : b ∈ C) (hxy : x ≠ y)
    (h : vec x + vec y = vec u + vec b) : x = u ∨ x = b := by
  by_contra! bad
  exact no_four (R:={y,b}) hc hx (by simp [hxy,bad.2]) hu (by simp) (by simp)
    (insert_subset hy (singleton_subset_iff.mpr hb)) bad.1 h

def flipPair (i : Pair n) : Pair n := ⟨i.1,i.2.2,i.2.1⟩

lemma pv_fiber (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C)
    (i : Pair n) (h : i ∈ pairs C R) :
    (pairs C R).filter (fun j => pv j = pv i) = {i,flipPair i} := by
  obtain ⟨hu,hp⟩ := mem_sigma.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
  ext j
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hj,e⟩
    obtain ⟨hb,hq⟩ := mem_sigma.mp hj
    obtain ⟨hz,hw,hd⟩ := mem_offDiag.mp hq
    have sub := gang_subset hr hu
    have sub' := gang_subset hr hb
    have h1 := recover hc (sub' hz) (sub' hw) (sub hx) (sub hy) hd e
    have h2 := recover hc (sub' hw) (sub' hz) (sub hx) (sub hy) (Ne.symm hd) (by rw [add_comm]; exact e)
    have hu' : j.1 = i.1 := gang_unique hb hu hz (by rcases h1 with e|e <;> rw [e] <;> assumption)
    obtain ⟨a,x,y⟩ := i; obtain ⟨b,z,w⟩ := j
    simp only at h1 h2 hu' hd
    unfold flipPair; simp only
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1,h2,hu'] at hd ⊢
  · rintro (rfl|rfl)
    · exact ⟨h,rfl⟩
    · exact ⟨mem_sigma.mpr ⟨hu,mem_offDiag.mpr ⟨hy,hx,Ne.symm hn⟩⟩,add_comm _ _⟩

def pwgt (C R : Finset (W n)) (w : ℕ → ℤ) (i : Pair n) := w (friends C R i.1).card

lemma pv_weighted (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (w : ℕ → ℤ) (hval : valid_amp n R.card) :
    let T := pairs C R
    let W := pwgt C R w
    (∑ i ∈ T, W i * fw T pv W (pv i)) ≤ 2 * ampl n R.card * (∑ i ∈ T, W i ^ 2) := by
  refine weighted _ _ _ hc hr hi (pv_ok' hc hr hi) ?_ hval
  intro i h
  have hn : i ≠ flipPair i := fun e => (mem_offDiag.mp (mem_sigma.mp h).2).2.2 (congrArg (fun i : Pair n => i.2.1) e)
  rw [pv_fiber hc hr i h]
  simp [hn,pwgt,two_mul]; rfl

lemma sum_od (s : Finset (W n)) (f : W n → ℤ) :
    (∑ i ∈ s.offDiag, (f i.1 + f i.2)) = 2*((s.card:ℤ)-1)*(∑ i ∈ s, f i) := by
  have heq : s.offDiag = (s ×ˢ s).filter (fun i => i.1 ≠ i.2) := by
    ext; simp only [mem_filter, mem_offDiag,mem_product,and_assoc]
  have hh (a) (ha : a ∈ s) : (∑ b ∈ s, if a ≠ b then f a else 0) = (s.card-1:ℤ)*f a := by
    have he := sum_ite_eq_of_mem s a (fun _ => f a) ha
    have ht : (∑ b ∈ s, if a ≠ b then f a else 0) + (∑ b ∈ s, if a = b then f a else 0) = ∑ _ ∈ s, f a := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro b _; split <;> simp_all
    rw [he,sum_const,nsmul_eq_mul] at ht; linarith
  rw [sum_add_distrib,heq,sum_filter,sum_filter,sum_product,sum_product, sum_comm (f:=fun a b => if a ≠ b then f b else 0)]
  have h' : (∑ a ∈ s, ∑ b ∈ s, if a ≠ b then f a else 0) = (s.card-1:ℤ)*∑ a ∈ s, f a := by
    rw [mul_sum]; exact sum_congr rfl hh
  have h'' : (∑ a ∈ s, ∑ b ∈ s, if b ≠ a then f a else 0) = (s.card-1:ℤ)*∑ a ∈ s, f a := by
    rw [← h']; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; by_cases h : b = a <;> (first | subst b; rfl | simp [h, Ne.symm h])
  rw [h',h'']; ring

lemma sum_w_le (C R : Finset (W n)) (w : ℕ → ℤ) (K : ℤ)
    (hw : ∀ k, w k * k ≤ K) (f : W n → W n → ℤ)
    (hf : ∀ u ∈ R, ∀ x ∈ gang C R u, 0 ≤ f u x) (hf0 : ∀ u ∈ R, f u u = 0) :
    (∑ i ∈ pairs C R, pwgt C R w i * (f i.1 i.2.1 + f i.1 i.2.2)) ≤
      2*K*∑ u ∈ R, ∑ x ∈ friends C R u, f u x := by
  rw [pairs,sum_sigma,mul_sum]; apply sum_le_sum; intro u hu
  simp only [pwgt,← mul_sum,sum_od]
  have hf' : 0 ≤ ∑ x ∈ friends C R u, f u x := sum_nonneg (fun x hx => hf u hu x (mem_insert_of_mem hx))
  rw [gang,sum_insert (no_friend hu),hf0 _ hu,zero_add,card_insert_of_notMem (no_friend hu)]
  push_cast
  have := mul_le_mul_of_nonneg_right (hw (friends C R u).card) hf'
  linarith

end Singletons

open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)} {x y u b : W n}
lemma private_inside (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (hval : valid_amp n R.card) :
    let s := (priv C R).card+1
    s*s + 4*((priv C R).card-R.card) ≤ s * ampl n R.card + 2*E (priv C R) := by
  intro s
  let D := insert 0 ((priv C R).image (pvec R))
  have hz : (0 : V n) ∉ (priv C R).image (pvec R) := by
    intro h; obtain ⟨y,hy,e⟩ := mem_image.mp h; exact pv_ne hy e
  have hd : D.card = s := by
    unfold D s; rw [card_insert_of_notMem hz, card_image_of_injOn (pv_inj hc hr)]
  have sumD (f : V n → ℤ) : ∑ v ∈ D, f v = f 0 + ∑ x ∈ priv C R, f (pvec R x) := by
    unfold D; rw [sum_insert hz,sum_image (pv_inj hc hr)]
  have h0 : fourier D 0 = s := by simp [fourier,dot,signZ,hd]
  have row (y) (hy : y ∈ priv C R) : (s:ℤ) + 2*(∑ x ∈ priv C R, common R x y : ℕ) - 2 - 2*deg (priv C R) y ≤ fourier D (pvec R y) := by
    have le := sum_le_sum (s:=priv C R) fun x hx => priv_fourier hc hr hi ha hx hy
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum, ← mul_sum, ← Nat.cast_sum] at le
    simp only [sum_ite_eq', ite_eq_left hy] at le
    have eq : (deg (priv C R) y : ℤ) = ∑ x ∈ priv C R, (edge x y:ℤ) := by
      simp only [deg,Nat.cast_sum]; exact sum_congr rfl fun _ _ => congrArg _ (symm_edge _ _)
    rw [eq,fourier,sumD,show signZ (dot 0 (pvec R y)) = 1 by simp [dot,signZ]]
    unfold s; omega
  have all := sum_le_sum row
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum,← mul_sum,← Nat.cast_sum, ← Nat.cast_sum] at all
  have hle := common_le C R
  have hdiag := common_self C R
  have hm := fourier_bound hc hr hi hval
  change ∑ v ∈ D, fourier D v ≤ _ at hm
  rw [sumD,h0,hd] at hm
  have eq : (s:ℤ) * s = s + (priv C R).card * (s:ℤ) := by unfold s; push_cast;ring
  unfold E at *
  exact_mod_cast (show (s:ℤ)*s + 4*(((priv C R).card-R.card:ℕ):ℤ) ≤ s * (ampl n R.card:ℤ) + 2*(∑ x ∈ priv C R, deg (priv C R) x : ℕ) by omega)

lemma double_cap2 (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R) :
    alpha (doubles C R) (2^n / 2^R.card / 2) := by
  intro D hs hd
  by_cases hD : D = ∅
  · simp [hD]
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hD
  have wt (x) (hx : x ∈ D) : ∑ i, pvec R x i = 1 := by
    obtain ⟨hx,_,u,hu,v,hv,_,_,_,e⟩ := double_data (hs hx)
    simp only [e,Pi.add_apply,sum_add_distrib,odd_vec hc hx,odd_vec hc (hr hu),odd_vec hc (hr hv)]
    decide
  let enc (x : ↥D) (a : ZMod 2) (f : ↥R → ZMod 2) : V n :=
    pvec R x.val + a • pvec R y + ∑ z : ↥R, f z • vec z.val
  have dec x a f (z : ↥R) : dot (enc x a f) (vec z.val) = f z := by
    dsimp only [enc]
    rw [dot_add,orth hc hr hi,dot_add,double_zero hc hr hi (hs x.property) z.property]
    have e := double_zero hc hr hi (hs hy) z.property
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum] at *
    simp only [e,mul_zero,zero_add]
  let code (z : (↥D × ZMod 2) × (↥R → ZMod 2)) := enc z.1.1 z.1.2 z.2
  have inj : Function.Injective code := by
    rintro ⟨⟨x,a⟩,f⟩ ⟨⟨u,b⟩,g⟩ (e : enc x a f = enc u b g)
    have hf : f = g := funext fun z => by rw [← dec x a f z, e, dec]
    subst g
    dsimp only [enc] at e
    have e' := add_right_cancel e
    have hh := congrArg (fun t : V n => ∑ i, t i) e'
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,wt _ hy,
      wt _ x.property,wt _ u.property,mul_one] at hh
    have ha := add_left_cancel hh
    subst b
    have hv : x = u := Subtype.ext (double_inj hc hr hi hs hd x.property u.property (add_right_cancel e'))
    subst u; rfl
  have H := Fintype.card_le_of_injective code inj
  apply (Nat.le_div_iff_mul_le (by decide)).2
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  simpa [V,Fintype.card_fun,ZMod.card] using H

lemma edges_parts : E (priv C R) + E (doubles C R) ≤ E (C \ R) := by
  have sub : priv C R ⊆ C \ R := filter_subset _ _
  have sub' : doubles C R ⊆ (C \ R) \ priv C R := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun h => (by have h' : deg R x = 1 := (mem_filter.mp h).2; omega)⟩
  unfold E
  conv => rhs; rw [← sum_sdiff sub,add_comm]
  apply Nat.add_le_add
  · exact sum_le_sum fun _ _ => sum_le_sum_of_subset sub
  · refine le_trans ?_ (sum_le_sum_of_subset (f:=deg (C \ R)) sub')
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset (filter_subset _ _)

end Singletons

open CWBounds Finset Complex
namespace Singletons
variable {n : ℕ} {C R : Finset (W n)}
noncomputable def phase (v : V n) : ℂ := ∏ i, if v i = 0 then 1 else I

def kerF (R : Finset (W n)) : Finset (V n) := univ.filter fun v => ∀ y ∈ R, dot v (vec y) = 0

lemma phase_vec (x : W n) : phase (vec x) = I ^ x.card := by
  simp [phase,vec,ite_not]

lemma phase_add (v w : V n) : phase (v+w) = phase v * phase w * (signZ (dot v w) : ℂ) := by
  have aux (s : Finset (Fin n)) : (signZ (∑ i ∈ s, v i*w i):ℂ) = ∏ i ∈ s, (signZ (v i*w i) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp [signZ]
    | @insert i s h ih => rw [sum_insert h,prod_insert h,← signZ_add,Int.cast_mul,ih]
  unfold phase dot
  rw [aux,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases (v i) with hv|hv <;> rcases cases (w i) with hw|hw <;>
    simp [hv,hw,show (1:ZMod 2)+1 = 0 by decide,signZ,I_mul_I]


lemma ker_split {x : W n} (h : vec x ∈ kerF R) (hx : dot (vec x) (vec x) = 1)
    {M : Type} [AddCommMonoid M] (f : V n → M) :
    (∑ v ∈ kerF R, f v) = ∑ v ∈ kerF (insert x R), (f v + f (v + vec x)) := by
  have hk : kerF (insert x R) = (kerF R).filter fun v => dot v (vec x) = 0 := by
    ext; simp [kerF,and_comm]
  have hker (v : V n) (hv : v ∈ kerF R) : v + vec x ∈ kerF R := by
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
    rw [dot_add,(mem_filter.mp hv).2 _ hz,(mem_filter.mp h).2 _ hz,add_zero]
  have inv (v : V n) : v + vec x + vec x = v := by
    funext i
    exact (show ∀ a b : ZMod 2, a+b+b = a by decide) _ _
  rw [hk,sum_add_distrib,← sum_filter_add_sum_filter_not (kerF R) (fun v => dot v (vec x) = 0) f]
  congr 1
  symm
  refine sum_bij' (fun v _ => v+vec x) (fun v _ => v+vec x) ?_ ?_ (fun v _ => inv v) (fun v _ => inv v) (fun v _ => rfl)
  · intro v hv
    obtain ⟨hv,hx'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hker v hv,by rw [dot_add,hx,hx',zero_add]; decide⟩
  · intro v hv
    obtain ⟨hv,hx'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hker v hv,by rw [dot_add,hx]; exact (show ∀ a : ZMod 2, a ≠ 0 → a+1 = 0 by decide) _ hx'⟩

lemma gauss (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) :
    2^R.card * (kerF R).card = 2^n ∧ (2:ℂ)^R.card * (∑ v ∈ kerF R, phase v) = (1+I)^(n+R.card) := by
  induction R using Finset.induction_on with
  | empty =>
    have h : kerF (∅ : Finset (W n)) = univ := by ext; simp [kerF]
    rw [h]
    constructor
    · simp [V,ZMod.card]
    · have a : (∑ j : ZMod 2, if j = 0 then (1:ℂ) else I) = 1 + I := by
        rw [show (univ : Finset (ZMod 2)) = {0,1} by decide]
        simp
      have t := Fintype.prod_sum (κ:=fun _ : Fin n => ZMod 2) (fun _ j => if j = 0 then (1:ℂ) else I)
      simp only [phase,← t,a,prod_const,card_univ,Fintype.card_fin,card_empty,pow_zero,one_mul,add_zero]
  | @insert x R hx ih =>
    have hx' := mem_insert_self x R
    have hs : R ⊆ insert x R := subset_insert x R
    obtain ⟨h1,h2⟩ := ih (Subset.trans hs hr) (fun y hy z hz => hi _ (hs hy) _ (hs hz))
    have h : vec x ∈ kerF R := by
      refine mem_filter.mpr ⟨mem_univ _, fun z hz => ?_⟩
      rw [off (p:=0) hc (hr hx') (hr (hs hz)) (fun e => hx (e.symm ▸ hz)),hi _ hx' _ (hs hz),Nat.cast_zero]
    have hu : dot (vec x) (vec x) = 1 := by rw [dot_vec,inter_self,hc.1 _ (hr hx')]; decide
    rw [card_insert_of_notMem hx]
    constructor
    · have he := ker_split h hu (fun _ => (1:ℕ))
      simp only [sum_const,smul_eq_mul,mul_one] at he
      rw [← h1,he,pow_succ];ring
    · rw [ker_split h hu phase] at h2
      have hv : phase (vec x) = -I := by rw [phase_vec,hc.1 _ (hr hx')]; norm_num [show (7:ℕ)=2+2+2+1 by decide,pow_add,sq,I_mul_I]
      have eq : (∑ v ∈ kerF (insert x R), (phase v + phase (v + vec x))) * (1 + I) =
          (∑ v ∈ kerF (insert x R), phase v) * 2 := by
        rw [sum_mul,sum_mul]
        refine sum_congr rfl fun v hv' => ?_
        rw [phase_add,hv,(mem_filter.mp hv').2 x hx']
        simp only [signZ,ite_true,Int.cast_one,mul_one]
        linear_combination -phase v * I_sq
      rw [← add_assoc,pow_succ,pow_succ,← h2,mul_assoc,mul_assoc,eq];ring

def gc : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | m+1 => let (a,b) := gc m; (a-b,a+b)

lemma gc_val (m) : ((1+I)^m).re = ((gc m).1 : ℝ) ∧ ((1+I)^m).im = ((gc m).2 : ℝ) := by
  induction m with
  | zero => simp [gc]
  | succ m h => simp [gc,pow_succ,h.1,h.2]

noncomputable def score (v : V n) : ℝ := 1 + signZ (∑ i, v i) + 2 * (phase v).re

lemma score_nonneg (v : V n) : 0 ≤ score v := by
  have e : v+v=0 := by funext j;exact (show ∀ a : ZMod 2, a+a=0 by decide) _
  have h := phase_add v v
  have hd : dot v v = ∑ j, v j := sum_congr rfl fun j _ => (show ∀ a : ZMod 2, a*a=a by decide) _
  rw [hd,e,show phase (0 : V n) = 1 by simp [phase]] at h
  unfold score signZ at *
  split at h
  next hz =>
    simp [hz] at h ⊢
    have hz' : (phase v - 1) * (phase v + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hz' with h|h
    · rw [sub_eq_zero.mp h]; norm_num
    · rw [eq_neg_of_add_eq_zero_left h]; norm_num
  next hz =>
    simp [hz] at h ⊢
    have hz' : (phase v - I) * (phase v + I) = 0 := by linear_combination h - I_sq
    rcases mul_eq_zero.mp hz' with h|h
    · rw [sub_eq_zero.mp h]; norm_num
    · rw [eq_neg_of_add_eq_zero_left h]; norm_num

lemma score_priv (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
    {v} (hv : v ∈ insert 0 ((priv C R).image (pvec R))) : score v = 4 := by
  have he := (pv_ok (p:=0) hc hr hi hv).1
  suffices phase v = 1 by norm_num [score,he,this,signZ]
  rcases mem_insert.mp hv with rfl|hv
  · simp [phase]
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨hyc,_,z,hz,hxy,e⟩ := priv_data hy
  rw [e,phase_add,phase_vec,phase_vec,hc.1 y hyc,hc.1 z (hr hz),dot_vec,hxy]
  norm_num [show (7:ℕ)=2+2+2+1 by decide,pow_add,sq,I_mul_I,signZ]

lemma balanced (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) {y} (hy : y ∈ doubles C R) :
    (∑ v ∈ kerF R, (signZ (∑ i, v i) : ℝ)) = 0 := by
  let f (v : V n) : ℝ := signZ (∑ i, v i)
  let w := pvec R y
  have he : (∑ i, w i) = 1 := by
    obtain ⟨hyc,_,u,hu,v,hv,_,_,_,e⟩ := double_data hy
    simp only [w,e,Pi.add_apply,sum_add_distrib,odd_vec (p:=0) hc hyc,odd_vec (p:=0) hc (hr hu),odd_vec (p:=0) hc (hr hv)]
    decide
  have hker (v : V n) (hv : v ∈ kerF R) : v + w ∈ kerF R := by
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
    rw [dot_add,(mem_filter.mp hv).2 _ hz,double_zero (p:=0) hc hr hi hy hz,add_zero]
  have inv (v : V n) : v + w + w = v := by
    funext i
    exact (show ∀ a b : ZMod 2, a+b+b = a by decide) _ _
  have e : (∑ v ∈ kerF R, f v) = ∑ v ∈ kerF R, f (v+w) := by
    symm
    exact sum_bij' (fun v _ => v+w) (fun v _ => v+w) hker hker (fun v _ => inv v) (fun v _ => inv v) (fun v _ => rfl)
  have neg (v : V n) : f (v+w) = - f v := by
    simp only [f,Pi.add_apply,sum_add_distrib,he,← signZ_add,Int.cast_mul,show signZ 1 = -1 by decide];simp
  simp_rw [neg,sum_neg_distrib] at e
  change (∑ v ∈ kerF R, f v) = 0
  linarith

lemma gauss_bound (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) {y} (hy : y ∈ doubles C R) :
    (2:ℤ)^R.card * (4 * ((priv C R).card+1 : ℤ)) ≤ 2^n + 2*(gc (n+R.card)).1 := by
  obtain ⟨h1,h2⟩ := gauss hc hr hi
  have hg : (2:ℝ)^R.card * (∑ v ∈ kerF R, (phase v).re) = ((gc (n+R.card)).1 : ℝ) := by
    have hu := congrArg Complex.re h2
    rw [(gc_val _).1] at hu
    rw [show (2:ℂ)^R.card = Complex.ofReal ((2:ℝ)^R.card) by simp] at hu
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum] using hu
  let D := insert 0 ((priv C R).image (pvec R))
  have hsub : D ⊆ kerF R := fun v hv => mem_filter.mpr ⟨mem_univ _, (pv_ok (p:=0) hc hr hi hv).2⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=score) hsub (fun v _ _ => score_nonneg v)
  have hz : 0 ∉ (priv C R).image (pvec R) := by
    intro h; obtain ⟨y,hy,e⟩ := mem_image.mp h; exact pv_ne hy e
  have hd : D.card = (priv C R).card+1 := by
    unfold D; rw [card_insert_of_notMem hz, card_image_of_injOn (pv_inj (p:=0) hc hr)]
  rw [sum_congr rfl (fun _ hv => score_priv hc hr hi hv),sum_const,nsmul_eq_mul,hd] at hs
  simp only [score,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,balanced hc hr hi hy,← mul_sum,add_zero] at hs
  have hh : (2:ℝ)^R.card * (kerF R).card = 2^n := by exact_mod_cast h1
  have ht : (2:ℝ)^R.card * (4 * (((priv C R).card:ℝ)+1)) ≤ 2^n + 2*((gc (n+R.card)).1:ℝ) := by
    push_cast at hs
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)^R.card by positivity),hh,hg]
  exact_mod_cast ht

lemma uncond (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) :
    (2:ℤ)^R.card * (4 * ((priv C R).card+1 : ℤ)) ≤ 2*2^n + 2*(gc (n+R.card)).1 := by
  obtain ⟨h1,h2⟩ := gauss hc hr hi
  have hg : (2:ℝ)^R.card * (∑ v ∈ kerF R, (phase v).re) = ((gc (n+R.card)).1 : ℝ) := by
    have hu := congrArg Complex.re h2
    rw [(gc_val _).1] at hu
    rw [show (2:ℂ)^R.card = Complex.ofReal ((2:ℝ)^R.card) by simp] at hu
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum] using hu
  let D := insert 0 ((priv C R).image (pvec R))
  have hsub : D ⊆ kerF R := fun v hv => mem_filter.mpr ⟨mem_univ _, (pv_ok (p:=0) hc hr hi hv).2⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=score) hsub (fun v _ _ => score_nonneg v)
  have hz : 0 ∉ (priv C R).image (pvec R) := by
    intro h; obtain ⟨y,hy,e⟩ := mem_image.mp h; exact pv_ne hy e
  have hd : D.card = (priv C R).card+1 := by
    unfold D; rw [card_insert_of_notMem hz, card_image_of_injOn (pv_inj (p:=0) hc hr)]
  rw [sum_congr rfl (fun _ hv => score_priv hc hr hi hv),sum_const,nsmul_eq_mul,hd] at hs
  simp only [score,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hs
  have hh0 : (∑ v ∈ kerF R, (signZ (∑ i, v i) : ℝ)) ≤ (kerF R).card := by
    simpa using sum_le_sum (s:=kerF R) (fun v _ => (show (signZ (∑ i, v i) : ℝ) ≤ 1 by unfold signZ;split <;> norm_num))
  have hh : (2:ℝ)^R.card * (kerF R).card = 2^n := by exact_mod_cast h1
  have ht : (2:ℝ)^R.card * (4 * (((priv C R).card:ℝ)+1)) ≤ 2*2^n + 2*((gc (n+R.card)).1:ℝ) := by
    push_cast at hs
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)^R.card by positivity),hh,hg,mul_le_mul_of_nonneg_left hh0 (show 0 ≤ (2:ℝ)^R.card by positivity)]
  exact_mod_cast ht

noncomputable def scoreD (v : V n) : ℝ := 1 - signZ (∑ i, v i) + 2 * (phase v).im

lemma scoreD_nonneg (v : V n) : 0 ≤ scoreD v := by
  have e : v+v=0 := by funext j;exact (show ∀ a : ZMod 2, a+a=0 by decide) _
  have h := phase_add v v
  have hd : dot v v = ∑ j, v j := sum_congr rfl fun j _ => (show ∀ a : ZMod 2, a*a=a by decide) _
  rw [hd,e,show phase (0 : V n) = 1 by simp [phase]] at h
  unfold scoreD signZ at *
  split at h
  next hz =>
    simp [hz] at h ⊢
    have hz' : (phase v - 1) * (phase v + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hz' with h|h
    · rw [sub_eq_zero.mp h]; norm_num
    · rw [eq_neg_of_add_eq_zero_left h]; norm_num
  next hz =>
    simp [hz] at h ⊢
    have hz' : (phase v - I) * (phase v + I) = 0 := by linear_combination h - I_sq
    rcases mul_eq_zero.mp hz' with h|h
    · rw [sub_eq_zero.mp h]; norm_num
    · rw [eq_neg_of_add_eq_zero_left h]; norm_num

lemma scoreD_double (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
    {y} (hy : y ∈ doubles C R) : scoreD (pvec R y) = 4 := by
  obtain ⟨hyc,hyr,u,hu,v,hv,hn,eu,ev,e⟩ := double_data hy
  have he : (∑ i, pvec R y i) = 1 := by
    simp only [e,Pi.add_apply,sum_add_distrib,odd_vec (p:=0) hc hyc,odd_vec (p:=0) hc (hr hu),odd_vec (p:=0) hc (hr hv)]
    decide
  suffices phase (pvec R y) = I by norm_num [scoreD,he,this,signZ]
  rw [e,phase_add,phase_add,phase_vec,phase_vec,phase_vec,hc.1 _ hyc,hc.1 _ (hr hu),hc.1 _ (hr hv),
    dot_add,off (p:=0) hc hyc (hr hu) (fun he => hyr (he ▸ hu)),off (p:=0) hc hyc (hr hv) (fun he => hyr (he ▸ hv)),
    off (p:=0) hc (hr hu) (hr hv) hn,hi _ hu _ hv,eu,ev]
  norm_num [show (7:ℕ)=2+2+2+1 by decide,pow_add,sq,I_mul_I,signZ]

def gcap (n r : ℕ) := (2^n + 2*(gc (n+r)).2).toNat / (2^r * 4)

lemma gauss_double (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) :
    alpha (doubles C R) (gcap n R.card) := by
  intro D hD hI
  by_cases he : D.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp he]; simp
  obtain ⟨y,hy⟩ := he
  have hyd := hD hy
  obtain ⟨h1,h2⟩ := gauss hc hr hi
  have hg : (2:ℝ)^R.card * (∑ v ∈ kerF R, (phase v).im) = ((gc (n+R.card)).2 : ℝ) := by
    have hu := congrArg Complex.im h2
    rw [(gc_val _).2] at hu
    rw [show (2:ℂ)^R.card = Complex.ofReal ((2:ℝ)^R.card) by simp] at hu
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.im_sum] using hu
  have hsub : D.image (pvec R) ⊆ kerF R := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,fun _ hz => double_zero (p:=0) hc hr hi (hD hx) hz⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=scoreD) hsub (fun v _ _ => scoreD_nonneg v)
  have hs0 : ∀ v ∈ D.image (pvec R), scoreD v = 4 := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact scoreD_double hc hr hi (hD hx)
  rw [sum_congr rfl hs0,sum_const,nsmul_eq_mul,card_image_of_injOn (double_inj (p:=0) hc hr hi hD hI)] at hs
  simp only [scoreD,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,balanced hc hr hi hyd,← mul_sum,sub_zero] at hs
  have hh : (2:ℝ)^R.card * (kerF R).card = 2^n := by exact_mod_cast h1
  have ht : (2:ℝ)^R.card * (4 * ((D.card:ℝ))) ≤ 2^n + 2*((gc (n+R.card)).2:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)^R.card by positivity),hh,hg]
  have hl : (2:ℤ)^R.card * (4 * (D.card:ℤ)) ≤ 2^n + 2*(gc (n+R.card)).2 := by exact_mod_cast ht
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  apply Int.ofNat_le.mp
  push_cast
  exact le_trans (by linarith only [hl] : (D.card:ℤ) * (2^R.card * 4) ≤ 2^n + 2*(gc (n+R.card)).2) (by omega)


def tGauss (p n r U G M : ℕ) :=
  p = 0 ∧ (M + 4*pcap n r ≤ 6*U+G ∨ (2:ℤ)^r * ((M:ℤ)-4) + (2*2^n + 2*(gc (n+r)).1) ≤ 2^r * (6*U+(G:ℤ))) ∧ 2^n+2*(gc (n+r)).1 < (2:ℤ)^r * (4*(((4*U+4+G-M)/2:ℕ):ℤ))
instance (p n r U G M : ℕ) : Decidable (tGauss p n r U G M) := by unfold tGauss;infer_instance

lemma apply_gauss {p : ℕ} (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    {U G M : ℕ}
    (h1 : 4*U+E (C \ R) ≤ E C + 2*(priv C R).card) (h2 : G ≤ E (C \ R))
    (h3 : 6*U+E (C \ R) ≤ E C + 4*(priv C R).card + 2*(doubles C R).card)
    (hp : (priv C R).card ≤ pcap n R.card) (H : tGauss p n R.card U G M) : M ≤ E C := by
  by_contra! bad
  obtain ⟨rfl,hg,ht⟩ := H
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (doubles C R).card by
    rcases hg with hg|hg
    · omega
    have hu := uncond hc hr hi
    have hu1 : (M:ℤ) + 4*(priv C R).card ≤ 6*U+G := by
      apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^R.card by positivity)
      linarith only [hg,hu]
    omega)
  have hs : (4*U+4+G-M)/2 ≤ (priv C R).card+1 := by omega
  have hu := gauss_bound hc hr hi hy
  apply not_le.mpr ht
  refine le_trans ?_ hu
  have he : (((4*U+4+G-M)/2:ℕ):ℤ) ≤ (priv C R).card+1 := by exact_mod_cast hs
  gcongr
end Singletons

open CWBounds Finset Complex
namespace Singletons
variable {n : ℕ} {C R : Finset (W n)}

lemma ker_plus {x y : V n} (hx : x ∈ kerF R) (hy : y ∈ kerF R) : x+y ∈ kerF R := by
  refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
  rw [dot_add,(mem_filter.mp hx).2 z hz,(mem_filter.mp hy).2 z hz,add_zero]

lemma ker_shift {x : V n} (hx : x ∈ kerF R) {M : Type} [AddCommMonoid M] (f : V n → M) :
    (∑ v ∈ kerF R, f v) = ∑ v ∈ kerF R, f (v+x) := by
  have inv (v : V n) : v + x + x = v := by
    funext i
    exact (show ∀ a b : ZMod 2, a+b+b = a by decide) _ _
  symm
  exact sum_bij' (fun v _ => v+x) (fun v _ => v+x) (fun _ h => ker_plus h hx) (fun _ h => ker_plus h hx)
    (fun v _ => inv v) (fun v _ => inv v) (fun v _ => rfl)

lemma prod_phase {x y : V n} (hx : x ∈ kerF R) (hy : y ∈ kerF R)
    (px : phase x = 1) (py : phase y = 1) :
    (∑ u ∈ kerF R, (phase u).re * (signZ (dot x u):ℝ) * signZ (dot y u)) =
      (∑ u ∈ kerF R, phase u).re * signZ (dot x y) := by
  conv => rhs; rw [ker_shift (ker_plus hx hy)]
  rw [Complex.re_sum,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [phase_add,phase_add x y,px,py,one_mul,one_mul,dot_comm u,dot_add,← signZ_add]
  have aux (z : ZMod 2) : signZ z * signZ z = 1 := by unfold signZ;split <;> decide
  simp only [Complex.mul_re,Complex.intCast_re,Complex.intCast_im,mul_zero,sub_zero,Complex.mul_im,zero_mul,add_zero,Int.cast_mul]
  have e : (signZ (dot x y):ℝ) * (signZ (dot x y):ℝ) = 1 := by exact_mod_cast aux _
  linear_combination -(phase u).re * signZ (dot x u) * signZ (dot y u) * e

lemma phase_sign (u : V n) : phase u * (signZ (∑ i, u i):ℂ) = star (phase u) := by
  have e : u+u=0 := by funext j;exact (show ∀ a : ZMod 2, a+a=0 by decide) _
  have h := phase_add u u
  have hd : dot u u = ∑ j, u j := sum_congr rfl fun j _ => (show ∀ a : ZMod 2, a*a=a by decide) _
  rw [hd,e,show phase (0 : V n) = 1 by simp [phase]] at h
  unfold signZ at *
  split at h
  next hz =>
    simp [hz] at h ⊢
    have hz' : (phase u - 1) * (phase u + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hz' with h|h
    · rw [sub_eq_zero.mp h]; simp
    · rw [eq_neg_of_add_eq_zero_left h]; simp
  next hz =>
    simp [hz] at h ⊢
    have hz' : (phase u - I) * (phase u + I) = 0 := by linear_combination h - I_sq
    rcases mul_eq_zero.mp hz' with h|h
    · rw [sub_eq_zero.mp h]; simp
    · rw [eq_neg_of_add_eq_zero_left h]; simp

lemma prod_parity {x y : V n} (hx : x ∈ kerF R) (hy : y ∈ kerF R)
    (px : phase x = 1) (py : phase y = 1) (ex : ∑ i, x i = 0)
    (hg : (∑ u ∈ kerF R, phase u).im ≠ 0) :
    (∑ u ∈ kerF R, signZ (∑ i, u i) * signZ (dot x u) * signZ (dot y u)) = 0 := by
  let b (u : V n) := (∑ i, u i) + dot x u + dot y u
  have hb : ∃ v ∈ kerF R, b v ≠ 0 := by
    by_contra! bad
    have e := bad x hx
    have hxx : dot x x = 0 := by simpa only [dot,show ∀ a : ZMod 2, a*a=a by decide] using ex
    simp only [b,ex,hxx,zero_add,dot_comm y x] at e
    have hc : (∑ u ∈ kerF R, phase u) = star (∑ u ∈ kerF R, phase u) := by
      conv => lhs;rw [ker_shift (ker_plus hx hy)]
      rw [star_sum]
      apply sum_congr rfl
      intro u hu
      have hv : dot (x+y) u = ∑ j, u j := by
        rw [dot_add]
        exact (show ∀ a b c : ZMod 2, a+b+c=0 → b+c=a by decide) _ _ _ (bad u hu)
      rw [phase_add,phase_add x y,px,py,e,dot_comm u,hv,← phase_sign]
      simp [signZ]
    have := congrArg Complex.im hc
    simp at this
    exact hg (by rw [Complex.im_sum];linarith)
  obtain ⟨v,hv,hn⟩ := hb
  have e := ker_shift hv (fun u => signZ (b u))
  have neg (u) : signZ (b (u+v)) = -signZ (b u) := by
    have add : b (u+v) = b u + b v := by
      simp only [b,dot_comm x,dot_comm y,dot_add,Pi.add_apply,sum_add_distrib];abel
    rw [add,← signZ_add,show signZ (b v) = -1 by simp [signZ,hn]];ring
  simp only [neg,sum_neg_distrib] at e
  simp_rw [signZ_add]
  change (∑ u ∈ kerF R, signZ (b u)) = 0
  omega

section Spectral
variable {ι : Type} (T : Finset ι) (v : ι → V n) (w : ι → ℤ)

lemma packingK (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
    (ho : ∀ i ∈ T, v i ∈ kerF R) :
    (2:ℤ)^R.card * (∑ u ∈ kerF R, fw T v w u ^ 2) ≤ ∑ u, fw T v w u ^ 2 := by
  let D := kerF R
  let code (z : ↥D × (↥R → ZMod 2)) := z.1.val + ∑ y : ↥R, z.2 y • vec y.val
  have dec (z : ↥D × (↥R → ZMod 2)) (t : ↥R) : dot (code z) (vec t.val) = z.2 t := by
    dsimp only [code]
    rw [dot_add,orth (p:=0) hc hr hi,(mem_filter.mp z.1.property).2 _ t.property,zero_add]
  have inj : Function.Injective code := by
    rintro ⟨a,f⟩ ⟨b,g⟩ e
    have eg : f = g := funext fun t => (dec (a,f) t).symm.trans (e.symm ▸ dec (b,g) t)
    subst g
    have h : a = b := Subtype.ext (add_right_cancel e)
    rw [h]
  have constf (z : ↥D × (↥R → ZMod 2)) : fw T v w (code z) = fw T v w z.1.val := by
    apply sum_congr rfl
    intro u hu
    have hv : dot (∑ y : ↥R, z.2 y • vec y.val) (v u) = 0 := by
      simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
      rw [sum_comm]
      apply sum_eq_zero
      intro y _
      rw [← mul_sum, show (∑ i, vec y.val i * v u i) = 0 from (dot_comm _ _).trans
        ((mem_filter.mp (ho u hu)).2 _ y.property), mul_zero]
    unfold code
    rw [dot_comm,dot_add,hv,add_zero,dot_comm]
  have hpow : (∑ z, fw T v w (code z)^2) ≤ ∑ u, fw T v w u ^ 2 := by
    rw [← sum_image (f:=fun u => fw T v w u ^ 2) (s:=univ) (Set.injOn_of_injective inj)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [constf,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,ZMod.card,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat, ← mul_sum] at hpow
  rw [← (kerF R).sum_attach]; exact hpow

lemma weight_sum (R : Finset (W n)) (g : V n → ℝ) (d : ℝ)
    (h : ∀ i ∈ T, ∀ j ∈ T, (∑ u ∈ kerF R, g u * signZ (dot (v i) u) * signZ (dot (v j) u)) = d * signZ (dot (v i) (v j))) :
    (∑ u ∈ kerF R, g u * (fw T v w u:ℝ)^2) = d * (∑ i ∈ T, w i * fw T v w (v i):ℤ) := by
  simp only [fw,Int.cast_sum,Int.cast_mul,sq,sum_mul_sum];simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [dot_comm (v j) (v i)]
  calc
    _ = w i * (w j:ℝ) * ∑ u ∈ kerF R, g u * signZ (dot (v i) u) * signZ (dot (v j) u) := by
      rw [mul_sum];apply sum_congr rfl;intro u _;ring
    _ = _ := by rw [h i hi j hj];ring

lemma sharp_bound (R : Finset (W n)) (g : V n → ℝ) (b : ℝ)
    (ho : ∀ i ∈ T, v i ∈ kerF R)
    (hm : ∀ i ∈ T, (T.filter (fun j => v j = v i)).card = 2)
    (hg : ∀ i ∈ T, g (v i) = b) (hn : ∀ u, 0 ≤ g u) :
    b * (∑ i ∈ T, fw T v w (v i)^2:ℤ) ≤ 2 * ∑ u ∈ kerF R, g u * (fw T v w u:ℝ)^2 := by
  have hf : (∑ i ∈ T, fw T v w (v i) ^ 2) = 2 * ∑ u ∈ T.image v, fw T v w u ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (t := T.image v) (g := v) (fun _ => mem_image_of_mem v), mul_sum]
    refine sum_congr rfl ?_
    intro u hu; obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [show (2 : ℤ) = ((T.filter (fun j => v j = v i)).card:ℤ) by simp [hm i hi], ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  rw [hf,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,mul_left_comm,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (b := ∑ u ∈ T.image v, g u * (fw T v w u:ℝ)^2) ?_ ?_
  · refine le_of_eq (sum_congr rfl ?_)
    intro u hu; obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [hg _ hi,Int.cast_pow]
  · exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ho) (fun u _ _ => mul_nonneg (hn u) (sq_nonneg _))

lemma sharpen (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
    (ho : ∀ i ∈ T, v i ∈ kerF R) (hp : ∀ i ∈ T, phase (v i) = 1)
    (he : ∀ i ∈ T, (∑ j, v i j) = 0)
    (hm : ∀ i ∈ T, ((T.filter (fun j => v j = v i)).card = 2 ∧
        ∑ j ∈ T.filter (fun j => v j = v i), w j = 2*w i))
    (a : ℤ) (ha : 0 < a) (hpow : (2:ℤ)^n ≤ 2^R.card * a^2)
    (hg : (∑ u ∈ kerF R, phase u).re = -a ∨
       ((∑ u ∈ kerF R, phase u).re = 0 ∧ (∑ u ∈ kerF R, phase u).im ≠ 0)) :
    (∑ i ∈ T, w i * fw T v w (v i)) ≤ a * (∑ i ∈ T, w i^2) := by
  let S := ∑ i ∈ T, w i * fw T v w (v i)
  let Q := ∑ i ∈ T, w i^2
  let B := ∑ i ∈ T, fw T v w (v i)^2
  let P := ∑ u ∈ kerF R, fw T v w u ^ 2
  have hP : P ≤ (2*Q)*a^2 := by
    have h := packingK T v w hc hr hi ho
    rw [pw T v w (fun i hi => (hm i hi).2)] at h
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<2^R.card by positivity)
    rw [mul_left_comm]
    exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hB : 2*a*S ≤ a^2*Q+B := by
    have h := sum_nonneg (s:=T) fun i _ => sq_nonneg (a*w i - fw T v w (v i))
    simp only [sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib, mul_assoc,← mul_sum] at h
    unfold S Q B;linarith only [h]
  have hR := weight_sum T v w R (fun u => (phase u).re) _ (fun i h j k =>
    prod_phase (ho i h) (ho j k) (hp i h) (hp j k))
  have hZ : 0 < (a:ℝ) := by exact_mod_cast ha
  have hB' : 2*(a:ℝ)*S ≤ (a:ℝ)^2*Q+B := by exact_mod_cast hB
  have hP' : (P:ℝ) ≤ 2*Q*(a:ℝ)^2 := by exact_mod_cast hP
  have hP0 : (P:ℝ) = ∑ u ∈ kerF R, (fw T v w u:ℝ)^2 := by simp [P]
  change _ = _ * (S:ℝ) at hR
  suffices (S:ℝ) ≤ (a:ℝ)*Q by exact_mod_cast this
  apply le_of_mul_le_mul_left _ hZ
  rcases hg with hg|⟨hg,hi⟩
  · rw [hg] at hR
    have hb := sharp_bound T v w R (fun u => 1+(phase u).re) 2 ho (fun i h => (hm i h).1)
      (fun i h => by simp [hp _ h];norm_num) (fun u => by
        have h := score_nonneg u; unfold score signZ at h;split at h <;> norm_num at h <;> linarith)
    change 2 * (B:ℝ) ≤ _ at hb
    simp only [add_mul,one_mul,sum_add_distrib,←hP0,hR] at hb
    linarith only [hP',hB',hb]
  · rw [hg,zero_mul] at hR
    have hY := weight_sum T v w R (fun u => signZ (∑ i, u i)) 0 (fun i h j k => by
      rw [zero_mul]; exact_mod_cast prod_parity (ho i h) (ho j k) (hp i h) (hp j k) (he i h) hi)
    rw [zero_mul] at hY
    have hb := sharp_bound T v w R score 4 ho (fun i h => (hm i h).1)
      (fun i h => by norm_num [score,hp _ h,he _ h,signZ]) score_nonneg
    change 4 * (B:ℝ) ≤ _ at hb
    simp only [score,add_mul,one_mul,sum_add_distrib,mul_assoc,← mul_sum,←hP0,hR,hY] at hb
    linarith only [hP',hB',hb]
end Spectral
end Singletons

open CWBounds Finset Complex
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)}

lemma pair_unit (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (i : Pair n) (h : i ∈ pairs C R) : phase (pv i) = 1 := by
  obtain ⟨u,x,y⟩ := i
  obtain ⟨hu,hp⟩ := mem_sigma.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
  change x ≠ y at hn
  have cx : x ∈ C := gang_subset hr hu hx
  have cy : y ∈ C := gang_subset hr hu hy
  have he : edge x y = 1 := by
    change edge x y = 1
    rcases mem_insert.mp hx with e|h
    · change x = u at e; subst x
      rw [symm_edge]
      have hs : y ∈ friends C R u := (mem_insert.mp hy).resolve_left (Ne.symm hn)
      simp [edge,(mem_filter.mp hs).2]
    rcases mem_insert.mp hy with e|k
    · change y = u at e; subst y
      simp [edge,(mem_filter.mp h).2]
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨c,d⟩ := mem_filter.mp k
    have hs := priv_fourier (p:=0) hc hr hi ha a c
    rw [common_eq a hu b,show edge y u = 1 by simp [edge,d],if_neg hn] at hs
    unfold signZ at hs
    have hb : edge x y ≤ 1 := by unfold edge; split <;> decide
    dsimp only at hs
    split at hs <;> norm_num at hs <;> omega
  change phase (vec x + vec y) = 1
  rw [phase_add,off (p:=0) hc cx cy hn,he,phase_vec,phase_vec,hc.1 _ cx,hc.1 _ cy]
  norm_num [show (7:ℕ)=2+2+2+1 by decide,pow_add,sq,I_mul_I,show signZ 1 = -1 by decide]

def sharp_ok (p n r a : ℕ) := a = ampl n r ∨
  (p = 0 ∧ 0 < a ∧ (2:ℤ)^n ≤ 2^r*(2*a)^2 ∧
   ((gc (n+r)).1 = -((2:ℤ)^r*(2*a)) ∨ ((gc (n+r)).1 = 0 ∧ (gc (n+r)).2 ≠ 0)))
instance (p n r a) : Decidable (sharp_ok p n r a) := by unfold sharp_ok;infer_instance

lemma pv_sharp (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ha : alpha C R.card) (w : ℕ → ℤ) (hval : valid_amp n R.card)
    {a : ℕ} (hs : sharp_ok p n R.card a) :
    let T := pairs C R
    let W := pwgt C R w
    (∑ i ∈ T, W i * fw T pv W (pv i)) ≤ 2 * a * (∑ i ∈ T, W i ^ 2) := by
  rcases hs with rfl|⟨rfl,ha',hh,hg⟩
  · exact pv_weighted hc hr hi w hval
  refine sharpen _ _ _ hc hr hi (fun i h => mem_filter.mpr ⟨mem_univ _, (pv_ok' hc hr hi i h).2⟩)
    (pair_unit hc hr hi ha) (fun i h => (pv_ok' hc hr hi i h).1) ?_ _ (by positivity) hh ?_
  · intro i h
    have hn : i ≠ flipPair i := fun e => (mem_offDiag.mp (mem_sigma.mp h).2).2.2 (congrArg (fun i : Pair n => i.2.1) e)
    rw [pv_fiber hc hr i h]
    simp [hn,pwgt,two_mul]; rfl
  have hv := (gauss hc hr hi).2
  have hu := congrArg Complex.re hv
  have ht := congrArg Complex.im hv
  rw [(gc_val _).1] at hu
  rw [(gc_val _).2] at ht
  rw [show (2:ℂ)^R.card = Complex.ofReal ((2:ℝ)^R.card) by simp] at hu ht
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hu ht
  have hn : (2:ℝ)^R.card ≠ 0 := by positivity
  rcases hg with hg|⟨hg,hy⟩
  · left; apply mul_left_cancel₀ hn; rw [hu,hg];push_cast;ring
  right;rw [hg,Int.cast_zero] at hu
  refine ⟨(mul_eq_zero.mp hu).resolve_left hn,fun e => hy ?_⟩
  rw [e,mul_zero] at ht;exact_mod_cast ht.symm
end Singletons
#print axioms Singletons.pv_sharp

open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)} {x y u b : W n}

def err (x y : V n) : ℤ := if dot x y = 0 then 0 else 1

lemma err_nonneg (x y : V n) : 0 ≤ err x y := by unfold err; split <;> decide

lemma err_sign (x y : V n) : signZ (dot x y) = 1 - 2*err x y := by unfold signZ err; split <;> decide

lemma err_sum (C R : Finset (W n)) (w : ℕ → ℤ) (K : ℤ)
    (hw : ∀ k, w k * k ≤ K) (hw0 : ∀ k, 0 ≤ w k) (v : V n) :
    (∑ i ∈ pairs C R, pwgt C R w i * err (pv i) v) ≤
      2*K*∑ x ∈ priv C R, err (pvec R x) v := by
  have h := sum_w_le C R w K hw (fun u x => err (vec x + vec u) v)
    (fun _ _ _ _ => err_nonneg _ _) (fun u _ => by
      rw [show vec u + vec u = 0 by ext j; exact (show ∀ a : ZMod 2, a+a=0 by decide) _]
      simp [err,dot])
  rw [← sum_friends C R (fun x => err (pvec R x) v)]
  have he (u) (hu : u ∈ R) (x) (hx : x ∈ friends C R u) : pvec R x = vec x + vec u := by
    obtain ⟨_,_,b,hb,hxb,hp⟩ := priv_data (mem_filter.mp hx).1
    have := gang_unique hu hb (mem_insert_of_mem hx) (mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hx).1,hxb⟩))
    rwa [this]
  refine le_trans ?_ (le_trans h (le_of_eq ?_))
  · apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (hw0 _)
    rw [pv_res]; unfold err; rw [dot_add]; split_ifs <;> try simp_all only [add_zero,not_true_eq_false]
    all_goals decide
  · congr 1; apply sum_congr rfl; intro u hu; apply sum_congr rfl; intro x hx; rw [he u hu x hx]

lemma err_double (C R : Finset (W n)) (w : ℕ → ℤ) (K : ℤ) (hk : 0 ≤ K)
    (hw : ∀ k, w k * k ≤ K) (hw0 : ∀ k, 0 ≤ w k) :
    let T := pairs C R
    let W := pwgt C R w
    (∑ i ∈ T, W i * ∑ j ∈ T, W j * err (pv j) (pv i)) ≤
      4*K^2*∑ x ∈ priv C R, ∑ y ∈ priv C R, err (pvec R y) (pvec R x) := by
  intro T W
  calc
    _ ≤ ∑ i ∈ T, W i * (2*K*∑ x ∈ priv C R, err (pvec R x) (pv i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (err_sum C R w K hw hw0 (pv i)) (hw0 _)
    _ = 2*K*∑ x ∈ priv C R, ∑ i ∈ T, W i * err (pv i) (pvec R x) := by
      rw [sum_comm (s:=priv C R)]
      simp only [mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro x _
      unfold err; rw [dot_comm, mul_left_comm]
    _ ≤ 2*K*∑ x ∈ priv C R, 2*K*∑ y ∈ priv C R, err (pvec R y) (pvec R x) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => err_sum C R w K hw hw0 (pvec R x)) (by positivity)
    _ = _ := by rw [← mul_sum, ← mul_assoc]; ring

lemma common_all (C R : Finset (W n)) :
    (∑ x ∈ priv C R, ∑ y ∈ priv C R, (common R y x:ℤ)) =
       ∑ u ∈ R, ((friends C R u).card:ℤ)^2 := by
  have he (u) : ((friends C R u).card:ℤ) = ∑ x ∈ priv C R, (edge x u:ℤ) := by
    rw [friends,card_filter,Nat.cast_sum]; rfl
  simp only [common,Nat.cast_sum,Nat.cast_mul, he, sq, sum_mul_sum]
  rw [sum_comm (s:=R)]
  apply sum_congr rfl; intro x _; rw [sum_comm (s:=R)]; simp only [mul_comm]

lemma err_privates (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ha : alpha C R.card) :
    (∑ x ∈ priv C R, ∑ y ∈ priv C R, err (pvec R y) (pvec R x)) +
      (∑ u ∈ R, ((friends C R u).card:ℤ)^2) ≤ E (priv C R) + ((priv C R).card:ℤ) := by
  rw [← common_all,← sum_add_distrib]
  have hh (x) (hx : x ∈ priv C R) :
      (∑ y ∈ priv C R, err (pvec R y) (pvec R x)) +
      (∑ y ∈ priv C R, (common R y x:ℤ)) ≤ deg (priv C R) x + (1:ℤ) := by
    have le (y) (hy : y ∈ priv C R) : err (pvec R y) (pvec R x) + (common R y x:ℤ) ≤
       (edge x y:ℤ) + if y = x then 1 else 0 := by
      have := priv_fourier hc hr hi ha hy hx
      rw [err_sign,symm_edge y] at this; split_ifs at * <;> omega
    have := sum_le_sum le
    rw [sum_add_distrib,sum_add_distrib,← Nat.cast_sum] at this
    simpa [hx,deg] using this
  simpa [E,sum_add_distrib] using sum_le_sum hh

lemma weighted_square (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ha : alpha C R.card) (hval : valid_amp n R.card) {a : ℕ} (hsh : sharp_ok p n R.card a)
    (w : ℕ → ℤ) (K : ℤ) (hk : 0 ≤ K) (hw : ∀ k, w k * k ≤ K) (hw0 : ∀ k, 0 ≤ w k) :
    let T := pairs C R
    let W := pwgt C R w
    ((∑ i ∈ T, W i)^2 + 8*K^2*∑ u ∈ R, ((friends C R u).card:ℤ)^2) ≤
      2 * a * (∑ i ∈ T, W i ^ 2) + 8*K^2 * (E (priv C R) + ((priv C R).card:ℤ)) := by
  intro T W
  have he : (∑ i ∈ T, W i * fw T pv W (pv i)) =
      (∑ i ∈ T, W i)^2 - 2*∑ i ∈ T, W i * ∑ j ∈ T, W j * err (pv j) (pv i) := by
    simp only [fw,err_sign,sq,sum_mul,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  have hu := pv_sharp hc hr hi ha w hval hsh
  change (∑ i ∈ T, W i * fw T pv W (pv i)) ≤ 2 * a * (∑ i ∈ T, W i ^ 2) at hu
  rw [he] at hu
  have h := err_double C R w K hk hw hw0
  change (∑ i ∈ T, W i * ∑ j ∈ T, W j * err (pv j) (pv i)) ≤ _ at h
  have h' := mul_le_mul_of_nonneg_left (err_privates hc hr hi ha) (sq_nonneg K)
  linarith only [hu,h,h']

lemma pair_sum (C R : Finset (W n)) (w : ℕ → ℤ) (f : ℤ → ℤ) :
    (∑ i ∈ pairs C R, f (pwgt C R w i)) = ∑ u ∈ R,
      (friends C R u).card*((friends C R u).card+1:ℤ)*f (w (friends C R u).card) := by
  rw [pairs,sum_sigma]; apply sum_congr rfl; intro u hu
  simp only [pwgt,sum_const,nsmul_eq_mul,offDiag_card,gang,card_insert_of_notMem (no_friend hu)]
  rw [show ((friends C R u).card+1)*((friends C R u).card+1)-((friends C R u).card+1) =
     (friends C R u).card*((friends C R u).card+1) by rw [add_mul,one_mul,Nat.add_sub_cancel]]
  push_cast; rfl

lemma friends_card (C R : Finset (W n)) :
    (∑ u ∈ R, ((friends C R u).card:ℤ)) = (priv C R).card := by
  simpa using sum_friends C R (fun _ => 1)

lemma tangent (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ha : alpha C R.card) (hval : valid_amp n R.card) {a : ℕ} (hsh : sharp_ok p n R.card a)
    (w : ℕ → ℤ) (K q d e : ℤ) (hk : 0 ≤ K) (hw : ∀ k, w k * k ≤ K) (hw0 : ∀ k, 0 ≤ w k)
    (hm : ∀ k : ℕ, d*k - e ≤ (k:ℤ)*(k+1)*(2*q*w k - 2*a*w k^2) +
       8*K^2*((k:ℤ)^2-k)) :
    d*(priv C R).card ≤ 8*K^2 * E (priv C R) + e*R.card + q^2 := by
  have h := sum_le_sum (s:=R) fun u _ => hm (friends C R u).card
  simp only [mul_sub,mul_left_comm _ (2*q),
      mul_left_comm _ (2*(a:ℤ)),sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,friends_card] at h
  have hs := weighted_square hc hr hi ha hval hsh w K hk hw hw0
  dsimp only at hs
  have hh := sq_nonneg ((∑ i ∈ pairs C R, pwgt C R w i)-q)
  rw [pair_sum C R w (fun x => x), pair_sum C R w (fun x => x^2)] at hs
  rw [pair_sum C R w (fun x => x)] at hh
  linarith only [h,hs,hh]

end Singletons

open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)}

/- Integer-scaled dual certificates. All weights scaled by K=960. -/
def aw (a q k : ℕ) : ℤ := if k < 49 then ↑(min (960/k) (q/(2*a))) else 0

def scal : ℤ := 7372800

def aok (a q d e : ℕ) :=
  2*scal ≤ (d:ℤ) ∧ (d:ℤ) ≤ 48*scal ∧
  ∀ k : Fin 49, let i : ℤ := k.val
                let w := aw a q k.val
                w*i ≤ 960 ∧ (d:ℤ)*i - e ≤ i*(i+1)*(2*q*w - 2*a*w^2) + scal*(i^2-i)
instance (a q d e) : Decidable (aok a q d e) := by unfold aok;infer_instance

lemma tang_cert (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ha : alpha C R.card) (hval : valid_amp n R.card) {a : ℕ} (hsh : sharp_ok p n R.card a) {q d e : ℕ}
    (ho : aok (a) q d e) :
    (d:ℤ)*(priv C R).card ≤ scal * E (priv C R) + e*(R.card:ℤ) + (q:ℤ)^2 := by
  apply tangent hc hr hi ha hval hsh (aw _ _) 960 _ _ _ (by decide)
  · intro k
    by_cases h : k < 49
    · exact (ho.2.2 ⟨k,h⟩).1
    simp [aw,h]
  · intro k; unfold aw; split <;> positivity
  · intro k
    by_cases h : k < 49
    · exact (ho.2.2 ⟨k,h⟩).2
    have hh := mul_le_mul_of_nonneg_right ho.2.1 (show 0 ≤ (k:ℤ) by simp)
    simp only [aw,h,ite_false,mul_zero]
    unfold scal at hh
    have hk : (49:ℤ) ≤ k := by omega
    nlinarith only [hh, mul_le_mul_of_nonneg_right hk (show (0:ℤ) ≤ k by omega),Nat.cast_nonneg (α:=ℤ) e]

def tW (a W G M r q d e k : ℕ) :=
  let P : ℤ := ↑((4*W+4+G-M)/2-1)
  scal*((M:ℤ)-1) + e*(r:ℤ) + (q:ℤ)^2 < scal*(4*W-2*P+2*k*(W-P)-k*(k+1)*(r:ℤ))+d*P ∧ (2+2*(k:ℤ))*scal ≤ d ∧ aok a q d e
instance (a W G M r q d e k) : Decidable (tW a W G M r q d e k) := by unfold tW;infer_instance

lemma apply_tw (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ha : alpha C R.card) (hval : valid_amp n R.card) {a : ℕ} (hsh : sharp_ok p n R.card a) {q d e k U G M : ℕ}
    (hW : U ≤ (C \ R).card) (h1 : 4*U+E (C \ R) ≤ E C + 2*(priv C R).card) (h2 : G ≤ E (C \ R))
    (h : tW (a) U G M R.card q d e k) : M ≤ E C := by
  by_contra! bad
  obtain ⟨hw,hd,ho⟩ := h
  have ht := tang_cert hc hr hi ha hval hsh ho
  have sub : priv C R ⊆ C \ R := filter_subset _ _
  let B := (C \ R) \ priv C R
  have sub' : B ⊆ C := Subset.trans sdiff_subset sdiff_subset
  have cap : alpha B R.card := fun D hD => ha D (Subset.trans hD sub')
  have ht' := turan cap (fun x hx => diag hc (sub' hx)) k
  have he : E (priv C R) + E B ≤ E (C \ R) := by
    unfold E
    conv => rhs; rw [← sum_sdiff sub,add_comm]
    exact Nat.add_le_add (sum_le_sum fun _ _ => sum_le_sum_of_subset sub)
      (sum_le_sum fun _ _ => sum_le_sum_of_subset sdiff_subset)
  have hz : (((4*U+4+G-M)/2-1:ℕ):ℤ) ≤ (priv C R).card := by omega
  have hr' : U ≤ B.card + (priv C R).card := by
    rw [show B.card + _ = (C \ R).card from card_sdiff_add_card_eq_card sub]
    exact hW
  have hy := Nat.mul_le_mul_left (2*k) hr'
  rw [mul_add] at hy
  have hz' := hy.trans (Nat.add_le_add_right ht' (2*k*(priv C R).card))
  have hy' : (2:ℤ)*k*U ≤ k*((k:ℤ)+1)*R.card + E B + 2*k*(priv C R).card := by exact_mod_cast hz'
  have hi' : (E (priv C R):ℤ) + E B + 4*U ≤ (M:ℤ)-1+2*(priv C R).card := by omega
  have he' := mul_le_mul_of_nonneg_right (sub_nonneg.mpr hd) (sub_nonneg.mpr hz)
  unfold scal at *
  linarith only [hw,ht,hi',hy',he']
end Singletons

open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)}

def tD (p n r W G M k h : ℕ) :=
  let t := ampl n r + 8*k
  let c := if p = 0 then min (2^n / 2^r / 2) (gcap n r) else 2^n / 2^r / 2
  let S := (4*W+4+G-M)/2
  0 < k ∧ ((h ≤ S ∧ t ≤ 2*h) ∨ (pcap n r + 1 ≤ h ∧ 2*h ≤ t) ∨ 2*h = t) ∧
    2*k*(M+(k+1)*c)+h*t+2*G < 2*k*(6*W+1)+2*k*G+8*k+h*h
instance (p n r W G M k h) : Decidable (tD p n r W G M k h) := by unfold tD;dsimp;infer_instance

lemma qmin {S s h t P : ℕ} (hs : S ≤ s) (hp : s ≤ P)
    (hh : (h ≤ S ∧ t ≤ 2*h) ∨ (P ≤ h ∧ 2*h ≤ t) ∨ 2*h = t) :
    s*t + h*h ≤ h*t + s*s := by
  rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩|h1
  · nlinarith [Nat.mul_le_mul (show h ≤ s by omega) h2, Nat.mul_le_mul_right s h2,
      Nat.mul_le_mul_right (s-h) h2, Nat.sub_mul s h t, Nat.sub_mul s h (2*h), sq_nonneg ((s:ℤ)-h)]
  · have e := Nat.mul_le_mul_right (h-s) h2
    rw [Nat.mul_sub,Nat.mul_sub] at e
    nlinarith [Nat.mul_le_mul_left t (show s ≤ h by omega)]
  · subst t; nlinarith [sq_nonneg ((s:ℤ)-h)]

lemma apply_td (hc : IsCode n (10+4*p) (7+2*p) C) (hr : R ⊆ C) (hi : indep R)
    (ha : alpha C R.card) (hval : valid_amp n R.card) {U G M k h : ℕ}
    (h1 : 4*U+E (C \ R) ≤ E C + 2*(priv C R).card) (h2 : G ≤ E (C \ R))
    (h3 : 6*U+E (C \ R) ≤ E C + 4*(priv C R).card + 2*(doubles C R).card)
    (hp : (priv C R).card ≤ pcap n R.card) (H : tD p n R.card U G M k h) : M ≤ E C := by
  by_contra! bad
  obtain ⟨hk,hh,ht⟩ := H
  have hs : (4*U+4+G-M)/2 ≤ (priv C R).card+1 := by omega
  have hq := qmin hs (Nat.add_le_add_right hp 1) hh
  have hd := private_inside hc hr hi ha hval
  dsimp only at hd
  have he := edges_parts (C:=C) (R:=R)
  have sub : doubles C R ⊆ C := Subset.trans (filter_subset _ _) sdiff_subset
  have hc' : alpha (doubles C R) (if p = 0 then min (2^n / 2^R.card / 2) (gcap n R.card) else 2^n / 2^R.card / 2) := by
    split
    · next h => subst p; exact fun D hd hi' => le_min (double_cap2 hc hr hi D hd hi') (gauss_double hc hr hi D hd hi')
    exact double_cap2 hc hr hi
  have hu := turan hc'  (fun _ hy => diag hc (sub hy)) k
  have hi' : 6*U+E (C \ R)+1 ≤ M + 4*(priv C R).card + 2*(doubles C R).card := by omega
  have hm := Nat.mul_le_mul_left (2*k) hi'
  have hg : 2*k*G+2*E (C \ R) ≤ 2*k*E (C \ R)+2*G := by
    have hl := Nat.mul_le_mul_left k (Nat.sub_add_cancel h2).le
    nlinarith [Nat.mul_le_mul_left k h2,Nat.mul_le_mul_right (E (C \ R)-G) hk, Nat.mul_sub k (E (C \ R)) G]
  linarith only [hm,ht,hg,hu,hd,he,hq]
end Singletons

open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)}
lemma erase_edge {x : W n} (hx : x ∈ C) (hd : edge x x = 0) :
    E (C.erase x) + 2*deg C x = E C := by
  have he := sum_erase_add C (deg C) hx
  have h : E (C.erase x) + deg C x = ∑ y ∈ C.erase x, deg C y := by
    have hh : deg C x = ∑ y ∈ C.erase x, edge y x := by
      simp only [edge,inter_comm _ x] at *
      have h0 := sum_erase_add C (edge x) hx
      rw [show edge x x = 0 from hd,add_zero] at h0
      exact h0.symm
    rw [hh]; unfold E deg
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => sum_erase_add C (edge y) hx
  unfold E at *; omega

lemma drop_bound {f : ℕ → ℕ} (hf : Valid p n f) (hc : IsCode n (10+4*p) (7+2*p) C)
    (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card) (hv : valid_amp n R.card)
    (d B U : ℕ) (hb : 3 ≤ B) (hW : U ≤ (C \ R).card) (hp : B + d + ampl n R.card ≤ (priv C R).card + 3) :
    f (U-d) + d*B + d.choose 2 ≤ E (C \ R) := by
  induction d generalizing C U with
  | zero =>
    simp only [Nat.sub_zero,zero_mul,add_zero,Nat.choose_zero_succ]
    exact hf _ ⟨fun x hx => hc.1 x (mem_sdiff.mp hx).1,
      fun x hx y hy => hc.2 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1⟩ _ hW
  | succ d ih =>
    have ht : ∃ x ∈ priv C R, B+d ≤ 2*deg (priv C R) x := by
      by_contra! bad
      have h := sum_le_sum (s:=priv C R) fun x hx => Nat.le_sub_one_of_lt (bad x hx)
      rw [← mul_sum,sum_const,smul_eq_mul] at h
      change 2*E (priv C R) ≤ _ at h
      have hm := private_inside hc hr hi ha hv
      dsimp only at hm
      have hh := Nat.mul_le_mul_left (priv C R).card (show (B+d-1)+ampl n R.card ≤ (priv C R).card+1 by omega)
      nlinarith
    obtain ⟨x,hx,ht⟩ := ht
    have hx' : x ∈ C \ R := (mem_filter.mp hx).1
    have hn := (mem_sdiff.mp hx').2
    have sub := erase_subset x C
    have hr' : R ⊆ C.erase x := fun y hy => mem_erase.mpr ⟨fun e => hn (e ▸ hy),hr hy⟩
    have he : C.erase x \ R = (C \ R).erase x := by ext; simp; tauto
    have hq : priv (C.erase x) R = (priv C R).erase x := by
      unfold priv; rw [he]; ext; simp; tauto
    have ih0 := ih ⟨fun z hz => hc.1 z (sub hz), fun z hz y hy => hc.2 z (sub hz) y (sub hy)⟩ hr'
      (fun S h i => ha S (Subset.trans h sub) i) (U-1)
      (by rw [he,card_erase_of_mem hx'];omega) (by rw [hq,card_erase_of_mem hx];omega)
    rw [he, Nat.sub_sub, add_comm 1] at ih0
    have le : deg (priv C R) x ≤ deg (C \ R) x := sum_le_sum_of_subset (filter_subset _ _)
    have eq := erase_edge hx' (diag hc (mem_sdiff.mp hx').1)
    rw [Nat.succ_mul,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl]; omega
end Singletons
open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)}

def tDel (a U G M : ℕ) (f : ℕ → ℕ) :=
  let v := (4*U+4+G-M)/2-1
  3+a ≤ v ∧ M+3*a ≤ 4*U+f (U-3)+v+3
instance (a U G M f) : Decidable (tDel a U G M f) := by unfold tDel;dsimp;infer_instance

lemma apply_del {f : ℕ → ℕ} (hf : Valid p n f) (hc : IsCode n (10+4*p) (7+2*p) C)
    (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card) (hv : valid_amp n R.card)
    {U G M : ℕ} (hW : U ≤ (C \ R).card) (h1 : 4*U+E (C \ R) ≤ E C + 2*(priv C R).card)
    (h2 : G ≤ E (C \ R)) (H : tDel (ampl n R.card) U G M f) : M ≤ E C := by
  by_contra! bad
  unfold tDel at H
  dsimp only at H
  have hh := drop_bound hf hc hr hi ha hv 3 ((priv C R).card-ampl n R.card) U (by omega) hW (by omega)
  rw [show Nat.choose 3 2 = 3 by decide] at hh
  omega
end Singletons
#print axioms Singletons.apply_del

open CWBounds Finset
namespace Singletons
variable {n p : ℕ} {C R : Finset (W n)}

structure Cert where
  k : ℕ := 0
  h : ℕ := 0
  q : ℕ := 0
  d : ℕ := 0
  e : ℕ := 0

def testX (p n L M r : ℕ) (f : ℕ → ℕ) (c : Cert) :=
  let W := L-r
  let G := max (Gtur W r) (f W)
  testE n L M r f ∨ valid_amp n r ∧
    (tD p n r W G M c.k c.h ∨ (tW (ampl n r) W G M r c.q c.d c.e c.h ∨ sharp_ok p n r (ampl n r/2) ∧ tW (ampl n r/2) W G M r c.q c.d c.e c.h) ∨ tDel (ampl n r) W G M f ∨ tGauss p n r W G M)
instance (p n L M r) (f) (c) : Decidable (testX p n L M r f c) := by unfold testX;dsimp;infer_instance

lemma stageX {f : ℕ → ℕ} (hf : Valid p n f) (L M : ℕ) (hl : 0 < L)
    (c : ℕ → Cert) (test : ∀ r : Fin (n+1), testX p n L M r.val f (c r.val))
    (hc : IsCode n (10+4*p) (7+2*p) C) (hs : L ≤ C.card) : M ≤ E C := by
  obtain ⟨R,hr,hi,ha⟩ := maximal_ind C
  have hd : ∀ y ∈ C \ R, 1 ≤ deg R y := fun _ hy => dominated hc hr hi ha hy
  have hc' : IsCode n (10+4*p) (7+2*p) (C \ R) :=
    ⟨fun y hy => hc.1 y (mem_sdiff.mp hy).1,
     fun y hy z hz => hc.2 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1⟩
  have he := card_sdiff_add_card_eq_card hr
  let W := L-R.card
  let G := max (Gtur W R.card) (f W)
  have hW : W ≤ (C \ R).card := by unfold W; omega
  have hG : G ≤ E (C \ R) := by
    refine max_le ?_ (hf _ hc' W hW)
    have ha' : alpha (C \ R) R.card := fun _ hs' => ha _ (Subset.trans hs' sdiff_subset)
    have ht := turan ha' (fun y hy => diag hc' hy) (W/R.card)
    exact Nat.sub_le_iff_le_add.mpr ((Nat.mul_le_mul_left _ hW).trans (by rwa [add_comm]))
  have ht : (C \ R).card * 2 ≤ inc (C \ R) R + (priv C R).card := by
    have HH (y) (hy : y ∈ C \ R) : 2 ≤ deg R y + if deg R y = 1 then 1 else 0 := by
      have := hd y hy
      split <;> omega
    have ht := sum_le_sum HH
    rw [sum_const,smul_eq_mul,sum_add_distrib, sum_boole] at ht
    exact ht
  have hm : (C \ R).card ≤ inc (C \ R) R := by simpa [inc] using sum_le_sum hd
  have edge_lb : E (C \ R) + 2 * inc (C \ R) R ≤ E C := by
    have ha1 : inc (C \ R) C + inc R C = E C := inc_sdiff C hr
    have hb : E (C \ R) + inc R (C \ R) = inc C (C \ R) := inc_sdiff (C \ R) hr
    have hf : inc R (C \ R) ≤ inc R C := sum_le_sum fun _ _ => sum_le_sum_of_subset sdiff_subset
    rw [inc_comm (C \ R) C] at ha1
    rw [inc_comm (C \ R) R]
    omega
  let S := (4*W+4+G-M)/2
  have H := test ⟨_, Nat.lt_succ_of_le (rank hc R hr hi)⟩
  have hp : (priv C R).card ≤ pcap n R.card := by
    have hp' := private_cap hc hr hi
    apply Nat.le_sub_of_add_le
    apply (Nat.le_div_iff_mul_le (by split <;> decide)).2
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    split
    · simpa using hp'.1
    · next h1 => rw [mul_comm _ 2]; exact hp'.2 h1
  rcases H with H|⟨hv,hx⟩
  case inr =>
    have h1 : 4*W+E (C \ R) ≤ E C + 2*(priv C R).card := by omega
    have h3 : 6*W+E (C \ R) ≤ E C + 4*(priv C R).card + 2*(doubles C R).card := by
        have HH (y) (hy : y ∈ C \ R) :
            3 ≤ deg R y + 2*(if deg R y = 1 then 1 else 0) + (if deg R y = 2 then 1 else 0) := by
          have := hd y hy
          split_ifs <;> omega
        have ht := sum_le_sum HH
        rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole] at ht
        change _ ≤ inc (C \ R) R + 2*(priv C R).card + (doubles C R).card at ht
        omega
    rcases hx with ht1|hw|hlast|hg
    · exact apply_td hc hr hi ha hv h1 hG h3 hp ht1
    · rcases hw with hw|⟨hsh,hw⟩
      · exact apply_tw hc hr hi ha hv (Or.inl rfl) hW h1 hG hw
      exact apply_tw hc hr hi ha hv hsh hW h1 hG hw
    · exact apply_del hf hc hr hi ha hv hW h1 hG hlast
    exact apply_gauss hc hr hi h1 hG h3 hp hg
  change R.card = 0 ∨ (M ≤ 2*W+G ∨ M + 2*pcap n R.card ≤ 4*W+G ∨ n = R.card ∧ M ≤ 6*W+G ∨
    M + 4*pcap n R.card + 2*(2^n / 2^R.card) ≤ 6*W ∨
    valid_amp n R.card ∧ ampl n R.card+4 ≤ 2*S ∧
      2*M+(ampl n R.card+4)*S ≤ 8*W+5+S*S+4*(S-(R.card+1))) at H
  rcases H with h | h | h | ⟨heq,h⟩ | h | ⟨hv,ha',hh⟩
  · have hh : inc (C \ R) R = 0 := by simp [inc,deg,card_eq_zero.mp h]
    omega
  · omega
  · omega
  · have hy := sum_le_sum (s:=C \ R) (fun y hy => dense hc hr hi heq.symm hy)
    rw [sum_const,smul_eq_mul] at hy
    change _ ≤ inc (C \ R) R at hy
    omega
  · have HH (y) (hy : y ∈ C \ R) :
        3 ≤ deg R y + 2*(if deg R y = 1 then 1 else 0) + (if deg R y = 2 then 1 else 0) := by
      have := hd y hy
      split_ifs <;> omega
    have ht := sum_le_sum HH
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole] at ht
    change _ ≤ inc (C \ R) R + 2*(priv C R).card + (doubles C R).card at ht
    have sub : doubles C R ⊆ C \ R := filter_subset _ _
    have hu := turan (double_cap2 hc hr hi) (fun y hy => diag hc' (sub hy)) 1
    have le : E (doubles C R) ≤ E (C \ R) := by
      refine le_trans ?_ (sum_le_sum_of_subset (f:=deg (C \ R)) sub)
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset sub
    omega
  · by_contra! bad
    have hS : S ≤ (priv C R).card+1 := by unfold S; omega
    have hq := quad _ _ _ ha' hS
    rw [mul_add,mul_comm S (ampl n R.card+4)] at hq
    have hp := private_inside hc hr hi ha hv
    have he := edges_parts (C:=C) (R:=R)
    dsimp only at hp
    omega

theorem nextX {f : ℕ → ℕ} (hf : Valid p n f) (L M : ℕ) (hl : 0 < L)
    (c : ℕ → Cert) (test : ∀ r : Fin (n+1), testX p n L M r.val f (c r.val)) : Valid p n (Gadd f L (2*((M+1)/2))) := by
  intro C hc W hW
  unfold Gadd
  split
  · next h =>
      have h1 := stageX hf L M hl c test hc (h.trans hW)
      have h2 := even_edges C (fun _ h => diag hc h)
      omega
  exact hf C hc W hW

theorem extended {f : ℕ → ℕ} (hf : Valid p n f) (B T M : ℕ)
    (c : ℕ → Cert) (test : ∀ r : Fin (n+1), testX p n (B+1) T r.val f (c r.val))
    (hmax : rhs p n (M+1) < lhs p n (M+1)) (maj : Majorant p n (B+1) T M) :
    CWBounds.UpperBound n (10+4*p) (7+2*p) B := by
  intro C hc
  by_contra! bad
  have lower := stageX hf (B+1) T (by omega) c test hc bad
  have hev := even_edges C (fun _ h => diag hc h)
  have he : 2*((T+1)/2) ≤ E C := by omega
  have hw (d : ℕ) := Nat.mul_le_mul_left d (Nat.mul_le_mul_left (7+2*p) bad)
  rcases maj with ⟨d,e,lin,lt⟩|⟨u,eq,H⟩
  · have upper := envelope hc M 1 0 d e hmax lin
    have hl : E C + d*((7+2*p)*C.card) ≤ n*e := by
      simpa [budget,cost,E] using upper
    exact (lt_irrefl _ (lt_of_le_of_lt ((Nat.add_le_add he (hw d)).trans hl) lt))
  have countfull : (full C M).card ≤ n := by simpa using card_le_univ (full C M)
  obtain ⟨t,z,d,e,c,ht,hd,lin,lt⟩ := H ⟨_,Nat.lt_succ_of_le countfull⟩
  have upper := bound_full hc M u t z d e c eq hmax ht lin hd
  exact lt_irrefl _ (lt_of_le_of_lt ((Nat.add_le_add (Nat.mul_le_mul_left z he) (hw d)).trans upper) lt)

end Singletons
#print axioms Singletons.extended

namespace Singletons
variable {p n : ℕ}
theorem nextStage {f : ℕ → ℕ} (hf : Valid p n f) (L M : ℕ) (hl : 0 < L)
    (test : ∀ r : Fin (n+1), testE n L M r.val f) : Valid p n (Gadd f L M) := by
  intro C hc W hW
  unfold Gadd
  split
  · next h => exact stageX hf L M hl (fun _ => {}) (fun r => Or.inl (test r)) hc (h.trans hW)
  exact hf C hc W hW

/-- Odd-weight odd-overlap bound. `f` may start at zero or be prepared
by any number of applications of `nextStage`. -/
theorem odd_overlap {f : ℕ → ℕ} (hf : Valid p n f) (B T M : ℕ)
    (test : ∀ r : Fin (n+1), testE n (B+1) T r.val f)
    (hmax : rhs p n (M+1) < lhs p n (M+1)) (maj : Majorant p n (B+1) T M) :
    CWBounds.UpperBound n (10+4*p) (7+2*p) B := by
  exact extended hf B T M (fun _ => {}) (fun r => Or.inl (test r)) hmax maj
end Singletons
#print axioms Singletons.odd_overlap

open CWBounds Finset
namespace Singletons
variable {p n : ℕ} {C : Finset (W n)}

def shiftedTest (p n m h t d e a z : ℕ) : Bool :=
  let b := (6+2*p)*m
  let y := b+(h-t)
  let q := y/(n-1)
  let q0 := b/(n-1)
  let u := m*m+(5+2*p)*m
  decide (a*(u+2*t*b+(n-1)*(t*t)+(n-1)*(q*(q+1)))+z*(u+(n-1)*(q0*(q0+1)))+d*m+8192 ≤ a*((2*q+1)*y)+z*((2*q0+1)*b)+e)

def transfer (C : Finset (W n)) (t : Fin n → ℕ) (i j : Fin n) :=
  2*t j*col (link C i) j + t j*t j

lemma shifted_local (hc : IsCode n (10+4*p) (7+2*p) C) (t : Fin n → ℕ) (i : Fin n) (d e a z : ℕ)
    (ht : shiftedTest p n (link C i).card (∑ j, t j) (t i) d e a z = true) :
    (a+z)*E (link C i) + d*(link C i).card + 8192 + a*(∑ j ∈ univ.erase i, transfer C t j i) ≤
      e + a*(∑ j ∈ univ.erase i, transfer C t i j) := by
  let F := link C i
  let b := (6+2*p)*F.card
  let y := b+((∑ j, t j)-t i)
  let q := y/(n-1)
  have ht' := of_decide_eq_true ht
  have h1 := rest_sum hc (i:=i) (Subset.refl F)
  have h2 := second_moment hc (i:=i) (Subset.refl F)
  have hval : (∑ j ∈ univ.erase i, t j) = (∑ j, t j)-t i := by
    exact Nat.eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))
  have hsq (j) : (col F j+t j)*(col F j+t j) = col F j*col F j + transfer C t i j := by
    unfold transfer F; ring
  have h := sum_le_sum (s:=univ.erase i) fun j _ => convex q (col F j+t j)
  simp_rw [hsq] at h
  rw [← mul_sum,sum_add_distrib,h1,hval,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at h
  have hca : (univ.erase i).card = n-1 := by simp
  rw [hca] at h
  have he : (∑ j ∈ univ.erase i, transfer C t j i) = 2*t i*b+(n-1)*(t i*t i) := by
    unfold transfer
    simp_rw [symm_col _ i]
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hca,h1]
  rw [he]
  have hs : E F + (2*q+1)*y + (2*t i*b+(n-1)*(t i*t i)) ≤
      F.card*F.card+(5+2*p)*F.card+2*t i*b+(n-1)*(t i*t i)+(n-1)*(q*(q+1)) +
      ∑ j ∈ univ.erase i, transfer C t i j := by
    unfold y b; omega
  let q0 := b/(n-1)
  have hp := count hc (i:=i) (Subset.refl F) q0
  have ha := Nat.mul_le_mul_left a hs
  have hz := Nat.mul_le_mul_left z hp
  unfold q q0 y b F at *
  simp only [Nat.left_distrib] at ha hz ht' ⊢
  rw [Nat.right_distrib]
  omega

lemma shifted_global (hc : IsCode n (10+4*p) (7+2*p) C) (t e : Fin n → ℕ) (d a z : ℕ)
    (ht : ∀ i, shiftedTest p n (link C i).card (∑ j, t j) (t i) d (e i) a z = true) :
    (a+z)*E C + d*((7+2*p)*C.card) + n*8192 ≤ ∑ i, e i := by
  have h := sum_le_sum (s:=univ) fun i _ => shifted_local hc t i d (e i) a z (ht i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,weights hc,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
  have he : (∑ i, ∑ j ∈ univ.erase i, transfer C t j i) = ∑ i, ∑ j ∈ univ.erase i, transfer C t i j := by
    have h1 (i : Fin n) : univ.erase i = univ.filter (fun j => j ≠ i) := by ext; simp
    simp_rw [h1,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => if_congr ne_comm rfl rfl
  have split : E C ≤ ∑ i, E (link C i) := by
    simpa [budget,cost,E] using split_cost C 1 0
  rw [he] at h
  have hh := Nat.mul_le_mul_left (a+z) split
  omega

def shiftFlag (cut m : ℕ) := if m < cut then 1 else 0

structure Rate where
  d : ℕ
  lo : ℕ
  hi : ℕ
  a : ℕ
  z : ℕ

def Rate.e (R : Rate) (cut m : ℕ) := (shiftFlag cut m)*R.lo + (1-shiftFlag cut m)*R.hi

theorem shifted {f : ℕ → ℕ} (hf : Valid p n f) (B T M cut : ℕ)
    (c : ℕ → Cert) (test : ∀ r : Fin (n+1), testX p n (B+1) T r.val f (c r.val))
    (hmax : rhs p n (M+1) < lhs p n (M+1))
    (w : ℕ → Rate)
    (hw : ∀ h : Fin (n+1), let R := w h.val
           h.val*R.lo + (n-h.val)*R.hi < (R.a+R.z)*(2*((T+1)/2)) + R.d*((7+2*p)*(B+1)) + n*8192 ∧
           ∀ m : Fin (M+1), shiftedTest p n m.val h.val (shiftFlag cut m.val) R.d (R.e cut m.val) R.a R.z = true) :
    CWBounds.UpperBound n (10+4*p) (7+2*p) B := by
  intro C hc
  by_contra! bad
  have lower := stageX hf (B+1) T (by omega) c test hc bad
  have hev := even_edges C (fun _ h => diag hc h)
  have he : 2*((T+1)/2) ≤ E C := by omega
  have hM (j : Fin n) : (link C j).card < M+1 := by
    by_contra! bad'
    obtain ⟨F,hf,hs⟩ := exists_subset_card_eq bad'
    have h : E F + lhs p n F.card ≤ rhs p n F.card := count hc hf (((6+2*p)*F.card)/(n-1))
    rw [hs] at h
    omega
  let t (i : Fin n) := shiftFlag cut (link C i).card
  let h := ∑ i, t i
  have heq : (∑ i, (1 - t i)) + h = n := by
    unfold h
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, 1 := sum_congr rfl fun i _ => by unfold t shiftFlag; split <;> simp
      _ = _ := by simp
  obtain ⟨lt,hl⟩ := hw ⟨h,by omega⟩
  let R := w h
  have up := shifted_global hc t (fun i => R.e cut (link C i).card) R.d R.a R.z (fun i => hl ⟨_,hM i⟩)
  simp only [Rate.e,sum_add_distrib,← sum_mul] at up
  have hv : (∑ i, (1 - t i)) = n-h := Nat.eq_sub_of_add_eq heq
  have bound := Nat.mul_le_mul_left R.d (Nat.mul_le_mul_left (7+2*p) bad)
  change _ ≤ h*R.lo + (∑ i, (1-t i))*R.hi at up
  rw [hv] at up
  exact lt_irrefl _ (lt_of_le_of_lt ((Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left (R.a+R.z) he) bound) (n*8192)).trans up) lt)
end Singletons
#print axioms Singletons.shifted

open Singletons

set_option maxHeartbeats 2000000 in
theorem application25 : CWBounds.UpperBound 25 10 7 31 := by
  have prev := start 0 25
  apply odd_overlap prev 31 9 9 (by decide) (by decide)
  exact Or.inl ⟨8,72,by decide,by decide⟩
#print axioms application25

set_option maxHeartbeats 2000000 in
theorem application27 : CWBounds.UpperBound 27 10 7 43 := by
  have prev := start 0 27
  apply odd_overlap prev 43 73 13 (by decide) (by decide)
  refine Or.inr ⟨3,by decide,?_⟩
  intro h
  by_cases a10 : 10 ≤ h.val
  · refine ⟨10,1,1,13,0,by omega,by decide,by decide,?_⟩
    norm_num
  by_cases a9 : 9 ≤ h.val
  · refine ⟨9,1,2,24,2,by omega,by decide,by decide,?_⟩
    norm_num; omega
  by_cases a4 : 4 ≤ h.val
  · refine ⟨4,1,3,36,3,by omega,by decide,by decide,?_⟩
    norm_num; omega
  by_cases a3 : 3 ≤ h.val
  · refine ⟨3,3,10,120,10,by omega,by decide,by decide,?_⟩
    norm_num; omega
  refine ⟨0,1,4,48,4,by omega,by decide,by decide,?_⟩
  norm_num; omega
#print axioms application27

set_option maxHeartbeats 2000000 in
theorem application28 : CWBounds.UpperBound 28 10 7 53 := by
  have prev := start 0 28
  apply odd_overlap prev 53 113 14 (by decide) (by decide)
  exact Or.inl ⟨4,58,by decide,by decide⟩
#print axioms application28

set_option maxHeartbeats 2000000 in
theorem application29 : CWBounds.UpperBound 29 10 7 62 := by
  have prev := start 0 29
  have prev := nextStage prev 35 28 (by decide) (by decide)
  apply odd_overlap prev 62 162 16 (by decide) (by decide)
  exact Or.inl ⟨7,112,by decide,by decide⟩
#print axioms application29


private def cert30_51 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,7680,18432000,16588800⟩ else
  if r = 20 then ⟨0,0,32640,80985600,47692800⟩ else
  {}

private def cert30_75 (r : ℕ) : Cert :=
  if r = 17 then ⟨0,0,1920,44467200,88819200⟩ else
  if r = 18 then ⟨0,0,32640,79430400,94176000⟩ else
  if r = 20 then ⟨0,0,40320,107712000,56908800⟩ else
  if r = 25 then ⟨2,10,0,0,0⟩ else
  if r = 26 then ⟨1,6,0,0,0⟩ else
  if r = 27 then ⟨1,4,0,0,0⟩ else
  {}

private def rates30 (h : ℕ) : Rate :=
  if h ≤ 4 then ⟨1,8226,8217,0,1⟩ else
  if h ≤ 5 then ⟨6,8517,8283,1,2⟩ else
  if h ≤ 6 then ⟨6,8510,8276,1,2⟩ else
  if h ≤ 7 then ⟨10,8581,8347,1,3⟩ else
  if h ≤ 8 then ⟨12,8604,8376,1,3⟩ else
  if h ≤ 9 then ⟨12,8597,8367,1,3⟩ else
  if h ≤ 10 then ⟨12,8566,8346,1,1⟩ else
  if h ≤ 11 then ⟨11,8531,8313,1,0⟩ else
  if h ≤ 12 then ⟨11,8524,8304,1,0⟩ else
  if h ≤ 13 then ⟨11,8517,8296,1,0⟩ else
  if h ≤ 14 then ⟨12,8526,8306,1,0⟩ else
  if h ≤ 15 then ⟨12,8519,8297,1,0⟩ else
  if h ≤ 16 then ⟨12,8512,8288,1,0⟩ else
  if h ≤ 17 then ⟨12,8505,8279,1,0⟩ else
  if h ≤ 18 then ⟨12,8498,8270,1,0⟩ else
  if h ≤ 19 then ⟨23,8667,8481,1,0⟩ else
  if h ≤ 20 then ⟨23,8660,8472,1,0⟩ else
  if h ≤ 25 then ⟨23,8572,8652,0,1⟩ else
  if h ≤ 26 then ⟨23,8608,8416,1,0⟩ else
  if h ≤ 27 then ⟨23,8599,8405,1,0⟩ else
  if h ≤ 28 then ⟨23,8590,8394,1,0⟩ else
  if h ≤ 29 then ⟨23,8581,8383,1,0⟩ else
  ⟨23,8572,8652,0,1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem application30 : CWBounds.UpperBound 30 10 7 74 := by
  have prev := start 0 30
  have prev := nextX prev 50 59 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 51 93 (by decide) cert30_51 (by decide)
  have prev := nextX prev 55 105 (by decide) (fun _ => {}) (by decide)
  exact shifted prev 74 261 20 17 cert30_75 (by decide) (by decide) rates30 (by decide)

#print axioms application30


private def cert31_51 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,1920,14976000,14860800⟩ else
  {}

private def cert31_68 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,9600,33811200,48556800⟩ else
  if r = 27 then ⟨1,10,0,0,0⟩ else
  {}

private def cert31_93 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,19200,67276800,123033600⟩ else
  if r = 19 then ⟨0,0,42240,112972800,127564800⟩ else
  if r = 21 then ⟨0,0,44160,119692800,58752000⟩ else
  if r = 26 then ⟨3,14,0,0,0⟩ else
  if r = 27 then ⟨2,10,0,0,0⟩ else
  if r = 28 then ⟨2,4,0,0,0⟩ else
  if r = 29 then ⟨2,4,0,0,0⟩ else
  if r = 30 then ⟨2,1,0,0,0⟩ else
  {}

private def rates31 (h : ℕ) : Rate :=
  if h ≤ 0 then ⟨0,8222,8204,0,1⟩ else
  if h ≤ 1 then ⟨3,8272,8267,0,1⟩ else
  if h ≤ 2 then ⟨4,8553,8270,1,0⟩ else
  if h ≤ 3 then ⟨4,8544,8261,1,0⟩ else
  if h ≤ 4 then ⟨4,8535,8252,1,0⟩ else
  if h ≤ 5 then ⟨4,8526,8243,1,0⟩ else
  if h ≤ 6 then ⟨4,8517,8234,1,0⟩ else
  if h ≤ 7 then ⟨4,8508,8225,1,0⟩ else
  if h ≤ 8 then ⟨5,8519,8237,1,0⟩ else
  if h ≤ 9 then ⟨5,8510,8228,1,0⟩ else
  if h ≤ 10 then ⟨5,8501,8219,1,0⟩ else
  if h ≤ 11 then ⟨5,8492,8210,1,0⟩ else
  if h ≤ 12 then ⟨5,8483,8201,1,0⟩ else
  if h ≤ 13 then ⟨6,8494,8213,1,0⟩ else
  if h ≤ 14 then ⟨6,8485,8204,1,0⟩ else
  if h ≤ 15 then ⟨6,8476,8195,1,0⟩ else
  if h ≤ 16 then ⟨12,8587,8318,1,0⟩ else
  if h ≤ 17 then ⟨13,8598,8331,1,0⟩ else
  if h ≤ 18 then ⟨14,8609,8344,1,0⟩ else
  if h ≤ 19 then ⟨14,8600,8333,1,0⟩ else
  if h ≤ 20 then ⟨14,8591,8322,1,0⟩ else
  if h ≤ 21 then ⟨14,8582,8311,1,0⟩ else
  if h ≤ 22 then ⟨14,8573,8300,1,0⟩ else
  if h ≤ 23 then ⟨15,8584,8314,1,0⟩ else
  if h ≤ 24 then ⟨15,8575,8303,1,0⟩ else
  if h ≤ 25 then ⟨23,8726,8492,1,0⟩ else
  if h ≤ 26 then ⟨23,8717,8481,1,0⟩ else
  if h ≤ 27 then ⟨23,8708,8470,1,0⟩ else
  if h ≤ 28 then ⟨23,8699,8459,1,0⟩ else
  if h ≤ 29 then ⟨23,8690,8448,1,0⟩ else
  if h ≤ 30 then ⟨23,8681,8437,1,0⟩ else
  ⟨23,8672,8767,0,1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem application31 : CWBounds.UpperBound 31 10 7 92 := by
  have prev := start 0 31
  have prev := nextX prev 41 35 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 43 43 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 45 47 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 47 61 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 49 67 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 51 79 (by decide) cert31_51 (by decide)
  have prev := nextX prev 66 149 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 68 183 (by decide) cert31_68 (by decide)
  have prev := nextX prev 72 197 (by decide) (fun _ => {}) (by decide)
  exact shifted prev 92 409 25 21 cert31_93 (by decide) (by decide) rates31 (by decide)

#print axioms application31


private def cert32_43 (r : ℕ) : Cert :=
  if r = 22 then ⟨0,0,9600,26265600,20505600⟩ else
  {}

private def cert32_44 (r : ℕ) : Cert :=
  if r = 22 then ⟨0,0,9600,26265600,20505600⟩ else
  {}

private def cert32_48 (r : ℕ) : Cert :=
  if r = 22 then ⟨0,0,7680,22118400,18432000⟩ else
  {}

private def cert32_58 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,9600,20505600,17625600⟩ else
  if r = 21 then ⟨0,0,19200,37785600,26265600⟩ else
  if r = 22 then ⟨0,0,13440,37324800,26035200⟩ else
  {}

private def cert32_60 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,1920,29664000,44409600⟩ else
  if r = 20 then ⟨0,0,13440,26035200,20390400⟩ else
  if r = 21 then ⟨0,0,24960,53683200,34214400⟩ else
  if r = 22 then ⟨0,0,15360,44236800,29491200⟩ else
  {}

private def cert32_61 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,1920,29664000,44409600⟩ else
  if r = 20 then ⟨0,0,15360,29491200,22118400⟩ else
  if r = 21 then ⟨0,0,26880,59904000,37324800⟩ else
  if r = 22 then ⟨0,0,15360,44236800,29491200⟩ else
  if r = 26 then ⟨1,11,0,0,0⟩ else
  {}

private def cert32_63 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,11520,23040000,18892800⟩ else
  if r = 21 then ⟨0,0,21120,42624000,28684800⟩ else
  if r = 22 then ⟨0,0,13440,37324800,26035200⟩ else
  {}

private def cert32_65 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,13440,37958400,52704000⟩ else
  if r = 20 then ⟨0,0,17280,33408000,24076800⟩ else
  if r = 21 then ⟨0,0,28800,66585600,40665600⟩ else
  if r = 22 then ⟨0,0,19200,58060800,35020800⟩ else
  if r = 26 then ⟨1,10,0,0,0⟩ else
  if r = 27 then ⟨1,6,0,0,0⟩ else
  if r = 28 then ⟨1,6,0,0,0⟩ else
  {}

private def cert32_68 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,15360,40550400,55296000⟩ else
  if r = 20 then ⟨0,0,17280,33408000,24076800⟩ else
  if r = 21 then ⟨0,0,26880,59904000,37324800⟩ else
  if r = 22 then ⟨0,0,21120,64281600,36403200⟩ else
  if r = 26 then ⟨1,12,0,0,0⟩ else
  if r = 28 then ⟨1,6,0,0,0⟩ else
  {}

private def cert32_85 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,9600,49996800,97113600⟩ else
  if r = 19 then ⟨0,0,28800,68371200,83116800⟩ else
  if r = 20 then ⟨0,0,19200,64051200,78796800⟩ else
  if r = 28 then ⟨2,10,0,0,0⟩ else
  if r = 29 then ⟨1,4,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,1,0,0,0⟩ else
  {}

private def cert32_86 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,9600,49996800,97113600⟩ else
  if r = 19 then ⟨0,0,28800,68371200,83116800⟩ else
  if r = 20 then ⟨0,0,21120,71232000,85900800⟩ else
  if r = 22 then ⟨0,1,21120,64281600,36403200⟩ else
  if r = 29 then ⟨2,4,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,1,0,0,0⟩ else
  {}

private def cert32_87 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,21120,72115200,130291200⟩ else
  if r = 19 then ⟨0,0,38400,98611200,113356800⟩ else
  if r = 20 then ⟨0,1,32640,80985600,47692800⟩ else
  if r = 21 then ⟨0,1,38400,101376000,55296000⟩ else
  if r = 22 then ⟨0,1,23040,70041600,36864000⟩ else
  if r = 28 then ⟨2,10,0,0,0⟩ else
  if r = 29 then ⟨2,4,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,1,0,0,0⟩ else
  {}

private def cert32_89 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,24960,83174400,146880000⟩ else
  if r = 19 then ⟨0,1,49920,138777600,145996800⟩ else
  if r = 20 then ⟨0,1,28800,94272000,96038400⟩ else
  if r = 22 then ⟨0,1,32640,92160000,25804800⟩ else
  if r = 29 then ⟨2,4,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,1,0,0,0⟩ else
  {}

private def cert32_91 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,19200,67276800,123033600⟩ else
  if r = 19 then ⟨0,1,38400,98611200,113356800⟩ else
  if r = 20 then ⟨0,1,32640,80985600,47692800⟩ else
  if r = 22 then ⟨0,1,23040,70041600,36864000⟩ else
  if r = 25 then ⟨1,22,0,0,0⟩ else
  if r = 29 then ⟨2,4,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,1,0,0,0⟩ else
  {}

private def cert32_94 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,11520,52531200,100915200⟩ else
  if r = 19 then ⟨0,0,30720,73728000,88473600⟩ else
  if r = 20 then ⟨0,1,24960,84134400,95116800⟩ else
  if r = 21 then ⟨0,1,46080,125337600,58982400⟩ else
  if r = 22 then ⟨0,1,24960,75340800,36403200⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,1,0,0,0⟩ else
  {}

private def cert32_113 (r : ℕ) : Cert :=
  if r = 17 then ⟨0,0,38400,116582400,262656000⟩ else
  if r = 18 then ⟨0,2,46080,142540800,186777600⟩ else
  if r = 19 then ⟨0,2,61440,167116800,142540800⟩ else
  if r = 20 then ⟨0,2,51840,140889600,58944000⟩ else
  if r = 22 then ⟨0,2,40320,106905600,11059200⟩ else
  if r = 27 then ⟨4,16,0,0,0⟩ else
  if r = 28 then ⟨3,14,0,0,0⟩ else
  if r = 29 then ⟨5,4,0,0,0⟩ else
  if r = 30 then ⟨5,4,0,0,0⟩ else
  if r = 31 then ⟨5,1,0,0,0⟩ else
  {}

private def rates32 (h : ℕ) : Rate :=
  if h ≤ 0 then ⟨0,8228,8212,0,1⟩ else
  if h ≤ 1 then ⟨0,8543,8201,1,0⟩ else
  if h ≤ 2 then ⟨0,8534,8190,1,0⟩ else
  if h ≤ 3 then ⟨0,8525,8179,1,0⟩ else
  if h ≤ 4 then ⟨0,8516,8168,1,0⟩ else
  if h ≤ 5 then ⟨0,8507,8157,1,0⟩ else
  if h ≤ 6 then ⟨0,8498,8146,1,0⟩ else
  if h ≤ 7 then ⟨0,8487,8135,1,0⟩ else
  if h ≤ 8 then ⟨0,8476,8124,1,0⟩ else
  if h ≤ 9 then ⟨0,8465,8113,1,0⟩ else
  if h ≤ 10 then ⟨0,8454,8102,1,0⟩ else
  if h ≤ 11 then ⟨0,8443,8091,1,0⟩ else
  if h ≤ 12 then ⟨0,8432,8080,1,0⟩ else
  if h ≤ 13 then ⟨0,8421,8069,1,0⟩ else
  if h ≤ 14 then ⟨0,8410,8058,1,0⟩ else
  if h ≤ 15 then ⟨0,8399,8047,1,0⟩ else
  if h ≤ 16 then ⟨0,8388,8036,1,0⟩ else
  if h ≤ 17 then ⟨0,8377,8025,1,0⟩ else
  if h ≤ 18 then ⟨1,8391,8040,1,0⟩ else
  if h ≤ 19 then ⟨1,8380,8029,1,0⟩ else
  if h ≤ 20 then ⟨1,8369,8018,1,0⟩ else
  if h ≤ 21 then ⟨1,8358,8007,1,0⟩ else
  if h ≤ 22 then ⟨1,8347,7996,1,0⟩ else
  if h ≤ 23 then ⟨3,8505,7804,2,0⟩ else
  if h ≤ 24 then ⟨2,8350,8000,1,0⟩ else
  if h ≤ 25 then ⟨2,8339,7989,1,0⟩ else
  if h ≤ 26 then ⟨2,8328,7978,1,0⟩ else
  if h ≤ 27 then ⟨2,8317,7967,1,0⟩ else
  if h ≤ 28 then ⟨2,8306,7956,1,0⟩ else
  if h ≤ 29 then ⟨5,8423,7724,2,0⟩ else
  if h ≤ 30 then ⟨3,8287,8290,0,1⟩ else
  if h ≤ 31 then ⟨3,8298,7947,1,0⟩ else
  ⟨3,8287,8290,0,1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem application32 : CWBounds.UpperBound 32 10 7 112 := by
  have prev := start 0 32
  have prev := nextX prev 41 37 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 43 43 (by decide) cert32_43 (by decide)
  have prev := nextX prev 44 47 (by decide) cert32_44 (by decide)
  have prev := nextX prev 48 65 (by decide) cert32_48 (by decide)
  have prev := nextX prev 58 119 (by decide) cert32_58 (by decide)
  have prev := nextX prev 60 133 (by decide) cert32_60 (by decide)
  have prev := nextX prev 61 139 (by decide) cert32_61 (by decide)
  have prev := nextX prev 63 147 (by decide) cert32_63 (by decide)
  have prev := nextX prev 65 165 (by decide) cert32_65 (by decide)
  have prev := nextX prev 68 185 (by decide) cert32_68 (by decide)
  have prev := nextX prev 81 239 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 85 325 (by decide) cert32_85 (by decide)
  have prev := nextX prev 86 333 (by decide) cert32_86 (by decide)
  have prev := nextX prev 87 357 (by decide) cert32_87 (by decide)
  have prev := nextX prev 89 377 (by decide) cert32_89 (by decide)
  have prev := nextX prev 91 389 (by decide) cert32_91 (by decide)
  have prev := nextX prev 94 407 (by decide) cert32_94 (by decide)
  exact shifted prev 112 675 31 26 cert32_113 (by decide) (by decide) rates32 (by decide)

#print axioms application32


private def cert33_52 (r : ℕ) : Cert :=
  if r = 23 then ⟨0,0,23040,47923200,31334400⟩ else
  {}

private def cert33_54 (r : ℕ) : Cert :=
  if r = 23 then ⟨0,0,11520,23040000,18892800⟩ else
  {}

private def cert33_55 (r : ℕ) : Cert :=
  if r = 23 then ⟨0,0,15360,29491200,22118400⟩ else
  {}

private def cert33_57 (r : ℕ) : Cert :=
  if r = 23 then ⟨0,0,28800,66585600,40665600⟩ else
  {}

private def cert33_64 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,1920,29664000,44409600⟩ else
  {}

private def cert33_65 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,32640,79430400,94176000⟩ else
  {}

private def cert33_66 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,21120,50400000,65145600⟩ else
  {}

private def cert33_67 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,28800,68371200,83116800⟩ else
  if r = 23 then ⟨0,0,26880,59904000,37324800⟩ else
  {}

private def cert33_68 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,34560,85478400,100224000⟩ else
  if r = 23 then ⟨0,0,32640,80985600,47692800⟩ else
  {}

private def cert33_69 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,26880,63360000,78105600⟩ else
  if r = 23 then ⟨0,0,32640,80985600,47692800⟩ else
  {}

private def cert33_70 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,32640,79430400,94176000⟩ else
  if r = 23 then ⟨0,0,36480,94809600,53222400⟩ else
  {}

private def cert33_71 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,34560,85478400,100224000⟩ else
  if r = 23 then ⟨0,0,40320,107712000,56908800⟩ else
  {}

private def cert33_72 (r : ℕ) : Cert :=
  if r = 21 then ⟨0,0,30720,73728000,88473600⟩ else
  if r = 23 then ⟨0,0,32640,80985600,47692800⟩ else
  {}

private def cert33_73 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,1920,29664000,44409600⟩ else
  if r = 21 then ⟨0,0,32640,79430400,94176000⟩ else
  if r = 23 then ⟨0,0,36480,94809600,53222400⟩ else
  {}

private def cert33_74 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,1920,29664000,44409600⟩ else
  if r = 21 then ⟨0,0,28800,68371200,83116800⟩ else
  if r = 23 then ⟨0,0,32640,80985600,47692800⟩ else
  {}

private def cert33_75 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,11520,35712000,50457600⟩ else
  if r = 21 then ⟨0,0,38400,98611200,113356800⟩ else
  if r = 27 then ⟨1,11,0,0,0⟩ else
  if r = 29 then ⟨1,6,0,0,0⟩ else
  {}

private def cert33_76 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,11520,35712000,50457600⟩ else
  if r = 21 then ⟨0,0,34560,85478400,100224000⟩ else
  if r = 23 then ⟨0,0,36480,94809600,53222400⟩ else
  if r = 29 then ⟨1,6,0,0,0⟩ else
  {}

private def cert33_77 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,15360,40550400,55296000⟩ else
  if r = 21 then ⟨0,0,42240,112972800,127564800⟩ else
  if r = 23 then ⟨0,0,34560,88012800,50688000⟩ else
  if r = 29 then ⟨1,6,0,0,0⟩ else
  {}

private def cert33_78 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,15360,40550400,55296000⟩ else
  if r = 21 then ⟨0,0,38400,98611200,113356800⟩ else
  {}

private def cert33_79 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,19200,46771200,61516800⟩ else
  if r = 21 then ⟨0,0,46080,126566400,138854400⟩ else
  if r = 23 then ⟨0,1,46080,125337600,58982400⟩ else
  {}

private def cert33_80 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,17280,43488000,58233600⟩ else
  if r = 21 then ⟨0,0,40320,105696000,120441600⟩ else
  {}

private def cert33_82 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,19200,46771200,61516800⟩ else
  if r = 21 then ⟨0,0,55680,154502400,148934400⟩ else
  if r = 23 then ⟨0,1,40320,107712000,56908800⟩ else
  {}

private def cert33_84 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,19200,46771200,61516800⟩ else
  if r = 21 then ⟨0,0,48000,132844800,142944000⟩ else
  if r = 23 then ⟨0,1,42240,113817600,58060800⟩ else
  {}

private def cert33_85 (r : ℕ) : Cert :=
  if r = 20 then ⟨0,0,21120,50400000,65145600⟩ else
  if r = 21 then ⟨0,0,51840,144364800,148012800⟩ else
  if r = 23 then ⟨0,1,48000,130752000,58752000⟩ else
  {}

private def cert33_86 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,1920,44351488,88645632⟩ else
  if r = 20 then ⟨0,0,24960,58694400,73440000⟩ else
  if r = 21 then ⟨0,0,57600,159052800,147840000⟩ else
  if r = 23 then ⟨0,1,42240,113817600,58060800⟩ else
  if r = 30 then ⟨1,4,0,0,0⟩ else
  {}

private def cert33_87 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,15360,51609600,99532800⟩ else
  if r = 20 then ⟨0,0,24960,58694400,73440000⟩ else
  if r = 21 then ⟨0,0,63360,170803200,138854400⟩ else
  if r = 23 then ⟨0,1,40320,107712000,56908800⟩ else
  if r = 31 then ⟨1,4,0,0,0⟩ else
  {}

private def cert33_88 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,21120,58175488,109381632⟩ else
  if r = 20 then ⟨0,0,26880,63360000,78105600⟩ else
  if r = 21 then ⟨0,0,53760,149606400,148992000⟩ else
  if r = 23 then ⟨0,1,38400,101376000,55296000⟩ else
  if r = 26 then ⟨1,19,0,0,0⟩ else
  if r = 31 then ⟨1,4,0,0,0⟩ else
  {}

private def cert33_89 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,32640,77529088,138412032⟩ else
  if r = 20 then ⟨0,0,30720,73728000,88473600⟩ else
  if r = 21 then ⟨0,0,57600,159052800,147840000⟩ else
  if r = 23 then ⟨0,1,44160,119692800,58752000⟩ else
  if r = 25 then ⟨0,1,42240,103219200,0⟩ else
  if r = 26 then ⟨1,20,0,0,0⟩ else
  if r = 30 then ⟨1,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_90 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,36480,85823488,150853632⟩ else
  if r = 20 then ⟨0,0,30720,73728000,88473600⟩ else
  if r = 21 then ⟨0,1,63360,170803200,138854400⟩ else
  if r = 23 then ⟨0,1,40320,107712000,56908800⟩ else
  if r = 29 then ⟨2,10,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_91 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,40320,95039488,164677632⟩ else
  if r = 20 then ⟨0,0,32640,79430400,94176000⟩ else
  if r = 21 then ⟨0,1,55680,154502400,148934400⟩ else
  if r = 29 then ⟨2,10,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_92 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,51840,128217088,214444032⟩ else
  if r = 20 then ⟨0,0,34560,85478400,100224000⟩ else
  if r = 21 then ⟨0,1,57600,159052800,147840000⟩ else
  if r = 23 then ⟨0,1,44160,119692800,58752000⟩ else
  if r = 25 then ⟨0,1,44160,110592000,0⟩ else
  if r = 26 then ⟨1,21,0,0,0⟩ else
  if r = 29 then ⟨2,10,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_93 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,53760,134553600,223948800⟩ else
  if r = 20 then ⟨0,0,34560,85478400,100224000⟩ else
  if r = 21 then ⟨0,1,59520,163257600,145708800⟩ else
  if r = 23 then ⟨0,1,42240,113817600,58060800⟩ else
  if r = 26 then ⟨1,22,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_94 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,57600,147916800,243993600⟩ else
  if r = 20 then ⟨0,0,36480,91872000,106617600⟩ else
  if r = 21 then ⟨0,1,53760,149606400,148992000⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_95 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,59520,154943488,254533632⟩ else
  if r = 20 then ⟨0,0,34560,85478400,100224000⟩ else
  if r = 21 then ⟨0,1,55680,154502400,148934400⟩ else
  if r = 23 then ⟨0,1,42240,113817600,58060800⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_96 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,63360,169402368,275791872⟩ else
  if r = 20 then ⟨0,1,36480,91872000,106617600⟩ else
  if r = 21 then ⟨0,1,51840,144364800,148012800⟩ else
  if r = 23 then ⟨0,1,42240,113817600,58060800⟩ else
  if r = 26 then ⟨1,23,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_97 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,57600,147916800,243993600⟩ else
  if r = 20 then ⟨0,0,34560,85478400,100224000⟩ else
  if r = 21 then ⟨0,1,53760,149606400,148992000⟩ else
  if r = 23 then ⟨0,1,44160,119692800,58752000⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_99 (r : ℕ) : Cert :=
  if r = 19 then ⟨0,0,63360,169402368,275791872⟩ else
  if r = 20 then ⟨0,1,36480,91872000,106617600⟩ else
  if r = 21 then ⟨0,1,57600,159052800,147840000⟩ else
  if r = 23 then ⟨0,1,48000,130752000,58752000⟩ else
  if r = 26 then ⟨1,23,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_101 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,9600,62581760,154654720⟩ else
  if r = 19 then ⟨0,0,71040,194746368,303439872⟩ else
  if r = 20 then ⟨0,1,46080,126566400,138854400⟩ else
  if r = 21 then ⟨0,1,63360,170803200,138854400⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨2,4,0,0,0⟩ else
  if r = 32 then ⟨2,1,0,0,0⟩ else
  {}

private def cert33_112 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,32640,100597760,230686720⟩ else
  if r = 19 then ⟨0,1,61440,162201600,265420800⟩ else
  if r = 20 then ⟨0,1,36480,122227200,197683200⟩ else
  if r = 21 then ⟨0,1,53760,149606400,148992000⟩ else
  if r = 28 then ⟨3,14,0,0,0⟩ else
  if r = 29 then ⟨3,14,0,0,0⟩ else
  if r = 30 then ⟨2,4,0,0,0⟩ else
  if r = 31 then ⟨3,4,0,0,0⟩ else
  if r = 32 then ⟨3,1,0,0,0⟩ else
  {}

private def cert33_113 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,28800,91381760,212254720⟩ else
  if r = 19 then ⟨0,1,55680,141119488,233797632⟩ else
  if r = 20 then ⟨0,1,34560,116582400,193536000⟩ else
  if r = 21 then ⟨0,1,48000,132844800,142944000⟩ else
  if r = 29 then ⟨3,14,0,0,0⟩ else
  if r = 30 then ⟨3,4,0,0,0⟩ else
  if r = 31 then ⟨3,4,0,0,0⟩ else
  if r = 32 then ⟨3,1,0,0,0⟩ else
  {}

private def cert33_114 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,34560,105638400,240768000⟩ else
  if r = 19 then ⟨0,1,63360,169402368,275791872⟩ else
  if r = 20 then ⟨0,1,38400,127180800,199065600⟩ else
  if r = 21 then ⟨0,1,53760,149606400,148992000⟩ else
  if r = 29 then ⟨3,14,0,0,0⟩ else
  if r = 30 then ⟨3,4,0,0,0⟩ else
  if r = 31 then ⟨3,4,0,0,0⟩ else
  if r = 32 then ⟨3,1,0,0,0⟩ else
  {}

private def cert33_115 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,38400,116582400,262656000⟩ else
  if r = 19 then ⟨0,1,65280,176256000,284774400⟩ else
  if r = 20 then ⟨0,1,40320,131443200,197683200⟩ else
  if r = 21 then ⟨0,1,59520,163257600,145708800⟩ else
  if r = 29 then ⟨3,14,0,0,0⟩ else
  if r = 30 then ⟨3,4,0,0,0⟩ else
  if r = 31 then ⟨3,4,0,0,0⟩ else
  if r = 32 then ⟨3,1,0,0,0⟩ else
  {}

private def cert33_116 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,1,42240,128678400,286848000⟩ else
  if r = 19 then ⟨0,1,72960,200217600,306892800⟩ else
  if r = 20 then ⟨0,1,42240,112972800,127564800⟩ else
  if r = 21 then ⟨0,1,69120,181862400,127795200⟩ else
  if r = 28 then ⟨3,14,0,0,0⟩ else
  if r = 29 then ⟨3,14,0,0,0⟩ else
  if r = 30 then ⟨3,4,0,0,0⟩ else
  if r = 31 then ⟨3,4,0,0,0⟩ else
  if r = 32 then ⟨3,1,0,0,0⟩ else
  {}

private def cert33_118 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,23040,79718400,188928000⟩ else
  if r = 19 then ⟨0,0,36480,110965760,251422720⟩ else
  if r = 20 then ⟨0,1,34560,116582400,193536000⟩ else
  if r = 21 then ⟨0,1,38400,127180800,199065600⟩ else
  if r = 31 then ⟨3,4,0,0,0⟩ else
  if r = 32 then ⟨3,1,0,0,0⟩ else
  {}

private def cert33_120 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,1,42240,128678400,286848000⟩ else
  if r = 19 then ⟨0,1,57600,147916800,243993600⟩ else
  if r = 20 then ⟨0,1,46080,126566400,138854400⟩ else
  if r = 21 then ⟨0,1,53760,149606400,148992000⟩ else
  if r = 29 then ⟨3,14,0,0,0⟩ else
  if r = 30 then ⟨3,4,0,0,0⟩ else
  if r = 31 then ⟨3,4,0,0,0⟩ else
  if r = 32 then ⟨3,1,0,0,0⟩ else
  {}

private def cert33_122 (r : ℕ) : Cert :=
  if r = 18 then ⟨0,0,36480,110965760,251422720⟩ else
  if r = 19 then ⟨0,1,76800,210124800,309657600⟩ else
  if r = 20 then ⟨0,1,38400,127180800,199065600⟩ else
  if r = 21 then ⟨0,1,42240,135168000,194150400⟩ else
  if r = 30 then ⟨3,4,0,0,0⟩ else
  if r = 31 then ⟨3,4,0,0,0⟩ else
  if r = 32 then ⟨3,1,0,0,0⟩ else
  {}

private def cert33_141 (r : ℕ) : Cert :=
  if r = 17 then ⟨0,1,67200,179567616,485783040⟩ else
  if r = 18 then ⟨0,2,65280,196116480,364216320⟩ else
  if r = 19 then ⟨0,2,86400,229785600,296140800⟩ else
  if r = 20 then ⟨0,2,59520,168345600,160972800⟩ else
  if r = 21 then ⟨0,2,76800,196608000,113049600⟩ else
  if r = 28 then ⟨4,16,0,0,0⟩ else
  if r = 29 then ⟨4,16,0,0,0⟩ else
  if r = 30 then ⟨12,4,0,0,0⟩ else
  if r = 31 then ⟨15,4,0,0,0⟩ else
  if r = 32 then ⟨12,1,0,0,0⟩ else
  {}

private def rates33 (h : ℕ) : Rate :=
  if h ≤ 0 then ⟨0,8240,8224,0,1⟩ else
  if h ≤ 1 then ⟨0,8614,8211,1,0⟩ else
  if h ≤ 2 then ⟨0,8603,8200,1,0⟩ else
  if h ≤ 3 then ⟨0,8622,8219,1,1⟩ else
  if h ≤ 4 then ⟨0,8611,8208,1,1⟩ else
  if h ≤ 5 then ⟨0,8630,8227,1,2⟩ else
  if h ≤ 6 then ⟨0,8619,8216,1,2⟩ else
  if h ≤ 7 then ⟨0,8608,8203,1,2⟩ else
  if h ≤ 8 then ⟨0,8597,8190,1,2⟩ else
  if h ≤ 9 then ⟨0,8586,8177,1,2⟩ else
  if h ≤ 10 then ⟨0,8575,8164,1,2⟩ else
  if h ≤ 11 then ⟨0,8564,8151,1,2⟩ else
  if h ≤ 12 then ⟨0,8553,8138,1,2⟩ else
  if h ≤ 13 then ⟨0,8542,8125,1,2⟩ else
  if h ≤ 14 then ⟨1,8559,8143,1,2⟩ else
  if h ≤ 15 then ⟨1,8547,8130,1,2⟩ else
  if h ≤ 16 then ⟨2,8563,8148,1,2⟩ else
  if h ≤ 17 then ⟨3,8580,8166,1,2⟩ else
  if h ≤ 18 then ⟨3,8568,8153,1,2⟩ else
  if h ≤ 19 then ⟨11,9099,8274,2,5⟩ else
  if h ≤ 20 then ⟨6,8631,8220,1,2⟩ else
  if h ≤ 21 then ⟨6,8618,8207,1,2⟩ else
  if h ≤ 22 then ⟨6,8605,8194,1,2⟩ else
  if h ≤ 23 then ⟨7,8622,8213,1,2⟩ else
  if h ≤ 24 then ⟨5,8519,8107,1,1⟩ else
  if h ≤ 25 then ⟨6,8536,8125,1,1⟩ else
  ⟨4,8342,8352,0,1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem application33 : CWBounds.UpperBound 33 10 7 140 := by
  have prev := start 0 33
  have prev := nextX prev 49 57 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 52 73 (by decide) cert33_52 (by decide)
  have prev := nextX prev 54 81 (by decide) cert33_54 (by decide)
  have prev := nextX prev 55 87 (by decide) cert33_55 (by decide)
  have prev := nextX prev 57 101 (by decide) cert33_57 (by decide)
  have prev := nextX prev 60 107 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 62 115 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 63 125 (by decide) (fun _ => {}) (by decide)
  have prev := nextX prev 64 133 (by decide) cert33_64 (by decide)
  have prev := nextX prev 65 141 (by decide) cert33_65 (by decide)
  have prev := nextX prev 66 147 (by decide) cert33_66 (by decide)
  have prev := nextX prev 67 155 (by decide) cert33_67 (by decide)
  have prev := nextX prev 68 163 (by decide) cert33_68 (by decide)
  have prev := nextX prev 69 169 (by decide) cert33_69 (by decide)
  have prev := nextX prev 70 177 (by decide) cert33_70 (by decide)
  have prev := nextX prev 71 185 (by decide) cert33_71 (by decide)
  have prev := nextX prev 72 191 (by decide) cert33_72 (by decide)
  have prev := nextX prev 73 199 (by decide) cert33_73 (by decide)
  have prev := nextX prev 74 205 (by decide) cert33_74 (by decide)
  have prev := nextX prev 75 215 (by decide) cert33_75 (by decide)
  have prev := nextX prev 76 221 (by decide) cert33_76 (by decide)
  have prev := nextX prev 77 231 (by decide) cert33_77 (by decide)
  have prev := nextX prev 78 237 (by decide) cert33_78 (by decide)
  have prev := nextX prev 79 247 (by decide) cert33_79 (by decide)
  have prev := nextX prev 80 253 (by decide) cert33_80 (by decide)
  have prev := nextX prev 82 271 (by decide) cert33_82 (by decide)
  have prev := nextX prev 84 285 (by decide) cert33_84 (by decide)
  have prev := nextX prev 85 297 (by decide) cert33_85 (by decide)
  have prev := nextX prev 86 309 (by decide) cert33_86 (by decide)
  have prev := nextX prev 87 319 (by decide) cert33_87 (by decide)
  have prev := nextX prev 88 329 (by decide) cert33_88 (by decide)
  have prev := nextX prev 89 341 (by decide) cert33_89 (by decide)
  have prev := nextX prev 90 351 (by decide) cert33_90 (by decide)
  have prev := nextX prev 91 361 (by decide) cert33_91 (by decide)
  have prev := nextX prev 92 373 (by decide) cert33_92 (by decide)
  have prev := nextX prev 93 383 (by decide) cert33_93 (by decide)
  have prev := nextX prev 94 393 (by decide) cert33_94 (by decide)
  have prev := nextX prev 95 403 (by decide) cert33_95 (by decide)
  have prev := nextX prev 96 415 (by decide) cert33_96 (by decide)
  have prev := nextX prev 97 425 (by decide) cert33_97 (by decide)
  have prev := nextX prev 99 449 (by decide) cert33_99 (by decide)
  have prev := nextX prev 101 473 (by decide) cert33_101 (by decide)
  have prev := nextX prev 112 613 (by decide) cert33_112 (by decide)
  have prev := nextX prev 113 623 (by decide) cert33_113 (by decide)
  have prev := nextX prev 114 641 (by decide) cert33_114 (by decide)
  have prev := nextX prev 115 657 (by decide) cert33_115 (by decide)
  have prev := nextX prev 116 673 (by decide) cert33_116 (by decide)
  have prev := nextX prev 118 677 (by decide) cert33_118 (by decide)
  have prev := nextX prev 120 725 (by decide) cert33_120 (by decide)
  have prev := nextX prev 122 743 (by decide) cert33_122 (by decide)
  exact shifted prev 140 1075 38 31 cert33_141 (by decide) (by decide) rates33 (by decide)

#print axioms application33

