import CWBounds
/-
  Singleton intersections vs the binary rank.  All counts of edges are ordered.
-/
open CWBounds Finset
namespace Singletons

abbrev W (n : ℕ) := Finset (Fin n)
variable {n : ℕ} {C R : Finset (W n)} {x y : W n}

def edge (x y : W n) := if (x ∩ y).card = 1 then 1 else 0
def deg (C : Finset (W n)) (x : W n) := ∑ y ∈ C, edge x y
def indep (R : Finset (W n)) := ∀ x ∈ R, ∀ y ∈ R, edge x y = 0
def alpha (C : Finset (W n)) (h : ℕ) := ∀ R ⊆ C, indep R → R.card ≤ h

lemma hit (hc : IsCode n 10 7 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    (x ∩ y).card ≤ 2 := by
  have h := (hc.2 x hx y hy hne).trans (card_union_le _ _)
  have h₁ := card_sdiff_add_card_inter x y
  have h₂ := card_sdiff_add_card_inter y x
  rw [inter_comm] at h₂
  rw [hc.1 x hx] at h₁
  rw [hc.1 y hy] at h₂
  omega

lemma diag (hc : IsCode n 10 7 C) (hx : x ∈ C) : edge x x = 0 := by
  simp [edge, hc.1 x hx]

def vec (x : W n) (i : Fin n) : ZMod 2 := if i ∈ x then 1 else 0

def dot (v w : Fin n → ZMod 2) := ∑ i, v i * w i

lemma dot_vec (x y : W n) : dot (vec x) (vec y) = ((x ∩ y).card : ZMod 2) := by
  have eq : univ.filter (fun i => i ∈ x ∧ i ∈ y) = x ∩ y := by ext; simp
  rw [← eq, ← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ x <;> simp [vec, hi]

lemma off (hc : IsCode n 10 7 C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    dot (vec x) (vec y) = (edge x y : ZMod 2) := by
  rw [dot_vec]
  unfold edge
  have := hit hc hx hy hne
  interval_cases (x ∩ y).card <;> decide

lemma orth (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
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
      · rw [dot_vec, inter_self, hc.1 _ (hr z.property), show (↑(7:ℕ) : ZMod 2) = 1 by decide, mul_one]
      intro y _ h
      rw [off hc (hr y.property) (hr z.property) (fun he => h (Subtype.ext he)),
          hi _ y.property _ z.property, Nat.cast_zero, mul_zero]

lemma lin (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) :
    LinearIndependent (ZMod 2) (fun z : ↥R => vec z.val) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f hf z
  rw [← orth hc hr hi f z, hf]
  simp [dot]

lemma rank (hc : IsCode n 10 7 C) : alpha C n := by
  intro R hr hi
  simpa [Module.finrank_pi] using (lin hc hr hi).fintype_card_le_finrank

lemma rank' (hc : IsCode n 10 7 C) (hx : x ∈ C) (hd : deg C x ≤ 2) :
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
    simp [vec, hc.1 y.val (hs y.property)]; decide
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
      _ = 1 := by rw [hf]; simp [vec,hc.1 x hx]; decide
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
    exact (by decide : (↑(7:ℕ) : ZMod 2) ≠ 0) this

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

lemma weights (hc : IsCode n 10 7 C) : (∑ i, (link C i).card) = 7 * C.card := by
  unfold link
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_boole]
  simpa using hc.1 _ hx

/- For a link F at a position i, edge count E and size m,
   ∑ column-sums² (other than i) + E = m² + 5m. -/
variable {i : Fin n} {F : Finset (W n)}

def col (F : Finset (W n)) (j : Fin n) := ∑ x ∈ F, bit x j

def E (F : Finset (W n)) := ∑ x ∈ F, deg F x

lemma rest_sum (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) :
    (∑ j ∈ univ.erase i, col F j) = 6 * F.card := by
  unfold col
  rw [sum_comm, mul_comm]
  apply sum_const_nat
  intro x hx
  obtain ⟨hx,hi⟩ := mem_filter.mp (hf hx)
  have eq := sum_erase_add univ (bit x) (mem_univ i)
  have tot : (∑ j, bit x j) = 7 := by simp [bit, hc.1 _ hx]
  rw [tot, show bit x i = 1 by simp [bit,hi]] at eq
  omega

lemma rest_pairs (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) (hx : x ∈ F) (hy : y ∈ F) :
    (∑ j ∈ univ.erase i, bit x j * bit y j) + edge x y = 1 + if x = y then 5 else 0 := by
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

lemma second_moment (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) :
    (∑ j ∈ univ.erase i, col F j * col F j) + E F = F.card * F.card + 5 * F.card := by
  have eq : (∑ j ∈ univ.erase i, col F j * col F j) =
      ∑ x ∈ F, ∑ y ∈ F, ∑ j ∈ univ.erase i, bit x j * bit y j := by
    simp only [col, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_comm
  rw [eq, E, ← sum_add_distrib, mul_comm 5, ← mul_add]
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

lemma count (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) (q : ℕ) :
    E F + (2*q+1)*(6*F.card) ≤ F.card * F.card + 5 * F.card + (n-1)*(q*(q+1)) := by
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

lemma pv_inj (hc : IsCode n 10 7 C) (hr : R ⊆ C) : Set.InjOn (pvec R) ↑(priv C R) := by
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

lemma odd_vec (hc : IsCode n 10 7 C) (hx : x ∈ C) : (∑ j, vec x j) = 1 := by
  simp [vec,hc.1 _ hx]; decide

lemma pv_ok (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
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
    decide
  have ez : edge y z = 0 := by
    have hsum : deg R y = 1 := (mem_filter.mp hy).2
    have hh := sum_erase_add R (edge y) hx
    have hz' := single_le_sum (f:=edge y) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hz⟩)
    rw [show edge y x = 1 by simp [edge,hxy]] at hh
    unfold deg at hsum
    omega
  rw [off hc (hr hx) (hr hz) h, hi x hx z hz,ez];simp

lemma packing (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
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

lemma private_cap (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) :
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
lemma packingF (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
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

lemma fourier_bound (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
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

lemma dominated (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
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

lemma priv_fourier (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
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
lemma private_edges (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) (ha : alpha C R.card)
    (hval : valid_amp n R.card) :
    let s := (priv C R).card+1
    s*s + 4*((priv C R).card-R.card) ≤ s * ampl n R.card + 2*E (C \ R) := by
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
  have hp : E (priv C R) ≤ E (C \ R) := by
    have sub : priv C R ⊆ C \ R := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset (f:=deg (C \ R)) sub)
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset sub
  have hm := fourier_bound hc hr hi hval
  change ∑ v ∈ D, fourier D v ≤ _ at hm
  rw [sumD,h0,hd] at hm
  have eq : (s:ℤ) * s = s + (priv C R).card * (s:ℤ) := by unfold s; push_cast;ring
  unfold E at *
  exact_mod_cast (show (s:ℤ)*s + 4*(((priv C R).card-R.card:ℕ):ℤ) ≤ s * (ampl n R.card:ℤ) + 2*(∑ x ∈ C \ R, deg (C \ R) x : ℕ) by omega)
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

lemma double_zero (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R)
    (hy : y ∈ doubles C R) {z} (hz : z ∈ R) : dot (pvec R y) (vec z) = 0 := by
  have hsum : deg R y = 2 := (mem_filter.mp hy).2
  obtain ⟨hyc,hyr,u,hu,v,hv,hn,eu,ev,e⟩ := double_data hy
  rw [e,dot_add,dot_add,off hc hyc (hr hz) (fun h => hyr (h.symm ▸ hz))]
  by_cases a : u = z
  · subst z
    rw [eu,dot_vec,inter_self,hc.1 _ (hr hu),off hc (hr hv) (hr hu) hn.symm,hi _ hv _ hu];decide
  rw [off hc (hr hu) (hr hz) a,hi _ hu _ hz]
  by_cases b : v = z
  · subst z
    rw [ev,dot_vec,inter_self,hc.1 _ (hr hv)];decide
  rw [off hc (hr hv) (hr hz) b,hi _ hv _ hz]
  have hh := sum_erase_add R (edge y) hu
  have hj := sum_erase_add _ (edge y) (mem_erase.mpr ⟨hn.symm,hv⟩ : v ∈ R.erase u)
  have hz' := single_le_sum (f:=edge y) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm b,mem_erase.mpr ⟨Ne.symm a,hz⟩⟩)
  unfold deg at hsum
  rw [show edge y z = 0 by omega];simp

lemma no_four (hc : IsCode n 10 7 C) {u v : W n} (h1 : x ∈ C) (h2 : x ∉ R)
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

lemma double_inj (hc : IsCode n 10 7 C) (hr : R ⊆ C) (_hi : indep R)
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
    exact (by decide : (↑(7:ℕ):ZMod 2)+↑(1:ℕ)+↑(1:ℕ) ≠ ↑(0:ℕ)+↑(0:ℕ)+↑(0:ℕ)) e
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

lemma double_cap (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) :
    alpha (doubles C R) (2^n / 2^R.card) := by
  intro D hs hd
  let enc (x : ↥D) (f : ↥R → ZMod 2) : V n := pvec R x.val + ∑ y : ↥R, f y • vec y.val
  have dec x f (z : ↥R) : dot (enc x f) (vec z.val) = f z := by
    dsimp only [enc]
    rw [dot_add,orth hc hr hi,double_zero hc hr hi (hs x.property) z.property,zero_add]
  let code (z : ↥D × (↥R → ZMod 2)) := enc z.1 z.2
  have inj : Function.Injective code := by
    rintro ⟨x,f⟩ ⟨y,g⟩ (e : enc x f = enc y g)
    have hf : f = g := funext fun z => by rw [← dec x f z, e, dec]
    subst g
    have hv : x = y := Subtype.ext (double_inj hc hr hi hs hd x.property y.property (add_right_cancel e))
    subst y; rfl
  have H := Fintype.card_le_of_injective code inj
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  simpa [V,Fintype.card_fun,ZMod.card] using H
lemma dense (hc : IsCode n 10 7 C) (hr : R ⊆ C) (hi : indep R) (he : R.card = n)
    (hy : y ∈ C \ R) : 3 ≤ deg R y := by
  obtain ⟨hy,he'⟩ := mem_sdiff.mp hy
  have hn := card_le_univ y
  rw [hc.1 y hy, Fintype.card_fin] at hn
  have sub : insert y R ⊆ C := insert_subset hy hr
  have hc' : IsCode n 10 7 (insert y R) := ⟨fun z hz => hc.1 z (sub hz),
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

def Valid (n : ℕ) (f : ℕ → ℕ) :=
  ∀ C : Finset (W n), IsCode n 10 7 C → ∀ L ≤ C.card, f L ≤ E C

lemma start (n : ℕ) : Valid n (fun _ => 0) := fun _ _ _ _ => Nat.zero_le _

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

lemma stage {f : ℕ → ℕ} (hf : Valid n f) (L M : ℕ) (hl : 0 < L)
    (test : ∀ r : Fin (n+1), testE n L M r.val f)
    (hc : IsCode n 10 7 C) (hs : L ≤ C.card) : M ≤ E C := by
  obtain ⟨R,hr,hi,ha⟩ := maximal_ind C
  have hd : ∀ y ∈ C \ R, 1 ≤ deg R y := fun _ hy => dominated hc hr hi ha hy
  have hc' : IsCode n 10 7 (C \ R) :=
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
  change R.card = 0 ∨ (M ≤ 2*W+G ∨ M + 2*pcap n R.card ≤ 4*W+G ∨ n = R.card ∧ M ≤ 6*W+G ∨
    M + 4*pcap n R.card + 2*(2^n / 2^R.card) ≤ 6*W ∨
    valid_amp n R.card ∧ ampl n R.card+4 ≤ 2*S ∧
      2*M+(ampl n R.card+4)*S ≤ 8*W+5+S*S+4*(S-(R.card+1))) at H
  have hp : (priv C R).card ≤ pcap n R.card := by
    have hp' := private_cap hc hr hi
    apply Nat.le_sub_of_add_le
    apply (Nat.le_div_iff_mul_le (by split <;> decide)).2
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    split
    · simpa using hp'.1
    · next h1 => rw [mul_comm _ 2]; exact hp'.2 h1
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
    have hu := turan (double_cap hc hr hi) (fun y hy => diag hc' (sub hy)) 1
    have le : E (doubles C R) ≤ E (C \ R) := by
      refine le_trans ?_ (sum_le_sum_of_subset (f:=deg (C \ R)) sub)
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset sub
    omega
  · by_contra! bad
    have hS : S ≤ (priv C R).card+1 := by unfold S; omega
    have hq := quad _ _ _ ha' hS
    rw [mul_add,mul_comm S (ampl n R.card+4)] at hq
    have hp := private_edges hc hr hi ha hv
    dsimp only at hp
    omega

theorem nextStage {f : ℕ → ℕ} (hf : Valid n f) (L M : ℕ) (hl : 0 < L)
    (test : ∀ r : Fin (n+1), testE n L M r.val f) : Valid n (Gadd f L M) := by
  intro C hc W hW
  unfold Gadd
  split
  · next h => exact stage hf L M hl test hc (h.trans hW)
  exact hf C hc W hW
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
def lhs (n m : ℕ) := (2*((6*m)/(n-1))+1)*(6*m)
def rhs (n m : ℕ) :=
  let q := (6*m)/(n-1)
  m*m + 5*m + (n-1)*(q*(q+1))

def cap (n m A B : ℕ) :=
  let s := rhs n m - lhs n m
  A*s + 2*B*min 1 s * m

theorem local_bound (hc : IsCode n 10 7 C) (hf : F ⊆ link C i) (A B : ℕ) :
    budget F A B ≤ cap n F.card A B := by
  let s := rhs n F.card - lhs n F.card
  have h : E F + lhs n F.card ≤ rhs n F.card := count hc hf ((6*F.card)/(n-1))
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

theorem envelope (hc : IsCode n 10 7 C) (M A B d e : ℕ)
    (hmax : rhs n (M+1) < lhs n (M+1))
    (hlin : ∀ m : Fin (M+1), cap n m.val A B + d * m.val ≤ e) :
    budget C A B + d * (7 * C.card) ≤ n * e := by
  have hM (j : Fin n) : (link C j).card < M+1 := by
    by_contra! bad
    obtain ⟨F,hf,hs⟩ := exists_subset_card_eq bad
    have h : E F + lhs n F.card ≤ rhs n F.card := count hc hf ((6*F.card)/(n-1))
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

lemma full_counts (hc : IsCode n 10 7 C) (he : 2*u*(6*M) = M*M+5*M+(n-1)*(u*u))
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

lemma count_part (hc : IsCode n 10 7 C) (he : 2*u*(6*M) = M*M+5*M+(n-1)*(u*u))
    (hi : i ∉ full C M) {t : ℕ} (ht : t ≤ (full C M).card) (q : ℕ) :
    let F := link C i
    E F + (2*q+1)*(6*F.card) + t*(u*u) ≤
    F.card*F.card+5*F.card + (n-1-t)*(q*(q+1)) + (2*q+1)*(t*u) := by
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

def qpart (n t u m : ℕ) := (6*m - t*u) / (n-1-t)

def valid (n t u m z d e : ℕ) :=
  let q := qpart n t u m
  decide (z*(m*m+5*m + (n-1-t)*(q*(q+1)) + (2*q+1)*(t*u)) + d*m ≤
    z*((2*q+1)*(6*m) + t*(u*u)) + e)

theorem bound_full (hc : IsCode n 10 7 C) (M u t z d e c : ℕ)
    (he : 2*u*(6*M) = M*M+5*M+(n-1)*(u*u))
    (hmax : rhs n (M+1) < lhs n (M+1))
    (ht : t ≤ (full C M).card)
    (hlin : ∀ m : Fin M, valid n t u m.val z d e = true)
    (hcost : d*M ≤ e+c) :
    z*E C + d*(7*C.card) ≤ n*e + c*(full C M).card := by
  have hM (j : Fin n) : (link C j).card ≤ M := by
    by_contra! bad
    obtain ⟨F,hf,hs⟩ := exists_subset_card_eq (show M+1 ≤ (link C j).card from bad)
    have h : E F + lhs n F.card ≤ rhs n F.card := count hc hf ((6*F.card)/(n-1))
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
      have hp := count_part hc he h ht (qpart n t u (link C j).card)
      dsimp only at hl hp
      have HH := Nat.mul_le_mul_left z hp
      rw [add_assoc, mul_add] at HH
      omega
    _ = _ := by rw [sum_add_distrib, sum_const, ← mul_sum, sum_boole]; simp
end Singletons
open Singletons

set_option maxHeartbeats 2000000 in
theorem s27_10_7 : CWBounds.UpperBound 27 10 7 43 := by
  intro C hc
  by_contra! bad
  have lower := stage (start 27) 44 73 (by decide) (by decide) hc bad
  by_cases a : 3 ≤ (full C 13).card
  · by_cases b : 9 ≤ (full C 13).card
    · by_cases c : 10 ≤ (full C 13).card
      · have := bound_full hc 13 3 10 1 1 13 0 (by decide) (by decide) c (by decide) (by decide)
        omega
      have := bound_full hc 13 3 9 1 2 24 2 (by decide) (by decide) b (by decide) (by decide)
      omega
    by_cases d : 4 ≤ (full C 13).card
    · have := bound_full hc 13 3 4 1 3 36 3 (by decide) (by decide) d (by decide) (by decide)
      omega
    have := bound_full hc 13 3 3 3 10 120 10 (by decide) (by decide) a (by decide) (by decide)
    omega
  have := bound_full hc 13 3 0 1 4 48 4 (by decide) (by decide) (Nat.zero_le _) (by decide) (by decide)
  omega

namespace CWJohnson
open CWBounds Finset

/-- After fixing one coordinate to a given bit, the remaining code inherits
the corresponding upper bound on its cardinality. -/
theorem slice {n d w u k : ℕ} (h : UpperBound n d w u)
    {C : Finset (Finset (Fin (n+1)))} (hc : IsCode (n+1) d (w+k) C) (p : Fin (n+1)) :
    (C.filter (fun A => (if p ∈ A then 1 else 0) = k)).card ≤ u := by
  let S := C.filter (fun A => (if p ∈ A then 1 else 0) = k)
  let f (A : Finset (Fin (n+1))) := univ.filter (fun i : Fin n => p.succAbove i ∈ A)
  have fe (A : Finset (Fin (n+1))) : (f A).map p.succAboveEmb = A.erase p := by
    ext x
    rw [mem_map, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succAbove_ne p i, (mem_filter.mp hi).2⟩
    · rintro ⟨hxp,hx⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have heq {A B} (ha : A ∈ S) (hb : B ∈ S) : p ∈ A ↔ p ∈ B := by
    have hea := (mem_filter.mp ha).2
    have heb := (mem_filter.mp hb).2
    by_cases hpa : p ∈ A <;> by_cases hpb : p ∈ B <;> simp_all only [ite_true,ite_false] <;> omega
  have inj : Set.InjOn f ↑S := by
    intro A ha B hb he
    change f A = f B at he
    have hm : A.erase p = B.erase p := by rw [← fe, ← fe, he]
    ext x
    by_cases hxp : x = p
    · simpa [hxp] using heq ha hb
    · simpa [hxp] using (show x ∈ A.erase p ↔ x ∈ B.erase p by rw [hm])
  rw [← card_image_iff.mpr inj]
  apply h
  constructor
  · intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hA,hk⟩ := mem_filter.mp ha
    have hw := hc.1 A hA
    rw [← card_map (f:=p.succAboveEmb), fe]
    by_cases hp : p ∈ A
    · rw [card_erase_of_mem hp]; simp [hp] at hk; omega
    · rw [erase_eq_of_notMem hp]; simp [hp] at hk; omega
  · intro X hx Y hy hne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    have hd := hc.2 A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 (fun h => hne (congrArg f h))
    rw [← card_map (f:=p.succAboveEmb), map_union, Finset.map_sdiff, Finset.map_sdiff, fe, fe]
    have hm : (A.erase p \ B.erase p) ∪ (B.erase p \ A.erase p) = (A \ B) ∪ (B \ A) := by
      ext x
      by_cases hx : x = p
      · simp [hx,heq ha hb]
      · simp [hx]
    rwa [hm]

theorem j1 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(w+1)) :
    UpperBound (n+1) d (w+1) v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∈ A)).card = C.card * (w+1) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∈ A)).card) u
    (fun p _ => by simpa using slice (k:=1) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

theorem j2 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(n+1-w)) :
    UpperBound (n+1) d w v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∉ A)).card = C.card * (n+1-w) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter]
    have hf : univ.filter (· ∉ A) = univ \ A := by ext; simp
    rw [hf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∉ A)).card) u
    (fun p _ => by simpa using slice (k:=0) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

end CWJohnson

theorem s28_10_8 : CWBounds.UpperBound 28 10 8 150 := by
  apply CWJohnson.j1 (u:=43) _ (by decide)
  exact s27_10_7

theorem s29_10_9 : CWBounds.UpperBound 29 10 9 483 := by
  apply CWJohnson.j1 (u:=150) _ (by decide)
  exact s28_10_8

theorem s30_10_10 : CWBounds.UpperBound 30 10 10 1449 := by
  apply CWJohnson.j1 (u:=483) _ (by decide)
  exact s29_10_9

theorem solution : CWBounds.UpperBound 31 10 11 4083 := by
  apply CWJohnson.j1 (u:=1449) _ (by decide)
  exact s30_10_10
