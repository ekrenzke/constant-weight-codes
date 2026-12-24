import LatinPerm31
namespace Cap31

def ps (i j : Fin 6) : List (Fin 6 → Fin 6) :=
  (perms.map (fun p (r : Fin 6) => p[r.val]?.getD 0)).filter (fun f => f i == j)

def sixBits (g : Fin 6 → ℕ) : ℕ :=
  (1 <<< g 0) ||| (1 <<< g 1) ||| (1 <<< g 2) ||| (1 <<< g 3) ||| (1 <<< g 4) ||| (1 <<< g 5)

def pMask (t : Fin 6 → Fin 6) := sixBits fun r => 6*r.val + (t r).val

def four (b : ℕ) (l : List ℕ) : Bool :=
  l.any fun w => l.any fun x => ((w &&& x) == b) &&
    l.any fun y => ((w &&& y) == b) && ((x &&& y) == b) &&
      l.any fun z => ((w &&& z) == b) && ((x &&& z) == b) && ((y &&& z) == b)

def test (L : Fin 6 → Fin 6 → Fin 6) (i j : Fin 6) : Bool :=
  four (1 <<< (6*i.val+j.val)) (((ps i j).filter fun t =>
    sixBits (fun r => (L r (t r)).val) == 63).map pMask)

lemma sixBits_bit (g : Fin 6 → ℕ) (k : ℕ) :
    (sixBits g).testBit k = true ↔ ∃ r, g r = k := by
  simp only [sixBits,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (((((h|h)|h)|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  · rintro ⟨r,h⟩; fin_cases r <;> simp_all

lemma tBits (g : Fin 6 → Fin 6) (hi : Function.Injective g) :
    sixBits (fun r => (g r).val) = 63 := by
  have he : sixBits (fun r => r.val) = 63 := by decide
  rw [← he]
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [sixBits_bit,sixBits_bit]
  constructor
  · rintro ⟨r,h⟩; exact ⟨g r,h⟩
  · rintro ⟨r,h⟩
    obtain ⟨s,hs⟩ := (Finite.surjective_of_injective hi) r
    exact ⟨s,by rw [hs,h]⟩

lemma overlapBits {i j : Fin 6} {t u : Fin 6 → Fin 6} (ht : t i = j) (hu : u i = j)
    (hn : ∀ r, r ≠ i → t r ≠ u r) :
    pMask t &&& pMask u = 1 <<< (6*i.val+j.val) := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [pMask,Nat.testBit_and,Bool.and_eq_true,sixBits_bit,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    have : r = s := by omega
    subst s
    have he : r = i := by by_contra h; exact hn r h (by omega)
    rw [he,ht] at hr; exact hr
  · intro he; exact ⟨⟨i,by rw [ht,he]⟩,⟨i,by rw [hu,he]⟩⟩

theorem test_good {L : Fin 6 → Fin 6 → Fin 6} {i j} (h : Good L i j) : test L i j = true := by
  obtain ⟨t, ht, hx, hc, hi⟩ := h
  have hm (a : Fin 4) : pMask (t a) ∈ ((ps i j).filter fun t =>
      sixBits (fun r => (L r (t r)).val) == 63).map pMask := by
    apply List.mem_map.mpr
    refine ⟨t a,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inPermF (ht a), by simp [hc]⟩,?_⟩,rfl⟩
    exact beq_iff_eq.mpr (tBits _ (hx a))
  have hn (a b : Fin 4) (hne : a ≠ b) : (pMask (t a) &&& pMask (t b) == 1 <<< (6*i.val+j.val)) = true :=
    beq_iff_eq.mpr (overlapBits (hc a) (hc b) (fun r hr he => hne (hi r hr he)))
  simp only [test,four,List.any_eq_true,Bool.and_eq_true]
  exact ⟨_,hm 0,_,hm 1,hn 0 1 (by decide),_,hm 2,⟨hn 0 2 (by decide),hn 1 2 (by decide)⟩,
    _,hm 3,⟨hn 0 3 (by decide),hn 1 3 (by decide)⟩,hn 2 3 (by decide)⟩
end Cap31
#print axioms Cap31.test_good
