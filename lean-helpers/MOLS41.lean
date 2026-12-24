import TDChecks41
/- Two Latin squares are encoded by the permutations tracing each symbol
through the rows. Orthogonality makes each pair from opposite families
meet at most once, hence exactly once (hits). Renaming columns reduces
f₀ to the identity. Simultaneous conjugation then reduces f₁ to one of
the four derangement representatives from Search33. -/
namespace P41
open P33.C TD
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem zero_and (x y : Perm) (d : ∀ v, x v ≠ y v) : code x &&& code y = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,code_spec,code_spec]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨⟨u,rfl⟩,v,e⟩
  obtain ⟨rfl,h⟩ := Prod.mk.inj (pos_inj e)
  exact d _ h.symm

def Dis (f : V → Perm) := ∀ i j, i ≠ j → ∀ x, f i x ≠ f j x

theorem covers {f : V → Perm} (hf : Dis f) (x : V) : Function.Surjective fun i => f i x := by
  apply Finite.surjective_of_injective
  intro i j he; by_contra hn; exact hf i j hn x he

theorem hits {f : V → Perm} (hf : Dis f) (y : Perm)
    (h : ∀ i x z, f i x = y x → f i z = y z → x = z) (i : V) :
    once (code (f i)) (code y) = true := by
  choose k hk using fun x => covers hf x (y x)
  have hin : Function.Injective k := by
    intro x z e; exact h (k x) x z (hk x) (e.symm ▸ hk z)
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective hin i
  obtain ⟨a,b⟩ := code_fits (h (k x))
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr fun e => b e x (hk x),a⟩

theorem graph_reps (x : Perm) : graph x ∈ reps := by
  refine List.mem_map.mpr ⟨_,List.mem_permutations'.mpr ?_,rfl⟩
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map x.injective) (List.nodup_finRange _)]
  intro i; simp [x.surjective i]

theorem TDreduce (f g : V → Perm) (hf : Dis f) (hg : Dis g)
    (cross : ∀ i j x y, f i x = g j x → f i y = g j y → x = y)
    (h0 : f 0 = Equiv.refl V) (hc : checkTD (code (f 1)) = true) : False := by
  let q := code (f 1)
  choose a ha using covers hf 0
  choose b hb using covers hg 0
  let v (j : ℕ) := (⟨j%6, Nat.mod_lt _ (by decide)⟩ : V)
  let F (j : ℕ) := f (a (v j))
  let G (j : ℕ) := g (b (v j))
  let w (t : Tag) := (t.1,code (if t.1 then G t.2 else F t.2))
  have bit (x : Perm) (j : ℕ) (hj : j < 6) (hx : x 0 = v j) : (code x).testBit j = true := by
    exact (code_spec _ _).mpr ⟨0,by simp [hx,v,pos,Nat.mod_eq_of_lt hj]⟩
  have lt (t : Tag) (ht : t ∈ tags q) : t.2 < 6 := by
    simp [tags] at ht; grind
  refine test_sound (candidates q) (tags q) ?_ w ?_ ?_ hc
  · simp [tags,List.nodup_append]
    constructor <;> apply List.Nodup.map (by intro i j e; exact (Prod.mk.inj e).2)
    · exact List.nodup_range.filter _
    exact List.nodup_range
  · rintro ⟨s,j⟩ ht
    have hj : j < 6 := lt _ ht
    cases s
    · have hbit := bit (F j) j hj (ha _)
      have hn : a (v j) ≠ 0 := by
        intro e; simp [F,e,h0] at hbit
        simp [tags,idc,hbit] at ht
      have hn' : a (v j) ≠ 1 := by
        intro e; simp [F,e] at hbit
        simp [tags,q,hbit] at ht
      have der : ∀ z, F j z ≠ z := by simpa [h0] using hf _ _ hn
      refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨code (F j),List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨_,in_ders der,rfl⟩,beq_iff_eq.mpr (zero_and _ _ (hf _ _ hn'.symm))⟩,rfl⟩),?_⟩
      simp [has,w,hbit]
    · have hbit := bit (G j) j hj (hb _)
      have he := hits hf (G j) (fun i => cross i (b (v j)))
      refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨code (G j),List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨_,graph_reps _,rfl⟩,Bool.and_eq_true_iff.mpr ⟨?_,he 1⟩⟩,rfl⟩),?_⟩
      · unfold idc; rw [←h0]
        exact he 0
      simp [has,w,hbit]
  · rintro ⟨s,i⟩ hi ⟨t,j⟩ hj hn
    have vi : (v i).val = i := Nat.mod_eq_of_lt (lt _ hi)
    have vj : (v j).val = j := Nat.mod_eq_of_lt (lt _ hj)
    cases s <;> cases t <;> simp [link,w]
    · apply zero_and; apply hf; intro e
      have he := (ha (v i)).symm.trans ((congrArg (fun k => f k 0) e).trans (ha (v j)))
      grind
    · exact (code_fits (cross _ _)).1
    · exact (code_fits (fun x y h k => cross _ _ x y h.symm k.symm)).1
    · apply zero_and; apply hg; intro e
      have he := (hb (v i)).symm.trans ((congrArg (fun k => g k 0) e).trans (hb (v j)))
      grind

theorem noMOLS (f g : Fin 6 → Equiv.Perm (Fin 6))
    (hf : ∀ i j, i ≠ j → ∀ x, f i x ≠ f j x)
    (hg : ∀ i j, i ≠ j → ∀ x, g i x ≠ g j x)
    (cross : ∀ i j x y, f i x = g j x → f i y = g j y → x = y) : False := by
  let R (x : Perm) := x.trans (f 0).symm
  obtain ⟨p,hp⟩ := norm (R (f 1)) (by
    intro z he; exact hf 1 0 (by decide) z ((f 0).symm_apply_eq.mp he))
  let H (x : Perm) := relabel p (R x)
  have eq {x y : Perm} {z : V} (h : H x z = H y z) : x (p.symm z) = y (p.symm z) :=
    (f 0).symm.injective (p.injective h)
  refine TDreduce (fun i => H (f i)) (fun i => H (g i)) ?_ ?_ ?_ ?_ (checked _ hp)
  · exact fun i j hn z e => hf i j hn _ (eq e)
  · exact fun i j hn z e => hg i j hn _ (eq e)
  · exact fun i j x y e d => p.symm.injective (cross i j _ _ (eq e) (eq d))
  ext z; simp [H,R,relabel_apply]
end P41
#print axioms P41.noMOLS
