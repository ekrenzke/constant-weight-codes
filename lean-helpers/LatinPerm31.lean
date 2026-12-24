import Latin31
namespace Cap31

def perms : List (List (Fin 6)) := (List.finRange 6).permutations'

theorem inPerms {f : Fin 6 → Fin 6} (hf : Function.Injective f) : List.ofFn f ∈ perms := by
  have hs := (Finite.injective_iff_surjective.mp hf)
  have he : List.ofFn f = (List.finRange 6).map f := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]; rfl
  rw [he, perms]
  apply List.mem_permutations'.mpr
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hf) (List.nodup_finRange _)]
  intro i; simp [hs i]

theorem inPermF {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    f ∈ perms.map (fun p (i : Fin 6) => p[i.val]?.getD 0) := by
  refine List.mem_map.mpr ⟨_, inPerms hf, ?_⟩
  funext i
  fin_cases i <;> rfl

#print axioms inPerms
#print axioms inPermF
end Cap31
