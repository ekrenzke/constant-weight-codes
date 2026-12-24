import Rook24
namespace Rook
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

private def atoms (A : I → Word) (S T : Finset I) : Word :=
  univ.filter fun x => (∀ i ∈ S, x ∈ A i) ∧ (∀ i ∈ T, x ∉ A i)

private lemma peel (A : I → Word) (S T : Finset I) (i : I) :
    #(atoms A (insert i S) T) + #(atoms A S (insert i T)) = #(atoms A S T) := by
  have a : atoms A (insert i S) T = (atoms A S T).filter (· ∈ A i) := by
    ext x; simp [atoms]; tauto
  have b : atoms A S (insert i T) = (atoms A S T).filter (· ∉ A i) := by
    ext x; simp [atoms]; tauto
  rw [a,b,card_filter_add_card_filter_not]

private def sig (A : I → Word) (x : Y) := univ.filter fun i => x ∈ A i

private lemma sizeSig (A : I → Word) (S : Finset I) :
    Fintype.card {x // sig A x = S} = #(atoms A S Sᶜ) := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp only [atoms, mem_filter, mem_univ, true_and, mem_compl, Finset.ext_iff, sig]
  grind

theorem match24 (A B : I → Word)
    (h : ∀ S : Finset I, #{x | ∀ i ∈ S, x ∈ A i} = #{x | ∀ i ∈ S, x ∈ B i}) :
    ∃ e : Equiv.Perm Y, ∀ i, (A i).map e.toEmbedding = B i := by
  have n (S T : Finset I) : #(atoms A S T) = #(atoms B S T) := by
    induction T using Finset.induction_on generalizing S with
    | empty => simpa [atoms] using h S
    | @insert i T _ ih =>
      have := peel A S T i
      have := peel B S T i
      have := ih S
      have := ih (insert i S)
      omega
  let e (s : Finset I) : {x // sig A x = s} ≃ {x // sig B x = s} :=
    Fintype.equivOfCardEq (by rw [sizeSig,sizeSig,n])
  let f := Equiv.ofFiberEquiv e
  have hf (x : Y) : sig B (f x) = sig A x := (e _ ⟨x,rfl⟩).property
  refine ⟨f,?_⟩
  intro i
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  have hx : i ∈ sig B (f x) ↔ i ∈ sig A x := by rw [hf]
  simpa [sig] using hx.symm

#print axioms match24
end Rook
