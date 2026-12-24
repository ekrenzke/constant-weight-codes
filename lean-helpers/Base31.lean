import Energy42
namespace Cap31
open ExtendPlane Finset
abbrev Pt := Fin 43
abbrev Line := Finset Pt
structure State where
  C : Finset Line
  o : Pt
  ho : ∀ A ∈ C, o ∉ A
  pack : Pack C
  size : #C = 31

namespace State
variable (P : State)

def H : Line := {i ∈ (univ : Finset Pt) | defect P.C i = 1}
def grp (i : Pt) : Line := extra P.C i ∩ P.H
def groups := P.H.image P.grp
def g : ℤ := #P.groups
def n (A : Line) : ℤ := #(A ∩ P.H)
def clean : Finset Line := {G ∈ P.groups | ∀ i ∈ G, risk P.C i = 0}
def sp : ℤ := mass P.C P.o
def R : ℤ := ∑ i ∈ P.H, risk P.C i

theorem hn : Fintype.card Pt = 43 := by simp [Pt]
theorem hd (i : Pt) : i ∈ P.H ↔ defect P.C i = 1 := by simp [H]
theorem degH {i : Pt} (hi : i ∈ P.H) : deg P.C i = 6 := by
  rw [P.hd] at hi; unfold defect at hi; omega
theorem ge (i : Pt) : 1 ≤ defect P.C i := ge_one hn P.pack P.o P.ho i
theorem od : defect P.C P.o = 7 := empty_deg P.o P.ho
theorem onH : P.o ∉ P.H := by rw [P.hd,P.od]; decide
theorem oX (i : Pt) : P.o ∈ extra P.C i := spare P.o P.ho i
theorem X7 {i : Pt} (hi : i ∈ P.H) : #(extra P.C i) = 7 := by
  have := extra_size hn P.pack i; rw [P.degH hi] at this; omega
theorem Xsum {i : Pt} (hi : i ∈ P.H) :
    ∑ j ∈ extra P.C i, defect P.C j + risk P.C i = 18 := by
  have := risk_eq hn P.pack i
  rw [P.size,P.degH hi,(P.hd i).mp hi] at this; omega
theorem self {i : Pt} (hi : i ∈ P.H) : i ∈ P.grp i := mem_inter.mpr ⟨self_extra i,hi⟩
theorem gm {i : Pt} (hi : i ∈ P.H) : P.grp i ∈ P.groups := mem_image_of_mem _ hi
theorem nlow {A : Line} (ha : A ∈ P.C) : 2 ≤ P.n A + miss P.C A := by
  have s (i) (_ : i ∈ A) : 2 ≤ defect P.C i + if i ∈ P.H then (1:ℤ) else 0 := by
    simp only [P.hd]; have := P.ge i; split <;> omega
  have t := sum_le_sum s
  rw [sum_const,nsmul_eq_mul,P.pack.w _ ha,sum_add_distrib,line P.pack ha,P.size,← count,filter_mem_eq_inter] at t
  unfold n; omega
end State
end Cap31
