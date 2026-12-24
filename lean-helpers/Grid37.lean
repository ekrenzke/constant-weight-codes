import Base37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)
structure Cluster where
  K : Pt → Line
  m : Pt → Pt
  mem : ∀ i ∈ P.U, i ∈ K i
  sub : ∀ i ∈ P.U, K i ⊆ P.U
  const : ∀ i ∈ P.U, ∀ j ∈ K i, K j = K i
  size : ∀ i ∈ P.U, #(K i) = 6
  mate : ∀ i ∈ P.U, m i ∈ P.U
  invol : ∀ i ∈ P.U, m (m i) = i
  out : ∀ i ∈ P.U, m i ∉ K i
  gap : ∀ i ∈ P.U, extra P.C i = insert (m i) (K i)
structure Groups where
  r : Pt → Fin 7
  uniq : ∀ i ∈ P.U, ∀ x ∈ extra P.C i, ∀ y ∈ extra P.C i, r x = r y → x = y
  num : #(rogue P.C) = 30
  sub : ∀ A ∈ rogue P.C, A ⊆ P.U
  inj : ∀ A ∈ rogue P.C, ∀ x ∈ A, ∀ y ∈ A, r x = r y → x = y
  disj : ∀ A ∈ rogue P.C, ∃ B ∈ rogue P.C, #(A ∩ B) = 0
  deg1 : ∀ i ∈ P.U, defect P.C i = 1
  size : #P.U = 42
