import CWBounds

/-! Improved Johnson bound for triple packings with two exact divisions. -/

open Finset
namespace Tri

variable {P : Type} [DecidableEq P] [Fintype P]
variable {n k r m : ℕ} {C : Finset (Finset P)}

structure Pack (C : Finset (Finset P)) (n k r m : ℕ) : Prop where
  points : Fintype.card P = n
  pk : 0 < k
  nr : n = r*k+2
  mr : (n-1)*r = m*(k+1)
  size : ∀ A ∈ C, #A = k+2
  linear : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → #(A ∩ B) ≤ 2

def row (C : Finset (Finset P)) (i : P) := C.filter (i ∈ ·)
def pair (C : Finset (Finset P)) (i j : P) := row (row C i) j
def unc (C : Finset (Finset P)) (i j : P) := ((univ.erase i).erase j).filter (fun a => a ∉ (pair C i j).biUnion id)

omit [Fintype P] in
theorem mem_pair {i j : P} {A : Finset P} : A ∈ pair C i j ↔ (A ∈ C ∧ i ∈ A) ∧ j ∈ A := by
  simp [pair, row]

omit [Fintype P] in
theorem pair_symm (C : Finset (Finset P)) (i j : P) : pair C i j = pair C j i := by
  ext; simp [mem_pair,and_comm,and_left_comm]

namespace Pack
variable (p : Pack C n k r m) {i j a : P}
include p

theorem unc_card (h : i ≠ j) : #(unc C i j) + #(pair C i j)*k = n-2 := by
  let U := (univ.erase i).erase j
  have hu : #U = n-2 := by
    rw [show #U = _ from card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ,p.points]; omega
  have cov (a : P) (ha : a ∈ U) :
      (if a ∉ (pair C i j).biUnion id then 1 else 0) + #{A ∈ pair C i j | a ∈ A} = 1 := by
    have one : #{A ∈ pair C i j | a ∈ A} ≤ 1 := by
      apply card_le_one.mpr
      intro A hA B hB
      obtain ⟨hA,aA⟩ := mem_filter.mp hA
      obtain ⟨hB,aB⟩ := mem_filter.mp hB
      obtain ⟨⟨cA,iA⟩,jA⟩ := mem_pair.mp hA
      obtain ⟨⟨cB,iB⟩,jB⟩ := mem_pair.mp hB
      by_contra hn
      have sub : ({a,i,j} : Finset P) ⊆ A ∩ B := by
        simp [insert_subset_iff,aA,aB,iA,iB,jA,jB]
      have le := (card_le_card sub).trans (p.linear A cA B cB hn)
      simp only [U, mem_erase] at ha
      simp [ha.1,ha.2.1,h] at le
    split
    · rename_i hx
      have : #{A ∈ pair C i j | a ∈ A} = 0 := by
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        exact fun A hA => hx (mem_biUnion.mpr ⟨A,(mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      omega
    · rename_i hx
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp (not_not.mp hx)
      have := card_pos.mpr (show {A ∈ pair C i j | a ∈ A}.Nonempty from ⟨A,mem_filter.mpr ⟨hA,ha⟩⟩)
      omega
  have tot : ∑ a ∈ U, #{A ∈ pair C i j | a ∈ A} = #(pair C i j)*k := by
    have aux (a : P) : #{A ∈ pair C i j | a ∈ A} = ∑ A ∈ pair C i j, if a ∈ A then 1 else 0 := by simp
    simp only [aux]
    rw [sum_comm]
    calc
      _ = ∑ _A ∈ pair C i j, k := by
        apply sum_congr rfl
        intro A hA
        obtain ⟨⟨cA,iA⟩,jA⟩ := mem_pair.mp hA
        have inter : U ∩ A = (A.erase i).erase j := by ext; simp [U]
        rw [sum_boole,filter_mem_eq_inter,inter,card_erase_of_mem (mem_erase.mpr ⟨h.symm,jA⟩),
          card_erase_of_mem iA,p.size A cA]; simp
      _ = _ := by simp
  have eq := sum_congr rfl cov
  rw [sum_add_distrib,tot,sum_boole,sum_const,hu] at eq
  simpa [unc,U] using eq

theorem pair_le (h : i ≠ j) : #(pair C i j) ≤ r := by
  have := p.unc_card h
  rw [p.nr] at this
  exact Nat.le_of_mul_le_mul_right (by omega) p.pk

end Pack
end Tri
open Finset
namespace Tri
variable {P : Type} [DecidableEq P] [Fintype P]
variable {n k r m : ℕ} {C : Finset (Finset P)}

def e (C : Finset (Finset P)) (r : ℕ) (i j : P) := r - #(pair C i j)
def d (C : Finset (Finset P)) (m : ℕ) (i : P) := m - #(row C i)
def N (C : Finset (Finset P)) (r : ℕ) (i : P) := (univ.erase i).filter (fun j => 0 < e C r i j)
def S (C : Finset (Finset P)) (m : ℕ) := univ.filter (fun i => 0 < d C m i)

theorem mem_N {i j : P} : j ∈ N C r i ↔ j ≠ i ∧ 0 < e C r i j := by simp [N]
theorem mem_S {i : P} : i ∈ S C m ↔ 0 < d C m i := by simp [S]
theorem n_symm {i j : P} : j ∈ N C r i → i ∈ N C r j := by
  simp [mem_N,e,pair_symm C i j,ne_comm]

namespace Pack
variable (p : Pack C n k r m) {i j a : P}
include p

theorem unc_eq (h : i ≠ j) : #(unc C i j) = e C r i j * k := by
  have := p.unc_card h
  rw [p.nr] at this
  rw [e, Nat.sub_mul]
  omega

theorem unc_sub (hij : i ≠ j) : unc C i j ⊆ (N C r i).erase j := by
  intro a ha
  have hn : a ≠ j ∧ a ≠ i := by simp [unc] at ha; tauto
  have h' : j ∈ unc C i a := by
    simp [unc,mem_pair] at ha ⊢
    grind
  have := card_pos.mpr ⟨j,h'⟩
  rw [p.unc_eq hn.2.symm] at this
  exact mem_erase.mpr ⟨hn.1,mem_N.mpr ⟨hn.2,(Nat.pos_of_mul_pos_right this)⟩⟩

theorem weighted (i : P) : (∑ j ∈ N C r i, e C r i j) + #(row C i)*(k+1) = m*(k+1) := by
  have eq : ∑ j ∈ univ.erase i, #(pair C i j) = #(row C i)*(k+1) := by
    have aux (j : P) : #(pair C i j) = ∑ A ∈ row C i, if j ∈ A then 1 else 0 := by simp [pair,row]
    simp only [aux]
    rw [sum_comm]
    calc
      _ = ∑ _A ∈ row C i, (k+1) := by
        apply sum_congr rfl
        intro A hA
        obtain ⟨hc,hi⟩ := mem_filter.mp hA
        have he : univ.erase i ∩ A = A.erase i := by ext; simp
        simp [he,card_erase_of_mem hi,p.size A hc]
      _ = _ := by simp
  rw [← eq,← p.mr,N,sum_filter,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ univ.erase i, r := by
      apply sum_congr rfl
      intro j hj
      have := p.pair_le (mem_erase.mp hj).1.symm
      unfold e; split <;> omega
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,p.points,smul_eq_mul]

theorem row_le (i : P) : #(row C i) ≤ m :=
  Nat.le_of_mul_le_mul_right (by have := p.weighted i; omega) (by omega : 0 < k+1)

theorem wt (i : P) : ∑ j ∈ N C r i, e C r i j = d C m i * (k+1) := by
  rw [d,Nat.sub_mul]; have := p.weighted i; omega

theorem deg_le (i : P) : #(N C r i) ≤ d C m i * (k+1) := by
  rw [← p.wt]
  simpa using sum_le_sum (f := fun _ => 1) (g := e C r i) (s := N C r i) (fun j hj => (mem_N.mp hj).2 : ∀ j ∈ N C r i, 1 ≤ e C r i j)

theorem support {i j : P} (hj : j ∈ N C r i) : i ∈ S C m := by
  have h := (card_pos.mpr ⟨j,hj⟩).trans_le (p.deg_le i)
  exact mem_S.mpr (Nat.pos_of_mul_pos_right h)

theorem N_sub (i : P) : N C r i ⊆ (S C m).erase i :=
  fun _ hj => mem_erase.mpr ⟨(mem_N.mp hj).1,p.support (n_symm hj)⟩

theorem total : (∑ i, d C m i) + #C*(k+2) = n*m := by
  have eq : ∑ i, #(row C i) = #C*(k+2) := by
    have aux (i : P) : #(row C i) = ∑ A ∈ C, if i ∈ A then 1 else 0 := by simp [row]
    simp only [aux]
    rw [sum_comm]
    calc
      _ = ∑ _A ∈ C, (k+2) := sum_congr rfl (fun A hA => by simp [p.size A hA])
      _ = _ := by simp
  rw [← eq,← sum_add_distrib]
  calc
    _ = ∑ _ : P, m := sum_congr rfl (fun i _ => Nat.sub_add_cancel (p.row_le i))
    _ = _ := by simp [p.points]

end Pack
end Tri
open Finset
namespace Tri
variable {P : Type} [DecidableEq P] [Fintype P]
variable {n k r m : ℕ} {C : Finset (Finset P)}

namespace Pack
variable (p : Pack C n k r m) {i j a : P}
include p

omit p in
theorem d_sum : ∑ i ∈ S C m, d C m i = ∑ i, d C m i := by
  rw [S,sum_filter]
  exact sum_congr rfl (by intros; split <;> omega)

theorem d_sum_lb (h : j ∈ N C r i) :
    #(N C r i) + d C m i + d C m j ≤ (∑ a, d C m a) + 1 := by
  have hi := p.support h
  have hj := mem_erase.mpr ⟨(mem_N.mp h).1,p.support (n_symm h)⟩
  have hn := card_le_card (p.N_sub i)
  rw [card_erase_of_mem hi] at hn
  have hsum := sum_le_sum (s := ((S C m).erase i).erase j)
    (f := fun _ => 1) (g := d C m) (fun a ha => mem_S.mp (mem_erase.mp (mem_erase.mp ha).2).2)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hj,card_erase_of_mem hi] at hsum
  rw [← d_sum,← add_sum_erase _ _ hi,← add_sum_erase _ _ hj]
  omega

theorem two (hj : j ∈ N C r i) (h : 2 ≤ e C r i j) :
    2*k+1 ≤ #(N C r i) ∧ 2 ≤ d C m i := by
  have hn := card_le_card (p.unc_sub (mem_N.mp hj).1.symm)
  rw [p.unc_eq (mem_N.mp hj).1.symm,card_erase_of_mem hj] at hn
  have := Nat.mul_le_mul_right k h
  have := p.pk
  have hd := p.deg_le i
  refine ⟨by omega,?_⟩
  by_contra hh
  have hm := Nat.mul_le_mul_right (k+1) (show d C m i ≤ 1 by omega)
  omega

end Pack
end Tri
open Finset
namespace Tri
variable {P : Type} [DecidableEq P] [Fintype P]
variable {n k r m : ℕ} {C : Finset (Finset P)}

def B (C : Finset (Finset P)) (r : ℕ) (i : P) := insert i (N C r i)

theorem mem_B {i j : P} : j ∈ B C r i ↔ j = i ∨ j ∈ N C r i := mem_insert

theorem unc_rev (C : Finset (Finset P)) (i j : P) : unc C i j = unc C j i := by
  rw [unc,unc,pair_symm C i j,erase_right_comm]

omit [Fintype P] in
theorem e_rev (C : Finset (Finset P)) (r : ℕ) (i j : P) : e C r i j = e C r j i := by
  rw [e,e,pair_symm C i j]

theorem cycle {i j a : P} (hij : i ≠ j) (h : a ∈ unc C i j) : i ∈ unc C j a := by
  simp [unc,mem_pair] at h ⊢; grind

namespace Pack
variable (p : Pack C n k r m) {i j a : P}
include p

theorem simple_edge (hi : d C m i = 1) (hj : j ∈ N C r i) : e C r i j = 1 := by
  have := (mem_N.mp hj).2
  by_contra hh
  have := (p.two hj (by omega)).2
  omega

theorem N_card (hi : d C m i = 1) : #(N C r i) = k+1 := by
  have h := p.wt i
  rw [sum_congr rfl (fun j hj => p.simple_edge hi hj),sum_const,smul_eq_mul,mul_one,hi,one_mul] at h
  exact h

theorem B_sub (hi : i ∈ S C m) : B C r i ⊆ S C m :=
  insert_subset_iff.mpr ⟨hi,(p.N_sub i).trans (erase_subset _ _)⟩

theorem B_card (hi : d C m i = 1) : #(B C r i) = k+2 := by
  rw [B,card_insert_of_notMem (by simp [mem_N]),p.N_card hi]

theorem B_eq (hi : d C m i = 1) (hj : j ∈ N C r i) : B C r i = insert i (insert j (unc C i j)) := by
  have hu := eq_of_subset_of_card_le (p.unc_sub (mem_N.mp hj).1.symm) (by
    rw [p.unc_eq (mem_N.mp hj).1.symm,p.simple_edge hi hj,card_erase_of_mem hj,p.N_card hi]; omega)
  rw [B,hu,insert_erase hj]

theorem B_same (hi : d C m i = 1) (hl : d C m j = 1) (hj : j ∈ B C r i) : B C r j = B C r i := by
  rcases mem_B.mp hj with rfl|hj
  · rfl
  rw [p.B_eq hi hj,p.B_eq hl (n_symm hj),unc_rev C i j,insert_comm]

theorem high_deg (hi : 2 ≤ d C m i) : 2*k+1 ≤ #(N C r i) := by
  by_cases h : ∀ j ∈ N C r i, e C r i j = 1
  · have he := p.wt i
    rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_one] at he
    have := Nat.mul_le_mul_right (k+1) hi
    omega
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  exact (p.two hj (by have := (mem_N.mp hj).2; omega)).1

variable (hk : 2 ≤ k) (hs : (∑ a, d C m a) ≤ 3*k+4)
include hk hs

theorem e_small (hj : j ∈ N C r i) : e C r i j ≤ 2 := by
  by_contra hh
  have hn := card_le_card (p.unc_sub (mem_N.mp hj).1.symm)
  rw [p.unc_eq (mem_N.mp hj).1.symm,card_erase_of_mem hj] at hn
  have := Nat.mul_le_mul_right k (show 3 ≤ e C r i j by omega)
  have := (p.two hj (by omega)).2
  have := (p.two (n_symm hj) (by rw [e_rev]; omega)).2
  have := p.d_sum_lb hj
  have hle := p.deg_le i
  rw [show d C m i = 2 by omega] at hle
  omega

theorem e_le (hj : j ∈ N C r i) : e C r i j ≤ d C m j := by
  have := p.e_small hk hs hj
  by_contra hh
  have h : d C m j = 1 := by have := mem_S.mp (p.support (n_symm hj)); omega
  have he := p.simple_edge h (n_symm hj)
  rw [e_rev] at he
  omega

theorem d_small (i : P) : d C m i ≤ 2 := by
  by_contra hh
  have le := sum_le_sum (s := N C r i) (fun _ hj => p.e_le hk hs hj)
  rw [p.wt] at le
  have h := le.trans (sum_le_sum_of_subset (p.N_sub i))
  have hi := mem_S.mpr (show 0 < d C m i by omega)
  rw [← d_sum,← add_sum_erase _ _ hi] at hs
  have := Nat.mul_le_mul_right (k+1) (show 3 ≤ d C m i by omega)
  omega
end Pack
end Tri
open Finset
namespace Tri
variable {P : Type} [DecidableEq P] [Fintype P]
variable {n k r m : ℕ} {C : Finset (Finset P)}

def L (C : Finset (Finset P)) (m : ℕ) := univ.filter (fun i => d C m i = 1)

theorem mem_L {i : P} : i ∈ L C m ↔ d C m i = 1 := by simp [L]

namespace Pack
variable (p : Pack C n k r m) {i j a : P} (hs : (∑ a, d C m a) ≤ 3*k+4)
include p hs

theorem high_low (hi : 2 ≤ d C m i) (hj : d C m j = 1) : j ∈ N C r i := by
  by_contra hn
  let f (a : P) := if a ∈ N C r i then 1 else 0
  let g (a : P) := if a ∈ B C r j then 1 else 0
  have hit (a : P) : f a + g a + (if a = i then 2 else 0) ≤ d C m a := by
    unfold f g
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    all_goals try subst a
    all_goals try exact False.elim ((mem_N.mp h1).1 rfl)
    · have hp := mem_S.mp (p.support (n_symm h1))
      by_contra hh
      have he := p.B_same hj (show d C m a = 1 by omega) h2
      have : i ∈ B C r j := by rw [← he]; exact mem_B.mpr (.inr (n_symm h1))
      rcases mem_B.mp this with rfl|h
      · omega
      exact hn (n_symm h)
    · have := mem_S.mp (p.support (n_symm h1)); omega
    · rcases mem_B.mp h5 with rfl|h
      · omega
      exact False.elim (hn (n_symm h))
    · have := mem_S.mp (p.B_sub (mem_S.mpr (by omega : 0 < d C m j)) h5); omega
    all_goals omega
  have h := (sum_le_sum (s := univ) (fun a _ => hit a)).trans hs
  simp only [f,g,sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,sum_ite_eq',mem_univ,ite_true,Nat.cast_id] at h
  rw [p.B_card hj] at h
  have := p.high_deg hi
  omega

theorem many_low (hi : 2 ≤ d C m i) : k+1 ≤ #(L C m) := by
  have ge := p.high_deg hi
  have hbi := card_le_card (p.N_sub i)
  rw [card_erase_of_mem (mem_S.mpr (by omega : 0 < d C m i))] at hbi
  have hit (a : P) : (if a ∈ S C m then 2 else 0) ≤ d C m a + (if a ∈ L C m then 1 else 0) := by
    split_ifs with h1 h2 h3
    · have := mem_L.mp h2; omega
    · have := mem_S.mp h1
      have h : d C m a ≠ 1 := fun he => h2 (mem_L.mpr he)
      omega
    all_goals omega
  have h := sum_le_sum (s := univ) (fun a _ => hit a)
  rw [sum_add_distrib,← sum_filter] at h
  simp at h
  have := p.pk
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < #(L C m))
  have hl := mem_L.mp hj
  have sub : S C m ⊆ B C r j ∪ (L C m).erase j := by
    intro a ha
    by_cases hj : a = j
    · subst a; exact mem_union_left _ (mem_insert_self _ _)
    have := mem_S.mp ha
    by_cases hl' : d C m a = 1
    · exact mem_union_right _ (mem_erase.mpr ⟨hj,mem_L.mpr hl'⟩)
    exact mem_union_left _ (mem_B.mpr (.inr (n_symm (p.high_low hs (by omega : 2 ≤ d C m a) hl))))
  have h' := (card_le_card sub).trans (card_union_le _ _)
  rw [p.B_card hl,card_erase_of_mem hj] at h'
  omega

theorem high_edge (hi : 2 ≤ d C m i) (hj : 2 ≤ d C m j) (hn : i ≠ j) : 2 ≤ e C r i j := by
  have sub : L C m ⊆ unc C i j := by
    intro a ha
    have hl := mem_L.mp ha
    have h1 := n_symm (p.high_low hs hi hl)
    have h2 := n_symm (p.high_low hs hj hl)
    have hb := mem_B.mpr (.inr h2)
    rw [p.B_eq hl h1,mem_insert,mem_insert] at hb
    exact cycle (mem_N.mp h1).1.symm ((hb.resolve_left (mem_N.mp h2).1).resolve_left hn.symm)
  have le := (p.many_low hs hi).trans (card_le_card sub)
  rw [p.unc_eq hn] at le
  by_contra hh
  have := Nat.mul_le_mul_right k (show e C r i j ≤ 1 by omega)
  omega

theorem high_total (hk : 2 ≤ k) (hi : 2 ≤ d C m i) : (∑ a, d C m a) = 2*(k+2) := by
  have eq : ∀ j ∈ (S C m).erase i, j ∈ N C r i ∧ e C r i j = d C m j := by
    intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have := mem_S.mp hj
    by_cases hl : d C m j = 1
    · have e1 := p.high_low hs hi hl
      exact ⟨e1,by rw [e_rev,p.simple_edge hl (n_symm e1),hl]⟩
    have := p.high_edge hs hi (by omega : 2 ≤ d C m j) hn.symm
    have hj' := mem_N.mpr ⟨hn,(by omega : 0 < e C r i j)⟩
    have := p.e_le hk hs hj'
    have := p.d_small hk hs j
    exact ⟨hj',by omega⟩
  have he := Subset.antisymm (p.N_sub i) (fun j hj => (eq j hj).1)
  have hw := p.wt i
  rw [he,sum_congr rfl (fun j hj => (eq j hj).2),show d C m i = 2 by have := p.d_small hk hs i; omega] at hw
  rw [← d_sum,← add_sum_erase _ _ (mem_S.mpr (by omega : 0 < d C m i))]
  have := p.d_small hk hs i
  rw [hw]
  omega
end Pack
end Tri
open Finset
namespace Tri.Pack
variable {P : Type} [DecidableEq P] [Fintype P]
variable {n k r m : ℕ} {C : Finset (Finset P)}

theorem div_gap (p : Pack C n k r m) (hk : 2 ≤ k) (hs : (∑ a, d C m a) ≤ 3*k+4) :
    (k+2) ∣ (∑ a, d C m a) := by
  by_cases h : ∃ i, 2 ≤ d C m i
  · obtain ⟨i,hi⟩ := h
    rw [p.high_total hs hk hi]; simp
  push Not at h
  have low (i : P) (hi : i ∈ S C m) : d C m i = 1 := by
    have := mem_S.mp hi; have := h i; omega
  let F := (S C m).image (B C r)
  have he : S C m = F.biUnion id := by
    ext i
    rw [mem_biUnion]
    constructor
    · intro hi
      exact ⟨B C r i,mem_image_of_mem _ hi,mem_insert_self _ _⟩
    · rintro ⟨U,hU,h⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hU
      exact p.B_sub hj h
  have hd : Set.PairwiseDisjoint (↑F : Set (Finset P)) id := by
    intro U hu V hv hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    apply disjoint_left.mpr
    intro a h1 h2
    have hl := low a (p.B_sub hi h1)
    exact hn ((p.B_same (low i hi) hl h1).symm.trans (p.B_same (low j hj) hl h2))
  have size (U) (hU : U ∈ F) : #(id U) = k+2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    exact p.B_card (low i hi)
  rw [← d_sum,sum_congr rfl low,sum_const,smul_eq_mul,mul_one,he,card_biUnion hd,sum_congr rfl size,sum_const,smul_eq_mul]
  exact dvd_mul_left _ _
end Tri.Pack
open Finset Tri

namespace LiftTri

def Bound (n w k b : ℕ) := ∀ {P : Type} [DecidableEq P] [Fintype P], Fintype.card P = n →
  ∀ C : Finset (Finset P), (∀ A ∈ C, #A = w) →
    (∀ A ∈ C, ∀ B ∈ C, A ≠ B → #(A ∩ B) + k ≤ w) → #C ≤ b

theorem cw {n w k b : ℕ} (h : Bound n w k b) : CWBounds.UpperBound n (2*k) w b := by
  intro C code
  apply h (Fintype.card_fin _) C code.1
  intro A ha B hb hn
  have := code.1 A ha; have := code.1 B hb; have := code.2 A ha B hb hn
  have := card_union_le (A \ B) (B \ A)
  have := card_sdiff_add_card_inter A B
  have he := card_sdiff_add_card_inter B A
  rw [inter_comm] at he
  omega

theorem step {n w k b : ℕ} (h : Bound n w k b) : Bound (n+1) (w+1) k ((n+1)*b/(w+1)) := by
  intro P d f hn C size linear
  have one (i : P) : #{A ∈ C | i ∈ A} ≤ b := by
    let Q := {j : P // j ≠ i}
    have hQ : Fintype.card Q = n := by
      simp [Q,Ne,Fintype.card_subtype_compl,hn]
    let S := C.filter (i ∈ ·)
    let r := Finset.subtype (fun j => j ≠ i)
    have hc (A : Finset P) (ha : i ∈ A) : #(r A) = #A - 1 := by
      have he : A.filter (fun j => j ≠ i) = A.erase i := by ext; simp [and_comm]
      rw [show #(r A) = _ from card_subtype _ _,he,card_erase_of_mem ha]
    have inj : Set.InjOn r ↑S := by
      intro A hA B hB he
      ext j
      by_cases hj : j = i
      · subst j; exact iff_of_true (mem_filter.mp hA).2 (mem_filter.mp hB).2
      simpa [r] using (show (⟨j,hj⟩ : Q) ∈ r A ↔ (⟨j,hj⟩ : Q) ∈ r B by rw [he])
    change #S ≤ b
    rw [← card_image_of_injOn inj]
    apply h hQ
    · intro a ha
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨hA,hi⟩ := mem_filter.mp hA
      rw [hc A hi,size A hA]; omega
    · intro a ha a' ha' hn
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha'
      obtain ⟨hA,hi⟩ := mem_filter.mp hA
      obtain ⟨hB,hj⟩ := mem_filter.mp hB
      have hi' := mem_inter.mpr ⟨hi,hj⟩
      have he : r A ∩ r B = r (A ∩ B) := by ext; simp [r]
      rw [he,hc _ hi']
      have := linear A hA B hB (fun he => hn (congrArg r he))
      have := card_pos.mpr ⟨i,hi'⟩
      omega
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  calc
    _ = ∑ A ∈ C, ∑ i : P, if i ∈ A then 1 else 0 := by simp [sum_congr rfl (fun A hA => size A hA)]
    _ = ∑ i : P, #{A ∈ C | i ∈ A} := by rw [sum_comm]; simp
    _ ≤ ∑ _ : P, b := sum_le_sum (fun i _ => one i)
    _ = _ := by simp [hn]

end LiftTri

open Finset Tri LiftTri

theorem base : Bound 62 7 5 1077 := by
  intro P inst f hn C size linear
  have p : Pack C 62 5 12 122 := by
    refine ⟨hn, by decide, rfl, rfl, size, ?_⟩
    intro A ha B hb h
    have := linear A ha B hb h
    omega
  by_contra h
  have ht := p.total
  have := p.div_gap (by omega) (by omega)
  omega

theorem solution : CWBounds.UpperBound 63 10 8 8481 := cw (step base)
