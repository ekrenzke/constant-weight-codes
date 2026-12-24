import Perm50
import Arc50

namespace Pack50
open Finset
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
namespace ArcLabel

omit [Fintype I] [DecidableEq I] in
lemma onehot (A : I → G → ℤ) (hr : ∀ i, ∑ a, A i a = 1)
    (hb : ∀ i a, A i a = 0 ∨ A i a = 1) : ∃ f : I → G, ∀ i a, A i a = δ (f i) a := by
  have one (i : I) : ∃ x, ∀ a, A i a = δ x a := by
    have h1 : (univ.filter fun a => A i a = 1).card = 1 := by
      have hh := hr i
      have eq (a : G) : A i a = if A i a = 1 then 1 else 0 := by
        rcases hb i a with h|h <;> simp [h]
      rw [sum_congr rfl (fun a _ => eq a), sum_boole] at hh
      exact_mod_cast hh
    obtain ⟨x,hx⟩ := card_eq_one.mp h1
    refine ⟨x,fun a => ?_⟩
    have ha : A i a = 1 ↔ a = x := by
      have he := congrArg (fun s => a ∈ s) hx
      simpa using he
    unfold δ
    split_ifs with h
    · exact ha.mpr h.symm
    · exact (hb i a).resolve_right (mt ha.mp (Ne.symm h))
  choose f hf using one
  exact ⟨f,hf⟩

omit [Fintype G] in
lemma coord {x y : G} (h : ∀ a, δ x a = δ y a) : x = y := by
  by_contra bad
  simpa [δ,bad] using h y

lemma deltaDot (x y : G) : ∑ a, δ x a * δ y a = δ x y := by
  simp [δ]

omit [DecidableEq I] in
lemma relabel (M N : I → G → ℤ) (τ : Equiv.Perm I) (e : G ≃ Fin 7)
    (hs : ∀ i, τ (τ i) = i) (hm : ∀ i a, M (τ i) a = N i a)
    (hr : ∀ i, ∑ a, M i a = 1) (hb : ∀ i a, M i a = 0 ∨ M i a = 1)
    (hr' : ∀ i, ∑ a, N i a = 1) (hb' : ∀ i a, N i a = 0 ∨ N i a = 1)
    (hp : ∀ a b, ∑ i, M i a * N i b = 1 - δ a b) :
    ∃ f : I → Fin 7 × Fin 7,
    (∀ i a, M i a = δ (f i).1 (e a)) ∧ (∀ i a, N i a = δ (f i).2 (e a)) ∧
    (∀ i, f (τ i) = (f i).swap) ∧ Function.Injective f ∧ (∀ i, (f i).1 ≠ (f i).2) ∧
    (∀ a b, a ≠ b → ∃ i, f i = (a,b)) := by
  obtain ⟨u, hu⟩ := onehot M hr hb
  obtain ⟨v, hv⟩ := onehot N hr' hb'
  let f := fun i => (e (u i),e (v i))
  have eq (a b : Fin 7) : (univ.filter fun i => f i = (a,b)).card = if a = b then 0 else 1 := by
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    have he := hp a b
    have key (i : I) : M i a * N i b = if f i = (e a,e b) then 1 else 0 := by
      simp only [f,hu,hv,δ,Prod.mk.injEq,Equiv.apply_eq_iff_eq]
      split_ifs <;> simp_all only [zero_mul,one_mul,mul_zero,and_self,not_true_eq_false]
    rw [sum_congr rfl (fun i _ => key i),sum_boole] at he
    by_cases h : a = b
    · simp [δ,h] at he ⊢; exact he
    · simp [δ,h] at he ⊢; exact he
  have hvu (i : I) : u (τ i) = v i := coord fun a => by rw [← hu,← hv,hm]
  have hne (i : I) : (f i).1 ≠ (f i).2 := by
    intro h
    have ht := eq (f i).1 (f i).2
    rw [ite_eq_left h,card_eq_zero] at ht
    have hi : i ∈ univ.filter (fun j => f j = ((f i).1,(f i).2)) := by simp
    simp [ht] at hi
  refine ⟨f,fun i a => by simp [hu,f,δ],fun i a => by simp [hv,f,δ],?_,?_,hne,?_⟩
  · intro i
    simp only [f,Prod.swap_prod_mk,hvu]
    rw [← hvu (τ i),hs]
  · intro i j h
    have ht := eq (f i).1 (f i).2
    rw [ite_eq_right (hne i)] at ht
    obtain ⟨x,hx⟩ := card_eq_one.mp ht
    have hh (z) : f z = f i ↔ z = x := by
      have he := congrArg (fun s => z ∈ s) hx
      simpa using he
    exact ((hh i).mp rfl).trans ((hh j).mp h.symm).symm
  · intro a b hab
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter (fun i => f i = (a,b))).card by rw [eq,ite_eq_right hab]; decide)
    exact ⟨i,(mem_filter.mp hi).2⟩

lemma slice {A B : Type} [DecidableEq B] (f : A → B) (hf : Function.Injective f)
    (s : Finset A) (p : B → Prop) [DecidablePred p] :
    ((s.image f).filter p).card = (s.filter fun a => p (f a)).card := by
  rw [filter_image,card_image_of_injective _ hf]

lemma count {A : Type} [Fintype A] (g : A → ℤ) (hg : ∀ i, g i = 0 ∨ g i = 1)
    (f : A → Fin 7) (a : Fin 7) :
    (((univ.filter fun i => g i = 1).filter fun i => f i = a).card : ℤ) = ∑ i, g i * δ (f i) a := by
  rw [filter_filter,← sum_boole]
  apply sum_congr rfl
  intro i _
  rcases hg i with h|h <;> simp [h,δ]

lemma overlap {A : Type} [Fintype A] [DecidableEq A] (g h : A → ℤ)
    (hg : ∀ i, g i = 0 ∨ g i = 1) (hh : ∀ i, h i = 0 ∨ h i = 1) :
    (((univ.filter fun i => g i = 1) ∩ (univ.filter fun i => h i = 1)).card : ℤ) = ∑ i, g i * h i := by
  rw [show (univ.filter fun i => g i = 1) ∩ (univ.filter fun i => h i = 1) =
      univ.filter (fun i => g i = 1 ∧ h i = 1) by ext; simp,← sum_boole]
  apply sum_congr rfl
  intro i _
  rcases hg i with u|u <;> rcases hh i with v|v <;> simp [u,v]

lemma axis {A : Type} [Fintype A] (g : A → ℤ) (hg : ∀ i, g i = 0 ∨ g i = 1)
    (f : A → Fin 7 × Fin 7) (hf : Function.Injective f) (t : Fin 7 × Fin 7 → Fin 7)
    (a b : Fin 7) (h : ∑ i, g i * δ (t (f i)) a = 1 - δ b a) :
    ((((univ.filter fun i => g i = 1).image f).filter fun x => t x = a).card) =
      if a = b then 0 else 1 := by
  rw [slice _ hf]
  have hh := (count g hg (fun i => t (f i)) a).trans h
  by_cases ab : a = b
  · simp [δ,ab] at hh ⊢; exact hh
  · simp [δ,ab,Ne.symm ab] at hh ⊢; exact hh

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
lemma sameAxis {M : I → G → ℤ} {e : G ≃ Fin 7} {f : I → Fin 7}
    (hf : ∀ i a, M i a = δ (f i) (e a)) (i j : I) :
    ∑ a, M i a * M j a = δ (f i) (f j) := by
  simp_rw [hf]
  exact (Equiv.sum_comp e (fun b => δ (f i) b * δ (f j) b)).trans (deltaDot _ _)

end ArcLabel
open ArcLabel
variable {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ}

theorem Model.toArc (D : Model σ U V W) : Nonempty ArcSystem := by
  obtain ⟨τ,_,hs,hp,hw⟩ := D.dualPerm
  let e := Fintype.equivFinOfCardEq D.gx
  obtain ⟨f,hu,hv,hf,fi,fn,fs⟩ := relabel U V σ e D.ss (fun i a => (D.mv i a).symm)
    D.ur D.ub D.vr D.vb D.uv
  obtain ⟨g,hm,hn,hg,gi,gn,_⟩ := relabel _ _ τ e hs (fun i a => (hp i a).symm) D.pr D.pb D.qr D.qb D.pq
  have pos : 0 < Fintype.card I := by rw [D.fi]; decide
  have : Nonempty I := Fintype.card_pos_iff.mp pos
  let z (i j : Fin 7) := Function.invFun f (i,j)
  have hz {i j : Fin 7} (hij : i ≠ j) : f (z i j) = (i,j) :=
    Function.invFun_eq (fs _ _ hij)
  let s (i : I) := univ.filter fun k => W i k = 1
  let R (i j : Fin 7) := (s (z i j)).image g
  have rev {i j a b : Fin 7} (hij : i ≠ j) (h : (a,b) ∈ R i j) : (b,a) ∈ R j i := by
    obtain ⟨k,hk,rfl'⟩ := mem_image.mp h
    have hi : z j i = σ (z i j) := fi (by rw [hz hij.symm,hf,hz hij];rfl)
    refine mem_image.mpr ⟨τ k,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [hg,rfl'];rfl⟩
    rw [hi,hw];exact (mem_filter.mp hk).2
  refine ⟨R,?_,?_,?_,fun hij _ _ => ⟨rev hij,rev hij.symm⟩,?_⟩
  · intro i j hij a
    obtain ⟨a,rfl⟩ := e.surjective a
    apply axis _ (D.wb _) g gi Prod.fst
    have h := D.wp (z i j) a
    simp_rw [hm,hu,hz hij] at h
    exact h
  · intro i j hij a
    obtain ⟨a,rfl⟩ := e.surjective a
    apply axis _ (D.wb _) g gi Prod.snd
    have h := D.wq (z i j) a
    simp_rw [hn,hv,hz hij] at h
    exact h
  · intro i j hij a b h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    have hne := gn k
    rw [hk] at hne
    exact hne
  · intro i j k l hij hkl hne
    have hz' : z i j ≠ z k l := fun h => hne (by rw [← hz hij,← hz hkl,h])
    have hs' : σ (z i j) = z k l ↔ i = l ∧ j = k := by
      rw [← fi.eq_iff,hf,hz hij,hz hkl,Prod.swap_prod_mk,Prod.mk.injEq,and_comm]
    have hh := D.ww (z i j) (z k l)
    rw [sameAxis (f:=fun i => (f i).1) hu,sameAxis (f:=fun i => (f i).2) hv,hz hij,hz hkl] at hh
    unfold R
    rw [← image_inter _ _ gi,card_image_of_injective _ gi]
    have he := (overlap _ _ (D.wb _) (D.wb _)).trans hh
    simp only [δ,hz',hs'] at he
    change ((s (z i j) ∩ s (z k l)).card : ℤ) = _ at he
    split_ifs at * <;> omega
end Pack50
