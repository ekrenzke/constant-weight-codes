import Mass29
import Out29
import Corr29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000
namespace Core
variable {C : Fam} {x y : P} {u v s t : Word}

theorem bound (o : One C x) (u v : Word) (a : Duo C u v) (y : P) (yu : y ∈ u)
    (hy : loss C y = 1) : L C y ≤ 2 := by
  obtain ⟨_,_,c,h⟩ := outs o hy a yu
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (N C y \ (u ∪ v)).card)
  have d := cut o y z a.hv (fun e => (mem_sdiff.mp hz).2 (mem_union_right u e))
  rw [sumF, budget o hy] at d
  linarith [lower o a yu,(h z hz).2]

theorem lost {M R v : Word} (m : (M ∩ v).card = 4) (r : (R ∩ v).card = 2)
    (d : (M \ R).card ≤ 2) : (M \ R).card = 2 ∧ M \ R ⊆ v := by
  have i : M ∩ v ⊆ (R ∩ v) ∪ ((M \ R) ∩ v) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    by_cases e : z ∈ R
    · exact mem_union_left _ (mem_inter.mpr ⟨e,b⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,e⟩,b⟩)
  have j := (card_le_card i).trans (card_union_le _ _)
  have k := card_le_card (inter_subset_left (s₁ := M \ R) (s₂ := v))
  exact ⟨by omega, inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))⟩

theorem middle {M : Word} (hv : (M ∩ v).card = 4) (d : Disjoint s t)
    (a : M \ (u ∪ v) ⊆ t) (b : (M \ (s ∪ t)).card = 2)
    (bt : M \ (s ∪ t) ⊆ v) (k : 2 ≤ (M ∩ (v ∩ t)).card) : M ∩ s ⊆ u := by
  let R := M \ (s ∪ t)
  let T := M ∩ (v ∩ t)
  have i : R ∪ T ⊆ M ∩ v := by
    intro z hz
    rcases mem_union.mp hz with e|e
    · exact mem_inter.mpr ⟨(mem_sdiff.mp e).1,bt e⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp e).1,(mem_inter.mp (mem_inter.mp e).2).1⟩
  have j : Disjoint R T := by
    apply disjoint_left.mpr
    exact fun _ hr ht => (mem_sdiff.mp hr).2 (mem_union_right _ (mem_inter.mp (mem_inter.mp ht).2).2)
  have e : R ∪ T = M ∩ v := eq_of_subset_of_card_le i (by
    rw [card_union_of_disjoint j]; change 2 ≤ T.card at k; change R.card = 2 at b; omega)
  intro z hz
  obtain ⟨hm,hs⟩ := mem_inter.mp hz
  have nt : z ∉ t := disjoint_left.mp d hs
  by_contra nu
  have nv : z ∉ v := by
    intro zv
    have p : z ∈ R ∪ T := e.symm ▸ mem_inter.mpr ⟨hm,zv⟩
    rcases mem_union.mp p with hr|ht
    · exact (mem_sdiff.mp hr).2 (mem_union_left _ hs)
    · exact nt (mem_inter.mp (mem_inter.mp ht).2).2
  exact nt (a (mem_sdiff.mpr ⟨hm, by simp [nu,nv]⟩))

theorem center (o : One C x) (hy : loss C y = 1) (a : Duo C u v) (b : Duo C s t)
    (vt : v ≠ t) (yu : y ∈ u) (ys : y ∈ s) (pos : 1 ≤ L C y) :
    (N C y ∩ (u ∩ s)).card = 2 ∧ N C y ⊆ (u ∩ s) ∪ (v ∩ t) ∪ (univ \ low C) := by
  have lim : ∑ w ∈ C, F C y w ≤ 5 := by rw [sumF, budget o hy]; omega
  obtain ⟨_,hv,ca,ha⟩ := outs o hy a yu
  obtain ⟨cs,ht,cb,hb⟩ := outs o hy b ys
  obtain ⟨_,lowA,_,_,da⟩ := splitLow o a.hu a.hv a.d
  obtain ⟨_,lowB,_,_,db⟩ := splitLow o b.hu b.hv b.d
  let A := N C y \ (u ∪ v)
  let B := N C y \ (s ∪ t)
  change A.card = 2 at ca; change B.card = 2 at cb
  have ta : A ⊆ t := fun z h => corner o a b vt yu ys lim
    (fun e => (mem_sdiff.mp h).2 (mem_union_right u e)) (ha z h).2
  have vb : B ⊆ v := fun z h => corner o b a vt.symm ys yu lim
    (fun e => (mem_sdiff.mp h).2 (mem_union_right s e)) (hb z h).2
  have dj : Disjoint A B := disjoint_left.mpr fun z h i => (mem_sdiff.mp h).2 (mem_union_right _ (vb i))
  have nv : (A ∪ B) ∩ v ⊆ B := by
    intro z h; obtain ⟨i,j⟩ := mem_inter.mp h
    exact (mem_union.mp i).resolve_left fun e => (mem_sdiff.mp e).2 (mem_union_right u j)
  have nt : (A ∪ B) ∩ t ⊆ A := by
    intro z h; obtain ⟨i,j⟩ := mem_inter.mp h
    exact (mem_union.mp i).resolve_right fun e => (mem_sdiff.mp e).2 (mem_union_right s j)
  obtain ⟨z,hz,c⟩ := cheap o hy a b vt yu ys lim (A := A ∪ B)
    (union_subset sdiff_subset sdiff_subset) (by rw [card_union_of_disjoint dj,ca,cb])
    ((card_le_card nv).trans cb.le) ((card_le_card nt).trans ca.le)
  have nz : z ∈ N C y := (union_subset sdiff_subset sdiff_subset : A ∪ B ⊆ N C y) hz
  have hz1 : loss C z = 1 := (mem_union.mp hz).elim (fun e => (ha z e).1) (fun e => (hb z e).1)
  have h := (neigh o hy hz1 nz).1
  have cd : (N C y \ N C z).card ≤ 2 := by omega
  have l : (N C z ∩ v).card = 2 ∧ (N C z ∩ t).card = 2 := by
    have sym {p q : Word} (e : Duo C p q) : Duo C q p := ⟨e.hv,e.hu,by
      rw [show D q p = D p q from by simp [D,cap,dot,eq_comm (a := q),inter_comm q p],e.d]⟩
    have side {p q : Word} (e : Duo C p q) (ne : z ∉ p) : (N C z ∩ q).card = 2 := by
      have hq := (splitLow o (sym e).hu (sym e).hv (sym e).d).2.2.1
      have e0 : F C z q = 0 := sum_eq_zero fun r hr => by
        rw [show D r q = D q r from by simp [D,cap,dot,eq_comm (a := q),inter_comm q r]]
        exact hq r (mem_filter.mp hr).1 (fun f => ne (f ▸ (mem_filter.mp hr).2))
      have := seen o hz1 e.hv; omega
    rcases mem_union.mp hz with i|i
    · exact ⟨side a (fun f => (mem_sdiff.mp i).2 (mem_union_left _ f)), (outs o hz1 (sym b) (ta i)).1⟩
    · exact ⟨(outs o hz1 (sym a) (vb i)).1,side b (fun f => (mem_sdiff.mp i).2 (mem_union_left _ f))⟩
  obtain ⟨ck,kv⟩ := lost hv l.1 cd
  have kt := (lost ht l.2 cd).2
  have k : 2 ≤ (N C y ∩ (v ∩ t)).card := ck.ge.trans (card_le_card
    (show N C y \ N C z ⊆ N C y ∩ (v ∩ t) from fun i hi => mem_inter.mpr
      ⟨(mem_sdiff.mp hi).1,mem_inter.mpr ⟨kv hi,kt hi⟩⟩))
  have ms := middle hv db ta cb vb k
  rw [inter_comm v t] at k
  have mu := middle ht da vb ca ta k
  constructor
  · have r : N C y ∩ (u ∩ s) = N C y ∩ s := by
      ext i; simp only [mem_inter]; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ms (mem_inter.mpr h),h.2⟩⟩
    rw [r,cs]
  intro i hi
  by_cases e : i ∈ low C
  · apply mem_union_left
    rcases mem_union.mp (lowA e) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,mu (mem_inter.mpr ⟨hi,h⟩)⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,(mem_union.mp (lowB e)).resolve_left fun is =>
        disjoint_left.mp da (ms (mem_inter.mpr ⟨hi,is⟩)) h⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ i,e⟩)
end Core
end K8
