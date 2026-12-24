import LatinRow31
import LatinGood31

/-! Generate reduced Latin squares one row at a time. Each bit of a row mask
encodes a (column, symbol) pair, so we may discard any candidate intersecting
an earlier row. Only squares passing the four-transversal test at the origin
need to be checked for other good cells. The five second rows represent the
conjugacy cases proved exhaustive in LatinConj31. -/
namespace Cap31.Search
abbrev I := Fin 6
abbrev R := I → I
def readRow (p : List I) (i : I) : I := p[i.val]?.getD 0

def candidates (i : I) : List R :=
  (perms.map readRow).filter fun f => f 0 == i && rowMask id &&& rowMask f == 0

def avoid (fs : List R) (r : R) : List R :=
  fs.filter fun f => rowMask r &&& rowMask f == 0

def board (a b c d e : R) (i : I) : R := [id,a,b,c,d,e][i.val]?.getD id

def cells := (List.finRange 6).flatMap fun i => (List.finRange 6).map fun j => (i,j)

def pass (L : I → R) : Bool :=
  !test L 0 0 ||
    let s := cells.filter fun p => test L p.1 p.2
    s.all (fun p => p.1 == 0) || s.all (fun p => p.2 == 0) || s.all (fun p => L p.1 p.2 == 0)

def search (a : R) : Bool :=
  let cs := avoid (candidates 3) a
  let ds := avoid (candidates 4) a
  let es := avoid (candidates 5) a
  (avoid (candidates 2) a).all fun b =>
    let ds' := avoid ds b
    let es' := avoid es b
    (avoid cs b).all fun c =>
      let es'' := avoid es' c
      (avoid ds' c).all fun d =>
        (avoid es'' d).all fun e => pass (board a b c d e)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pass_shared {L : I → R} (hg : Good L 0 0) (h : pass L = true) : Shared L := by
  have g : ∀ x y, Good L x y → (x,y) ∈ cells.filter (fun p => test L p.1 p.2) := by
    intro x y hxy
    refine List.mem_filter.mpr ⟨?_, test_good hxy⟩
    exact List.mem_flatMap.mpr ⟨x, by simp, List.mem_map.mpr ⟨y, by simp, rfl⟩⟩
  simp only [pass, test_good hg, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    List.all_eq_true] at h
  rcases h with (h | h) | h
  · exact .inl ⟨0, fun x y hxy => eq_of_beq (h _ (g x y hxy))⟩
  · exact .inr (.inl ⟨0, fun x y hxy => eq_of_beq (h _ (g x y hxy))⟩)
  · exact .inr (.inr ⟨0, fun x y hxy => eq_of_beq (h _ (g x y hxy))⟩)

theorem search_shared {L : I → R} (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective fun i => L i j) (r : ∀ i, L 0 i = i)
    (c : ∀ i, L i 0 = i) (g : Good L 0 0) (s : search (L 1) = true) : Shared L := by
  have z : L 0 = id := funext r
  have cand : ∀ i, 0 ≠ i → L i ∈ candidates i := by
    intro i hi
    apply List.mem_filter.mpr
    refine ⟨inPermF (hr i), ?_⟩
    simp only [c, beq_self_eq_true, Bool.true_and]
    rw [← z]
    exact beq_iff_eq.mpr (row_mask fun j => (hc j).ne hi)
  have av : ∀ {fs i j}, j ≠ i → L i ∈ fs → L i ∈ avoid fs (L j) := by
    intro fs i j h m
    exact List.mem_filter.mpr ⟨m, beq_iff_eq.mpr (row_mask fun x => (hc x).ne h)⟩
  have b : board (L 1) (L 2) (L 3) (L 4) (L 5) = L := by
    funext i; fin_cases i
    · exact z.symm
    all_goals rfl
  apply pass_shared g
  rw [← b]
  unfold search at s
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp s
    (L 2) (av (by decide) (cand _ (by decide))))
    (L 3) (av (by decide) (av (by decide) (cand _ (by decide)))))
    (L 4) (av (by decide) (av (by decide) (av (by decide) (cand _ (by decide))))))
    (L 5) (av (by decide) (av (by decide) (av (by decide) (av (by decide) (cand _ (by decide))))))

theorem run1 : search (readRow [1,2,3,4,5,0]) = true := by decide +kernel
theorem run2 : search (readRow [1,0,3,4,5,2]) = true := by decide +kernel
theorem run3 : search (readRow [1,2,3,0,5,4]) = true := by decide +kernel
theorem run4 : search (readRow [1,2,0,4,5,3]) = true := by decide +kernel
theorem run5 : search (readRow [1,0,3,2,5,4]) = true := by decide +kernel
end Cap31.Search
