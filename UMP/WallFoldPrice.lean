import UMP.WallFoldStep

/-! # Accounting without a physical multiplicity factor

The bounds hold even for an arbitrary incoming edge list. A length
potential pays for projecting that list in the next call. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {K : Type} [DecidableEq K]
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f top : ℕ}

namespace Fold
open Finset
variable {J : Type} [DecidableEq J]
    (ck : Position m → K) (rk : Position m → J)
    (B : Position m → Position m → F) (live : Position m → Bool)

theorem key_sum (q : Idx ck → ℕ) :
    ((keys ck).map q).sum = ∑ i, q i := by
  have e : (keys ck).toFinset = univ := by ext; simp [all_keys]
  rw [← List.sum_toFinset _ (distinct_keys ck),e]

theorem hits (q : Idx ck → F) :
    ((keys ck).filter fun i => decide (q i ≠ 0)).length =
      ∑ i, if q i ≠ 0 then 1 else 0 := by
  rw [← key_sum]
  generalize keys ck = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases z : q x = 0 <;> simpa [z,Nat.add_comm] using ih

theorem weight_le :
    weight ck rk B live ≤ 3*(positions m).length +
      11*(∑ y : Idx rk, ∑ x : Idx ck, if table ck rk B y x ≠ 0 then 1 else 0) := by
  let A := table ck rk B
  let D := byCol A (live ∘ pick rk) (keys rk)
  have r : nnz (keys rk) (byRow A (keys ck)) =
      ∑ y : Idx rk, ∑ x : Idx ck, if A y x ≠ 0 then 1 else 0 := by
    rw [nnz,key_sum]
    exact sum_congr rfl (fun y _ => hits ck (A y))
  have c : nnz (keys ck) D ≤
      ∑ y : Idx rk, ∑ x : Idx ck, if A y x ≠ 0 then 1 else 0 := by
    rw [nnz,key_sum,sum_comm]
    refine sum_le_sum fun x _ => ?_
    exact (List.length_filterMap_le _ _).trans (hits rk (fun y => A y x)).le
  have n := count_keys ck
  dsimp only [weight]
  dsimp only [D,A] at r c
  omega

theorem control (l : LayerEdges m)
    (same : ∀ u, B (pick rk (tag rk u)) = B u)
    (copy : ∀ u v, B u (pick ck (tag ck v)) = B u v)
    (mark : ∀ u, live (pick rk (tag rk u)) = live u) :
    let o := Fold.run ck rk B live l
    o.1 ≤ 2*l.length ∧ o.2.1 ≤ weight ck rk B live ∧
    o.2.2.length ≤ o.2.1 + (keys rk).length + (positions m).length := by
  classical
  let active := UMP.Connect.Live (Beta.restrict B id (label F live))
  let c := fun v (_ : Unit) => if active v then (1 : F) else 0
  have al : ∀ v, Live c v ↔ active v := by
    intro v
    by_cases h : active v <;> simp [Live,c,h]
  have pr : Preserves c (tree l) (tree l) :=
    ⟨fun _ _ e => e, fun _ k => k, fun _ _ e => e⟩
  obtain ⟨_,a,b,d,_⟩ := Fold.run_spec ck rk B live l same copy mark al pr
    (fun _ _ e => e.symm)
  exact ⟨a,b,d⟩

end Fold

open UMP.Shell.Chain.Probe.Sweep.Fold Finset
variable {key : Position m → K}
theorem folded_charge (same : ∀ u v, key u = key v → ∀ z, M u z = M v z ∧ M z u = M z v)
    (g : Position m → ℕ) (h f : ℕ) (live : Position m → Bool) (l : LayerEdges m) :
    let B := panel M g h f
    let allow := allowed g h f
    let z := Fold.run key (rowKey key allow live) B live l
    z.1 + z.2.1 + 5*z.2.2.length ≤ 2*l.length + 28*(2*m+2) +
      66 * entries key allow live B := by
  intro B allow z
  let rk := rowKey key allow live
  have mark (u : Position m) : live (pick rk (tag rk u)) = live u :=
    (Prod.mk.inj (Prod.mk.inj (show rk (pick rk (tag rk u)) = rk u from pick_val rk _)).2).2
  obtain ⟨pops,tests,size⟩ := control key rk B live l
    (foldStep_row same live) (foldStep_col same) mark
  have w : weight key rk B live ≤ 3*(positions m).length + 11 * entries key allow live B :=
    weight_le key rk B live
  have n := count_keys rk
  have len : (positions m).length = 2*m+2 := by simp [positions]; omega
  change z.1 ≤ _ at pops
  change z.2.1 ≤ _ at tests
  change z.2.2.length ≤ z.2.1 + _ + _ at size
  omega

def foldedNext (key : Position m → K) (M : Matrix (Position m) (Position m) F)
    (g : Position m → ℕ) (h : ℕ) (live : ℕ → Position m → Bool) : Next m :=
  fun i =>
    let f := h+1+i
    Fold.run key (rowKey key (allowed g h f) (live f)) (panel M g h f) (live f)

private theorem book_cost (s : LayerEdges m) (q : Next m) (n : ℕ) :
    let b := book s q n
    let z := q n (current b.1)
    let c := book s q (n+1)
    c.2 + size c.1 + 2*(current c.1).length =
      b.2 + size b.1 + z.1 + z.2.1 + 5*z.2.2.length := by
  intro b z c
  have eq : c = ((Twins.pairs z.2.2, oriented z.2.2) :: b.1,b.2+(z.1+z.2.1)) := rfl
  rw [eq]
  simp only [size,List.map_cons,List.sum_cons,current,List.headD_cons,Twins.pairs,
    List.length_map,oriented_length]
  omega

theorem folded_book (same : ∀ u v, key u = key v → ∀ z, M u z = M v z ∧ M z u = M z v)
    (g : Position m → ℕ) (h : ℕ) (live : ℕ → Position m → Bool) (n : ℕ) :
    let b := book (center g h) (foldedNext key M g h live) n
    b.2 + size b.1 + 2*(current b.1).length ≤ (3+28*n)*(2*m+2) +
      66 * ∑ i ∈ range n, let f := h+1+i
        entries key (allowed g h f) (live f) (panel M g h f) := by
  induction n with
  | zero =>
    have len : (center g h).length ≤ 2*m+2 := by
      rw [center,List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      simp [positions]; omega
    simp [book,size,current]
    omega
  | succ n ih =>
    let b := book (center g h) (foldedNext key M g h live) n
    let z := foldedNext key M g h live n (current b.1)
    have cost := folded_charge same g h (h+1+n) (live (h+1+n)) (current b.1)
    change z.1 + z.2.1 + 5*z.2.2.length ≤ _ at cost
    change b.2 + size b.1 + 2*(current b.1).length ≤ _ at ih
    refine (book_cost _ _ _).le.trans ?_
    change b.2 + size b.1 + z.1 + z.2.1 + 5*z.2.2.length ≤ _
    rw [sum_range_succ]
    rw [show (3+28*(n+1))*(2*m+2) = (3+28*n)*(2*m+2)+28*(2*m+2) by ring]
    dsimp only at ih ⊢
    omega

end UMP.Shell.Chain.Probe.Sweep
