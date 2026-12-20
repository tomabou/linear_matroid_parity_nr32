import UMP.UnitPages
import UMP.HIWallRead
import UMP.CostSets

/-! # Physical numbering, enumeration and membership masks -/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.PhaseLink HI.PhaseLink.Reduced Dictionary

variable {F : Type} {n r N : ℕ} {s : Selection n} {Z : Finset (Fin r)}

def width (n r N : ℕ) := 2*n+r+2*(N+1)

def atID (n r N : ℕ) (i : Fin (width n r N)) : Node n r N :=
  if h : i.val < 2*n then .inl (⟨i.val/2,by omega⟩,decide (i.val%2 = 1))
  else if g : i.val < 2*n+r then .inr (.inl ⟨i.val-2*n,by omega⟩)
  else
    let m := i.val-(2*n+r)
    .inr (.inr (⟨m/2,by have := i.isLt; unfold width at this; unfold m; omega⟩,
      decide (m%2 = 1)))

theorem atID_eq (i : Fin (width n r N)) : wallID (atID n r N i) = i.val := by
  unfold atID
  split
  · dsimp [wallID]
    by_cases h : i.val%2 = 1 <;> simp [h] <;> omega
  · split
    · dsimp [wallID]; omega
    · dsimp [wallID]
      by_cases h : (i.val-(2*n+r))%2 = 1 <;> simp [h] <;> omega

def vertices (n r N : ℕ) : List (Node n r N) :=
  (List.finRange (width n r N)).map (atID n r N)

theorem ordered (n r N : ℕ) : (vertices n r N).Pairwise (fun x y => wallID x < wallID y) := by
  simp only [vertices,List.pairwise_map,atID_eq]
  exact (List.sortedLT_finRange _).pairwise

theorem all (n r N : ℕ) : All (vertices n r N) := by
  refine ⟨(ordered _ _ _).imp fun {x y} l e => (ne_of_lt l) (congrArg wallID e),?_⟩
  intro z
  exact List.mem_map.mpr ⟨⟨wallID z,wallID_lt z⟩,by simp,wallID_inj (atID_eq _)⟩

theorem width_eq (n r N : ℕ) : Fintype.card (Node n r N) = width n r N := by
  simp [Node,Vertex,width]; omega

theorem width_bound (hr : 0 < r) (le : r ≤ 2*n) (lt : N ≤ 2*n+r) :
    Fintype.card (Node n r N) ≤ 14*n := by
  rw [width_eq]; unfold width; omega

def side (v : Vector Bool n) (i : Fin n) := v[i.val]

theorem side_eq (s : Selection n) : side (CostSets.scatterSet s).1 = fun i => decide (i ∈ s) := by
  funext i
  exact Bool.eq_iff_iff.mpr ((CostSets.scatterSet_bit s i).trans decide_eq_true_iff.symm)

def options (a : Fin n → Bool) (b : Fin r → Bool) (N : ℕ) : Config (Node n r N) where
  base := fun
    | .inl (i,_) => a i
    | .inr (.inl _) => true
    | .inr (.inr (_,u)) => u
  real := fun
    | .inl _ => true
    | .inr _ => false
  mate := fun
    | .inl (i,u) => .inl (i,!u)
    | .inr (.inl z) => .inr (.inl z)
    | .inr (.inr (i,u)) => .inr (.inr (i,!u))
  roots := ((List.finRange r).filter b).map fun z => .inr (.inl z)
  input := (((List.finRange n).filter a) ++ ((List.finRange n).filter fun i => !a i)).flatMap
    fun i => [.inl (i,false),.inl (i,true)]
  reserve := fun i u => .inr (.inr (Fin.ofNat (N+1) i,u))

/-- Hoist the scatter out of the scalar accessor at compilation. -/
@[macro_inline] def bits (s : Selection n) := side (CostSets.scatterSet s).1

theorem options_eq (s : Selection n) (Z : Finset (Fin r)) (N : ℕ) :
    options (bits s) (bits Z) N = setup s Z N := by
  unfold bits
  rw [side_eq,side_eq]
  simp only [options,setup,Candidates.labels,Finset.mem_compl,decide_not]
  congr 1 <;> funext x <;> rcases x with ⟨i,u⟩|z|⟨i,u⟩ <;> rfl

end UMP.UnitSearch
