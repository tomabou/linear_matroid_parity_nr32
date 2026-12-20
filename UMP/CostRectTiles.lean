import UMP.CostRectRun
import UMP.VirtualTiles

/-!
# Non-square tiling with elementary costs

The two middle indices of each tile and all padding/cropping accesses
are charged even for the last (partly filled) tile. The plan is provided
once. The theorem does not include finding the plan or building its input
factors. Constructors use no primitive for a matrix product or slice.
-/

namespace UMP.Rect.Scalar
open Finset Real Virtual
variable {F : Type} [CommRing F] {q k a b c : ℕ}

namespace Tile
variable (p : Plan a c b) (R : Seed F q k) (hq : 2 ≤ q)

def piece (X : Matrix (Fin (p.x*p.s)) (Fin (p.z*p.l)) F)
    (Y : Matrix (Fin (p.z*p.l)) (Fin (p.y*p.s)) F) (t : p.Index) :
    Result F p.s :=
  let A := collect fun (i : Fin p.s) (u : Fin p.l) =>
    .read X (.combine t.1.1 i) (.combine t.2 u)
  let B := collect fun (u : Fin p.l) (j : Fin p.s) =>
    .read Y (.combine t.2 u) (.combine t.1.2 j)
  let z := multiply R hq A.grid B.grid
  ⟨z.grid,A.steps+B.steps+z.steps⟩

theorem piece_spec (X : Matrix (Fin (p.x*p.s)) (Fin (p.z*p.l)) F)
    (Y : Matrix (Fin (p.z*p.l)) (Fin (p.y*p.s)) F) (t : p.Index) :
    (piece p R hq X Y t).value = (p.piece R hq X Y t).value ∧
      (piece p R hq X Y t).work ≤ 2*(p.piece R hq X Y t).work +
        (2+p.s*(5+p.l*8)) + (2+p.l*(5+p.s*8)) := by
  dsimp only [piece, Plan.piece]
  obtain ⟨e,h⟩ := multiply_spec R hq
    (table fun (i : Fin p.s) (u : Fin p.l) =>
      X (finProdFinEquiv (t.1.1,i)) (finProdFinEquiv (t.2,u)))
    (table fun (u : Fin p.l) (j : Fin p.s) =>
      Y (finProdFinEquiv (t.2,u)) (finProdFinEquiv (t.1.2,j)))
  refine ⟨e,?_⟩
  rw [add_comm (_+_) _, ← add_assoc]
  apply Nat.add_le_add
  · exact Nat.add_le_add h (collect_cost (c := 5) (by intros; rfl))
  · exact collect_cost (c := 5) (by intros; rfl)

def assemble (parts : Vector (Result F p.s) (p.x*p.y*p.z)) : Built F a c :=
  let z := collect fun i j =>
    let r := finProdFinEquiv.symm (Fin.castLE p.rows i)
    let s := finProdFinEquiv.symm (Fin.castLE p.cols j)
    .sum fun u : Fin p.z =>
      .readChild parts (.combine (finProdFinEquiv (r.1,s.1)) u) (.var r.2) (.var s.2)
  -- Two index splits and a multiply/add hoisted out of each inner sum.
  ⟨z.grid,z.steps+6*a*c⟩

theorem assemble_spec (parts : Vector (Result F p.s) (p.x*p.y*p.z)) :
    (assemble p parts).grid = p.assemble parts ∧
    (assemble p parts).steps = 2+a*(5+c*(2+p.z*7+3))+6*a*c := by
  constructor
  · rfl
  · dsimp only [assemble]
    congr 1
    apply collect_exact
    intro i j
    simp only [Expr.run,Ix.run,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

/-- Each child is run once. The flattened child array is scanned in
order, with two splits, one reference write and increment/test. -/
def tiled (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) : Built F a c :=
  let x := extend (p.x*p.s) (p.z*p.l) X
  let y := extend (p.z*p.l) (p.y*p.s) Y
  let t := Vector.ofFn fun u => piece p R hq x.grid y.grid (p.index.symm u)
  let z := assemble p t
  ⟨z.grid,x.steps+y.steps+2+(∑ u, ((t.get u).work+7))+z.steps⟩

theorem tiled_eq (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) :
    (tiled p R hq X Y).grid = (p.product R hq X Y).value := by
  ext i j
  simp only [tiled,(assemble_spec p _).1,Plan.product,Plan.assemble,
    table_apply,vec_get,(piece_spec p R hq _ _ _).1,(extend_spec _ _ _).1]

end Tile
end UMP.Rect.Scalar
