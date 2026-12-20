import UMP.UnitRenameSweep
import UMP.RootVisits

/-!
# A level-by-level change of coordinates for a numerical tower

The matrix need only agree at the adjacent levels which are loaded.
The output relation on cells is kept separately from the equivalences
on individual levels. A record can supply two different cell ends.
-/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack
set_option synthInstance.maxSize 4096

variable {R R' S S' T T' M M' V V' F : Type}
variable {U U' X X' : Type}

structure Bridge (z : X ≃ X') (e : R ≃ R') (H : U → U' → Prop)
    (A : Matrix U U F) (A' : Matrix U' U' F)
    (b : Tower F U X R) (b' : Tower F U' X' R') where
  state : b.S → b'.S
  steps : b.T → b'.T
  cells : b.M → b'.M
  same : Same e state steps cells b.d b'.d
  load : b'.load A' (fun _ => true) = cells (b.load A fun _ => true)
  mask : ∀ m i, b'.mask (cells m) (z i) = b.mask m i
  lo : ∀ i j p l d, H (b.grid.lo i j p l d) (b'.grid.lo (e i) (e j) (steps p) l d)
  hi : ∀ i j p l d, H (b.grid.hi i j p l d) (b'.grid.hi (e i) (e j) (steps p) l d)

namespace Bridge
variable {A : Matrix U U F} {A' : Matrix U' U' F}
    {b : Tower F U X R} {b' : Tower F U' X' R'}
    {z : X ≃ X'} {e : R ≃ R'} {H : U → U' → Prop}
variable [Field F] [DecidableEq F]

def first [DecidableEq X] [DecidableEq X'] (A : Matrix U U F) (A' : Matrix U' U' F)
    (z : X ≃ X') {x : X → U} {x' : X' → U'} (hx : ∀ i, H (x i) (x' (z i))) :
    Bridge z z H A A' (Tower.seed F x) (Tower.seed F x') where
  state := id
  steps := id
  cells := source z
  same := same_origin z
  load := rfl
  mask := fun m i => by change m (z.symm (z i)) = m i; rw [Equiv.symm_apply_apply]
  lo i j p l d := by
    dsimp only [Tower.seed,seedGrid,two]
    split <;> exact hx _
  hi i j p l d := by
    dsimp only [Tower.seed,seedGrid,two]
    split <;> exact hx _

variable [DecidableEq R] [DecidableEq R'] [Fintype R] [Fintype R']

def more (w : Bridge z e H A A' b b') (k : ℕ) (v : V ≃ V')
    {x : R → U} {x' : R' → U'} {y : V → U} {y' : V' → U'}
    (hx : ∀ i, H (x i) (x' (e i))) (hy : ∀ j, H (y j) (y' (v j)))
    (hA : ∀ i j, A (x i) (y j) = A' (x' (e i)) (y' (v j)))
    {xs : List R} {xs' : List R'} (eq : xs.map e = xs') :
    Bridge z v H A A' (b.lift k x y xs) (b'.lift k x' y' xs') where
  state := registry e w.state
  steps := path e w.steps
  cells := panel v e w.cells
  same := by subst xs';exact w.same.rise v xs
  load := by
    apply Prod.ext
    · funext a b
      obtain ⟨j,rfl⟩ := v.surjective a
      obtain ⟨i,rfl⟩ := e.surjective b
      simp only [Tower.lift,panel,Equiv.symm_apply_apply,hA]
    exact w.load
  mask := fun m i => w.mask m.2 i
  lo i j p l d := by
    dsimp only [Tower.lift,Grid.add,path,twice]
    split
    · simp only [Function.comp_apply,two]
      split <;> exact hx _
    exact w.lo _ _ _ _ _
  hi i j p l d := by
    dsimp only [Tower.lift,Grid.add,path,twice]
    split
    · simp only [Function.comp_apply,two]
      split <;> exact hy _
    exact w.hi _ _ _ _ _

omit [Field F] [DecidableEq F] [DecidableEq R] [DecidableEq R'] [Fintype R] [Fintype R'] in
theorem points (w : Bridge z e H A A' b b') (a : ℕ) (p : Path R b.T)
    (k : Fin 2 × Fin (2*a+1+1)) :
    let t := path e w.steps p
    H (b.grid.points a p.1.1 p.1.2 p.2 k) (b'.grid.points a t.1.1 t.1.2 t.2 k) := by
  dsimp only [Grid.points,path,twice]
  split
  · exact w.lo _ _ _ _ _
  exact w.hi _ _ _ _ _

omit [Field F] [DecidableEq F] [Fintype R] [Fintype R'] in
theorem run (w : Bridge z e H A A' b b') {xs : List (R × R)} {xs' : List (R' × R')}
    (eq : xs.map (twice e) = xs') :
    phase b'.d xs' (b'.load A' fun _ => true) = move e w.state w.steps w.cells
      (phase b.d xs (b.load A fun _ => true)) := by rw [w.load,← eq,w.same.phase_eq]

end Bridge
end UMP.UnitBand
