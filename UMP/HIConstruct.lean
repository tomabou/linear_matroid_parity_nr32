import UMP.HIPivotUpdates
import UMP.HIRoundView

/-!
# Concrete HI search state

The same name space contains original names and reserved positions.
A reserve request takes the insertion number and the desired side
after the pivot. For a valid execution the two positions are fresh.
Paths, ranks and fragments are stored explicitly in this reference
implementation. No constant-time access claim is made for lists.
-/

namespace UMP.HI

structure Config (V : Type) where
  base : V → Bool
  real : V → Bool
  mate : V → V
  roots : List V
  input : List V
  reserve : ℕ → Bool → V

structure State (V F : Type) where
  A : V → V → F
  path : V → List V
  frag : V → List V
  pos : V → ℕ
  bound : ℕ
  known : V → Bool
  labeled : V → Bool
  retired : V → Bool
  upper : V → V
  parent : V → V
  block : V → V
  bud : V → V
  tip : V → V
  dummy : Finset (V × V)
  cuts : Finset (Finset V)
  tick : Finset V → ℕ
  used : ℕ
  vl : VL V
  pool : Finset V

namespace Config

variable {V F : Type} (c : Config V) (s : State V F)

def rank (x : V) := Path.level c.real (s.path x) * (s.bound+1) + s.pos x

def tree : Model.Tree V :=
  ⟨s.upper,s.parent,(fun x => s.known x = true),(fun x => s.labeled x = true),
    c.rank s,fun x => Path.level c.real (s.path x)⟩

def view : Model.Frame V F := ⟨s.A,c.tree s,s.cuts,s.tick⟩

variable [DecidableEq V]

def start (A : V → V → F) : State V F where
  A := A
  path x := if x ∈ c.roots then [x] else []
  frag x := if x ∈ c.roots then [x] else []
  pos x := c.roots.idxOf x
  bound := c.roots.length
  known _ := false
  labeled x := decide (x ∈ c.roots)
  retired _ := false
  upper := id
  parent := id
  block := id
  bud := id
  tip := id
  dummy := ∅
  cuts := ∅
  tick _ := 0
  used := 0
  vl := VL.init c.roots
  pool := (c.roots ++ c.input).toFinset

/-- Expose the observations independently of the two mutating callbacks. -/
def interface [Field F] [DecidableEq F] [Fintype V]
    (grow : State V F → ℕ → V → V → Bool → State V F)
    (shrink : State V F → ℕ → V → V → State V F) : Model (State V F) V where
  width := Fintype.card V
  inputs := c.input.length
  vl s := s.vl.read
  input j := c.input[j]?
  unseen s x := !s.known x && !s.labeled x
  edge s := edge s.A
  separate s x y := s.block x != s.block y
  sameRoot s x y := (s.path x).head? == (s.path y).head?
  mate := c.mate
  discover := grow
  merge := shrink

end Config
end UMP.HI
