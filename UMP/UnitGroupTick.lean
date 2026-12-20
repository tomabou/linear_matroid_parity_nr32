import UMP.UnitPad
import UMP.UnitGroupShrink

/-! # Running the numerical pivot before publishing the new group directory -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config HI.Reverse HI.Reverse.Heads
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)

open HI.Meter

structure Live (V F : Type) (m : ℕ) where
  data : Data V m
  groups : Groups V m
  grid : Grid V F
  lanes : Lanes V
  log : List (Step2 V × V)
  book : List (Page V)
  labelBits : Pad m
  classBits : Pad m

def expose (s : Live V F m) : Memory V F :=
  ⟨desk a s.data s.groups,s.grid,s.lanes,s.log,s.book⟩

def mapScore {X Y : Type} (f : X → Y) (z : Scored X V) : Scored Y V :=
  match z.1 with
  | .done t => (.done (f t),z.2)
  | .hit t k x y => (.hit (f t) k x y,z.2)

def initial (c : Config V) (M : V → V → F) : Live V F m :=
  ⟨start a c,startGroups a,Grid.start M,startLanes c,[],[],fresh m,fresh m⟩

theorem initial_eq (c : Config V) (M : V → V → F) :
    expose a (initial a c M) = Memory.start c M := by
  simp only [expose,initial,start_eq,Memory.start]

variable [Field F] [DecidableEq F] (s : Live V F m)

/-- For a pivot the guarded numerical reads and writes precede the
coalescence. The retained journal entry has no old-directory closure. -/
def tick (q : Pending V m) : Scored (Live V F m) V :=
  match q.pivot with
  | none =>
    let h := commit a s.groups q
    (.done {s with data := q.state, groups := h.1},q.cost+h.2+200)
  | some (d,k) =>
    let l := if d.tipRow then s.lanes.1 else s.lanes.2
    let z := s.grid.forward d k l
    let h := commit a s.groups q
    (.done ⟨q.state,h.1,z.1,Lanes.add s.lanes d,thin (d,k)::s.log,s.book,
      s.labelBits,s.classBits⟩,
      q.cost+h.2+300+80*z.2)

theorem tick_eq (q : Pending V m) :
    mapScore (expose a) (tick a s q) =
      applyAct (expose a s) (action a s.groups q) := by
  cases eq : q.pivot with
  | none => simp only [tick,applyAct,action,eq]; rfl
  | some t => cases t; simp only [tick,applyAct,action,eq]; rfl

end UMP.UnitSearch.Direct
