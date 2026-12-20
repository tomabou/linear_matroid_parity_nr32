import UMP.HIConstructFork
import UMP.HIPivotPool

/-!
# Executable Grow and Blossom

Positions record the order of labeling within a level. Across levels
the path length is the primary key. Inserting a tip shifts the positions
after its predecessor. A new batch is appended, ordered by descending
predecessor rank with the retiring vertex first in a tie.
-/

namespace UMP.HI
variable {V F : Type} [DecidableEq V]

namespace State

variable (s : State V F) (d : Step2 V)

def liftPath (x : V) :=
  if x = d.tip then s.path d.c ++ [d.bud,d.tip]
  else if (s.path x).any d.inside then
    Path.splice (s.path d.c) d.bud d.tip (suffix (s.path x) d.c)
  else s.path x

def shift (x : V) :=
  if x = d.tip then s.pos d.c + 1
  else if s.pos d.c < s.pos x then s.pos x + 1 else s.pos x

def redirect (x : V) :=
  if x = d.bud ∨ x = d.tip then d.c
  else if d.inside x = true ∧ s.parent x = d.c then d.tip else s.parent x

/-- Steps 2 and 3. The searchable pool omits both g and the new tip.
The full matrix remains available for the algebraic proof. -/
def pivot [Field F] : State V F :=
  {s with
    A := d.after s.A
    path := s.liftPath d
    frag := fun x => if x = d.tip then [x] else s.frag x
    pos := s.shift d
    bound := s.bound + 1
    known := fun x => s.known x || x == d.bud || x == d.tip
    labeled := fun x => s.labeled x || x == d.tip
    retired := fun x => s.retired x || x == d.g
    upper := fun x => if x = d.bud ∨ x = d.tip then d.bud else s.upper x
    parent := s.redirect d
    dummy := insert (d.tip,d.bud) s.dummy
    used := s.used + 1
    pool := d.swap s.pool}

def batch (c : Config V) (f : Fork V) :=
  let arrivals := (f.arms.filter fun x => !s.labeled x).dedup
  arrivals.mergeSort fun x y =>
    let i := c.rank s (s.parent x)
    let j := c.rank s (s.parent y)
    decide (j < i) || (i == j && (s.retired x || !s.retired y))

def live (xs : List V) := xs.filter fun x => !s.retired x

def armsPath (f : Fork V) (x y z : V) :=
  if z ∈ f.high then Path.upper (s.path y) (s.path x) z
  else Path.upper (s.path x) (s.path y) z

def basic (c : Config V) (retiring : Option (V × V)) (x : V) :=
  let last := lastHit (s.path x) fun y => !s.labeled y || decide (c.rank s x < c.rank s y)
  let normal := match last with
    | none => s.path x
    | some y => suffix (s.path x) y
  match retiring with
  | none => normal
  | some (g,b) => if x = g then suffix (s.path x) b else normal

/-- Step 4. An old label keeps its path from Step 3. Fragments are
computed using the ranks *after* the whole batch has been labeled. -/
def install (c : Config V) (xs : List V) (paths : V → List V)
    (retiring : Option (V × V)) : State V F :=
  let t := {s with
    path := fun x => if x ∈ xs then paths x else s.path x
    pos := fun x => if x ∈ xs then s.bound + xs.idxOf x else s.pos x
    bound := s.bound + xs.length
    labeled := fun x => s.labeled x || xs.contains x
    vl := s.vl.assign (s.live xs) c.real paths}
  {t with frag := fun x => if x ∈ xs then t.basic c retiring x else s.frag x}

end State

namespace Config

variable (c : Config V) (s : State V F)

/-- First reserved position is the bud, second the tip. -/
def make (u g : V) (inside : V → Bool) : Step2 V :=
  let tip := c.reserve s.used (c.base u)
  let bud := c.reserve s.used (!c.base u)
  ⟨u,g,bud,tip,fun x => inside x || x == bud || x == tip,c.base u⟩

def pair (y x : V) := x == y || x == c.mate y

def prepare (u y : V) : State V F :=
  {s with
    known := fun x => s.known x || c.pair y x
    upper := fun x => if c.pair y x then y else s.upper x
    parent := fun x => if c.pair y x then u else s.parent x
    block := fun x => if c.pair y x then y else s.block x}

/-- In the immediate case the two routes are opposite traversals
of the discovered line, and only the lower endpoint enters VL. -/
def lower (p : List V) (y : V) (fresh : Option V) : State V F :=
  let z := c.mate y
  let paths := fun x =>
    if x = z then p ++ [y,z]
    else if x = y ∧ fresh.isSome then p ++ [z,y] else s.path x
  let frag := fun x =>
    match fresh with
    | none => if x = z then [z] else s.frag x
    | some t => if x = z then [t,y,z] else if x = y then [t,z,y] else s.frag x
  {s with
    path := paths
    frag := frag
    pos := fun x => if x = z then s.bound else if x = y ∧ fresh.isSome then s.bound+1 else s.pos x
    bound := s.bound + (if fresh.isSome then 2 else 1)
    labeled := fun x => s.labeled x || x == z || (x == y && fresh.isSome)
    vl := s.vl.assign [z] c.real paths}

variable [Field F] [Fintype V]

def instant (k : ℕ) (u y : V) (d : Step2 V) : State V F :=
  let t := (c.prepare s u y).pivot d
  let out := c.lower t (s.path u ++ [d.bud,d.tip]) y (some d.tip)
  out.join k d.inside d.bud d.tip

def discover (k : ℕ) (u y : V) (both : Bool) : State V F :=
  if both then c.instant s k u y (c.make s u y (c.pair y))
  else c.lower (c.prepare s u y) (s.path u) y none

def reuse (k : ℕ) (x y : V) (f : Fork V) : State V F :=
  let t := s.install c (s.batch c f) (s.armsPath f x y) none
  t.join k (f.inside s) (s.bud f.left) (s.tip f.left)

def insertArm (k : ℕ) (x y : V) (f : Fork V) (d : Step2 V) : State V F :=
  let t := s.pivot d
  let out := t.install c (t.batch c f) (t.armsPath f x y) (some (d.g,d.bud))
  out.join k d.inside d.bud d.tip

/-- Step 1 decides between reuse and insertion. Invalid requests with
no joint block or no successor on the high arm leave the state alone. -/
def merge (k : ℕ) (x y : V) : State V F :=
  match s.fork x y with
  | none => s
  | some f =>
    if f.left = f.right then
      match f.high.head? with
      | none => s
      | some g => c.insertArm s k x y f (c.make s f.left g (f.inside s))
    else c.reuse s k x y f

def model [DecidableEq F] : Model (State V F) V := c.interface (fun s => c.discover s) (fun s => c.merge s)

end Config
end UMP.HI
