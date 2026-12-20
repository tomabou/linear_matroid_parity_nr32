import UMP.UnitInsert
import UMP.UnitPages
import UMP.UnitSimulation
import UMP.UnitSparse
import UMP.HIOnlineRun

/-!
# A single-pass scalar HI machine

The current assignment, the sparse table and the two live lanes
advance together. Each numerical update occurs before disposal of
the two temporary bit maps. The journal stores no reference to a
map or to an old state. Its reverse numerical use needs the two
entrances, the pivot indices and the orientation only.
-/

namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter

structure Input (V : Type) where
  conf : Config V
  vertices : List V
  width : ℕ
  cutAt : ℕ
  targets : Array V

def Input.limit (p : Input V) (k : ℕ) :=
  if k%2 = 0 then p.targets.size else p.cutAt

structure Memory (V F : Type) where
  desk : Desk V
  grid : Grid V F
  lanes : Lanes V
  log : List (Step2 V × V)
  book : List (Page V)

variable {V F : Type}

def thin (z : Step2 V × V) : Step2 V × V := ({z.1 with inside := fun _ => false},z.2)

variable [DecidableEq V]

def Memory.table (m : Memory V F) := m.grid.view

def Memory.start (c : Config V) (M : V → V → F) : Memory V F :=
  ⟨Desk.start c,Grid.start M,startLanes c,[],[]⟩

def save (p : Input V) (m : Memory V F) : Scored (Memory V F) V :=
  (.done {m with book := page m.desk p.vertices :: m.book}, 40 + 220*p.width)

variable [Field F] [DecidableEq F]

/-- Numerical operations and address calculations are charged here.
The factor pays also for the directory reads in the inside predicate
and for guarded sparse addressing of both endpoints of an entry. -/
def applyAct (m : Memory V F) (w : Act V) : Scored (Memory V F) V :=
  match w.pivot with
  | none => (.done {m with desk := w.desk}, w.price + 200)
  | some (d,b) =>
    let lane := if d.tipRow then m.lanes.1 else m.lanes.2
    let num := m.grid.forward d b lane
    (.done ⟨w.desk,num.1,Lanes.add m.lanes d,thin (d,b)::m.log,m.book⟩,
      w.price + 300 + 80*num.2)

def lowerCell (p : Input V) (k i j : ℕ) (m : Memory V F) : Scored (Memory V F) V :=
  match m.desk.queue.read k i,p.targets[j]? with
  | some x,some y =>
    if (!m.desk.seen y && !m.desk.lit y) && edge m.table x y then
      applyAct m (grow p.conf m.desk k x y (edge m.table x (p.conf.mate y)))
    else (.done m,200)
  | _,_ => (.done m,200)

def upperCell (p : Input V) (k h i j : ℕ) (m : Memory V F) : Scored (Memory V F) V :=
  match m.desk.queue.read h i,m.desk.queue.read (2*k+1-h) j with
  | some x,some y =>
    if edge m.table x y && (m.desk.dir.name x != m.desk.dir.name y) then
      if (m.desk.word x).root == (m.desk.word y).root then
        applyAct m (shrink p.conf p.width m.desk k x y)
      else (.hit m k x y,200)
    else (.done m,200)
  | _,_ => (.done m,200)

/-- Each cell includes its own inner guard, both bounded reads and
the continuing iteration. Row fees include both end tests, even for
empty rows. The two full loops also pay control on early termination. -/
def runLower (p : Input V) (k : ℕ) (m : Memory V F) :=
  toll 64 (short (fun t => t.desk.queue.width k)
    (fun i t => toll 64 (short (fun _ => p.limit k) (lowerCell p k i)
      p.targets.size 0 t)) p.width 0 m)

def runBucket (p : Input V) (k h : ℕ) (m : Memory V F) :=
  toll 64 (short (fun t => t.desk.queue.width h) (fun i t =>
    toll 64 (short (fun t => t.desk.queue.width (2*k+1-h))
      (upperCell p k h i) p.width 0 t)) p.width 0 m)

def runUpper (p : Input V) (k : ℕ) (m : Memory V F) :=
  toll (32*(k+2)) (full (fun i => runBucket p k (k+1+i)) (k+1) m)

def runRound (p : Input V) (k : ℕ) (m : Memory V F) :=
  Meter.seq (Meter.seq (runLower p k m) (runUpper p k)) (save p)

def machine (p : Input V) (M : V → V → F) (k : ℕ) :=
  let t := Memory.start p.conf M
  toll (32*(k+1)) (full (runRound p) k t)

end UMP.UnitSearch
