import UMP.UnitGroupCells
import UMP.UnitGroupPage

/-! # All rows, all pages and both stopping modes of the direct scan -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter
variable (a : Axis V m) [DecidableEq V] [Field F] [DecidableEq F] (p : Input V) (k h i j : ℕ)


def rows (s : Live V F m) :=
  toll 64 (short (fun t => (Queues.tape t.data.queue).width k)
    (fun i t => toll 64 (short (fun _ => p.limit k) (lowerCell a p k i)
      p.targets.size 0 t)) p.width 0 s)

def bucket (s : Live V F m) :=
  toll 64 (short (fun t => (Queues.tape t.data.queue).width h)
    (fun i t => toll 64 (short (fun q => (Queues.tape q.data.queue).width (2*k+1-h))
      (upperCell a p k h i) p.width 0 t)) p.width 0 s)

def buckets (s : Live V F m) :=
  toll (32*(k+2)) (full (fun i => bucket a p k (k+1+i)) (k+1) s)

def save (s : Live V F m) : Scored (Live V F m) V :=
  let z := snapshot a s.data s.groups p.vertices
  (.done {s with book := z::s.book},40+220*p.width)

def round (s : Live V F m) :=
  Meter.seq (Meter.seq (rows a p k s) (buckets a p k)) (save a p)

def run (M : V → V → F) :=
  let t := initial a p.conf M
  let z := full (round a p) k t
  toll (32*(k+1)) (mapScore (expose a) z)

theorem rows_eq : Same (expose (F:=F) a) (rows a p k) (runLower p k) := by
  unfold rows runLower
  apply Same.add
  apply Same.short
  · intro; rfl
  intro i
  apply Same.add
  apply Same.short
  · intro; rfl
  exact fun j => lowerCell_eq a p k i j

theorem bucket_eq : Same (expose (F:=F) a) (bucket a p k h) (runBucket p k h) := by
  unfold bucket runBucket
  apply Same.add
  apply Same.short
  · intro; rfl
  intro i
  apply Same.add
  apply Same.short
  · intro; rfl
  exact fun j => upperCell_eq a p k h i j

theorem buckets_eq : Same (expose (F:=F) a) (buckets a p k) (runUpper p k) :=
  (Same.full (fun i => bucket_eq a p k (k+1+i)) (k+1)).add _

theorem round_eq : Same (expose (F:=F) a) (round a p k) (runRound p k) :=
  ((rows_eq a p k).seq (buckets_eq a p k)).seq (by
    intro s
    simp only [save,snapshot_eq]
    rfl)

theorem run_eq (M : V → V → F) : run a p k M = machine p M k := by
  have h := Same.full (fun j => round_eq a p j) k (initial a p.conf M)
  rw [initial_eq] at h
  exact congrArg (toll _) h

end UMP.UnitSearch.Direct
