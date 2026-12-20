import UMP.UnitCellVisits

/-!
# Composing both numerical callbacks under all the actual loop bounds

Each queue width is read from the current desk. The bound is allowed
to change during a sweep. This is why the simulation checks it again
at every step, including after an update.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open HI.Meter
variable {T : Stored.Packed F s Z} {m : Mem n r N F} {b : Buffers F} {u : Array Bool}

variable (p : UnitSearch.Input (Site n r N)) (k h : ℕ)

def rows (e : Encoded F) (l : Live n r N F) :=
  toll 64 (Meter.short (fun t => t.desk.queue.width k)
    (fun i t => toll 64 (Meter.short (fun _ => p.limit k)
      (fun j => lower A p k i j e) p.targets.size 0 t)) p.width 0 l)

def bucket (e : Encoded F) (l : Live n r N F) :=
  toll 64 (Meter.short (fun t => t.desk.queue.width h) (fun i t =>
    toll 64 (Meter.short (fun t => t.desk.queue.width (2*k+1-h))
      (fun j => upper A p k h i j e) p.width 0 t)) p.width 0 l)

def buckets (e : Encoded F) (l : Live n r N F) :=
  toll (32*(k+2)) (Meter.full (fun i => bucket A p k (k+1+i) e) (k+1) l)

def record (l : Live n r N F) : Scored (Live n r N F) (Site n r N) :=
  (.done {l with book := page l.desk p.vertices :: l.book},40+220*p.width)

def round (e : Encoded F) (l : Live n r N F) :=
  Meter.seq (Meter.seq (rows A p k e l) (buckets A p k e)) (record p)

def pass (e : Encoded F) (l : Live n r N F) :=
  toll (32*(k+1)) (Meter.full (fun i => round A p i e) k l)

def reference (m : Mem n r N F) :=
  toll (32*(k+1)) (Meter.full (runRound p) k m)

theorem rows_sim : Sim T (rows A p k (encode s Z T)) (runLower p k) := by
  unfold rows runLower
  apply Refines.add
  apply Refines.short (fun x y h => by rw [h.desk])
  intro i
  apply Refines.add
  exact Refines.short (fun _ _ _ => rfl) (fun j => lower_sim A p k i j) _ _

theorem bucket_sim : Sim T (bucket A p k h (encode s Z T)) (runBucket p k h) := by
  unfold bucket runBucket
  apply Refines.add
  apply Refines.short (fun x y z => by rw [z.desk])
  intro i
  apply Refines.add
  exact Refines.short (fun x y z => by rw [z.desk]) (fun j => upper_sim A p k h i j) _ _

theorem buckets_sim : Sim T (buckets A p k (encode s Z T)) (runUpper p k) :=
  (Refines.full (fun i => bucket_sim (T:=T) A p k (k+1+i)) (k+1)).add _

theorem round_sim : Sim T (round A p k (encode s Z T)) (runRound p k) :=
  ((rows_sim A p k).seq (buckets_sim A p k)).seq (At.saved p)

theorem pass_sim : Sim T (pass A p k (encode s Z T)) (reference p k) :=
  (Refines.full (fun i => round_sim (T:=T) A p i) k).add _

end UMP.UnitCost.ProbeCell
