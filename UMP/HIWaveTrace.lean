import UMP.HIRejoin
import UMP.HIAdaptive

/-! # Accounting for waves and recording the first fallback -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse Adaptive
open Layered (cutoff)
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a b f : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


/-- Short scans are needed only after exhausting the wave budget or
failing to find a single usable proposal. -/
inductive Exit where
  | exhausted
  | stuck
  deriving DecidableEq, Repr

structure Report (n : ℕ) extends Trace n where
  cells : ℕ
  fallback : Option Exit

def liftTrace (p : Trace n) (tag : Option Exit) : Report n := ⟨p,p.contacts,tag⟩

def halt (s : UMP.Selection n) := liftTrace (stop s) none

def Report.add (q : Report n) (w : Wave n) (ticks hits : ℕ) : Report n :=
  ⟨q.toTrace.prepend w.path ticks hits 0 w.work,w.cells + q.cells,q.fallback⟩

def Report.concat (p q : Report n) : Report n :=
  ⟨p.toTrace.thenRun q.toTrace,p.cells+q.cells,p.fallback⟩

structure Budget (r : ℕ) (p : Report n) : Prop where
  pairs : p.pairs ≤ p.runs * (3*(2*n)*r)
  contacts : p.contacts ≤ p.runs
  cells : p.cells ≤ p.contacts * (3*(2*n)*r+n+1)
  work : p.gaussian ≤ p.cells * gaussianLimit r n

variable {p q : Report n} {w : Wave n} {ticks hits : ℕ}

theorem lift_budget {z : Trace n} (paid : Measured r z) (tag : Option Exit) :
    Budget r (liftTrace z tag) := by
  refine ⟨paid.1,paid.2.1,?_,paid.2.2⟩
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem halt_budget (s : UMP.Selection n) : Budget r (halt s) :=
  lift_budget (measured_stop _) _

theorem Budget.add (pay : Budget r q) (cost : ticks ≤ 3*(2*n)*r) (h : hits ≤ 1)
    (sz : w.cells ≤ hits * (3*(2*n)*r+n+1)) (work : w.work ≤ w.cells * gaussianLimit r n) :
    Budget r (q.add w ticks hits) := by
  obtain ⟨a,b,c,d⟩ := pay
  constructor <;> simp only [Report.add,Trace.prepend,Nat.succ_mul q.runs,add_mul]
  · omega
  · omega
  · exact Nat.add_le_add sz c
  · exact Nat.add_le_add work d

theorem Budget.pause (pay : Budget r q) (cost : ticks ≤ 3*(2*n)*r) (s : UMP.Selection n) :
    Budget r (q.add (restAt s) ticks 0) :=
  pay.add cost (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

omit [DecidableEq F] in
theorem Budget.hit (pay : Budget r q) (cost : ticks ≤ 3*(2*n)*r)
    (ok : Valid A j s (3*(2*n)*r+n+1) w) : Budget r (q.add w ticks 1) :=
  pay.add cost le_rfl (by rw [one_mul]; exact ok.size) ok.bound

theorem Budget.join (hp : Budget r p) (hq : Budget r q) : Budget r (p.concat q) := by
  constructor <;> simp only [Report.concat,Trace.thenRun,add_mul]
  · exact Nat.add_le_add hp.pairs hq.pairs
  · exact Nat.add_le_add hp.contacts hq.contacts
  · exact Nat.add_le_add hp.cells hq.cells
  · exact Nat.add_le_add hp.work hq.work

omit [DecidableEq F] in
theorem Chain.ready {l : List (UMP.Selection n)} (h : Chain A j s l v) (hs : Ready A a s) :
    Ready A a v := by
  revert hs
  induction h with
  | nil => exact fun z => z
  | step rd g len _ ih =>
    intro prev
    exact ih ⟨g.1,fun _ f => (prev.2 _ g).trans (nondecreasing prev.1 (shortest rd g len) f)⟩

omit [DecidableEq F] in
theorem Chain.attach {l : List (UMP.Selection n)} (h : Chain A j s w.path w.last)
    (step : Segment A w.last a (l,u)) : Segment A s a (w.path ++ l,u) := by
  refine ⟨step.ready,?_,?_⟩
  · have sz : u.card = w.last.card + l.length := step.count
    have first : w.last.card = s.card + w.path.length := h.segment.count
    simp only [List.length_append,sz,first,add_assoc]
  · intro l v rest
    rw [List.append_assoc]
    exact h.segment.join (step.join rest)

end UMP.HI.Bulk
