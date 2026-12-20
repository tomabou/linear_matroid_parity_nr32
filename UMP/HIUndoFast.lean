import UMP.HIUndoHit
import UMP.HIUndoOwners
import UMP.HIUndoOwnerCost

/-! # Freezing from one owner pass followed by a sparse reverse scan

The head list, its erasure and the online counters are projections of
a single call. No reference run is used by the executable functions.
-/
namespace UMP.HI.Reverse.Heads
open Dictionary Config Cover Augment Peel Frozen PhaseLink PhaseLink.Reduced Recorder Meter.Augmented
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N k j : ℕ}
    {s : UMP.Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}
    {T : Stored.Packed F s Z} {t : State (Node n r N) F} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

def fastFreeze (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (es : List (Step2 (Node n r N) × Node n r N)) :=
  let p := undoOwners s Z t j
  let dest := fun e : Node n r N × Node n r N => e.2 :: Peel.ordered wallID wallID_inj (p.1 e.1)
  let idx := buckets dest (undoSources s Z t j (toSteps es))
  let m := applyUndo s Z t j es idx
  (m.1,m.2+p.2+(2*n+r+2*(N+1)))

def Online.record (T : Stored.Packed F s Z) (N k : ℕ) :=
  let z := Online.search T N k
  let u := z.1.state
  ((erasure (erasure z),u.2.2),u.1.2)

theorem Online.record_eq (T : Stored.Packed F s Z) (N k : ℕ) :
    Online.record T N k = (Online.schedule T N k,(Online.search T N k).1.state.1.2) := rfl

private theorem buckets_congr {V : Type} [DecidableEq V] (f g : V × V → List V)
    (l : List (V × V)) (eq : ∀ e ∈ l, f e = g e) :
    buckets f l = buckets g l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    rw [buckets,buckets,ih (fun y m => eq y (List.mem_cons_of_mem _ m)),eq e List.mem_cons_self]

theorem fastFreeze_spec (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : N = 2*n+r) (lo : 2 ≤ j) (hi : j < longLayer r)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    let m := fastFreeze s Z t j (Online.search T N k).1.state.1.2
    m.1 = Schur.freeze s Z t j (ds.map Step2.pivot) ∧ m.2 ≤ 360*(n*r) := by
  have hr := ad.1
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have large : 2*n ≤ N := by omega
  have a := scheduleLog_contacts h good large hit
  let es := (Online.search T N k).1.state.1.2
  have proj : toSteps es = ds.map Step2.pivot := by
    rw [toSteps,show es = _ from online_heads h good large k,project,hit]
    rfl
  let p := undoOwners s Z t j
  let dest := fun e : Node n r N × Node n r N => e.2 :: Peel.ordered wallID wallID_inj (p.1 e.1)
  have idx : buckets dest (undoSources s Z t j (toSteps es)) = undoIndex s Z t j (toSteps es) := by
    rw [proj]
    apply buckets_congr
    intro e m
    dsimp only [dest,p,undoDest]
    rw [a.owner_eq (a.source_mem.mp m)]
  have step := undoFreeze_spec ad h good bound lo hi hit
  have cost : p.2 ≤ 128*(n*r) := a.owner_work bound dim lo hi
  change (undoFreeze s Z t j es).1 = _ ∧ (undoFreeze s Z t j es).2 ≤ 216*(n*r) at step
  change (applyUndo s Z t j es (buckets dest (undoSources s Z t j (toSteps es)))).1 = _ ∧
    (applyUndo s Z t j es (buckets dest (undoSources s Z t j (toSteps es)))).2 +
      p.2 + (2*n+r+2*(N+1)) ≤ _
  rw [idx]
  refine ⟨step.1,?_⟩
  change (undoFreeze s Z t j es).2 + p.2 + (2*n+r+2*(N+1)) ≤ _
  have := Nat.le_mul_of_pos_right n hr
  omega

end UMP.HI.Reverse.Heads
