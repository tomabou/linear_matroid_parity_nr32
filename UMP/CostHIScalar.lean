import UMP.CostHICells
import UMP.HIUndoFast

/-! # Scalar kernel costs along the actual guarded search

The leading list of each transcript is the online journal, newest item
first. The induction advances at the exact callback in which a pivot
is appended. There is no second replay in the algorithm.
-/
namespace UMP.HI.Reverse.Heads.Cells
open Config Recorder Model Meter.Augmented Dictionary Augment Cover Online
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]
    {n r m N k : ℕ} {c : Config V} {M : V → V → F} {E : List (Step2 V × V)}
    {z o : Input V F × Work V} {t : Input V F}

inductive Transcript (c : Config V) (M : V → V → F) :
    List (Step2 V × V) → (V → V → F) → Lanes V → ℕ → Prop
  | start : Transcript c M [] M (startLanes c) 0
  | next {es A a w} (d : Step2 V) (b : V) (prev : Transcript c M es A a w) :
    Transcript c M ((d,b)::es)
      (applyForward A d b (if d.tipRow then a.1 else a.2)).1 (Lanes.add a d)
      (w+(applyForward A d b (if d.tipRow then a.1 else a.2)).2)

def Issued (c : Config V) (M : V → V → F) (z : Input V F × Work V) : Prop :=
  ∃ w, Transcript c M z.1.2 z.1.1.1.A z.2.1 w ∧ w ≤ 12*z.2.2.1 + 35*z.2.2.2

theorem issue (step : Cases z t o) (old : Issued c M z) : Issued c M o := by
  obtain ⟨w,tr,bill⟩ := old
  rcases step with ⟨rfl,es,_,num⟩|⟨d,b,u,_,_,rfl⟩
  · exact ⟨w,by dsimp only; rw [es,num]; exact tr,bill⟩
  · have run := Transcript.next d b tr
    obtain ⟨eq,le⟩ := advance_spec z u d b
    rw [eq] at run
    refine ⟨_,run,?_⟩
    omega

def Tracks (c : Config V) (M : V → V → F) (n r : ℕ) (z : Input V F × Work V) : Prop :=
  Maintains c M n r z ∧ Issued c M z

theorem backward [Fintype V] (h : FitsLog c M n r E) :
    (callbacks c).Backward (Tracks c M n r) (PrefixOfLog E) where
  growPrev := h.backward.growPrev
  joinPrev := h.backward.joinPrev
  grow u inv k x y flag post :=
    let q := h.backward.grow u inv.1 k x y flag post
    ⟨q.1,q.2,issue (grow_cases c u k x y flag) inv.2⟩
  join u inv k x y post :=
    let q := h.backward.join u inv.1 k x y post
    ⟨q.1,q.2,issue (join_cases c u k x y) inv.2⟩

variable {s : UMP.Selection n} {A : PairMatrix F r n} {Z : Finset (Fin r)}
    {T : Stored.Packed F s Z}

theorem search_issued (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    Issued (setup s Z N) (fill (Stored.unpack T) (N+1)) (Online.search T N k).1.state := by
  let c := setup s Z N
  let M := fill (Stored.unpack T) (N+1)
  let a := actions (F := F) c
  let e := hooks (F := F) c
  let z : Input _ F × Work _ := (((c.start M,[]),[]),startLanes c,0,0)
  exact ((backward (fits h good bound k)).rounds (e.window (a.window c.span))
    (e.plan (a.plan (Config.layout (sorted (s := s) (Z := Z) (N := N))).prefixPlan))
    k z ⟨⟨rfl,rfl,rfl,le_rfl,le_rfl⟩,0,.start,le_rfl⟩ ⟨[],rfl⟩).2.2


/-- Forward work is derived from the two counters of the one online
record. The transcript supplies the operation-by-operation refinement. -/
def recorded (T : Stored.Packed F s Z) (N k : ℕ) :=
  let a := Online.record T N k
  ((a.1.1,12*a.1.2.1+35*a.1.2.2),a.2)

theorem recorded_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (hr : 0 < r) (bound : 2*n ≤ N) (k : ℕ) :
    let z := recorded T N k
    let u := (Online.search T N k).1.state
    z.1.1 = scheduleLog T N k ∧ z.2 = u.1.2 ∧ z.1.2 ≤ 1146*(n*r) ∧
    ∃ w, Transcript (setup s Z N) (fill (Stored.unpack T) (N+1)) z.2 u.1.1.1.A u.2.1 w ∧
      w ≤ z.1.2 := by
  obtain ⟨same,visits,edits⟩ := Online.schedule_spec h good hr bound k
  dsimp only [recorded,Online.record_eq]
  exact ⟨same,rfl,by omega,search_issued h good bound k⟩

open Frozen PhaseLink PhaseLink.Reduced Peel
section
variable (ax : Lanes V) (index : V → List V) (drop : Pivot V → Bool)

/-- Reverse kernel expenditures are computed in the fold that returns
the table. Include the scan length of each visited lane and bucket. -/
def rewind (B : V → V → F) : List (Step2 V × V) → (V → V → F) × ℕ
  | [] => (B,0)
  | (d,b) :: es =>
    if drop d.pivot then
      let xs := undoAxis ax index d
      let a := kernel B d b true xs
      let rest := rewind a.1 es
      (rest.1,xs.length+1+a.2+rest.2)
    else rewind B es

theorem rewind_spec (B : V → V → F) (es : List (Step2 V × V)) :
    let z := rewind ax index drop B es
    let q := undoSweep ax index drop B es
    z.1 = q.1 ∧ z.2 ≤ q.2.1 + 34*q.2.2 := by
  induction es generalizing B with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons e es ih =>
    obtain ⟨d,b⟩ := e
    dsimp only [rewind,undoSweep]
    split
    · obtain ⟨eq,fee⟩ := undo_spec B d b (undoAxis ax index d)
      dsimp only
      rw [eq]
      obtain ⟨out,work⟩ := ih (undoStep B d b (undoAxis ax index d)).1
      exact ⟨out,by omega⟩
    · exact ih B

end

variable (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (es : List (Step2 (Node n r N) × Node n r N))

def freezeRun :=
  let p := undoOwners s Z t j
  let dest := fun e : Node n r N × Node n r N => e.2 :: Peel.ordered wallID wallID_inj (p.1 e.1)
  let idx := buckets dest (undoSources s Z t j (toSteps es))
  let c := setup s Z N
  let m := rewind (lanes c (es.map Prod.fst)) idx.1 (c.dropPivot t j) t.A es
  ({t with A := m.1},idx.2 + 2*es.length + m.2+p.2+(2*n+r+2*(N+1)))

theorem freezeRun_spec :
    let z := freezeRun s Z t j es
    let q := fastFreeze s Z t j es
    z.1 = q.1 ∧ z.2 ≤ 34*q.2 := by
  let p := undoOwners s Z t j
  let dest := fun e : Node n r N × Node n r N => e.2 :: Peel.ordered wallID wallID_inj (p.1 e.1)
  let idx := buckets dest (undoSources s Z t j (toSteps es))
  let c := setup s Z N
  obtain ⟨eq,work⟩ := rewind_spec (lanes c (es.map Prod.fst)) idx.1 (c.dropPivot t j) t.A es
  dsimp only [freezeRun,fastFreeze,applyUndo]
  unfold idx dest p c at eq work
  rw [eq]
  exact ⟨rfl,by omega⟩

end UMP.HI.Reverse.Heads.Cells
