import UMP.HIRoundClock

/-!
# Matrix feasibility directly at a scheduled stopping time

The main theorem covers both the stop immediately before lower(k) in
§2.1 and the alternative pause after that call. The chart, timestamp
map and log are projections of the stopped frame. No lower bound on
edge levels, laminarity or inequality on timestamps is supplied.
-/

namespace UMP.HI.Model
open Frozen

variable {S V F : Type} {m : Model S V} {f : Frame V F}
  {s t : S} {k : ℕ} {x y : V} {u : Status} {P : S → Prop}

namespace Frame

theorem Represents.knownPrice (h : f.Represents m s k x u) (l : f.o.labeled x) :
    Status.price k u = (f.o.level x : ℤ) := by
  cases h with
  | old => rfl
  | unseen _ _ missing => exact (missing l).elim
  | pending _ n => exact (n l).elim

variable [Field F] {σ : V → Status}

/-- Reserved names which are not yet used have no incident edges and
may retain the default level zero. -/
def Read (f : Frame V F) (m : Model S V) (s : S) (k : ℕ) (σ : V → Status) :=
  ∀ x, f.Represents m s k x (σ x) ∨ (σ x = .old 0 ∧ ∀ y, ¬Adj f.A x y)

theorem Read.live (r : f.Read m s k σ) (e : Adj f.A x y) : f.Represents m s k x (σ x) :=
  (r x).resolve_right (fun h => h.2 y e)

def log (view : S → Frame V F) : Log S V := fun s => (view s).Stamped

variable [DecidableEq V] {view : S → Frame V F}

def extract (ok : (view t).Sound m t) (r : (view t).Read m t k σ) :
    m.Extraction (log view) t k ((view t).chart k σ) (view t).time (view t).A where
  status := σ
  valid x := by
    rcases r x with h | ⟨h,_⟩
    · exact h.valid
    · rw [h]; trivial
  deadline := rfl
  level _ := rfl
  outer x y e top := ok.contact top (.inl e) (r.live (.inl e)) (r.live (.inr e))
  inner x y e H h := by
    exact ⟨_,_,_,⟨.inl e,rfl,rfl,H,h,rfl⟩,
      (r.live (.inl e)).knownPrice (ok.covered H h.1 x h.2.1),
      (r.live (.inr e)).knownPrice (ok.covered H h.1 y h.2.2.1),rfl⟩

structure Audit (view : S → Frame V F) (j : ℕ) (s : S) : Prop where
  clock : (view s).Timed j
  log : Certified (Frame.log view) s

omit [DecidableEq V] in
theorem Audit.start (empty : (view s).cuts = ∅) : Audit view 0 s := by
  refine ⟨Timed.empty empty,?_⟩
  rintro _ _ _ _ _ ⟨_,_,_,K,first,_⟩
  have h := first.1
  rw [empty] at h
  exact (Finset.notMem_empty K h).elim

omit [DecidableEq V] in
theorem Audit.next (h : Audit view k s) : Audit view (k+1) s := ⟨h.clock.later,h.log⟩

theorem Audit.update (prior : Audit view k s) (ok : (view s).Sound m s)
    (step : m.Mutation P s k t) (move : Move m s (view s) k (view t)) : Audit view k t := by
  refine ⟨move.timed prior.clock,?_⟩
  intro x y p q a edge
  rcases move.progress ok x y p q a edge with old | ⟨rfl,birth⟩
  · exact prior.log _ _ _ _ _ old
  · exact birth.inspection step.ready

/-- The two cut/label observations required locally of a concrete state
representation. Each permitted mutation has its own numerical effect
in Move, including the pivot formula in both fresh-dummy cases. -/
structure Tracking (view : S → Frame V F) (m : Model S V) (P : S → Prop) : Prop where
  sound : ∀ s, P s → (view s).Sound m s
  move : ∀ ⦃s k t⦄, m.Mutation P s k t → Move m s (view s) k (view t)

theorem Tracking.preserve (tr : Tracking view m P) (j : ℕ) :
    m.Preserve P j (Audit view j) :=
  fun _ _ step h => h.update (tr.sound _ step.ready.good) step (tr.move step)

theorem Tracking.audit (tr : Tracking view m P) (law : m.Law P)
    (ok : P s) (fit : m.Fits s) (empty : (view s).cuts = ∅)
    (stop : m.rounds k s = .done t ∨ m.freeze k s = .done t) :
    m.Ready P k t ∧ Audit view k t := by
  have h := law.indexed ok fit (I := Audit view) (.start empty)
    (fun _ _ a => a.next) tr.preserve k
  rcases stop with pre | post
  · rw [pre] at h
    exact h
  · have e := h.next (fun _ a => (tr.preserve k).lower law a.1 a.2)
    unfold Model.freeze at post
    rw [post] at e
    change m.Grown P k t ∧ Audit view k t at e
    exact ⟨⟨e.1.good,e.1.fits,e.1.edge,fun _ _ _ a =>
      (Nat.le_succ _).trans (e.1.free _ _ _ a)⟩,e.2⟩

/-- The first-cut and root-contact proof for every nonzero entry in the
stopped matrix, with the clock calculated by strict containment. -/
theorem Tracking.inspected (tr : Tracking view m P) (law : m.Law P)
    (ok : P s) (fit : m.Fits s) (empty : (view s).cuts = ∅)
    (stop : m.rounds k s = .done t ∨ m.freeze k s = .done t)
    (r : (view t).Read m t k σ) :
    let D := (view t).chart k σ
    D.Clock (view t).time ∧ D.Inspected (view t).time (view t).A ∧ D.Feasible (view t).A := by
  obtain ⟨ready,a⟩ := tr.audit law ok fit empty stop
  have ck := a.clock.clock σ
  have hi := (extract (tr.sound _ ready.good) r).inspected ck.laminar ready a.log
  exact ⟨ck,hi,hi.feasible ck⟩

end Frame
end UMP.HI.Model
