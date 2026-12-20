import UMP.HIReverseFence

/-!
# Extracting an elimination order at the actual stop

Only an update with a new numerical pair extends the trace. Ordinary
growth and inherited-bud mergers leave the matrix unchanged. Both
stopping conventions of the synchronized scheduler are supported.
-/

namespace UMP.HI.Reverse
open Frozen Model

variable {S V F : Type} [DecidableEq V] [Field F] {m : Model S V}
    {O : Set V} {mate : V → V} {M : V → V → F} {P : S → Prop} {x y : S}
    {f g : Frame V F} {ps : List (Pivot V)} {k : ℕ} {read : S → Frame V F}

/-- Project away the labels and clock data of a frame update. -/
inductive Effect (O : Set V) (mate : V → V) (f g : Frame V F) : Prop
  | stay (matrix : g.A = f.A) (cuts : f.cuts ⊆ g.cuts)
  | add {d : Step2 V} {base : V → Bool} {H : Finset V} (e : Insert O mate f g d base H)

/-- When the local pivot is presented through the frame interface, the
only extra conditions are about original names and the pairing mask. -/
def Reserved (O : Set V) (mate : V → V) (f g : Frame V F) :=
  ∀ (d : Step2 V) (base : V → Bool) (H : Finset V),
    f.Enlarge H → (∀ K ∈ f.cuts, ∀ z ∈ K, d.old z) →
    Frame.Insertion f g d base H → g.cuts = insert H f.cuts → Places O mate f d

theorem effect_of_move (move : Frame.Move m x f k g) (ok : Reserved O mate f g) :
    Effect O mate f g := by
  cases move with
  | grow => exact .stay rfl le_rfl
  | reuse => exact .stay rfl (Finset.subset_insert _ _)
  | pivot o H h _ d base v fresh _ =>
    exact .add (d := d) (base := base) (H := H) ⟨ok d base H h fresh v rfl,h,fresh,v,rfl⟩

structure Record (O : Set V) (mate : V → V) (M : V → V → F)
    (f : Frame V F) (ps : List (Pivot V)) : Prop where
  chain : Chain O M f.A ps
  built : Pivot.Built O O M f.A ps
  fence : ∀ p ∈ ps, Fence mate f p

theorem Record.start (f : Frame V F) : Record O mate f.A f [] :=
  ⟨.start,.base,by simp⟩

theorem Record.stay (r : Record O mate M f ps) (a : g.A = f.A) (sub : f.cuts ⊆ g.cuts) :
    Record O mate M g ps := by
  refine ⟨by rw [a]; exact r.chain,by rw [a]; exact r.built,?_⟩
  intro p hp
  obtain ⟨he,K,hK,hx,quiet⟩ := r.fence p hp
  exact ⟨he,K,sub hK,hx,by rw [a]; exact quiet⟩

theorem Record.add {d : Step2 V} {base : V → Bool} {H : Finset V}
    (r : Record O mate M f ps) (e : Insert O mate f g d base H) :
    Record O mate M g (d.pivot :: ps) := by
  have h := e.value.valid
  have ch := r.chain
  constructor
  · rw [e.value.update]
    exact .add d ch h e.place.reserve
  · rw [e.value.update]
    refine .add d.copy d.pivot r.built h.ins rfl ?_ ?_ ?_ ?_
    · exact fun ho => (e.place.reserve _ ho).row rfl
    · exact fun ho => (e.place.reserve _ ho).col rfl
    · intro p hp
      obtain ⟨hr,hc⟩ := ch.fresh h p hp
      exact ⟨hr.row,hc.col⟩
    · exact fun p hp => e.protects (r.fence p hp)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact e.fence
    · exact e.keeps (r.fence p hp)

theorem Record.next (r : Record O mate M f ps) (e : Effect O mate f g) :
    ∃ qs, Record O mate M g qs := by
  cases e with
  | stay a sub => exact ⟨_,r.stay a sub⟩
  | add h => exact ⟨_,r.add h⟩

/-- A statement about the guarded updates only, independent of the
original matrix, the execution length and the final pivot order. -/
def Local (m : Model S V) (P : S → Prop) (read : S → Frame V F)
    (O : Set V) (mate : V → V) :=
  ∀ ⦃s k t⦄, m.Mutation P s k t → Effect O mate (read s) (read t)

theorem of_tracking (tr : Frame.Tracking read m P)
    (names : ∀ ⦃s k t⦄, m.Mutation P s k t → Reserved O mate (read s) (read t)) :
    Local m P read O mate :=
  fun _ _ _ h => effect_of_move (tr.move h) (names h)

theorem Local.stopped (h : Local m P read O mate) (law : m.Law P) (ok : P x) (fit : m.Fits x)
    (stop : m.rounds k x = .done y ∨ m.freeze k x = .done y) :
    ∃ ps, Record O mate (read x).A (read y) ps := by
  let Q := fun z => ∃ ps, Record O mate (read x).A (read z) ps
  have safe : ∀ {s k t}, m.Mutation P s k t → Q s → Q t := by
    rintro _ _ _ change ⟨ps,rec⟩
    exact rec.next (h change)
  have init : Q x := ⟨[],.start _⟩
  rcases stop with pre | post
  · have got := (law.strengthen safe).rounds_spec ⟨ok,init⟩ fit k
    rw [pre] at got
    exact got.good.2
  · exact law.invariant ok fit safe init post

/-- In particular, the reverse-order condition and the inverse on the
original block both follow from the local naming and arithmetic tests. -/
theorem Local.normalizes (h : Local m P read O mate) (law : m.Law P) (ok : P x) (fit : m.Fits x)
    (stop : m.rounds k x = .done y ∨ m.freeze k x = .done y) :
    ∃ ps, Pivot.Reverse (read y).A ps ∧ ∀ del : Pivot V → Bool,
      Pivot.Reverse (Pivot.run (read y).A (ps.filter del)) (ps.filter (fun p => !del p)) ∧
      ∀ i ∈ O, ∀ j ∈ O, Pivot.run (Pivot.run (read y).A (ps.filter del))
        (ps.filter (fun p => !del p)) i j = (read x).A i j := by
  obtain ⟨ps,r⟩ := h.stopped law ok fit stop
  exact ⟨ps,r.built.reverse,r.built.normalize⟩

end UMP.HI.Reverse
