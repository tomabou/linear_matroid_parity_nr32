import UMP.UnitHIMerge

/-! # Combining scalar fork discovery with the sparse online numerical update

The head sequence in FitsLog occurs only in the simulation proof. The
executed replacement obtains both arm heads from its computed exits.
-/
namespace UMP.UnitCost.HIFork
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Reverse.Heads.Online
open HI.Model HI.Meter HI.Meter.Augmented

variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V]
    {n r m : ℕ} {s : State V F} {c : Config V} {M : V → V → F} {E : List (Step2 V × V)}
    (A : PairMatrix F r n) (e : V ≃ Fin m)

abbrev Live (V F : Type) := Counted V F × Work V

def flat (z : Live V F) : Journal V F × Work V := (z.1.1,z.2)

def place (z : Journal V F × Work V) (bill : ℕ) : Live V F := ((z.1,bill),z.2)

variable [Fintype V]

def applyFork (c : Config V) (z : Journal V F × Work V) (k : ℕ) (x y : V) (f : Fork V) :
    Journal V F × Work V :=
  let s := z.1.1.1
  if f.left = f.right then
    match f.high.head? with
    | none => z
    | some g =>
      let d := c.make s f.left g (f.inside s)
      let t := {s.pivot d with A := s.A}
      let out := t.install c (t.batch c f) (t.armsPath f x y) (some (d.g,d.bud))
      advance z (out.join k d.inside d.bud d.tip) d (f.low.head?.getD g)
  else (((c.reuse s k x y f,z.1.1.2),z.1.2),z.2)

theorem applyFork_cases (c : Config V) (z : Journal V F × Work V) (k : ℕ)
    (x y : V) (f : Fork V) :
    Cases z (commit c z.1 k x y f) (applyFork c z k x y f) := by
  simp only [commit,applyFork]
  by_cases eq : f.left = f.right
  · simp only [ite_eq_left eq]
    cases f.high.head? with
    | none => exact .inl ⟨rfl,rfl,rfl,rfl⟩
    | some g =>
      let s := z.1.1.1
      let d := c.make s f.left g (f.inside s)
      exact .inr ⟨d,f.low.head?.getD g,c.insertArm s k x y f d,rfl,rfl,rfl⟩
  · simp only [ite_eq_right eq]
    exact .inl ⟨rfl,rfl,rfl,rfl⟩

def live (c : Config V) : Stripe.Replacement (compute A e c).attach (Work V) where
  grow z k x y flag := place ((callbacks c).grow (flat z) k x y flag) z.1.2
  join z k x y :=
    let a := find A e c z.1.1.1.1 x y
    place (applyFork c (flat z) k x y a.1) (z.1.2 + a.2)

/-- A proof-only accounting function for a numerical head history.
Its evaluation is unnecessary in either algorithm. -/
def replayWork (c : Config V) (M : V → V → F) :
    List (Step2 V × V) → Work V
  | [] => (startLanes c,0,0)
  | (d,b) :: es =>
    let w := replayWork c M es
    let lane := if d.tipRow then w.1.1 else w.1.2
    let edits := d.liveEdits (replaySteps M (es.map Prod.fst)) b lane
    (Lanes.add w.1 d,w.2.1 + lane.length,w.2.2 + edits.length)

def Exact (c : Config V) (M : V → V → F) (n r : ℕ) (z : Journal V F × Work V) :=
  Maintains c M n r z ∧ z.2 = replayWork c M z.1.2

omit [Fintype V] in
theorem push {z t : Journal V F × Work V} {u : Journal V F}
    (h : Cases z u t) (fit : FitsLog c M n r E)
    (ok : Exact c M n r z) (post : PrefixOfLog E u) :
    t.1 = u ∧ Exact c M n r t := by
  obtain ⟨eq,inv⟩ := h.apply fit ok.1 post
  refine ⟨eq,inv,?_⟩
  obtain ⟨ids,num,_⟩ := ok.1
  have old := ok.2
  rcases h with ⟨rfl,es,_⟩|⟨d,b,v,_,_,rfl⟩
  · dsimp only
    rw [es,old]
  · change _ = replayWork c M ((d,b)::z.1.2)
    rw [replayWork,ids,num,← old]
    rfl

theorem oldBackward (h : FitsLog c M n r E) :
    (callbacks c).Backward (Exact c M n r) (PrefixOfLog E) where
  growPrev := h.backward.growPrev
  joinPrev := h.backward.joinPrev
  grow z ok k x y flag post := push (grow_cases c z k x y flag) h ok post
  join z ok k x y post := push (join_cases c z k x y) h ok post

theorem liveBackward (h : FitsLog c M n r E) :
    (live A e c).Backward (fun z => Exact c M n r (flat z)) (fun s => PrefixOfLog E s.1) where
  growPrev s k x y flag := h.backward.growPrev s.1 k x y flag
  joinPrev s k x y :=
    (applyFork_cases c (s.1,([],[]),0,0) k x y (find A e c s.1.1.1 x y).1).before
  grow z ok k x y flag post := by
    obtain ⟨eq,new⟩ := push (grow_cases c (flat z) k x y flag) h ok post
    exact ⟨Prod.ext eq rfl,new⟩
  join z ok k x y post := by
    obtain ⟨eq,new⟩ := push
      (applyFork_cases c (flat z) k x y (find A e c z.1.1.1.1 x y).1) h ok post
    exact ⟨Prod.ext eq rfl,new⟩

end UMP.UnitCost.HIFork
