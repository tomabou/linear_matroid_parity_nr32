import UMP.HITwoMergeRun

/-! # Saving the second entrance at the guarded insertion itself

Each pivot is recorded together with its other arm head or its mate.
The auxiliary recorder erases to the previous run including exact pair
tests, and supplies numerical edits without an entrance search.
-/
namespace UMP.HI.Reverse.Heads
open Model Config Recorder Meter.Augmented Dictionary Augment Cover
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {s : State V F} {ds : List (Step2 V)} {c : Config V} {M : V → V → F}
    {es : List (Step2 V × V)}

def hooks (c : Config V) : EventLog (actions (F := F) c).attach (List (Step2 V × V)) where
  grow z _ x y flag vs := if flag then (c.make z.1 x y (c.pair y),c.mate y) :: vs else vs
  join z _ x y vs :=
    match z.1.fork x y with
    | none => vs
    | some f =>
      if f.left = f.right then
        match f.high.head? with
        | none => vs
        | some g => (c.make z.1 f.left g (f.inside z.1),f.low.head?.getD g) :: vs
      else vs

def Safe (c : Config V) (M : V → V → F) (es : List (Step2 V × V)) : Prop :=
  ∀ l d b prev, es = l ++ (d,b) :: prev →
    let A := replaySteps M (prev.map Prod.fst)
    d.Valid c.base A ∧ d.Two A d.g b

omit [Fintype V] [DecidableEq F] in
private theorem extend {d : Step2 V} {b : V}
    (h : Safe c M es) (sp : Spec c M (s,ds)) (eq : es.map Prod.fst = ds)
    (v : d.Valid c.base s.A) (two : d.Two s.A d.g b) :
    Safe c M ((d,b)::es) := by
  intro l d' b' prev e
  cases l with
  | nil =>
    cases e
    have num : replaySteps M ds = s.A := sp.numeric
    rw [eq,num]
    exact ⟨v,two⟩
  | cons x xs => exact h xs d' b' prev (List.cons.inj e).2

private theorem stableHeads (c : Config V) :
    (hooks (F:=F) c).Stable (fun z => z.2.map Prod.fst = z.1.2) where
  grow := by
    rintro ⟨⟨s,ds⟩,es⟩ eq k x y f
    change es.map Prod.fst = ds at eq
    cases f <;> simp [hooks,EventLog.attach,actions,eq]
  join := by
    rintro ⟨⟨s,ds⟩,es⟩ eq k x y
    change es.map Prod.fst = ds at eq
    simp only [hooks,EventLog.attach,actions]
    cases s.fork x y with
    | none => exact eq
    | some f =>
      dsimp only
      by_cases e : f.left = f.right
      · simp only [ite_eq_left e]
        cases f.high.head? <;> simp [eq]
      · simp [e,eq]

private abbrev Aug (c : Config V) (F : Type) [Field F] [DecidableEq F] :=
  (hooks (F := F) c).attach

private theorem eEq (a : c.Core s) (ds : List (Step2 V)) (es : List (Step2 V × V)) :
    (Aug c F).Edge ((s,ds),es) = c.model.Edge s := by
  funext p i q j
  simp only [Edge,Aug,EventLog.attach,a.screen_edge,a.screen_vl]
  rfl

private theorem fEq (a : c.Core s) (ds : List (Step2 V)) (es : List (Step2 V × V)) :
    (Aug c F).Free ((s,ds),es) = c.model.Free s := by
  funext p i j
  simp only [Free,Aug,EventLog.attach,a.screen_edge,a.screen_vl]
  rfl

private theorem fitEq (a : c.Core s) (ds : List (Step2 V)) (es : List (Step2 V × V)) :
    (Aug c F).Fits ((s,ds),es) ↔ c.model.Fits s := by
  constructor
  · intro h
    constructor
    · rw [← fEq a ds es]; exact h.free
    · rw [← eEq a ds es]; exact h.edge
  · intro h
    constructor
    · rw [fEq a ds es]; exact h.free
    · rw [eEq a ds es]; exact h.edge

private def Rich (c : Config V) (M : V → V → F)
    (z : (State V F × List (Step2 V)) × List (Step2 V × V)) : Prop :=
  c.Context (c.History M) z.1.1 ∧ Spec c M z.1 ∧ z.2.map Prod.fst = z.1.2 ∧ Safe c M z.2

private theorem law (bank : c.Bank) (iv : c.Invariant (c.Context (c.History M))) :
    (Aug c F).Law (Rich c M) where
  grow := by
    rintro ⟨⟨s,ds⟩,es⟩ k i j u v scan hi hj hu hv free edge
    obtain ⟨ctx,sp,eq,log⟩ := scan.good
    have a := iv.core _ ctx
    change c.screen.vl s k i = some u at hu
    change c.screen.edge s u v = true at edge
    rw [a.screen_vl] at hu
    rw [a.screen_edge] at edge
    have g : c.model.Growing (c.Context (c.History M)) k i j s :=
      ⟨ctx,(fitEq a ds es).mp scan.fits,by simpa only [Bound,eEq a] using scan.edge,
        by simpa only [LowerCursor,fEq a] using scan.free⟩
    obtain ⟨ok,fit,move⟩ := iv.paths.updates.law.grow g hi hj hu hv free edge
    let flag := c.model.edge s u (c.mate v)
    let next := (actions c).grow s k u v flag ds
    let more := (hooks c).grow (s,ds) k u v flag es
    let t := c.discover s k u v flag
    have post : c.Core t := iv.core _ ok
    simp only [Aug,EventLog.attach,a.screen_edge]
    change Rich c M ((t,next),more) ∧ (Aug c F).Fits ((t,next),more) ∧ (Aug c F).Discovery ((s,ds),es) ((t,next),more) k i j
    refine ⟨⟨ok,(stable c M).grow _ sp _ _ _ _,(stableHeads c).grow ((s,ds),es) eq k u v flag,?_⟩,(fitEq post next more).mpr fit,?_⟩
    · change Safe c M more
      simp only [more,hooks]
      split
      · exact extend log sp eq (a.instant_valid (iv.space _ ctx) (a.virgin hv free).1 hu edge)
          (c.grow_two s u v)
      · exact log
    · exact ⟨by rw [fEq post]; exact move.removed,
        by rw [fEq a,fEq post]; exact move.free,
        by rw [eEq a,eEq post]; exact move.edge⟩
  shrink := by
    rintro ⟨⟨s,ds⟩,es⟩ k h i j u v scan kh hh hi hj hu hv edge sep same
    obtain ⟨ctx,sp,eq,log⟩ := scan.good
    have a := iv.core _ ctx
    change c.screen.vl s h i = some u at hu
    change c.screen.vl s (2*k+1-h) j = some v at hv
    change c.screen.edge s u v = true at edge
    rw [a.screen_vl] at hu hv
    rw [a.screen_edge] at edge
    have g : c.model.Inspecting (c.Context (c.History M)) k h i j s :=
      ⟨⟨ctx,(fitEq a ds es).mp scan.fits,by simpa only [Bound,eEq a] using scan.edge,
        by simpa only [OpenBound,fEq a] using scan.free⟩,
        by simpa only [UpperCursor,eEq a] using scan.cursor⟩
    obtain ⟨ok,fit,move⟩ := iv.paths.updates.law.shrink g kh hh hi hj hu hv edge sep same
    let next := (actions c).join s k u v ds
    let more := (hooks c).join (s,ds) k u v es
    let t := c.merge s k u v
    have post : c.Core t := iv.core _ ok
    change Rich c M ((t,next),more) ∧ (Aug c F).Fits ((t,next),more) ∧ (Aug c F).Merger ((s,ds),es) ((t,next),more) k h i j
    refine ⟨⟨ok,(stable c M).join _ sp _ _ _,(stableHeads c).join ((s,ds),es) eq k u v,?_⟩,(fitEq post next more).mpr fit,?_⟩
    · have cg : c.MergeScan s k u v := ⟨h,i,j,
        ⟨⟨⟨⟨ctx.1.1,ctx.1.2.1,ctx.1.2.2.1⟩,ctx.2⟩,g.fits,g.edge,g.free⟩,g.cursor⟩,
        kh,hh,hi,hj,hu,hv,edge,sep,same⟩
      change Safe c M more
      simp only [more,hooks]
      split
      · exact log
      · rename_i f found
        split
        · rename_i same
          split
          · exact log
          · rename_i w first
            obtain ⟨p,m⟩ := (cg.found bank found).2 same
            cases Option.some.inj (m.first.symm.trans first)
            exact extend log sp eq (m.valid a (iv.space _ ctx)) (cg.two bank found same m.first)
        · exact log
    · exact ⟨by rw [eEq post]; exact move.removed,
        by rw [fEq a,fEq post]; exact move.free,
        by rw [eEq a,eEq post]; exact move.edge⟩


def measured {w : ℕ} (sort : c.Sorted w) (M : V → V → F) (k : ℕ) :=
  let d := actions (F := F) c
  let e := hooks (F := F) c
  (e.window (d.window c.span)).countRounds
    (e.plan (d.plan (Config.layout sort).prefixPlan)) k ((c.start M,[]),[])

theorem measured_guarded (bank : c.Bank) (iv : c.Invariant (c.Context (c.History M)))
    (init : c.Context (c.History M) (c.start M)) {w : ℕ} (sort : c.Sorted w) (k : ℕ) :
    Safe c M (measured sort M k).1.state.2 := by
  have a := iv.core _ init
  have tab := a.readout (t := c.start M) (fun _ l => l) (fun _ _ e => e)
  have fit := (Model.Bins.of_table tab.read a.good iv.paths.width tab.input).fits a.bi tab.old
  have rich : Rich c M ((c.start M,[]),[]) := ⟨init,Recorder.start _ _,rfl,by
    intro l d b prev e; simp at e⟩
  have res := (law bank iv).rounds_spec rich ((fitEq a [] []).mpr fit) k
  unfold measured
  rw [Span.countRounds_val]
  cases e : (Aug c F).rounds k ((c.start M,[]),[]) with
  | done z => rw [e] at res; exact res.good.2.2.2
  | hit z j x y => rw [e] at res; exact res.1.2.2.2


variable {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}

def run (T : Stored.Packed F s Z) (N k : ℕ) :=
  measured (sorted (s := s) (Z := Z) (N := N)) (fill (Stored.unpack T) (N+1)) k

theorem simulation (T : Stored.Packed F s Z) (N k : ℕ) :
    Good (fun z => z.2.map Prod.fst = z.1.2) (run T N k) (scheduleLog T N k) := by
  let c := setup s Z N
  exact (stableHeads c).rounds ((actions c).window c.span)
    ((actions c).plan (Config.layout sorted).prefixPlan) k
    ((c.start (fill (Stored.unpack T) (N+1)),[]),[]) rfl

theorem project (T : Stored.Packed F s Z) (N k : ℕ) :
    (run T N k).1.state.2.map Prod.fst = (scheduleLog T N k).1.state.2 := by
  obtain ⟨erase,eq⟩ := simulation T N k
  rw [← erase,erasure,forget_state]
  exact eq

theorem correct (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    Safe (setup s Z N) (fill (Stored.unpack T) (N+1)) (run T N k).1.state.2 := by
  let M := fill (Stored.unpack T) (N+1)
  let c := setup s Z N
  have sd : c.Seed M := seed _
  have bk : c.Bank := setup_bank bound
  have rank := sd.rankRules bk (by
    unfold M
    rw [good,fill_eq]
    exact support_padded h)
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have iv := (rank.search bk ne setup_lines.inv).invariant bk ne
  have supply : c.Supply (c.start M) := by
    apply Supply.start
    · intro i b
      simp [c,setup]
    · rintro i b (⟨j,a⟩|z|d) <;> simp [Adj,c,M,fill,setup]
  have init : c.Context (c.History M) (c.start M) :=
    ⟨sd.history,supply,.start _ _,.start _ _⟩
  exact measured_guarded bk iv init sorted k
end UMP.HI.Reverse.Heads
