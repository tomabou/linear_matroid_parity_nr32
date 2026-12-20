import UMP.HITwoMerge
import UMP.HITwoGrowChart
import UMP.HIRecordedTrace

/-! # Guarded witnesses at every numerical event of the measured search

The recorder prepends instructions, so the suffix after a chosen event
is exactly the prefix of numerical work already performed. We transport
the guarded cursor invariant to the screened, paired-state model itself.
This keeps the actual copy masks, not just the pivot names.
-/
namespace UMP.HI.Reverse.Recorder
open Model Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {s : State V F} {ds es : List (Step2 V)} {c : Config V} {M : V → V → F}

def Guarded (c : Config V) (M : V → V → F) (ds : List (Step2 V)) : Prop :=
  ∀ l d prev, ds = l ++ d :: prev →
    ∃ t : State V F, ∃ j m, replaySteps M prev = t.A ∧ Spec c M (t,prev) ∧ c.model.Ready c.ChartSource j t ∧
      c.Changes c.ChartSource (c.start M) m t ∧
      (∀ x y, t.block x = t.block y → d.inside x = d.inside y) ∧
      d.Valid c.base t.A ∧ ∃ b, d.Two t.A d.g b

private theorem extend {k : ℕ} (h : Guarded c M ds) (sp : Spec c M (s,ds))
    (ctx : c.Context (c.History M) s) (ready : c.model.Ready c.ChartSource k s)
    (out : es = ds ∨ ∃ d, es = d :: ds)
    (ok : ∀ d, es = d :: ds →
      (∀ x y, s.block x = s.block y → d.inside x = d.inside y) ∧
        d.Valid c.base s.A ∧ ∃ b, d.Two s.A d.g b) : Guarded c M es := by
  rcases out with rfl|⟨d,rfl⟩
  · exact h
  intro l e prev eq
  cases l with
  | nil =>
    obtain ⟨m,tr⟩ := ctx.1.2.2.2
    cases eq
    exact ⟨s,k,m,sp.numeric,sp,ready,tr,ok _ rfl⟩
  | cons x xs => exact h xs e prev (List.cons.inj eq).2

private abbrev Aug (c : Config V) (F : Type) [Field F] [DecidableEq F] :=
  (actions (F := F) c).attach

private theorem eEq (a : c.Core s) (ds : List (Step2 V)) :
    (Aug c F).Edge (s,ds) = c.model.Edge s := by
  funext p i q j
  simp only [Edge,Aug,EventLog.attach,a.screen_edge,a.screen_vl]
  rfl

private theorem fEq (a : c.Core s) (ds : List (Step2 V)) :
    (Aug c F).Free (s,ds) = c.model.Free s := by
  funext p i j
  simp only [Free,Aug,EventLog.attach,a.screen_edge,a.screen_vl]
  rfl

private theorem fitEq (a : c.Core s) (ds : List (Step2 V)) :
    (Aug c F).Fits (s,ds) ↔ c.model.Fits s := by
  constructor
  · intro h
    constructor
    · rw [← fEq a ds]; exact h.free
    · rw [← eEq a ds]; exact h.edge
  · intro h
    constructor
    · rw [fEq a ds]; exact h.free
    · rw [eEq a ds]; exact h.edge

private def Rich (c : Config V) (M : V → V → F)
    (z : State V F × List (Step2 V)) : Prop :=
  c.Context (c.History M) z.1 ∧ Spec c M z ∧ Guarded c M z.2

private theorem law (bank : c.Bank) (iv : c.Invariant (c.Context (c.History M))) :
    (Aug c F).Law (Rich c M) where
  grow := by
    rintro ⟨s,ds⟩ k i j u v scan hi hj hu hv free edge
    obtain ⟨ctx,sp,log⟩ := scan.good
    have a := iv.core _ ctx
    change c.screen.vl s k i = some u at hu
    change c.screen.edge s u v = true at edge
    rw [a.screen_vl] at hu
    rw [a.screen_edge] at edge
    have g : c.model.Growing (c.Context (c.History M)) k i j s :=
      ⟨ctx,(fitEq a ds).mp scan.fits,by simpa only [Bound,eEq a] using scan.edge,
        by simpa only [LowerCursor,fEq a] using scan.free⟩
    obtain ⟨ok,fit,move⟩ := iv.paths.updates.law.grow g hi hj hu hv free edge
    let flag := c.model.edge s u (c.mate v)
    let next := (actions c).grow s k u v flag ds
    let t := c.discover s k u v flag
    have post : c.Core t := iv.core _ ok
    change Rich c M (c.discover s k u v (c.screen.edge s u (c.mate v)),
      (actions c).grow s k u v (c.screen.edge s u (c.mate v)) ds) ∧ _
    simp only [Aug,EventLog.attach,a.screen_edge]
    change Rich c M (t,next) ∧ (Aug c F).Fits (t,next) ∧ (Aug c F).Discovery (s,ds) (t,next) k i j
    refine ⟨⟨ok,(stable c M).grow _ sp _ _ _ _,?_⟩,(fitEq post next).mpr fit,?_⟩
    · have cg : c.model.Growing c.ChartSource k i j s :=
        ⟨⟨⟨ctx.1.1,ctx.1.2.1,ctx.1.2.2.1⟩,ctx.2⟩,g.fits,g.edge,g.free⟩
      have st : c.model.Mutation c.ChartSource s k t := .grow cg hi hj hu hv free edge
      apply extend log sp ctx st.ready
      · simp only [next,actions]
        split
        · exact .inr ⟨_,rfl⟩
        · exact .inl rfl
      intro d rec
      refine ⟨?_,a.record_grow_two (iv.space _ ctx) hu hv free edge rec⟩
      change next = d :: ds at rec
      simp only [next,actions] at rec
      split at rec
      · cases (List.cons.inj rec).1
        exact a.whole (iv.space _ ctx) (a.pair_whole (a.virgin hv free).1)
      · exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self ds.length) (congrArg List.length rec))
    · exact ⟨by rw [fEq post]; exact move.removed,
        by rw [fEq a,fEq post]; exact move.free,
        by rw [eEq a,eEq post]; exact move.edge⟩
  shrink := by
    rintro ⟨s,ds⟩ k h i j u v scan kh hh hi hj hu hv edge sep same
    obtain ⟨ctx,sp,log⟩ := scan.good
    have a := iv.core _ ctx
    change c.screen.vl s h i = some u at hu
    change c.screen.vl s (2*k+1-h) j = some v at hv
    change c.screen.edge s u v = true at edge
    rw [a.screen_vl] at hu hv
    rw [a.screen_edge] at edge
    have g : c.model.Inspecting (c.Context (c.History M)) k h i j s :=
      ⟨⟨ctx,(fitEq a ds).mp scan.fits,by simpa only [Bound,eEq a] using scan.edge,
        by simpa only [OpenBound,fEq a] using scan.free⟩,
        by simpa only [UpperCursor,eEq a] using scan.cursor⟩
    obtain ⟨ok,fit,move⟩ := iv.paths.updates.law.shrink g kh hh hi hj hu hv edge sep same
    let next := (actions c).join s k u v ds
    let t := c.merge s k u v
    have post : c.Core t := iv.core _ ok
    change Rich c M (t,next) ∧ (Aug c F).Fits (t,next) ∧ (Aug c F).Merger (s,ds) (t,next) k h i j
    refine ⟨⟨ok,(stable c M).join _ sp _ _ _,?_⟩,(fitEq post next).mpr fit,?_⟩
    · have cg : c.MergeScan s k u v := ⟨h,i,j,
        ⟨⟨⟨⟨ctx.1.1,ctx.1.2.1,ctx.1.2.2.1⟩,ctx.2⟩,g.fits,g.edge,g.free⟩,g.cursor⟩,
        kh,hh,hi,hj,hu,hv,edge,sep,same⟩
      apply extend log sp ctx cg.step.ready
      · simp only [next,actions]
        split
        · exact .inl rfl
        · split
          · split
            · exact .inl rfl
            · exact .inr ⟨_,rfl⟩
          · exact .inl rfl
      intro d rec
      refine ⟨?_,cg.record_two bank rec⟩
      change next = d :: ds at rec
      have ne : ds ≠ d :: ds := fun e => Nat.ne_of_lt (Nat.lt_succ_self ds.length) (congrArg List.length e)
      simp only [next,actions] at rec
      split at rec
      · exact (ne rec).elim
      · rename_i f _
        split at rec
        · split at rec
          · exact (ne rec).elim
          · cases (List.cons.inj rec).1
            exact a.whole (iv.space _ ctx) (fun _ _ e => f.whole s e)
        · exact (ne rec).elim
    · exact ⟨by rw [eEq post]; exact move.removed,
        by rw [fEq a,fEq post]; exact move.free,
        by rw [eEq a,eEq post]; exact move.edge⟩


theorem measured_guarded (bank : c.Bank) (iv : c.Invariant (c.Context (c.History M)))
    (init : c.Context (c.History M) (c.start M)) {w : ℕ} (sort : c.Sorted w) (k : ℕ) :
    Guarded c M (measuredSteps sort M k).1.state.2 := by
  have a := iv.core _ init
  have tab := a.readout (t := c.start M) (fun _ l => l) (fun _ _ e => e)
  have fit := (Model.Bins.of_table tab.read a.good iv.paths.width tab.input).fits a.bi tab.old
  have rich : Rich c M (c.start M,[]) := ⟨init,start _ _,by
    intro l d prev e; simp at e⟩
  have res := (law bank iv).rounds_spec rich ((fitEq a []).mpr fit) k
  unfold measuredSteps
  rw [Span.countRounds_val]
  cases e : (Aug c F).rounds k (c.start M,[]) with
  | done z => rw [e] at res; exact res.good.2.2
  | hit z j x y => rw [e] at res; exact res.1.2.2

end UMP.HI.Reverse.Recorder

namespace UMP.HI.Reverse
open Dictionary Cover Config Recorder Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}

theorem scheduleLog_guarded_full (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) (l : List (Step2 (Vertex n r (N+1)))) (d) (prev)
    (eq : (scheduleLog T N k).1.state.2 = l ++ d :: prev) :
    let M := fill (Stored.unpack T) (N+1)
    let c := setup s Z N
    ∃ t : State (Vertex n r (N+1)) F, ∃ j m, replaySteps M prev = t.A ∧ Recorder.Spec c M (t,prev) ∧
      c.model.Ready c.ChartSource j t ∧ c.Changes c.ChartSource (c.start M) m t ∧
      (∀ x y, t.block x = t.block y → d.inside x = d.inside y) ∧
      d.Valid c.base t.A ∧ ∃ b, d.Two t.A d.g b := by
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
  exact measured_guarded bk iv init sorted k l d prev eq

theorem scheduleLog_guarded (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) (l : List (Step2 (Vertex n r (N+1)))) (d) (prev)
    (eq : (scheduleLog T N k).1.state.2 = l ++ d :: prev) :
    let M := fill (Stored.unpack T) (N+1)
    let c := setup s Z N
    ∃ t : State (Vertex n r (N+1)) F, ∃ j m, replaySteps M prev = t.A ∧
      c.model.Ready c.ChartSource j t ∧ c.Changes c.ChartSource (c.start M) m t ∧
      (∀ x y, t.block x = t.block y → d.inside x = d.inside y) ∧
      d.Valid c.base t.A ∧ ∃ b, d.Two t.A d.g b := by
  obtain ⟨t,j,m,e,_,rest⟩ := scheduleLog_guarded_full h good bound k l d prev eq
  exact ⟨t,j,m,e,rest⟩

theorem scheduleLog_two (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) (l : List (Step2 (Vertex n r (N+1)))) (d) (prev)
    (eq : (scheduleLog T N k).1.state.2 = l ++ d :: prev) :
    let M := replaySteps (fill (Stored.unpack T) (N+1)) prev
    d.Valid (setup s Z N).base M ∧ ∃ b, d.Two M d.g b := by
  obtain ⟨t,_,_,e,_,_,_,v,b⟩ := scheduleLog_guarded h good bound k l d prev eq
  rw [e]
  exact ⟨v,b⟩

end UMP.HI.Reverse
