import UMP.HIOrderGrow

/-!
# First-neighbor order on finite guarded histories

The history starts at the supplied matrix. Its guards retain the labels,
forest, origins and supply on every source state. No closure of those
facts, or additional invariant at the initial chart, is requested.
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k : ℕ} {A : V → V → F}

def History (c : Config V) (A : V → V → F) (s : State V F) :=
  c.LabelState s ∧ c.FirstOrder s ∧ c.BlockOrder s ∧
    ∃ m, c.Changes (c.Context (fun u => c.LabelState u ∧ c.FirstOrder u ∧ c.BlockOrder u)) (c.start A) m s

theorem Seed.history (a : c.Seed A) : c.History A (c.start A) :=
  ⟨a.labels,a.table.ord.so1,.start _ _,0,.refl⟩

theorem history_core (s : State V F) (h : c.Context (c.History A) s) : c.Core s :=
  h.1.1.core h.2.2.1 h.1.2.1

theorem History.step (step : c.model.Mutation (c.Context (c.History A)) s k t)
    (lab : c.LabelState t) (so : c.FirstOrder t) (order : c.BlockOrder t) : c.History A t := by
  have h := step.ready.good
  obtain ⟨m,hist⟩ := h.1.2.2.2
  have g : c.Context (fun u => c.LabelState u ∧ c.FirstOrder u ∧ c.BlockOrder u) s := ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.2⟩
  refine ⟨lab,so,order,m+1,.next (k := k) hist ?_⟩
  cases step with
  | grow a hi hj hu hv free edge =>
    exact .grow ⟨g,a.fits,a.edge,a.free⟩ hi hj hu hv free edge
  | blossom a kh hh hi hj hu hv edge sep same =>
    exact .blossom ⟨⟨g,a.fits,a.edge,a.free⟩,a.cursor⟩ kh hh hi hj hu hv edge sep same

structure RankRules (c : Config V) (A : V → V → F) : Prop where
  first : ∀ {s k t}, c.model.Mutation (c.Context (c.History A)) s k t → c.FirstOrder t

theorem RankRules.search (a : c.RankRules A) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (inv : ∀ y ∈ c.input, c.mate (c.mate y) = y) :
    c.SearchRules (c.History A) := by
  have fork : ∀ {s k h i j u v}, c.model.Inspecting (c.Context (c.History A)) k h i j s →
      k < h → h ≤ 2*k+1 → i < (c.model (F := F)).width → j < (c.model (F := F)).width →
      c.model.vl s h i = some u → c.model.vl s (2*k+1-h) j = some v →
      c.model.edge s u v = true → c.model.separate s u v = true →
      c.model.sameRoot s u v = true → ∀ f, s.fork u v = some f →
        c.ArmData s u v f ∧ (f.left = f.right → c.Joint s f) := by
    intro s k h i j u v scan kh _ _ _ high low _ sep _ f found
    have core := history_core _ scan.good
    have order := scan.good.1.2.2.1
    obtain ⟨p,old⟩ := scan.good.2.2
    obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ high
    obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ low
    apply scan.good.1.1.arms core p old lx ly found
    refine ⟨?_,fun _ arr => order.arrival core p old lx ly found arr,
      fun eq z ins => (order.joint core p old lx ly found eq ins).trans (order.parent z)⟩
    have lt : (c.tree s).level v < (c.tree s).level u := by omega
    exact scan.good.1.1.entry.strict core p old lx ly found (bne_iff_ne.mp sep) lt
  have pre := SearchRules.preOf (c := c) (P := c.History A) bank history_core fork
  refine ⟨history_core,fork,?_⟩
  intro s k t step
  exact History.step step
    (pre.labels bank ne inv step step.ready.good.2.2.1 step.ready.good.1.1) (a.first step)
    (pre.blockOrder ne step step.ready.good.2.2.1 step.ready.good.2.2.2 step.ready.good.1.2.2.1)

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r N a : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}

theorem metered_from_ranks (hs : Independent A s) (bound : 2*n ≤ N)
    (rules : (setup s (Blocks.active A s) N).RankRules (chartAt A s N)) (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let P := c.History (chartAt A s N)
    let z := execute A s N k
    let t := z.1.state
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      c.Context P t ∧ c.Space t ∧
      (∃ m, c.Changes (c.Context P) (c.start (chartAt A s N)) m t ∧
        t.used ≤ m ∧ m + (c.inputBlocks t).card ≤ 2*n) ∧
      Ensures (Pause A s N k) (c.model.Hit (c.Context P)) z.1 := by
  have a := rules.search (setup_bank bound)
    (fun y hy => (setup_lines.distinct y hy).symm) setup_lines.inv
  exact metered_from_rules hs bound a (seed (N := N) (Blocks.table A s)).history k

theorem fastStep_from_ranks (ha : 1 ≤ a) (hs : Ready A a s)
    (rules : (setup s (Blocks.active A s) (2*n+r)).RankRules (chartAt A s (2*n+r))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r := by
  have h := rules.search (setup_bank (Nat.le_add_right _ _))
    (fun y hy => (setup_lines.distinct y hy).symm) setup_lines.inv
  exact fastStep_from_rules ha hs h (seed (N := 2*n+r) (Blocks.table A s)).history

end UMP.HI.Reverse
