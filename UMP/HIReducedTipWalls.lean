import UMP.HICycleOrderTrace

/-!
# Tip contacts inside every registered cut

A labeled old tip is sealed in the current block. Its neighbors other
than its own bud are labeled. A new registration includes the entire
block and drops a pending vertex, so these other neighbors cannot fall
outside the new cut. Earlier cuts keep the exact old tip contacts.
-/

namespace UMP.HI.Config
open Finset

variable {V F : Type} [Field F] {s t : State V F}

/-- The first coordinate of a stored pair is its tip. -/
structure TipWalls (s : State V F) : Prop where
  marked : ∀ H ∈ s.cuts, ∀ z ∈ H, s.labeled z = true
  own : ∀ e ∈ s.dummy, Adj s.A e.1 e.2
  unique : ∀ e ∈ s.dummy, ∀ f ∈ s.dummy, e.2 = f.2 → e = f
  tipUnique : ∀ e ∈ s.dummy, ∀ f ∈ s.dummy, e.1 = f.1 → e = f
  separate : ∀ e ∈ s.dummy, ∀ f ∈ s.dummy, ¬Adj s.A e.1 f.1
  fence : ∀ H ∈ s.cuts, ∀ e ∈ s.dummy, e.1 ∈ H →
    ∀ y, Adj s.A e.1 y → y ∈ H ∨ y = e.2

variable [DecidableEq V] [Fintype V] {k : ℕ} {d : Step2 V} {c : Config V}

/-- The pending exception at a registration cannot be a labeled
neighbor. This argument covers both fresh and inherited buds. -/
theorem TipWalls.registered (h : TipWalls s) (a : TipPaths s)
    {mask : V → Bool} {b : V} (reg : s.Register t k mask b) {e : V × V}
    (mem : e ∈ s.dummy) {H : Finset V} (cut : H ∈ t.cuts)
    (inside : e.1 ∈ H) {y : V} (hit : Adj s.A e.1 y) : y ∈ H ∨ y = e.2 := by
  rw [reg.cuts] at cut
  rcases mem_insert.mp cut with rfl | old
  · by_cases eq : y = e.2
    · exact Or.inr eq
    have near := (a e mem).2.1 y hit
    have lab := reg.keep y ((a e mem).2.2 y hit eq).1
    exact .inl (State.in_cut.mpr ⟨(reg.whole _ _ near).symm.trans
      (State.in_cut.mp inside).1, fun eq => by subst y; simp [reg.bud.2] at lab⟩)
  · exact h.fence H old e mem inside y hit

theorem TipWalls.mark (h : TipWalls s) {mask : V → Bool} {b : V}
    (reg : s.Register t k mask b) :
    ∀ H ∈ t.cuts, ∀ z ∈ H, t.labeled z = true := by
  rw [reg.cuts]
  intro H m z mz
  rcases mem_insert.mp m with rfl | old
  · exact reg.assign z (State.in_cut.mp mz).1 (State.in_cut.mp mz).2
  · exact reg.keep z (h.marked _ old z mz)

theorem TipWalls.inherit (h : TipWalls s) (a : TipPaths s)
    {mask : V → Bool} {b : V} (reg : s.Register t k mask b)
    (same : t.A = s.A) (eq : t.dummy = s.dummy) : TipWalls t := by
  refine ⟨h.mark reg,?_,?_,?_,?_,?_⟩
  · rw [same,eq]; exact h.own
  · rw [eq]; exact h.unique
  · rw [eq]; exact h.tipUnique
  · rw [same,eq]; exact h.separate
  · rw [same,eq]
    exact fun _ m _ mem ins _ edge => h.registered a reg mem m ins edge

theorem TipWalls.pivot (h : TipWalls s) (a : TipPaths s) (v : d.Valid c.base s.A)
    (reg : s.Register t k d.inside d.bud) (matrix : t.A = d.after s.A)
    (dummy : t.dummy = insert (d.tip,d.bud) s.dummy)
    (fresh : ∀ z, s.labeled z = true → d.old z) : TipWalls t := by
  have stable (e) (m : e ∈ s.dummy) (z) :
      Adj t.A e.1 z ↔ Adj s.A e.1 z := by
    rw [matrix]
    exact v.unchanged (fresh _ (a e m).1) (fun w nw => reg.whole _ _ ((a e m).2.1 w nw))
  have away (e) (m : e ∈ s.dummy) : ¬Adj t.A e.1 d.tip := by
    intro ne
    exact (v.old_of_adj ((stable e m _).mp ne).symm).2 rfl
  have old (e) (m : e ∈ s.dummy) : e.2 ≠ d.bud :=
    (v.old_of_adj (h.own e m).symm).1
  refine ⟨h.mark reg,?_,?_,?_,?_,?_⟩
  · rw [dummy]
    intro e me
    rcases mem_insert.mp me with rfl|m
    · rw [matrix]; exact v.bud_tip.symm
    · exact (stable e m _).mpr (h.own e m)
  · rw [dummy]
    intro e me f mf eq
    rcases mem_insert.mp me with rfl|m <;> rcases mem_insert.mp mf with rfl|n
    · rfl
    · exact (old f n eq.symm).elim
    · exact (old e m eq).elim
    · exact h.unique e m f n eq
  · rw [dummy]
    intro e me f mf eq
    rcases mem_insert.mp me with rfl|m <;> rcases mem_insert.mp mf with rfl|n
    · rfl
    · exact ((fresh _ (a f n).1).2 eq.symm).elim
    · exact ((fresh _ (a e m).1).2 eq).elim
    · exact h.tipUnique e m f n eq
  · rw [dummy]
    intro e me f mf edge
    rcases mem_insert.mp me with rfl|m <;> rcases mem_insert.mp mf with rfl|n
    · rw [matrix] at edge; exact v.preserved.flip edge rfl
    · exact away f n edge.symm
    · exact away e m edge
    · exact h.separate e m f n ((stable e m _).mp edge)
  · rw [dummy]
    intro H cut e me ins z edge
    rcases mem_insert.mp me with rfl|m
    · rw [reg.cuts] at cut
      rcases mem_insert.mp cut with rfl|oldcut
      · by_cases eq : z = d.bud
        · exact .inr eq
        · rw [matrix] at edge
          exact .inl (State.in_cut.mpr ⟨Bool.eq_true_of_not_eq_false
            (fun out => v.no_tip out edge),eq⟩)
      · exact ((fresh d.tip (h.marked _ oldcut _ ins)).2 rfl).elim
    · exact h.registered a reg m cut ins ((stable e m z).mp edge)

variable [DecidableEq F]

theorem TipWalls.step (h : TipWalls s) (a : TipPaths s)
    (pre : c.BeforeStep (F := F) c.ChartSource)
    (step : c.model.Mutation c.ChartSource s k t) : TipWalls t := by
  have good := step.ready.good
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | @grow i j u y _ _ _ slot inp un edge =>
    obtain ⟨line,_,_,_⟩ := loc.virgin inp un
    have lab : s.labeled u = true := (loc.ord.slots _ _ _ slot).1
    change TipWalls (c.discover s k u y (c.model.edge s u (c.mate y)))
    cases flag : c.model.edge s u (c.mate y) with
    | false =>
      change TipWalls (c.plain s u y)
      refine ⟨?_,h.own,h.unique,h.tipUnique,h.separate,h.fence⟩
      intro H m z mz
      have prev := h.marked H m z mz
      simp [plain,lower,prepare,prev]
    | true =>
      let d := c.make s u y (c.pair y)
      have v : c.PivotData s (c.instant s k u y d) k d :=
        immediate_data loc sp line rfl lab (edge_iff.mp edge) (edge_iff.mp flag)
      exact h.pivot a v.valid v.register v.matrix rfl v.extension.toSplice.fresh
  | @blossom l i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change TipWalls (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact h.pivot a (m.valid loc.toCore sp) (m.register loc sp r) rfl rfl m.splice.fresh
    · rw [reuse_eq eq found]
      have tr := p.tracked
      have ent := p.walks.entry p.simple tr.dormant tr.names found
      have b := tr.names.inherit_of_entry tr.exits tr.dormant p.simple found eq r.known ent
      exact h.inherit a (b.register c k x y) rfl rfl

theorem TipWalls.trace (bank : c.Bank) {A : V → V → F} {m : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) m s) : TipWalls s := by
  induction tr with
  | refl => constructor <;> simp [Config.start]
  | next prev step ih => exact ih.step (TipPaths.trace bank prev) bank.beforeChart step

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_tip_walls (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) : TipWalls t := by
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  exact TipWalls.trace (setup_bank bound) tr

end UMP.HI.Reverse
