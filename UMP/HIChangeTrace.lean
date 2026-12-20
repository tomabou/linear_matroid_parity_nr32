import UMP.HICapacity

/-!
# Tracing the guarded mutations up to the first contact or pause

The certificate follows the same scheduler as the metered run.
The upper bound counts ordinary Grow and bud reuse as well as pivots.
-/

namespace UMP.HI.Config
variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k : ℕ} {P : State V F → Prop}

theorem Changes.used (tr : c.Changes P s k t) :
    s.used ≤ t.used ∧ t.used ≤ s.used + k := by
  induction tr with
  | refl => simp
  | @next m u l t _ step ih =>
    have count : t.used = u.used ∨ t.used = u.used+1 := by
      cases step with
      | @grow i j x y =>
        change (c.discover u l x y _).used = _ ∨ (c.discover u l x y _).used = _
        unfold discover
        split
        · exact .inr rfl
        · exact .inl rfl
      | @blossom h i j x y =>
        change (c.merge u l x y).used = _ ∨ (c.merge u l x y).used = _
        unfold merge
        split
        · exact .inl rfl
        · split
          · split
            · exact .inl rfl
            · exact .inr rfl
          · exact .inl rfl
    omega

theorem Invariant.trace (inv : c.Invariant P) {A : V → V → F}
    (ok : P (c.start A)) (k : ℕ) :
    ∃ m, c.Changes P (c.start A) m (c.before A k).state := by
  let seen := fun z => ∃ m, c.Changes P (c.start A) m z
  have strong : c.model.Law (fun z => P z ∧ seen z) := by
    apply inv.paths.updates.law.strengthen
    rintro s l t step ⟨m,tr⟩
    exact ⟨m+1,.next tr step⟩
  have a := inv.core _ ok
  have tab := a.readout (t := c.start A) (fun _ l => l) (fun _ _ e => e)
  have res := strong.rounds_spec ⟨ok,0,.refl⟩
    ((Model.Bins.of_table tab.read a.good inv.paths.width tab.input).fits a.bi tab.old) k
  unfold before
  cases e : c.model.rounds k (c.start A) with
  | done t => rw [e] at res; exact res.good.2
  | hit t j x y => rw [e] at res; exact res.1.2

theorem Invariant.measured_trace (inv : c.Invariant P) {A : V → V → F}
    (ok : P (c.start A)) {r : ℕ} (sorted : c.Sorted r) (k : ℕ) :
    ∃ m, c.Changes P (c.start A) m (measured sorted A k).1.state := by
  have a := inv.core _ ok
  have tab := a.readout (t := c.start A) (fun _ l => l) (fun _ _ e => e)
  have fit := (Model.Bins.of_table tab.read a.good inv.paths.width tab.input).fits a.bi tab.old
  rw [measured,Model.Span.countRounds_val,inv.rounds_same ok fit]
  exact inv.trace ok k

theorem Changes.weaken {Q : State V F → Prop} (tr : c.Changes (fun z => P z ∧ Q z) s k t) :
    c.Changes P s k t := by
  induction tr with
  | refl => exact .refl
  | next _ step ih =>
    cases step with
    | grow g i j u v b e => exact .next ih (.grow ⟨g.good.1,g.fits,g.edge,g.free⟩ i j u v b e)
    | blossom g kh hh i j u v b e h =>
      exact .next ih (.blossom ⟨⟨g.good.1,g.fits,g.edge,g.free⟩,g.cursor⟩ kh hh i j u v b e h)

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}

theorem execute_trace (bound : 2*n ≤ N)
    {P : State (Vertex n r (N+1)) F → Prop}
    (law : (setup s (Blocks.active A s) N).GeometryLaw P)
    (ok : P ((setup s (Blocks.active A s) N).start (chartAt A s N))) (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let t := (execute A s N k).1.state
    c.Supply t ∧ ∃ m, c.Changes P (c.start (chartAt A s N)) m t ∧
      t.used ≤ m ∧ m + (c.inputBlocks t).card ≤ 2*n := by
  let c := setup s (Blocks.active A s) N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have inv := law.recover (setup_bank bound) ne
  have initial := setup_supply A s N
  obtain ⟨m,tr⟩ := inv.measured_trace ⟨ok,initial⟩ sorted k
  have w := tr.weaken
  obtain ⟨sup,lim⟩ := law.changes (setup_bank bound) ne initial w
  have start := initial.credit.bound
  simp only [input_size] at start
  dsimp only
  rw [execute_eq]
  exact ⟨sup,m,w,by simpa [Config.start] using w.used.2,lim.trans ((Nat.le_add_left _ _).trans start)⟩

end UMP.HI.Reverse
