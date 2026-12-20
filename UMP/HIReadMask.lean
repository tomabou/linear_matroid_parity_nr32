import UMP.HIReadStop

/-!
# Executable input-prefix filtering and simulation

A raw state type includes malformed arrays. Screen out wrong-side
slots and same-side contacts so that a basis-first prefix is always
legal, then prove literal equality of the results on every reachable
execution, including early exits.
-/

namespace UMP.HI
open Model

variable {V F S : Type}

theorem sweep_same {f g : ℕ → S → Result S V} (I : ℕ → S → Prop)
    {H : S → ℕ → V → V → Prop} {s : S} (n : ℕ) (start : I 0 s)
    (step : ∀ j < n, ∀ t, I j t → Ensures (I (j+1)) H (g j t))
    (same : ∀ j < n, ∀ t, I j t → f j t = g j t) :
    sweep f n s = sweep g n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := sweep_spec I n s start (fun j (hj : j < n) => step j (by omega))
    rw [sweep,sweep,ih (fun _ h => step _ (by omega)) (fun _ h => same _ (by omega))]
    cases e : sweep g n s with
    | hit => rfl
    | done t =>
      rw [e] at a
      exact same _ (by omega) t a

namespace Config

variable [Field F] [DecidableEq V] [DecidableEq F] [Fintype V]
  {c : Config V} {s : State V F} {k h i j : ℕ} {P : State V F → Prop}

def screen (c : Config V) : Model (State V F) V :=
  {c.model with
    vl := fun s p i =>
      (s.vl.read p i).filter (fun x => c.base x == decide (p%2 = 0))
    edge := fun s x y => (c.base x != c.base y) && HI.edge s.A x y}

theorem Core.screen_vl (a : c.Core s) : c.screen.vl s = c.model.vl s := by
  funext p i
  change (s.vl.read p i).filter _ = s.vl.read p i
  cases e : s.vl.read p i with
  | none => rfl
  | some x =>
    have eq := a.good.side _ _ (VL.member e)
    have yes : c.base x = decide (p%2 = 0) := Bool.eq_iff_iff.mpr (by simp [eq])
    simp [yes]

theorem Core.screen_edge (a : c.Core s) : c.screen.edge s = c.model.edge s := by
  funext x y
  change ((c.base x != c.base y) && HI.edge s.A x y) = HI.edge s.A x y
  cases e : HI.edge s.A x y with
  | false => simp
  | true => simp [a.bi.flip (edge_iff.mp e)]

namespace Invariant

variable (a : c.Invariant P)
include a

theorem lower_same (r : c.model.Ready P k s) : c.screen.lower k s = c.model.lower k s := by
  have law := a.paths.updates.law
  have row : ∀ i < (c.model (F := F)).width, ∀ t, c.model.Growing P k i 0 t →
      Ensures (c.model.Growing P k (i+1) 0) (c.model.Hit P)
        (sweep (c.model.growOne k i) c.input.length t) := by
    intro i hi t ht
    exact (sweep_spec (c.model.Growing P k i) _ t ht
      (fun _ hj _ g => law.growOne_spec g hi hj)).map (fun _ g => g.endRow)
  refine sweep_same (fun i => c.model.Growing P k i 0) _ r.start row ?_
  intro i hi t ht
  refine sweep_same (c.model.Growing P k i) _ ht
    (fun _ hj _ g => law.growOne_spec g hi hj) ?_
  intro j _ z g
  have core := a.core _ g.good
  simp only [growOne,core.screen_vl,core.screen_edge]
  rfl

theorem bucket_same (r : c.model.Inspecting P k h 0 0 s) (kh : k < h) (hh : h ≤ 2*k+1) :
    c.screen.upperBucket k h s = c.model.upperBucket k h s := by
  have law := a.paths.updates.law
  have row : ∀ i < (c.model (F := F)).width, ∀ t, c.model.Inspecting P k h i 0 t →
      Ensures (c.model.Inspecting P k h (i+1) 0) (c.model.Hit P)
        (sweep (c.model.inspectOne k h i) (Fintype.card V) t) := by
    intro i hi t ht
    exact (sweep_spec (c.model.Inspecting P k h i) _ t ht
      (fun _ hj _ g => law.inspectOne_spec g kh hh hi hj)).map (fun _ g => g.endRow)
  refine sweep_same (fun i => c.model.Inspecting P k h i 0) _ r row ?_
  intro i hi t ht
  refine sweep_same (c.model.Inspecting P k h i) _ ht
    (fun _ hj _ g => law.inspectOne_spec g kh hh hi hj) ?_
  intro j _ z g
  have core := a.core _ g.good
  simp only [inspectOne,core.screen_vl,core.screen_edge]
  rfl

theorem round_same (r : c.model.Ready P k s) : c.screen.round k s = c.model.round k s := by
  have law := a.paths.updates.law
  have spec := law.lower_spec r
  rw [Model.round,Model.round,a.lower_same r]
  cases e : c.model.lower k s with
  | hit => rfl
  | done t =>
    rw [e] at spec
    change c.model.Grown P k t at spec
    change c.screen.upper k t = c.model.upper k t
    exact sweep_same (fun z => c.model.Inspecting P k (k+1+z) 0 0) _ spec.start
      (fun z hz _ g => law.upperBucket_spec (h := k+1+z) g (by omega) (by omega))
      (fun z hz _ g => a.bucket_same (h := k+1+z) g (by omega) (by omega))

theorem rounds_same (ok : P s) (fit : c.model.Fits s) (k : ℕ) :
    c.screen.rounds k s = c.model.rounds k s :=
  sweep_same (c.model.Ready P) k (initial ok fit)
    (fun _ _ _ g => a.paths.updates.law.round_spec g) (fun _ _ _ g => a.round_same g)

end Invariant
end Config
end UMP.HI
