import UMP.HIInput
import UMP.HIStampJoined
import UMP.ReserveTests

/-!
# Certified outcomes on the numerical input

Only the test counter of the HI scheduler is bounded here. On a normal
stop the true exchange minors satisfy the price bound. In particular
the distance lower bound is available directly to the next layer.
-/

namespace UMP.HI.Reverse
open Config Dictionary Augment Cover
variable {F : Type} [Field F] [DecidableEq F] {n r k N : ℕ}
    {A : PairMatrix F r n} {s : UMP.Selection n}

def Pause (A : PairMatrix F r n) (s : UMP.Selection n) (N k : ℕ)
    (t : State (Vertex n r (N+1)) F) : Prop :=
  let c := setup s (Blocks.active A s) N
  let D := c.frozen t k
  D.Clock (c.view t).time ∧ D.Inspected (c.view t).time t.A ∧ D.Feasible t.A ∧
  (∃ h : Completed A s (Blocks.active A s), Result h (embed n r (N+1)) c t k) ∧
  Layers.Ready A k s

theorem metered (hs : Independent A s)
    {P : State (Vertex n r (N+1)) F → Prop}
    (tree : (setup s (Blocks.active A s) N).SearchTree P)
    (forked : (setup s (Blocks.active A s) N).Forked P)
    (ok : P ((setup s (Blocks.active A s) N).start (chartAt A s N)))
    (stock : ∀ t, P t → (setup s (Blocks.active A s) N).Stock t)
    (pool : ∀ t, P t → PendingPool t) (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let z := execute A s N k
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      Ensures (Pause A s N k) (c.model.Hit P) z.1 := by
  let c := setup s (Blocks.active A s) N
  obtain ⟨h,_⟩ := Certified.table_spec hs
  have ho := ok
  rw [chartAt_eq h] at ho
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  obtain ⟨hr,hc⟩ := initial_parts (s := s) (Z := Blocks.active A s) (padded h (N+1))
  have z := tree.meter ho (support_padded h) stock pool ne hr hc sorted k
  obtain ⟨he,hlen,hz⟩ := z
  rw [input_size] at hlen
  dsimp only
  rw [execute_eq]
  rw [chartAt_eq h]
  refine ⟨he,hlen.trans (Nat.mul_le_mul_left _ h.2.le),?_⟩
  rw [he] at hz ⊢
  cases e : (setup s (Blocks.active A s) N).before (padded h (N+1)) k with
  | hit => rwa [e] at hz
  | done t =>
    rw [e] at hz
    obtain ⟨ht,hi,hf⟩ := hz
    have cert := joined_tracked h tree forked ho e
    refine ⟨ht,hi,hf,⟨h,cert⟩,hs,?_⟩
    intro v g
    obtain ⟨u,hu,hle⟩ := nearest g
    exact (cert.shortest hu).trans hle

/-- No abstract distance oracle between the stopped search and the pass. -/
theorem Pause.advance {w : State (Vertex n r (N+1)) F}
    (p : Pause A s N k w) (hk : 1 ≤ k) :
    Layers.Segment A s (k+1) (UMP.Reserve.once A k s).answer :=
  UMP.Reserve.once_spec hk p.2.2.2.2

end UMP.HI.Reverse
