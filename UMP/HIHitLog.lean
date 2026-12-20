import UMP.HIHitShape

/-! # Recover the exact pivot log at a positive contact -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_log (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    ∃ ps, Log (Set.range (embed n r (N+1))) (chartAt A s N) t ps := by
  let c := setup s (Blocks.active A s) N
  let P := c.Context (c.History (chartAt A s N))
  let O := Set.range (embed n r (N+1))
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have rules : Rules c P O := rules_of_invariant
    (((input_rankRules hs bound).search (setup_bank bound) ne setup_lines.inv).invariant
      (setup_bank bound) ne) setup_free
  have trace {z m} (tr : c.Changes P (c.start (chartAt A s N)) m z) :
      ∃ ps, Log O (chartAt A s N) z ps := by
    induction tr with
    | refl => exact ⟨_,Log.start _ _⟩
    | next _ step ih => exact rules.preserve step ih
  have h := (metered_input hs bound k).2.2.2.2.1
  rw [hit] at h
  obtain ⟨m,tr,_⟩ := h
  exact trace tr

theorem hit_data (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    c.Context (c.History (chartAt A s N)) t ∧ t.labeled x = true ∧ t.labeled y = true ∧
      Adj t.A x y ∧ (t.path x).head? ≠ (t.path y).head? := by
  intro c
  have a := (metered_input hs bound k).2.2.2.2.2
  rw [hit] at a
  change c.model.Hit (c.Context (c.History (chartAt A s N))) t j x y at a
  obtain ⟨ctx,_,edge,_,diff,h,i,q,l,xs,ys,_⟩ := a
  have core := history_core _ ctx
  exact ⟨ctx,(core.ord.slots _ _ _ xs).1,(core.ord.slots _ _ _ ys).1,edge_iff.mp edge,
    by simpa [Config.model,Config.interface] using diff⟩

end UMP.HI.Reverse
