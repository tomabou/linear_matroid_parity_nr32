import UMP.HITwoGrowOutside
import UMP.HIInputClosure

/-!
# Exterior contacts of a pivot in a basis chart

For a pivot at any guarded prefix, its exterior contact set is a subset
of one live axis. The bound does not count reserved names or use a
full ambient scan as an implementation.
-/

namespace UMP.HI.Reverse
open Dictionary Augment Cover Config Finset

variable {F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Vertex n r (N+1)) F}
    {d : Step2 (Vertex n r (N+1))}

theorem pivot_outside_card (h : Completed A s Z) (bound : 2*n ≤ N)
    (tr : (setup s Z N).Changes (setup s Z N).ChartSource
      ((setup s Z N).start (padded h (N+1))) m t)
    (whole : ∀ x y, t.block x = t.block y → d.inside x = d.inside y)
    (valid : d.Valid (setup s Z N).base t.A) :
    (univ.filter (fun z => d.inside z = false ∧ edge t.A d.g z = true)).card ≤
      (if d.tipRow then r else 2*n) := by
  let c := setup s Z N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have a : c.Seed (padded h (N+1)) := by
    rw [← fill_eq]
    exact seed _
  have init := a.stage (support_padded h)
  have outside := (tr.outside_pool init (setup_bank bound) off_input ne whole valid).2.2
  have pool := (tr.pool_from_chart (setup_bank bound) off_input ne).2.2
  have size := initial_parts (s := s) (Z := Z) (padded h (N+1))
  dsimp only at size
  rw [input_size,h.2] at size
  let b := if d.tipRow then 0 else 1
  have sub : univ.filter (fun z => d.inside z = false ∧ edge t.A d.g z = true) ⊆
      part c.base b t.pool := by
    intro z hz
    obtain ⟨out,e⟩ := (mem_filter.mp hz).2
    have adj := edge_iff.mp e
    have side := valid.bip.flip adj
    rw [valid.sideG] at side
    refine mem_filter.mpr ⟨outside _ out adj.symm,?_⟩
    change (!d.tipRow) ≠ c.base z at side
    cases h₁ : c.base z <;> cases h₂ : d.tipRow <;> simp [h₁,h₂,b] at side ⊢
  apply le_trans (card_le_card sub)
  apply (pool.size b).trans_le
  cases e : d.tipRow
  · simpa only [b,e,Bool.false_eq_true,ite_false] using size.2
  · simpa only [b,e,ite_true] using size.1

end UMP.HI.Reverse
