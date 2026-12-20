import UMP.HIPivotSparse
import UMP.HIMergeRank
import UMP.HIRecordSteps

/-! # Two entrances at an actual guarded HI merge

The inside endpoint of a contact to the predecessor is pending. The
stored path to a contact vertex therefore reaches that endpoint exactly
after the predecessor's path. Cancelling this common prefix in the
splice rule places it at the head of one of the two strict arms. This
argument ranges over all old vertices, including retired ones.
-/
namespace UMP.HI.Config
open Reverse

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {s : State V F} {x y g : V} {c : Config V} {k : ℕ}
    {f : Fork V} {d : Step2 V} {ds : List (Step2 V)}

theorem NewArm.two (m : c.NewArm s f g) (core : c.Core s) (entry : Entry s)
    (found : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true) :
    (c.step s f g).Two s.A g (f.low.head?.getD g) := by
  apply Step2.Two.ordinary core.ord m.branch
  intro z old inside _ par un
  have known := (m.branch.ancestor z old inside).1
  have nl : s.labeled z = false := Bool.eq_false_iff.mpr un
  have arm := m.entry z (by rwa [make_old old] at inside) nl
  have next (w : V) (lw : s.labeled w = true) (mw : z ∈ s.path w) :
      (suffix (s.path w) f.left).head? = some z := by
    obtain ⟨tail,pre⟩ := entry.path w lw z ⟨known,nl⟩ mw
    have split := m.splice.meet w lw (List.any_eq_true.mpr ⟨z,mw,inside⟩)
    change s.parent z = f.left at par
    rw [par] at pre
    have eq : suffix (s.path w) f.left = z :: tail :=
      List.append_cancel_left (split.symm.trans pre)
    rw [eq];rfl
  obtain ⟨_,_,_,hi,lo⟩ := s.fork_spec found
  rcases List.mem_append.mp arm with high|low
  · have first := m.first
    rw [hi] at first
    exact Or.inl (Option.some.inj ((next x lx (tail_sub (hi ▸ high))).symm.trans first))
  · rw [← m.same] at lo
    rw [lo,next y ly (tail_sub (lo ▸ low))]
    exact Or.inr rfl

theorem MergeScan.two (h : c.MergeScan s k x y) (bank : c.Bank)
    (found : s.fork x y = some f) (same : f.left = f.right)
    (first : f.high.head? = some g) :
    (c.step s f g).Two s.A g (f.low.head?.getD g) := by
  obtain ⟨v,m⟩ := (h.found bank found).2 same
  cases Option.some.inj (m.first.symm.trans first)
  obtain ⟨lx,ly,_⟩ := h.contacts bank
  exact m.two (bank.beforeChart.core _ h.step.ready.good) h.step.ready.good.1.1.entry found lx ly

/-- The recorder prepends a pivot only on the insertion branch. Recover
its two concrete arm heads and the pre-state numerical validity from
the guarded scan, with no post-state invariant. -/
theorem MergeScan.record_two (h : c.MergeScan s k x y) (bank : c.Bank)
    (record : (Recorder.actions c).join s k x y ds = d :: ds) :
    d.Valid c.base s.A ∧ ∃ l, d.Two s.A d.g l := by
  have impossible (e : ds = d :: ds) : False := by
    have := congrArg List.length e
    simp at this
  simp only [Recorder.actions] at record
  cases found : s.fork x y with
  | none => exact (impossible (by simpa only [found] using record)).elim
  | some f =>
    simp only [found] at record
    by_cases same : f.left = f.right
    · rw [ite_eq_left same] at record
      cases first : f.high.head? with
      | none => exact (impossible (by simpa only [first] using record)).elim
      | some v =>
        simp only [first,List.cons.injEq,and_true] at record
        subst d
        obtain ⟨z,m⟩ := (h.found bank found).2 same
        cases Option.some.inj (m.first.symm.trans first)
        have pre := bank.beforeChart (F := F)
        have ok := h.step.ready.good
        exact ⟨m.valid (pre.core _ ok) (pre.space _ ok),_,h.two bank found same m.first⟩
    · exact (impossible (by simpa only [ite_eq_right same] using record)).elim

end UMP.HI.Config
