import UMP.HIMergeSegments

/-!
# The two cuts avoid all the fragments below the high contact

The rank exception for a retired vertex in an old fragment has to be
accounted for. At equal height, even that vertex occurs before the new
batch. The inserted tip has a singleton fragment.
-/

namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {x y a z u v : V} {k m : ℕ}
    {f : Fork V} {A : V → V → F} {L R : List V}

theorem MergeScan.earlier_position (h : c.MergeScan s k x y) (bank : c.Bank)
    (found : s.fork x y = some f) (pend : Pending s z)
    (lz : (c.merge s k x y).labeled z = true) (la : s.labeled a = true) :
    (c.merge s k x y).pos a < (c.merge s k x y).pos z := by
  have ok := h.step.ready.good
  have pre := bank.beforeChart (F := F)
  have loc := pre.table _ ⟨ok,ok.2.2.1.tracked.table⟩
  have lim := loc.budget a la
  by_cases eq : f.left = f.right
  · obtain ⟨g,b⟩ := (h.found bank found).2 eq
    rw [b.merge found] at lz ⊢
    let d := c.step s f g
    let w := s.pivot d
    let t := c.insertArm s k x y f d
    have oz : d.old z := (pre.space _ ok).old (.inr pend.1)
    have mem : z ∈ w.batch c f := by
      change (s.labeled z || z == d.tip || (w.batch c f).contains z) = true at lz
      simpa [pend.2,oz.2] using lz
    have ext : c.Extension s t d := b.splice.extend
    have pos : t.pos z = s.bound + 1 + (w.batch c f).idxOf z :=
      (State.install_new (c := c) (paths := w.armsPath f x y) (ret := some (d.g,d.bud)) mem).2.2
    change t.pos a < t.pos z
    rw [pos,ext.pos _ (.inl la),State.shift,ite_eq_right (ext.fresh _ la).2]
    split <;> omega
  · rw [reuse_eq eq found] at lz ⊢
    have mem : z ∈ s.batch c f := by
      change (s.labeled z || (s.batch c f).contains z) = true at lz
      simpa [pend.2] using lz
    have pos := (State.install_new (s := s) (c := c) (paths := s.armsPath f x y) (ret := none) mem).2.2
    have ix := (State.install_old (s := s) (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) la)).2
    exact ix.trans_lt ((lim.trans_le (Nat.le_add_right _ _)).trans_eq pos.symm)

theorem MergeScan.fresh_tip (h : c.MergeScan s k x y) (bank : c.Bank)
    (found : s.fork x y = some f) (un : s.labeled u = false) (fresh : s.known u = false)
    (lu : (c.merge s k x y).labeled u = true) : (c.merge s k x y).frag u = [u] := by
  obtain ⟨r,br⟩ := h.found bank found
  have no : u ∉ f.arms := fun m =>
    Bool.noConfusion (fresh.symm.trans (r.known _ (f.contains s m)))
  by_cases eq : f.left = f.right
  · obtain ⟨g,b⟩ := br eq
    rw [b.merge found] at lu ⊢
    let d := c.step s f g
    let w := s.pivot d
    change (s.labeled u || u == d.tip || (w.batch c f).contains u) = true at lu
    have e : u = d.tip := by simpa [un,State.batch_mem,no] using lu
    change (if u ∈ w.batch c f then _ else w.frag u) = [u]
    rw [ite_eq_right (show u ∉ w.batch c f from fun m => no (State.batch_mem.mp m).1)]
    simp [w,State.pivot,e]
  · rw [reuse_eq eq found] at lu
    change (s.labeled u || (s.batch c f).contains u) = true at lu
    simp [un,State.batch_mem,no] at lu

theorem MergeScan.avoid (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ i ∈ c.input, c.mate i ≠ i) (tr : c.Changes c.ChartSource (c.start A) m s)
    (found : s.fork x y = some f) (pend : Pending s z)
    (merge : t = c.merge s k x y) (lz : t.labeled z = true)
    (cut : t.labeled a = false ∨ c.rank t z ≤ c.rank t a) (lu : t.labeled u = true)
    (ru : t.retired u = false) (le : c.rank t u ≤ c.rank t x) : a ∉ t.frag u := by
  subst t
  intro mem
  have ar := ArmParts.trace bank ne (tr.next h.step) _ lu ru
  obtain ⟨la,r⟩ := ar.member mem
  have lower := cut.resolve_left (by simp [la])
  have ux := le.trans_lt (h.batch_rank_gt_contact bank pend lz)
  have ua := ux.trans_le lower
  have same := (r.resolve_left ua.not_ge).2
  cases su : s.labeled u with
  | false =>
    have fresh : s.known u = false := Bool.eq_false_iff.mpr fun e =>
      (h.batch_rank_gt_contact bank ⟨e,su⟩ lu).not_ge le
    rw [h.fresh_tip bank found su fresh lu] at mem
    exact ua.ne (congrArg _ (List.mem_singleton.mp mem).symm)
  | true =>
    have move := ArmStep.mutation bank ne h.step
    rw [move.frag _ su] at mem
    have old := (ArmParts.trace bank ne tr _ su ((move.live _ su).symm.trans ru)).member mem
    have bound := (bank.beforeChart.maintain h.step h.step.ready.good.2.2.1.tracked.table).budget
    have ht := same.trans_le (bound.monotone lu lz ux.le)
    have pos := h.earlier_position bank found pend lz old.1
    exact (not_le_of_gt (Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right ((c.merge s k x y).bound+1) ht) pos)) lower

end UMP.HI.Config
