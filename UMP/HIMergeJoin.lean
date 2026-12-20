import UMP.HIMergeAvoid

/-! # Recover the terminal from the two actual cuts of a guarded merge -/

namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {x y a z u v : V} {k m : ℕ}
    {f : Fork V} {A : V → V → F} {L R : List V}

theorem MergeScan.close_cut (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ i ∈ c.input, c.mate i ≠ i) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s)
    (old : c.Terminals s) (ok : c.ChartSource t) (pend : Pending s z)
    (lz : t.labeled z = true) (rz : t.retired z = false)
    (merge : t = c.merge s k x y) (found : s.fork x y = some f)
    (lx : t.labeled x = true) (rx : t.retired x = false)
    (ly : t.labeled y = true) (ry : t.retired y = false)
    (side : (u = x ∧ v = y ∧ ∀ i ∈ L, i ∈ f.high) ∨
      (u = y ∧ v = x ∧ ∀ i ∈ L, i ∈ f.low))
    (pl : t.path u = t.path (t.parent z) ++ z :: L)
    (pr : t.path v = t.path (t.parent a) ++ a :: R)
    (path : t.path z = t.path v ++ L.reverse ++ [z])
    (frag : t.frag z = R ++ L.reverse ++ [z])
    (order : c.rank t (t.parent a) < c.rank t (t.parent z))
    (bad : t.labeled a = false ∨ c.rank t z < c.rank t a) : c.ArmTerminal t z := by
  subst t
  let t := c.merge s k x y
  have terms := h.merge_terminals_below bank ne init tr old ok
  have core := bank.beforeChart.core _ ok
  have after := h.batch_rank_gt_contact bank pend lz
  have xy := h.contact_lt bank
  have both : ∀ j, j = x ∨ j = y →
      t.labeled j = true ∧ t.retired j = false ∧ c.rank t j ≤ c.rank t x := by
    rintro j (rfl|rfl)
    · exact ⟨lx,rx,le_rfl⟩
    · exact ⟨ly,ry,xy.le⟩
  obtain ⟨lu,ru,bu⟩ := both u (side.imp And.left And.left)
  obtain ⟨lv,rv,bv⟩ := both v (side.symm.imp (fun e => e.2.1) (fun e => e.2.1))
  have left := terms.merge_suffix_segments core lu ru bu
    (fun _ => h.avoid bank ne tr found pend rfl lz (.inr le_rfl)) pl
  have right := terms.merge_suffix_segments core lv rv bv
    (fun _ => h.avoid bank ne tr found pend rfl lz (bad.imp_right LT.lt.le)) pr
  have chain := tr.next h.step
  refine join_suffix_segments ok (ArmParts.trace bank ne chain) (ArmSeals.trace bank ne chain)
    lz rz left right ?_ order (bv.trans after.le) ?_ frag
  · have sub : ∀ i ∈ R.toFinset, i ∈ t.path v := by
      intro i m
      change i ∈ (c.merge s k x y).path v
      rw [pr]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp m))
    rcases side with ⟨rfl,rfl,hi⟩|⟨rfl,rfl,lo⟩
    · exact h.fork_cross_order_left bank ne init tr found (fun _ m => hi _ (List.mem_toFinset.mp m)) sub
    · exact CrossOrder.flip (h.fork_cross_order_right bank ne init tr found sub
        (fun _ m => lo _ (List.mem_toFinset.mp m)))
  · rw [path,pr,frag]
    simp only [List.append_assoc,List.cons_append]

end UMP.HI.Config
