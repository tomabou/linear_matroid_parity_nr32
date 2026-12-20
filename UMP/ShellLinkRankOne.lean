import UMP.ShellLinkRestore

/-! # Recovering a rank-one mismatch in the computed component (§7.3)

The row in the hub test is nonzero at one endpoint, hence on
the whole live component. No hypothesis that it has full support
or that component labels respect the true contacts is required.
-/

namespace UMP.Connect.Tower
open UMP.Restore UMP.Shell.Bridge
variable {V W R K : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    [Field K] [DecidableEq K] [Fintype R] [LinearOrder R] {order : List W}

theorem rank_one_edge (G : Graph V W) (hn : order.Nodup) (all : ∀ w, w ∈ order)
    (xs : List (Snapshot V W R K)) (s : Snapshot V W R K)
    (u : V ⊕ W → K) (r : R) :
    let z := history G order xs s
    let h := (history_spec G hn all xs s).1
    ∀ b, ¬ TwoRows ((parts h).block b) →
      ∀ i j : (parts h).part b,
      minor u (s.transfer r) i.val j.val ≠ 0 →
      ∃ e, within z.index (s.graph G) order i.val (fun x => u x / s.transfer r x) = some e ∧
        (s.raw G).Adj e.1 e.2 ∧ e.1 ∈ (parts h).part b ∧ e.2 ∈ (parts h).part b ∧
        minor u (s.transfer r) e.1 e.2 ≠ 0 := by
  intro z h b rank i j ne
  let rep := z.index.name (s.graph G)
  have names : Names (active (s.raw G).Adj s.transfer) rep := active_names h
  have ii : rep i.val = b.val ∧ Live s.transfer i.val := i.property
  have jj : rep j.val = b.val ∧ Live s.transfer j.val := j.property
  have member (x : V ⊕ W) (eq : rep x = rep i.val) : x ∈ (parts h).part b := by
    have live := (names.same _ _).mp eq (Live s.transfer)
      (fun _ _ he => propext ⟨fun _ => he.2.2,fun _ => he.2.1⟩)
    exact show rep x = b.val ∧ Live s.transfer x from ⟨eq.trans ii.1,Eq.mpr live ii.2⟩
  have lead : ∀ t, ∃ a, (parts h).block b a t ≠ 0 := fun t => (parts h).hit b t t.property
  have full : ∀ t, (parts h).block b r t ≠ 0 := by
    by_cases hi : s.transfer r i.val = 0
    · have hj : s.transfer r j.val ≠ 0 := fun hz => ne (by simp [minor,hi,hz])
      exact full_support (firstRow_leaders _ lead) rank (a := r) (i := j) hj
    · exact full_support (firstRow_leaders _ lead) rank (a := r) (i := i) hi
  have nz (x : V ⊕ W) (eq : rep x = rep i.val) : s.transfer r x ≠ 0 :=
    full ⟨x,member x eq⟩
  obtain ⟨e,eq,edge,left,minor⟩ := ratio_edge h all (ii.1.trans jj.1.symm) nz ne
  have raw := ((s.raw G).restrict_adj (selected s.transfer) e.1 e.2).mp edge
  have right := (h.names.edge e.1 e.2 edge).symm.trans left
  exact ⟨e,eq,raw.1,member _ left,member _ right,minor⟩

end UMP.Connect.Tower
