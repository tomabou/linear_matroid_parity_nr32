import UMP.ShellLiveScan

/-! # Recovering a crossing minor for a shell and certifying a negative scan -/

namespace UMP.Shell.Phase

open UMP.Connect UMP.Connect.Tower UMP.Restore
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]

variable {L : Layer K E X I (V ⊕ U)} {z y : Frame E X I (V ⊕ U) R}
    {G : Graph V U} {order : List U} {xs ys : List (Frame E X I (V ⊕ U) R)}

variable {B : Type}

def Layer.result (L : Layer K E X I (V ⊕ U)) (P : Finset E) (G : Graph V U)
    (color : I → B) : Option (Contact V U × (I × R) × (I × R)) → Prop
  | none => ∀ i j, L.reaches P i → L.reaches P j → L.lifted P G i j → color i = color j
  | some (e,r,t) =>
    L.reaches P r.1 ∧ L.reaches P t.1 ∧ color r.1 ≠ color t.1 ∧ L.edge P G e.1 e.2 ∧
    Coupled (L.exit r.1) (L.exit t.1) P
      (wedge (L.link r.1 e.1) (L.link r.1 e.2) (L.link t.1 e.1) (L.link t.1 e.2))

variable [Fintype R] [DecidableEq K] [Fintype I] [Fintype V] [DecidableEq V] [Fintype U]

variable [DecidableEq B]

def Layer.query (L : Layer K E X I (V ⊕ U)) (G : Graph V U) (order : List U)
    (xs : List (Frame E X I (V ⊕ U) R)) (z : Frame E X I (V ⊕ U) R)
    (rows : List (I × R)) (color : I → B) :=
  findMinor (L.build G order xs z).index ((L.stage z).raw G) order
    (L.activeRows z) rows (fun r => color r.1)

theorem Fits.query (a : Fits L z) (G : Graph V U)
    (hn : order.Nodup) (all : ∀ w, w ∈ order) (xs : List (Frame E X I (V ⊕ U) R))
    (rows : List (I × R)) (cover : ∀ r, r ∈ rows) (color : I → B) :
    L.result z.fixed G color (L.query G order xs z rows color) := by
  have h := find_spec (history_spec G hn all (xs.map L.stage) (L.stage z)).1 all
    rows cover (fun r => color r.1)
  change PickSpec ((L.stage z).raw G).Adj (L.activeRows z) (fun r => color r.1)
    (L.query G order xs z rows color) at h
  cases q : L.query G order xs z rows color with
  | none =>
    rw [q] at h
    intro i j hi hj e
    obtain ⟨r,t,x,y,rfl,rfl,he,nz⟩ := (a.lifted G i j).mp e
    apply h r t x y he
    rw [active_row L z r ((a.entry _).mpr hi),active_row L z t ((a.entry _).mpr hj)]
    exact nz
  | some p =>
    rw [q] at h
    rcases p with ⟨e,r,t⟩
    rcases h with ⟨mem,ne,diff⟩
    have hr : Beta.Live (L.incoming z) r.1 := by
      by_contra dead
      simp [minor,dead_row L z r dead] at ne
    have ht : Beta.Live (L.incoming z) t.1 := by
      by_contra dead
      simp [minor,dead_row L z t dead] at ne
    rw [active_row L z r hr,active_row L z t ht] at ne
    rw [a.adj] at mem
    exact ⟨(a.entry _).mp hr,(a.entry _).mp ht,diff,mem,
      (coupled_iff (a.exit r.1) (a.exit t.1) _).mp ⟨r.2,t.2,ne⟩⟩

/-- The number of input contact pairs supplied to the row scans is
bounded independently of the number of possible numerical contacts. -/
theorem Sequence.witness (s : Sequence L (xs ++ [z])) (G : Graph V U)
    (hn : order.Nodup) (all : ∀ w, w ∈ order)
    (rows : List (I × R)) (cover : ∀ r, r ∈ rows) (color : I → B) :
    let b := L.build G order xs z
    L.result z.fixed G color (L.query G order xs z rows color) ∧
    (skeleton b.index ((L.stage z).graph G) order).length ≤ 2*Fintype.card V + order.length ∧
    b.cost ≤ 18*depth V*tickets G order := by
  exact ⟨s.final.query G hn all xs rows cover color,
    skeleton_length (history_spec G hn all (xs.map L.stage) (L.stage z)).1 order,
    s.cost G hn all⟩

end UMP.Shell.Phase
