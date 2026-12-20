import UMP.WallPortSoundWire

/-! # Soundness of all nonzero streamed arc values -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands Sum Matrix
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j k i : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H C : Wall n r N} {prev : Cache n r N F}
    {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}
    {u v u' v' : PointAt s Z t j H prev}
    {a d : Stream.Address n r N}
    {ps : List (Frozen.Pivot (Node n r N))}
    {β : Test n r N F}

variable {e : Contact n r N F} {z : Arc n r N F}

variable [DecidableEq F]
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

private theorem first_of_anchor (nu : u ≠ Probe.test _)
    (eq : Records.anchor s Z t j H = cell s Z t j H prev k u) :
    u = Probe.anchor _ := by
  rcases pos_unique h good bound hit cut valid nu (v := Probe.anchor _)
      (by simp [Probe.anchor,Probe.test]) (k := k) eq.symm with same|⟨_,_,ne⟩
  · exact same
  · exact (ne rfl).elim

theorem contact_sound (nu : u ≠ Probe.test _) (nv : v ≠ Probe.test _)
    (m : e ∈ contacts (Stream.frame s Z t j H prev))
    (eq : Stream.Bands.ports (Stream.frame s Z t j H prev) e =
      (cell s Z t j H prev k u,cell s Z t j H prev k v))
    (nz : coefficient (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot)))
      (Stream.frame s Z t j H prev) e ≠ 0) :
    expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k β u v =
      coefficient (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot)))
        (Stream.frame s Z t j H prev) e := by
  have c := scheduleLog_contacts h good bound hit
  cases e with
  | cross a d =>
    have member : (a,d) ∈ Stream.cells s Z t j H prev := by simpa [contacts,Stream.frame] using m
    exact cross_cell c cut nu nv member (k := k) (Prod.mk.inj eq).1 (Prod.mk.inj eq).2 nz
  | spoke d =>
    have first := first_of_anchor h good bound hit cut valid nu (k := k) (Prod.mk.inj eq).1
    subst u
    exact spoke_cell c cut nv (k := k) (Prod.mk.inj eq).2 nz
  | link p b =>
    have member : (p,b) ∈ Records.links s Z t j H prev := by simpa [contacts,Stream.frame] using m
    cases p with
    | none =>
      have first := first_of_anchor h good bound hit cut valid nu (k := k) (Prod.mk.inj eq).1
      subst u
      rw [(Prod.mk.inj eq).2] at member
      exact pin_cell h good bound hit cut valid nv member
    | some p =>
      rw [(Prod.mk.inj eq).2] at member
      exact joint_cell h good bound hit cut valid nu nv member (Prod.mk.inj eq).1

theorem arc_sound (nu : u ≠ Probe.test _) (nv : v ≠ Probe.test _)
    (m : z ∈ arcs (Stream.frame s Z t j H prev))
    (eq : Stream.Bands.endpoints (Stream.frame s Z t j H prev) z =
      (cell s Z t j H prev k u,cell s Z t j H prev k v))
    (nz : arcValue (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot)))
      (Stream.frame s Z t j H prev) z ≠ 0) :
    expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k β u v =
      arcValue (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot)))
        (Stream.frame s Z t j H prev) z := by
  rcases z with ⟨e,(_|_)⟩
  · exact contact_sound h good bound hit cut valid nu nv (mem_arcs.mp m) eq nz
  · have left : Stream.Bands.ports (Stream.frame s Z t j H prev) e =
        (cell s Z t j H prev k v,cell s Z t j H prev k u) := congrArg Prod.swap eq
    rw [expanded_skew]
    exact congrArg Neg.neg (contact_sound h good bound hit cut valid nv nu
      (mem_arcs.mp m) left (neg_ne_zero.mp nz))

end UMP.HI.PhaseLink.Reduced.Static.Join
