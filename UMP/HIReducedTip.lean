import UMP.HIReducedTipWalls
import UMP.HIReducedTipContact
import UMP.HIReducedFrameGate

/-!
# Tip confinement and external buds on the same reduced frame

The empty exchange supplies the labels of all retained pairs without
assuming any real support feasible. The conclusions apply equally to
a fresh dictionary and to a table restored by the preceding phase.
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Config Cover Finset

variable {V F : Type} [Field F] [DecidableEq V] {O : Set V} {M : V → V → F}
    {t : State V F} {ps : List (Pivot V)}

theorem reduced_tip_confined (log : Log O M t ps) (a : TipWalls t)
    (c : Config V) (j : ℕ) :
    Protect (c.frozen t j).positivePart.cuts t.dummy (reduced c t j ps) :=
  log.reduced_protect ⟨a.unique,a.separate,
    fun H m => a.fence H (mem_filter.mp m).1⟩

end UMP.HI.Reverse

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))} {h : Completed A s Z}

/-- Both versions use the identical survivor list and the original
cut endpoints. -/
structure Contacts (h : Completed A s Z) (t : State (Node n r N) F) (j : ℕ)
    (ps : List (Pivot (Node n r N))) : Prop where
  src : Source h t j ps
  walls : TipWalls t

theorem hit_contacts [DecidableEq F] (h : Completed A s (Blocks.active A s))
    (bound : 2*n ≤ N) (hit : (execute A s N k).1 = .hit t j x y) :
    ∃ ps, Contacts h t j ps := by
  obtain ⟨ps,src⟩ := hit_source h bound hit
  exact ⟨ps,src,hit_tip_walls h.independent bound hit⟩

theorem schedule_contacts [DecidableEq F] {T : Stored.Packed F s Z}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (schedule T N k).1 = .hit t j x y) :
    ∃ ps, Contacts h t j ps := by
  obtain ⟨ps,src⟩ := schedule_source h good bound hit
  rw [schedule_normal h good] at hit
  exact ⟨ps,src,hit_tip_walls ((Coord.independent h s).mpr h.independent) bound hit⟩

theorem Source.dummy_labels (src : Source h t j ps) :
    let G := ((setup s Z N).frozen t j).positivePart
    (∀ H ∈ G.cuts, Chart.TipCut (keptPairs s Z t j) H) ∧
    ∀ e ∈ keptPairs s Z t j, G.slack e = 0 := by
  let a := Fintype.equivOfCardEq ((dimensions (t := s) h (Subset.refl Z)).mpr h.2)
  obtain ⟨labels,adm⟩ := src.slice _ (src.log.slice a setup_layout j)
  have level := adm.dummy_levels
  have pos := labels.tip
  rw [dummy_eq,src.kept] at level pos
  exact ⟨fun H m => pos H (mem_filter.mp m).1 (mem_filter.mp m).2,level⟩

theorem Contacts.reduced_external_buds (a : Contacts h t j ps) :
    ExternalBuds ((setup s Z N).frozen t j).positivePart (keptPairs s Z t j) :=
  ⟨a.src.lam,a.src.dummy_labels.1,fun _ m => (retained_iff_positive.mp m).2,
   fun e he f hf => a.walls.unique e (mem_filter.mp he).1 f (mem_filter.mp hf).1⟩

theorem Contacts.reduced (a : Contacts h t j ps) :
    Protect ((setup s Z N).frozen t j).positivePart.cuts t.dummy
      (Reverse.reduced (setup s Z N) t j ps) :=
  reduced_tip_confined a.src.log a.walls _ _

theorem Contacts.tight (a : Contacts h t j ps) :
    Protect ((setup s Z N).frozen t j).positivePart.cuts (keptPairs s Z t j)
      (tightTable s Z t j ps) :=
  a.reduced.tight (filter_subset _ _)

theorem Source.retained_reverse (src : Source h t j ps) :
    Pivot.Reverse (Reverse.reduced (setup s Z N) t j ps)
      (survivors (setup s Z N) t j ps) := src.log.built.reverse.remaining _

theorem Source.own (src : Source h t j ps) {e} (he : e ∈ keptPairs s Z t j) :
    Adj (tightTable s Z t j ps) e.1 e.2 :=
  reverse_tight src.retained_reverse (src.kept.symm ▸ he) (src.dummy_labels.2 _ he)

/-- The only possible exterior edge is present, including after the
tight-entry mask. No intersection with a test minor is needed. -/
theorem Contacts.forced (a : Contacts h t j ps) {H}
    (m : H ∈ ((setup s Z N).frozen t j).positivePart.cuts) :
    ∃ e ∈ keptPairs s Z t j, e.1 ∈ H ∧ e.2 ∉ H ∧
      ∀ z ∉ H, Adj (tightTable s Z t j ps) e.1 z ↔ z = e.2 := by
  obtain ⟨e,he,inside,out,_⟩ := a.src.dummy_labels.1 H m
  exact ⟨e,he,inside,out,fun _ hz => a.tight.exact (a.src.own he) m he inside hz⟩

end UMP.HI.PhaseLink.Reduced
