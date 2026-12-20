import UMP.UnitBins
import UMP.UnitCodes

/-! # Exact contents of the four grade directories -/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}
open Stream

omit [Field F] in
private theorem leftBin (f : Stream.Frame n r N F) (l i : ℕ) :
    ((Bands.prepare f l).get i).entries = bin (fun e =>
      Bands.Buckets.idx f.start.grade l (Bands.endpoints f e).2.grade) l (Bands.arcs f) i := rfl

omit [Field F] in
private theorem rightBin (f : Stream.Frame n r N F) (l i : ℕ) :
    ((Bands.prepare f l).get i).forward = bin (fun e =>
      Bands.Buckets.idx f.start.grade l ((Bands.endpoints f e).1.grade + 1)) l (Bands.arcs f) i := rfl

namespace Here
variable (w : Here h t j ps B D p prev)
include w

theorem terminal_eq : (terminals (tickets B D p)).map (unfoldEnd s Z t j prev B D p) =
    Bands.ends (Stream.frame s Z t j (B.atlas.set p) prev) := by
  simp only [terminals,Bands.ends,Stream.frame,← w.table,List.flatMap_map,List.map_flatMap]
  rfl

theorem stage_eq (l i : ℕ) :
    (stage B p l (tickets B D p) i).map (unfoldEnd s Z t j prev B D p) =
      Visible.bucket s Z t j (B.atlas.set p) prev l i := by
  let f := Stream.frame s Z t j (B.atlas.set p) prev
  refine bin_eq (g := fun e => Bands.Buckets.idx f.start.grade l (Bands.port e).grade)
    w.terminal_eq ?_ _ _
  intro e m
  obtain ⟨h,u⟩ := w.at_ticket (terminal_mem m) e.2
  rw [tag,w.grade h.1,u,w.start]; rfl

theorem grade_pair {e : Arc n r N} (m : e ∈ arcs B D p) :
    let z := Bands.endpoints (Stream.frame s Z t j (B.atlas.set p) prev)
      (unfoldArc s Z t j prev B D p e)
    level B p (ends e).1 = z.1.grade ∧ level B p (ends e).2 = z.2.grade := by
  obtain ⟨l,r,eq,_⟩ := w.arc_spec m
  dsimp only
  rw [← eq,w.grade l.1,w.grade r.1]
  exact ⟨rfl,rfl⟩

theorem entry_eq (l i : ℕ) :
    let f := Stream.frame s Z t j (B.atlas.set p) prev
    (entryBin B p l (arcs B D p) i).map (unfoldArc s Z t j prev B D p) =
      ((Bands.prepare f l).get i).entries := by
  intro f
  rw [leftBin,entryBin]
  refine bin_eq w.arcs_eq ?_ l i
  intro e m
  rw [w.start,(w.grade_pair m).2]; rfl

theorem next_eq (l i : ℕ) :
    let f := Stream.frame s Z t j (B.atlas.set p) prev
    (nextBin B p l (arcs B D p) i).map (unfoldArc s Z t j prev B D p) =
      ((Bands.prepare f l).get i).forward := by
  intro f
  rw [rightBin,nextBin]
  refine bin_eq w.arcs_eq ?_ l i
  intro e m
  rw [w.start,(w.grade_pair m).1]; rfl

theorem back_eq (l i : ℕ) :
    let f := Stream.frame s Z t j (B.atlas.set p) prev
    (backBin B p l (arcs B D p) i).map (unfoldArc s Z t j prev B D p) =
      bin (fun e => 2*p.1+1-(Bands.endpoints f e).1.grade-(p.1+1)) l (Bands.arcs f) i := by
  intro f
  refine bin_eq w.arcs_eq ?_ l i
  intro e m
  rw [(w.grade_pair m).1]

end Here
end UMP.UnitWall
