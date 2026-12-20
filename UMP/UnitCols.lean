import UMP.UnitProjection
import UMP.UnitScatter
import UMP.UnitEdgePath

/-!
# The physical sparse columns of a high packet

All row and column targets exclude the test position. Therefore the
same direct endpoint keys work at every grade, even when a private
wire has zero external image. The two first-occurrence directories
resolve the sparse writes without materializing a profile rectangle.
-/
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

@[macro_inline] def columns [DecidableEq F] {v : ℕ} (f : Fin m → Ticket n r N)
    (M : Matrix (Position m) (Position m) F)
    (us : List (Position m)) (rep : Fin v → Position m) (es : List (Arc n r N)) :=
  let r := Join.lookupArray us
  scatter (name f ∘ r) (name f ∘ rep) (fun i x => M (r i) (rep x)) ends es

namespace Here
attribute [local instance] Join.fiberEq
variable {x' y' : Join.PointAt s Z t j (B.atlas.set p) prev} {z : Tag n r N}
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem test_key (k' : ℕ) (nx : x' ≠ Probe.test _) (m : Present B D p s Z t j prev z) :
    name (read B D p _) x' = z ↔
      Join.cell s Z t j (B.atlas.set p) prev k' x' =
        denotes s Z t j (B.atlas.set p) prev B.atlas D z := by
  rw [← w.cell nx,w.same h good big hit (w.present x') m]

theorem same_column (i : ℕ) (nx : x' ≠ Probe.test _) (ny : y' ≠ Probe.test _)
    (eq : Join.addressAt s Z t j (B.atlas.set p) prev i x' =
      Join.addressAt s Z t j (B.atlas.set p) prev i y') :
    let H := B.atlas.set p
    let M := Join.ordinaryTable s Z t j H (ds.map Step2.pivot) (Records.table s Z t j H prev)
    ∀ u, M u x' = M u y' := by
  have z := (w.test_key h good big hit (i+1) nx (w.present y')).mpr
    (eq.trans (w.cell ny _).symm)
  intro H M a
  unfold M H
  rw [← w.matrix_eq h good big hit]
  simp only [matrix,Matrix.of_apply,nx,ny,or_false,z]

theorem columns_eq {v : ℕ} (i : ℕ) {es : List (Arc n r N)}
    (inArcs : ∀ e ∈ es, e ∈ arcs B D p) :
    let H := B.atlas.set p
    let ys := Records.table s Z t j H prev
    let f := read B D p ys.length
    let M := Join.ordinaryTable s Z t j H (ds.map Step2.pivot) ys
    let a := Join.addressAt s Z t j H prev i
    let g := Stream.frame s Z t j H prev
    ∀ (us : List (Position ys.length)) (rep : Fin v → Position ys.length)
      (_ : ∀ x ∈ us, x ≠ Probe.test _) (_ : ∀ x, rep x ≠ Probe.test _),
      columns f M us rep es =
        Bands.scatter (a ∘ Join.lookupArray us) (a ∘ rep)
          ((fun u x => M u (rep x)) ∘ Join.lookupArray us) (Bands.endpoints g)
          (es.map (unfoldArc s Z t j prev B D p)) := by
  intro H ys f M a g us rep ru rv
  unfold columns
  apply scatter_eq
  · intro e me x
    obtain ⟨l,_,eq,_⟩ := w.arc_spec (inArcs e me)
    have nx := ru _ (show Join.lookupArray us x ∈ us by
      rw [Join.lookupArray_eq]; exact List.get_mem _ _)
    rw [show Bands.endpoints g _ = _ from eq.symm]
    exact w.test_key h good big hit (i+1) nx l
  · intro e me x
    obtain ⟨_,r,eq,_⟩ := w.arc_spec (inArcs e me)
    rw [show Bands.endpoints g _ = _ from eq.symm]
    exact w.test_key h good big hit (i+1) (rv x) r
  · intro u x y eq
    exact w.same_column h good big hit i (rv x) (rv y) eq _

end Here
end UMP.UnitWall
