import UMP.UnitBins
import UMP.UnitCodes

/-!
# The two numerical passes

Only ordinal pairs are retained when a descriptor reaches the core
drivers. Both passes work on the same physical grades. Each directory
is built outside all traversal loops.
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

def descend [DecidableEq F] (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (f : Fin m → Ticket n r N) (es : List (Arc n r N)) (l : ℕ) :=
  let a := ordinal f
  let g := gradeAt B p f (2*p.1+1)
  let u := (B.info p).start
  let codeAt := Sweep.cells (a ∘ code f)
  let bins := nextBin B p l es
  let edge := pair f
  let driver := fun i => (kept B D p (bins i)).map edge
  let ids := Scatter.ids (Scatter.index g u p.1 l) u p.1 l
  Front.drive codeAt driver ids u l

@[macro_inline] def upperArcs (B : Catalog n r N F) (p : ID n r N)
    (f : Fin m → Ticket n r N) (es : List (Arc n r N)) (l : ℕ) :=
  let bins := backBin B p l es
  let edge := pair f
  fun i => (bins i).map fun e => Prod.map Fin.val Fin.val (edge e)

section
variable {d d' : ℕ} {f : Position m → Fin d} {g : Position m → Fin d'}
    {es : ℕ → List (Fin d × Fin d)} {ys : ℕ → List (Fin d' × Fin d')}

theorem drive_congr (eq : d = d') (ids : ℕ → List (Position m)) (p l : ℕ)
    (cols : ∀ x, (f x).val = (g x).val)
    (arcs : ∀ i, (es i).map (Prod.map Fin.val Fin.val) =
      (ys i).map (Prod.map Fin.val Fin.val)) :
    Front.drive f es ids p l = Front.drive g ys ids p l := by
  subst d'
  have fj : Function.Injective (Prod.map (Fin.val (n := d)) (Fin.val (n := d))) := by
    intro x y e
    exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  rw [show f = g from funext (fun x => Fin.ext (cols x)),
    show es = ys from funext (fun i => List.map_injective_iff.mpr fj (arcs i))]

end
end UMP.UnitWall
