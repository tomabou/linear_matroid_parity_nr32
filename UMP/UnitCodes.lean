import UMP.UnitValues

/-!
# One ordinal directory for both directions

The test slot has its own key. Both orientations of every raw descriptor
use this same directory. Index zero can only be returned for a key
absent from the physical list.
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
attribute [local instance] Join.fiberEq Join.fiberHash

abbrev Slots (m : ℕ) := Fin ((positions m).length+1)

@[macro_inline] def ordinal (f : Fin m → Ticket n r N) := rank (positions m) (code f)

@[macro_inline] def foldKey (f : Fin m → Ticket n r N) :=
  let c := ordinal f
  Sweep.cells fun x => (c (code f x)).val

@[macro_inline] def pair (f : Fin m → Ticket n r N) :=
  let c := ordinal f
  fun e : Arc n r N => Prod.map (c ∘ some) (c ∘ some) (ends e)

namespace Here
variable {x' y' : Join.PointAt s Z t j (B.atlas.set p) prev} {z : Tag n r N}
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem number {v : Option (Tag n r N)}
    (ok : ∀ z ∈ v, Present B D p s Z t j prev z) :
    (ordinal (read B D p (Records.table s Z t j (B.atlas.set p) prev).length) v).val =
      Join.foldAddress s Z t j (B.atlas.set p) prev
        (v.map (denotes s Z t j (B.atlas.set p) prev B.atlas D)) := by
  apply rank_eq
  intro x _
  rw [← w.key x]
  by_cases e : x = Probe.test _
  · cases v <;> simp [code,e]
  cases v with
  | none => simp [code,e]
  | some a =>
    simp only [code,ite_eq_right e,Option.map_some,Option.some.injEq,
      w.same h good big hit (w.present x) (ok a rfl)]

theorem number_at (x : Join.PointAt s Z t j (B.atlas.set p) prev) :
    (ordinal (read B D p (Records.table s Z t j (B.atlas.set p) prev).length) (code (read B D p _) x)).val =
      Join.foldKey s Z t j (B.atlas.set p) prev x := by
  rw [w.number h good big hit,w.key x]
  · rfl
  intro v m
  unfold code at m
  split at m
  · contradiction
  obtain rfl : name (read B D p _) x = v := Option.mem_some_iff.mp m
  exact w.present _

theorem keys :
    foldKey (read B D p _) = Join.foldKey s Z t j (B.atlas.set p) prev := by
  rw [foldKey,Sweep.cells_eq]; exact funext (w.number_at h good big hit)

theorem pair_eq {e : Arc n r N} (me : e ∈ arcs B D p) :
    let H := B.atlas.set p
    let x := Bands.endpoints (Stream.frame s Z t j H prev) (unfoldArc s Z t j prev B D p e)
    let m := (Records.table s Z t j H prev).length
    Prod.map Fin.val Fin.val (pair (read B D p m) e) =
      (Join.foldAddress s Z t j H prev (some x.1),Join.foldAddress s Z t j H prev (some x.2)) := by
  obtain ⟨l,r,eq,_⟩ := w.arc_spec me
  have al := w.number h good big hit (v := some (ends e).1) (by simpa)
  have ar := w.number h good big hit (v := some (ends e).2) (by simpa)
  dsimp only
  rw [← eq]
  simp only [Option.map_some] at al ar
  simp only [pair,Prod.map,Function.comp_apply,al,ar]

end Here
end UMP.UnitWall
