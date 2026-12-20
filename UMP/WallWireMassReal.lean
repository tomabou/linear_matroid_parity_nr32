import UMP.WallWireMass
import UMP.WallFoldPanel
import UMP.WallFoldKey

/-! # The exact representative classes used by the upper transfer

The panel enable bit can vary across row classes but is always true on
a nonzero entry. The only duplicated charge is the live bit. -/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands Probe.Sweep
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {k : ℕ}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

private theorem enable {f d : ℕ} (u v : PointAt s Z t j H prev) :
    let log := ds.map Step2.pivot
    let M := ordinaryTable s Z t j H log (table s Z t j H prev)
    let g := recoveryGrade s Z t j H d (table s Z t j H prev)
    panel M g (t.tick H) f u v ≠ 0 →
      Fold.allowed g (t.tick H) f u = true ∧
      Probe.swap u ≠ Probe.test _ ∧ v ≠ Probe.test _ := by
  intro log M g nz
  unfold panel at nz
  split at nz
  · next e =>
    obtain ⟨nu,nv,_⟩ := (ordinary_mem h good bound hit cut valid _ _).mp nz
    exact ⟨decide_eq_true e,nu,nv⟩
  · exact (nz rfl).elim

theorem foldEntries_le_of {K : Type} [DecidableEq K] (d l : ℕ)
    (key : PointAt s Z t j H prev → K)
    (live : ℕ → PointAt s Z t j H prev → Bool)
    (merge : ∀ u v, u ≠ Probe.test _ → v ≠ Probe.test _ →
      cell s Z t j H prev 0 u = cell s Z t j H prev 0 v → key u = key v) :
    let M := ordinaryTable s Z t j H (ds.map Step2.pivot) (table s Z t j H prev)
    let g := recoveryGrade s Z t j H d (table s Z t j H prev)
    (∑ i ∈ range l, let f := t.tick H+1+i
      Fold.entries key (Fold.allowed g (t.tick H) f) (live f) (panel M g (t.tick H) f)) ≤
    4 * ((Stream.frame s Z t j H prev).pairs.length +
      (Stream.frame s Z t j H prev).spokes.length + (Stream.frame s Z t j H prev).links.length) := by
  intro M g
  let allow := Fold.allowed g (t.tick H)
  let rk := fun f => Fold.rowKey key (allow f) (live f)
  let row := fun f => Fold.pick (rk f)
  let col := fun (_ : ℕ) => Fold.pick key
  let bit := fun f (u : Fold.Idx (rk f)) => live f (row f u)
  refine folded_mass h good bound hit cut valid d l
    (R := fun f => Fold.Idx (rk f)) (C := fun _ => Fold.Idx key) row col bit ?_
  intro f u v i o nz nt eqr eqc ebit
  obtain ⟨eu,nu,ni⟩ := enable h good bound hit cut valid (f := f) (d := d) _ _ nz
  obtain ⟨ev,nv,no⟩ := enable h good bound hit cut valid (f := f) (d := d) _ _ nt
  have left : key (Probe.swap (row f u)) = key (Probe.swap (row f v)) :=
    merge _ _ nu nv eqr
  have right : key (col f i) = key (col f o) := merge _ _ ni no eqc
  have er : rk f (row f u) = rk f (row f v) :=
    Prod.ext left (Prod.ext (eu.trans ev.symm) ebit)
  exact ⟨Subtype.ext ((Fold.pick_val (rk f) u).symm.trans (er.trans (Fold.pick_val _ _))),
    Subtype.ext ((Fold.pick_val key i).symm.trans (right.trans (Fold.pick_val _ _)))⟩

local instance portEqWireMass : DecidableEq (Records.Port n r N F) := portEq

theorem foldEntries_le (l : ℕ) (live : ℕ → PointAt s Z t j H prev → Bool) :
    let M := ordinaryTable s Z t j H (ds.map Step2.pivot) (table s Z t j H prev)
    let g := recoveryGrade s Z t j H (2*t.tick H+1) (table s Z t j H prev)
    (∑ i ∈ range l, let f := t.tick H+1+i
      Fold.entries (foldKey s Z t j H prev) (Fold.allowed g (t.tick H) f) (live f)
        (panel M g (t.tick H) f)) ≤
    4 * ((Stream.frame s Z t j H prev).pairs.length +
      (Stream.frame s Z t j H prev).spokes.length + (Stream.frame s Z t j H prev).links.length) := by
  refine foldEntries_le_of h good bound hit cut valid (2*t.tick H+1) l _ live ?_
  intro u v nu nv e
  simp only [foldKey,ite_eq_right nu,ite_eq_right nv,e]

end UMP.HI.PhaseLink.Reduced.Static.Join
