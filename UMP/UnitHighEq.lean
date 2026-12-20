import UMP.UnitHigh

/-! # The scalar high graph realizes the stored packet -/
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

namespace Here
attribute [local instance] Join.fiberEq
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem high_eq (i : ℕ) {es : List (Arc n r N)} (inArcs : ∀ e ∈ es, e ∈ arcs B D p) :
    let H := B.atlas.set p
    let ys := Records.table s Z t j H prev
    let l := limit s Z t j H
    let E := Join.highEnds s Z t j H prev i
    let v := Visible.size prev E
    let vs := vertex (board B D p l i) v
    let f := read B D p ys.length
    let r := explain s Z t j H prev B.atlas D
    let M := Join.ordinaryTable s Z t j H (ds.map Step2.pivot) ys
    let a := Records.beginAt s Z t j H
    let b := t.tick H
    let target := a + (i+1)
    let off := 2*b+1-target
    ∀ tapes : (ℕ → List (Links (Fin ys.length))) × (ℕ → Sweep.Pages ys.length),
    let ls := tapes.1 (off-a)
    let rs := tapes.2 target
    (high B D p f i M ls rs (backtrack ls) (Sweep.follow (target-(b+1)) rs) es v vs).display r =
      Join.readSweep s Z t j H prev M tapes i (es.map (unfoldArc s Z t j prev B D p)) := by
  intro H ys l E v vs f interp M a b target off tapes ls rs
  have pos : 0 < v := (Visible.helper prev E).isLt
  let u := (B.info p).start+(i+1)
  let g := gradeAt B p f (i+1)
  let us := reached f g (2*p.1+1-u) ls
  let xy := Sweep.current rs
  let rep := Join.repPos s Z t j H prev i
  let owner := Join.projectPos s Z t j H prev i
  have rp : representative f vs g u = rep := w.rep_eq i
  have ow : project f vs ⟨0,pos⟩ = owner := w.project_eq i
  have ce := w.columns_eq h good big hit i inArcs us rep
    (fun _ m => reached_ne m) (fun _ => rep_ordinary _)
  have ue : us = Join.distinctBy (Join.addressAt s Z t j H prev i)
      (((ls.headD []).map Prod.fst).filter fun x => decide
        (Records.Plan.recoveryGrade s Z t j H (i+1) ys x = off ∧ x ≠ Probe.test _)) := by
    dsimp only [us,g,u,f,ys,off,b,target,a,H]
    rw [w.rows_eq h good big hit]
    simp only [w.levels,w.start,w.stamp]
  rw [high,dite_eq_left pos]
  dsimp only
  rw [Graph.prune_eq,w.graph_eq (l := l) (i := i),rp,ow]
  have pa := w.stitch_eq (es := E) us xy owner (backtrack ls) (Sweep.follow (target-(b+1)) rs)
  change (Visible.packet s Z t j H prev E (columns f M us rep es)
    (Visible.highEdges prev E xy owner)
    (fun e => (stitch f us xy owner (backtrack ls)
      (Sweep.follow (target-(b+1)) rs) e).map interp)).prune.2 = _
  rw [pa,ce,ue]
  simp only [Join.readSweep,Join.offsets_eq]
  rfl

end Here
end UMP.UnitWall
