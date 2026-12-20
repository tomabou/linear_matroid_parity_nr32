import UMP.UnitUnique

/-!
# Navigation between a physical position and a terminal vertex

The first occurrence is stored for each vertex label and for each
label-grade pair. The anchor is the default representative for the
invisible helper.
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
variable {v : ℕ}

@[macro_inline] def project (f : Fin m → Ticket n r N) (vs : Fin v → Tag n r N) (root : Fin v) :=
  let d := indexed vs (List.finRange v)
  fun x => (d (name f x)).getD root

@[macro_inline] def representative (f : Fin m → Ticket n r N) (vs : Fin v → Tag n r N)
    (g : Position m → ℕ) (target : ℕ) :=
  let a := indexed (fun x => (name f x,g x)) (Probe.positions m)
  Join.offsets fun i => (a (vs i,target)).getD (Probe.anchor _)

def reached (f : Fin m → Ticket n r N) (g : Position m → ℕ) (b : ℕ) (ls : List (Links (Fin m))) :=
  let xs := ((ls.headD []).map Prod.fst).filter fun u => decide (g u = b ∧ u ≠ Probe.test _)
  (unique (name f) xs).2

omit [Field F] in
private theorem project_bridge {Y : Type} [DecidableEq Y] (f : Fin m → Ticket n r N)
    (vs : Fin v → Tag n r N) (root : Fin v) (key : Fin v → Y) (projected : Position m → Y)
    (ok : ∀ u x, vs u = name f x ↔ key u = projected x) :
    project f vs root = fun x => ((List.finRange v).find?
      (fun u => decide (key u = projected x))).getD root := by
  funext x
  apply congrArg (fun a : Option (Fin v) => a.getD root)
  apply indexed_semantic
  exact fun u _ => (ok u x).trans decide_eq_true_iff.symm

namespace Here
attribute [local instance] Join.fiberEq
section
variable (w : Here h t j ps B D p prev)
include w

theorem project_eq (i : ℕ) :
    let H := B.atlas.set p
    let l := limit s Z t j H
    let E := Join.highEnds s Z t j H prev i
    let vs := vertex (board B D p l i) (Visible.size prev E)
    project (read B D p _) vs (Visible.helper prev E) =
      Join.projectPos s Z t j H prev i := by
  intro H l E vs
  exact project_bridge (read B D p _) vs (Visible.helper prev E) (Visible.key prev E)
    (Visible.ofPos (Records.table s Z t j H prev)) (w.read_tag (l := l) (i := i))

theorem rep_eq (i : ℕ) :
    let H := B.atlas.set p
    let l := limit s Z t j H
    let E := Join.highEnds s Z t j H prev i
    let vs := vertex (board B D p l i) (Visible.size prev E)
    let f := read B D p (Records.table s Z t j H prev).length
    representative f vs (gradeAt B p f (i+1)) ((B.info p).start+(i+1)) =
      Join.repPos s Z t j H prev i := by
  intro H l E vs f
  funext a
  simp only [representative,Join.offsets_eq,Join.repPos,f,H,w.levels,w.start]
  congr 1
  apply indexed_semantic
  intro x _
  simp only [Prod.mk.injEq,decide_eq_true_iff]
  apply and_congr_left'
  exact (eq_comm.trans ((w.read_tag (i := i) (l := l) a x).trans eq_comm))

end

theorem rep_ordinary (a : Visible.Vertex prev (Join.highEnds s Z t j H prev i)) :
    Join.repPos s Z t j H prev i a ≠ Probe.test _ := by
  dsimp only [Join.repPos]
  cases e : List.find? _ _ with
  | none => simp [Probe.test]
  | some v =>
    have ok := List.find?_some e
    have p := of_decide_eq_true ok
    intro eq
    change v = Probe.test _ at eq
    rw [eq] at p
    have m := p.2
    rw [Probe.test,Records.Plan.recoveryGrade] at m
    omega

variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem rows_eq (i b : ℕ) :
    let H := B.atlas.set p
    let f := read B D p (Records.table s Z t j H prev).length
    let g := gradeAt B p f (i+1)
    ∀ (ls : List (Links (Fin (Records.table s Z t j H prev).length))),
      reached f g b ls = Join.distinctBy (Join.addressAt s Z t j H prev i)
        (((ls.headD []).map Prod.fst).filter fun u => decide (g u = b ∧ u ≠ Probe.test _)) := by
  intro H f g ls
  apply unique_eq
  intro a ma b mb
  have na := (of_decide_eq_true (List.mem_filter.mp ma).2).2
  have nb := (of_decide_eq_true (List.mem_filter.mp mb).2).2
  have e := (w.same h good big hit (w.present a) (w.present b)).symm
  rw [w.cell na (i+1),w.cell nb (i+1)] at e
  exact e

end Here
end UMP.UnitWall
