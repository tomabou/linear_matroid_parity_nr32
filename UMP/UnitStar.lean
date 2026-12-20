import UMP.UnitGraphs

/-!
# The low terminal

A single first-occurrence directory selects a predecessor for each
vertex. Constructing the star only tests presence. A path is traced
when that spoke is selected by the forest routine.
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
open Shell.TreeBasis

@[macro_inline] def routes (f : Fin m → Ticket n r N) (ls : List (Links (Fin m))) {v : ℕ}
    (vs : Fin v → Tag n r N) :=
  let a := indexed (name f) ((ls.headD []).map Prod.fst)
  fun i => a (vs i)

def low (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (f : Fin m → Ticket n r N) (ls : List (Links (Fin m))) (dirs : Parents m)
    (v : ℕ) (vs : Fin v → Tag n r N) : Graph n r N F :=
  let r := routes f ls vs
  let col := fun i : Fin v => if i.val = 0 then (∅ : UnitColumn F).insert 0 1 else ∅
  let es := if hv : 0 < v then
    ((List.finRange v).filter (fun i => (r i).isSome)).map (Prod.mk (⟨0,hv⟩ : Fin v))
    else []
  let path := fun e : Pick (Fin v) ℕ =>
    ((r (if e.src.val = 0 then e.dst else e.src)).map (fun x => (trail dirs x).map f)).getD []
  graph B D p v vs col es path

namespace Here
variable (w : Here h t j ps B D p prev)
include w

theorem routes_eq (l i : ℕ) :
    let ys := Records.table s Z t j (B.atlas.set p) prev
    let E := Visible.bucket s Z t j (B.atlas.set p) prev l i
    let k := Visible.size prev E
    let vs := vertex (board B D p l i) k
    let f := read B D p ys.length
    let r := explain s Z t j (B.atlas.set p) prev B.atlas D
    ∀ (ls : List (Links (Fin ys.length))) (dirs : Parents ys.length)
      (_ : trail dirs = backtrack ls) (v : Fin k),
      (routes f ls vs v).map (fun x => ((trail dirs x).map f).map r) =
        Join.selectRoute prev ys ls E v := by
  intro ys E k vs f r ls dirs eq v
  have lookup : routes f ls vs v =
      ((ls.headD []).map Prod.fst).find? (fun x => decide
        (Visible.key prev E v = Visible.ofPos ys x)) := by
    apply indexed_semantic
    intro x _
    rw [decide_eq_true_iff,eq_comm]
    exact w.read_tag (i := i) (l := l) v x
  have de : r ∘ f = ys.get := funext (fun i => (w.atIndex i).2)
  simp only [lookup,eq,List.map_map,de,Join.selectRoute]

theorem low_eq (l i : ℕ) :
    let H := B.atlas.set p
    let ys := Records.table s Z t j H prev
    let E := Visible.bucket s Z t j H prev l i
    let k := Visible.size prev E
    let vs := vertex (board B D p l i) k
    let f := read B D p ys.length
    let r := explain s Z t j H prev B.atlas D
    ∀ (ls : List (Links (Fin ys.length))) (dirs : Parents ys.length)
      (_ : trail dirs = backtrack ls),
      (low B D p f ls dirs k vs).display r =
        Visible.star s Z t j H prev E (Join.selectRoute prev ys ls E) := by
  intro H ys E k vs f r ls dirs eq
  let reach := Join.selectRoute prev ys ls E
  let u := Visible.helper prev E
  have routesAt (v : Fin k) :
      (routes f ls vs v).map (fun x => ((trail dirs x).map f).map r) = reach v :=
    w.routes_eq l i ls dirs eq v
  have test (v : Fin k) : v.val = 0 ↔ v = u := ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
  have col : (fun i : Fin k => if i.val = 0 then (∅ : UnitColumn F).insert 0 1 else ∅) =
      Visible.unitCol prev E := by
    funext v; simp only [test,Visible.unitCol,u]
  have es : ((List.finRange k).filter (fun i => (routes f ls vs i).isSome)).map (Prod.mk u) =
      Visible.spokes prev E reach := by
    simp only [Visible.spokes,← routesAt,Option.isSome_map,u]
    rfl
  have pa (e : Pick (Fin k) ℕ) :
      (((routes f ls vs (if e.src.val = 0 then e.dst else e.src)).map
        (fun x => (trail dirs x).map f)).getD []).map r = Visible.recover prev E reach e := by
    simp only [Visible.recover,← routesAt,test,u]
    cases routes f ls vs (if e.src = Visible.helper prev E then e.dst else e.src) <;> rfl
  have pos : 0 < k := u.isLt
  dsimp only [low]
  rw [dite_eq_left pos,col]
  rw [show (⟨0,pos⟩ : Fin k) = u by rfl,es]
  rw [w.graph_eq (i := i) (l := l)]
  exact congrArg _ (funext pa)

end Here
end UMP.UnitWall
