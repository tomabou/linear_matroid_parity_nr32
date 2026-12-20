import UMP.UnitCols

/-!
# The upper terminal graphs

Source rows are the retained last occurrences in the current lower
front. The edge list and its suppliers come from a suffix of the upper
history. Only the selected picks invoke both indexed path routines.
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

@[macro_inline] def stitch {v : ℕ} (f : Fin m → Ticket n r N)
    (us : List (Position m)) (xy : Sweep.LayerEdges m) (owner : Position m → Fin v)
    (pa : Position m → List (Fin m)) (pb : Position m → Position m → List (Fin m)) :=
  pathFor us xy owner (fun u x y => (pa u ++ pb x y).map f)

def high [DecidableEq F] (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (f : Fin m → Ticket n r N) (i : ℕ)
    (M : Matrix (Position m) (Position m) F)
    (ls : List (Links (Fin m))) (rs : Sweep.Pages m)
    (pa : Position m → List (Fin m)) (pb : Position m → Position m → List (Fin m))
    (es : List (Arc n r N)) (v : ℕ) (vs : Fin v → Tag n r N) : Graph n r N F :=
  if hv : 0 < v then
    let g := gradeAt B p f (i+1)
    let target := (B.info p).start+(i+1)
    let b := 2*p.1+1-target
    let us := reached f g b ls
    let xy := Sweep.current rs
    let rep := representative f vs g target
    let owner := project f vs ⟨0,hv⟩
    let col := columns f M us rep es
    let edges := xy.map fun q => (owner q.1,owner q.2)
    let path := stitch f us xy owner pa pb
    (graph B D p v vs col edges path).prune
  else graph B D p v vs (fun _ => ∅) [] (fun _ => [])

namespace Here
section
variable (w : Here h t j ps B D p prev)
include w

theorem stitch_eq {es : List (Visible.End n r N F)} :
    let H := B.atlas.set p
    let ys := Records.table s Z t j H prev
    let r := explain s Z t j H prev B.atlas D
    let m := ys.length
    ∀ (us : List (Position m)) (xy : Sweep.LayerEdges m) (owner : Position m → Visible.Vertex prev es)
      (pa : Position m → List (Fin m)) (pb : Position m → Position m → List (Fin m)),
    (fun e => (stitch (read B D p m) us xy owner pa pb e).map r) =
      Visible.highPath prev es us xy owner (fun u a b => (pa u ++ pb a b).map (Join.lookupArray ys)) := by
  intro H ys r m us xy owner pa pb
  have e : r ∘ read B D p m = Join.lookupArray ys := by
    rw [Join.lookupArray_eq]
    exact funext fun i => (w.atIndex i).2
  funext z
  rw [stitch,path_eq (prev := prev) (es := es)]
  simp only [List.map_map,e]

omit [Field F] w in
theorem reached_ne {f : Fin m → Ticket n r N} {g : Position m → ℕ} {b : ℕ}
    {ls : List (Links (Fin m))} {x : Position m} (h : x ∈ reached f g b ls) :
    x ≠ Probe.test _ := by
  rw [reached,(unique_spec _ _).2] at h
  exact (of_decide_eq_true (List.mem_filter.mp ((Join.distinctBy_spec _ _).1 x h)).2).2

end
end Here
end UMP.UnitWall
