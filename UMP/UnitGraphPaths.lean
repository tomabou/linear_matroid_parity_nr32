import UMP.UnitServe

/-! # The recovered paths refer only to tickets of the supplied table -/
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
section
variable [DecidableEq F]
def SafePath (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (g : Graph n r N F) :=
  ∀ e, ∀ x ∈ g.path e, x ∈ tickets B D p

variable {f : Fin m → Ticket n r N} {v : ℕ}

omit [Field F] [DecidableEq F] in
theorem pathFor_mem {I : Type} {ys : List I} {xy : List (I × I)} {owner : I → Fin v}
    {fn : I → I → I → List (Fin m)} {e : Pick (Fin v) ℕ} {z : Ticket n r N}
    (mf : ∀ i, f i ∈ tickets B D p) (mz : z ∈ pathFor ys xy owner
      (fun u a b => (fn u a b).map f) e) : z ∈ tickets B D p := by
  unfold pathFor at mz
  split at mz
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp mz
    exact mf i
  contradiction

omit [DecidableEq F] in
theorem low_safe (mf : ∀ i, f i ∈ tickets B D p)
    (ls : List (Links (Fin m))) (dirs : Parents m) (vs : Fin v → Tag n r N) :
    SafePath B D p (low B D p f ls dirs v vs) := by
  intro e x mx
  change x ∈ ((routes f ls vs (if e.src.val = 0 then e.dst else e.src)).map
    (fun u => (trail dirs u).map f)).getD [] at mx
  generalize routes f ls vs (if e.src.val = 0 then e.dst else e.src) = q at mx
  cases q with
  | none => contradiction
  | some v =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mx
    exact mf i

theorem high_safe (mf : ∀ i, f i ∈ tickets B D p) (i : ℕ)
    (M : Matrix (Position m) (Position m) F)
    (ls : List (Links (Fin m))) (rs : Sweep.Pages m)
    (pa : Position m → List (Fin m)) (pb : Position m → Position m → List (Fin m))
    (es : List (Arc n r N)) (vs : Fin v → Tag n r N) :
    SafePath B D p (high B D p f i M ls rs pa pb es v vs) := by
  rw [high]
  split
  · intro e x mx
    dsimp only [Graph.prune,graph,stitch] at mx
    exact pathFor_mem mf mx
  intro e x mx
  contradiction

namespace Here
variable (w : Here h t j ps B D p prev)
include w

theorem menu_safe (z : Sheets (Records.table s Z t j (B.atlas.set p) prev).length) :
    SafePath B D p (menu B D p _ z i) := by
  have mf := fun i => (w.atIndex i).1
  dsimp only [menu,menuWith]
  split
  · exact low_safe mf _ _ _
  exact high_safe mf _ _ _ _ _ _ _ _

theorem safe {g : Graph n r N F} (mg : g ∈ (serve B D p).1) : SafePath B D p g := by
  rw [serve,w.width,serveM_eq] at mg
  dsimp only at mg
  split at mg
  · contradiction
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mg
  exact w.menu_safe _

end Here
end
end UMP.UnitWall
