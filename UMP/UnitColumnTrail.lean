import UMP.UnitColumnGraph

/-! # Lengths actually read on the two histories -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open UnitWall HI HI.PhaseLink HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static
open Shell.TreeBasis Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096
variable {N m l i : ℕ} {B : Catalog n r N F} {p : ID n r N} {D : Bank n r N F}
    {g : Graph n r N F}


def Short (l : ℕ) (g : Graph n r N F) : Prop :=
  ∀ e, (g.path e).length ≤ 3*l+2

omit [Field F] [DecidableEq F] in
theorem back_limit {v : ℕ} (f : Fin m → Ticket n r N) (us : List (Position m))
    (xy : Sweep.LayerEdges m) (owner : Position m → Fin v)
    (d : Parents m) (j : Joints m) (k : ℕ)
    (len : d.length ≤ l+1) (lim : k ≤ l) (e : Pick (Fin v) ℕ) :
    (stitch f us xy owner (trail d) (trace k j) e).length ≤ 3*l+2 := by
  unfold stitch pathFor
  split
  · next u x y _ _ =>
      rw [List.length_map,List.length_append]
      exact (Nat.add_le_add (trail_length _ _) (trace_length _ _ _ _)).trans (by omega)
  exact Nat.zero_le _

omit [DecidableEq F] in
theorem low_limit (f : Fin m → Ticket n r N) (ls : List (Links (Fin m))) (d : Parents m)
    (vs : Fin v → Tag n r N) (len : d.length ≤ l+1) :
    Short l (low B D p f ls d v vs) := by
  intro e
  dsimp only [low,graph]
  generalize routes f ls vs _ = x
  cases x with
  | none => exact Nat.zero_le _
  | some z =>
    simp only [Option.map_some,Option.getD_some,List.length_map]
    exact (trail_length _ _).trans (by omega)

theorem high_limit (f : Fin m → Ticket n r N) (M : Matrix (Position m) (Position m) F)
    (ls : List (Links (Fin m))) (rs : Sweep.Pages m)
    (d : Parents m) (j : Joints m) (k : ℕ) (es : List (Arc n r N))
    (vs : Fin v → Tag n r N) (len : d.length ≤ l+1) (lim : k ≤ l) :
    Short l (high B D p f i M ls rs (trail d) (trace k j) es v vs) := by
  rw [high]
  split
  · intro e
    dsimp only [Graph.prune,graph]
    exact back_limit _ _ _ _ d j k len lim e
  exact fun _ => Nat.zero_le _

end UMP.UnitCost.Columns
