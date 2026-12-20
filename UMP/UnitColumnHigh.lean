import UMP.UnitColumnWrites
import UMP.UnitColumnMenu

/-! # Physical row range and number of writes for an upper packet -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open UnitWall HI HI.PhaseLink HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static
open Shell.TreeBasis Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096
variable {N m l i : ℕ} {B : Catalog n r N F} {p : ID n r N} {D : Bank n r N F}
    {g : Graph n r N F}


theorem firsts_le {X K : Type} [DecidableEq K] (f : X → K) (xs : List X) :
    (UnitWall.unique f xs).2.length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [UnitWall.unique,List.length_cons]
    split
    · exact ih.trans (Nat.le_succ _)
    exact Nat.succ_le_succ ih

theorem reached_le (f : Fin m → Ticket n r N) (g : Position m → ℕ) (b : ℕ)
    (ls : List (Links (Fin m))) :
    (reached f g b ls).length ≤ (ls.headD []).length := by
  unfold reached
  exact (firsts_le _ _).trans ((List.length_filter_le _ _).trans (List.length_map _).le)

theorem high_writes (f : Fin m → Ticket n r N) (M : Matrix (Position m) (Position m) F)
    (ls : List (Links (Fin m))) (rs : Sweep.Pages m)
    (pa : Position m → List (Fin m)) (pb : Position m → Position m → List (Fin m))
    (es : List (Arc n r N)) (vs : Fin v → Tag n r N) (len : (ls.headD []).length ≤ h) :
    Generated (high B D p f i M ls rs pa pb es v vs).col h (es.length+1) := by
  rw [high]
  by_cases hv : 0 < v
  · rw [dite_eq_left hv]
    dsimp only [Graph.prune,graph,columns]
    exact scattered _ _ _ _ _ ((reached_le _ _ _ _).trans len)
  rw [dite_eq_right hv]
  exact empty_data _ _

end UMP.UnitCost.Columns
