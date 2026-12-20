import UMP.UnitSlotCells

/-! # Filling scalar columns and distributing an ordered list into slots -/
namespace UMP.UnitWall.Packed
open UnitSearch HI HI.Config HI.PhaseLink HI.PhaseLink.Reduced
open UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {K X F : Type} {n r N : ℕ}

variable (a : Range K)

def deposit (f : K → X) : List K → a.Store X → a.Store X
  | [],s => s
  | k :: ks,s => deposit f ks (a.set s k (f k))

@[macro_inline] def column (z : X) (f : K → X) (l : List K) :=
  a.get z (deposit a f l (a.blank z))

def group (who : K → Option K) : List K → a.Store (List K)
  | [] => a.blank []
  | x::l =>
    let d := group who l
    match who x with
    | some k => a.set d k (x :: a.get [] d k)
    | none => d

variable [DecidableEq K]

theorem deposit_eq (z : X) (f : K → X) (l : List K) (s : a.Store X)
    (ok : ∀ x ∈ l, a.Fits x) :
    a.get z (deposit a f l s) = UnitSearch.put (a.get z s) f l := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    rw [deposit,ih _ (fun x h => ok x (List.mem_cons_of_mem _ h)),UnitSearch.put_cons,
       a.get_set _ _ _ _ (ok k List.mem_cons_self)]

theorem column_eq (z : X) (f : K → X) (l : List K)
    (ok : ∀ x ∈ l, a.Fits x) :
    column a z f l = UnitSearch.put (fun _ => z) f l := by
  rw [column,deposit_eq _ _ _ _ _ ok,a.get_blank]

theorem group_eq (who : K → Option K) (l : List K)
    (ok : ∀ x k, who x = some k → a.Fits k) :
    a.get [] (group a who l) = collectBins who l := by
  induction l with
  | nil => rw [group,a.get_blank]; rfl
  | cons x l ih =>
    rw [group,collectBins_cons]
    cases e : who x with
    | none => exact ih
    | some k => rw [a.get_set _ _ _ _ (ok _ _ e),ih]

end UMP.UnitWall.Packed
