import UMP.UnitAxisIndex

/-! # One pass for first positions and the last-occurrence order -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}

namespace Range
variable (a : Range K) (f : X → K)

/-- On the backwards pass every occurrence writes its address.
Only the first encounter appends a key to the output. -/
def collect : List X → a.Store (Option X) × List K
  | [] => (a.blank none,[])
  | x::l =>
    let d := collect l
    let k := f x
    let keys := if (a.get none d.1 k).isSome then d.2 else k::d.2
    (a.set d.1 k (some x),keys)

@[macro_inline] def table (l : List X) := a.get none (a.collect f l).1

variable [DecidableEq K]

theorem table_eq (l : List X) (small : ∀ x ∈ l, a.Fits (f x)) :
    a.table f l = first f l := by
  unfold table
  induction l with
  | nil => rw [collect,get_blank]; rfl
  | cons x l ih =>
    rw [collect,get_set _ _ _ _ _ (small x List.mem_cons_self),
      ih (fun y h => small y (List.mem_cons_of_mem _ h))]
    rfl

theorem order (l : List X) (small : ∀ x ∈ l, a.Fits (f x)) :
    (a.collect f l).2 = (l.map f).dedup := by
  induction l with
  | nil => simp [collect]
  | cons x l ih =>
    have sub : ∀ y ∈ l, a.Fits (f y) := fun y h => small y (List.mem_cons_of_mem _ h)
    have h : (a.get none (a.collect f l).1 (f x)).isSome = true ↔ f x ∈ l.map f := by
      change (a.table f l (f x)).isSome = true ↔ _
      simp only [a.table_eq _ _ sub,first_eq,List.find?_isSome,decide_eq_true_eq,
        List.mem_map]
    simp only [collect,h,ih sub,List.map_cons,List.dedup_cons]

end Range

end UMP.UnitFold.Packed
