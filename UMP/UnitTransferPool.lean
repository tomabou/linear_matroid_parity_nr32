import UMP.UnitTransferTest

/-! # The two bounded candidate scans on an upper edge -/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Chain.Probe UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

/-- Only the first list is copied in full. The traversal computing its
length, the append, and the at most length-plus-one cells of the second
list all fit in the allowance for the materialized pool. -/
def issue (x y : C) :=
  let l := D x
  let t := (D y).take (l.length+1)
  (l ++ t,80+24*l.length+16*t.length)

theorem issue_eq (x y : C) :
    (issue D x y).1 = pool D x y ∧
    (issue D x y).2 ≤ 80+24*(pool D x y).length := by
  refine ⟨rfl,?_⟩
  simp only [issue,pool,List.length_append]; omega

def seekPair (x y : C) : Option (R × R) × ℕ :=
  match (D x).head? with
  | none => (none,40)
  | some p =>
    let l := issue D x y
    let t := first A M (M p) x y l.1
    (t.1.map (p,·),50+l.2+t.2)

theorem seek_eq (x y : C) :
    (seekPair A M D x y).1 = probe M D x y ∧
    (seekPair A M D x y).2 ≤ 140+9700*(pool D x y).length := by
  simp only [seekPair,probe]
  cases (D x).head? with
  | none => exact ⟨rfl,by change 40 ≤ _; omega⟩
  | some p =>
    obtain ⟨e,t⟩ := first_eq A M (M p) x y (issue D x y).1
    obtain ⟨a,b⟩ := issue_eq D x y
    rw [a] at e t
    change (first A M (M p) x y (issue D x y).1).1.map (p,·) = _ ∧ _
    rw [a,e]
    exact ⟨rfl,by dsimp only; omega⟩

def vol (es : List (C × C)) :=
  (es.map fun e => (pool D e.1 e.2).length).sum

theorem vol_cons (x y : C) (es : List (C × C)) :
    vol D ((x,y)::es) = (pool D x y).length+vol D es := rfl

end UMP.UnitCost.Transfer

