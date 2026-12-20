import UMP.UnitFoldNames

/-!
# Representative transfers with two direct mark operations per expansion

Each forest edge leads to two sparse pivot scans, one in preparation
and one here. A successful expansion scans a support only on its first
use. The remaining searches use the two-row tickets of the original
transfer algorithm. The expression `candidates` pays the two candidate
pools, the emitted list and the individual ticket visits.
-/
namespace UMP.UnitFold
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096

variable {F K J X : Type} {m : ℕ}
variable {P Q C R Y : Type} [DecidableEq C] [Field F] [DecidableEq F]

def connect (M : R → C → F) (D : C → List R) (x y : C) (i j : R)
    (mark : C → Bool) (v : C) :=
  if mark v then [] else (D v).map (spoke M x y i j)

def grow (M : R → C → F) (D : C → List R) :
    List (C × C) → (C → Bool) × List (Edge C R)
  | [] => (fun _ => false,[])
  | (x,y)::es =>
    let z := grow M D es
    match probe M D x y with
    | none => z
    | some (i,j) =>
      let p := connect M D x y i j z.1
      (Function.update (Function.update z.1 y true) x true,
       ⟨x,y,i,j⟩ :: (p x ++ p y ++ z.2))

theorem grow_eq (M : R → C → F) (D : C → List R) (es : List (C × C)) :
    grow M D es = ((fun x => decide (x ∈ (TreeTransfer.build M D es).1)),
      (TreeTransfer.build M D es).2) := by
  induction es with
  | nil => simp [grow,TreeTransfer.build]
  | cons z es ih =>
    rcases z with ⟨x,y⟩
    rw [grow,TreeTransfer.build,ih]
    cases probe M D x y with
    | none => rfl
    | some v =>
      rcases v with ⟨i,j⟩
      simp only [connect,TreeTransfer.attach,UnitPlanner.bit,decide_eq_true_eq]

variable [DecidableEq Q]

def merge (g : Groups P Q) (active : Q → Bool) (extra : List P)
    (M : P → C → F) (b : Q → Y → F) (D : C → List (ActiveRows b id))
    (es : List (C × C)) (S : Q → List C) (rows : List Q) :=
  let L := M ∘ g.rep
  let R := restrict L id b
  let T := TreeTransfer.prepare R D es
  let o : TreeTransfer.Output C (ActiveRows b id) Q :=
    ⟨(grow R D es).2,rows.map fun i => (i,query R T (L i) (S i))⟩
  (candidates D es o,expand g active extra o.traces)

theorem merge_eq (g : Groups P Q) (active : Q → Bool) (extra : List P)
    (M : P → C → F) (b : Q → Y → F) (D : C → List (ActiveRows b id))
    (es : List (C × C)) (S : Q → List C) (rows : List Q) :
    merge g active extra M b D es S rows = Twins.run g active extra M b D es S rows := by
  simp only [merge,grow_eq,Twins.run,transfer]

end UMP.UnitFold
