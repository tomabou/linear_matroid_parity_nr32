import UMP.UnitAxisTickets

/-! # Two read-before-write marks and a reverse-edge directory -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}
open UnitPlanner.ArrayPass
variable {C R P Q : Type} {w v : ℕ} (pos : C → Fin w)

variable [Field F] [DecidableEq F] (M : R → C → F) (D : C → List R)

def extend : List (C × C) → Vector Bool w × List (Edge C R)
  | [] => (Vector.ofFn (fun _ => false),[])
  | (x,y)::es =>
    let z := extend es
    match probe M D x y with
    | none => z
    | some (i,j) =>
      let walk := connect M D x y i j (z.1.get ∘ pos)
      let links := ⟨x,y,i,j⟩ :: (walk x ++ walk y ++ z.2)
      (put pos (put pos z.1 y true) x true,links)

theorem extend_eq [DecidableEq C] (inj : Function.Injective pos) (es : List (C × C)) :
    ((extend pos M D es).1.get ∘ pos,(extend pos M D es).2) = UnitFold.grow M D es := by
  induction es with
  | nil => rw [extend,get_fn]; rfl
  | cons z es ih =>
    rcases z with ⟨x,y⟩
    rw [extend,UnitFold.grow,← ih]
    cases probe M D x y with
    | none => rfl
    | some t =>
      cases t
      simp only [put_eq pos inj]

variable (idx : Q → Fin v) (active : Q → Bool)

def ledger : List (Edge C Q) → Vector (Option (Edge C Q)) v
  | [] => Vector.ofFn (fun _ => none)
  | e::l =>
    let t := ledger l
    if active e.j then put idx t e.i (some e) else t

def project (g : Groups P Q) (extra : List P) (l : List (Edge C Q)) :=
  let t := ledger idx active (oriented l)
  l.map (move g.rep) ++ extra.filterMap fun i =>
    (t.get (idx (g.key i))).map (spokeAt g.rep i)

variable [DecidableEq Q] (inj : Function.Injective idx)
include inj

theorem ledger_eq (l : List (Edge C Q)) :
    (ledger idx active l).get ∘ idx = Twins.register active l := by
  induction l with
  | nil => rw [ledger,get_fn]; rfl
  | cons e l ih =>
    simp only [ledger,Twins.register]
    split <;> simp only [put_eq idx inj,ih]

theorem project_eq (g : Groups P Q) (extra : List P) (l : List (Edge C Q)) :
    project idx active g extra l = expand g active extra l := by
  simp only [project,expand,← ledger_eq idx active inj]; rfl

end UMP.UnitFold.Packed
