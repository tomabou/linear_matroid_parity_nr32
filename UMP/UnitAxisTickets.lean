import UMP.UnitAxisBuild

/-! # Ticket installation by two addressed list-head writes -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}
open UnitPlanner.ArrayPass
variable {C R P Q : Type} {w v : ℕ} (pos : C → Fin w)

def addTicket (t : Vector (List (Ticket C R)) w) (x : C) (e : Ticket C R) :=
  put pos t x (e :: t.get (pos x))

def addPair (D : C → List R) (t : Vector (List (Ticket C R)) w) (e : Ticket C R) :=
  let t' := if (D e.y).isEmpty then t else addTicket pos t e.x e
  if (D e.x).isEmpty then t' else addTicket pos t' e.y e

variable [Field F] [DecidableEq F] (M : R → C → F) (D : C → List R)

def fill : List (C × C) → Vector (List (Ticket C R)) w
  | [] => Vector.ofFn fun _ => []
  | (x,y)::es => addPair pos D (fill es) (ticket M D x y)

variable [DecidableEq C] (inj : Function.Injective pos)
include inj

theorem addTicket_eq (t : Vector (List (Ticket C R)) w) (x : C) (e : Ticket C R) :
    (addTicket pos t x e).get ∘ pos = TreeTransfer.register (t.get ∘ pos) x e := by
  rw [addTicket,put_eq pos inj]; rfl

theorem addPair_eq (t : Vector (List (Ticket C R)) w) (e : Ticket C R) :
    (addPair pos D t e).get ∘ pos = TreeTransfer.install D (t.get ∘ pos) e := by
  simp only [addPair,TreeTransfer.install]
  split <;> split <;> simp only [addTicket_eq pos inj]

theorem fill_eq (es : List (C × C)) :
    (fill pos M D es).get ∘ pos = TreeTransfer.prepare M D es := by
  induction es with
  | nil => rw [fill,get_fn]; rfl
  | cons p es ih =>
    rcases p with ⟨x,y⟩
    rw [fill,addPair_eq _ _ inj,ih,TreeTransfer.prepare]

end UMP.UnitFold.Packed
