import UMP.UnitAxisEdges

/-! # Materialized supports, transfer tickets, and expansion records -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}
open UnitPlanner.ArrayPass
variable {C R P Q : Type} {w v : ℕ} (pos : C → Fin w)

def stash (values : C → List X) : List C → Vector (List X) w
  | [] => Vector.ofFn fun _ => []
  | x::l => put pos (stash values l) x (values x)

theorem stash_eq [DecidableEq C] (inj : Function.Injective pos)
    (values : C → List X) (l : List C) :
    (stash pos values l).get ∘ pos = cache (fun _ => []) values l := by
  induction l with
  | nil => rw [stash,get_fn]; rfl
  | cons x l ih => rw [stash,put_eq pos inj,ih,cache]

variable [Field F] [DecidableEq F] (idx : Q → Fin v) (g : Groups P Q)
    (active : Q → Bool) (extra : List P) (M : P → C → F) (b : Q → Y → F)
    (D : C → List (ActiveRows b id)) (es : List (C × C)) (S : Q → List C)
    (rows : List Q)

def transfer :=
  let L := M ∘ g.rep
  let R := restrict L id b
  let T := fill pos R D es
  let o : TreeTransfer.Output C (ActiveRows b id) Q :=
    ⟨(extend pos R D es).2,rows.map fun i => (i,query R (T.get ∘ pos) (L i) (S i))⟩
  (candidates D es o,project idx active g extra o.traces)

theorem transfer_eq [DecidableEq C] [DecidableEq Q]
    (ci : Function.Injective pos) (ri : Function.Injective idx) :
    transfer pos idx g active extra M b D es S rows =
      merge g active extra M b D es S rows := by
  simp only [transfer,merge,project_eq idx _ ri,fill_eq pos _ _ ci,← extend_eq pos _ _ ci]

end UMP.UnitFold.Packed
