import UMP.UnitGroupTick

/-! # Materializing a completed page without keeping an old directory -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config HI.Reverse HI.Reverse.Heads
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)


def bins (owner : Vector (Option V) m) : List V → Vector (List V) m
  | [] => init a (fun _ => [])
  | z::l =>
    let r := bins owner l
    match read a owner z with
    | none => r
    | some b => setAt a r b (z :: read a r b)

theorem bins_eq (owner : Vector (Option V) m) (l : List V) :
    read a (bins a owner l) = collectBins (read a owner) l := by
  induction l with
  | nil =>
    rw [bins,read_init]
    rfl
  | cons z l ih =>
    rw [bins,collectBins_cons]
    cases read a owner z with
    | none => exact ih
    | some i => simp only [read_set,ih]

def snapshot (l : List V) : Page V :=
  let p := desk a u g
  let keys := l.filter (current p)
  let own := write a (bidder p) l (init a (fun _ => none))
  let time := write a (fun x => (read a u.born x).getD 0) keys (init a (fun _ => 0))
  let grouped := bins a own l
  ⟨keys,read a grouped,read a own,read a time⟩

theorem snapshot_eq (l : List V) :
    snapshot a u g l = page (desk a u g) l := by
  simp only [snapshot,page,bins_eq,write_eq,read_init]
  rfl

end UMP.UnitSearch.Direct
