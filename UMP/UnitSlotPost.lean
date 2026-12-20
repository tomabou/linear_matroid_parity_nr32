import UMP.UnitSlotCatalog
import UMP.UnitPostorder

/-! # One direct array of completed row pointers for the entire postorder -/
namespace UMP.UnitWall.Packed
open UnitSearch HI HI.Config HI.PhaseLink HI.PhaseLink.Reduced
open UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {K X F : Type} {n r N : ℕ}

variable [Field F] [DecidableEq F] (B : Catalog n r N F)

abbrev Storage := (slots B.atlas).Store (ℕ → Row n r N F)

def view (t : Storage B) : Bank n r N F :=
  (slots B.atlas).get (fun _ => #[]) t

/-- Each installation finishes evaluating the new rows before changing
the directory. There is no per-wall copy of the table. -/
def process : List (ID n r N) → Storage B × ℕ
  | [] => ((slots B.atlas).blank (fun _ => #[]),0)
  | p :: l =>
    let a := process l
    let z := installRows B (view B a.1) p
    ((slots B.atlas).set a.1 p z.1,a.2+z.2)

def collect (l : List (ID n r N)) :=
  let t := process B l
  (view B t.1,t.2)

theorem collect_eq (l : List (ID n r N)) (ok : ∀ p ∈ l, p ∈ B.atlas.ring) :
    collect B l = post B l := by
  induction l with
  | nil =>
    simp only [collect,process,view,Range.get_blank,post]
  | cons p l ih =>
    have e := ih (fun x m => ok x (List.mem_cons_of_mem _ m))
    rw [post,← e]
    simp only [collect,process,view,Range.get_set _ _ _ _ _ (ring_fit (ok p List.mem_cons_self))]

open Frozen
theorem order_eq {s : UMP.Selection n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Pivot (Node n r N))} (fit : UnitWall.Fits B s Z t j ps) :
    collect B B.order = post B B.order :=
  collect_eq B _ (fun _ m => fit.member.mp m)

end UMP.UnitWall.Packed
