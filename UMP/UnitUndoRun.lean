import UMP.UnitUndoArray

/-! # The numerical retraction uses the same direct reverse index -/
namespace UMP.UnitSearch.Undo
open UnitWall.Packed HI HI.Reverse HI.Reverse.Heads HI.PhaseLink
set_option synthInstance.maxSize 4096
variable {X V F : Type} {n r N : ℕ}

variable [Field F] [DecidableEq F] (m : Memory (Site n r N) F)

def run : ReducedData (Site n r N) F × ℕ :=
  let book := m.book.reverse
  let E := sources m.book m.log
  let idx := view (bins (destination book) E)
  let z := backwards m.lanes idx.1 (discard m.book) m.grid m.log
  (⟨z.1,E⟩,200*((m.log.length+1)*(m.book.length+1)+idx.2+width n r N+1)+z.2)

theorem run_eq : run m = freeze (width n r N) m := by
  simp only [run,freeze,bins_eq]

end UMP.UnitSearch.Undo
