import UMP.UnitUndoRun
import UMP.UnitCellUndo

/-!
# The table exported by the packed reversal

The resulting grid has no pending writes. Its base is the single-cell
probe of the two buffers left by reversal. Thus consumers see the same
matrix, with no copy of the full vertex square.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open HI.Meter
variable {T : Stored.Packed F s Z} {m : Mem n r N F} {b : Buffers F} {u : Array Bool}

def unload (e : Encoded F) (c : ℕ) (buf : Buffers F) : Grid (Site n r N) F :=
  Grid.start fun x y => (probe A e buf c x y).1

def undo (e : Encoded F) (x : Live n r N F) :
    ReducedData (Site n r N) F × ℕ :=
  let book := x.book.reverse
  let E := sources x.book x.log
  let idx := UnitSearch.Undo.view (UnitSearch.Undo.bins (destination book) E)
  let z := retract A e x.lanes idx.1 (discard x.book) x.pos x.buf x.log
  (⟨unload A e z.1.1 z.1.2,E⟩,
    200*((x.log.length+1)*(x.book.length+1)+idx.2+width n r N+1)+z.2)

theorem unload_eq {g : Grid (Site n r N) F} (rep : Image g b) (init : g.base = origin T N) :
    (unload A (encode s Z T) g.cells.size b).view = g.view := by
  rw [unload,Grid.start_view]
  exact funext fun x => funext fun y => (probe_spec A rep init x y).1

theorem undo_spec {l : Live n r N F} (ok : At T l m) {ds : Journal n r N}
    (log : m.log = ds.map thin) (room : (freeze (width n r N) m).2 ≤ free l) :
    let z := undo A (encode s Z T) l
    let y := freeze (width n r N) m
    z.1.grid.view = y.1.grid.view ∧ z.1.edges = y.1.edges ∧ z.2 ≤ y.2 := by
  dsimp only [undo]
  rw [UnitSearch.Undo.bins_eq]
  cases ok with
  | @state _ b u rep init clear =>
    have space := At.left rep room
    dsimp only [freeze] at space
    let idx := HI.Reverse.Heads.buckets (destination m.book.reverse) (sources m.book m.log)
    have left : m.grid.cells.size +
        (backwards m.lanes idx.1 (discard m.book) m.grid m.log).2 ≤ b.2.size := by
      unfold idx; omega
    rw [log] at left
    have v := retract_spec A rep init m.lanes idx.1 (discard m.book) ds left
    rw [← log] at v
    have out := unload_eq A v.image (v.base.trans init)
    rw [← v.count] at out
    exact ⟨out,rfl,Nat.add_le_add_left v.fee _⟩

end UMP.UnitCost.ProbeCell
