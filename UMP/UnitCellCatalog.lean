import UMP.UnitCellFrozen

/-! # Handoff to the wall directory and the root without another search -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open HI.Meter
variable {T : Stored.Packed F s Z} {m : Mem n r N F} {b : Buffers F} {u : Array Bool}

open UnitWall

omit [DecidableEq F] in
theorem describe_eq (a : Atlas (Site n r N)) (side : Site n r N → Bool)
    (d : Desk (Site n r N)) {x y : ReducedData (Site n r N) F}
    (values : x.grid.view = y.grid.view) (edges : x.edges = y.edges) :
    describe a side d x = describe a side d y := by
  have lookup : a.lookup d x.grid = a.lookup d y.grid := by
    funext i j
    simp only [Atlas.lookup,values]
  simp only [describe,lookup,edges]

def directory (e : Encoded F) (s : Selection n) (Z : Finset (Fin r))
    (l : Live n r N F) :=
  let a := Atlas.ofBook l.book
  let z := undo A e l
  let c := options (bits s) (bits Z) N
  (UnitWall.Packed.create a c.base l.desk z.1,z.2+entryFee s Z N+directoryFee a z.1.edges.length)

theorem directory_spec {l : Live n r N F} (ok : At T l m) {ds : Journal n r N}
    (log : m.log = ds.map thin) (room : (freeze (width n r N) m).2 ≤ free l) :
    let z := directory A (encode s Z T) s Z l
    let y := UnitWall.prepare s Z m
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  obtain ⟨values,edges,le⟩ := undo_spec A ok log room
  have book : l.book = m.book := by cases ok; rfl
  have d : l.desk = m.desk := ok.desk
  dsimp only [directory,UnitWall.prepare]
  rw [UnitSearch.Undo.run_eq,book,d,edges,UnitWall.Packed.create_eq,UnitWall.Packed.create_eq]
  exact ⟨describe_eq _ _ _ values edges,Nat.add_le_add_right (Nat.add_le_add_right le _) _⟩

variable {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)

def solve (e : Encoded F) (s : Selection n) (Z : Finset (Fin r))
    (l : Live n r N F) (j : ℕ) :=
  let z := directory A e s Z l
  let data := stock z.1
  let out := UnitRoot.machine R hq z.1 data.1 s Z j
  (out.1,z.2+data.2+out.2+100)

theorem solve_spec {l : Live n r N F} (ok : At T l m) {ds : Journal n r N}
    (log : m.log = ds.map thin) (room : (freeze (width n r N) m).2 ≤ free l) (j : ℕ) :
    let z := solve A R hq (encode s Z T) s Z l j
    let y := UnitRoot.solveHit R hq s Z m j
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  obtain ⟨eq,le⟩ := directory_spec A ok log room
  dsimp only [solve,UnitRoot.solveHit]
  rw [eq]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right le _) _) _⟩

end UMP.UnitCost.ProbeCell
