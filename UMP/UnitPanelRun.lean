import UMP.UnitPanelDirectory
import UMP.UnitTransferSchedule

/-! # One table for the two histories and all terminal graphs -/
namespace UMP.UnitCost.Panel
open UnitSearch UnitWall Sparse HI.PhaseLink Shell.Chain Shell.Chain.Probe DirectIndex
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {r n N m : ℕ} (A : PairMatrix F r n)
    (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)

variable (b : Buffers ℕ)

def run :=
  let m := (tickets B D p).length
  let l := (B.info p).room
  if l = 0 then ((([],0),0),0) else
    let f := read B D p m
    let es := arcs B D p
    let t := materialize A B D p es b
    let M := Matrix.of fun x y => (probe A f t.1 x y).1
    let z := Transfer.replace A B D p f es M
    let all := menuWith B D p m z.1 f es M
    ((((List.range l).map all,z.1.price l),z.2),t.2)

theorem run_spec (h : Room (arcs B D p) b) :
    let z := run A B D p b
    z.1 = Transfer.serveTests A B D p ∧ z.2 ≤ 18+4900*(arcs B D p).length := by
  let m := (tickets B D p).length
  let f := read B D p m
  let es := arcs B D p
  let t := materialize A B D p es b
  obtain ⟨fee,lookup⟩ := materialize_spec A B D p es b h
  have e : (Matrix.of fun x y => (probe A f t.1 x y).1) = matrix B D p f es :=
    Matrix.ext (lookup m f)
  dsimp only [run,Transfer.serveTests]
  split
  · exact ⟨rfl,Nat.zero_le _⟩
  · dsimp only [m,f,es,t] at e
    rw [e]
    exact ⟨rfl,fee⟩

end UMP.UnitCost.Panel
