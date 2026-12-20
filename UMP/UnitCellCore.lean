import UMP.UnitCellChain
import UMP.UnitProgram

/-! # Entering the continuation from the actual prefix state -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

variable {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F}

def later (b : Buffers F) (x : Front.State F) :=
  let u := Boundary.rounds.run A ()
  let z := chain A R hq b (u.1,x.2.1)
  (z.1,1+u.2+1+(1+1+1)+1+z.2+1)

theorem later_le (size : Sized n r b) (x : Front.State F) :
    Cheaper b.2.size (later A R hq b x) ((Complete.more R hq).run A x) := by
  rw [Complete.more_eq]
  intro h
  dsimp only [later] at h ⊢
  obtain ⟨out,cost⟩ := chain_le A R hq size ((Boundary.rounds.run A ()).1,x.2.1) (by omega)
  exact ⟨out,by omega⟩

def core (b : Buffers F) :=
  let z := (Prefix.prepare R hq).run A ()
  let t := Prefix.stop.run A z.1
  let v := if t.1 then Front.mask.run A z.1 else later A R hq b z.1
  (v.1,z.2+(t.2+v.2+1)+1)

theorem core_le (size : Sized n r b) :
    Cheaper b.2.size (core A R hq b) ((Complete.core R hq).run A ()) := by
  rw [Complete.core,Prefix.resume,Code.run,Code.run]
  intro h
  dsimp only [core] at h ⊢
  cases flag : (Prefix.stop.run A ((Prefix.prepare R hq).run A ()).1).1 with
  | false =>
    simp only [flag,Bool.false_eq_true,ite_false] at h ⊢
    obtain ⟨out,cost⟩ := later_le A R hq size ((Prefix.prepare R hq).run A ()).1 (by omega)
    exact ⟨out,by omega⟩
  | true => exact ⟨rfl,le_rfl⟩

end UMP.UnitCost.ProbeCell
