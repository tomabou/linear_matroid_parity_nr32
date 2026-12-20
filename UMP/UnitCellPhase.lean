import UMP.UnitCellBlocking

/-! # The single-path case and the two branches on arbitrary packed input -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

variable {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F}

def terminal (b : Buffers F) (T : Stored.Packed F s Z) :
    UnitIteration.Result F r n :=
  let z := search A T (r/2) b
  match z.1.2 with
  | .done _ => (⟨s,Z,T⟩,true,z.2+100)
  | .hit l _ x y =>
    let u := UnitSearch.decode s Z (l.desk.word x) (l.desk.word y)
    let t := UnitRestore.exchange R hq u.1.1 u.1.2 T
    (⟨u.1.1,u.1.2,t.1⟩,false,z.2+u.2+t.2+100)

theorem terminal_aux (size : Sized n r b) (T : Stored.Packed F s Z)
    (pay : (launch T (r/2)).2 ≤ b.2.size) :
    let z := terminal A R hq b T
    let y := UnitIteration.single R hq T
    z.1 = y.1 ∧ z.2.1 = y.2.1 ∧ z.2.2 ≤ y.2.2 := by
  dsimp only [terminal,UnitIteration.single]
  obtain ⟨_,match',le,_⟩ := search_spec A size T (r/2) pay
  cases h : (launch T (r/2)).1 with
  | done v =>
    rw [h] at match'
    obtain ⟨l,e⟩ := match'.done_eq
    rw [e]
    exact ⟨rfl,rfl,Nat.add_le_add_right le 100⟩
  | hit v j x y =>
    rw [h] at match'
    obtain ⟨l,e,ok⟩ := match'.hit_eq
    rw [e]
    dsimp only
    rw [ok.desk]
    exact ⟨rfl,rfl,Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right le _) _) 100⟩

theorem terminal_spec (size : Sized n r b) (T : Stored.Packed F s Z)
    (room : (UnitIteration.single R hq T).2.2 ≤ b.2.size) :
    let z := terminal A R hq b T
    let y := UnitIteration.single R hq T
    z.1 = y.1 ∧ z.2.1 = y.2.1 ∧ z.2.2 ≤ y.2.2 := by
  apply terminal_aux A R hq size T
  dsimp only [UnitIteration.single] at room
  cases h : (launch T (r/2)).1 <;> rw [h] at room <;> dsimp only at room <;> omega

def perform (b : Buffers F) (T : Stored.Packed F s Z) (tail : Bool) (i : ℕ) :
    UnitIteration.Result F r n :=
  if tail then terminal A R hq b T else
    let z := blocking A R hq b T i
    (z.1,false,z.2)

theorem perform_spec (size : Sized n r b) (T : Stored.Packed F s Z) (tail : Bool) (i : ℕ)
    (room : (UnitIteration.phase R hq T tail i).2.2 ≤ b.2.size) :
    let z := perform A R hq b T tail i
    let y := UnitIteration.phase R hq T tail i
    z.1 = y.1 ∧ z.2.1 = y.2.1 ∧ z.2.2 ≤ y.2.2 := by
  cases tail with
  | true => exact terminal_spec A R hq size T room
  | false =>
    obtain ⟨out,cost⟩ := blocking_spec A R hq size T i room
    exact ⟨out,rfl,cost⟩

def packedRun (b : Buffers F) (x : (Bool × ℕ) × Encoded F) :
    (Encoded F × Bool) × ℕ :=
  let u := UnitSecond.decode r n x.2
  let z := perform A R hq b u.1.table x.1.1 x.1.2
  let out := UnitSecond.emit z.1.table
  ((out.1,z.2.1),u.2+z.2.2+out.2+12)

theorem packedRun_spec (size : Sized n r b) (x : (Bool × ℕ) × Encoded F)
    (room : (UnitIteration.run R hq r n x).2 ≤ b.2.size) :
    let z := packedRun A R hq b x
    let y := UnitIteration.run R hq r n x
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  dsimp only [packedRun,UnitIteration.run] at room ⊢
  obtain ⟨out,flag,cost⟩ := perform_spec A R hq size (UnitSecond.decode r n x.2).1.table
    x.1.1 x.1.2 (by omega)
  rw [out,flag]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left cost _) _) 12⟩

end UMP.UnitCost.ProbeCell
