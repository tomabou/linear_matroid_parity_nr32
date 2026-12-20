import UMP.UnitCellJournal

/-! # Reusing one arbitrary workspace at a phase boundary -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

def Sized (n r : ℕ) (b : Buffers F) :=
  width n r (2*n+r) * width n r (2*n+r) ≤ b.1.size

omit [Field F] [DecidableEq F] in
theorem Sized.mono {m : ℕ} {b : Buffers F} (h : Sized n r b) (le : m ≤ n) :
    Sized m r b := by
  have w : width m r (2*m+r) ≤ width n r (2*n+r) := by unfold width; omega
  exact (Nat.mul_le_mul w w).trans h

def search (T : Stored.Packed F s Z) (k : ℕ) (b : Buffers F) :=
  let e := UnitSecond.emit T
  let z := scanFrom A (2*n+r) k e.1 b
  ((e.1,z.1),z.2+e.2)

theorem search_spec {b : Buffers F} (a : Sized n r b)
    (T : Stored.Packed F s Z) (k : ℕ) (room : (launch T k).2 ≤ b.2.size) :
    let z := search A T k b
    let y := launch T k
    z.1.1 = encode s Z T ∧ Match (At T) z.1.2 y.1 ∧ z.2 ≤ y.2 ∧
      b.2.size ≤ free z.1.2.state + y.2 := by
  dsimp only [search]
  rw [(UnitSecond.emit_spec T).1]
  exact ⟨rfl,run_spec A k T b a room⟩

section
variable {Y : Type} {P : X → Y → Prop} {u : HI.Result X V} {y : Y}

theorem Match.done_eq (h : Match P u (.done y)) : ∃ x, u = .done x := by
  cases h; exact ⟨_,rfl⟩

theorem Match.hit_eq {i : ℕ} {a b : V} (h : Match P u (.hit y i a b)) :
    ∃ x, u = .hit x i a b ∧ P x y := by
  cases h with
  | hit p => exact ⟨_,rfl,p⟩

end

end UMP.UnitCost.ProbeCell
