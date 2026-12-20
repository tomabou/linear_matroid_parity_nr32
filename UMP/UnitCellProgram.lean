import UMP.UnitCellCore

/-! # Scalar input copy and the full execution using the supplied scratch -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

variable {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F}

@[macro_inline] def asInput (r m : ℕ) (xs : Array (Array (F × F))) :
    PairMatrix F r m :=
  Matrix.of fun i p =>
    let col := xs[p.1.val]?.getD #[]
    let pair := col[i.val]?.getD (0,0)
    if p.2 then pair.2 else pair.1

theorem copy_view (m : ℕ) (ix : Array ℕ) :
    asInput r m (Reindex.copy.run A (m,ix)).1 = indexed A m ix := by
  rw [Reindex.copy_run]
  ext i p
  rcases p with ⟨j,w⟩
  rw [Reindex.indexed_cell]
  cases w <;> simp [asInput,gatherPairs,Vector.ofFn,fetchPair]

variable {m : ℕ} (L : UnitAlphabet.Letters F m)

def run (b : Buffers F) :=
  let z := (Split.directory L).run A ()
  let t := Reindex.copy.run A (z.1.1,z.1.2.1)
  let y := core (asInput r z.1.1 t.1) R hq b
  let o := Split.spread.run A (z.1.2.2,y.1)
  (o.1,z.2+t.2+y.2+o.2+26)

theorem run_le (size : Sized n r b) :
    Cheaper b.2.size (run A R hq L b) ((Complete.program L R hq).run A ()) := by
  rw [Complete.program,Split.wrap_eval]
  intro h
  dsimp only [run] at h ⊢
  rw [copy_view,Reindex.copy_run]
  have len : ((Split.directory L).run A ()).1.1 ≤ n := (Split.compression A L).count_le
  obtain ⟨out,cost⟩ := core_le (indexed A _ ((Split.directory L).run A ()).1.2.1) R hq
    (size.mono len) (by omega)
  rw [out]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left cost _) _) _⟩

end UMP.UnitCost.ProbeCell
