import UMP.UnitCellStage

/-!
# Forward and reverse numerical kernels, including all table accesses

The list of three destinations per lane item comes from Cells.targets.
The factor on its ten scalar operations covers fetching and decoding
both endpoint numbers and passing the list, including at the last test.
Everything else is evaluated by the read / evaluate / issue programs.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Cells

abbrev Output (F : Type) := (ℕ × Buffers F) × ℕ

def applyEdits (e : Encoded F) (buf : Buffers F) (i : ℕ) (a : Condition)
    (d : Step2 (Site n r N)) (k : Site n r N) (back : Bool) (xs : List (Site n r N)) :
    Output F :=
  let ps := targets d k (d.tip :: xs)
  let v := collect A e buf i a d back ps.1
  let z := Sparse.issue A .field address v.1 i buf
  (z.1,24*ps.2+v.2+z.2+12)

/-- A represented table remains represented after all the stores. The
result also carries forward the access budget and the available space. -/
structure Next (before : Grid (Site n r N) F) (buf : Buffers F)
    (t : Grid (Site n r N) F × ℕ) (z : Output F) : Prop where
  image : Image t.1 z.1.2
  count : z.1.1 = t.1.cells.size
  base : t.1.base = before.base
  space : z.1.2.2.size = buf.2.size
  used : t.1.cells.size ≤ before.cells.size + t.2
  fee : z.2 ≤ 80*t.2

variable {g : Grid (Site n r N) F} {b : Buffers F} {a : Condition}
    {T : Stored.Packed F s Z} {d : Step2 (Site n r N)}

theorem kernel (rep : Image g b) (init : g.base = origin T N) (valid : Flags a d.inside)
    (k : Site n r N) (back : Bool) (xs : List (Site n r N))
    (room : g.cells.size + (g.kernel d k back xs).2 ≤ b.2.size) :
    Next g b (g.kernel d k back xs)
      (applyEdits A (encode s Z T) b g.cells.size a d k back xs) := by
  let ps := targets d k (d.tip :: xs)
  let v := stage g.view d back ps.1
  obtain ⟨eq,le⟩ := collected A rep init valid back ps.1
  have pay : (g.cells.batch v.1).2 = 6*v.1.length + 1 :=
    (Scratch.batch_get _ (Function.uncurry g.base) _).2
  change g.cells.size + (ps.2+v.2+(g.cells.batch v.1).2) ≤ b.2.size at room
  have space : g.cells.size+v.1.length ≤ b.2.size := by omega
  obtain ⟨i,ok,fee⟩ := image_written A rep v.1 space
  have extra := (issue_space A b g.cells.size v.1).2
  have pos : 1 ≤ ps.2 := by simp [ps,targets]
  dsimp only [applyEdits,Grid.kernel]
  change (collect A _ _ _ _ _ _ _).1 = v.1 at eq
  change (collect A _ _ _ _ _ _ _).2 ≤ 80*v.2 at le
  unfold ps at eq
  rw [eq]
  refine ⟨ok,i,rfl,extra,?_,?_⟩
  · change (g.cells.batch v.1).1.size ≤ g.cells.size + (ps.2+v.2+(g.cells.batch v.1).2)
    rw [size_batch]
    omega
  · change 24*ps.2 + (collect A (encode s Z T) b g.cells.size a d back ps.1).2 +
      (Sparse.issue A .field address v.1 g.cells.size b).2 + 12 ≤
        80*(ps.2+v.2+(g.cells.batch v.1).2)
    omega

end UMP.UnitCost.ProbeCell
