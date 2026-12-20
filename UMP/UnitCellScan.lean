import UMP.UnitCellKernel
import UMP.UnitCellGuards

/-! # A lane scan on the concrete image, counting failed tests as well -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open Cells
variable {g : Grid (Site n r N) F} {b : Buffers F} {a : Condition}
    {T : Stored.Packed F s Z} {mask : Site n r N → Bool} {d : Step2 (Site n r N)}
    (rep : Image g b) (init : g.base = origin T N)

include rep init

def adjacent (e : Encoded F) (buf : Buffers F) (i : ℕ) (x y : Site n r N) :=
  let u := probe A e buf i x y
  let v := probe A e buf i y x
  let h := Code.isZero.run A u.1
  let k := Code.isZero.run A v.1
  (!h.1 || !k.1,u.2+v.2+h.2+k.2+12)

theorem adjacent_spec (x y : Site n r N) :
    let z := adjacent A (encode s Z T) b g.cells.size x y
    z.1 = edge g.view x y ∧ z.2 ≤ 170 := by
  obtain ⟨eq,le⟩ := probe_spec A rep init x y
  obtain ⟨v,w⟩ := probe_spec A rep init y x
  simp only [adjacent,Code.run,eq,v]
  refine ⟨Bool.eq_iff_iff.mpr ?_,by omega⟩
  simp [edge]

def accept (e : Encoded F) (buf : Buffers F) (i : ℕ) (a : Condition)
    (d : Step2 (Site n r N)) (x : Site n r N) :=
  let test := inside A (wallID x) a
  let seen := adjacent A e buf i d.g x
  (!test.1 && seen.1, test.2+seen.2+6)

theorem accept_spec (valid : Flags a d.inside) (x : Site n r N) :
    let z := accept A (encode s Z T) b g.cells.size a d x
    let v := accepts g.view d x
    z.1 = v.1 ∧ z.2 ≤ 80*v.2 := by
  obtain ⟨e,le⟩ := inside_spec A a (wallID x)
  obtain ⟨f,w⟩ := adjacent_spec A rep init d.g x
  rw [valid] at e
  simp only [accept,e,f,accepts,edge]
  exact ⟨trivial,by omega⟩

def filterLane (e : Encoded F) (buf : Buffers F) (i : ℕ) (a : Condition)
    (d : Step2 (Site n r N)) : List (Site n r N) → List (Site n r N) × ℕ
  | [] => ([],1)
  | x::xs =>
    let t := accept A e buf i a d x
    let z := filterLane e buf i a d xs
    if t.1 then (x::z.1,z.2+t.2+18) else (z.1,z.2+t.2+12)

theorem filtered (valid : Flags a d.inside) (lane : List (Site n r N)) :
    let z := filterLane A (encode s Z T) b g.cells.size a d lane
    let v := scan g.view d lane
    z.1 = v.1 ∧ z.2 ≤ 80*v.2 := by
  induction lane with
  | nil => exact ⟨rfl,by simp [filterLane,scan]⟩
  | cons x xs ih =>
    obtain ⟨e,le⟩ := ih
    obtain ⟨f,w⟩ := accept_spec A rep init valid x
    simp only [filterLane,scan,e,f]
    split <;> exact ⟨rfl,by dsimp only; omega⟩

def advance (e : Encoded F) (buf : Buffers F) (i : ℕ) (a : Condition)
    (d : Step2 (Site n r N)) (k : Site n r N) (lane : List (Site n r N)) :=
  let l := filterLane A e buf i a d lane
  let z := applyEdits A e buf i a d k false l.1
  (z.1,l.2+z.2)

theorem advanced (valid : Flags a d.inside) (k : Site n r N) (lane : List (Site n r N))
    (room : g.cells.size + (g.forward d k lane).2 ≤ b.2.size) :
    Next g b (g.forward d k lane)
      (advance A (encode s Z T) b g.cells.size a d k lane) := by
  obtain ⟨eq,le⟩ := filtered A rep init valid lane
  dsimp only [Grid.forward] at room
  have z := kernel A rep init valid k false (scan g.view d lane).1 (by omega)
  dsimp only [advance,Grid.forward]
  rw [eq]
  refine ⟨z.image,z.count,z.base,z.space,?_,?_⟩
  · have := z.used; dsimp only; omega
  · have := z.fee; dsimp only; omega

end UMP.UnitCost.ProbeCell
