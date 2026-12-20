import UMP.UnitCellCalc

/-!
# Staging all destination triples before the first store

The call is made on the actual list of destinations in its given
order. Both indices and the field element are stored at each position.
No staged value is visible to a later expression in the same batch.
-/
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

def collect (e : Encoded F) (buf : Buffers F) (i : ℕ) (flags : Condition)
    (w : Step2 (Site n r N)) (back : Bool) : List (Key n r N) → List (Key n r N × F) × ℕ
  | [] => ([],1)
  | (x,y)::ps =>
    let f := if back then removeAt w x y else insertAt w x y
    let v := calcAt A e buf i flags f
    let z := collect e buf i flags w back ps
    (((x,y),v.1)::z.1,z.2+v.2+40)

theorem collected (valid : Flags a d.inside) (back : Bool) (l : List (Key n r N)) :
    let v := collect A (encode s Z T) b g.cells.size a d back l
    let z := stage g.view d back l
    v.1 = z.1 ∧ v.2 ≤ 80*z.2 := by
  induction l with
  | nil => exact ⟨rfl,by simp [collect,stage]⟩
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨eq,le⟩ := ih
    obtain ⟨e,cost⟩ := calc_spec A rep init valid
      (if back then removeAt d x y else insertAt d x y)
    simp only [collect,stage,eq,e]
    exact ⟨trivial,by omega⟩

omit rep init [Field F] [DecidableEq F] in
theorem size_batch (u : Scratch X F) [DecidableEq X] (l : List (X × F)) :
    (u.batch l).1.size = u.size + l.length := by
  induction l generalizing u with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    simp only [Scratch.batch,ih,Scratch.write,List.length_cons]
    omega

omit init in
theorem image_written (l : List (Key n r N × F))
    (space : g.cells.size+l.length ≤ b.2.size) :
    let z := issue A .field address l g.cells.size b
    let v := g.cells.batch l
    z.1.1 = v.1.size ∧ Image {g with cells := v.1} z.1.2 ∧ z.2 ≤ 80*v.2 := by
  obtain ⟨u,h,sz,eq⟩ := rep.represented
  obtain ⟨i,ok,cost⟩ := issued A .field h address_inj l (by rw [sz]; exact space)
  have same : (u.batch l).2 = (g.cells.batch l).2 := by
    rw [(Scratch.batch_get _ (Function.uncurry g.base) _).2,
      (Scratch.batch_get _ (Function.uncurry g.base) _).2]
  rw [sz] at i ok cost
  rw [same] at cost
  have next : (u.batch l).1.size = (g.cells.batch l).1.size := by
    rw [size_batch,size_batch,sz]
  refine ⟨i.trans next,⟨(u.batch l).1,ok,next,?_⟩,cost⟩
  dsimp only
  rw [(Scratch.batch_get _ (Function.uncurry g.base) _).1,
    (Scratch.batch_get _ (Function.uncurry g.base) _).1,eq]

omit rep init in
theorem issue_space (buf : Buffers F) (i : ℕ) (l : List (Key n r N × F)) :
    let z := issue A .field address l i buf
    z.1.2.1.size = buf.1.size ∧ z.1.2.2.size = buf.2.size := by
  induction l generalizing buf i with
  | nil => exact ⟨rfl,rfl⟩
  | cons p l ih =>
    obtain ⟨k,x⟩ := p
    simp only [Sparse.issue,(put_run A .field buf (address k) i i x).1]
    simpa only [Sparse.put,Array.size_setIfInBounds] using ih (Sparse.put buf (address k) i x) (i+1)

end UMP.UnitCost.ProbeCell
