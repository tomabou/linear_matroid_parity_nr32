import UMP.UnitCellExpr

/-! # Pointwise agreement and the scalar cost bound for every cell expression -/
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

theorem calc_spec (valid : Flags a mask) (f : Expr (Site n r N)) :
    let z := calcAt A (encode s Z T) b g.cells.size a f
    let u := f.run g.view mask
    z.1 = u.1 ∧ z.2 ≤ 80*u.2 := by
  induction f with
  | read x y =>
    obtain ⟨eq,le⟩ := probe_spec A rep init x y
    simp only [calcAt,Expr.run,eq]
    exact ⟨trivial,by omega⟩
  | inv f ih =>
    obtain ⟨eq,le⟩ := ih
    obtain ⟨v,w⟩ := invert_spec A (f.run g.view mask).1
    simp only [calcAt,Expr.run,eq,v]
    exact ⟨trivial,by omega⟩
  | neg f ih =>
    obtain ⟨eq,le⟩ := ih
    simp only [calcAt,Expr.run,eq,Code.run,zero_sub]
    exact ⟨trivial,by omega⟩
  | mul f t ih it =>
    obtain ⟨eq,le⟩ := ih
    obtain ⟨v,w⟩ := it
    simp only [calcAt,Expr.run,eq,v,Code.run]
    exact ⟨trivial,by omega⟩
  | sub f t ih it =>
    obtain ⟨eq,le⟩ := ih
    obtain ⟨v,w⟩ := it
    simp only [calcAt,Expr.run,eq,v,Code.run]
    exact ⟨trivial,by omega⟩
  | masked x u f ih =>
    obtain ⟨eq,le⟩ := ih
    obtain ⟨flagEq,cost⟩ := flag_spec A valid x u
    by_cases h : mask x = u <;>
      simp only [calcAt,Expr.run,flagEq,h,decide_true,decide_false,Bool.false_eq_true,
        ite_true,ite_false,eq] <;> exact ⟨trivial,by omega⟩
  | branch x y f t ih it =>
    obtain ⟨eq,le⟩ := ih
    obtain ⟨v,w⟩ := it
    by_cases h : x = y <;>
      simp only [calcAt,Expr.run,same_spec,h,decide_true,decide_false,Bool.false_eq_true,
        ite_true,ite_false,eq,v] <;> exact ⟨trivial,by omega⟩

end UMP.UnitCost.ProbeCell
