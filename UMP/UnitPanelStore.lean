import UMP.UnitPanelRays

/-! # One pass to compute and filter the numerical entries -/
namespace UMP.UnitCost.Panel
open UnitSearch UnitWall Sparse HI.PhaseLink Shell.Chain Shell.Chain.Probe DirectIndex
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {r n N m : ℕ} (A : PairMatrix F r n)
    (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)

def collect : List (Arc n r N) → List (UnitWall.Cell n r N F) × ℕ
  | [] => ([],2)
  | e::es =>
    let z := oriented A B D p e
    let t := Code.isZero.run A z.1
    let a := collect es
    if t.1 then (a.1,z.2+t.2+15+a.2)
    else ((ends e,z.1)::a.1,z.2+t.2+100+a.2)

theorem collect_spec (es : List (Arc n r N)) :
    let l := samples B D p es
    (collect A B D p es).1 = l ∧
    (collect A B D p es).2 ≤ 2+3665*es.length ∧ l.length ≤ es.length := by
  dsimp only
  induction es with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons e es ih =>
    obtain ⟨a,c⟩ := oriented_spec A B D p e
    simp only [collect,samples,Code.run,a,ih.1,decide_eq_true_eq,List.length_cons]
    split
    · exact ⟨rfl,by dsimp only; omega,Nat.le_succ_of_le ih.2.2⟩
    · exact ⟨rfl,by dsimp only; omega,Nat.succ_le_succ ih.2.2⟩

end UMP.UnitCost.Panel
