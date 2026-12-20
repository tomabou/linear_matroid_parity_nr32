import UMP.UnitTransferPool

/-! # Expansion of a support uses one scalar minor per emitted spoke -/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Chain.Probe UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

def spokes (x y : C) (i j : R) : List R → List (Edge C R) × ℕ
  | [] => ([],2)
  | k::l =>
    let z := minorTest A (M k) (M i) x y
    let b := spokes x y i j l
    (⟨x,y,k,if z.1 then i else j⟩::b.1,z.2+14+b.2)

theorem spokes_spec (x y : C) (i j : R) (l : List R) :
    (spokes A M x y i j l).1 = l.map (spoke M x y i j) ∧
    (spokes A M x y i j l).2 ≤ 2+9637*l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons k l ih =>
    simp only [spokes,test_eq,List.map_cons,spoke,decide_eq_true_eq,ih.1,List.length_cons]
    exact ⟨trivial,by omega⟩

def follow (x y : C) (i j : R) (mark : C → Bool) (v : C) :=
  if mark v then ([],30) else
    let z := spokes A M x y i j (D v)
    (z.1,z.2+50)

theorem follow_spec (x y : C) (i j : R) (mark : C → Bool) (v : C) :
    (follow A M D x y i j mark v).1 = connect M D x y i j mark v ∧
    (follow A M D x y i j mark v).2 ≤ 52+9637*(connect M D x y i j mark v).length := by
  obtain ⟨e,c⟩ := spokes_spec A M x y i j (D v)
  simp only [follow,connect]
  split
  · exact ⟨rfl,by simp⟩
  · simp only [e,List.length_map]; exact ⟨trivial,by omega⟩

end UMP.UnitCost.Transfer
