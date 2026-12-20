import UMP.UnitTransferScan

/-! # Scanning the columns listed for a single inactive row -/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

variable (pos : C → Fin w) (t : Vector (List (Ticket C R)) w) (u : C → F)

def readRow : List C → Reply C R × ℕ
  | [] => ((0,none),2)
  | x::l =>
    let z := walk A M u (t.get (pos x))
    match z.1.2 with
    | some a => ((z.1.1,some a),z.2+50)
    | none =>
      let q := readRow l
      ((z.1.1+q.1.1,q.1.2),z.2+q.2+54)

theorem readRow_spec (h : Narrow t) (l : List C) :
    let z := query M (t.get ∘ pos) u l
    (readRow A M pos t u l).1 = z ∧
    (readRow A M pos t u l).2 ≤ 2+56*l.length+19300*z.1 := by
  dsimp only
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x l ih =>
    obtain ⟨e,c⟩ := walk_spec A M u (t.get (pos x)) (h (pos x))
    simp only [readRow,query,Function.comp_apply,e,ih.1,List.length_cons]
    cases (scan M u (t.get (pos x))).2 <;> exact ⟨rfl,by dsimp only; omega⟩

abbrev Batch (I C R : Type) := List (I × Reply C R)
variable (U : I → C → F) (S : I → List C)
def many : List I → Batch I C R × ℕ
  | [] => ([],2)
  | i::l =>
    let z := readRow A M pos t (U i) (S i)
    let q := many l
    ((i,z.1)::q.1,z.2+q.2+60)

def replies (l : List I) := l.map fun i => (i,query M (t.get ∘ pos) (U i) (S i))

theorem many_spec (h : Narrow t) (l : List I) :
    let q := replies M pos t U S l
    (many A M pos t U S l).1 = q ∧
    (many A M pos t U S l).2 ≤ 2+62*l.length+56*nnz l S+
      19300*(q.map (fun i => i.2.1)).sum := by
  dsimp only [replies,nnz]
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨e,c⟩ := readRow_spec A M pos t (U i) h (S i)
    simp only [many,List.length_cons,List.map_cons,List.sum_cons,e,ih.1]
    exact ⟨by first | rfl | trivial,by omega⟩

end UMP.UnitCost.Transfer
