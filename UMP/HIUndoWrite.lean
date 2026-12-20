import UMP.HIPivotWrite

/-! # Reverse elimination with three scalar writes per scanned name

The values are formed before commit. A repeated entrance writes the
same value and is counted again. The tip is included even when the
supplied scan list omits it. -/

namespace UMP.HI.Reverse.Heads

variable {V F : Type} [DecidableEq V] [Field F]

def undoStep (A : V → V → F) (d : Step2 V) (b : V) (xs : List V) :
    (V → V → F) × ℕ :=
  let edits := (d.lines b xs).map fun p => (p,d.pivot.eliminate A p.1 p.2)
  (Step2.commit A edits,edits.length)

omit [DecidableEq V] in
theorem undoStep_support (A : V → V → F) (d : Step2 V) (b : V) (xs : List V)
    (small : ∀ y, Adj A d.tip y → y = d.bud ∨ y = d.g ∨ y = b)
    (large : ∀ x, (if d.tipRow then A x d.bud else A d.bud x) ≠ 0 →
      x = d.tip ∨ x ∈ xs) (x y : V) (ne : d.pivot.eliminate A x y ≠ A x y) :
    (x,y) ∈ d.lines b xs := by
  have col : A x d.pivot.col ≠ 0 := fun z => ne (by simp [Frozen.Pivot.eliminate,z])
  have row : A d.pivot.row y ≠ 0 := fun z => ne (by simp [Frozen.Pivot.eliminate,z])
  apply List.mem_flatMap.mpr
  cases h : d.tipRow with
  | false =>
    have atTip : A x d.tip ≠ 0 := by simpa [Step2.pivot,h] using col
    refine ⟨y,List.mem_cons.mpr (large y ?_),?_⟩
    · simpa [Step2.pivot,h] using row
    · simpa [h] using small x (.inr atTip)
  | true =>
    have atTip : A d.tip y ≠ 0 := by simpa [Step2.pivot,h] using row
    refine ⟨x,List.mem_cons.mpr (large x ?_),?_⟩
    · simpa [Step2.pivot,h] using col
    · simpa [h] using small y (.inl atTip)

theorem undoStep_spec (A : V → V → F) (d : Step2 V) (b : V) (xs : List V)
    (small : ∀ y, Adj A d.tip y → y = d.bud ∨ y = d.g ∨ y = b)
    (large : ∀ x, (if d.tipRow then A x d.bud else A d.bud x) ≠ 0 →
      x = d.tip ∨ x ∈ xs) :
    undoStep A d b xs = (d.pivot.eliminate A,3*(xs.length+1)) := by
  apply Prod.ext
  · funext x y
    refine (Step2.write_list (Function.uncurry A) (Function.uncurry (d.pivot.eliminate A))
      (d.lines b xs) (x,y)).trans ?_
    split
    · rfl
    · next h =>
      exact (Classical.byContradiction fun ne =>
        h (undoStep_support A d b xs small large x y ne)).symm
  · simp only [undoStep,List.length_map,Step2.lines_length]

end UMP.HI.Reverse.Heads
