import UMP.UnitFirstCells

/-! # Explicit arrays for the length-three starting bank

The upper array is sparse in pair IDs. A rejected label has an empty
row, so even for n much larger than r this step makes only O(n r)
scalar accesses. The lower array is sparse in singleton IDs.
-/
namespace UMP.UnitFirst
open UnitCost Dictionary Dictionary.Three Dictionary.Three.Batch Finset Augment
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}
    {s : Selection n} {Z : Finset (Fin r)}

abbrev Tables (F : Type) := Array (Row F) × Array (Array F)

private def held : Code F (Prepared F × ℕ) Bool :=
  .pipe (.both (.both (.pipe .fst (.pipe .fst .fst)) .snd) (.bit false)) .read
private def live : Code F (Prepared F × ℕ) Bool :=
  .pipe (.both (.both (.pipe .fst (.pipe .fst (.pipe .snd .fst))) .snd) (.bit false)) .read

private def top : Code F (Prepared F × ℕ) (Row F) :=
  .branch held (.tab .pairs upperCell) (.tab .zero (.both (.scalar 0) (.scalar 0)))
private def bottom : Code F (Prepared F × ℕ) (Array F) :=
  .branch live (.tab .pairs lowerCell) (.tab .zero (.scalar 0))

def topRow (T : Stored.Packed F s Z) (i : Fin n) : Row F :=
  if h : i ∈ s then Array.ofFn fun j =>
    (upperValue T ⟨i,h⟩ j false,upperValue T ⟨i,h⟩ j true) else #[]

def bottomRow (T : Stored.Packed F s Z) (x : Fin r) : Array F :=
  if h : x ∈ Z then Array.ofFn (lowerValue T ⟨x,h⟩) else #[]

private theorem top_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z) (i : Fin n) :
    let z := top.run A (prepared T,i.val)
    z.1 = topRow T i ∧ z.2 ≤ 16 + if i ∈ s then n*304 else 0 := by
  have g : held.run A (prepared T,i.val) = (decide (i ∈ s),12) := by
    simp [held,Code.run,prepared,encode]
  dsimp only [top]
  rw [Code.run,g]
  by_cases h : i ∈ s
  · obtain ⟨e,c⟩ := tab_bound A (prepared T,i.val) .pairs upperCell (m := n) rfl
      (fun j => (upperValue T ⟨i,h⟩ j false,upperValue T ⟨i,h⟩ j true))
      (fun _ => 301) (upperCell_spec A T ⟨i,h⟩)
    simp at c
    simp only [topRow,dite_eq_left h,decide_eq_true h,ite_true,e,ite_eq_left h,true_and]
    omega
  · simp [topRow,h,Code.run,build]

private theorem bottom_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z) (x : Fin r) :
    let z := bottom.run A (prepared T,x.val)
    z.1 = bottomRow T x ∧ z.2 ≤ 18+n*113 := by
  have g : live.run A (prepared T,x.val) = (decide (x ∈ Z),14) := by
    simp [live,Code.run,prepared,encode]
  dsimp only [bottom]
  rw [Code.run,g]
  by_cases h : x ∈ Z
  · obtain ⟨e,c⟩ := tab_bound A (prepared T,x.val) .pairs lowerCell (m := n) rfl
      (lowerValue T ⟨x,h⟩) (fun _ => 110) (lowerCell_spec A T ⟨x,h⟩)
    simp at c
    simp only [bottomRow,dite_eq_left h,decide_eq_true h,ite_true,e,true_and]
    omega
  · simp [bottomRow,h,Code.run,build]

def tabulate : Code F (Encoded F) (Tables F) :=
  .pipe (.both .arg choices) (.both (.tab .pairs top) (.tab .rows bottom))

def rowsOf (T : Stored.Packed F s Z) : Tables F :=
  (Array.ofFn (topRow T),Array.ofFn (bottomRow T))

theorem tabulate_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z)
    (h : Completed A s Z) (ad : Admissible A) :
    let z := tabulate.run A (encode s Z T)
    z.1 = rowsOf T ∧ z.2 ≤ 1000*(n*r) := by
  obtain ⟨q,hq⟩ := choices_spec A T
  obtain ⟨u,hu⟩ := tab_bound A (prepared T) .pairs top (m := n) rfl
    (topRow T) (fun i => 16 + if i ∈ s then n*304 else 0) (top_spec A T)
  obtain ⟨v,hv⟩ := tab_bound A (prepared T) .rows bottom (m := r) rfl
    (bottomRow T) (fun _ => 18+n*113) (bottom_spec A T)
  have high : (∑ i : Fin n, (16+(if i ∈ s then n*304 else 0)+3)) =
      n*16+s.card*(n*304)+n*3 := by
    rw [sum_add_distrib,sum_add_distrib,← Finset.sum_filter]
    simp
  rw [high] at hu
  simp at hv
  have hr := ad.1
  have hn : 0 < n := by
    have : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
    omega
  have small : s.card ≤ r := by have := h.2; omega
  dsimp only [tabulate]
  rw [Code.run,Code.run,Code.run,Code.run,q]
  change ((Code.run A (.tab .pairs top) (prepared T)).1,
    (Code.run A (.tab .rows bottom) (prepared T)).1) = _ ∧
      1+(Code.run A choices (encode s Z T)).2+1+
        ((Code.run A (.tab .pairs top) (prepared T)).2+
        (Code.run A (.tab .rows bottom) (prepared T)).2+1)+1 ≤ _
  refine ⟨Prod.ext u v,?_⟩
  nlinarith [Nat.le_mul_of_pos_left r hn,Nat.le_mul_of_pos_right n hr]

/-- A mathematical view: all accesses below are by ID, and the mask of
available singleton rows is initially true on its domain. -/
def asBank (s : Selection n) (Z : Finset (Fin r)) (p : Tables F) : Bank s Z F :=
  (fun i j =>
    let w := (p.1[i.1.val.val]?.getD #[])[j.val.val]?.getD (0,0)
    if i.2 then w.2 else w.1,
   fun j x => (p.2[x.val.val]?.getD #[])[j.val.val]?.getD 0,
   fun _ => true)

theorem asBank_rowsOf (T : Stored.Packed F s Z) :
    asBank s Z (rowsOf T) = startBank (Stored.unpack T) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i j
    rcases i with ⟨i,b⟩
    cases b <;> simp [asBank,rowsOf,topRow,upperValue,startBank]
  · funext j x
    simp [asBank,rowsOf,bottomRow,lowerValue,startBank]

end UMP.UnitFirst
