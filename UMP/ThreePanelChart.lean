import UMP.ThreePanelGrid
import UMP.HIReverseInput

/-!
# A cut-free alternating chart for the two physical rectangles

Grade the original vertices and read the frozen dictionary once.
The signs distinguish the low-to-high orientations in the two panels.
-/
namespace UMP.Dictionary.Three.Batch
open Augment Matrix Sum Finset HI.Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {s t : Selection n}
    {Z W : Finset (Fin r)} {A : PairMatrix F r n}

noncomputable section
variable (h : Completed A s Z)

def raw (i j : Origin n r) := tight h (embed n r 0 i) (embed n r 0 j)
def chartMatrix : Matrix (Origin n r) (Origin n r) F :=
  Matrix.of fun i j => raw h i j - raw h j i

theorem flip (i j : Origin n r) : chartMatrix h i j = -chartMatrix h j i := by
  simp [chartMatrix]

theorem grade_raw (i j : Origin n r) (ne : raw h i j ≠ 0) :
    grade s (pick h) i + grade s (pick h) j = 3 := by
  have level (x : Origin n r) : (chart s (r := r) (pick h)).level (embed n r 0 x) =
      (grade s (pick h) x : ℤ) := by
    rcases x with ⟨x,b⟩|x
    · by_cases hx : x ∈ s <;> by_cases e : b = (pick h x).1 <;> simp [grade,chart,embed,hx,e]
    · rfl
  unfold raw tight Frozen.Chart.keepTight at ne
  split at ne
  · rename_i e
    rw [Frozen.Chart.slack,level,level] at e
    simp [Frozen.Chart.deadline,chart] at e
    omega
  · contradiction

theorem grade_chart (i j : Origin n r) (ne : chartMatrix h i j ≠ 0) :
    grade s (pick h) i + grade s (pick h) j = 3 := by
  by_cases e : raw h i j = 0
  · rw [Nat.add_comm]
    apply grade_raw
    intro b
    exact ne (by simp [chartMatrix,e,b])
  · exact grade_raw h _ _ e

theorem col_old (x : Origin n r) (i : Index s Z) : raw h x (source i) = 0 := by
  unfold raw tight Frozen.Chart.keepTight
  split
  · rcases i with ⟨⟨i,hi⟩,a⟩|i <;> simp [source,embed,table, *]
  · rfl

theorem row_fresh (x : Origin n r) (j : Fin n) (hj : j ∉ s) (a : Bool) :
    raw h (inl (j,a)) x = 0 := by
  unfold raw tight Frozen.Chart.keepTight
  split
  · rcases x with ⟨i,b⟩|z <;> simp [embed,table,ordinary,hj]
  · rfl

def rect (t : Selection n) (W : Finset (Fin r)) :
    Matrix ↥(removed s t Z W) (Fresh s t) F :=
  Matrix.of fun i j => raw h (source i.val) (inl (name j))


theorem initial_reads : reads s Z (pick h) (chartMatrix h) (startBank (fundamental h)) := by
  refine ⟨⟨trivial,?_⟩,?_⟩
  · intro z j
    have hj := (mem_sdiff.mp j.property).2
    simp [startBank,choice_eq,chartMatrix,raw,tight,Frozen.Chart.keepTight,Frozen.Chart.slack,
      Frozen.Chart.deadline,chart,hj,table,ordinary,z.property,highAt,rootAt,embed]
  · intro j i
    have hj := (mem_sdiff.mp j.property).2
    simp [startBank,choice_eq,chartMatrix,raw,tight,Frozen.Chart.keepTight,Frozen.Chart.slack,
      Frozen.Chart.deadline,chart,hj,table,ordinary,i.1.property,centerAt,freshAt,embed]

end
end UMP.Dictionary.Three.Batch
