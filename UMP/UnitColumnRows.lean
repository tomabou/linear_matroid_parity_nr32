import UMP.UnitColumnPack
import UMP.WallBandsStep

/-! # Filtering stored rows once, including explicit zeros -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)


open Finset
variable {col : Fin v → UnitColumn F} {a : Vector (Column F) v}

def coeff (h : ℕ) (a : Vector (Column F) v) (i : Fin v) (j : ℕ) :=
  let r := get A h a[i.val] j
  (r.1.getD 0,r.2+5)

def lines (h : ℕ) (a : Vector (Column F) v) (i : Fin v) : List ℕ → List ℕ × ℕ
  | [] => ([],2)
  | j::l =>
    let x := coeff A h a i j
    let t := Code.isZero.run A x.1
    let w := lines h a i l
    (if t.1 then w.1 else j::w.1,x.2+t.2+8+w.2)

def rows (h : ℕ) (a : Vector (Column F) v) :=
  collect fun i : Fin v => lines A h a i a[i.val].keys

def valAt (col : Fin v → UnitColumn F) (i : Fin v) (j : ℕ) := (col i)[j]?.getD 0

def nonzero (col : Fin v → UnitColumn F) (i : Fin v) (j : ℕ) :=
  decide (valAt col i j ≠ 0)

theorem coeff_eq (p : Ready h col a) (i : Fin v) (j : ℕ) :
    (coeff A h a i j).1 = valAt col i j ∧ (coeff A h a i j).2 ≤ 29 := by
  obtain ⟨e,w⟩ := get_eq A (p.atIdx i) j
  simp only [coeff,e]
  exact ⟨rfl,by omega⟩

theorem lines_eq (p : Ready h col a) (i : Fin v) (l : List ℕ) :
    (lines A h a i l).1 = l.filter (nonzero col i) ∧
      (lines A h a i l).2 ≤ 2+38*l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons j l ih =>
    obtain ⟨eq,c⟩ := coeff_eq A p i j
    constructor
    · by_cases zero : valAt col i j = 0 <;>
        simp [lines,Code.run,eq,ih.1,nonzero,zero]
    · simp only [lines,Code.run,List.length_cons]
      omega

theorem rows_eq (p : Ready h col a) :
    (rows A h a).1.get = (fun i => (col i).keys.filter (nonzero col i)) ∧
      (rows A h a).2 ≤ 40*(1+v+Bands.weight col) := by
  let f := fun i : Fin v => lines A h a i a[i.val].keys
  constructor
  · funext i
    change (collect f).1[i.val] = _
    rw [at_col]
    exact (lines_eq A p i _).1.trans (congrArg (List.filter _) (p.atIdx i).keys)
  have b (i : Fin v) : (f i).2 ≤ 2+38*(col i).keys.length :=
    (lines_eq A p i _).2.trans (by rw [(p.atIdx i).keys])
  have c := sum_le_sum (s := univ) fun i _ => b i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at c
  change (collect f).2 ≤ _
  rw [expense,Bands.weight]
  omega

end UMP.UnitCost.Columns
