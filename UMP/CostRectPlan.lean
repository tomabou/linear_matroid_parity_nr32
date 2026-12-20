import UMP.CostRectTiling

/-! # Integer-only plan construction for the rectangular operation

The integer square root is implemented here by successive square tests.
It is used only in the branch where the output side is shorter than
the square of the inner length. Its linear upper bound in this side
fits into one tile, even with no slack in the exponent.

The five products sizing the three padded dimensions and the array of
children are charged up front. When there are no columns we build empty
rows directly and charge for their loop and references.
-/

namespace UMP.Rect.Scalar.Tile
open Finset Real Virtual
variable {F : Type} [CommRing F] {q k a b c m : ℕ}

/-- The loop checks fuel, tests a square, increments the candidate and
decrements fuel. The two checks on the last pass are also charged. -/
def squareLoop (m : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, i => (i,1)
  | f+1, i =>
    if m ≤ i*i then (i,3)
    else
      let z := squareLoop m f (i+1)
      (z.1, z.2+5)

private theorem root_le (hm : 0 < m) (i : ℕ) : rootUp m ≤ i ↔ m ≤ i*i := by
  rw [rootUp, Nat.succ_le_iff, Nat.sqrt_lt', sq]
  omega

theorem squareLoop_spec (hm : 0 < m) (f i : ℕ)
    (hi : i ≤ rootUp m) (hf : rootUp m ≤ i+f) :
    (squareLoop m f i).1 = rootUp m ∧ (squareLoop m f i).2 ≤ 3+5*f := by
  induction f generalizing i with
  | zero => simp only [squareLoop]; omega
  | succ f ih =>
    rw [squareLoop]
    split
    · rename_i h
      have := (root_le hm i).mpr h
      dsimp only
      omega
    · rename_i h
      have := mt (root_le hm i).mp h
      obtain ⟨e,le⟩ := ih (i+1) (by omega) (by omega)
      exact ⟨e,by dsimp only; omega⟩

theorem square_start (hm : 0 < m) :
    (squareLoop m m 0).1 = rootUp m ∧ (squareLoop m m 0).2 ≤ 3+5*m :=
  squareLoop_spec hm m 0 (Nat.zero_le _) (by
    rw [zero_add,root_le hm]
    exact Nat.le_mul_of_pos_left m hm)

/-- One maximum, one multiplication, one comparison. Each call of
`blocks` uses an addition, a subtraction, and an integer division.
The shorter-side branch initializes the square loop at zero. -/
def prepare (c : ℕ) (ha : 0 < a) (hb : 0 < b) : Plan a c b × ℕ := by
  by_cases h : b^2 ≤ max a c
  · have h2 : 0 < b^2 := by positivity
    refine (⟨b^2,b,blocks a (b^2),blocks c (b^2),1,(blocks_le h2).mp le_rfl,
      (blocks_le h2).mp le_rfl,by simp,?_,?_,?_⟩,3+3+3+5)
    · simp [Real.sqrt_sq (Nat.cast_nonneg b)]
    · exact (min_eq_right h).symm
    · simp [Rect.tiles,h,blocks_eq h2]
  · have hs : 0 < max a c := ha.trans_le (le_max_left _ _)
    let z := squareLoop (max a c) (max a c) 0
    have e : z.1 = rootUp (max a c) := (square_start hs).1
    have hl : 0 < z.1 := e.symm ▸ Nat.succ_pos _
    refine (⟨max a c,z.1,1,1,blocks b z.1,by simp,by simp,
      (blocks_le hl).mp le_rfl,?_,?_,?_⟩,3+1+z.2+3+5)
    · rw [e,rootUp_eq hs]
    · exact (min_eq_left (Nat.le_of_not_ge h)).symm
    · rw [blocks_eq hl,e]
      simp [Rect.tiles,h,rootUp_eq hs]

theorem prepare_spec (c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (prepare c ha hb).1 = plan c ha hb ∧
      (prepare c ha hb).2 ≤ 15 + 5 * (plan c ha hb).s := by
  by_cases h : b^2 ≤ max a c
  · simp only [prepare,plan,dite_eq_left h]
    exact ⟨trivial,by omega⟩
  · have hs : 0 < max a c := ha.trans_le (le_max_left _ _)
    obtain ⟨e,le⟩ := square_start hs
    simp only [prepare,plan,dite_eq_right h]
    constructor
    · congr 1
      exact congrArg (blocks b) e
    · omega

theorem tile_min (p : Plan a c b) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (R : Seed F q k) (hq : 2 ≤ q)
    (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) :
    128*p.s^2 ≤ (p.product R hq X Y).work := by
  have hx : 0 < p.x := Nat.pos_of_mul_pos_right (lt_of_lt_of_le ha p.rows)
  have hy : 0 < p.y := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hc p.cols)
  have hz : 0 < p.z := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hb p.inner)
  calc
    _ ≤ ∑ _ : Fin (p.x*p.y*p.z),128*p.s^2 := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := sum_le_sum fun _ _ => Nat.le_add_left _ _

variable (R : Seed F q k) (hq : 2 ≤ q)

def product (ha : 0 < a) (hb : 0 < b) (X : Matrix (Fin a) (Fin b) F) :
    {c : ℕ} → Matrix (Fin b) (Fin c) F → Built F a c
  | 0, _ =>
    let z := collect (m := a) (l := 0) (F := F) fun _ j => Fin.elim0 j
    ⟨z.grid,1+z.steps⟩
  | c+1,Y =>
    let p := prepare (c+1) ha hb
    let z := tiled p.1 R hq X Y
    ⟨z.grid,1+p.2+z.steps⟩

theorem product_spec (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) :
    let z := product R hq ha hb X Y
    let d := (plan c ha hb).product R hq X Y
    z.grid = d.value ∧ z.steps ≤ 3*d.work + 3 + 5*a := by
  cases c with
  | zero =>
    constructor
    · ext i j; exact Fin.elim0 j
    · simp only [product,collect,Fintype.sum_empty,add_zero,sum_const,card_univ,
        Fintype.card_fin,smul_eq_mul]
      omega
  | succ c =>
    have hp := prepare_spec (c+1) ha hb
    have hc : 0 < c+1 := Nat.succ_pos _
    have hs : 0 < (plan (c+1) ha hb).s := by rw [Plan.side,tileSide]; positivity
    have hm := tile_min (plan (c+1) ha hb) ha hb hc R hq X Y
    have hz := tiled_steps (plan (c+1) ha hb) R hq ha hb hc X Y
    simp only [product,hp.1]
    refine ⟨tiled_eq _ _ _ _ _,?_⟩
    have hsq : (plan (c+1) ha hb).s ≤ (plan (c+1) ha hb).s ^ 2 :=
      by simpa [sq] using Nat.le_mul_of_pos_left _ hs
    have := hp.2
    omega

/-- The same fixed seed handles arbitrary output aspect ratios.
All size selection, loops, scalar copies and assembly are included. -/
theorem product_uniform (F : Type) [CommRing F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Seed F q k) (C : ℝ), 0 < C ∧
      ∀ a b c r : ℕ, ∀ (ha : 0 < a) (hb : 0 < b), b^2 ≤ r →
        ∀ (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F),
          let z := product R hq ha hb X Y
          z.grid = X * Y ∧ (z.steps:ℝ) ≤ C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) := by
  obtain ⟨q,k,hq,R,C,hC,h⟩ := all_products hδ (Rect.uniform F hδ)
  refine ⟨q,k,hq,R,3*C+8,by positivity,?_⟩
  intro a b c r ha hb hr X Y z
  obtain ⟨hv,hs⟩ := h a b c r ha hb hr X Y
  obtain ⟨e,le⟩ := product_spec R hq ha hb X Y
  refine ⟨e.trans hv,(Nat.cast_le.mpr le).trans ?_⟩
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast (show 1 ≤ b^2 by nlinarith)
  have hr' : (1:ℝ) ≤ (r:ℝ)^δ :=
    Real.one_le_rpow (hb'.trans (by exact_mod_cast hr)) hδ.le
  have hshape : (a:ℝ) ≤ Cost.shape a c ((b:ℝ)^2) := by
    unfold Cost.shape
    nlinarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ (a:ℝ)+c by positivity)]
  have haux : (a:ℝ) ≤ (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) :=
    hshape.trans (le_mul_of_one_le_left (by linarith) hr')
  push_cast
  linarith only [ha',haux,hs]

end UMP.Rect.Scalar.Tile
