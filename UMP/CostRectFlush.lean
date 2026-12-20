import UMP.CostRectPlan

/-! # From a queue of stored rank-one factors to the next materialized table

Only factors already presented as pairs of array references are inputs.
A single traversal writes those references into a buffer of capacity b.
The two scalar gathers include their own padding. The final scalar pass
reads both matrices, adds and writes an entry. No amortized dictionary
or unbounded append is needed.
-/

namespace UMP.Rect.Scalar.Queue
open Virtual Buffer Finset
variable {F : Type} [CommRing F] {a b c k q : ℕ}

/-- A cons test, two reads of references, a link read, two reference
writes and a counter increment. `push` appends at the current index
in the array with reserved capacity. -/
def pack {α β : Type} : Array (α × β) → List (α × β) → Array (α × β) × ℕ
  | A, [] => (A,1)
  | A, f::l =>
    let z := pack (A.push f) l
    (z.1,z.2+7)

theorem pack_spec {α β : Type} (A : Array (α × β)) (l : List (α × β)) :
    (pack A l).1.toList = A.toList ++ l ∧ (pack A l).2 = 1+7*l.length := by
  induction l generalizing A with
  | nil => simp [pack]
  | cons f l ih =>
    simp [pack,(ih _).1,(ih _).2]
    ring

/-- The complete list of sizes in the `pack` traversal fits in the
preallocated buffer. -/
theorem pack_capacity {α β : Type} (A : Array (α × β)) (l : List (α × β))
    (h : A.size + l.length ≤ b) (i : ℕ) (hi : i < l.length) :
    (A.toList ++ l.take i).length < b := by
  simp only [List.length_append, Array.length_toList,List.length_take]
  omega

private def copyGrid (f : Fin a → Fin c → F × ℕ) : Built F a c :=
  ⟨table fun i j => (f i j).1, 2+∑ i,(5+∑ j,((f i j).2+3))⟩

omit [CommRing F] in
private theorem copy_cost {f : Fin a → Fin c → F × ℕ} (h : ∀ i j, (f i j).2 ≤ 3) :
    (copyGrid f).steps ≤ 2+a*(5+c*6) := by
  calc
    _ ≤ 2+∑ _ : Fin a,(5+∑ _ : Fin c, (3+3)) := by
      apply Nat.add_le_add_left
      exact sum_le_sum fun i _ => Nat.add_le_add_left (sum_le_sum fun j _ =>
        Nat.add_le_add_right (h i j) _) _
    _ = _ := by simp [sum_const,smul_eq_mul]

def leftGrid (b : ℕ) (A : Array (Factor F a c)) : Built F a b :=
  copyGrid fun i t =>
    if h : t.val < A.size then ((A[t.val]'h).1 i,3) else (0,2)

def rightGrid (b : ℕ) (A : Array (Factor F a c)) : Built F b c :=
  copyGrid fun t j =>
    if h : t.val < A.size then ((A[t.val]'h).2 j,3) else (0,2)

def addGrid (X Y : Matrix (Fin a) (Fin c) F) : Built F a c :=
  copyGrid fun i j => (X i j + Y i j,3)

theorem gather (l : List (Factor F a c)) (b : ℕ) :
    let z := pack #[] l
    let x := leftGrid b z.1
    let y := rightGrid b z.1
    x.grid = pad a b (Buffer.left l) ∧ y.grid = pad b c (Buffer.right l) ∧
      z.2 = 1+7*l.length ∧ x.steps ≤ 2+a*(5+b*6) ∧ y.steps ≤ 2+b*(5+c*6) := by
  obtain ⟨e,h⟩ := pack_spec #[] l
  have eq : (pack #[] l).1 = l.toArray := by
    apply Array.toList_inj.mp
    simpa using e
  dsimp only
  rw [eq]
  refine ⟨?_,?_,h,copy_cost ?_,copy_cost ?_⟩
  · ext i t
    simp [leftGrid,copyGrid,pad,Buffer.left]
    split_ifs <;> rfl
  · ext t j
    simp [rightGrid,copyGrid,pad,Buffer.right]
    split_ifs <;> rfl
  · intro i j
    split <;> simp
  · intro i j
    split <;> simp

variable (R : Seed F q k) (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)

def flush (s : State F a c) : Built F a c :=
  let z := pack #[] s.pending
  let x := leftGrid b z.1
  let y := rightGrid b z.1
  let u := Tile.product R hq ha hb x.grid y.grid
  let v := addGrid s.base u.grid
  ⟨v.grid,4+z.2+x.steps+y.steps+u.steps+v.steps⟩

theorem flush_spec (s : State F a c) (h : s.pending.length ≤ b) :
    let z := flush R hq ha hb s
    let u := Tile.product R hq ha hb
      (pad a b (Buffer.left s.pending)) (pad b c (Buffer.right s.pending))
    z.grid = value s ∧ z.steps ≤ u.steps + 128*(a*c+(a+c)*b^2) := by
  obtain ⟨ex,ey,hp,hx,hy⟩ := gather s.pending b
  let X := pad a b (Buffer.left s.pending)
  let Y := pad b c (Buffer.right s.pending)
  let u := Tile.product R hq ha hb X Y
  have eu : u.grid = (s.pending.map outer).sum :=
    (Tile.product_spec R hq ha hb X Y).1.trans (materialize_eq (plan c ha hb) R hq h)
  have hu : (addGrid s.base u.grid).steps ≤ 2+a*(5+c*6) := copy_cost (by intros; exact le_rfl)
  dsimp only [flush]
  rw [ex,ey]
  constructor
  · ext i j
    change (addGrid s.base u.grid).grid i j = _
    rw [eu]
    simp only [addGrid,copyGrid,table_apply,value]
    rfl
  · have L : b ≤ b^2 := by simpa [sq] using Nat.le_mul_of_pos_left b hb
    have A := Nat.le_mul_of_pos_left (b^2) ha
    have B := Nat.le_mul_of_pos_right a (hb.trans_le L)
    have D := Nat.mul_le_mul_left a L
    have E := Nat.mul_le_mul_right c L
    dsimp only [u,X,Y] at hu
    linarith only [ha,hb,h,hp,hx,hy,hu,L,A,B,D,E,Nat.zero_le (a*c),Nat.zero_le (c*b^2)]

theorem dense_flush_eq {F : Type} [Field F] (R : Seed F q k) (s : State F a c)
    (h : s.pending.length ≤ b) :
    (flush R hq ha hb s).grid = (UnitBatch.Dense.flush R hq (plan c ha hb) s).base := by
  rw [UnitBatch.Dense.flush_eq,(flush_spec R hq ha hb s h).1,← Buffer.flush_eq (plan c ha hb) R hq h]
  simp [Buffer.value,Buffer.flush]

theorem flush_uniform (F : Type) [CommRing F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Seed F q k) (C : ℝ), 0 < C ∧
      ∀ a b c r : ℕ, ∀ (ha : 0 < a) (hb : 0 < b), b^2 ≤ r →
        ∀ s : State F a c, s.pending.length ≤ b →
          let z := flush R hq ha hb s
          z.grid = value s ∧ (z.steps:ℝ) ≤ C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) := by
  obtain ⟨q,k,hq,R,C,hC,h⟩ := Tile.product_uniform F hδ
  refine ⟨q,k,hq,R,C+128,by positivity,?_⟩
  intro a b c r ha hb hr s hl z
  obtain ⟨hv,hs⟩ := flush_spec R hq ha hb s hl
  have hp := (h a b c r ha hb hr (pad a b (Buffer.left s.pending))
    (pad b c (Buffer.right s.pending))).2
  refine ⟨hv,(Nat.cast_le.mpr hs).trans ?_⟩
  have hr' : (1:ℝ) ≤ (r:ℝ)^δ := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ r by nlinarith)) hδ.le
  have he := mul_le_mul_of_nonneg_right hr'
    (show 0 ≤ Cost.shape a c ((b:ℝ)^2) by unfold Cost.shape; positivity)
  unfold Cost.shape at he hp ⊢
  push_cast
  linarith only [he,hp]

end UMP.Rect.Scalar.Queue
