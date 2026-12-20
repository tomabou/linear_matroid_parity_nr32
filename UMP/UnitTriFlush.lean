import UMP.UnitTriNumeric

/-! # Rebase a ticket with one rectangular product

The pending list is copied into an array before forming the two
rectangles. Every matrix cell is computed in the loop that writes it.
The output function closes over the new array and the two inverse
indices, with no remaining access to the old numerical table.
-/
namespace UMP.Root.UnitStep.Stack.Buffer.Gather
open Rect.Scalar.Tile Finset
variable {I R J F : Type} [Field F] {q h a b c : ℕ}

private def capture (xs : List I) : Array I × ℕ :=
  (xs.toArray,2+(xs.map fun _ => 1+1+1+1).sum)

private theorem capture_count (xs : List I) : (capture xs).2 = 2+4*xs.length := by
  simp [capture,Nat.mul_comm]

/-- Initialization, row and column controls, and a write to each
reference and each scalar location. -/
private def matrix (a c : ℕ) (f : Fin a → Fin c → F × ℕ) : Grid F × ℕ :=
  (Array.ofFn fun i => Array.ofFn fun j => (f i j).1,
    2 + ∑ i, (5 + ∑ j, ((f i j).2+3)))

omit [Field F] in
private theorem matrix_count (f : Fin a → Fin c → F) (d : ℕ) :
    (matrix a c (fun i j => (f i j,d))).2 = 2 + a*(5+c*(d+3)) := by
  simp [matrix,sum_const,smul_eq_mul]

variable (xs : List R) (ys : List J) (u : Ticket R J F)

/-- A factor read uses two reference loads and one direct scalar
lookup. A base read uses two reference loads and both physical
indices, including their bounds checks. -/
private def arrays : (Grid F × Grid F × Grid F) × ℕ :=
  let p := capture u.factors
  let r := capture xs
  let c := capture ys
  let X := matrix xs.length u.width fun x i =>
    ((p.1[i.val]'(by simpa [p,capture,Ticket.width] using i.isLt)).1
       (r.1[x.val]'(by simp [r,capture])),2+2+9)
  let Y := matrix u.width ys.length fun i v =>
    ((p.1[i.val]'(by simpa [p,capture,Ticket.width] using i.isLt)).2
       (c.1[v.val]'(by simp [c,capture])),2+2+9)
  let Z := matrix xs.length ys.length fun x v =>
    (u.base (c.1[v.val]'(by simp [c,capture])) (r.1[x.val]'(by simp [r,capture])),2+2+2*9)
  ((Z.1,X.1,Y.1),p.2+r.2+c.2+X.2+Y.2+Z.2)

private def base : Matrix (Fin xs.length) (Fin ys.length) F :=
  Matrix.of fun x v => u.base (ys.get v) (xs.get x)

omit [Field F] in
private theorem arrays_eq :
    (arrays xs ys u).1 = (toRows (base xs ys u),toRows (u.X xs),toRows (u.Y ys)) := by
  simp only [arrays,matrix,toRows,capture,Ticket.X,Ticket.Y]
  congr 1
  · ext i hi j hj <;> simp

omit [Field F] in
private theorem arrays_count :
    (arrays xs ys u).2 = 12+4*(u.width+xs.length+ys.length) +
      xs.length*(5+u.width*16) + u.width*(5+ys.length*16) + xs.length*(5+ys.length*25) := by
  simp only [arrays,capture_count,matrix_count,Ticket.width]
  ring

variable (seed : Rect.Seed F q h) (hq : 2 ≤ q)
private theorem product_bound (ha : 0 < a) (hb : 0 < b)
    (M : Matrix (Fin a) (Fin b) F) (N : Matrix (Fin b) (Fin c) F) :
    (arrayProduct seed hq ((a,b,c),toRows M,toRows N)).2 ≤
      3*((Virtual.plan c ha hb).product seed hq M N).work +
      19+5*a+a*(5+b*7)+b*(5+c*7)+a*(5+c*4) := by
  have h := (arrayProduct_pos seed hq ha hb c (toRows M) (toRows N)).2
  rw [grid_rows,grid_rows] at h
  have step := (product_spec seed hq ha hb M N).2
  omega

def flush (ix : R → ℕ) (iy : J → ℕ) : (J → R → F) × ℕ :=
  let a := arrays xs ys u
  let z := closedRebase seed hq ((xs.length,u.width,ys.length),a.1)
  ((fun v x => (arrayCell z.1 (ix x) (iy v)).1),a.2+z.2+5)

variable [DecidableEq R] [DecidableEq J]

theorem flush_eq (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys) (hw : 0 < u.width) :
    (flush xs ys u seed hq (fun x => xs.idxOf x) (fun v => ys.idxOf v)).1 = u.output := by
  let P := u.execute xs ys seed hq
  have pos : ∀ x, xs.idxOf x < xs.length :=
    fun x => List.idxOf_lt_length_of_mem (hx x)
  have ok : ∀ v, ys.idxOf v < ys.length :=
    fun v => List.idxOf_lt_length_of_mem (hy v)
  funext v x
  have hr : 0 < xs.length := Nat.zero_lt_of_lt (pos x)
  have prod : u.X xs * u.Y ys = P.value := by
    simp only [P,Ticket.execute,dite_eq_left hr,dite_eq_left hw,Virtual.Plan.product_eq]
  let i : Fin xs.length := ⟨_,pos x⟩
  let j : Fin ys.length := ⟨_,ok v⟩
  simp only [flush,arrays_eq,closedRebase_spec,grid_rows,prod]
  have hcell := cell_rows (base xs ys u - P.value) i j
  refine hcell.trans ?_
  rw [Matrix.sub_apply]
  have h₁ : xs.get i = x := by simp [i,List.getElem_idxOf]
  have h₂ : ys.get j = v := by simp [j,List.getElem_idxOf]
  rw [show P.value i j = _ from Ticket.value xs ys u seed hq hw i j,base,Matrix.of_apply,h₁,h₂]
  rfl

omit [DecidableEq R] [DecidableEq J] in
theorem flush_le (ix : R → ℕ) (iy : J → ℕ) (ha : 0 < xs.length) (hb : 0 < u.width) :
    (flush xs ys u seed hq ix iy).2 ≤
      3*(u.execute xs ys seed hq).work + 200*(xs.length*ys.length) +
      120*(xs.length+ys.length+1)*(u.width+1) := by
  have p := product_bound seed hq ha hb (u.X xs) (u.Y ys)
  simp only [flush,arrays_eq,arrays_count,closedRebase_spec,Ticket.execute,dite_eq_left ha,
    dite_eq_left hb]
  nlinarith only [p,Nat.zero_le xs.length,Nat.zero_le ys.length,Nat.zero_le u.width,
    Nat.zero_le (xs.length*u.width),Nat.zero_le (u.width*ys.length),
    Nat.zero_le (xs.length*ys.length)]

end UMP.Root.UnitStep.Stack.Buffer.Gather
