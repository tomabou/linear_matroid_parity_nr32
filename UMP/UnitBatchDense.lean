import UMP.UnitBatch

/-!
# Array-valued materializations for the native Lean evaluator

A function-valued definition may be eta-expanded by the compiler, which
can move table construction into each scalar access. Here every allocation
returns an array. Accessors only read previously allocated arrays.
-/
namespace UMP.UnitBatch.Dense
open Virtual Rect Finset

variable {F : Type} [Field F] {a b c q k m l : ℕ}

abbrev Grid (F : Type) (a b : ℕ) := Vector (Vector F b) a

def grid (f : Fin a → Fin b → F) : Grid F a b :=
  Vector.ofFn fun i => Vector.ofFn (f i)

def mat (g : Grid F a b) : Matrix (Fin a) (Fin b) F :=
  Matrix.of fun i j => (g.get i).get j

def extend (a b : ℕ) (X : Matrix (Fin m) (Fin l) F) : Grid F a b :=
  grid fun i j => if hi : i.val < m then
    if hj : j.val < l then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

def eval (R : Seed F q k) : (n : ℕ) →
    Matrix (Wide q n) (Thin q n) F → Matrix (Thin q n) (Wide q n) F →
    Rect.Result F ((q^2)^n)
  | 0, X, Y => ⟨mat (grid fun i j => X i ⟨0, by simp⟩ * Y ⟨0, by simp⟩ j), 12⟩
  | n+1, X, Y =>
    let w := Rect.join (q^2) n
    let l := Rect.join q n
    let child := Vector.ofFn (fun t : Fin k =>
      eval R n
        (mat (grid fun i h => ∑ a, R.left t a * X (w (a.1,i)) (l (a.2,h))))
        (mat (grid fun h j => ∑ b, R.right t b * Y (l (b.1,h)) (w (b.2,j)))))
    ⟨mat (grid fun i j => ∑ t, (child.get t).value (w.symm i).2 (w.symm j).2 *
      R.out t (w.symm i).1 (w.symm j).1),
      nodeWork q k n + ∑ t, (child.get t).work⟩

theorem eval_eq (R : Seed F q k) (n : ℕ)
    (X : Matrix (Wide q n) (Thin q n) F) (Y : Matrix (Thin q n) (Wide q n) F) :
    eval R n X Y = evaluate R n X Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eval,ih]
    rw [evaluate]
    rfl

variable (R : Seed F q k) (hq : 2 ≤ q)

def run (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F) : Rect.Result F m :=
  let n := Nat.clog (q^2) m
  let W := (q^2)^n
  let H := q^n
  let e := Fin.castLE (outer_bound hq m)
  let Z := eval R n (mat (extend W H X)) (mat (extend H W Y))
  ⟨mat (grid fun i j => Z.value (e i) (e j)), Z.work + 48 * W^2⟩

theorem run_eq (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F) :
    run R hq X Y = Rect.run R hq X Y := by
  unfold run
  simp only [eval_eq]
  rfl

variable (p : Plan a c b)

def piece (X : Matrix (Fin (p.x*p.s)) (Fin (p.z*p.l)) F)
    (Y : Matrix (Fin (p.z*p.l)) (Fin (p.y*p.s)) F) (t : p.Index) : Rect.Result F p.s :=
  run R hq
    (mat (grid fun i u => X (finProdFinEquiv (t.1.1,i)) (finProdFinEquiv (t.2,u))))
    (mat (grid fun u j => Y (finProdFinEquiv (t.2,u)) (finProdFinEquiv (t.1.2,j))))

def product (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) : Product F a c :=
  let XX := mat (extend (p.x*p.s) (p.z*p.l) X)
  let YY := mat (extend (p.z*p.l) (p.y*p.s) Y)
  let parts := Vector.ofFn fun t => piece R hq p XX YY (p.index.symm t)
  let out : Grid F a c := grid fun i j =>
    let u := finProdFinEquiv.symm (Fin.castLE p.rows i)
    let v := finProdFinEquiv.symm (Fin.castLE p.cols j)
    ∑ h : Fin p.z, (parts.get (p.index ((u.1,v.1),h))).value u.2 v.2
  ⟨mat out, ∑ t, ((parts.get t).work + 128*p.s^2)⟩

theorem product_eq (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) :
    product R hq p X Y = p.product R hq X Y := by
  simp only [product,piece,run_eq]
  rfl

def flush (s : Buffer.State F a c) : Buffer.State F a c :=
  let arr := s.pending.toArray
  let X : Grid F a s.pending.length := grid fun i t => (arr[t.val]'(by simp [arr])).1 i
  let Y : Grid F s.pending.length c := grid fun t j => (arr[t.val]'(by simp [arr])).2 j
  let out := product R hq p (mat (extend a b (mat X))) (mat (extend b c (mat Y)))
  ⟨mat (grid fun i j => s.base i j + out.value i j), [], s.flushes + 1, s.cost + out.work⟩

theorem flush_eq (s : Buffer.State F a c) :
    flush R hq p s = Buffer.flush p R hq s := by
  simp only [flush,product_eq]
  rfl

end UMP.UnitBatch.Dense
