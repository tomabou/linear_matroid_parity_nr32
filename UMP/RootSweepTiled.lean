import UMP.RootSweepProducts
import UMP.Rect
import UMP.VirtualTiles
import UMP.UnitBatchDense

/-!
# Executing the logged products with the fixed rectangular seed

Convert both outer index sets to the explicit numerical orders. Each
complete batch of b accepted paths is passed to the tiled program at
inner dimension 2b. No matrix product is called on an empty batch.
-/

namespace UMP.Root.UnitStep.Stack

variable {R J F : Type} [Field F] {q h : ℕ}

namespace Buffer

namespace Ticket

variable (xs : List R) (ys : List J) (u : Ticket R J F)

@[macro_inline] def X : Matrix (Fin xs.length) (Fin u.width) F :=
  let arr := u.factors.toArray
  let rows := xs.toArray
  Rect.table fun x i => (arr[i.val]'(by simpa [arr,width] using i.isLt)).1
    (rows[x.val]'(by simp [rows]))

@[macro_inline] def Y : Matrix (Fin u.width) (Fin ys.length) F :=
  let arr := u.factors.toArray
  let cols := ys.toArray
  Rect.table fun i v => (arr[i.val]'(by simpa [arr,width] using i.isLt)).2
    (cols[v.val]'(by simp [cols]))

variable (seed : Rect.Seed F q h) (hq : 2 ≤ q)

def execute : Virtual.Product F xs.length ys.length :=
  if ha : 0 < xs.length then
    if hb : 0 < u.width then (Virtual.plan ys.length ha hb).product seed hq (u.X xs) (u.Y ys)
    else ⟨0,0⟩
  else ⟨0,0⟩

theorem value (hw : 0 < u.width) (x : Fin xs.length) (v : Fin ys.length) :
    (u.execute xs ys seed hq).value x v =
      (left u.factors * right u.factors) (xs.get x) (ys.get v) := by
  have ha : 0 < xs.length := Nat.zero_lt_of_lt x.isLt
  simp only [execute,ha,hw,↓reduceDIte,Virtual.Plan.product_eq,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by
    simp [X,Y,Rect.table_apply,left,right]
    rfl

variable [DecidableEq R] [DecidableEq J]

def restore : J → R → F :=
  let D := u.execute xs ys seed hq
  cache ys fun v => cache xs fun x =>
    if hx : xs.idxOf x < xs.length then
      if hv : ys.idxOf v < ys.length then
        u.base v x - D.value ⟨_,hx⟩ ⟨_,hv⟩
      else 0
    else 0

theorem restore_eq (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys) (hw : 0 < u.width) :
    u.restore xs ys seed hq = u.output := by
  funext v x
  have ix := List.idxOf_lt_length_of_mem (hx x)
  have iv := List.idxOf_lt_length_of_mem (hy v)
  simp only [restore,cache_eq,ix,iv,↓reduceDIte,value xs ys u seed hq hw,List.get_eq_getElem,
    List.getElem_idxOf,output]

end Ticket

variable [DecidableEq R] [DecidableEq J]
    (seed : Rect.Seed F q h) (hq : 2 ≤ q) (xs : List R) (ys : List J)

def modelCommit (s : Buffer R J F) (i j : J) (e f : R) : Buffer R J F :=
  let u := ticket xs ys s i j e f
  if s.tail.length = 2*s.full then ⟨u.restore xs ys seed hq,[],s.full+1⟩
  else ⟨s.base,u.factors,s.full⟩

end Buffer

namespace Buffer
open UnitBatch.Dense
variable {R J F : Type} [Field F] {q h : ℕ}

/-- Return the product record itself, including work. Materialize the factors
before calling the same array-backed evaluator as in the unit phase. -/
def Ticket.eager (xs : List R) (ys : List J) (u : Ticket R J F)
    (seed : Rect.Seed F q h) (hq : 2 ≤ q) : Virtual.Product F xs.length ys.length :=
  if ha : 0 < xs.length then
    if hb : 0 < u.width then
      let arr := u.factors.toArray
      let rows := xs.toArray
      let cols := ys.toArray
      let A : UnitBatch.Dense.Grid F xs.length u.width := UnitBatch.Dense.grid fun x i =>
        (arr[i.val]'(by simpa [arr,Ticket.width] using i.isLt)).1 (rows[x.val]'(by simp [rows]))
      let B : UnitBatch.Dense.Grid F u.width ys.length := UnitBatch.Dense.grid fun i v =>
        (arr[i.val]'(by simpa [arr,Ticket.width] using i.isLt)).2 (cols[v.val]'(by simp [cols]))
      UnitBatch.Dense.product seed hq (Virtual.plan ys.length ha hb) (UnitBatch.Dense.mat A) (UnitBatch.Dense.mat B)
    else ⟨0,0⟩
  else ⟨0,0⟩

theorem Ticket.eager_eq (xs : List R) (ys : List J) (u : Ticket R J F)
    (seed : Rect.Seed F q h) (hq : 2 ≤ q) :
    u.eager xs ys seed hq = u.execute xs ys seed hq := by
  simp only [Ticket.eager,Ticket.execute,UnitBatch.Dense.product_eq]
  rfl

variable [DecidableEq R] [DecidableEq J] (seed : Rect.Seed F q h) (hq : 2 ≤ q)
    (xs : List R) (ys : List J)

/-- Allocate the rebased cells once, in row and column order. The access
function closes over the result array and retains no pending products. -/
def fastCommit (s : Buffer R J F) (i j : J) (e f : R) : Buffer R J F :=
  let u := ticket xs ys s i j e f
  if s.tail.length = 2*s.full then
    let D := u.eager xs ys seed hq
    let rows := xs.toArray
    let cols := ys.toArray
    let cells : UnitBatch.Dense.Grid F xs.length ys.length := UnitBatch.Dense.grid fun x v =>
      u.base (cols[v.val]'(by simp [cols])) (rows[x.val]'(by simp [rows])) - D.value x v
    ⟨fun v x =>
      if hx : xs.idxOf x < xs.length then
        if hv : ys.idxOf v < ys.length then UnitBatch.Dense.mat cells ⟨_,hx⟩ ⟨_,hv⟩
        else 0
      else 0,[],s.full+1⟩
  else ⟨s.base,u.factors,s.full⟩

theorem fastCommit_model (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys)
    (s : Buffer R J F) (i j : J) (e f : R) :
    fastCommit seed hq xs ys s i j e f = modelCommit seed hq xs ys s i j e f := by
  simp only [fastCommit,modelCommit,Ticket.restore,Ticket.eager_eq,cache_eq]
  split
  · congr 1
    funext v x
    simp [List.idxOf_lt_length_of_mem (hx x),List.idxOf_lt_length_of_mem (hy v),UnitBatch.Dense.mat,UnitBatch.Dense.grid]
  · rfl

theorem fastCommit_eq (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys)
    (s : Buffer R J F) (i j : J) (e f : R) :
    fastCommit seed hq xs ys s i j e f = commit xs ys s i j e f := by
  rw [fastCommit_model seed hq xs ys hx hy]
  unfold modelCommit
  split
  · have hw : 0 < (ticket xs ys s i j e f).width := by simp [ticket,Ticket.width]
    dsimp only
    rw [Ticket.restore_eq xs ys _ seed hq hx hy hw]
    simp only [commit,‹s.tail.length = 2*s.full›,↓reduceIte,cache_eq]
    rfl
  · simp only [commit,‹¬s.tail.length = 2*s.full›,↓reduceIte]
    rfl

end Buffer

namespace Tower

variable (seed : Rect.Seed F q h) (hq : 2 ≤ q) [DecidableEq F] {U : Type} (B : ℕ → Type)
    [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

def fastPut : (k : ℕ) →
    let g := staged F B x y order k
    g.Store → B k → B k → (build F B x y order k).T → g.Store
  | 0 => (staged F B x y order 0).put
  | k+1 => fun s i j p =>
    (Buffer.fastCommit seed hq (order k) (order (k+1)) s.1 i j p.1.1 p.1.2,
      fastPut k s.2 p.1.1 p.1.2 p.2)

theorem fastPut_eq (k : ℕ) (covers : ∀ j, j ≤ k → ∀ u, u ∈ order j) :
    fastPut seed hq B x y order k = (staged F B x y order k).put := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext s i j p
    rw [fastPut,ih (fun j hj => covers j (by omega))]
    dsimp only
    rw [Buffer.fastCommit_eq _ _ _ _ (covers k (by omega)) (covers _ le_rfl)]
    rfl

def tiled (k : ℕ) :=
  {(staged F B x y order k).device with commit := fastPut seed hq B x y order k}

theorem tiled_eq (k : ℕ) (covers : ∀ j, j ≤ k → ∀ u, u ∈ order j) :
    tiled seed hq B x y order k = (staged F B x y order k).device := by
  unfold tiled
  rw [fastPut_eq _ _ _ _ _ _ _ covers]
  rfl

end Tower
end UMP.Root.UnitStep.Stack
