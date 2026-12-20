import UMP.Sweep
import UMP.VirtualBuffer

/-!
# Two pending outer products per accepted pair

The two row snapshots must be taken in the same old table, even if the
first push fills the queue. This version evaluates only two whole columns
per offered pair and two whole rows per accepted pair.
-/

namespace UMP.UnitPhase.Buffered
open Augment Dictionary Virtual Finset
variable {F : Type} [Field F] {r n b q k : ℕ}

abbrev Table (F : Type) (r n : ℕ) := Buffer.State F r (n*2)

def addr (n : ℕ) : Fin n × Bool ≃ Fin (n*2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

def initialBuffer (A : PairMatrix F r n) : Table F r n :=
  Buffer.init (A.submatrix id (addr n).symm)

def view (B : Table F r n) : PairMatrix F r n :=
  Matrix.of fun x j => Buffer.read B x (addr n j)

theorem view_apply (B : Table F r n) (x : Fin r) (j : Fin n × Bool) :
    view B x j = Buffer.value B x (addr n j) := Buffer.read_eq _ _ _

theorem view_initial (A : PairMatrix F r n) : view (initialBuffer A) = A := by
  ext x j
  simp [view_apply, initialBuffer, Buffer.value, Buffer.init]

def col (B : Table F r n) (i : Fin n) (d : Bool) : Fin r → F :=
  (Vector.ofFn fun z => view B z (i,d)).get

theorem col_eq (B : Table F r n) (i : Fin n) (d : Bool) (z : Fin r) :
    col B i d z = view B z (i,d) := by rw [col, Rect.vec_get]

def det (u v : Fin r → F) (x y : Fin r) := u x * v y - u y * v x

def factors (B : Table F r n) (u v : Fin r → F) (x y : Fin r) :
    List (Buffer.Factor F r (n*2)) :=
  let d := det u v x y
  [((Vector.ofFn fun z => -(det u v z y / d)).get, Buffer.snapshot B x),
   ((Vector.ofFn fun z => -(det u v x z / d)).get, Buffer.snapshot B y)]

variable (p : Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)
    {B : Table F r n} {W : ℝ} {m : ℕ}

theorem factors_spec (ok : Buffer.Valid B b m W) (hw : Buffer.Budget p R hq W)
    (i : Fin n) (x y : Fin r) :
    let next := Buffer.enqueue p R hq B (factors B (col B i false) (col B i true) x y)
    Buffer.Valid next b (m+2) W ∧ view next = update (view B) i x y := by
  obtain ⟨hk,he⟩ := ok.enqueue_spec p R hq hw (factors B (col B i false) (col B i true) x y)
  refine ⟨hk, ?_⟩
  ext z j
  rw [view_apply, he]
  simp only [factors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.add_apply, Buffer.outer, Matrix.vecMulVec_apply, Rect.vec_get,
    Buffer.snapshot_eq, Matrix.row_apply, update, Matrix.of_apply, delta, det, col_eq, view_apply]
  ring

variable [DecidableEq F]

def chooseRows (Z : Finset (Fin r)) (u v : Fin r → F) :=
  detect Z (fun x => u x.val) (fun x => v x.val)

theorem chooseRows_eq (B : Table F r n) (Z : Finset (Fin r)) (i : Fin n) :
    chooseRows Z (col B i false) (col B i true) = findPivot (view B) Z i := by
  simp only [chooseRows, findPivot, col_eq]

structure Output (F : Type) (r n : ℕ) where
  path : List (Selection n)
  chosen : Selection n
  active : Finset (Fin r)
  buf : Table F r n
  probes : ℕ

def scan : List (Fin n) → Selection n → Finset (Fin r) → Table F r n → Output F r n
  | [], s, Z, B => ⟨[],s,Z,B,0⟩
  | i :: xs, s, Z, B =>
    if i ∈ s then scan xs s Z B
    else
      let u := col B i false
      let v := col B i true
      let c := Buffer.readOps B.pending
      match chooseRows Z u v with
      | none =>
        let rest := scan xs s Z B
        {rest with probes := rest.probes + c*(2*r)}
      | some (x,y) =>
        let t := insert i s
        let B' := Buffer.enqueue p R hq B (factors B u v x.val y.val)
        let rest := scan xs t (drop Z x y) B'
        {rest with path := t :: rest.path, probes := rest.probes + c*(2*r+2*(n*2))}

theorem scan_spec (ok : Buffer.Valid B b m W) (hw : Buffer.Budget p R hq W)
    (xs : List (Fin n)) (s : Selection n) (Z : Finset (Fin r)) :
    let out := scan p R hq xs s Z B
    let ref := pivots xs s Z (view B)
    (out.path, out.chosen, out.active, view out.buf) =
      (ref.path, ref.chosen, ref.active, ref.table) ∧
    Buffer.Valid out.buf b (m + 2*out.path.length) W ∧
    out.probes ≤ 2*b*(2*r*xs.length + 2*(n*2)*out.path.length) := by
  induction xs generalizing s Z B m with
  | nil => exact ⟨rfl,by simpa [scan], Nat.zero_le _⟩
  | cons i xs ih =>
    dsimp only
    rw [scan,pivots]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, ite_eq_left hi]
      obtain ⟨he,hk,hc⟩ := ih ok s Z
      refine ⟨he,hk,hc.trans ?_⟩
      gcongr
      simp
    · rw [ite_eq_right hi, ite_eq_right hi]
      dsimp only
      rw [chooseRows_eq]
      cases e : findPivot (view B) Z i with
      | none =>
        obtain ⟨he,hk,hc⟩ := ih ok s Z
        refine ⟨he,hk,(Nat.add_le_add hc (Nat.mul_le_mul_right (2*r) ok.read_bound)).trans ?_⟩
        dsimp only
        rw [List.length_cons]
        exact le_of_eq (by ring)
      | some pair =>
        rcases pair with ⟨x,y⟩
        obtain ⟨hv,heq⟩ := factors_spec p R hq ok hw i x.val y.val
        obtain ⟨he,hk,hc⟩ := ih hv (insert i s) (drop Z x y)
        rw [heq] at he
        dsimp only
        rw [store_eq]
        refine ⟨?_,?_,?_⟩
        · exact congrArg (fun t : List (Selection n) × Selection n × Finset (Fin r) ×
            PairMatrix F r n => (insert i s :: t.1, t.2)) he
        · rw [List.length_cons, show ∀ l : ℕ, m + 2*(l+1) = (m+2)+2*l by intro l; omega]
          exact hk
        · apply (Nat.add_le_add hc (Nat.mul_le_mul_right (2*r+2*(n*2)) ok.read_bound)).trans
          rw [List.length_cons, List.length_cons]
          exact le_of_eq (by ring)

end UMP.UnitPhase.Buffered
