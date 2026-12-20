import UMP.UnitCellSchedule

/-!
# The complete HI scan with physical buffers

Only the four dictionary arrays, dimensions and requested stopping
layer are used. The two scratch arrays can start with arbitrary words.
A fresh mark area is explicitly initialized once. Its cost fits in the
linear entrance fee, together with a copy of the input references
and masks via UnitSecond.emit. Nothing depends on a hash function or on acquiring
a quadratic area of zeroes in constant time.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open HI.Meter
variable {T : Stored.Packed F s Z} {m : Mem n r N F} {b : Buffers F} {u : Array Bool}

def asMask (m : ℕ) (v : Array Bool) (x : Fin m) := v[x.val]?.getD false

theorem asMask_eq (S : Selection n) :
    asMask n (Array.ofFn fun x : Fin n => decide (x ∈ S)) = bits S := by
  funext x
  simp [bits,side_eq,asMask]

def begin (p : UnitSearch.Input (Site n r N)) (b : Buffers F) (buf : Array Bool) :
    Live n r N F :=
  ⟨Desk.start p.conf,b,0,buf,startLanes p.conf,[],[]⟩

def onInput (p : UnitSearch.Input (Site n r N)) (e : Encoded F) (k : ℕ) (b : Buffers F) :=
  let z := blank.run A p.width
  let t := pass A p k e (begin p b z.1)
  toll (z.2+590*(p.width+1)) t

def scanFrom (N k : ℕ) (e : Encoded F) (b : Buffers F) :=
  let p := shape (asMask n e.1) (asMask r e.2.1) N
  onInput A p e k b

theorem sim_start (N k : ℕ) (T : Stored.Packed F s Z) (b : Buffers F)
    (a : width n r N * width n r N ≤ b.1.size)
    (room : (machine (shape (bits s) (bits Z) N) (origin T N) k).2 ≤ b.2.size) :
    let actual := scanFrom A N k (encode s Z T) b
    let given := toll (entryFee s Z N) (machine (shape (bits s) (bits Z) N) (origin T N) k)
    Match (At T) actual.1 given.1 ∧ actual.2 + (UnitSecond.emit T).2 ≤ given.2 ∧
      b.2.size ≤ free actual.1.state + given.2 := by
  let p := shape (bits s) (bits Z) N
  let u := blank.run A (width n r N)
  let m := Memory.start p.conf (origin T N)
  obtain ⟨clear,pay⟩ := blank_spec A N
  have ok : At T (begin p b u.1) m := .state (m:=m) (start _ b a) rfl clear
  obtain ⟨state,cost,space⟩ := pass_sim (T:=T) A p k (begin p b u.1) m ok room
  have entry : u.2+590*(p.width+1)+(UnitSecond.emit T).2 ≤ entryFee s Z N := by
    change u.2 ≤ 3+4*p.width at pay
    have w : 2*n+r+2 ≤ p.width := Nat.add_le_add_left (by omega) _
    change _ ≤ _ + _ + 600*(p.width+1)
    dsimp only [UnitSecond.emit]
    omega
  have init : free (begin p b u.1) = b.2.size := rfl
  rw [init] at space
  have eq : scanFrom A N k (encode s Z T) b = onInput A p (encode s Z T) k b := by
    unfold scanFrom
    rw [show asMask n (encode s Z T).1 = bits s from asMask_eq s,
      show asMask r (encode s Z T).2.1 = bits Z from asMask_eq Z]
  rw [eq]
  exact ⟨state,(Nat.add_assoc _ _ _).trans_le (Nat.add_le_add cost entry),space.trans
    (Nat.add_le_add_left (Nat.le_add_right _ (entryFee s Z N)) _)⟩

theorem run_spec (k : ℕ) (T : Stored.Packed F s Z) (b : Buffers F)
    (a : width n r (2*n+r) * width n r (2*n+r) ≤ b.1.size)
    (room : (launch T k).2 ≤ b.2.size) :
    let actual := scanFrom A (2*n+r) k (encode s Z T) b
    let given := launch T k
    Match (At T) actual.1 given.1 ∧ actual.2 + (UnitSecond.emit T).2 ≤ given.2 ∧
      b.2.size ≤ free actual.1.state + given.2 := by
  rw [launch_eq] at room ⊢
  apply sim_start A _ _ T b a
  exact (Nat.le_add_right _ (entryFee s Z (2*n+r))).trans room

end UMP.UnitCost.ProbeCell
