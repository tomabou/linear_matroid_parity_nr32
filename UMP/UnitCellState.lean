import UMP.UnitCellFlow
import UMP.UnitCellScan

/-!
# The live HI state, with two buffer references and one reusable mark area

All other components are the original scalar desk and the three linear
lists. The buffer position records the length of the initialized prefix.
The realization relation is required both on ordinary returns and on
the first hit, with the same hit indices in the two executions.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open HI.Meter
abbrev Mem (n r N : ℕ) (F : Type) := Memory (Site n r N) F
variable {T : Stored.Packed F s Z} {m : Mem n r N F} {b : Buffers F} {u : Array Bool}

structure Live (n r N : ℕ) (F : Type) where
  desk : Desk (Site n r N)
  buf : Buffers F
  pos : ℕ
  marks : Array Bool
  lanes : Lanes (Site n r N)
  log : List (Step2 (Site n r N) × Site n r N)
  book : List (Page (Site n r N))

def blank : Code F ℕ (Array Bool) := .tab .arg (.bit false)

theorem blank_spec (N : ℕ) :
    let z := blank.run A (width n r N)
    Clear n r N z.1 ∧ z.2 ≤ 3+4*width n r N := by
  simp only [blank,Code.run,build]
  constructor
  · intro x
    simp [show wallID x < width n r N from wallID_lt x]
  · simp [Finset.sum_const,smul_eq_mul,Nat.mul_comm]; omega

def free (l : Live n r N F) := l.buf.2.size-l.pos

def layout (m : Mem n r N F) (b : Buffers F) (u : Array Bool) : Live n r N F :=
  ⟨m.desk,b,m.grid.cells.size,u,m.lanes,m.log,m.book⟩

inductive At (T : Stored.Packed F s Z) :
    Live n r N F → Mem n r N F → Prop where
  | state {m : Mem n r N F} {b : Buffers F} {u : Array Bool} :
      Image m.grid b → m.grid.base = origin T N → Clear n r N u →
      At T (layout m b u) m

abbrev Linked (T : Stored.Packed F s Z) :=
  @Accounts (Live n r N F) (Mem n r N F) (Site n r N) (At T) free

abbrev Sim (T : Stored.Packed F s Z) :=
  @Refines (Live n r N F) (Mem n r N F) (Site n r N) (At T) free

omit [Field F] [DecidableEq F] in
theorem Image.enough {g : Grid (Site n r N) F} (h : Image g b) :
    g.cells.size ≤ b.2.size := by
  obtain ⟨u,q,e,_⟩ := h.represented
  rw [← e]
  exact q.limit

omit [DecidableEq F] in
theorem At.desk {x : Live n r N F} (h : At T x m) : x.desk = m.desk := by cases h; rfl

omit [Field F] [DecidableEq F] in
theorem At.left (rep : Image m.grid b) {k : ℕ} (h : k ≤ free (layout m b u)) :
    m.grid.cells.size+k ≤ b.2.size := by
  have := rep.enough
  change k ≤ b.2.size-m.grid.cells.size at h
  omega

omit [DecidableEq F] in
theorem At.saved (p : UnitSearch.Input (Site n r N)) :
    Sim (N:=N) T
      (fun x => (.done {x with book := page x.desk p.vertices :: x.book},40+220*p.width))
      (save p) := by
  intro x y z _
  cases z with
  | state rep init clear =>
    exact ⟨.done (.state (m:={y with book := page y.desk p.vertices :: y.book}) rep init clear),le_rfl,Nat.le_add_right _ _⟩

end UMP.UnitCost.ProbeCell
