import UMP.WallFiber
import UMP.WallFoldGroup

/-! # Ordered names and first representatives by dictionary scans

The quotient list uses the last copy of every name. Its representative
is the first physical copy. These two order conventions are independent. -/
namespace UMP.Shell.Chain.Probe.Sweep.Fold

variable {m : ℕ} {K : Type} [DecidableEq K] [Hashable K]

def retain : List K → Std.HashSet K × List K
  | [] => (∅,[])
  | x::xs =>
    let z := retain xs
    if z.1.contains x then z else (z.1.insert x, x::z.2)

theorem retain_spec (xs : List K) :
    (∀ y, y ∈ (retain xs).1 ↔ y ∈ xs) ∧ (retain xs).2 = xs.dedup := by
  induction xs with
  | nil => simp [retain]
  | cons x xs ih =>
    rw [retain,List.dedup_cons]
    by_cases q : x ∈ xs
    · have a := (ih.1 x).mpr q
      rw [ite_eq_left (Std.HashSet.contains_iff_mem.mpr a),ite_eq_left q]
      refine ⟨?_,ih.2⟩
      intro y
      rw [ih.1,List.mem_cons]
      exact ⟨Or.inr,fun e => e.elim (fun h => h.symm ▸ q) id⟩
    · have a := mt (ih.1 x).mp q
      rw [ite_eq_right (mt Std.HashSet.contains_iff_mem.mp a),ite_eq_right q]
      refine ⟨?_,congrArg (x :: ·) ih.2⟩
      intro y
      simp only [Std.HashSet.mem_insert,beq_iff_eq,ih.1,List.mem_cons]
      rw [eq_comm]

variable (key : Position m → K)

def fastKeys : List (Idx key) :=
  let z := (positions m).map key
  (retain z).2.attachWith (fun y => y ∈ names key)
    (by intro y hy; unfold names; rw [← (retain_spec z).2]; exact hy)

theorem fastKeys_eq : fastKeys key = keys key := by
  unfold fastKeys keys
  exact List.attachWith_congr (retain_spec _).2

def firstCopy :=
  let d := Fiber.read ((positions m).map fun y => (key y,y))
  fun x : Idx key => (d x.val).head?.getD (anchor _)

theorem firstCopy_eq : firstCopy key = pick key := by
  have eq (u : K) (l : List (Position m)) :
      (Fiber.read (l.map fun y => (key y,y)) u).head? =
        l.find? (fun i => decide (key i = u)) := by
    induction l with
    | nil => simp [Fiber.read_nil]
    | cons x xs ih =>
      by_cases e : key x = u <;> simp [Fiber.read_cons,e,ih]
  funext x
  simp [firstCopy,pick,eq]

end UMP.Shell.Chain.Probe.Sweep.Fold
