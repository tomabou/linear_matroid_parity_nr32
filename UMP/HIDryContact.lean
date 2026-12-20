import UMP.HIDryLength

/-!
# A length shortcut for the primary contact in a wave

The work component here is the existing Gaussian-work counter. Computing
the two lengths and the rest of the traversal still requires separate
instruction accounting.
-/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

/-- With short enough paths, go directly to scanning the remaining contacts. -/
def fastFront (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) :=
  if (t.path x).length + (t.path y).length < 4*j + 6 then
    let v := project s t x y
    (scan s t j (grid s t) v).record [v] 0
  else front s t j x y

/-- A proof-side expression for the Gaussian work skipped on the first contact. -/
def savedWork (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) :=
  if (t.path x).length + (t.path y).length < 4*j + 6 then
    (validate s t (project s t x y)).2
  else 0

def Wave.charge (w : Wave n) (d : ℕ) := {w with work := w.work + d}

theorem fastFront_eq (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    front s t j x y = (fastFront s t j x y).charge (savedWork s t j x y) := by
  unfold fastFront savedWork
  split
  · next short =>
    have ok : (validate s t (project s t x y)).1 = true :=
      (validate_eq hs bound hit).trans (rankTest_iff.mpr (short_path_gain hs bound hit short).1.1)
    simp [front,ok,Wave.charge,Wave.record]
  · rfl

def fastCollect (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) :=
  let w := fastFront s t j x y
  if skip r j w.last then w else
    let q := repair s t j (restored s w.last t) (parents s t j) (centers s j) w.last
    w.join (q.debit (grid s t).length)

theorem fastCollect_eq (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    collect s t j x y = (fastCollect s t j x y).charge (savedWork s t j x y) := by
  rw [collect,fastCollect,fastFront_eq hs bound hit]
  dsimp only [Wave.charge]
  by_cases sk : skip r j (fastFront s t j x y).last = true <;>
    simp [sk,Wave.join,add_right_comm]

theorem fastCollect_spec (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Valid A j s (3*(2*n)*r+n+1) (fastCollect s t j x y) := by
  have q := collect_spec hs bound hit
  rw [fastCollect_eq hs bound hit] at q
  exact ⟨q.steps,q.size,(Nat.le_add_right _ _).trans q.bound⟩

theorem fastCollect_first (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (short : (t.path x).length + (t.path y).length < 4*j + 6) :
    (fastCollect s t j x y).path.head? = some (project s t x y) ∧
    Shortest A s (project s t x y) := by
  refine ⟨?_,short_path_gain hs bound hit short⟩
  unfold fastCollect
  dsimp only
  split <;> simp [fastFront,short,Wave.join,Wave.record]

theorem dry.on_path (h : dry A s k) :
    ∃ t j x y, (execute A s (2*n+r) k).1 = .hit t j x y ∧
      4*j+6 ≤ (t.path x).length + (t.path y).length ∧
      ¬ Independent A (project s t x y) ∧
      ∃ e ∈ t.dummy, e.1 ≠ e.2 ∧
        (e.1 ∈ t.path x ∧ e.2 ∈ t.path x ∨ e.1 ∈ t.path y ∧ e.2 ∈ t.path y) := by
  obtain ⟨t,j,x,y,hit,_,bad,_⟩ := h.obstruction
  exact ⟨t,j,x,y,hit,dirty_length h.1 (Nat.le_add_right _ _) hit bad,bad,
    dirty_pair h.1 (Nat.le_add_right _ _) hit bad⟩

end UMP.HI.Bulk
