import UMP.CostSets
import UMP.HIWallExchange

/-!
# Packing the restored rows

A panel returns its numerical array and its row-label array. Use the
already enumerated old rows to locate each requested label exactly once,
then copy that row. Mask construction and inactive output slots are
included. The input arrays here are the *outputs* of the panel computation.
-/

namespace UMP.Stored.Repack
open CostSets CostSets.Op Dictionary Dictionary.Three Panels.Exec Finset
variable {F : Type} [Field F] {r n : ℕ} {s t : Selection n}
    {Z W : Finset (Fin r)}

/-- Bounded row and column address computations in the indexed panel
output. Include tag and endpoint tests, doubling and offset arithmetic,
inverse index loads and bounds checks before the scalar load. -/
private def rowLookup : Trace :=
  [.test,.test,.step,.step,.step,.read,.test,.read,.test,.test,.test]

private def scalarLookup : Trace :=
  [.test,.test,.step,.step,.step,.read,.test,.test,.step,.step,.read,.test,.read,.read,.test]

/-- Looking up a label uses a tag comparison, an index comparison and
possibly an endpoint comparison. Count all three, even on an early mismatch. -/
def search (src : Index s Z → Option (Fin n × Bool)) (k : Index t W) :
    List (Index s Z) → Option (Index s Z) × Trace
  | [] => (none,[test])
  | i :: xs =>
    let front := [test,Op.read,step] ++ rowLookup ++ [test,test,test,test]
    if current src i = label k then (some i,front)
    else
      let rest := search src k xs
      (rest.1, front ++ rest.2)

theorem search_spec (src : Index s Z → Option (Fin n × Bool)) (k : Index t W)
    (xs : List (Index s Z)) :
    (search src k xs).1 = xs.find? (fun i => decide (current src i = label k)) ∧
    (search src k xs).2.length ≤ 18*xs.length+1 := by
  induction xs with
  | nil => simp [search]
  | cons i xs ih =>
    by_cases h : current src i = label k
    · simp [search,rowLookup,h]; omega
    · simp [search,rowLookup,h,ih.1]
      omega

/-- Index loop over the columns. Output cells contain two separately
charged scalar locations. A missing row is filled with zero. -/
def copy (row : Option (Fin n × Bool → F)) : Line F n × ℕ :=
  let a := Vector.ofFn fun i : Fin n =>
    match row with
    | some f => ((f (i,false), f (i,true)), [test,step,test] ++ scalarLookup ++ [write] ++ scalarLookup ++ [write])
    | none => ((0,0), [test,step,test,write,write])
  (a.map Prod.fst, [test].length + ∑ i : Fin n, (a[i.val]).2.length)

theorem copy_spec (row : Option (Fin n × Bool → F)) :
    (copy row).1 = line (row.getD (fun _ => 0)) ∧ (copy row).2 ≤ 35*n+1 := by
  cases row <;> constructor
  · ext i h <;> simp [copy,line]
  · simp [copy]; omega
  · ext i h <;> simp [copy,line]
  · simp [copy,scalarLookup]; omega

abbrev Table (s : Selection n) (Z : Finset (Fin r)) (F : Type) :=
  Option (Output (Index s Z) (Fin n × Bool) F)

def fetch (xs : List (Index s Z)) (z : Table s Z F) (k : Index t W) : Line F n × ℕ :=
  match z with
  | none =>
    let a := copy (n := n) (F := F) none
    (a.1,[test].length+a.2)
  | some (M,src) =>
    let found := search src k xs
    let a := copy (found.1.map M)
    (a.1,[test,test].length + found.2.length + a.2)

theorem fetch_le (xs : List (Index s Z)) (z : Table s Z F) (k : Index t W) :
    (fetch xs z k).2 ≤ 18*xs.length + 35*n+4 := by
  rcases z with _|⟨M,src⟩
  · have h := (copy_spec (F := F) (n := n) none).2
    simp only [fetch,List.length_cons,List.length_nil]
    omega
  · have h := (copy_spec ((search src k xs).1.map M)).2
    have b := (search_spec src k xs).2
    simp only [fetch,List.length_cons,List.length_nil]
    omega

theorem fetch_eq (M : Data s Z F) (src : Index s Z → Option (Fin n × Bool)) (k : Index t W) :
    (fetch (rows s ∅ Z ∅) (some (M,src)) k).1 =
      match locate src k with
      | none => line (fun _ => 0)
      | some i => line (M i) := by
  simp only [fetch,(copy_spec _).1,(search_spec _ _ _).1]
  rw [← locate]
  cases locate src k <;> rfl

/-- Enumerate an output array from its mask. No fetch takes place at an
inactive slot. Both the data projection and the cost projection are of
the same vector of loop results. -/
private def slots {X : Type} (u : Finset (Fin n)) (get : ↥u → X × ℕ) :
    Vector (Option X) n × ℕ :=
  let m := scatterSet u
  let a := Vector.ofFn fun i : Fin n =>
    if h : m.1[i.val] = true then
      let y := get ⟨i,(scatterSet_bit u i).mp h⟩
      (some y.1,[test,step,Op.read,test,write].length + y.2)
    else (none,[test,step,Op.read,test,write].length)
  (a.map Prod.fst, m.2.length + [test].length + ∑ i : Fin n, (a[i.val]).2)

private theorem slots_eq {X : Type} (u : Finset (Fin n)) (get : ↥u → X × ℕ) :
    (slots u get).1 =
      Vector.ofFn fun i => if h : i ∈ u then some (get ⟨i,h⟩).1 else none := by
  ext i h
  by_cases hi : (⟨i,h⟩ : Fin n) ∈ u
  · simp [slots,hi,(scatterSet_bit u ⟨i,h⟩).mpr hi]
  · simp [slots,hi,mt (scatterSet_bit u ⟨i,h⟩).mp hi]

private theorem slots_le {X : Type} (u : Finset (Fin n)) (get : ↥u → X × ℕ)
    (b : ℕ) (bound : ∀ i, (get i).2 ≤ b) :
    (slots u get).2 ≤ 12*n+3 + u.card*b := by
  have price : (∑ i : Fin n, (5 + if i ∈ u then b else 0)) = 5*n + u.card*b := by
    rw [sum_add_distrib,← Finset.sum_filter]
    simp [Nat.mul_comm]
  refine le_trans (b := (scatterSet u).2.length + 1 +
      ∑ i : Fin n, (5 + if i ∈ u then b else 0)) ?_ ?_
  · apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ u
    · simpa [hi,(scatterSet_bit u i).mpr hi] using bound ⟨i,hi⟩
    · simp [hi, mt (scatterSet_bit u i).mp hi]
  · rw [price]
    have := scatterSet_le u
    omega

def run (t : Selection n) (W : Finset (Fin r)) (xs : List (Index s Z)) (z : Table s Z F) :
    Packed F t W × ℕ :=
  let a := slots t fun i =>
    let p := fetch (W := W) xs z (.inl (i,false))
    let q := fetch (W := W) xs z (.inl (i,true))
    ((p.1,q.1),p.2+q.2)
  let b := slots W fun j => fetch (t := t) xs z (.inr j)
  (⟨a.1,b.1⟩,a.2+b.2)

theorem run_eq (t : Selection n) (W : Finset (Fin r)) (z : Table s Z F) :
    (run t W (rows s ∅ Z ∅) z).1 = orderPack s t Z W z := by
  rcases z with _|⟨M,src⟩
  · simp only [run,slots_eq,orderPack,pack,fetch,(copy_spec _).1]
    rfl
  · simp only [run,slots_eq,orderPack,packLines,fetch_eq]
    rfl

theorem run_le (t : Selection n) (W : Finset (Fin r)) (xs : List (Index s Z)) (z : Table s Z F) :
    (run t W xs z).2 ≤ 12*(n+r)+6 + (2*t.card + W.card)*(18*xs.length + 35*n+4) := by
  let w := 18*xs.length + 35*n+4
  simp only [run]
  refine (Nat.add_le_add (slots_le _ _ (w+w) ?_) (slots_le _ _ w ?_)).trans_eq ?_
  · intro i
    exact Nat.add_le_add (fetch_le _ _ _) (fetch_le _ _ _)
  · intro i
    exact fetch_le _ _ _
  · unfold w
    ring

end UMP.Stored.Repack
