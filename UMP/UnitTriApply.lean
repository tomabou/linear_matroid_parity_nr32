import UMP.CostSets
import UMP.ThreePanelSweep

/-! # Replay all length-three hits on two direct-address masks

Scatter each initial set once. Each hit clears one old label, sets two new
labels and clears two singletons. The two output lists are made in range
order, so conversion to finite sets needs no duplicate-elimination pass.
Even a sequence with duplicate updates agrees with the reference fold.
-/

namespace UMP.Dictionary.Three.Batch.Indexed
open CostSets Finset

variable {n r : ℕ} {s : Selection n} {Z : Finset (Fin r)}

private def collect (a : Vector Bool n) : Finset (Fin n) × Trace :=
  let keep := fun i : Fin n => a[i.val]
  let ids := List.finRange n
  let out : Finset (Fin n) := ⟨↑(ids.filter keep), (List.nodup_finRange n).filter keep⟩
  (out, .test :: (ids.map fun i =>
    if keep i then [.test,.step,.read,.test,.write,.step]
    else [.test,.step,.read,.test]).flatten)

private theorem collect_le (a : Vector Bool n) : (collect a).2.length ≤ 6*n+1 := by
  have aux (xs : List (Fin n)) :
      ((xs.map fun i => if a[i.val] then
        ([.test,.step,.read,.test,.write,.step] : Trace)
        else [.test,.step,.read,.test]).flatten).length ≤ 6*xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      cases h : a[i.val] <;> simp only [List.map_cons,h,Bool.false_eq_true,
        ↓reduceIte,List.flatten_cons,List.length_append,List.length_cons,List.length_nil] <;> omega
  simpa only [collect,List.length_cons,List.length_finRange] using
    Nat.add_le_add_right (aux (List.finRange n)) 1

private theorem collect_mem (a : Vector Bool n) (i : Fin n) :
    i ∈ (collect a).1 ↔ a[i.val] = true := by
  change i ∈ (List.finRange n).filter (fun j => a[j.val]) ↔ _
  simp

private theorem collect_start (t : Finset (Fin n)) :
    (collect (scatterSet t).1).1 = t := by
  ext i
  simp [collect_mem, scatterSet_bit]

private theorem put (a : Vector Bool n) (i : Fin n) :
    (collect (a.set i.val true)).1 = insert i (collect a).1 := by
  ext j
  by_cases h : i = j
  · subst i; simp [collect_mem]
  · have ne : i.val ≠ j.val := mt Fin.ext h
    simp [collect_mem, ne, Ne.symm h]

private theorem remove (a : Vector Bool n) (i : Fin n) :
    (collect (a.set i.val false)).1 = (collect a).1.erase i := by
  ext j
  by_cases h : i = j
  · subst i; simp [collect_mem]
  · have ne : i.val ≠ j.val := mt Fin.ext h
    simp [collect_mem, ne, Ne.symm h]

/-- A loop guard and advance, then five label reads and five slot writes. -/
private def replay (a : Vector Bool n) (b : Vector Bool r) :
    List (Hit s Z) → (Vector Bool n × Vector Bool r) × ℕ
  | [] => ((a,b),1)
  | p::ps =>
    let a' := ((a.set p.1.1.1.val.val false).set p.2.1.2.val.val true).set p.2.1.1.val.val true
    let b' := (b.set p.2.2.1.1.val.val false).set p.2.2.1.2.val.val false
    let z := replay a' b' ps
    (z.1,1+1+5+5+z.2)

private theorem replay_spec (a : Vector Bool n) (b : Vector Bool r) (ps : List (Hit s Z)) :
    let z := replay a b ps
    ((collect z.1.1).1,(collect z.1.2).1) =
      ps.foldl applyHit ((collect a).1,(collect b).1) ∧
    z.2 = 12*ps.length+1 := by
  induction ps generalizing a b with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    dsimp only [replay,List.foldl_cons,List.length_cons]
    rw [(ih _ _).1,(ih _ _).2,put,put,remove,remove,remove]
    refine ⟨?_, by omega⟩
    congr 1
    apply Prod.ext
    · rfl
    · ext i
      simp [applyHit, Batch.drop]
      tauto

def indexedApply (s : Selection n) (Z : Finset (Fin r)) (ps : List (Hit s Z)) :
    (Selection n × Finset (Fin r)) × ℕ :=
  let a := scatterSet s
  let b := scatterSet Z
  let z := replay a.1 b.1 ps
  let t := collect z.1.1
  let w := collect z.1.2
  ((t.1,w.1),a.2.length + b.2.length + z.2 + t.2.length + w.2.length)

theorem indexedApply_spec (s : Selection n) (Z : Finset (Fin r)) (ps : List (Hit s Z)) :
    (indexedApply s Z ps).1 = ps.foldl applyHit (s,Z) ∧
    (indexedApply s Z ps).2 ≤ 200*(n+r+ps.length+1) := by
  let z := replay (scatterSet s).1 (scatterSet Z).1 ps
  have h := replay_spec (scatterSet s).1 (scatterSet Z).1 ps
  constructor
  · simp only [indexedApply,h.1,collect_start]
  · have ha := scatterSet_le s
    have hb := scatterSet_le Z
    have ht := collect_le z.1.1
    have hw := collect_le z.1.2
    dsimp only [z] at ht hw
    simp only [indexedApply,h.2]
    omega

end UMP.Dictionary.Three.Batch.Indexed
