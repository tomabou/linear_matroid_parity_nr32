import UMP.WallFiberNames
import UMP.WallFoldRun

/-! # Sparse support lists for a retained compressed transfer -/
namespace UMP.Shell.Chain.Probe.Sweep.Fold
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
set_option synthInstance.maxSize 4096
variable {F K : Type} [Field F] [DecidableEq F] [DecidableEq K] [Hashable K]
    {m : ℕ} (key : Position m → K) (allow live : Position m → Bool)
    (B : Position m → Position m → F) (es : List (K × K))

/-- Hash by the key itself for the builder. This avoids locating the
first position of a name whenever a bucket is consulted. -/
@[instance_reducible] def hashKey : Hashable (Idx key) where
  hash x := hash x.val

def index :=
  let rk := rowKey key allow live
  letI : Hashable (Idx key) := hashKey key
  letI : Hashable (Idx rk) := hashKey rk
  let left := firstCopy rk
  let right := firstCopy key
  Fiber.build (fun y x => B (left y) (right x)) (fun y => y.val.1)
    (fun x => x.val) (fun y => y.val.2.2) (fun y => y.val.2.1)
    (fun _ => true) (fastKeys rk) (fastKeys key) es

theorem index_spec
    (cov : ∀ y x, B y x ≠ 0 → allow y = true ∧ (key (swap y),key x) ∈ es) :
    let rk := rowKey key allow live
    let b := index key allow live B es
    let A := table key rk B
    b.rows = byRow A (keys key) ∧
    b.cols = (fun x => (keys rk).filter fun y => decide (A y x ≠ 0)) ∧
    b.work ≤ 6*(2*m+2) + 24*es.length ∧
    ((keys rk).map (fun y => (b.rows y).length)).sum ≤ 2*es.length ∧
    ((keys key).map (fun x => (b.cols x).length)).sum ≤ 2*es.length := by
  let rk := rowKey key allow live
  let : Hashable (Idx key) := hashKey key
  let : Hashable (Idx rk) := hashKey rk
  have ir : ∀ y z : Idx rk, y.val.2.1 = true → z.val.2.1 = true →
      y.val.1 = z.val.1 → y.val.2.2 = z.val.2.2 → y = z :=
    fun _ _ a b e f => Subtype.ext (Prod.ext e (Prod.ext (a.trans b.symm) f))
  have ic : ∀ x z : Idx key, true = true → true = true → x.val = z.val → x = z :=
    fun _ _ _ _ e => Subtype.ext e
  have use (y : Idx rk) (x : Idx key) (nz : table key rk B y x ≠ 0) :
      y.val.2.1 = true ∧ true = true ∧ (y.val.1,x.val) ∈ es := by
    obtain ⟨hit,mem⟩ := cov _ _ nz
    rw [← pick_val rk y,← pick_val key x]
    exact ⟨hit,rfl,mem⟩
  have spec := Fiber.build_spec (table key rk B) (fun y => y.val.1)
    (fun x => x.val) (fun y => y.val.2.2) (fun y => y.val.2.1)
    (fun _ => true) (keys rk) (keys key) es (distinct_keys rk) (distinct_keys key)
    (all_keys rk) (all_keys key) ir ic use
  have len : (positions m).length = 2*m+2 := by simp [positions]; omega
  have r := count_keys rk
  have c := count_keys key
  simp only [index,firstCopy_eq,fastKeys_eq]
  exact ⟨spec.1,spec.2.1,spec.2.2.1.trans (by omega),spec.2.2.2⟩

def runIndexed (l : LayerEdges m) :=
  let b := index key allow live B es
  let o := runWith key (rowKey key allow live) B live b.rows b.cols l
  (o,b.work)

theorem runIndexed_spec
    (cov : ∀ y x, B y x ≠ 0 → allow y = true ∧ (key (swap y),key x) ∈ es)
    (l : LayerEdges m) :
    let z := runIndexed key allow live B es l
    z.1 = run key (rowKey key allow live) B live l ∧
      z.2 ≤ 6*(2*m+2)+24*es.length := by
  obtain ⟨rows,cols,cost,_⟩ := index_spec key allow live B es cov
  refine ⟨?_,cost⟩
  simp only [runIndexed,rows,cols]
  rfl

end UMP.Shell.Chain.Probe.Sweep.Fold
