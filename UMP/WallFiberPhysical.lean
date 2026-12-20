import UMP.WallFiberAddress

/-! # Array-backed duplicate removal throughout the compressed sweep

All four scatter passes use slots from the first physical representatives.
The final row and column dictionaries keep their exact order. The reference
event score is preserved. A separate theorem charges the temporary bucket
slots, candidate insertions and visits made during duplicate elimination.
-/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeTransfer TreeTransfer.Twins Finset

variable {F K : Type} [Field F] [DecidableEq F] [DecidableEq K] [Hashable K]
    {m : ℕ} (key : Position m → K) (M : Matrix (Position m) (Position m) F)
    (g : Position m → ℕ) (h : ℕ) (live : ℕ → Position m → Bool)
    (arcs : ℕ → List (K × K))

namespace Fold
variable (allow mask : Position m → Bool) (B : Position m → Position m → F)
    (es : List (K × K))

def directIndex :=
  let rk := rowKey key allow mask
  let left := firstCopy rk
  let right := firstCopy key
  Fiber.buildDirect (fastKeys rk) (fastKeys key) (physicalID rk) (physicalID key)
    (fun y x => B (left y) (right x)) (fun y => y.val.1)
    (fun x => x.val) (fun y => y.val.2.2) (fun y => y.val.2.1)
    (fun _ => true) es

theorem directIndex_eq :
    directIndex key allow mask B es = index key allow mask B es := by
  unfold directIndex
  let rk := rowKey key allow mask
  let : Hashable (Idx key) := hashKey key
  let : Hashable (Idx rk) := hashKey rk
  have d := Fiber.buildDirect_eq (fastKeys rk) (fastKeys key) (physicalID rk) (physicalID key)
    (fun y x => B (firstCopy rk y) (firstCopy key x)) (fun y => y.val.1)
    (fun x => x.val) (fun y => y.val.2.2) (fun y => y.val.2.1)
    (fun _ => true) es (by rw [fastKeys_eq]; exact distinct_keys _)
    (by rw [fastKeys_eq]; exact distinct_keys _)
    (by rw [fastKeys_eq]; exact all_keys _) (by rw [fastKeys_eq]; exact all_keys _)
    (physicalID_inj rk) (physicalID_inj key)
  exact d

def directIndexed (l : LayerEdges m) :=
  let b := directIndex key allow mask B es
  let o := loadedWith key (rowKey key allow mask) B mask b.rows b.cols l
  (o,b.work)

theorem directIndexed_eq (l : LayerEdges m) :
    directIndexed key allow mask B es l = loadedIndexed key allow mask B es l := by
  simp only [directIndexed,directIndex_eq,loadedIndexed]

/-- The two calls to ready each allocate two bucket arrays and one
output array. Each call scatters the raw candidates, visits those entries,
scatters the intermediate stream and projects and squeezes that stream. -/
def scatterSlots :=
  let rk := rowKey key allow mask
  let rs := fastKeys rk
  let cs := fastKeys key
  let r := physicalID rk
  let c := physicalID key
  let raw := Fiber.hits (fun y x => B (firstCopy rk y) (firstCopy key x))
    (fun y => y.val.1) (fun x => x.val) (fun y => y.val.2.2) (fun y => y.val.2.1)
    (fun _ => true) rs cs es
  let u := rs.flatMap fun x => (Fiber.directRead r raw x).map fun y => (y,x)
  let v := cs.flatMap fun x => (Fiber.directRead c (raw.map Prod.swap) x).map fun y => (y,x)
  6*(2*m+2) + 4*raw.length + 3*(u.length+v.length)

theorem scatterSlots_le :
    scatterSlots key allow mask B es ≤ 6*(2*m+2)+20*es.length := by
  let rk := rowKey key allow mask
  have r := Fiber.ordered_size (keys rk) (distinct_keys _) (all_keys _)
    (physicalID rk) (physicalID_inj rk) (C := Idx key)
  have c := Fiber.ordered_size (keys key) (distinct_keys _) (all_keys _)
    (physicalID key) (physicalID_inj key) (C := Idx rk)
  simp only [scatterSlots,fastKeys_eq]
  rw [r,c,List.length_map]
  have count := Fiber.hits_le (fun y x => B (firstCopy rk y) (firstCopy key x))
    (fun y => y.val.1) (fun x => x.val) (fun y => y.val.2.2) (fun y => y.val.2.1)
    (fun _ => true) (keys rk) (keys key) es
  unfold rk at count
  omega
end Fold

def directIndexedBook : ℕ → (Pages m × ℕ) × ℕ
  | 0 => (([(center g h,[])],0),0)
  | i+1 =>
    let old := directIndexedBook i
    let f := h+1+i
    let z := Fold.directIndexed key (Fold.allowed g h f) (live f) (panel M g h f)
      (arcs i) (current old.1.1)
    let out := z.1.2.2
    (((Twins.pairs out,oriented out) :: old.1.1,old.1.2 + (z.1.1+z.1.2.1)),old.2+z.2)

theorem directIndexedBook_eq (l : ℕ) :
    directIndexedBook key M g h live arcs l = cachedIndexedBook key M g h live arcs l := by
  induction l with
  | zero => rfl
  | succ i ih =>
    rw [directIndexedBook,cachedIndexedBook,ih]
    simp only [Fold.directIndexed_eq]

theorem scatterSlots_le (l : ℕ) :
    (∑ i ∈ range l, let f := h+1+i
      Fold.scatterSlots key (Fold.allowed g h f) (live f) (panel M g h f) (arcs i)) ≤
      6*l*(2*m+2) + 20*(∑ i ∈ range l, (arcs i).length) := by
  refine (sum_le_sum (s := range l)
    (g := fun i => 6*(2*m+2) + 20*(arcs i).length)
    (fun _ _ => Fold.scatterSlots_le _ _ _ _ _)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum]
  exact le_of_eq (by ring)

end UMP.Shell.Chain.Probe.Sweep
