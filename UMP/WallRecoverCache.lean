import UMP.WallBandsArchive
import UMP.WallRecoverMain

/-! # Cache both support lists of a retained transfer

Physical positions index arrays directly. For a column, only rows of
the current pair of grades are inspected. For a row outside those
grades the list is empty. The two filters therefore evaluate each
ordered cell at most twice across all upper transfers. The live masks
are cached before either planner runs. The cell count here does not
include RAM instructions or the cost of evaluating the frozen table. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut Finset
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f l : ℕ}

attribute [local instance] posHash

@[macro_inline] def cells {α : Type} (v : Position m → α) : Position m → α :=
  let left := Array.ofFn fun i : Fin m => v (.inl i)
  let right := Array.ofFn fun i : Fin m => v (.inr (.inl i))
  let start := v (anchor _)
  let probe := v (test _)
  fun x => match x with
    | .inl i => left[i.val]'(by simp [left])
    | .inr (.inl i) => right[i.val]'(by simp [right])
    | .inr (.inr false) => start
    | .inr (.inr true) => probe

theorem cells_eq {α : Type} (v : Position m → α) : cells v = v := by
  funext x
  rcases x with i|i|(_|_) <;> simp [cells,anchor,test]

def assigned (g : Position m → ℕ) (h f : ℕ) (x : Position m) :=
  decide (g x = f+1 ∧ g (swap x) = 2*h+1-f)

def strip (g : Position m → ℕ) (h f : ℕ) :=
  (positions m).filter (assigned g h f)

def cachedCols (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ) (h f : ℕ) :=
  let band := strip g h f
  cells fun x => band.filter fun y => decide (M (swap y) x ≠ 0)

def cachedRows (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ) (h f : ℕ) :=
  let all := positions m
  cells fun y => if assigned g h f y then all.filter fun x => decide (M (swap y) x ≠ 0)
    else []

theorem cachedCols_eq :
    cachedCols M g h f = fun x => (positions m).filter fun y =>
      decide (panel M g h f y x ≠ 0) := by
  funext x
  rw [cachedCols,cells_eq,strip,List.filter_filter]
  apply List.filter_congr
  intro y _
  simp only [assigned,panel]
  split <;> simp_all

theorem cachedRows_eq :
    cachedRows M g h f = fun y => (positions m).filter fun x =>
      decide (panel M g h f y x ≠ 0) := by
  funext y
  rw [cachedRows,cells_eq]
  simp only [assigned,panel,decide_eq_true_eq]
  split <;> simp

def storedTransfer (B : Position m → Position m → F) (live : Position m → Bool)
    (col row : Position m → List (Position m)) (l : List (Position m × Position m)) :=
  let b := fun x (_ : Unit) => if live x then (1 : F) else 0
  let read := fun x => if q : live x then
    some (⟨x,⟨(),by simp [b,q]⟩⟩ : ActiveRows b id) else none
  let D := cells fun x => (col x).filterMap read
  let s := Planner.thin D l
  let e := s.state.es.map Prod.swap
  let o := Twins.run (singles m) live [] B b D e row (positions m)
  (s.pinnedPops+s.freePops,o.1,o.2)

def fastStep (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ) (h p : ℕ)
    (left : ℕ → List (Links (Fin m))) (f : ℕ) :=
  let b := 2*h+1-(f+1)
  let live := cells (flags M g b (left (b-p)))
  storedTransfer (panel M g h f) live (cachedCols M g h f) (cachedRows M g h f)

theorem fastStep_eq (left : ℕ → List (Links (Fin m))) :
    fastStep M g h p left = stepOn M g h p left := by
  funext i es
  dsimp only [fastStep]
  rw [cachedCols_eq,cachedRows_eq,cells_eq]
  simp only [storedTransfer,cells_eq]
  rfl

section
variable (M g h p l)

/-- A replacement for the entire shared tape. It also caches the
physical grade of every endpoint before visiting any layer. -/
def cachedShelf :=
  let grades := cells g
  let left := lower M grades h p l
  let top := p+l-(h+1)
  let run := record (center grades h) (fun n => fastStep M grades h p left (h+1+n))
  let trace := if h < p+l then run top else []
  (left,fun f => if h < f ∧ f ≤ p+l then trace.drop (top-(f-(h+1))) else run (f-(h+1)))

theorem cachedShelf_eq : cachedShelf M g h p l = shelf M g h p l := by
  simp only [cachedShelf,cells_eq,fastStep_eq]
  rfl

end

private theorem partition_size {α : Type} (xs : List α) (use : ℕ → α → Bool) (n : ℕ)
    (uniq : ∀ i < n, ∀ j < n, ∀ x, use i x = true → use j x = true → i = j) :
    (∑ i ∈ range n, (xs.filter (use i)).length) ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have add (i : ℕ) : ((x :: xs).filter (use i)).length =
        (xs.filter (use i)).length + if use i x then 1 else 0 := by
      by_cases e : use i x = true <;> simp [e]
    have one : ((range n).filter fun i => use i x).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨ri,hit⟩ := mem_filter.mp hi
      obtain ⟨rj,hit'⟩ := mem_filter.mp hj
      exact uniq i (mem_range.mp ri) j (mem_range.mp rj) x hit hit'
    simp only [add,sum_add_distrib,sum_boole,List.length_cons]
    exact Nat.add_le_add ih one

/-- A row is assigned to at most one transfer, even on malformed grades. -/
theorem strip_total (n : ℕ) :
    (∑ i ∈ range n, (strip g h (h+1+i)).length) ≤ (positions m).length := by
  apply partition_size _ (fun i => assigned g h (h+1+i))
  intro i _ j _ x hi hj
  simp only [assigned,decide_eq_true_eq] at hi hj
  omega

theorem reached_width (base : g (anchor _) = p) (pb : p ≤ 2*h+1-f) :
    (rowsAt M g h p f).length ≤ (indexed g (2*h+1-f)).length := by
  rw [rowsAt]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map]
  generalize hb : 2*h+1-f = b at *
  generalize step : b-p = d
  cases d with
  | zero =>
    have eq : b = p := by omega
    change 1 ≤ (indexed g b).length
    exact List.length_pos_of_mem ((indexed_mem g b (anchor _)).mpr (base.trans eq.symm))
  | succ d =>
    have eq : b = p+d+1 := by omega
    rw [forward,eq]
    exact List.length_filterMap_le _ _

theorem reached_total (base : g (anchor _) = p) (n : ℕ) (room : n+p ≤ h) :
    (∑ i ∈ range n, (rowsAt M g h p (h+1+i+1)).length) ≤ (positions m).length := by
  refine le_trans (b := ∑ i ∈ range n, (indexed g (2*h+1-(h+1+i+1))).length)
    (sum_le_sum fun i hi => reached_width base (by have := mem_range.mp hi; omega)) ?_
  apply partition_size _ (fun i x => g x == 2*h+1-(h+1+i+1))
  intro i ri j rj x hi hj
  rw [beq_iff_eq] at hi hj
  omega

/-- Number of matrix entries in the two support filters, together
with every candidate of the cached live-flag tests, including those
that would be skipped after an early success. -/
def cellBudget (M : Matrix (Position m) (Position m) F)
    (g : Position m → ℕ) (h p n : ℕ) :=
  ∑ i ∈ range n, ((strip g h (h+1+i)).length + (strip g h (h+1+i)).length +
      (rowsAt M g h p (h+1+i+1)).length) * (positions m).length

theorem cellBudget_le (base : g (anchor _) = p) (n : ℕ) (room : n+p ≤ h) :
    cellBudget M g h p n ≤ 3*(2*m+2)^2 := by
  rw [cellBudget,← sum_mul,sum_add_distrib,sum_add_distrib]
  have w := strip_total (g := g) (h := h) n
  have r := reached_total (M := M) base n room
  have len : (positions m).length = 2*m+2 := by simp [positions];omega
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add w w) r)) ?_
  rw [len,show (2*m+2)+(2*m+2)+(2*m+2) = 3*(2*m+2) by omega,mul_assoc,pow_two]

section
variable (M g h p l)

/-- Add every cell of the two support scans and every live query
candidate to the planner's counts as each retained layer is emitted. -/
def countedStep (left : ℕ → List (Links (Fin m))) (i : ℕ) (es : LayerEdges m) :=
  let f := h+1+i
  let b := 2*h+1-(f+1)
  let reach := (((left (b-p)).headD []).map Prod.fst).filter fun u =>
    decide (g u = b ∧ u ≠ test _)
  let r := (strip g h f).length
  let cost := (r+r+reach.length)*(positions m).length
  let z := fastStep M g h p left f es
  (z.1+cost,z.2)

theorem counted_book (n : ℕ) :
    let left := lower M g h p l
    let b := book (center g h) (countedStep M g h p left) n
    let old := book (center g h) (fun i => stepOn M g h p left (h+1+i)) n
    b = (old.1,old.2 + cellBudget M g h p n) := by
  induction n with
  | zero => simp [book,cellBudget]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [book,book,ih]
    simp only [countedStep,fastStep_eq,lower_eq,cellBudget,sum_range_succ]
    refine Prod.ext rfl ?_
    dsimp only [rowsAt,leftRows,Tape.history,List.headD]
    ac_rfl

def countedShelf :=
  let grades := cells g
  let left := lower M grades h p l
  let top := p+l-(h+1)
  let run := record (center grades h) (fun i => fastStep M grades h p left (h+1+i))
  let b := if h < p+l then book (center grades h) (countedStep M grades h p left) top
    else ([],0)
  ((left,fun f =>
    if h < f ∧ f ≤ p+l then b.1.drop (top-(f-(h+1))) else run (f-(h+1))),
    b.2 + size b.1)

theorem countedShelf_eq :
    let old := chargedShelf M g h p l
    countedShelf M g h p l = (old.1,old.2 + cellBudget M g h p (p+l-(h+1))) := by
  by_cases hi : h < p+l
  · simp only [countedShelf,cells_eq,fastStep_eq,chargedShelf,ite_eq_left hi,counted_book,makePages]
    exact Prod.ext rfl (Nat.add_right_comm _ _ _)
  · have low : p+l-(h+1) = 0 := by omega
    simp only [countedShelf,cells_eq,fastStep_eq,chargedShelf,ite_eq_right hi,low,
      cellBudget,Finset.range_zero,Finset.sum_empty,Nat.add_zero,makePages]

end

theorem countedShelf_bound (L : Layout a swap (anchor _) (test _) h p (p+l))
    (tight : Complementary (2*h+1) a M)
    (agree : ∀ x, x ≠ test _ → g x = a x) (gs : g (test _) ≤ h)
    (row : ∀ x, M (test _) x = 0) (col : ∀ x, M x (test _) = 0) :
    (countedShelf M g h p l).2 ≤
      (7+45*l)*(2*m+2) + 132*mass M + 3*(2*m+2)^2 := by
  have base : g (anchor _) = p := (agree _ (by simp [anchor,test])).trans L.anchor
  have room := L.cap
  have low := L.ph
  rw [countedShelf_eq]
  exact Nat.add_le_add (shelf_bound L tight agree gs row col)
    (cellBudget_le base _ (by omega))

end UMP.Shell.Chain.Probe.Sweep

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}

section
variable (s Z t j H prev ps)

/-- The first projection returns the same function of the requested
length. The second charges the shared upper work for the full interval. -/
def cacheRun (f : Stream.Frame n r N F) :=
  let ys := table s Z t j H prev
  let l := limit s Z t j H
  let M := memoTable s Z t j H ps ys
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  let z := Sweep.countedShelf M g (t.tick H) (beginAt s Z t j H) l
  let upper := readSweep s Z t j H prev M z.1
  let left := z.1.1 l
  let idx := prepare f l
  let out := fun k : ℕ =>
    let i := k-1
    let b := idx.get i
    if beginAt s Z t j H + (i+1) ≤ t.tick H then
      Visible.star s Z t j H prev b.positions
        (selectRoute prev ys (left.drop (l-(i+1))) b.positions)
    else upper i b.entries
  (out,z.2)

theorem cacheRun_eq (f : Stream.Frame n r N F) :
    (cacheRun s Z t j H prev ps f).1 = sharedSweep s Z t j ps H prev f := by
  simp only [cacheRun,Sweep.countedShelf_eq,Sweep.erase_chargedShelf]
  rfl

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

/-- Support filters, live masks, planner events and stored upper links.
Materializing exit supports and evaluating frozen coefficients are extra. -/
theorem cacheRun_bound (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (f : Stream.Frame n r N F) :
    let log := ds.map Step2.pivot
    let ys := table s Z t j H prev
    let v := 2*ys.length+2
    (cacheRun s Z t j H prev log f).2 ≤ (7+45*limit s Z t j H)*v +
      132 * Sweep.mass (ordinaryTable s Z t j H log ys) + 3*v^2 := by
  let log := ds.map Step2.pivot
  let ys := table s Z t j H prev
  let l := limit s Z t j H
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  let a := recoveryGrade s Z t j H l ys
  have inside : ∀ w ∈ ys, w ∈ table s Z t j H prev := fun _ m => m
  have L := recovery_layout h good bound hit cut valid inside (k := l) le_rfl
  have tight := expandedTest_complementary h good bound hit cut valid inside l 0
  rw [← ordinaryTable_eq] at tight
  have agree : ∀ u, u ≠ test _ → g u = a u := fun u ne => grade_off _ ne
  have gs : g (test _) ≤ t.tick H := by simp [g,Probe.test,recoveryGrade]
  dsimp only [cacheRun]
  rw [memoTable_eq]
  exact Sweep.countedShelf_bound L tight agree gs (ordinary_row s Z t j H log ys)
    (ordinary_col s Z t j H log ys)

end UMP.HI.PhaseLink.Reduced.Static.Join
