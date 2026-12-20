import UMP.WallFiberLoad

/-! # Running all compressed panels with cached representative tables -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeTransfer TreeTransfer.Twins Finset

variable {F K : Type} [Field F] [DecidableEq F] [DecidableEq K] [Hashable K]
    {m : ℕ} (key : Position m → K) (M : Matrix (Position m) (Position m) F)
    (g : Position m → ℕ) (h : ℕ) (live : ℕ → Position m → Bool)
    (arcs : ℕ → List (K × K))

namespace Fold
variable (allow mask : Position m → Bool) (B : Position m → Position m → F)
    (es : List (K × K))

def loadedIndexed (l : LayerEdges m) :=
  let b := index key allow mask B es
  let o := loadedWith key (rowKey key allow mask) B mask b.rows b.cols l
  (o,b.work)

theorem loadedIndexed_eq
    (cov : ∀ y x, B y x ≠ 0 → allow y = true ∧ (key (swap y),key x) ∈ es)
    (l : LayerEdges m) :
    loadedIndexed key allow mask B es l = runIndexed key allow mask B es l := by
  obtain ⟨rows,cols,_⟩ := index_spec key allow mask B es cov
  refine Prod.ext ?_ rfl
  simp only [loadedIndexed,loadedWith_eq,rows,cols]
  exact (runLinked_eq key (rowKey key allow mask) B mask l).trans (runIndexed_spec key allow mask B es cov l).1.symm

end Fold

def cachedIndexedBook : ℕ → (Pages m × ℕ) × ℕ
  | 0 => (([(center g h,[])],0),0)
  | i+1 =>
    let old := cachedIndexedBook i
    let f := h+1+i
    let z := Fold.loadedIndexed key (Fold.allowed g h f) (live f) (panel M g h f)
      (arcs i) (current old.1.1)
    let out := z.1.2.2
    (((Twins.pairs out,oriented out) :: old.1.1,old.1.2 + (z.1.1+z.1.2.1)),old.2+z.2)

theorem cachedIndexedBook_eq (l : ℕ)
    (covered : ∀ i < l, ∀ y x, panel M g h (h+1+i) y x ≠ 0 →
      (key (swap y),key x) ∈ arcs i) :
    cachedIndexedBook key M g h live arcs l = indexedBook key M g h live arcs l := by
  induction l with
  | zero => rfl
  | succ i ih =>
    let f := h+1+i
    have cov (y x : Position m) (nz : panel M g h f y x ≠ 0) :
        Fold.allowed g h f y = true ∧ (key (swap y),key x) ∈ arcs i := by
      refine ⟨?_,covered i (Nat.lt_succ_self i) y x nz⟩
      unfold panel at nz
      split at nz
      · exact decide_eq_true (by assumption)
      · exact (nz rfl).elim
    rw [cachedIndexedBook,indexedBook,ih (fun t lt => covered t (Nat.lt_succ_of_lt lt))]
    have eq := Fold.loadedIndexed_eq key _ (live f) _ _ cov
    dsimp only [f] at eq ⊢
    rw [eq]

end UMP.Shell.Chain.Probe.Sweep

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Probe.Sweep
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {k : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

attribute [local instance] fiberEq fiberHash

section
variable (s Z t j H prev ps)

def cachedIndexedBook (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :=
  let ys := table s Z t j H prev
  let M := ordinaryTable s Z t j H ps ys
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  Probe.Sweep.cachedIndexedBook (foldKey s Z t j H prev) M g (t.tick H) live
    (foldArcs s Z t j H prev l) l

end

theorem cachedIndexedBook_eq (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :
    cachedIndexedBook s Z t j H prev (ds.map Step2.pivot) live l =
      indexedBook s Z t j H prev (ds.map Step2.pivot) live l :=
  Probe.Sweep.cachedIndexedBook_eq _ _ _ _ live _ l
    (fun _ hi => foldArcs_hit h good bound hit cut valid hi)

end UMP.HI.PhaseLink.Reduced.Static.Join
