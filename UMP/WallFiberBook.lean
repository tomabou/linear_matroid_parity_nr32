import UMP.WallFiberFold
import UMP.WallWireMassArcs

/-! # One metered compressed support builder for the entire upper trace

Use the physical port stream of a hit and one bucket assignment, preserving
each ordered output page. Arbitrary live masks are allowed. No assumption
about the number of copies of either endpoint is used. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeTransfer TreeTransfer.Twins Finset

variable {F K : Type} [Field F] [DecidableEq F] [DecidableEq K] [Hashable K]
    {m : ℕ} (key : Position m → K) (M : Matrix (Position m) (Position m) F)
    (g : Position m → ℕ) (h : ℕ) (live : ℕ → Position m → Bool)
    (arcs : ℕ → List (K × K))

def indexedBook : ℕ → (Pages m × ℕ) × ℕ
  | 0 => (([(center g h,[])],0),0)
  | i+1 =>
    let old := indexedBook i
    let f := h+1+i
    let z := Fold.runIndexed key (Fold.allowed g h f) (live f) (panel M g h f)
      (arcs i) (current old.1.1)
    let out := z.1.2.2
    (((Twins.pairs out,oriented out) :: old.1.1,old.1.2 + (z.1.1+z.1.2.1)),old.2+z.2)

theorem indexedBook_spec (l : ℕ)
    (covered : ∀ i < l, ∀ y x, panel M g h (h+1+i) y x ≠ 0 →
      (key (swap y),key x) ∈ arcs i) :
    let z := indexedBook key M g h live arcs l
    z.1 = book (center g h) (fun i =>
      let f := h+1+i
      Fold.run key (Fold.rowKey key (Fold.allowed g h f) (live f)) (panel M g h f) (live f)) l ∧
    z.2 ≤ 6*l*(2*m+2)+24*(∑ i ∈ range l, (arcs i).length) := by
  induction l with
  | zero => simp [indexedBook,book]
  | succ i ih =>
    obtain ⟨before,paid⟩ := ih (fun t lt => covered t (Nat.lt_succ_of_lt lt))
    let f := h+1+i
    have cov (y x : Position m) (nz : panel M g h f y x ≠ 0) :
        Fold.allowed g h f y = true ∧ (key (swap y),key x) ∈ arcs i := by
      refine ⟨?_,covered i (Nat.lt_succ_self i) y x nz⟩
      unfold panel at nz
      split at nz
      · exact decide_eq_true (by assumption)
      · exact (nz rfl).elim
    let old := indexedBook key M g h live arcs i
    obtain ⟨step,bill⟩ := Fold.runIndexed_spec key _ (live f) _ _ cov
      (current old.1.1)
    change old.1 = _ at before
    dsimp only
    rw [indexedBook]
    constructor
    · rw [book,← before]
      dsimp only [old,f] at step ⊢
      rw [step]
    · rw [sum_range_succ]
      exact (Nat.add_le_add paid bill).trans (le_of_eq (by ring))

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

local instance fiberEq : DecidableEq (Records.Port n r N F) := portEq
local instance fiberHash : Hashable (Records.Port n r N F) := ⟨fun q => hash q.grade⟩

section
variable (s Z t j H prev ps)

def indexedBook (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :=
  let ys := table s Z t j H prev
  let M := ordinaryTable s Z t j H ps ys
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  Probe.Sweep.indexedBook (foldKey s Z t j H prev) M g (t.tick H) live
    (foldArcs s Z t j H prev l) l

end

theorem indexedBook_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :
    let ys := table s Z t j H prev
    let M := ordinaryTable s Z t j H (ds.map Step2.pivot) ys
    let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
    let key := foldKey s Z t j H prev
    let z := indexedBook s Z t j H prev (ds.map Step2.pivot) live l
    let frame := Stream.frame s Z t j H prev
    z.1 = book (center g (t.tick H)) (fun i =>
      let f := t.tick H+1+i
      Fold.run key (Fold.rowKey key (Fold.allowed g (t.tick H) f) (live f))
        (panel M g (t.tick H) f) (live f)) l ∧
    z.2 ≤ 6*l*(2*ys.length+2)+
      48*(frame.pairs.length+frame.spokes.length+frame.links.length) := by
  intro ys M g key z frame
  obtain ⟨eq,paid⟩ := Probe.Sweep.indexedBook_spec key M g (t.tick H) live
    (foldArcs s Z t j H prev l) l (fun _ hi => foldArcs_hit h good bound hit cut valid hi)
  refine ⟨eq,paid.trans (Nat.add_le_add le_rfl ?_)⟩
  exact (Nat.mul_le_mul_left 24 (foldArcs_length s Z t j H prev l)).trans (by
    rw [← mul_assoc]; exact le_rfl)

end UMP.HI.PhaseLink.Reduced.Static.Join
