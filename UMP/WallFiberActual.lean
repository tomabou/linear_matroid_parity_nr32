import UMP.WallFiberPhysical
import UMP.WallFiberCost

/-! # Direct scatter and filtered columns on the actual upper panels

Each directed descriptor enters at most one bucket of the stream. The
equalities include the candidate order, the witness order and both
counters. The upper charge additionally pays for the direct arrays.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Probe.Sweep Stream.Bands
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

def directIndexedBook (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :=
  let ys := table s Z t j H prev
  let M := ordinaryTable s Z t j H ps ys
  let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
  Probe.Sweep.directIndexedBook (foldKey s Z t j H prev) M g (t.tick H) live
    (foldArcs s Z t j H prev l) l

theorem directIndexedBook_eq (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :
    directIndexedBook s Z t j H prev ps live l =
      cachedIndexedBook s Z t j H prev ps live l :=
  Probe.Sweep.directIndexedBook_eq _ _ _ _ live _ l

/-- Add two first-copy dictionaries for the physical addresses to the
six slot arrays, and the two stable duplicate-removal passes. -/
def directWarmCost (l : ℕ) :=
  let f := Stream.frame s Z t j H prev
  warmCost s Z t j H prev l +
    (12*l*(2*(table s Z t j H prev).length+2) +
      40*(f.pairs.length+f.spokes.length+f.links.length))

omit [DecidableEq F] in
theorem directWarmCost_le (l : ℕ) :
    directWarmCost s Z t j H prev l ≤
      100*l*(2*(table s Z t j H prev).length+2) +
      100*(arcs (Stream.frame s Z t j H prev)).length := by
  let v := 2*(table s Z t j H prev).length+2
  have hv : 37*l*v + 12*l*v ≤ 100*l*v := by
    rw [← Nat.add_mul,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  simp only [directWarmCost,warmCost,arcs_length]
  unfold v at hv
  omega
end

theorem directWarmVisits_le (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :
    let ys := table s Z t j H prev
    let M := ordinaryTable s Z t j H (ds.map Step2.pivot) ys
    let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
    let key := foldKey s Z t j H prev
    let es := foldArcs s Z t j H prev l
    Probe.Sweep.warmVisits key M g (t.tick H) live es l +
      (∑ i ∈ range l, let f := t.tick H+1+i
        let rk := Fold.rowKey key (Fold.allowed g (t.tick H) f) (live f)
        Fold.copyVisits key + Fold.copyVisits rk +
          Fold.scatterSlots key (Fold.allowed g (t.tick H) f) (live f) (panel M g (t.tick H) f)
            (es i)) ≤ directWarmCost s Z t j H prev l := by
  intro ys M g key es
  have price := Probe.Sweep.scatterSlots_le key M g (t.tick H) live es l
  refine Nat.add_le_add (warmVisits_le h good bound hit cut valid live l) ?_
  have total := foldArcs_length s Z t j H prev l
  change (∑ i ∈ range l, (es i).length) ≤ _ at total
  simp only [Fold.copyVisits_eq,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  refine (Nat.add_le_add le_rfl (price.trans
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ total)))).trans ?_
  exact le_of_eq (by ring)

end UMP.HI.PhaseLink.Reduced.Static.Join
