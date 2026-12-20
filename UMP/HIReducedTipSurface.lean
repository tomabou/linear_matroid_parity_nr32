import UMP.HIReducedTip
import UMP.HIReducedFrameBorder
import UMP.ShellBorderSurface

/-!
# Hiding internal tips on the exterior surface only

The visibility predicate uses the retained *physical* pairs. A tip
inherited across several positive cuts disappears only if the bud also
belongs to its maximal positive cut. The cofactor is formed before this
projection is applied.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 512
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

def visible (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (x : Node n r N) : Bool :=
  decide (∀ H ∈ maxima s Z t j, x ∈ H → ∀ e ∈ keptPairs s Z t j, e.1 = x → e.2 ∉ H)

theorem Contacts.visible_of_cross (c : Contacts h t j ps)
    (i : ↥(maxima s Z t j)) (hx : x ∈ i.val) (hy : y ∉ i.val)
    (edge : Adj (tightTable s Z t j ps) x y) : visible s Z t j x = true := by
  rw [visible,decide_eq_true_eq]
  intro H m inside e he eq bud
  have same : i = ⟨H,m⟩ := by_contra fun ne =>
    disjoint_left.mp (c.src.disjoint s i ⟨H,m⟩ ne) hx inside
  have hh : i.val = H := congrArg Subtype.val same
  rw [hh] at hy
  subst x
  exact (c.tight.fence H (mem_filter.mp m).1 e he inside y edge).elim hy
    (fun eq => hy (eq.symm ▸ bud))

omit [Fintype I] [DecidableEq I] in
theorem Contacts.isolated (c : Contacts h t j ps) (v : UMP.Selection n)
    (L : Frozen.Selection (Node n r N) I) :
    Cuts.Isolated (outerGate s Z t j v) L.row L.col
      (L.minor (tightTable s Z t j ps)) (visible s Z t j) := by
  intro x y nz i hx hy
  apply c.visible_of_cross i hx hy
  rcases x with x|x <;> rcases y with y|y <;> simp [Cuts.alt] at nz
  · exact .inl nz
  · exact .inr nz


variable {l : List (Gate (Node n r N))}

omit [Field F] in
theorem Ordered.cover (ord : Ordered s Z t j v l) :
    ∀ g ∈ l, ∃ i, g.H ⊆ (outerGate s Z t j v i).H := by
  intro g m
  obtain ⟨H,mem,rfl⟩ := (ord.2.2 g).mp m
  obtain ⟨K,mK,top,sub⟩ := ExternalBuds.top_over mem
  exact ⟨⟨K,mem_filter.mpr ⟨mK,top⟩⟩,sub⟩

/-- An equality of matrices, including for singular candidates. Use
the pruned table internally and the original tight table externally. -/
theorem Contacts.condensed_surface (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (L : Frozen.Selection (Node n r N) I)
    (bal : ∀ i, (outerGate s Z t j v i).Balanced L.row L.col) :
    Cuts.condensed (outerGate s Z t j v) L.row L.col bal (L.minor (masked s Z t j ps v)) =
      surface (Cuts.internal (outerGate s Z t j v) L.row L.col bal (L.minor (masked s Z t j ps v)))
        (Cuts.retain bal l (visible s Z t j))
        (Cuts.outer (outerGate s Z t j v) L.row L.col bal (L.minor (tightTable s Z t j ps))) := by
  rw [← ord.prune]
  exact Cuts.condensed_surface bal (c.src.disjoint v) ord.cover (c.isolated v L)

/-- This is a test on the projected cofactor vectors. All auxiliary
vertices of dormant maximal shells are still represented. -/
def Projected (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n)
    (l : List (Gate (Node n r N))) {I : Type} [Fintype I] [DecidableEq I]
    (L : Frozen.Selection (Node n r N) I) : Prop :=
  ∃ bal : ∀ H ∈ cuts s Z t j, (gate s Z t j v H).Balanced L.row L.col,
    let G := outerGate s Z t j v
    let b : ∀ i, (G i).Balanced L.row L.col :=
      fun i => bal i.val (mem_filter.mp i.property).1
    (surface (Cuts.internal G L.row L.col b (L.minor (masked s Z t j ps v)))
        (Cuts.retain b l (visible s Z t j))
        (Cuts.outer G L.row L.col b (L.minor (tightTable s Z t j ps)))).det ≠ 0

theorem Contacts.projects (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (L : Frozen.Selection (Node n r N) I) :
    Passes s Z t j ps v L ↔ Projected s Z t j ps v l L := by
  apply exists_congr
  intro bal
  rw [c.condensed_surface ord L (fun i => bal i.val (mem_filter.mp i.property).1)]

theorem Contacts.projected_tests (c : Contacts h t j ps) (ord : Ordered s Z t j v l)
    (sub : W ⊆ Z) (size : (Z \ W).card = 2*a) (dist : distance s v = a*(2*j+1)) :
    let qs := survivors (setup s Z N) t j ps
    PivotOK h v W ↔ ∃ e : ↥(removed s v Z W) ≃ Fresh s v,
      Projected s Z t j ps v l (place c.src.injective (Dictionary.view e (side qs))) := by
  intro qs
  refine Iff.trans (c.src.compressed sub size dist) ?_
  exact exists_congr fun _ => c.projects ord _

end UMP.HI.PhaseLink.Reduced
