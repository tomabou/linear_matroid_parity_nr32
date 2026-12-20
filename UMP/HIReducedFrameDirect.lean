import UMP.HIReducedFrameOrient
import UMP.HIReducedFrameBorder

/-!
# A compressed test without a global balance check

First mask every positive cut. On the disjoint outer cuts only, a local
size failure rejects the support. Otherwise take signed maximal cofactors
and test a single alternating matrix. Neither a square exchange nor a
permutation with a nonzero product is required to form that matrix.
-/

namespace UMP.HI.PhaseLink.Reduced.Layout
open UMP.Shell.Contact UMP.Shell.Border Finset Sum Matrix Face.Stair.Direct

variable {T R V J F : Type} [DecidableEq V] [Field F]
    {G : J → Gate V} {u : T → V} {v : R → V} {M : Matrix T R F}

omit [DecidableEq V] in
theorem inward (i : J)
    (forward : ∀ x y, M x y ≠ 0 → (G i).direct (u x) (v y))
    (y : Small G (Sum.elim u v) dir i) (x : T ⊕ R) (nz : skew M x y.val ≠ 0) :
    Sum.elim u v x ∈ (G i).H ∧ dir x = (G i).b := by
  rcases y with ⟨y,hy,side⟩
  cases x <;> cases y <;> cases e : (G i).b <;> simp [dir,skew,e] at side nz hy ⊢
  · have a := forward _ _ nz
    simp [Gate.direct,e] at a
    exact a hy
  · have a := forward _ _ nz
    simp [Gate.direct,e] at a
    exact a hy

end UMP.HI.PhaseLink.Reduced.Layout

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {I : Type} [Fintype I] [DecidableEq I] {h : Completed A s Z}
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

set_option synthInstance.maxSize 4096
open Face.Stair.Direct
open scoped symmDiff

def endpoints (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) (W : Finset (Fin r)) :=
  Sum.elim (rowName s Z t j ps v W) (colName s Z t j ps v)

abbrev FitsOuter (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) (W : Finset (Fin r)) :=
  Layout.Balance (outerGate s Z t j v) (endpoints s Z t j ps v W) Layout.dir

noncomputable def border (bal : FitsOuter s Z t j ps v W) :=
  Layout.condensed bal (skew (rect s Z t j ps v W))

theorem Source.shrink (src : Source h t j ps) (bal : FitsOuter s Z t j ps v W) :
    (skew (rect s Z t j ps v W)).det ≠ 0 ↔ (border bal).det ≠ 0 := by
  apply Layout.compress bal _ (src.disjoint v)
  · intro x y
    cases x <;> cases y <;> simp [skew]
  · intro i
    apply Layout.inward (u := rowName s Z t j ps v W) (v := colName s Z t j ps v) i
    intro x y nz
    simp only [rect,Matrix.of_apply,masked] at nz
    split at nz
    · rename_i all
      exact (all i.val (mem_filter.mp i.property).1).1
    · exact (nz rfl).elim

theorem Source.fits (src : Source h t j ps)
    (size : (Z \ W).card = 2*a) (dist : distance s v = a*(2*j+1))
    (ok : PivotOK h v W) : FitsOuter s Z t j ps v W := by
  obtain ⟨sub,done⟩ := (pivot_iff h).mp ok
  let qs := survivors (setup s Z N) t j ps
  let e := Fintype.equivOfCardEq ((dimensions (t := v) h sub).mpr done.2)
  have cnt : v.card = s.card + a := by
    rw [card_sdiff_of_subset sub] at size
    have := card_le_card sub
    have := done.2
    have := h.2
    omega
  have f := src.materialize ⟨cnt,dist⟩ sub size e
  obtain ⟨bal,_⟩ := f.passes.mp done
  intro i
  let p := Equiv.sumCongr e (Equiv.refl (Fin qs.length))
  have eq : (place src.injective (Dictionary.view e (side qs))).col =
      colName s Z t j ps v ∘ p := by
    funext x
    cases x <;> rfl
  have m := bal i.val (mem_filter.mp i.property).1
  rw [eq] at m
  exact Layout.counts (rowName s Z t j ps v W) (colName s Z t j ps v) p _ m

theorem Source.border_iff (src : Source h t j ps)
    (sub : W ⊆ Z) (size : (Z \ W).card = 2*a) (dist : distance s v = a*(2*j+1)) :
    PivotOK h v W ↔ ∃ bal : FitsOuter s Z t j ps v W, (border bal).det ≠ 0 := by
  constructor
  · intro ok
    have bal := src.fits size dist ok
    exact ⟨bal,(src.shrink bal).mp ((src.assess sub size dist).mp ok)⟩
  · rintro ⟨bal,nz⟩
    exact (src.assess sub size dist).mpr ((src.shrink bal).mpr nz)

theorem Source.border_all (src : Source h t j ps) :
    ∀ (a : ℕ) (W : Finset (Fin r)), W ⊆ Z → (Z \ W).card = 2*a →
      ∀ Q : UMP.Selection n, Q.card = a*(2*j+1) →
        (PivotOK h (s ∆ Q) W ↔
          ∃ bal : FitsOuter s Z t j ps (s ∆ Q) W, (border bal).det ≠ 0) := by
  intro a W sub size Q cnt
  apply src.border_iff sub size
  rw [distance_card,symmDiff_symmDiff_cancel_left,cnt]

end UMP.HI.PhaseLink.Reduced
