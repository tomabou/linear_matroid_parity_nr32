import UMP.HIReducedFrameProject
import UMP.HIReducedFrameLocal

/-! # One total boundary determinant for every proposal after a real hit

The slot type is the set of maximal positive cuts plus the exterior
endpoints. This includes dormant cuts and their external buds. The
presentation gives an exact per-support oracle, not an implementation
of a menu of spanning directions or a running-time estimate.
-/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {I : Type} [Fintype I] [DecidableEq I] {h : Completed A s Z}
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

open Face.Stair.Direct
open scoped symmDiff
set_option synthInstance.maxSize 4096

noncomputable def cutOrder (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : UMP.Selection n) :=
  (Gate.postorder (cuts s Z t j)).map (gate s Z t j v)

theorem Source.ordered (src : Source h t j ps) (v : UMP.Selection n) :
    Ordered s Z t j v (cutOrder s Z t j v) := by
  obtain ⟨l,ord⟩ := src.order v
  have same : cutOrder s Z t j v = l := by
    unfold cutOrder
    rw [← ord.1,List.map_map]
    refine Eq.trans (b := l.map id) ?_ (by simp)
    exact List.map_congr_left fun g m => by
      obtain ⟨H,_,rfl⟩ := (ord.2.2 g).mp m
      rfl
  exact same.symm ▸ ord

noncomputable def boundary (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Pivot (Node n r N)))
    (v : UMP.Selection n) (W : Finset (Fin r)) :=
  Layout.localMatrix (outerGate s Z t j v) (endpoints s Z t j ps v W) Layout.dir
    (cutOrder s Z t j v) (visible s Z t j) (skew (rect s Z t j ps v W)) (skew (rawRect s Z t j ps v W))

theorem Contacts.boundary_test (c : Contacts h t j ps)
    (sub : W ⊆ Z) (size : (Z \ W).card = 2*a) (dist : distance s v = a*(2*j+1)) :
    PivotOK h v W ↔ (boundary s Z t j ps v W).det ≠ 0 := by
  rw [c.root_test (c.src.ordered v) sub size dist]
  have eq (bal : FitsOuter s Z t j ps v W) :
      boundary s Z t j ps v W = rootMatrix (cutOrder s Z t j v) bal :=
    Layout.local_ok _ _ _ _ bal
  constructor
  · rintro ⟨bal,nz⟩
    rwa [eq bal]
  · intro nz
    have bal := Layout.local_fits _ _ _ _ nz
    exact ⟨bal,by rwa [← eq bal]⟩

def ReadsAll (h : Completed A s Z) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) : Prop :=
  ∀ (a : ℕ) (W : Finset (Fin r)), W ⊆ Z → (Z \ W).card = 2*a →
    ∀ Q : UMP.Selection n, Q.card = a*(2*j+1) →
      (PivotOK h (s ∆ Q) W ↔ (boundary s Z t j ps (s ∆ Q) W).det ≠ 0)

theorem Contacts.reads (c : Contacts h t j ps) : ReadsAll h t j ps := by
  intro a W sub size Q cnt
  apply c.boundary_test sub size
  rw [distance_card,symmDiff_symmDiff_cancel_left,cnt]

theorem hit_boundary [DecidableEq F] (h : Completed A s (Blocks.active A s))
    (bound : 2*n ≤ N) (hit : (execute A s N k).1 = .hit t j x y) :
    ∃ ps, Contacts h t j ps ∧ ReadsAll h t j ps := by
  obtain ⟨ps,c⟩ := hit_contacts h bound hit
  exact ⟨ps,c,c.reads⟩

theorem schedule_boundary [DecidableEq F] {T : Stored.Packed F s Z}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (schedule T N k).1 = .hit t j x y) :
    ∃ ps, Contacts h t j ps ∧ ReadsAll h t j ps := by
  obtain ⟨ps,c⟩ := schedule_contacts h good bound hit
  exact ⟨ps,c,c.reads⟩

end UMP.HI.PhaseLink.Reduced
