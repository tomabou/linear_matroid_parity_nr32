import UMP.HIWallSchedule
import UMP.HIWallTerminal

/-! # Internal bud positions for an arbitrary positive wall

An outer wall is used only to select a common pair of nested cuts.
All cofactor arguments take place at the actual wall J. In particular
no transfer of nonvanishing from J to a larger wall is required.
-/
namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Shell.ChainWidth

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {J : Finset (Node n r N)}

noncomputable def wallBuds (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Frozen.Pivot (Node n r N)))
    (J : Finset (Node n r N)) (b : Bool) (m : ℕ → List (UMP.Selection n)) :
    Finset (Node n r N × Node n r N) := by
  classical
  exact (keptPairs s Z t j).filter fun q =>
    q.1 ∈ J ∧ q.2 ∈ J ∧ (setup s Z N).base q.2 = b ∧
    ∃ k, k < Static.capacity J ∧ ∃ R ∈ m (k+1),
      localColumn s Z t j ps J R (tagged s Z q.2) ≠ 0

variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- The lists need not span, be independent, or be obtained from a solver. -/
theorem Contacts.wallBuds_bound (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : J ∈ cuts s Z t j) (b : Bool) (m : ℕ → List (UMP.Selection n)) :
    (wallBuds s Z t j ps J b m).card ≤ 2 * (localSupport (sideSet s b) J).card := by
  classical
  obtain ⟨K,mK,top,sub⟩ := ExternalBuds.top_over cut
  let H : ↥(maxima s Z t j) := ⟨K,mem_filter.mpr ⟨mK,top⟩⟩
  let V := wallBuds s Z t j ps J b m
  let g := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let p := fun i => (g i).val
  have spec (i : Fin V.card) :
      p i ∈ keptPairs s Z t j ∧ (p i).1 ∈ J ∧ (p i).2 ∈ J ∧
      (setup s Z N).base (p i).2 = b ∧
      ∃ a, a < Static.capacity J ∧ ∃ R ∈ m (a+1),
        localColumn s Z t j ps J R (tagged s Z (p i).2) ≠ 0 :=
    by simpa only [V,wallBuds,mem_filter,p] using (g i).property
  let e := fun i => c.budEdge (H := H) (spec i).1 (sub (spec i).2.1) (sub (spec i).2.2.1)
  have inside (i) : (e i).parent ⊆ J :=
    (e i).common.2.2.2 J cut (spec i).2.1 (spec i).2.2.1
  let U := sideSet s b
  have witness (i) : Nonempty (Terminal (localSupport U (e i).child)
      (localSupport U (e i).parent)) := by
    obtain ⟨_,_,P,_,nz⟩ := (spec i).2.2.2.2
    exact ⟨bud_terminal_at h good bound hit c (e i) (inside i)
      (spec i).1 (spec i).2.2.2.1 nz⟩
  let bill : Buds (localSupport U J) := {
    n := V.card
    child := fun i => localSupport U (e i).child
    parent := fun i => localSupport U (e i).parent
    sub := fun i => localSupport_mono _ (e i).link.1.1
    placed := fun i => localSupport_mono _ (inside i)
    position := fun i l ne => BudEdge.position c (e i) (e l) (spec i).1 (spec l).1
      (fun eq => ne (g.injective (Subtype.ext eq))) U
    witness := fun i => Classical.choice (witness i) }
  exact bill.bound

end UMP.HI.PhaseLink.Reduced
