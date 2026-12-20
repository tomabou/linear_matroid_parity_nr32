import UMP.HIShellContracts
import UMP.HIShellDecodeContacts
import UMP.HIShellStray
import UMP.HIRecordedStages

/-!
# Reduce the one-call pipeline to the data of actual maximal walls

A direct pair requires no graph, decoder or coordinate premises from
the caller. On a hit without maximal positive cuts the remaining
family of obligations is empty.
-/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse Sum Matrix
open Face.Stair Face.Stair.Wires
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j a : ℕ} {s v Q : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I] {L : Frozen.Selection (Node n r N) I}
    {S : Support (Node n r N)}

open Face.Stair.Layout Layers

variable {X : Type}

/-- Supply only the physical forest at each level of each maximal cut. -/
abbrev Interior (c : Contacts h t j ps) (X : Type) :=
  ∀ i : ↥(maxima s Z t j), Fin (cutoff c (inl i)) →
    Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n

noncomputable def populate (c : Contacts h t j ps) (x : X) (inside : Interior c X) :
    ∀ i, Fin (cutoff c i) → Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n
  | inl i => inside i
  | inr e => fun _ => strayTree s Z t j e x

structure WallData (c : Contacts h t j ps) (x : X) (inside : Interior c X) : Prop where
  sound : ∀ i k, (inside i k).Sound (groupColumn s Z t j ps (inl i))
    (block (groupOf s Z t j) (inl i)) (k.val+1)
  rows : ∀ i, Nonempty (Footprint (populate c x inside)
    (Face.Stair.part (groupOf s Z t j) s (inl i)) (tipBit s Z t j (inl i)) (inl i))
  cols : ∀ i, Nonempty (Footprint (populate c x inside)
    (Face.Stair.part (groupOf s Z t j) (univ \ s) (inl i))
    (1-tipBit s Z t j (inl i)) (inl i))

theorem WallData.built {c : Contacts h t j ps} {x : X} {inside : Interior c X}
    (walls : WallData c x inside) (levels : GoodLevels s Z t j) :
    Built (populate c x inside) (groupOf s Z t j) (groupColumn s Z t j ps) := by
  rintro (i|e) k
  · exact walls.sound i k
  · have bound := stray_cutoff c levels e
    rw [show k.val + 1 = 1 by omega]
    exact stray_sound ps e x

variable [DecidableEq F]

theorem WallData.assembled {c : Contacts h t j ps} {x : X} {inside : Interior c X}
    (walls : WallData c x inside) (levels : GoodLevels s Z t j)
    (order : LinearOrder (ShellGroup s Z t j)) :
    Logged.Assembled h j (c.reportPass order (populate c x inside)) := by
  refine c.assembled levels (c.contracts levels) order (walls.built levels) ?_ ?_
  · rintro (i|e)
    · exact Classical.choice (walls.rows i)
    · exact stray_rows e x (stray_cutoff c levels e).le (fun _ => rfl)
  · rintro (i|e)
    · exact Classical.choice (walls.cols i)
    · exact stray_cols e x (stray_cutoff c levels e).le (fun _ => rfl)

noncomputable def emptyInterior (c : Contacts h t j ps)
    (none : maxima s Z t j = ∅) : Interior c Unit :=
  fun i => False.elim (notMem_empty i.val (none ▸ i.property))

/-- All layouts are constructed on this branch, including the dummy entries
of empty menus. The cutoff and the reference table are proof-level objects. -/
theorem Contacts.no_walls (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (none : maxima s Z t j = ∅) (order : LinearOrder (ShellGroup s Z t j))
    (ad : Admissible A) (rd : Ready A j s) :
    Logged.Closed h j (c.reportPass order (populate c () (emptyInterior c none))).run := by
  have empty (i : ↥(maxima s Z t j)) : False := notMem_empty i.val (none ▸ i.property)
  have data : WallData c () (emptyInterior c none) :=
    ⟨fun i => (empty i).elim,fun i => (empty i).elim,fun i => (empty i).elim⟩
  exact ((data.assembled levels order).certified ad).close rd

end UMP.HI.PhaseLink.Reduced

namespace UMP.HI.Face.Stair.Logged
open Dictionary Config Augment Reverse Layers PhaseLink.Reduced

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {A : PairMatrix F r n}
    {make : Builder F n r}

/-- A sufficient static implementation obligation. No negative test, pivot
equivalence, decoded output, history or route is part of this predicate. -/
def SuppliesWalls (A : PairMatrix F r n) (make : Builder F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Name n r) F} {ds : List (Step2 (Name n r))} {x y : Name n r},
    2 ≤ a → a < longLayer r →
    ∀ (h : Completed A s Z) (good : Stored.unpack T = fundamental h), Ready A a s →
      ∀ hit : (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y,
      let c := scheduleLog_contacts h good (Nat.le_add_right (2*n) r) hit
      ∃ (X : Type) (seed : X) (forest : Interior c X)
        (order : LinearOrder (ShellGroup s Z t a)),
        WallData c seed forest ∧
        make s Z a t (ds.map Step2.pivot) = c.reportPass order (populate c seed forest)

theorem SuppliesWalls.constructs (supply : SuppliesWalls A make) : Constructs A make := by
  intro s Z T a t ds x y lo hi h good rd hit erased _
  obtain ⟨X,seed,forest,order,data,eq⟩ := supply lo hi h good rd hit
  rw [eq]
  exact data.assembled (schedule_levels h good (Nat.le_add_right _ _) erased) order

/-- Optimality and the separated visit and search accounts of the same
pipeline. The static builder and its RAM cost remain to be implemented. -/
theorem SuppliesWalls.pipeline_bound (supply : SuppliesWalls A make) (ad : Admissible A) :
    let z := pipeline make A
    Optimal A z.suffixRun.last ∧ z.suffixRun.toSnapshot.valid A ∧
      ∃ l, Route A ∅ l z.suffixRun.last ∧ Account z (longLayer r - 2) (lengths ∅ l) ∧
        ((z.tests + z.suffixRun.probes + z.visits : ℕ) : ℝ) ≤
          327 * (↑(2*n) : ℝ) * r * Cost.searchBudget r (lengths ∅ l) := by
  obtain ⟨opt,valid,l,run,acct⟩ := pipeline_spec (Constructs.provides ad (SuppliesWalls.constructs supply))
  exact ⟨opt,valid,l,run,acct,acct.search⟩

end UMP.HI.Face.Stair.Logged
