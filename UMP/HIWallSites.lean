import UMP.HIWallTerminal

/-! # Width of the complete set of retained bud coordinates

The finite indexing and all choices in this file exist only in the proof
of the width bound. No traversal of possible supports is required to assign
a charge to a physical coordinate.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : ↥(maxima s Z t j)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

variable [DecidableEq F] {L : ShellGroup s Z t j → ℕ}

/-- One entry per retained pair with a visible bud in some listed support.
Repeated occurrences, even at different stages, are counted once. -/
noncomputable def liveBuds (m : ∀ i, Fin (L i) → List (UMP.Selection n))
    (ps : List (Frozen.Pivot (Node n r N))) (H : ↥(maxima s Z t j)) (b : Bool) :
    Finset (Node n r N × Node n r N) := by
  classical
  exact (keptPairs s Z t j).filter fun q =>
    q.1 ∈ H.val ∧ q.2 ∈ H.val ∧ (setup s Z N).base q.2 = b ∧
    ∃ k, ∃ P ∈ m (.inl H) k, localColumn s Z t j ps H.val P (tagged s Z q.2) ≠ 0

variable {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- No independence, spanning, support length, nonemptiness or block
condition on the menu. Charges depend on the nonzero entries alone. -/
noncomputable def Contacts.all_sites (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (m : ∀ i, Fin (L i) → List (UMP.Selection n)) (H : ↥(maxima s Z t j)) (b : Bool) :
    BudSites m ps H b := by
  classical
  let V := liveBuds m ps H b
  let g := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let p := fun i => (g i).val
  have spec (i : Fin V.card) :
      p i ∈ keptPairs s Z t j ∧ (p i).1 ∈ H.val ∧ (p i).2 ∈ H.val ∧
      (setup s Z N).base (p i).2 = b ∧
      ∃ k, ∃ P ∈ m (.inl H) k, localColumn s Z t j ps H.val P (tagged s Z (p i).2) ≠ 0 :=
    mem_filter.mp (g i).property
  let e := fun i => c.budEdge (H := H) (spec i).1 (spec i).2.1 (spec i).2.2.1
  let U := sideSet s b
  refine {
    buds := {
      n := V.card
      child := fun i => localSupport U (e i).child
      parent := fun i => localSupport U (e i).parent
      sub := fun i => localSupport_mono _ (e i).link.1.1
      placed := ?_
      position := ?_
      witness := ?_ }
    name := fun i => (p i).2
    pays := ?_ }
  · intro i
    rw [c.src.group_part]
    exact localSupport_mono _ (e i).below
  · intro i l ne
    exact BudEdge.position c (e i) (e l) (spec i).1 (spec l).1
      (fun eq => ne (g.injective (Subtype.ext eq))) U
  · intro i
    apply Classical.choice
    obtain ⟨_,P,_,nz⟩ := (spec i).2.2.2.2
    exact ⟨bud_terminal h good bound hit c (e i) (spec i).1 (spec i).2.2.2.1 nz⟩
  · intro k P mem q mq left right side nz
    have mV : q ∈ V := mem_filter.mpr ⟨mq,left,right,side,k,P,mem,nz⟩
    obtain ⟨i,eq⟩ := g.surjective ⟨q,mV⟩
    exact ⟨i,congrArg (fun a : ↥V => a.val.2) eq⟩

theorem Contacts.liveBuds_bound (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (m : ∀ i, Fin (L i) → List (UMP.Selection n)) (H : ↥(maxima s Z t j)) (b : Bool) :
    (liveBuds m ps H b).card ≤ 2 * (localSupport (sideSet s b) H.val).card := by
  have a : (liveBuds m ps H b).card ≤
      2 * (Face.Stair.part (groupOf s Z t j) (sideSet s b) (.inl H)).card :=
    (c.all_sites good bound hit m H b).buds.bound
  rw [c.src.group_part] at a
  exact a

noncomputable def bud_sites_general (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (m : ∀ i, Fin (L i) → List (UMP.Selection n)) (H : ↥(maxima s Z t j)) (b : Bool) :
    BudSites m (ds.map Step2.pivot) H b :=
  (scheduleLog_contacts h good bound hit).all_sites good bound hit m H b

end UMP.HI.PhaseLink.Reduced
