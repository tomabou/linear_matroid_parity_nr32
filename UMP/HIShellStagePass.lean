import UMP.HIShellStagePassBuds

/-! # A certified root sweep from mixed static bases on the actual contacts

The hypotheses on the static construction concern the witnesses and
the charges for exposed retained buds. The grade and side conditions,
the static contract, both terminal counts and all real coordinates
are consequences of the hit data. Nothing is assumed about the sweep.
-/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Face.Stair Face.Stair.Layout
open Shell.ChainWidth
set_option synthInstance.maxSize 1024
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {z : Node n r N ⊕ Node n r N}
    {L : ShellGroup s Z t j → ℕ} {T : ∀ i, Fin (L i) → List (UMP.Selection n)}

theorem Contacts.paid_side (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (built : StagedBases T (groupOf s Z t j) (groupColumn s Z t j ps))
    (sites : ∀ H b, BudSites T ps H b) (i : ShellGroup s Z t j) (b : Bool) :
    Nonempty (Side (groupColumn s Z t j ps i) (staged T i)
      (Face.Stair.part (groupOf s Z t j) (sideSet s b) i) (ceiling T i)
      (paidBit (tipBit s Z t j i) b)) := by
  obtain ⟨R,u,len,bu,left,right⟩ := built.terminals i (tipBit_le i) (c.src.group_count i)
  let raw := cellName sites i b
  let place := fun a => slotLevel s Z t j (raw a) - (ports c).start i - 1
  refine ⟨⟨R,len,paidBit u b,?_,?_,?_,chargedBuds sites i b,place,raw,?_,?_⟩⟩
  · cases b
    · exact Nat.sub_le _ _
    · exact tipBit_le i
  · cases b
    · exact Nat.sub_le _ _
    · exact bu
  · cases b
    · exact right
    · exact left
  · intro k mk
    have lt := (mem_range.mp (mem_filter.mp mk).1).trans_le (ceiling_le T i)
    exact (built.atStage i (k+1) (by omega) lt).independent
  · intro k mk S mem z nz
    obtain ⟨_,_,sub,card⟩ := built.genuine i _ S mem
    have lt := (mem_range.mp (mem_filter.mp mk).1).trans_le (ceiling_le T i)
    have pos : 0 < S.card := by omega
    have pay : (S.card-1)%2 = paidBit (tipBit s Z t j i) b := by
      rw [card,Nat.add_sub_cancel]
      exact (mem_filter.mp mk).2
    let ind : Fin (L i) := ⟨k,lt⟩
    have mem' : S ∈ T i ind := by rw [← staged_succ T i ind]; exact mem
    obtain ⟨v,e⟩ := c.name_of_exit sites i b levels sub pos nz pay ind mem'
    have layerEq : place v = k := by
      unfold place raw
      rw [e,exit_height c levels i sub pos nz,card]
      omega
    exact ⟨⟨v,mem_filter.mpr ⟨mem_univ _,layerEq⟩⟩,e⟩

variable [DecidableEq F]

/-- This is the mathematical value of the input to the executable
band pass, specialized to the actual contacts. -/
noncomputable def Contacts.stagePass (c : Contacts h t j ps)
    (order : LinearOrder (ShellGroup s Z t j))
    (T : ∀ i, Fin (cutoff c i) → List (UMP.Selection n)) : Logged.Pass n r :=
  letI := imposed order
  bandPass ((ports c).matrix (gradedForm s Z t j ps)) (groupColumn s Z t j ps)
    (ceiling T) (staged T) (ports c).start (tipBit s Z t j) j s Z

theorem Contacts.stagePass_certified (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (ha : Admissible A) (order : LinearOrder (ShellGroup s Z t j))
    {T : ∀ i, Fin (cutoff c i) → List (UMP.Selection n)}
    (built : StagedBases T (groupOf s Z t j) (groupColumn s Z t j ps))
    (buds : ∀ H b, BudSites T ps H b) :
    Logged.Certified h j (c.stagePass order T).run := by
  let := imposed order
  obtain ⟨law,grade,bi⟩ := ports_law c
  have cap (i) : (ports c).start i + ceiling T i ≤ 2*j+1 :=
    (Nat.add_le_add_left (ceiling_le T i) _).trans (c.cutoff_cap i)
  exact bandPass_certified h ha built.genuine built.nodup (c.contracts levels) law
    (built.spans (c.cutoff_stop levels)) cap tipBit_le grade bi
    (fun i => Classical.choice (c.paid_side levels built buds i true))
    (fun i => Classical.choice (c.paid_side levels built buds i false))

/-- No coordinate coverage hypotheses if the positive cuts are pairwise
incomparable. In particular this covers empty and singleton cut families. -/
theorem Contacts.stagePass_flat (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (ha : Admissible A) (order : LinearOrder (ShellGroup s Z t j))
    {T : ∀ i, Fin (cutoff c i) → List (UMP.Selection n)}
    (built : StagedBases T (groupOf s Z t j) (groupColumn s Z t j ps))
    (flat : ∀ H ∈ cuts s Z t j, ∀ K ∈ cuts s Z t j, ¬ K ⊂ H) :
    Logged.Certified h j (c.stagePass order T).run :=
  c.stagePass_certified levels ha order built fun H =>
    c.leaf_sites T H (flat H.val (mem_filter.mp H.property).1)

end UMP.HI.PhaseLink.Reduced
