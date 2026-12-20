import UMP.HIScaledMenu
import UMP.HIShellStagePass

/-!
# Certification with arbitrary representatives of listed supports

The new band pass has its own table, numerical updates and scan history.
Only the equality with its mathematical extension is needed. No identity
with the pass on the original cofactors is used.
-/

namespace UMP.HI.Face.Stair.Layout
open Finset Shell.Chain Augment

variable {I W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a : ℕ} {L start tip : I → ℕ} {m : Menu I n}
    {g : Fin n → I} {s : Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}
    {B : Table I (W → F) F r} {x y : I → Selection n → W → F}

theorem scaledBandPass_certified (h : Completed A s Z) (ha : Admissible A)
    (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup)
    (c : Contracts B g x h a) (law : Law B) (sp : Spans g m x F)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (bi : Complementary 1 (exterior tip) B)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (rep : MatchesMenu m x y) :
    Logged.Certified h a (bandPass B y L m start tip a s Z).run := by
  rw [← ok.bandPass_extend B x y]
  exact bandPass_certified h ha ok nd (c.rescale law rep.extend) law (sp.rescale rep.extend)
    cap bits grade bi (fun i => (P i).rescale (rep.extend i))
    (fun i => (Q i).rescale (rep.extend i))

end UMP.HI.Face.Stair.Layout

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Face.Stair Face.Stair.Layout
open Shell.ChainWidth
set_option synthInstance.maxSize 1024
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {z : Node n r N ⊕ Node n r N}
    {L : ShellGroup s Z t j → ℕ} {T : ∀ i, Fin (L i) → List (UMP.Selection n)}
    {y : ShellGroup s Z t j → UMP.Selection n → Node n r N ⊕ Node n r N → F}

theorem scaled_coord (rep : MatchesMenu (staged T) (groupColumn s Z t j ps) y)
    {i} {k : Fin (L i)} (mem : P ∈ T i k) :
    y i P z ≠ 0 ↔ groupColumn s Z t j ps i P z ≠ 0 :=
  rep.coord (show P ∈ staged T i (k.val+1) by rw [staged_succ]; exact mem) z

/-- The same coordinate has the same height and side in the graded table. -/
theorem Contacts.scaled_allowed (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (built : StagedBases T (groupOf s Z t j) (groupColumn s Z t j ps))
    (rep : MatchesMenu (staged T) (groupColumn s Z t j ps) y)
    {i} {k : Fin (L i)} (mem : P ∈ T i k) (nz : y i P z ≠ 0) :
    (ports c).allowed (.inr (.inl (i,k.val,y i P))) z := by
  obtain ⟨sub,len⟩ := (built i k).genuine P mem
  have ok := exit_allowed c levels i sub (by omega) ((scaled_coord rep mem).mp nz)
  rw [len,Nat.add_sub_cancel] at ok
  exact ok

/-- The placement condition only inspects nonzero coordinates, so a
certificate can be built or checked using the stored representatives. -/
theorem scaled_bud_sites (rep : MatchesMenu (staged T) (groupColumn s Z t j ps) y)
    (H : ↥(maxima s Z t j)) (b : Bool) :
    Nonempty (BudSites T ps H b) ↔
    ∃ (buds : Buds (Face.Stair.part (groupOf s Z t j) (sideSet s b) (.inl H)))
      (name : Fin buds.n → Node n r N),
      ∀ k, ∀ R ∈ T (.inl H) k, ∀ q ∈ keptPairs s Z t j,
        q.1 ∈ H.val → q.2 ∈ H.val → (setup s Z N).base q.2 = b →
        y (.inl H) R (tagged s Z q.2) ≠ 0 → ∃ l, name l = q.2 := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.buds,a.name,fun k R mem q mq l r eq nz =>
      a.pays k R mem q mq l r eq ((scaled_coord rep mem).mp nz)⟩
  · rintro ⟨buds,name,pays⟩
    exact ⟨⟨buds,name,fun k R mem q mq l r eq nz =>
      pays k R mem q mq l r eq ((scaled_coord rep mem).mpr nz)⟩⟩

variable [DecidableEq F]

/-- Mathematical description of the actual device for the chosen representatives. -/
noncomputable def Contacts.scaledStagePass (c : Contacts h t j ps)
    (order : LinearOrder (ShellGroup s Z t j))
    (T : ∀ i, Fin (cutoff c i) → List (UMP.Selection n))
    (y : ShellGroup s Z t j → UMP.Selection n → Node n r N ⊕ Node n r N → F) :
    Logged.Pass n r :=
  letI := imposed order
  bandPass ((ports c).matrix (gradedForm s Z t j ps)) y
    (ceiling T) (staged T) (ports c).start (tipBit s Z t j) j s Z

theorem Contacts.scaledStagePass_certified (c : Contacts h t j ps)
    (levels : GoodLevels s Z t j) (ha : Admissible A)
    (order : LinearOrder (ShellGroup s Z t j))
    {T : ∀ i, Fin (cutoff c i) → List (UMP.Selection n)}
    (built : StagedBases T (groupOf s Z t j) (groupColumn s Z t j ps))
    (buds : ∀ H b, BudSites T ps H b)
    (rep : MatchesMenu (staged T) (groupColumn s Z t j ps) y) :
    Logged.Certified h j (c.scaledStagePass order T y).run := by
  let := imposed order
  obtain ⟨law,grade,bi⟩ := ports_law c
  have cap (i) : (ports c).start i + ceiling T i ≤ 2*j+1 :=
    (Nat.add_le_add_left (ceiling_le T i) _).trans (c.cutoff_cap i)
  exact scaledBandPass_certified h ha built.genuine built.nodup (c.contracts levels) law
    (built.spans (c.cutoff_stop levels)) cap tipBit_le grade bi
    (fun i => Classical.choice (c.paid_side levels built buds i true))
    (fun i => Classical.choice (c.paid_side levels built buds i false)) rep

end UMP.HI.PhaseLink.Reduced
