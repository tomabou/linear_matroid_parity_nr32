import UMP.HIWallSpliceProbe
import UMP.HIWallTestForest

/-! # It suffices to search parents assembled from real cached children

No reference to arbitrary child vectors or to the old internal slots
survives in the two obligations on the last graph.
-/
namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

open UMP.Shell.Border
namespace Static
variable {prev : Cache n r N F}
    {Q : ↥(wallKids s Z t j H) → UMP.Selection n}

open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis

def Canonical (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (P : UMP.Selection n) : Prop :=
  ∀ i : ↥(wallKids s Z t j H),
    localSupport P i.val ∈ atLength (prev i.val) (localSupport P i.val).card

def Screen (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (H : Wall n r N)
    (prev : Cache n r N F) (P : UMP.Selection n) :=
  FixedProbe s Z t j ps H prev P (fun i => localSupport P i.val)

theorem Canonical.recover (canonical : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (sub : P ⊆ localSupport univ H) (pos : 0 < P.card)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    Screen s Z t j ps H prev P β ↔ Named.LocalTest s Z t j ps H P β := by
  have active : 0 < (localSupport P H).card := by rw [localSupport_of_subset sub]; exact pos
  rw [Named.localTest_iff,← positive_local_column_eq c cut active]
  exact fixed_iff c cut valid (fun _ => rfl) canonical β

theorem canonical_detect (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (sub : P ⊆ localSupport univ H) (pos : 0 < P.card)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F)
    (pass : Named.LocalTest s Z t j ps H P β) :
    ∃ R, R ⊆ localSupport univ H ∧ R.card = P.card ∧ (R ∩ s).card = (P ∩ s).card ∧
      Canonical s Z t j H prev R ∧ Screen s Z t j ps H prev R β := by
  have active : 0 < (localSupport P H).card := by rw [localSupport_of_subset sub]; exact pos
  rw [Named.localTest_iff,← positive_local_column_eq c cut active] at pass
  obtain ⟨_,⟨Q,sel,sub',num,side,rfl⟩,nz⟩ :=
    Shell.span_iff_detect.mp (splice_span c cut valid sub) β pass
  have hit : Canonical s Z t j H prev (splice P Q) := by
    intro i
    rw [c.src.splice_local P (fun i => (sel i).1)]
    exact (sel i).2.2
  exact ⟨_,sub',num,side,hit,(fixed_iff c cut valid (fun _ => rfl) hit β).mpr nz⟩

variable [DecidableEq F] {X : Type} {k : ℕ}
    {p : Traversal (Node n r N ⊕ Node n r N) X F n}
    {G D : (Node n r N ⊕ Node n r N) → (Node n r N ⊕ Node n r N) → Prop}

theorem canonical_forest (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (pos : 0 < k) (plan : p.Planned D)
    (data : Supports (fun m i => p.coeff i m) p.rows)
    (small : Preserves p.coeff D G) (ds : ∀ i l, D i l → D l i)
    (gs : ∀ i l, G i l → G l i)
    (decode : ∀ e ∈ p.run.1.picks, ∀ β₀ : (Node n r N ⊕ Node n r N → F) →ₗ[F] F,
      β₀ (p.run.1.dir e) ≠ 0 →
      p.decode e ⊆ localSupport univ H ∧ (p.decode e).card = k ∧
      Canonical s Z t j H prev (p.decode e) ∧
      ∀ β, Screen s Z t j ps H prev (p.decode e) β ↔ β (p.run.1.dir e) ≠ 0)
    (find : ∀ R : UMP.Selection n, R ⊆ localSupport univ H → R.card = k →
      Canonical s Z t j H prev R → ∀ β, Screen s Z t j ps H prev R β →
        ∃ e, G e.src e.dst ∧ β (p.run.1.dir e) ≠ 0) :
    (WallPanel.forest p.run.1).Valid (localSupport univ H) k (Named.LocalTest s Z t j ps H) := by
  have link := Named.localTest_iff s Z t j ps H
  refine WallPanel.forest_valid (plan.probe data small ds gs _ link ?_ ?_) link
  · intro e m β₀ first
    obtain ⟨sub,len,can,v⟩ := decode e m β₀ first
    exact ⟨_,⟨rfl,sub,len⟩,fun β =>
      (can.recover c cut valid sub (len.symm ▸ pos) β).symm.trans (v β)⟩
  · intro R sub len β pass
    obtain ⟨S,q,num,_,can,v⟩ := canonical_detect c cut valid sub (len.symm ▸ pos) β pass
    exact find S q (num.trans len) can β v

end Static
end UMP.HI.PhaseLink.Reduced
