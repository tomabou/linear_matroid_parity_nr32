import UMP.HIWallDisplay

/-! # The cached probe with arbitrary graph labels and actual physical directions -/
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

variable [DecidableEq F] {X : Type} {k : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] {p : Traversal W X F n}
    {img : W → (Node n r N ⊕ Node n r N) → F}
    {G D : W → W → Prop}

theorem canonical_display (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (pos : 0 < k) (plan : p.Planned D)
    (data : Supports (fun m i => p.coeff i m) p.rows)
    (images : Traversal.Displays p.live img)
    (small : Preserves p.coeff D G) (ds : ∀ i l, D i l → D l i)
    (gs : ∀ i l, G i l → G l i)
    (decode : ∀ e ∈ p.run.1.picks, ∀ β₀ : (Node n r N ⊕ Node n r N → F) →ₗ[F] F,
      β₀ (ray p.coeff img e) ≠ 0 →
      p.decode e ⊆ localSupport univ H ∧ (p.decode e).card = k ∧
      (∃ i l, ∀ z, ray p.coeff img e z ≠ 0 → z = i ∨ z = l) ∧
      Canonical s Z t j H prev (p.decode e) ∧
      ∀ β, Screen s Z t j ps H prev (p.decode e) β ↔ β (ray p.coeff img e) ≠ 0)
    (find : ∀ R : UMP.Selection n, R ⊆ localSupport univ H → R.card = k →
      Canonical s Z t j H prev R → ∀ β, Screen s Z t j ps H prev R β →
        ∃ e, G e.src e.dst ∧ β (ray p.coeff img e) ≠ 0) :
    (p.displayPanel img).Valid (localSupport univ H) k (Named.LocalTest s Z t j ps H) := by
  have link := Named.localTest_iff s Z t j ps H
  refine plan.display_valid data images small ds gs _ link ?_ ?_
  · intro e m β₀ first
    obtain ⟨sub,len,two,can,v⟩ := decode e m β₀ first
    exact ⟨sub,len,two,fun β =>
      (can.recover c cut valid sub (len.symm ▸ pos) β).symm.trans (v β)⟩
  · intro R sub len β pass
    obtain ⟨S,q,num,_,can,v⟩ := canonical_detect c cut valid sub (len.symm ▸ pos) β pass
    exact find S q (num.trans len) can β v

end Static
end UMP.HI.PhaseLink.Reduced
