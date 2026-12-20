import UMP.WallPacket
import UMP.WallRecordRoundtrip
import UMP.WallSkipUniform

/-! # The remaining local graph obligation

Both directions of the test use the same principal minor on the
same cached table. Only physically listed prefixes can be decoded.
Traversal construction, recovery and independent row selection are
performed by the packet implementation.
-/
namespace UMP.HI.PhaseLink.Reduced.Static
open Dictionary Config Cover Finset Augment Peel Reverse
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {prev : Cache n r N F} {k : ℕ}

namespace Packet
open Records.Plan
abbrev Action (n r N : ℕ) (F : Type) [Field F] := (Node n r N ⊕ Node n r N → F) →ₗ[F] F

def listed (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (H : Wall n r N) (prev : Cache n r N F) (k : ℕ) (xs : List (Records.Pair n r N F)) :=
  (∀ p ∈ xs, p ∈ Records.table s Z t j H prev) ∧ Prefixes xs ∧ Ends xs ∧ xs.length = k

def minor (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (ps : List (Frozen.Pivot (Node n r N))) (H : Wall n r N) (prev : Cache n r N F)
    (k : ℕ) (xs : List (Records.Pair n r N F)) (β : Action n r N F) :=
  ∃ can : Canonical s Z t j H prev (decode s Z t j H (extract xs)),
    ((commonTable s Z t j H prev ps k β).submatrix can.locate can.locate).det ≠ 0

omit [DecidableEq F] in
theorem listed.spec {xs}
    (l : listed s Z t j H prev k xs) (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) :
    let P := decode s Z t j H (extract xs)
    P ⊆ localSupport univ H ∧ P.card = k ∧ Canonical s Z t j H prev P := by
  obtain ⟨m,pre,last,rfl⟩ := l
  exact extract_spec c cut valid m pre last

omit [DecidableEq F] in
theorem listed.screen {xs}
    (l : listed s Z t j H prev k xs) (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (β : Action n r N F) :
    Screen s Z t j ps H prev (decode s Z t j H (extract xs)) β ↔
      minor s Z t j ps H prev k xs β := by
  obtain ⟨sub,num,can⟩ := l.spec c cut valid
  rw [can.screen_iff_minor c cut valid,localSupport_of_subset sub,num]
  exact ⟨fun p => ⟨can,p⟩,fun ⟨_,e⟩ => e⟩

/-- A local graph representation. The search direction concerns every
listed path. The reconstruction direction concerns only the selected
nonzero directions. No basis or spanning conclusion is assumed. -/
def Represents (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (H : Wall n r N)
    (prev : Cache n r N F) (k : ℕ) (g : Packet n r N F) : Prop :=
  Traversal.Displays g.live g.image ∧
  (∀ e ∈ (g.traversal s Z t j H).run.1.picks, ray g.coeff g.image e ≠ 0 →
    listed s Z t j H prev k (g.path e) ∧
    Shell.Chain.Band.Two (ray g.coeff g.image e) ∧
    ∀ β, minor s Z t j ps H prev k (g.path e) β ↔ β (ray g.coeff g.image e) ≠ 0) ∧
  ∃ G, Preserves g.coeff (tree g.edges) G ∧ (∀ i l, G i l → G l i) ∧
    ∀ xs, listed s Z t j H prev k xs → ∀ β, minor s Z t j ps H prev k xs β →
      ∃ e, G e.src e.dst ∧ β (ray g.coeff g.image e) ≠ 0

theorem Represents.valid {g : Packet n r N F} (w : g.Represents s Z t j ps H prev k)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (pos : 0 < k) :
    (g.panel s Z t j H).Valid (localSupport univ H) k (Named.LocalTest s Z t j ps H) := by
  obtain ⟨images,pick,G,small,sym,detect⟩ := w
  refine canonical_display c cut valid pos (g.planned s Z t j H) g.supports images
    small (fun _ _ e => Or.symm e) sym ?_ ?_
  · intro e me β first
    have nz : ray g.coeff g.image e ≠ 0 := fun eq => first ((congrArg β eq).trans (map_zero β))
    obtain ⟨l,two,hit⟩ := pick e me nz
    obtain ⟨sub,num,can⟩ := l.spec c cut valid
    exact ⟨sub,num,two,can,fun a => (l.screen c cut valid a).trans (hit a)⟩
  · intro P sub len can β pass
    obtain ⟨xs,m,pre,last,eq,size⟩ := (canonical_iff c cut valid).mp ⟨sub,len,can⟩
    have l : listed s Z t j H prev k xs := ⟨m,pre,last,size⟩
    apply detect xs l β
    rw [← l.screen c cut valid,eq]
    exact pass

end Packet
end UMP.HI.PhaseLink.Reduced.Static
