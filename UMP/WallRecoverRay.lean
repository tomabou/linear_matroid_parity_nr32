import UMP.WallPacketReduce
import UMP.WallRecordMinor

/-! # Recovery on one fixed physical support

One implication between all linear tests determines a nonzero ray. At
a wall, apply this to the actual decoded support, then use the ray to
supply the reverse implication required by the original packet predicate.
The path never depends on the test. -/

namespace UMP.Shell

variable {E F : Type} [Field F] [AddCommGroup E] [Module F E]

/-- The quantifier over tests is inside the choice of both vectors. -/
theorem ray_of_one_way {z w : E} (nz : z ≠ 0)
    (forward : ∀ β : E →ₗ[F] F, β z ≠ 0 → β w ≠ 0) :
    ∃ c : Fˣ, z = c • w := by
  have mem : z ∈ Submodule.span F ({w} : Set E) :=
    span_iff_detect.mpr fun β hit => ⟨w,rfl,forward β hit⟩
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp mem
  have na : a ≠ 0 := fun e => nz (eq.symm.trans (by rw [e,zero_smul]))
  exact ⟨Units.mk0 a na,eq.symm⟩

theorem tests_of_one_way {z w : E} (nz : z ≠ 0)
    (forward : ∀ β : E →ₗ[F] F, β z ≠ 0 → β w ≠ 0) :
    ∀ β : E →ₗ[F] F, β w ≠ 0 ↔ β z ≠ 0 := by
  obtain ⟨c,hc⟩ := ray_of_one_way nz forward
  intro β
  refine ⟨fun hit => ?_,forward β⟩
  rw [hc,Units.smul_def,map_smul,smul_eq_mul]
  exact mul_ne_zero c.ne_zero hit

end UMP.Shell

namespace UMP.HI.PhaseLink.Reduced.Static.Packet
open Dictionary Config Cover Finset Augment Peel Reverse
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis Records.Plan
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {prev : Cache n r N F} {k : ℕ}
    {xs : List (Records.Pair n r N F)} {z : Node n r N ⊕ Node n r N → F}

theorem listed.minor_iff_eval (l : listed s Z t j H prev k xs)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (pos : 0 < k) (β : Action n r N F) :
    minor s Z t j ps H prev k xs β ↔
      β (localColumn s Z t j ps H (decode s Z t j H (extract xs))) ≠ 0 := by
  obtain ⟨sub,num,can⟩ := l.spec c cut valid
  rw [← Named.localTest_iff,can.local_iff_minor c cut valid sub num pos]
  exact ⟨fun ⟨_,hit⟩ => hit,fun hit => ⟨can,hit⟩⟩

theorem listed.recover_one_way (l : listed s Z t j H prev k xs)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (pos : 0 < k) (nz : z ≠ 0)
    (pass : ∀ β : Action n r N F, β z ≠ 0 → minor s Z t j ps H prev k xs β) :
    ∀ β : Action n r N F, minor s Z t j ps H prev k xs β ↔ β z ≠ 0 := by
  intro β
  rw [l.minor_iff_eval c cut valid pos]
  exact Shell.tests_of_one_way nz
    (fun a hit => (l.minor_iff_eval c cut valid pos a).mp (pass a hit)) β

/-- One successful test suffices to recover prefix closure and genuine
final exits. All intermediate stages, including gaps, remain available. -/
theorem listed_of_expanded {J : Type} [Fintype J] [DecidableEq J]
    (onTable : ∀ p ∈ xs, p ∈ Records.table s Z t j H prev) (num : xs.length = k)
    {B : Matrix (Address xs J) (Address xs J) F}
    (quiet : ∀ i : Fin xs.length, (xs.get i).exit.value = 0 →
      ∀ u, B (.inr (.inl i)) u = 0)
    (nz : (Shell.Chain.expanded (owner xs) (step xs) B).det ≠ 0) :
    listed s Z t j H prev k xs :=
  ⟨onTable,Shell.Chain.prefix_of_det _ _ B nz,ends_of_det quiet nz,num⟩

theorem listed_of_supplied {J : Type} [Fintype J] [DecidableEq J]
    (onTable : ∀ p ∈ xs, p ∈ Records.table s Z t j H prev) (num : xs.length = k)
    (other : Matrix (Address xs J) (Address xs J) F)
    (forms : Fin xs.length → Address xs J → Action n r N F)
    (nz : (Shell.Chain.expanded (owner xs) (step xs) (supply xs other forms)).det ≠ 0) :
    listed s Z t j H prev k xs := by
  refine listed_of_expanded onTable num ?_ nz
  intro i zero u
  change forms i u (xs.get i).exit.value = 0
  rw [zero,map_zero]

/-- No search for a second path is involved. A single functional first
fixes legality of the record list. The same list is used for every test. -/
theorem recover_expanded
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (pos : 0 < k)
    (onTable : ∀ p ∈ xs, p ∈ Records.table s Z t j H prev) (num : xs.length = k)
    {B : Action n r N F → Matrix (Address xs Bool) (Address xs Bool) F}
    (quiet : ∀ β i, (xs.get i).exit.value = 0 → ∀ u, B β (.inr (.inl i)) u = 0)
    (reduce : listed s Z t j H prev k xs → ∀ β,
      (Shell.Chain.expanded (owner xs) (step xs) (B β)).det ≠ 0 →
        minor s Z t j ps H prev k xs β)
    (nz : z ≠ 0)
    (pass : ∀ β, β z ≠ 0 → (Shell.Chain.expanded (owner xs) (step xs) (B β)).det ≠ 0) :
    listed s Z t j H prev k xs ∧
      ∀ β, minor s Z t j ps H prev k xs β ↔ β z ≠ 0 := by
  obtain ⟨β₀,hit⟩ := Module.Projective.exists_dual_ne_zero F nz
  have l := listed_of_expanded onTable num (quiet β₀) (pass β₀ hit)
  exact ⟨l,l.recover_one_way c cut valid pos nz (fun β b => reduce l β (pass β b))⟩

variable [DecidableEq F] {g : Packet n r N F}

/-- The graph side need only certify one implication per fixed pick.
Detection continues to allow its witness edge to depend on the test. -/
theorem represents_of_one_way
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (pos : 0 < k)
    (images : Traversal.Displays g.live g.image)
    (paths : ∀ e ∈ (g.traversal s Z t j H).run.1.picks, ray g.coeff g.image e ≠ 0 →
      listed s Z t j H prev k (g.path e) ∧
      Shell.Chain.Band.Two (ray g.coeff g.image e) ∧
      ∀ β : Action n r N F, β (ray g.coeff g.image e) ≠ 0 →
        minor s Z t j ps H prev k (g.path e) β)
    {G : Fin g.size → Fin g.size → Prop}
    (pres : Preserves g.coeff (tree g.edges) G) (sym : ∀ i l, G i l → G l i)
    (detect : ∀ xs, listed s Z t j H prev k xs → ∀ β,
      minor s Z t j ps H prev k xs β → ∃ e, G e.src e.dst ∧ β (ray g.coeff g.image e) ≠ 0) :
    g.Represents s Z t j ps H prev k := by
  refine ⟨images,?_,G,pres,sym,detect⟩
  intro e mem nz
  obtain ⟨l,two,pass⟩ := paths e mem nz
  exact ⟨l,two,l.recover_one_way c cut valid pos nz pass⟩

end UMP.HI.PhaseLink.Reduced.Static.Packet
