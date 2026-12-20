import UMP.WallRecoverExpanded
import UMP.WallJoinDet

/-! # Recovery and detection on a concrete selected list

All ordinary entries are evaluated at the zero functional. The direction
of a recovered path is fixed before the external functional is chosen.
The list need only be made of physical records of the requested length.
No ordering, prefix closure, terminal status, balance or nonsingularity
is assumed for the reconstruction direction. -/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse
open Records Records.Plan Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {k : ℕ}

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ} {z : Node n r N ⊕ Node n r N → F}

section
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)

include h good bound hit mh valid

/-- In particular, no nonzero test of any kind is possible on a list
missing an intermediate private step. -/
theorem recoverList_iff (cap : k ≤ limit s Z t j H)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (num : xs.length = k)
    (β : Test n r N F) :
    (∃ z ∈ recoverList s Z t j H (ds.map Step2.pivot) xs k, β z ≠ 0) ↔
      Packet.listed s Z t j H prev k xs ∧ Packet.minor s Z t j (ds.map Step2.pivot) H prev k xs β := by
  have c := scheduleLog_contacts h good bound hit
  exact (recoverList_det h good bound hit mh valid cap onTable num β).trans
    (expanded_iff c mh valid onTable num β)

theorem recover_iff (cap : k ≤ limit s Z t j H)
    (l : Packet.listed s Z t j H prev k xs) (β : Test n r N F) :
    (∃ z, recovery s Z t j H (ds.map Step2.pivot) xs k z ∧ β z ≠ 0) ↔
      Packet.minor s Z t j (ds.map Step2.pivot) H prev k xs β := by
  have e := recoverList_iff h good bound hit mh valid cap l.1 l.2.2.2 β
  simp only [recoverList_mem h good bound hit mh valid cap l.1,and_iff_right l] at e
  exact e

/-- A single nonzero vector, with no assumed support for it, suffices.
The first detecting test certifies legality of the same list on which
the remaining tests are evaluated. -/
theorem recover_spec (pos : 0 < k) (cap : k ≤ limit s Z t j H)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (num : xs.length = k)
    (nz : z ≠ 0) (path : recovery s Z t j H (ds.map Step2.pivot) xs k z) :
    Packet.listed s Z t j H prev k xs ∧ Band.Two z ∧
    ∀ β, Packet.minor s Z t j (ds.map Step2.pivot) H prev k xs β ↔ β z ≠ 0 := by
  have c := scheduleLog_contacts h good bound hit
  have mem := (recoverList_mem h good bound hit mh valid cap onTable).mpr path
  have pass (β : Test n r N F) (live : β z ≠ 0) :=
    (recoverList_iff h good bound hit mh valid cap onTable num β).mp ⟨z,mem,live⟩
  obtain ⟨β₀,live⟩ := Module.Projective.exists_dual_ne_zero F nz
  obtain ⟨l,success⟩ := pass β₀ live
  have det := (minor_iff c mh valid l β₀).mp success
  have L := recovery_layout h good bound hit mh valid onTable cap
  have sh := Probe.physical_shape L (expandedTest_complementary h good bound hit mh valid
      onTable k β₀) det
  exact ⟨l,recovered_sparse h good bound hit mh valid onTable l.2.1 cap sh path,
    l.recover_one_way c mh valid pos nz (fun a ha => (pass a ha).2)⟩

theorem recover_column (pos : 0 < k) (cap : k ≤ limit s Z t j H)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (num : xs.length = k)
    (nz : z ≠ 0) (path : recovery s Z t j H (ds.map Step2.pivot) xs k z) :
    let P := decode s Z t j H (extract xs)
    P ⊆ localSupport univ H ∧ P.card = k ∧ Band.Two z ∧
      ∃ u : Fˣ, z = u • localColumn s Z t j (ds.map Step2.pivot) H P := by
  intro P
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨l,two,correct⟩ := recover_spec h good bound hit mh valid pos cap onTable num nz path
  obtain ⟨sub,size,_⟩ := l.spec c mh valid
  exact ⟨sub,size,two,Shell.ray_of_one_way (F := F) nz
    (fun a ha => (l.minor_iff_eval c mh valid pos a).mp ((correct a).mpr ha))⟩

theorem recover_detect {P : UMP.Selection n}
    (inside : P ⊆ localSupport univ H) (len : P.card = k) (pos : 0 < k)
    (cap : k ≤ limit s Z t j H)
    (β : Test n r N F) (ok : Named.LocalTest s Z t j (ds.map Step2.pivot) H P β) :
    ∃ xs, (∀ p ∈ xs, p ∈ table s Z t j H prev) ∧ xs.length = k ∧
      ∃ z ∈ recoverList s Z t j H (ds.map Step2.pivot) xs k, β z ≠ 0 := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨xs,mem,num,nz⟩ := physical_detect c mh valid inside len pos β ok
  exact ⟨xs,mem,num,(recoverList_iff h good bound hit mh valid cap mem num β).mpr
    ((expanded_iff c mh valid mem num β).mp nz)⟩

end

end UMP.HI.PhaseLink.Reduced.Static.Join
