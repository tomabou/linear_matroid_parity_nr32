import UMP.WallVisiblePos
import UMP.WallVisibleStarBase
import UMP.WallRecoverNames
import UMP.WallRecoverScan

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

open Records.Plan Shell.Chain

variable [DecidableEq F] {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {v₁ v₂ : Node n r N} {l : ℕ} {xs : List (Records.Pair n r N F)}

theorem image_ofPos (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    {a : Pos xs} (grade : recoveryGrade s Z t j H (k+1) xs a = beginAt s Z t j H + (k+1))
    {u : Vertex prev (bucket s Z t j H prev l k)}
    (eq : key prev (bucket s Z t j H prev l k) u = ofPos xs a) :
    image s Z t j H prev (bucket s Z t j H prev l k) u =
      recoveryVector s Z t j H (k+1) xs a := by
  obtain ⟨x,mx,gr,lab,vec⟩ := pos_end grade
  rw [image,eq,← lab,recoveryVector,vec]
  exact (label_stage h good bound hit cut valid (onTable _ mx) gr).symm

theorem cover (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : k < l) (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    {a : Pos xs} (grade : recoveryGrade s Z t j H (k+1) xs a = beginAt s Z t j H + (k+1)) :
    ∃! u : Vertex prev (bucket s Z t j H prev l k),
      key prev (bucket s Z t j H prev l k) u = ofPos xs a ∧
      image s Z t j H prev (bucket s Z t j H prev l k) u =
        recoveryVector s Z t j H (k+1) xs a := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨x,mx,gr,lab,_⟩ := pos_end grade
  have mem : x ∈ bucket s Z t j H prev l k :=
    (bucket_mem hi).mpr ⟨onTable _ mx,gr⟩
  obtain ⟨u,eu,unique⟩ := bucket_key c cut valid hi mem
  have eq := eu.trans lab
  exact ⟨u,⟨eq,image_ofPos h good bound hit cut valid onTable grade eq⟩,
    fun v f => unique v (f.1.trans lab.symm)⟩

end UMP.HI.PhaseLink.Reduced.Static.Visible
