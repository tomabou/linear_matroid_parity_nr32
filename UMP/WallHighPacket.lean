import UMP.WallHighFull
import UMP.WallExpandCopy
import UMP.WallHighPositions
import UMP.WallVisibleHigh
import UMP.WallRecoverJoin

/-! # A concrete upper terminal graph

A profile is a full list of reachable row coefficients. Equal entrances
have identical numerical and private coefficients. Edges are read from
the physical graph before this identification. Only the witness chosen
by the traversal needs to be traced back.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H C : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {d : Plan n r N}
open Shell.Chain Shell.Chain.Probe
variable [Field F] [DecidableEq F]
variable {i k l : ℕ}

section
variable (s Z t j H prev ps i)

def profile (u : PointAt s Z t j H prev)
    (a : Visible.Vertex prev (highEnds s Z t j H prev i)) :=
  expandedTest s Z t j H ps (table s Z t j H prev) (i+1) 0 u
    (repPos s Z t j H prev i a)

def highPacket :=
  let ends := highEnds s Z t j H prev i
  let rows := frontRows s Z t j H prev ps (i+1)
  let edges := backEdges s Z t j H prev ps (i+1)
  Visible.high s Z t j H prev ends rows edges (projectPos s Z t j H prev i)
    (profile s Z t j H prev ps i) (selectedPath s Z t j H prev ps (i+1))

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
variable (hi : i < limit s Z t j H) (high : t.tick H < beginAt s Z t j H + (i+1))

include h good bound hit cut valid hi in
theorem profile_eq {v : PointAt s Z t j H prev}
    (grade : recoveryGrade s Z t j H (i+1) (table s Z t j H prev) v = beginAt s Z t j H + (i+1))
    (u : PointAt s Z t j H prev) :
    profile s Z t j H prev (ds.map Step2.pivot) i u (projectPos s Z t j H prev i v) =
      expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) (i+1) 0 u v := by
  have c := scheduleLog_contacts h good bound hit
  have eq := (repPos_spec h good bound hit cut valid hi grade).1
  exact (copy_col c cut (prev := prev) (fun _ m => m) (i+1) 0
    (graded_not_helper grade) eq.symm u).symm

include h good bound hit cut valid hi high in
theorem high_direction {v w : PointAt s Z t j H prev}
    (edge : (v,w) ∈ backEdges s Z t j H prev (ds.map Step2.pivot) (i+1))
    (u : PointAt s Z t j H prev) :
    Visible.highDir s Z t j H prev (highEnds s Z t j H prev i)
      (projectPos s Z t j H prev i) (profile s Z t j H prev (ds.map Step2.pivot) i) u v w =
    oriented s Z t j H prev (ds.map Step2.pivot) (i+1) u v w := by
  have sub : ∀ e ∈ table s Z t j H prev, e ∈ table s Z t j H prev := fun _ e => e
  have L := recovery_layout h good bound hit cut valid sub (k := i+1) hi
  have tight := expandedTest_complementary h good bound hit cut valid sub (i+1) 0
  obtain ⟨gv,gw,_⟩ := (links_iff tight high (L.cap.trans (Nat.sub_le _ _))).mp edge
  rw [Visible.highDir,profile_eq h good bound hit cut valid hi gv,
    profile_eq h good bound hit cut valid hi gw,
    (projectPos_spec h good bound hit cut valid hi gv).2,
    (projectPos_spec h good bound hit cut valid hi gw).2]
  rfl

include h good bound hit cut valid hi high in
theorem high_represents :
    (highPacket s Z t j H prev (ds.map Step2.pivot) i).Represents s Z t j
      (ds.map Step2.pivot) H prev (i+1) := by
  let log := ds.map Step2.pivot
  let rows := frontRows s Z t j H prev log (i+1)
  let edges := backEdges s Z t j H prev log (i+1)
  have c := scheduleLog_contacts h good bound hit
  refine Visible.high_represents c cut valid hi rows edges (projectPos s Z t j H prev i)
    (profile s Z t j H prev log i) (selectedPath s Z t j H prev log (i+1)) ?_ ?_
  · intro u mu v w edge nz
    rw [high_direction h good bound hit cut valid hi high edge] at nz ⊢
    obtain ⟨onTable,len,path⟩ := high_restore h good bound hit cut valid hi high mu edge
    obtain ⟨listed,two,ok⟩ :=
      recover_spec h good bound hit cut valid (Nat.succ_pos i) hi onTable len nz path
    exact ⟨listed,two,fun β => (ok β).mpr⟩
  · intro xs listed β pass
    obtain ⟨z,path,live⟩ :=
      (recover_iff h good bound hit cut valid hi listed β).mpr pass
    obtain ⟨u,mu,v,w,edge,eq⟩ := high_detect h good bound hit cut valid hi high listed.1 path
    exact ⟨u,mu,v,w,edge,(congrArg β
      ((high_direction h good bound hit cut valid hi high edge u).trans eq)).trans_ne live⟩

end UMP.HI.PhaseLink.Reduced.Static.Join
