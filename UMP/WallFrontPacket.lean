import UMP.WallFrontRoute
import UMP.WallFrontLift
import UMP.WallRecoverJoin

/-! # Lower terminal graphs from the actual logged hit

This is the original graph specification, with its preservation,
detection and fixed-support recovery clauses. There are no proposed
graphs, bases, or reachability hypotheses in the statement.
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
variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

theorem low_represents (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : i < limit s Z t j H) (low : beginAt s Z t j H + (i+1) ≤ t.tick H) :
    (lowPacket s Z t j H (ds.map Step2.pivot) prev i).Represents s Z t j
      (ds.map Step2.pivot) H prev (i+1) := by
  let log := ds.map Step2.pivot
  let l := limit s Z t j H
  let ys := table s Z t j H prev
  let es := Visible.bucket s Z t j H prev l i
  let routes := routeAt s Z t j H log prev i es
  have c := scheduleLog_contacts h good bound hit
  have onTable : ∀ b ∈ ys, b ∈ table s Z t j H prev := fun _ m => m
  have route : routes = selectRoute prev ys (rowAt s Z t j H log prev (i+1)).history es :=
    route_eq hi es
  refine Visible.represents c cut valid hi routes ?_ ?_
  · intro a path picked nz
    rw [route] at picked
    obtain ⟨u,mem,eq,rfl⟩ := choose_route picked
    obtain ⟨part,num,gu,restored⟩ := restore_low (ps := log) (prev := prev) low u mem
    have image := Visible.image_ofPos h good bound hit cut valid onTable gu eq
    rw [image] at nz ⊢
    obtain ⟨listed,_,all⟩ :=
      recover_spec h good bound hit cut valid (Nat.succ_pos i) hi part num nz restored
    exact ⟨listed,fun β => (all β).mpr⟩
  · intro path listed β pass
    obtain ⟨z,recovered,live⟩ :=
      (recover_iff h good bound hit cut valid hi listed β).mpr pass
    obtain ⟨u,m,gu,vu⟩ := project_low low listed.1 recovered
    obtain ⟨a,⟨key,image⟩,_⟩ := Visible.cover h good bound hit cut valid hi onTable gu
    obtain ⟨path',found⟩ := route_some (ls := (rowAt s Z t j H log prev (i+1)).history)
      (ys := ys) (v := a) m key
    exact ⟨a,path',by rw [route]; exact found,(congrArg β (image.trans vu)).trans_ne live⟩

theorem low_panel (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : i < limit s Z t j H) (low : beginAt s Z t j H + (i+1) ≤ t.tick H) :
    ((lowPacket s Z t j H (ds.map Step2.pivot) prev i).panel s Z t j H).Valid
      (localSupport univ H) (i+1) (Named.LocalTest s Z t j (ds.map Step2.pivot) H) :=
  (low_represents h good bound hit cut valid hi low).valid
    (scheduleLog_contacts h good bound hit) cut valid (Nat.succ_pos i)

end UMP.HI.PhaseLink.Reduced.Static.Join
