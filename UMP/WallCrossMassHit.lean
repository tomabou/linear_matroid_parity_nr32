import UMP.WallCrossMassPath
import UMP.WallRecoverMain

/-! # Restriction to the actual physical support of an adaptive path -/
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
variable (s Z t j H prev ps k) (rule : Sweep.Next (table s Z t j H prev).length)

def adaptedEdges := Sweep.Adapt.result
    (recoveryGrade s Z t j H k (table s Z t j H prev)) (t.tick H) rule
    (beginAt s Z t j H + k)

def adaptedPath (u v w : PointAt s Z t j H prev) :=
  let ys := table s Z t j H prev
  let M := expandedTest s Z t j H ps ys k 0
  let a := recoveryGrade s Z t j H k ys
  let p := beginAt s Z t j H
  (Sweep.Adapt.compactJoin M a (t.tick H) p rule (p+k) u v w).map ys.get

end
variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)

include h good bound hit cut valid in
theorem adapted_restore {rule : Sweep.Next (table s Z t j H prev).length}
    (run : Sweep.ValidSteps
      (expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k 0)
      (recoveryGrade s Z t j H k (table s Z t j H prev))
      (t.tick H) (beginAt s Z t j H) (beginAt s Z t j H + k) rule)
    (cap : k ≤ limit s Z t j H)
    (high : t.tick H < beginAt s Z t j H + k) {u v w : PointAt s Z t j H prev}
    (mu : u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) k)
    (edge : (v,w) ∈ adaptedEdges s Z t j H prev k rule) :
    let ys := adaptedPath s Z t j H prev (ds.map Step2.pivot) k rule u v w
    (∀ d ∈ ys, d ∈ table s Z t j H prev) ∧ ys.length = k ∧
    recovery s Z t j H (ds.map Step2.pivot) ys k
      (oriented s Z t j H prev (ds.map Step2.pivot) k u v w) := by
  intro ys
  let full := table s Z t j H prev
  let log := ds.map Step2.pivot
  let M := expandedTest s Z t j H log full k 0
  let a := recoveryGrade s Z t j H k full
  let p := beginAt s Z t j H
  let V := recoveryVector s Z t j H k full
  let seq := Sweep.Adapt.compactJoin M a (t.tick H) p rule (p+k) u v w
  have inside : ∀ d ∈ full, d ∈ table s Z t j H prev := fun _ e => e
  have L := recovery_layout h good bound hit cut valid inside cap
  have len := Sweep.Adapt.compactJoin_length run L high mu edge
  refine ⟨?_,?_,?_⟩
  · intro d mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact full.get_mem q
  · exact (List.length_map ..).trans (len.trans (Nat.add_sub_cancel_left _ _))
  · obtain ⟨q,get,cover⟩ := map_cover full seq
    have sub := Sweep.Adapt.compactJoin_in (v := V) run L high mu edge q cover
    have vec : V ∘ Shell.Chain.choose q id = recoveryVector s Z t j H k ys :=
      funext (project_vector s Z t j H k q get)
    rw [restrict_test s Z t j H log k 0 q get,project_grade s Z t j H k q get,vec] at sub
    exact sub

end UMP.HI.PhaseLink.Reduced.Static.Join
