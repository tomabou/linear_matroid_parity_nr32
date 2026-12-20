import UMP.WallFrontLift
import UMP.WallHighPath
import UMP.WallTight
import UMP.WallRecoverPhysical

/-! # Upper directions in the full physical table

Only the list reconstructed for one edge is restricted. The forward
and backward lists use the entire table, with no enumeration of compatible
subsets. The unthinned pair graph still incurs a polynomial overhead.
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
variable (s Z t j H prev ps k)

abbrev PointAt := Position (table s Z t j H prev).length
def frontRows := rowsAt (expandedTest s Z t j H ps (table s Z t j H prev) k 0)
    (recoveryGrade s Z t j H k (table s Z t j H prev)) (t.tick H)
    (beginAt s Z t j H) (beginAt s Z t j H + k)
def backEdges := linksAt (expandedTest s Z t j H ps (table s Z t j H prev) k 0)
    (recoveryGrade s Z t j H k (table s Z t j H prev)) (t.tick H)
    (beginAt s Z t j H + k)

def selectedPath (u v w : PointAt s Z t j H prev) :=
  let ys := table s Z t j H prev
  let M := expandedTest s Z t j H ps ys k 0
  let a := recoveryGrade s Z t j H k ys
  let p := beginAt s Z t j H
  (joinPath M a (t.tick H) p (p+k) u v w).map ys.get

def oriented (u v w : PointAt s Z t j H prev) :=
  let ys := table s Z t j H prev
  direction (expandedTest s Z t j H ps ys k 0) (recoveryVector s Z t j H k ys) u v w

end
variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)

include h good bound hit cut valid in
theorem high_restore (cap : k ≤ limit s Z t j H)
    (high : t.tick H < beginAt s Z t j H + k) {u v w : PointAt s Z t j H prev}
    (mu : u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) k)
    (edge : (v,w) ∈ backEdges s Z t j H prev (ds.map Step2.pivot) k) :
    let ys := selectedPath s Z t j H prev (ds.map Step2.pivot) k u v w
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
  let seq := joinPath M a (t.tick H) p (p+k) u v w
  have inside : ∀ d ∈ full, d ∈ table s Z t j H prev := fun _ e => e
  have L := recovery_layout h good bound hit cut valid inside cap
  have tight := expandedTest_complementary h good bound hit cut valid inside k 0
  have len := joinPath_length L tight high mu edge
  refine ⟨?_,?_,?_⟩
  · intro d mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact full.get_mem q
  · exact (List.length_map ..).trans (len.trans (Nat.add_sub_cancel_left _ _))
  · obtain ⟨q,get,cover⟩ := map_cover full seq
    have sub := joinPath_in (v := V) L tight high mu edge q cover
    have vec : V ∘ Shell.Chain.choose q id = recoveryVector s Z t j H k ys :=
      funext (project_vector s Z t j H k q get)
    rw [restrict_test s Z t j H log k 0 q get,project_grade s Z t j H k q get,vec] at sub
    exact sub

include h good bound hit cut valid in
theorem high_detect (cap : k ≤ limit s Z t j H)
    (high : t.tick H < beginAt s Z t j H + k)
    (onTable : ∀ d ∈ xs, d ∈ table s Z t j H prev)
    {z : Node n r N ⊕ Node n r N → F}
    (path : recovery s Z t j H (ds.map Step2.pivot) xs k z) :
    ∃ u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) k, ∃ v w,
      (v,w) ∈ backEdges s Z t j H prev (ds.map Step2.pivot) k ∧
      oriented s Z t j H prev (ds.map Step2.pivot) k u v w = z := by
  let full := table s Z t j H prev
  have inside : ∀ d ∈ full, d ∈ table s Z t j H prev := fun _ e => e
  have sub (i : Fin xs.length) : ∃ a, full.get a = xs.get i :=
    List.mem_iff_get.mp (onTable _ (xs.get_mem i))
  choose q get using sub
  have L := recovery_layout h good bound hit cut valid inside cap
  have tight := expandedTest_complementary h good bound hit cut valid inside k 0
  exact (high_iff L tight high).mp (Recovered.high_project q
    (restrict_test s Z t j H (ds.map Step2.pivot) k 0 q get)
    (project_grade s Z t j H k q get) (project_vector s Z t j H k q get) high path)

end UMP.HI.PhaseLink.Reduced.Static.Join
