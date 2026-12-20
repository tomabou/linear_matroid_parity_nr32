import UMP.UnitAtlas

/-! # Two linear distribution passes on the names of positive cuts -/
namespace UMP.UnitSearch.Atlas
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H K : Wall n r N}

def weight (a : Atlas (Node n r N)) (p : Slot (Node n r N)) := (a.members p).length

def firstID (a : Atlas (Node n r N)) (p : Slot (Node n r N)) :=
  ((a.members p).head?.map wallID).getD 0

def schedule (a : Atlas (Node n r N)) :=
  UnitRadix.two (width n r N+1) a.weight a.firstID a.ring

def volume (a : Atlas (Node n r N)) := (a.ring.map a.weight).sum

private theorem rank_iff {I K : Type} [DecidableEq I] [LinearOrder K] (d : I → K)
    (inj : Function.Injective d) (l : List I) (nd : l.Nodup) :
    (let _ := LinearOrder.lift' d inj
     l.toFinset.sort (· ≥ ·)) = l ↔ l.Pairwise (fun x y => d y ≤ d x) := by
  let _ := LinearOrder.lift' d inj
  exact List.toFinset_sort (· ≥ ·) nd

namespace Valid
variable (v : Sound a t j)
include v

theorem volume_eq (s : UMP.Selection n) (Z : Finset (Fin r)) :
    a.volume = ∑ H ∈ cuts s Z t j, H.card := by
  rw [volume,← v.enumeration s Z,List.sum_toFinset _ v.unique,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p m => v.count m)

theorem length_le : a.ring.length ≤ a.volume := by
  have u := List.sum_le_sum (f := fun _ => 1) (g := a.weight) (l := a.ring)
    (fun p m => show 1 ≤ a.weight p from (card_pos.mpr (v.inhabited m)).trans_eq (v.count m).symm)
  simpa [volume] using u

theorem word (m : p ∈ a.ring) : (a.members p).map wallID = wallKey (a.set p) := by
  have w := v.sorted m
  have nd : (a.members p).Nodup := w.symm ▸ (all _ _ _).1.filter _
  have pw : (a.members p).Pairwise (fun x y => wallID x ≤ wallID y) := by
    rw [w]
    exact ((ordered _ _ _).filter _).imp (fun h => le_of_lt h)
  have sorted := ((List.toFinset_sort (· ≤ ·) (nd.map wallID_inj)).mpr
    (List.pairwise_map.mpr pw)).symm
  have e : ((a.members p).map wallID).toFinset = (a.set p).image wallID := by
    ext i; simp [set,Page.set,members]
  rw [e] at sorted
  exact sorted

theorem min_eq (m : p ∈ a.ring) : a.firstID p = minimumID (a.set p) := by
  obtain ⟨xs,e⟩ := key_head (v.inhabited m)
  rw [firstID,← List.head?_map,v.word m,e]; rfl

theorem perm : a.schedule.Perm a.ring ∧
    (a.schedule.map a.set).Pairwise (fun x y => smallKey y ≤ smallKey x) := by
  have w (p) (m : p ∈ a.ring) : a.weight p < width n r N+1 := by
    rw [weight,v.count m]
    exact Nat.lt_succ_of_le (key_bounds _).1
  have u (p) (m : p ∈ a.ring) : a.firstID p < width n r N+1 := by
    rw [v.min_eq m]
    exact Nat.lt_succ_of_le (key_bounds _).2.le
  obtain ⟨e,pw⟩ := UnitRadix.two_spec v.nd w u
  refine ⟨e,List.pairwise_map.mpr (pw.imp_of_mem ?_)⟩
  intro p q hp hq le
  have cp := e.mem_iff.mp hp
  have cq := e.mem_iff.mp hq
  simpa only [smallKey,weight,v.count cp,v.count cq,v.min_eq cp,v.min_eq cq] using le

theorem scheduled : p ∈ a.schedule ↔ p ∈ a.ring := v.perm.1.mem_iff

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}

theorem ranked_sub (c : Contacts h t j ps) {l : List (Slot (Node n r N))}
    (sub : l.Sublist a.schedule) :
    l.map a.set = scheduleWalls (l.map a.set).toFinset := by
  have per := v.perm
  have nd := (per.1.symm.map a.set).nodup v.unique
  have sm (H) (m : H ∈ l.map a.set) : H ∈ cuts s Z t j := by
    obtain ⟨p,u,rfl⟩ := List.mem_map.mp m
    exact v.here s Z (v.scheduled.mp (sub.subset u))
  have pw : (l.map a.set).Pairwise (fun x y => key y ≤ key x) :=
    (per.2.sublist (sub.map _)).imp_of_mem fun x y e => (compare_key c (sm _ y) (sm _ x)).mp e
  exact ((rank_iff key key_inj _ (nd.sublist (sub.map _))).mpr pw).symm

theorem full (c : Contacts h t j ps) :
    a.schedule.map a.set = scheduleWalls (cuts s Z t j) := by
  have eq : (a.schedule.map a.set).toFinset = cuts s Z t j := by
    rw [← v.enumeration s Z]
    ext H; simp only [List.mem_toFinset,(v.perm.1.map a.set).mem_iff]
  exact (v.ranked_sub c (List.Sublist.refl _)).trans (congrArg scheduleWalls eq)

end Valid
end UMP.UnitSearch.Atlas
