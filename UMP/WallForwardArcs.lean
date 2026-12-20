import UMP.WallForwardScan
import UMP.WallBandsMass

/-! # The actual directed descriptor stream implements the front predicate

Only nonzero descriptors in the bucket indexed by the *previous* grade
matter. The probe has its own absent key, even if its numerical vector
and grade accidentally agree with those of an ordinary port. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}

local instance portEqForwardArcs : DecidableEq (Records.Port n r N F) := portEq

abbrev FrontKey (n r N : ℕ) (F : Type) := Option (Records.Port n r N F)

section
variable (s Z t j H prev ps)

def frontKey (u : PointAt s Z t j H prev) : FrontKey n r N F :=
  if u = test _ then none else some (cell s Z t j H prev 0 u)

def directed (f : Stream.Frame n r N F) (es : List (Arc n r N F)) :
    List (FrontKey n r N F × FrontKey n r N F) :=
  let val := arcValue (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j ps)) f
  (es.filter fun e => decide (val e ≠ 0)).map
    fun e => Prod.map some some (Stream.Bands.endpoints f e)

theorem directed_le (f : Stream.Frame n r N F) (es : List (Arc n r N F)) :
    (directed s Z t j H ps f es).length ≤ es.length := by
  rw [directed,List.length_map]
  exact List.length_filter_le _ _

theorem directed_iff {i : ℕ} (hi : i < limit s Z t j H)
    (a b : FrontKey n r N F) :
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    (a,b) ∈ directed s Z t j H ps f ((prepare f l).get i).forward ↔
      ∃ u v, a = some u ∧ b = some v ∧ u.grade = beginAt s Z t j H + i ∧
        (u,v) ∈ activeKeys s Z t j H prev ps := by
  intro f l
  have base : f.start.grade = beginAt s Z t j H := rfl
  simp only [directed,activeKeys,List.mem_toFinset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨d,e⟩,⟨m,ne⟩,eq⟩
    obtain ⟨mem,gr⟩ := (Stream.Bands.forward_iff hi d e).mp m
    rw [base] at gr
    refine ⟨_,_,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm,gr,
      (d,e),⟨mem_arcs.mpr mem,ne⟩,rfl⟩
  · rintro ⟨u,v,rfl,rfl,gr,⟨d,e⟩,⟨mem,ne⟩,eq⟩
    change Stream.Bands.endpoints f (d,e) = (u,v) at eq
    refine ⟨(d,e),⟨(Stream.Bands.forward_iff hi d e).mpr ⟨mem_arcs.mp mem,?_⟩,ne⟩,?_⟩
    · rw [eq,base]
      exact gr
    · rw [eq];rfl

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem front_arc {i : ℕ} (hi : i < limit s Z t j H)
    (u v : PointAt s Z t j H prev) :
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let log := ds.map Step2.pivot
    let xs := table s Z t j H prev
    let g := recoveryGrade s Z t j H (2*t.tick H+1) xs
    (frontKey s Z t j H prev u,frontKey s Z t j H prev v) ∈
      directed s Z t j H log f ((prepare f l).get i).forward ↔
      g u = beginAt s Z t j H + i ∧ ordinaryTable s Z t j H log xs u v ≠ 0 := by
  dsimp only
  refine Iff.trans (directed_iff s Z t j H prev (ds.map Step2.pivot) hi _ _) ?_
  have q := ordinary_mem h good bound hit cut valid u v
  dsimp only at q
  rw [q]
  by_cases nu : u = test _
  · simp [frontKey,nu]
  by_cases nv : v = test _
  · simp [frontKey,nv]
  simp only [frontKey,nu,nv,ite_false,ne_eq,not_false_eq_true,true_and,Option.some.injEq]
  rw [show recoveryGrade s Z t j H (2*t.tick H+1) (table s Z t j H prev) u =
      (cell s Z t j H prev 0 u).grade by
    rw [cell,portAt_grade]; exact grade_off u nu]
  simp

end UMP.HI.PhaseLink.Reduced.Static.Join
