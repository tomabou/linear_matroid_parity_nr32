import UMP.WallCrossMassHit

/-! # Detection and recovery in a pruned packet of adaptive transfers -/
namespace UMP.HI.PhaseLink.Reduced.Static
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.TreeBasis
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {i : ℕ}

open Shell.Chain Shell.Chain.Probe
namespace Join
open Records Records.Plan
variable [Field F] [DecidableEq F]
section
variable (s Z t j H prev ps i) (rule : Sweep.Next (table s Z t j H prev).length)
    (rows : List (PointAt s Z t j H prev))
    (col : Visible.ColumnsFor prev (highEnds s Z t j H prev i))

def adaptive :=
  let ends := highEnds s Z t j H prev i
  let xy := adaptedEdges s Z t j H prev (i+1) rule
  let owner := projectPos s Z t j H prev i
  let edges := Visible.highEdges prev ends xy owner
  let path := Visible.highPath prev ends rows xy owner (adaptedPath s Z t j H prev ps (i+1) rule)
  (Visible.packet s Z t j H prev ends col edges path).prune

theorem adaptive_size :
    let p := adaptive s Z t j H prev ps i rule rows col
    p.2.edges.length ≤ p.2.size ∧
    p.2.size ≤ (highEnds s Z t j H prev i).length+1 ∧
    p.1 ≤ 2 * (adaptedEdges s Z t j H prev (i+1) rule).length := by
  let ends := highEnds s Z t j H prev i
  let xy := adaptedEdges s Z t j H prev (i+1) rule
  let owner := projectPos s Z t j H prev i
  let edges := Visible.highEdges prev ends xy owner
  let path := Visible.highPath prev ends rows xy owner (adaptedPath s Z t j H prev ps (i+1) rule)
  let g := Visible.packet s Z t j H prev ends col edges path
  have len : g.edges.length = xy.length := List.length_map _
  obtain ⟨_,count,pops⟩ := g.prune_spec
  rw [len] at pops
  exact ⟨count,Visible.size_le prev ends,pops⟩
end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

theorem adaptive_represents (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : i < limit s Z t j H) (high : t.tick H < beginAt s Z t j H + (i+1))
    {rule : Sweep.Next (table s Z t j H prev).length}
    (run : Sweep.ValidSteps
      (expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) (i+1) 0)
      (recoveryGrade s Z t j H (i+1) (table s Z t j H prev))
      (t.tick H) (beginAt s Z t j H) (beginAt s Z t j H + (i+1)) rule)
    (rows : List (PointAt s Z t j H prev))
    (col : Visible.ColumnsFor prev (highEnds s Z t j H prev i))
    (sub : ∀ u ∈ rows, u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) (i+1))
    (covers : ∀ u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) (i+1),
      ∃ w ∈ rows, profile s Z t j H prev (ds.map Step2.pivot) i u =
        profile s Z t j H prev (ds.map Step2.pivot) i w)
    (matchCoeff : ∀ a (b : ℕ), ((col a)[b]?).getD (0 : F) =
      ((Visible.highCol prev (highEnds s Z t j H prev i) rows
        (profile s Z t j H prev (ds.map Step2.pivot) i) a)[b]?).getD 0) :
    (adaptive s Z t j H prev (ds.map Step2.pivot) i rule rows col).2.Represents s Z t j
      (ds.map Step2.pivot) H prev (i+1) := by
  let log := ds.map Step2.pivot
  let ends := highEnds s Z t j H prev i
  let edges := adaptedEdges s Z t j H prev (i+1) rule
  let owner := projectPos s Z t j H prev i
  let path := adaptedPath s Z t j H prev log (i+1) rule
  let g := Visible.packet s Z t j H prev ends col (Visible.highEdges prev ends edges owner)
    (Visible.highPath prev ends rows edges owner path)
  have c := scheduleLog_contacts h good bound hit
  have inside : ∀ w ∈ table s Z t j H prev, w ∈ table s Z t j H prev := fun _ m => m
  have L := recovery_layout h good bound hit cut valid inside (k := i+1) hi
  have tight := expandedTest_complementary h good bound hit cut valid inside (i+1) 0
  refine Visible.high_preserves c cut valid hi rows edges owner
    (profile s Z t j H prev log i) path col g.prune.2.edges matchCoeff g.prune_spec.1 ?_ ?_
  · intro u mu v w edge nz
    have full := Sweep.Adapt.solve_sub run L tight high edge
    rw [high_direction h good bound hit cut valid hi high full] at nz ⊢
    obtain ⟨onTable,len,trace⟩ := adapted_restore h good bound hit cut valid run hi high (sub u mu) edge
    obtain ⟨listed,two,ok⟩ :=
      recover_spec h good bound hit cut valid (Nat.succ_pos i) hi onTable len nz trace
    exact ⟨listed,two,fun β => (ok β).mpr⟩
  · intro xs listed β pass
    obtain ⟨z,trace,live⟩ :=
      (recover_iff h good bound hit cut valid hi listed β).mpr pass
    obtain ⟨u₀,mu₀,v₀,w₀,edge₀,eq⟩ := high_detect h good bound hit cut valid hi high listed.1 trace
    let V := recoveryVector s Z t j H (i+1) (table s Z t j H prev)
    obtain ⟨u,mu,v,w,edge,live'⟩ := Sweep.Adapt.detect run L tight high (v := V) (β := β)
      mu₀ edge₀ ((congrArg β eq).trans_ne live)
    have full := Sweep.Adapt.solve_sub run L tight high edge
    obtain ⟨r,mr,same⟩ := covers u mu
    refine ⟨r,mr,v,w,edge,?_⟩
    have dir := high_direction h good bound hit cut valid hi high full u
    unfold Visible.highDir at dir
    rw [same] at dir
    exact (congrArg β dir).trans_ne live'

open Stream.Bands
section
variable (s Z t j H prev ps i) (rule : Sweep.Next (table s Z t j H prev).length)

def adaptiveSlim (es : List (Arc n r N F)) :=
  (adaptive s Z t j H prev ps i rule (uniqueRows s Z t j H prev ps i)
    (packedCols s Z t j H prev ps i es)).2

end
end Join
end UMP.HI.PhaseLink.Reduced.Static
