import UMP.WallBandsDetect
import UMP.WallRecoverSweepHit
import UMP.WallTrimCost

/-! # Real wall packets from swept physical links

The upper constructor uses neither the complete list of pairwise links
nor a backward tape of all physical pairs. The same retained links are
used for choosing a direction and for finding its path. The bound below
charges the terminal packets. Building the dense transition supports
and recomputation during backtracking are outside this count.
-/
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
variable (s Z t j H prev ps i)
    (rows : List (PointAt s Z t j H prev))
    (col : Visible.ColumnsFor prev (highEnds s Z t j H prev i))

def swept :=
  let ends := highEnds s Z t j H prev i
  let xy := sweepEdges s Z t j H prev ps (i+1)
  let owner := projectPos s Z t j H prev i
  let edges := Visible.highEdges prev ends xy owner
  let path := Visible.highPath prev ends rows xy owner (sweepPath s Z t j H prev ps (i+1))
  (Visible.packet s Z t j H prev ends col edges path).prune

theorem swept_size :
    let p := swept s Z t j H prev ps i rows col
    p.2.edges.length ≤ p.2.size ∧
    p.2.size ≤ (highEnds s Z t j H prev i).length+1 ∧
    p.1 ≤ 2 * (sweepEdges s Z t j H prev ps (i+1)).length := by
  let ends := highEnds s Z t j H prev i
  let xy := sweepEdges s Z t j H prev ps (i+1)
  let owner := projectPos s Z t j H prev i
  let edges := Visible.highEdges prev ends xy owner
  let path := Visible.highPath prev ends rows xy owner (sweepPath s Z t j H prev ps (i+1))
  let g := Visible.packet s Z t j H prev ends col edges path
  have len : g.edges.length = xy.length := List.length_map _
  obtain ⟨_,count,pops⟩ := g.prune_spec
  rw [len] at pops
  exact ⟨count,Visible.size_le prev ends,pops⟩
end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

theorem swept_represents (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : i < limit s Z t j H) (high : t.tick H < beginAt s Z t j H + (i+1))
    (rows : List (PointAt s Z t j H prev))
    (col : Visible.ColumnsFor prev (highEnds s Z t j H prev i))
    (sub : ∀ u ∈ rows, u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) (i+1))
    (covers : ∀ u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) (i+1),
      ∃ w ∈ rows, profile s Z t j H prev (ds.map Step2.pivot) i u =
        profile s Z t j H prev (ds.map Step2.pivot) i w)
    (matchCoeff : ∀ a (b : ℕ), ((col a)[b]?).getD (0 : F) =
      ((Visible.highCol prev (highEnds s Z t j H prev i) rows
        (profile s Z t j H prev (ds.map Step2.pivot) i) a)[b]?).getD 0) :
    (swept s Z t j H prev (ds.map Step2.pivot) i rows col).2.Represents s Z t j
      (ds.map Step2.pivot) H prev (i+1) := by
  let log := ds.map Step2.pivot
  let ends := highEnds s Z t j H prev i
  let edges := sweepEdges s Z t j H prev log (i+1)
  let owner := projectPos s Z t j H prev i
  let path := sweepPath s Z t j H prev log (i+1)
  let g := Visible.packet s Z t j H prev ends col (Visible.highEdges prev ends edges owner)
    (Visible.highPath prev ends rows edges owner path)
  have c := scheduleLog_contacts h good bound hit
  have inside : ∀ w ∈ table s Z t j H prev, w ∈ table s Z t j H prev := fun _ m => m
  have L := recovery_layout h good bound hit cut valid inside (k := i+1) hi
  have tight := expandedTest_complementary h good bound hit cut valid inside (i+1) 0
  refine Visible.high_preserves c cut valid hi rows edges owner
    (profile s Z t j H prev log i) path col g.prune.2.edges matchCoeff g.prune_spec.1 ?_ ?_
  · intro u mu v w edge nz
    have full := Sweep.solve_sub L tight high edge
    rw [high_direction h good bound hit cut valid hi high full] at nz ⊢
    obtain ⟨onTable,len,trace⟩ := sweep_restore h good bound hit cut valid hi high (sub u mu) edge
    obtain ⟨listed,two,ok⟩ :=
      recover_spec h good bound hit cut valid (Nat.succ_pos i) hi onTable len nz trace
    exact ⟨listed,two,fun β => (ok β).mpr⟩
  · intro xs listed β pass
    obtain ⟨z,trace,live⟩ :=
      (recover_iff h good bound hit cut valid hi listed β).mpr pass
    obtain ⟨u₀,mu₀,v₀,w₀,edge₀,eq⟩ := high_detect h good bound hit cut valid hi high listed.1 trace
    let V := recoveryVector s Z t j H (i+1) (table s Z t j H prev)
    obtain ⟨u,mu,v,w,edge,live'⟩ := Sweep.detect L tight high (v := V) (β := β)
      mu₀ edge₀ ((congrArg β eq).trans_ne live)
    have full := Sweep.solve_sub L tight high edge
    obtain ⟨r,mr,same⟩ := covers u mu
    refine ⟨r,mr,v,w,edge,?_⟩
    have dir := high_direction h good bound hit cut valid hi high full u
    unfold Visible.highDir at dir
    rw [same] at dir
    exact (congrArg β dir).trans_ne live'

open Stream.Bands
section
variable (s Z t j H prev ps i)

def sweptSlim (es : List (Arc n r N F)) :=
  (swept s Z t j H prev ps i (uniqueRows s Z t j H prev ps i)
    (packedCols s Z t j H prev ps i es)).2

def sweepTrim : Packet.Make n r N F :=
  fun H prev f =>
    let routes := routeAt s Z t j H ps prev
    let idx := prepare f (limit s Z t j H)
    fun k =>
      let i := k - 1
      let b := idx.get i
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        Visible.star s Z t j H prev b.positions (routes i b.positions)
      else sweptSlim s Z t j H prev ps i b.entries

end

variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)

include h good bound hit in
theorem sweepTrim_models :
    Packet.Models s Z t j (ds.map Step2.pivot) (sweepTrim s Z t j (ds.map Step2.pivot)) := by
  intro H mh prev ok k pos cap
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let es := ((prepare (Stream.frame s Z t j H prev) (limit s Z t j H)).get i).entries
  let log := ds.map Step2.pivot
  change (if beginAt s Z t j H + (i+1) ≤ t.tick H then
      lowPacket s Z t j H log prev i
    else sweptSlim s Z t j H prev log i es).Represents _ _ _ _ _ _ _ _
  split
  · exact low_represents h good bound hit mh ok cap ‹_›
  · exact swept_represents h good bound hit mh ok cap (not_le.mp ‹_›)
      (uniqueRows s Z t j H prev log i) (packedCols s Z t j H prev log i es)
      (unique_sub s Z t j H prev log i) (unique_covers h good bound hit mh ok)
      (packed_match h good bound hit mh ok cap)

theorem sweepTrim_sparse :
    Stream.Prune.Sparse s Z t j ps (sweepTrim s Z t j ps) := by
  intro H _ prev _ i _ f b g
  have slack (z : ℕ) : z ≤ 5*z := by omega
  have eq : g = if beginAt s Z t j H + (i+1) ≤ t.tick H then
      Visible.star s Z t j H prev b.positions (routeAt s Z t j H ps prev i b.positions)
    else sweptSlim s Z t j H prev ps i b.entries := rfl
  by_cases low : beginAt s Z t j H + (i+1) ≤ t.tick H
  · rw [ite_eq_left low] at eq
    rw [eq]
    obtain ⟨m,q,v⟩ := Visible.star_count s Z t j H prev b.positions
      (routeAt s Z t j H ps prev i b.positions)
    exact ⟨v,m.trans (v.trans (slack _)),q.le.trans (Nat.succ_pos _ : 1 ≤ b.entries.length + 1)⟩
  · rw [ite_eq_right low] at eq
    rw [eq]
    obtain ⟨m,v,_⟩ := swept_size s Z t j H prev ps i (uniqueRows s Z t j H prev ps i)
      (packedCols s Z t j H prev ps i b.entries)
    exact ⟨v,m.trans (v.trans (slack _)),
      (packed_weight s Z t j H prev ps i b.entries).trans (Nat.le_succ _)⟩

end Join
end UMP.HI.PhaseLink.Reduced.Static

namespace UMP.HI.Face.Stair.Logged.Compact
open PhaseLink.Reduced

def sweepGraph (F : Type) [Field F] [DecidableEq F] (n r : ℕ) : Graphs F n r :=
  fun s Z j t ps => Static.Join.sweepTrim s Z t j ps

open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

theorem sweepGraph_models (A : PairMatrix F r n) : ModelsAtHits A (sweepGraph F n r) := by
  intro s Z T a t ds x y lo hi h good rd hit
  exact Static.Join.sweepTrim_models h good (Nat.le_add_right (2*n) r) hit

theorem sweepGraph_required (A : PairMatrix F r n) :
    Required A (install (sweepGraph F n r)) := ModelsAtHits.required (sweepGraph_models A)

theorem sweepGraph_onWalls (A : PairMatrix F r n) :
    OnWalls A (guard (install (sweepGraph F n r))) := Required.onWalls (sweepGraph_required A)

end UMP.HI.Face.Stair.Logged.Compact

namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
open Dictionary Config Cover Finset Augment Peel Reverse Layers
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}


theorem sweepTrim_volume (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (lo : 2 ≤ j) (short : j < longLayer r) :
    (survey s Z t j (Join.sweepTrim s Z t j (ds.map Step2.pivot))).2 ≤ 450 * (n*r) :=
  (certified (Join.sweepTrim_models h good bound hit) Join.sweepTrim_sparse
    h good bound hit lo short).2.2

end UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
