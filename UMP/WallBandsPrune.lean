import UMP.WallHighPacket
import UMP.WallBandsStep

/-! # Retaining a forest before recovery on upper grades

The first pass can be applied to actual upper packets with any sparse
encoding of their columns. Each child occurs at most once. All nonzero
directions selected by the second pass have a fixed physical witness.
Construction of the complete input edge list is still separate.
-/
namespace UMP.HI.PhaseLink.Reduced.Static
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.TreeBasis
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {i : ℕ}

namespace Packet
variable [Field F] [DecidableEq F] (g : Packet n r N F)

def prune :=
  let z := Planner.thin g.rows g.edges
  (z.pinnedPops + z.freePops, {g with edges := z.state.es})

theorem prune_spec :
    let p := g.prune
    Preserves g.coeff (tree p.2.edges) (tree g.edges) ∧
    p.2.edges.length ≤ g.size ∧ p.1 ≤ 2*g.edges.length := by
  obtain ⟨kept,nd,_,pops⟩ := Planner.thin_spec g.supports g.edges
  have count := List.Nodup.length_le_card nd
  rw [List.length_map,Fintype.card_fin] at count
  exact ⟨kept,count,pops⟩

end Packet

namespace Join
open Records Records.Plan
variable [Field F] [DecidableEq F]
section
variable (s Z t j H prev ps i)
    (rows : List (PointAt s Z t j H prev))
    (col : Visible.ColumnsFor prev (highEnds s Z t j H prev i))

def pruned :=
  let ends := highEnds s Z t j H prev i
  let xy := backEdges s Z t j H prev ps (i+1)
  let owner := projectPos s Z t j H prev i
  let edges := Visible.highEdges prev ends xy owner
  let path := Visible.highPath prev ends rows xy owner (selectedPath s Z t j H prev ps (i+1))
  (Visible.packet s Z t j H prev ends col edges path).prune

theorem pruned_size :
    let p := pruned s Z t j H prev ps i rows col
    p.2.edges.length ≤ p.2.size ∧
    p.2.size ≤ (highEnds s Z t j H prev i).length+1 ∧
    p.1 ≤ 2 * (backEdges s Z t j H prev ps (i+1)).length := by
  let ends := highEnds s Z t j H prev i
  let xy := backEdges s Z t j H prev ps (i+1)
  let owner := projectPos s Z t j H prev i
  let edges := Visible.highEdges prev ends xy owner
  let path := Visible.highPath prev ends rows xy owner (selectedPath s Z t j H prev ps (i+1))
  let g := Visible.packet s Z t j H prev ends col edges path
  have len : g.edges.length = xy.length := List.length_map _
  obtain ⟨_,count,pops⟩ := g.prune_spec
  rw [len] at pops
  exact ⟨count,Visible.size_le prev ends,pops⟩
end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

theorem pruned_represents (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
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
    (pruned s Z t j H prev (ds.map Step2.pivot) i rows col).2.Represents s Z t j
      (ds.map Step2.pivot) H prev (i+1) := by
  let log := ds.map Step2.pivot
  let ends := highEnds s Z t j H prev i
  let edges := backEdges s Z t j H prev log (i+1)
  let owner := projectPos s Z t j H prev i
  let path := selectedPath s Z t j H prev log (i+1)
  let g := Visible.packet s Z t j H prev ends col (Visible.highEdges prev ends edges owner)
    (Visible.highPath prev ends rows edges owner path)
  have c := scheduleLog_contacts h good bound hit
  refine Visible.high_preserves c cut valid hi rows edges owner
    (profile s Z t j H prev log i) path col g.prune.2.edges matchCoeff g.prune_spec.1 ?_ ?_
  · intro u mu v w edge nz
    rw [high_direction h good bound hit cut valid hi high edge] at nz ⊢
    obtain ⟨onTable,len,trace⟩ := high_restore h good bound hit cut valid hi high (sub u mu) edge
    obtain ⟨listed,two,ok⟩ :=
      recover_spec h good bound hit cut valid (Nat.succ_pos i) hi onTable len nz trace
    exact ⟨listed,two,fun β => (ok β).mpr⟩
  · intro xs listed β pass
    obtain ⟨z,trace,live⟩ :=
      (recover_iff h good bound hit cut valid hi listed β).mpr pass
    obtain ⟨u,mu,v,w,edge,eq⟩ := high_detect h good bound hit cut valid hi high listed.1 trace
    obtain ⟨r,mr,same⟩ := covers u mu
    refine ⟨r,mr,v,w,edge,?_⟩
    have dir := (high_direction h good bound hit cut valid hi high edge u).trans eq
    unfold Visible.highDir at dir
    rw [same] at dir
    exact (congrArg β dir).trans_ne live

end Join
end UMP.HI.PhaseLink.Reduced.Static
