import UMP.WallVisibleBlocks
import UMP.WallVisibleList
import UMP.WallBandsScatter

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

/-! Installing the physical images and live flags directly from the
single scatter in Stream.Bands.prepare. The claims below impose no
condition on the numerical coefficients, graph, or choice of paths. -/
open Stream.Bands

variable {i l : ℕ} {x : End n r N F} {ends : List (End n r N F)}

abbrev ColumnsFor (prev : Cache n r N F) (ends : List (End n r N F)) :=
  Vertex prev ends → UnitColumn F

abbrev EdgesFor (prev : Cache n r N F) (ends : List (End n r N F)) :=
  List (Vertex prev ends × Vertex prev ends)

abbrev PathFor (prev : Cache n r N F) (ends : List (End n r N F)) :=
  Pick (Vertex prev ends) ℕ → List (Records.Pair n r N F)

def packet (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (ends : List (End n r N F))
    (col : ColumnsFor prev ends) (edges : EdgesFor prev ends) (path : PathFor prev ends) :
    Packet n r N F :=
  let lookup := key prev ends
  ⟨size prev ends,col,fun i => live s Z t j H (lookup i),edges,
    fun i => value s Z t j H prev (lookup i),path⟩

/-- This is exactly the bucket read at zero-based index i, for a
positive parent support of length i+1. -/
abbrev bucket (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (l i : ℕ) :=
  ((prepare (Stream.frame s Z t j H prev) l).get i).positions

theorem bucket_mem (hi : i < l) :
    x ∈ bucket s Z t j H prev l i ↔
      x.1 ∈ table s Z t j H prev ∧ (side x).grade = beginAt s Z t j H + (i+1) :=
  positions_iff (f := Stream.frame s Z t j H prev) hi x.1 x.2

theorem bucket_distinct (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (hi : i < l) :
    Function.Injective (key prev (bucket s Z t j H prev l i)) :=
  key_injective c cut (positions_nodup hi (table_nodup c cut valid))
    (fun _ m => ((bucket_mem hi).mp m).1)

theorem bucket_key (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (hi : i < l)
    (mem : x ∈ bucket s Z t j H prev l i) :
    ∃! a : Vertex prev (bucket s Z t j H prev l i),
      key prev (bucket s Z t j H prev l i) a = label x := by
  obtain ⟨m,gr⟩ := (bucket_mem hi).mp mem
  obtain ⟨a,e⟩ := covered (ends := bucket s Z t j H prev l i) c cut m
    (fun y my eq => (bucket_mem hi).mpr ⟨my,eq.trans gr⟩)
  exact ⟨a,e,fun b f => bucket_distinct c cut valid hi (f.trans e.symm)⟩

/-- The first clause of Packet.Represents, for every actual band, with
no assumptions on the reached components or the sparsified edge set. -/
theorem packet_displays (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (hi : i < l)
    (col : ColumnsFor prev (bucket s Z t j H prev l i))
    (edges : EdgesFor prev (bucket s Z t j H prev l i))
    (path : PathFor prev (bucket s Z t j H prev l i)) :
    let g := packet s Z t j H prev (bucket s Z t j H prev l i) col edges path
    Traversal.Displays g.live g.image :=
  displays c cut valid (bucket_distinct c cut valid hi)
    (fun a => (key_cases c cut (fun _ m => ((bucket_mem hi).mp m).1) a).1)

theorem packet_helper (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (ends : List (End n r N F))
    (col : ColumnsFor prev ends) (edges : EdgesFor prev ends) (path : PathFor prev ends) :
    let g := packet s Z t j H prev ends col edges path
    g.live (helper prev ends) = false ∧ g.image (helper prev ends) = 0 := by
  simp only [packet,key_helper]
  exact ⟨rfl,rfl⟩

theorem vertex_total (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (l : ℕ) :
    (∑ i ∈ range l, size prev (bucket s Z t j H prev l i)) ≤
      2 * (table s Z t j H prev).length + l := by
  have h := (volume (Stream.frame s Z t j H prev) l).1
  refine le_trans (sum_le_sum (fun i _ => size_le prev (bucket s Z t j H prev l i))) ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  exact Nat.add_le_add_right h _

variable [DecidableEq F] {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {v₁ v₂ : Node n r N}

/-- The representative in a graph presents exactly the masked probe
column of every physical copy. This includes zero-valued private ports. -/
theorem packet_image (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : i < l) (mem : x ∈ bucket s Z t j H prev l i)
    (col : ColumnsFor prev (bucket s Z t j H prev l i))
    (edges : EdgesFor prev (bucket s Z t j H prev l i))
    (path : PathFor prev (bucket s Z t j H prev l i))
    (a : Vertex prev (bucket s Z t j H prev l i))
    (eq : key prev (bucket s Z t j H prev l i) a = label x) :
    (packet s Z t j H prev (bucket s Z t j H prev l i) col edges path).image a =
      Named.maskedVector (stageMask s Z t j H (i+1)) (side x).value := by
  obtain ⟨m,gr⟩ := (bucket_mem hi).mp mem
  simp only [packet,eq]
  exact (label_stage h good bound hit cut valid m gr).symm

end UMP.HI.PhaseLink.Reduced.Static.Visible
