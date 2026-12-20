import UMP.WallWireMass
import UMP.WallFoldKey

/-! # Distributing the sparse descriptors among the compressed upper panels

Each oriented descriptor is passed to at most one panel. Extra entries
are harmless as the value lookup is used to decide whether to keep them.
A private link is never expanded to its full physical rectangle. -/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands Probe.Sweep
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {k : ℕ}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
section
variable (s Z t j H prev)

def foldArcs (l : ℕ) :=
  let f := Stream.frame s Z t j H prev
  let bp := fun z => 2*t.tick H + 1 - (Stream.Bands.endpoints f z).1.grade - (t.tick H + 1)
  let bins := Buckets.build bp l (arcs f)
  fun i : ℕ => (bins[i]?.getD []).map fun z =>
    let uv := Stream.Bands.endpoints f z
    (foldAddress s Z t j H prev (some uv.1),foldAddress s Z t j H prev (some uv.2))

theorem foldArcs_length (l : ℕ) :
    (∑ i ∈ range l, (foldArcs s Z t j H prev l i).length) ≤
    2*((Stream.frame s Z t j H prev).pairs.length +
      (Stream.frame s Z t j H prev).spokes.length + (Stream.frame s Z t j H prev).links.length) := by
  rw [← arcs_length]
  simp only [foldArcs,List.length_map]
  exact Buckets.total _ _ _
end

theorem foldArcs_hit (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    {i l : ℕ} (hi : i < l) :
    let M := ordinaryTable s Z t j H (ds.map Step2.pivot) (table s Z t j H prev)
    let g := recoveryGrade s Z t j H (2*t.tick H+1) (table s Z t j H prev)
    let key := foldKey s Z t j H prev
    ∀ y x, panel M g (t.tick H) (t.tick H+1+i) y x ≠ 0 →
      (key (Probe.swap y),key x) ∈ foldArcs s Z t j H prev l i := by
  intro M g key u v nz
  obtain ⟨mem,level⟩ := folded_present h good bound hit cut valid
    (2*t.tick H+1) (t.tick H+1+i) u v nz
  have mv : M (Probe.swap u) v ≠ 0 := by
    unfold panel at nz
    split at nz
    · exact nz
    · exact (nz rfl).elim
  obtain ⟨nu,nv,_⟩ := (ordinary_mem h good bound hit cut valid _ _).mp mv
  simp only [activeKeys,List.mem_toFinset,List.mem_map,List.mem_filter] at mem
  obtain ⟨z,⟨present,_⟩,eq⟩ := mem
  simp only [foldArcs,List.mem_map,Buckets.lookup _ _ _ hi,List.mem_filter,beq_iff_eq]
  refine ⟨z,⟨present,?_⟩,?_⟩
  · rw [eq]
    exact level ▸ by omega
  · simp only [eq,key,foldKey,ite_eq_right nu,ite_eq_right nv]

end UMP.HI.PhaseLink.Reduced.Static.Join
