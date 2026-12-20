import UMP.WallBandsArchive

/-! # Port representatives and physical successor records

Each label occurs once in the index. The representative is used for reading
a coefficient only. The actual endpoints come from a stored input edge. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut UMP.Restore
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {K : Type} [DecidableEq K]
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f top : ℕ}

namespace Fold
variable (key : Position m → K)

def names := ((positions m).map key).dedup
abbrev Idx := {x // x ∈ names key}

def keys : List (Idx key) := (names key).attach

theorem all_keys (x : Idx key) : x ∈ keys key := List.mem_attach _ _

theorem distinct_keys : (keys key).Nodup := List.nodup_attach.mpr (List.nodup_dedup _)

theorem count_keys : (keys key).length ≤ (positions m).length := by
  rw [keys,List.length_attach,names]
  exact (List.dedup_sublist _).length_le.trans (List.length_map _).le

instance idxFintype : Fintype (Idx key) := Fintype.ofList (keys key) (all_keys key)

def tag (u : Position m) : Idx key :=
  ⟨key u,List.mem_dedup.mpr (List.mem_map_of_mem (allPositions u))⟩

def pick (x : Idx key) : Position m :=
  ((positions m).find? fun i => decide (key i = x.val)).getD (anchor _)

theorem pick_val (x : Idx key) : key (pick key x) = x.val := by
  obtain ⟨u,mu,e⟩ := List.mem_map.mp (List.mem_dedup.mp x.property)
  have hit := List.find?_isSome.mpr (show ∃ i ∈ positions m, decide (key i = x.val) = true
    from ⟨u,mu,decide_eq_true e⟩)
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hit
  unfold pick
  rw [hv]
  have ok := List.find?_some hv
  exact of_decide_eq_true ok

def group : Groups (Position m) (Idx key) :=
  ⟨pick key,tag key,fun x => Subtype.ext (pick_val key x)⟩

def input (l : LayerEdges m) : List (Edge Unit (Position m)) :=
  l.map fun e => ⟨(),(),e.1,e.2⟩

theorem input_eq (l : LayerEdges m) : Twins.pairs (input l) = l := by
  simp [Twins.pairs,input,Function.comp_def]

def back (l : LayerEdges m) (e : Edge (Idx key) (Position m)) : Edge (Position m) (Position m) :=
  let prev := (Twins.restore (tag key) (input l) (e.x,e.y)).getD ⟨(),(),e.i,e.j⟩
  ⟨prev.i,prev.j,e.i,e.j⟩

theorem back_pairs (l : LayerEdges m) (out : List (Edge (Idx key) (Position m))) :
    Twins.pairs (out.map (back key l)) = Twins.pairs out := by
  simp only [Twins.pairs,List.map_map]
  rfl

end Fold
end UMP.Shell.Chain.Probe.Sweep
