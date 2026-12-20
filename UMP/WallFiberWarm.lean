import UMP.WallFiberBook

/-! # Caching live columns and the physical representative maps

The iteration order of the thinning traversal depends on its hash
implementation. Keep its original physical-position hash, while making
the representative lookup independent of repeated position scans.
-/
namespace UMP.Shell.Chain.Probe.Sweep.Fold
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
set_option synthInstance.maxSize 4096
variable {m : ℕ} {K : Type} [DecidableEq K] [Hashable K] (key : Position m → K)

/-- Each column is evaluated once. The coordinate order is unchanged. -/
def warm {X : Type} (D : Idx key → List X) :=
  letI : Hashable (Idx key) := hashKey key
  let d := Std.HashMap.ofList ((fastKeys key).map fun i => (i,D i))
  fun i : Idx key => d[i]?.getD []

theorem warm_eq {X : Type} (D : Idx key → List X) : warm key D = D := by
  funext i
  let : Hashable (Idx key) := hashKey key
  let rows := (fastKeys key).map fun i => (i,D i)
  have ok : (Std.HashMap.ofList rows)[i]? = some (D i) := by
    apply Std.HashMap.getElem?_ofList_of_mem (k := i) (by simp)
    · rw [show rows = (fastKeys key).map (fun i => (i,D i)) from rfl,List.pairwise_map,
        fastKeys_eq]
      exact (distinct_keys key).imp (fun h => by simpa [Subtype.ext_iff] using h)
    · exact List.mem_map.mpr ⟨i,by rw [fastKeys_eq];exact all_keys _ _,rfl⟩
  change ((Std.HashMap.ofList rows)[i]?).getD [] = _
  rw [ok]
  rfl

@[instance_reducible]
def positionHash : Hashable (Idx key) :=
  let rep := firstCopy key
  ⟨fun x => match rep x with
    | .inl i => hash (2*i.val)
    | .inr (.inl i) => hash (2*i.val+1)
    | .inr (.inr false) => hash (2*m)
    | .inr (.inr true) => hash (2*m+1)⟩

theorem positionHash_eq : positionHash key = idxHash key := by
  simp only [positionHash,firstCopy_eq]
  rfl

def fastGroup : Groups (Position m) (Idx key) :=
  ⟨firstCopy key,tag key,by rw [firstCopy_eq]; exact (group key).exactKey⟩

theorem fastGroup_eq : fastGroup key = group key := by
  simp only [fastGroup,firstCopy_eq]
  rfl

end UMP.Shell.Chain.Probe.Sweep.Fold
