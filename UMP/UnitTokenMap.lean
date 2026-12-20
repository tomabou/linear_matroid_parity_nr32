import UMP.UnitTokenSize

/-! # Deduplicating physical block and stage pairs by a single initialized bitmap -/
namespace UMP.UnitRoot.Flags
open UnitSearch UnitWall UnitWall.Packed UnitFold.Packed HI HI.PhaseLink
set_option synthInstance.maxSize 4096
variable {X F : Type} {n r N : ℕ}

def area (xs : List (Key n r N)) := sizeY xs * sizeX xs

def cells (size : ℕ) : Range ℕ := ⟨size,id,Function.injective_id⟩

def present (w : ℕ) (data : ℕ → Bool) (z : Key n r N) :=
  decide (idOf z.1 < w) && data (address w z)

@[macro_inline] def flags (xs : List (Key n r N)) :=
  let w := sizeX xs
  let h := sizeY xs
  let data := column (cells (h*w)) false (fun _ => true) (xs.map (address w))
  present (n:=n) (r:=r) (N:=N) w data

theorem fits {z : Key n r N} {xs : List (Key n r N)} (m : z ∈ xs) :
    address (sizeX xs) z < area xs :=
  address_lt (below (fun p => idOf p.1) m) (below Prod.snd m)

theorem seen {z : Key n r N} {xs : List (Key n r N)} (m : z ∈ xs) :
    idOf z.1 < sizeX xs :=
  below (fun p => idOf p.1) m

theorem flags_eq (xs : List (Key n r N)) : flags xs = mark xs := by
  have e : ∀ k ∈ xs.map (address (sizeX xs)), (cells (area xs)).Fits k := by
    intro k m
    obtain ⟨z,s,rfl⟩ := List.mem_map.mp m
    exact fits s
  funext z
  dsimp only [flags]
  unfold area at e
  rw [column_eq _ _ _ _ e]
  change (decide (idOf z.1 < sizeX xs) && mark (xs.map (address (sizeX xs)))
    (address (sizeX xs) z)) = mark xs z
  apply Bool.eq_iff_iff.mpr
  simp only [mark_eq,Bool.and_eq_true,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨small,u,m,h⟩
    exact address_inj (seen m) small h ▸ m
  exact fun m => ⟨seen m,z,m,rfl⟩

end UMP.UnitRoot.Flags
