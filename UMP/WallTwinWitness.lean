import UMP.WallTwinColumn

/-!
# Reconnecting a minor to the physical successor edge

The table indexes the physical records of the previous call by an ordered
pair of slots. Both orientations have a record. A loop removed during
publication is never queried.
-/
namespace UMP.Shell.TreeTransfer.Twins
open TreeBasis UMP.Restore
variable {C U T P F : Type} [DecidableEq C]

def lookup (slot : U → C) : List (Edge T U) → C × C → Option (Edge T U)
  | [] => fun _ => none
  | z :: zs => Function.update (lookup slot zs) (slot z.i,slot z.j) (some z)

variable {slot : U → C} {l : List (Edge T U)} {xy : C × C}

theorem lookup_sound {z : Edge T U} (h : lookup slot l xy = some z) :
    z ∈ l ∧ (slot z.i,slot z.j) = xy := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    by_cases eq : xy = (slot v.i,slot v.j)
    · simp [lookup,eq] at h
      subst z
      exact ⟨List.mem_cons_self,eq.symm⟩
    · obtain ⟨m,e⟩ := ih (by simpa [lookup,eq] using h)
      exact ⟨List.mem_cons_of_mem _ m,e⟩

theorem lookup_filled {z : Edge T U} (h : z ∈ l) :
    ∃ e, lookup slot l (slot z.i,slot z.j) = some e := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    by_cases eq : (slot z.i,slot z.j) = (slot v.i,slot v.j)
    · exact ⟨v,by rw [eq,lookup,Function.update_self]⟩
    · obtain ⟨e,hit⟩ := ih ((List.mem_cons.mp h).resolve_left (by rintro rfl; contradiction))
      exact ⟨e,by rw [lookup,Function.update_of_ne eq]; exact hit⟩

def restore (slot : U → C) (l : List (Edge T U)) :=
  lookup slot (oriented (project slot l))

theorem restore_spec {x y : C} (h : tree (published slot l) x y) :
    ∃ z ∈ oriented (project slot l), restore slot l (x,y) = some z ∧
      slot z.i = x ∧ slot z.j = y := by
  have edge : tree (pairs ((project slot l).map (move slot))) x y := by
    simpa only [published,pairs,List.map_map,Function.comp_def,move] using h
  obtain ⟨e,m,src,dst⟩ := oriented_iff.mp edge
  have pre : e ∈ (oriented (project slot l)).map (move slot) := by
    simpa only [oriented,List.map_append,List.map_map,Function.comp_def,move,flip] using m
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp pre
  obtain ⟨z,hit⟩ := lookup_filled (slot := slot) mu
  change slot u.i = x at src
  change slot u.j = y at dst
  rw [src,dst] at hit
  obtain ⟨mz,k⟩ := lookup_sound hit
  exact ⟨z,mz,hit,Prod.mk.inj k⟩

variable [Field F] {M : P → C → F} {Upp : U → T → F} {es : List (T × T)}

/-- A pointer to a valid successor, with the original numerical minor
recovered at its physical endpoints. -/
theorem linked (upper : ∀ e ∈ l, Valid Upp es e)
    {e : Edge C P} (h : tree (published slot l) e.x e.y)
    (nz : minor (M e.i) (M e.j) e.x e.y ≠ 0) :
    ∃ z ∈ oriented l, restore slot l (e.x,e.y) = some z ∧ Valid Upp es z ∧
      minor (unpack slot M e.i) (unpack slot M e.j) z.i z.j ≠ 0 := by
  obtain ⟨z,m,hit,src,dst⟩ := restore_spec h
  have mem : z ∈ oriented l := by
    rcases List.mem_append.mp m with f|f
    · exact List.mem_append_left _ (List.mem_filter.mp f).1
    · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp f
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp mr).1)
  refine ⟨z,mem,hit,oriented_valid upper z mem,?_⟩
  simp only [minor,unpack,src,dst]
  exact nz

end UMP.Shell.TreeTransfer.Twins
