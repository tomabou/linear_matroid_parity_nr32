import UMP.HIDirtyPeel

/-! # Reduce a general hit to internal vertices, using only support -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

open Finset Peel

def portals (s : State V F) (x y : V) : Finset V :=
  let W := (s.path x ++ s.path y).toFinset.filter
    (fun v => s.known v = true ∧ s.labeled v = false)
  insert x (insert y (W ∪ W.image s.parent))

omit [Field F] [Fintype V] [DecidableEq F] in
theorem portal_iff : u ∈ portals s x y ↔ Outer s x y u := by
  simp only [portals,mem_insert,mem_union,mem_filter,List.mem_toFinset,List.mem_append,
    mem_image,Outer,ExitAt,zone,Pending]
  constructor
  · rintro (rfl|rfl|m|⟨z,⟨h|h,p⟩,rfl⟩)
    · exact .inl (.inl rfl)
    · exact .inr (.inl (.inl rfl))
    · exact .inr (.inr m)
    · exact .inl (.inr ⟨z,h,p,rfl⟩)
    · exact .inr (.inl (.inr ⟨z,h,p,rfl⟩))
  · rintro ((rfl|⟨z,h,p,rfl⟩)|(rfl|⟨z,h,p,rfl⟩)|m)
    · exact .inl rfl
    · exact .inr (.inr (.inr ⟨z,⟨.inl h,p⟩,rfl⟩))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr ⟨z,⟨.inr h,p⟩,rfl⟩))
    · exact .inr (.inr (.inl m))

theorem OuterHit.path (a : c.OuterHit s k x y) (m : u ∈ portals s x y) : zone s x y u := by
  rcases portal_iff.mp m with h|h|h
  · exact .inl (a.seen a.lx h).2
  · exact .inr (a.seen a.ly h).2
  · exact h.1

def pattern (A : V → V → F) (u v : V) : ℕ := if edge A u v then 1 else 0

omit [DecidableEq V] [Fintype V] in
theorem pattern_iff : pattern A u v ≠ 0 ↔ Adj A u v := by simp [pattern,edge_iff]

/-- First peel only with equations isolated from the portals. If nothing
left inside can affect them, the inter-block argument applies. Then
peel the interiors with all equations available. -/
def interior (A : V → V → F) (D U : Finset V) : Bool :=
  let I := D \ U
  let safe := D.filter (fun z => ∀ v ∈ U, pattern A z v = 0)
  let R := rest (pattern A) safe I
  decide ((∀ z ∈ U, ∀ v ∈ R, pattern A z v = 0) ∧ rest (pattern A) D I = ∅)

theorem OuterHit.reduce (a : c.OuterHit s k x y) {D : Finset V}
    (incl : portals s x y ⊆ D) (ok : interior s.A D (portals s x y)) :
    rest (pattern s.A) D D = ∅ := by
  let U := portals s x y
  let B := pattern s.A
  let I := D \ U
  let safe := D.filter (fun z => ∀ v ∈ U, B z v = 0)
  have tests : (∀ z ∈ U, ∀ v ∈ rest B safe I, B z v = 0) ∧ rest B D I = ∅ :=
    of_decide_eq_true ok
  let S := rest B D D
  obtain ⟨sub,closed,_⟩ := rest_spec B D D
  have inside : S \ U ⊆ rest B safe I := by
    apply (rest_spec B safe I).2.2
    · exact sdiff_subset_sdiff sub (Subset.refl U)
    intro v hv z hz e
    obtain ⟨mem,no⟩ := mem_filter.mp hz
    obtain ⟨w,m,d,ed⟩ := closed v (mem_sdiff.mp hv).1 z mem e
    exact ⟨w,mem_sdiff.mpr ⟨m,fun h => ed (no _ h)⟩,d,ed⟩
  have none : S ∩ U = ∅ := by
    apply a.empty (fun v hv => portal_iff.mp (mem_inter.mp hv).2)
    intro v hv z hz e
    have mz := portal_iff.mpr hz
    obtain ⟨w,m,d,ed⟩ := closed v (mem_inter.mp hv).1 z (incl mz) (pattern_iff.mpr e)
    have mu : w ∈ U := Classical.byContradiction fun no =>
      ed (tests.1 _ mz _ (inside (mem_sdiff.mpr ⟨m,no⟩)))
    exact ⟨w,mem_inter.mpr ⟨m,mu⟩,d,pattern_iff.mp ed⟩
  have all : S ⊆ I := fun _ h => mem_sdiff.mpr ⟨sub h,fun m =>
    disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr none) h m⟩
  exact subset_empty.mp (tests.2 ▸ (rest_spec B D I).2.2 S all closed)

end UMP.HI.Config
