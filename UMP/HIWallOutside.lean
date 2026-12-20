import UMP.HIWallTestFull

/-! # Reassembling a probe after changing the real supports inside children

Only the uncovered physical names need agree. In particular neither
the internal order of names nor the sizes of the two sets of slots
before contraction have to agree. The test position survives both.
-/

namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Contact Finset Matrix Face.Stair

variable {V I F : Type} [DecidableEq V] [Field F]
    {U U' : Finset V} {base : V → Bool} {g g' : Gate V}
    (h : balance U base g) (h' : balance U' base g')
    (A : V → V → F) (mask : V → Bool) (β : (V ⊕ V → F) →ₗ[F] F)
    (G G' : I → Gate V) (w : I → V ⊕ V → F)

/-- The address set remembers only the parent wall, the physical
vertices it contains outside its children, and a single test slot. -/
theorem outside_range (x : Option (V ⊕ V)) :
    (∃ e : Outside h G, address h e.val = x) ↔
      x = none ∨ ∃ z ∈ g.H, (∀ i, z ∉ (G i).H) ∧ z ∈ U ∧ some (tag (base z) z) = x := by
  constructor
  · rintro ⟨⟨i|(_|i),m⟩,rfl⟩
    · let z := large U base g h i
      have a : z ∈ inside U g.H base g.b := (idx U base g h i).property
      obtain ⟨p,b⟩ := mem_filter.mp a
      exact Or.inr ⟨z,(mem_inter.mp p).2,
        fun j hz => m j ((lift_mem _ _ _).mpr hz),(mem_inter.mp p).1,by rw [b]; rfl⟩
    · exact Or.inl rfl
    · obtain ⟨p,b⟩ := mem_filter.mp i.property
      exact Or.inr ⟨i.val,(mem_inter.mp p).2,
        fun j hz => m j ((lift_mem _ _ _).mpr hz),(mem_inter.mp p).1,by rw [b]; rfl⟩
  · rintro (rfl|⟨z,hz,out,u,rfl⟩)
    · exact ⟨⟨.inr none,fun i => lift_out _ _⟩,rfl⟩
    by_cases b : base z = g.b
    · let a : ↥(inside U g.H base g.b) := ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨u,hz⟩,b⟩⟩
      obtain ⟨i,e⟩ := (idx U base g h).surjective a
      have eq : large U base g h i = z := congrArg Subtype.val e
      refine ⟨⟨.inl i,fun j m => out j ?_⟩,?_⟩
      · rw [← eq]
        exact (lift_mem _ _ _).mp m
      · simp [address,rowName,eq,b]
    · have d := Bool.eq_not_of_ne b
      let i : ↥(inside U g.H base (!g.b)) := ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨u,hz⟩,d⟩⟩
      exact ⟨⟨.inr (some i),fun j m => out j ((lift_mem _ _ _).mp m)⟩,by rw [d]; rfl⟩

theorem outside_equiv (parent : g.H = g'.H) (kids : ∀ i, (G i).H = (G' i).H)
    (agree : ∀ z ∈ g.H, (∀ i, z ∉ (G i).H) → (z ∈ U ↔ z ∈ U')) :
    ∃ e : Outside h' G' ≃ Outside h G,
      ∀ i, address h (e i).val = address h' i.val := by
  have same (x : Option (V ⊕ V)) : (∃ e : Outside h G, address h e.val = x) ↔
      ∃ e : Outside h' G', address h' e.val = x := by
    rw [outside_range,outside_range]
    apply or_congr_right
    apply exists_congr
    intro z
    rw [← parent]
    apply and_congr_right
    intro m
    have eq : (∀ i, z ∉ (G i).H) ↔ (∀ i, z ∉ (G' i).H) := by simp only [kids]
    rw [← eq]
    exact and_congr_right fun s => and_congr_left fun _ => agree z m s
  choose f hf using fun i : Outside h' G' => (same _).mpr ⟨i,rfl⟩
  have inj : Function.Injective f := by
    intro i k eq
    apply Subtype.ext
    apply address_inj h'
    rw [← hf i,← hf k,eq]
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨k,a⟩ := (same _).mp ⟨i,rfl⟩
    exact ⟨k,Subtype.ext (address_inj h ((hf k).trans a))⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,hf⟩

variable [Fintype V] [Fintype I] [DecidableEq I]

theorem full_test_congr (parent : g.H = g'.H) (side : g.b = g'.b)
    (kids : ∀ i, (G i).H = (G' i).H)
    (agree : ∀ z ∈ g.H, (∀ i, z ∉ (G i).H) → (z ∈ U ↔ z ∈ U')) :
    (full_test h A mask β G w).det ≠ 0 ↔ (full_test h' A mask β G' w).det ≠ 0 := by
  obtain ⟨e,site⟩ := outside_equiv h h' G G' parent kids agree
  have eq := congrArg (full A mask β) side
  unfold full_test
  rw [eq]
  apply Wires.transport _ _ _ (Equiv.sumCongr (Equiv.refl I) e)
  intro k
  refine ⟨1,?_⟩
  funext y
  cases k with
  | inl i => simp [panel]
  | inr i => simp [panel,site]

end UMP.HI.PhaseLink.Reduced.Named
