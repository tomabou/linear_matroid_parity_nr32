import UMP.HIWallTestMask

/-! # Physical coordinates of child columns in a formal probe

The artificial column contributes no vertex to either side of any child.
This allows independent reindexing of the two sides even for a singular test.
-/
namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Contact UMP.Shell.Border Finset Matrix

variable {V F I : Type} [DecidableEq V] [Field F]

theorem lift_below (b : Bool) (q : Gate V) (l : List (Gate V)) :
    Cuts.below (lift b q) (l.map (lift b)) = (Cuts.below q l).map (lift b) := by
  have eq (a : Gate V) : (lift b a).H ⊆ (lift b q).H ↔ a.H ⊆ q.H :=
    ⟨fun s _ m => (lift_mem _ _ _).mp (s ((lift_mem _ _ _).mpr m)),
      fun s => image_mono some s⟩
  unfold Cuts.below
  rw [List.filter_map]
  simp [Function.comp_def,eq]

theorem lift_pass (l : List (Gate V)) (b d : Bool) (x : V) :
    Cuts.mark (l.map (lift b)) d (some x) = Cuts.mark l (if b then d else !d) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Cuts.mark_true,Cuts.passes,List.forall_mem_map,lift_mem]
  cases b <;> cases d <;> simp [lift]

variable {U : Finset V} {base : V → Bool} {g : Gate V}
    (h : balance U base g) (q : Gate V) (sub : q.H ⊆ g.H)

theorem lift_sign (b : Bool) (q : Gate V) :
    (if b then (lift b q).b else !(lift b q).b) = q.b := by
  cases b <;> simp [lift]

include h in
theorem row_injective : Function.Injective (rowName U base g h) :=
  fun _ _ e => (idx U base g h).injective (Subtype.ext (Option.some.inj e))

theorem col_injective : Function.Injective (colName U base g) := by
  rintro (_|x) (_|y) e <;> simp [colName] at e ⊢
  exact e

include h sub in
theorem names (d : Bool) :
    ∃ e : ↥(slots (lift g.b q).H (axis d (rowName U base g h) (colName U base g))) ≃
        ↥(inside U q.H base (if d then g.b else !g.b)),
      ∀ i, axis d (rowName U base g h) (colName U base g) i.val = some (e i).val := by
  cases d
  · simp only [axis,Bool.false_eq_true,↓reduceIte]
    let f : ↥(inside U q.H base (!g.b)) →
        ↥(slots (lift g.b q).H (colName U base g)) := fun x =>
      ⟨some ⟨x.val,filter_subset_filter _ (inter_subset_inter (Subset.refl U) sub) x.property⟩,
        mem_filter.mpr ⟨mem_univ _,(lift_mem _ _ _).mpr
          (mem_inter.mp (mem_filter.mp x.property).1).2⟩⟩
    let e := Equiv.ofBijective f (by
      apply (Fintype.bijective_iff_injective_and_card f).mpr
      exact ⟨fun _ _ eq => Subtype.ext (Option.some.inj
          (congrArg (fun a : ↥(slots (lift g.b q).H (colName U base g)) => colName U base g a.val) eq)),
        by rw [Fintype.card_coe,Fintype.card_coe,col_slots U base g q sub]⟩)
    refine ⟨e.symm,fun i => ?_⟩
    exact congrArg (fun a => colName U base g a.val) (e.apply_symm_apply i).symm
  · simp only [axis,↓reduceIte]
    let f : ↥(slots (lift g.b q).H (rowName U base g h)) →
        ↥(inside U q.H base g.b) := fun i =>
      let x := idx U base g h i.val
      ⟨x.val,mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp x.property).1).1,
        (lift_mem _ _ _).mp (mem_filter.mp i.property).2⟩,(mem_filter.mp x.property).2⟩⟩
    refine ⟨Equiv.ofBijective f ?_,fun _ => rfl⟩
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨fun _ _ eq => Subtype.ext ((idx U base g h).injective
      (Subtype.ext (congrArg (fun a : ↥(inside U q.H base g.b) => a.val) eq))),
      by rw [Fintype.card_coe,Fintype.card_coe,row_slots U base g h q sub]⟩

include h sub in
theorem largeNames :
    ∃ e : ↥((lift g.b q).row (rowName U base g h) (colName U base g)) ≃
        ↥(inside U q.H base q.b),
      ∀ i, axis (lift g.b q).b (rowName U base g h) (colName U base g) i.val =
        some (e i).val := by
  have eq : (if (lift g.b q).b then g.b else !g.b) = q.b := by
    cases b : g.b <;> cases a : q.b <;> simp [lift,a]
  have k := names h q sub (lift g.b q).b
  rw [eq] at k
  exact k

include h sub in
theorem smallNames :
    ∃ e : ↥((lift g.b q).row (colName U base g) (rowName U base g h)) ≃
        ↥(inside U q.H base (!q.b)),
      ∀ i, axis (lift g.b q).b (colName U base g) (rowName U base g h) i.val =
        some (e i).val := by
  have eq : (if !(lift g.b q).b then g.b else !g.b) = !q.b := by
    cases b : g.b <;> cases a : q.b <;> simp [lift,a]
  have k := names h q sub (!(lift g.b q).b)
  have sw : axis (!(lift g.b q).b) (rowName U base g h) (colName U base g) =
      axis (lift g.b q).b (colName U base g) (rowName U base g h) := by
    cases (lift g.b q).b <;> rfl
  rw [eq,sw] at k
  exact k

variable (l : List (Gate V)) (A : V → V → F) (showAt : V → Bool)
    (β : (V ⊕ V → F) →ₗ[F] F)

theorem at_pair (i k : Slot U base g) {x y : V} (r : rowName U base g h i = some x)
    (c : colName U base g k = some y) :
    Gate.mask (l.map (lift g.b)) (rowName U base g h) (colName U base g)
      (matrix U base g [] A showAt β h) i k =
    if g.b then Gate.mask l id id (Matrix.of A) x y
    else -Gate.mask l id id (Matrix.of A) y x := by
  rw [← lift_mask]
  cases k with
  | none => contradiction
  | some z =>
    rw [← Option.some.inj r,← Option.some.inj c]
    rfl

noncomputable def address : Slot U base g ⊕ Slot U base g → Option (V ⊕ V) :=
  Sum.elim (fun i => (rowName U base g h i).map (tag g.b))
    (fun k => (colName U base g k).map (tag (!g.b)))

theorem address_inj : Function.Injective (address h) := by
  rintro (i|i) (k|k) e
  · have a : Function.Injective (tag g.b (V := V)) := by
      intro x y eq
      unfold tag at eq
      split at eq <;> simpa using eq
    exact congrArg Sum.inl (row_injective h (congrArg some (a (Option.some.inj e))))
  · cases k with
    | none => contradiction
    | some k =>
      simp only [address,Sum.elim_inl,Sum.elim_inr,rowName,colName,Option.map_some,tag] at e
      by_cases b : g.b = true <;> simp [b] at e
  · cases i with
    | none => contradiction
    | some i =>
      simp only [address,Sum.elim_inl,Sum.elim_inr,rowName,colName,Option.map_some,tag] at e
      by_cases b : g.b = true <;> simp [b] at e
  · apply congrArg Sum.inr
    apply col_injective
    have a : Function.Injective (tag (!g.b) (V := V)) := by
      intro x y eq
      unfold tag at eq
      split at eq <;> simpa using eq
    exact Option.map_injective a e

noncomputable def wire (F : Type) [Field F] :
    (V ⊕ V → F) →ₗ[F] (Slot U base g ⊕ Slot U base g → F) where
  toFun w x := (address h x).elim 0 w
  map_add' := by intro v w; funext x; cases e : address h x <;> simp [e]
  map_smul' := by intro c v; funext x; cases e : address h x <;> simp [e]

theorem wire_scatter {C : Type} [DecidableEq C] [Fintype C]
    (D : Matrix (Option C) C F) (p : Option C → Bool) (f : Option C → V ⊕ V)
    (z : Option C → Slot U base g ⊕ Slot U base g)
    (eq : ∀ i, address h (z i) = some (f i)) :
    wire h F (scatter D p f) = scatter D p z := by
  classical
  funext x
  change (address h x).elim 0 (scatter D p f) = _
  cases e : address h x with
  | none =>
    have dis (i) : x ≠ z i := by
      intro a
      rw [a,eq i] at e
      contradiction
    simp [scatter,dis]
  | some y =>
    simp only [Option.elim_some,scatter]
    apply sum_congr rfl
    intro i _
    have same : y = f i ↔ x = z i := by
      rw [← (address_inj h).eq_iff,e,eq i,Option.some.injEq]
    exact if_congr same rfl rfl

end UMP.HI.PhaseLink.Reduced.Named
