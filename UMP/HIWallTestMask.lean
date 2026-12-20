import UMP.HIWallTest
import UMP.ShellBorderReport

/-! # A test column lies outside every child

Use option types for both the physical name and the local deficient
side. The fresh name is never confused with a real vertex. When the
excess side is the nonbasic side we transpose and negate contacts and
reverse all gate orientations. Eligibility stays on original names.
-/
namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Contact UMP.Shell.Border Finset Matrix

variable {V F I : Type} [DecidableEq V] [Field F]

def lift (b : Bool) (q : Gate V) : Gate (Option V) where
  H := q.H.image some
  b := if b then q.b else !q.b
  eligible := fun x => x.elim false q.eligible

@[simp] theorem lift_mem (b : Bool) (q : Gate V) (x : V) :
    some x ∈ (lift b q).H ↔ x ∈ q.H := by simp [lift]

@[simp] theorem lift_out (b : Bool) (q : Gate V) : none ∉ (lift b q).H := by simp [lift]

theorem lift_permit (b : Bool) (q : Gate V) (x y : V) :
    (lift b q).permit (some x) (some y) ↔
      if b then q.permit x y else q.permit y x := by
  cases b <;> cases e : q.b <;> simp [Gate.permit,Gate.direct,lift,e]

theorem lift_probe (b : Bool) (q : Gate V) (x : V) :
    (lift b q).permit (some x) none ↔
      (x ∈ q.H → q.b = b ∧ q.eligible x = true) := by
  cases b <;> cases e : q.b <;> simp [Gate.permit,Gate.direct,lift,e]

variable (U : Finset V) (base : V → Bool) (g : Gate V) (l : List (Gate V))
    (A : V → V → F) (showAt : V → Bool) (β : (V ⊕ V → F) →ₗ[F] F)

abbrev Slot := Option ↥(inside U g.H base (!g.b))

noncomputable def rowName (h : balance U base g) (i : Slot U base g) : Option V :=
  some (large U base g h i)

def colName (i : Slot U base g) : Option V := i.map Subtype.val

theorem lift_mask (h : balance U base g) :
    matrix U base g l A showAt β h =
      Gate.mask (l.map (lift g.b)) (rowName U base g h) (colName U base g)
        (matrix U base g [] A showAt β h) := by
  classical
  ext i k
  cases k with
  | none =>
    simp only [matrix,Shell.Border.probe,complete,Gate.mask,of_apply,Option.elim_none,
      project,keep,rowName,colName,Option.map_none,List.forall_mem_map,lift_probe]
    simp [Cuts.mark_true,Cuts.passes,ite_and]
  | some k =>
    simp only [matrix,Shell.Border.probe,complete,Gate.mask,of_apply,Option.elim_some,
      rect,rowName,colName,Option.map_some,List.forall_mem_map,lift_permit]
    by_cases e : g.b = true <;> simp [e]
    split <;> simp

theorem row_slots (h : balance U base g) (q : Gate V) (sub : q.H ⊆ g.H) :
    (slots (lift g.b q).H (rowName U base g h)).card =
      (inside U q.H base g.b).card := by
  apply card_bij (fun i _ => large U base g h i)
  · intro i m
    have mq := (lift_mem _ _ _).mp (mem_filter.mp m).2
    have p : large U base g h i ∈ inside U g.H base g.b := (idx U base g h i).property
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp p).1).1,mq⟩,
      (mem_filter.mp p).2⟩
  · exact fun _ _ _ _ e => (idx U base g h).injective (Subtype.ext e)
  intro z mz
  obtain ⟨u,m⟩ := mem_inter.mp (mem_filter.mp mz).1
  let x : ↥(inside U g.H base g.b) :=
    ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨u,sub m⟩,(mem_filter.mp mz).2⟩⟩
  obtain ⟨i,e⟩ := (idx U base g h).surjective x
  have eq : large U base g h i = z := congrArg Subtype.val e
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(lift_mem _ _ _).mpr (eq.symm ▸ m)⟩,eq⟩

theorem col_slots (q : Gate V) (sub : q.H ⊆ g.H) :
    (slots (lift g.b q).H (colName U base g)).card =
      (inside U q.H base (!g.b)).card := by
  symm
  have make (x) (m : x ∈ inside U q.H base (!g.b)) : x ∈ inside U g.H base (!g.b) :=
    filter_subset_filter _ (inter_subset_inter (Subset.refl U) sub) m
  apply card_bij (fun x m => some ⟨x,make x m⟩)
  · intro x m
    exact mem_filter.mpr ⟨mem_univ _,(lift_mem _ _ _).mpr (mem_inter.mp (mem_filter.mp m).1).2⟩
  · exact fun _ _ _ _ e => congrArg Subtype.val (Option.some.inj e)
  intro i mi
  have p := (mem_filter.mp mi).2
  cases i with
  | none => exact (lift_out _ _ p).elim
  | some x =>
    have mq := (lift_mem _ _ _).mp p
    exact ⟨x.val,mem_filter.mpr ⟨mem_inter.mpr
      ⟨(mem_inter.mp (mem_filter.mp x.property).1).1,mq⟩,(mem_filter.mp x.property).2⟩,rfl⟩

theorem lift_balance (h : balance U base g) (q : Gate V) (sub : q.H ⊆ g.H) :
    (lift g.b q).Balanced (rowName U base g h) (colName U base g) ↔ balance U base q := by
  have a := row_slots U base g h q sub
  have b := col_slots U base g q sub
  unfold Gate.Balanced Gate.row axis
  cases e : (lift g.b q).b
  · simp only [Bool.false_eq_true,↓reduceIte,b,a]
    unfold balance
    cases d : g.b <;> cases f : q.b <;> simp [lift,d,f] at e ⊢
  · simp only [↓reduceIte,a,b]
    unfold balance
    cases d : g.b <;> cases f : q.b <;> simp [lift,d,f] at e ⊢

variable [Fintype I] [DecidableEq I] (G : I → Gate V)

/-- All child columns and all surviving direct slots, including the test position.
Use the full projection on children here. The parent mask on the test column
has already acted on physical coordinates inside the original rectangle. -/
noncomputable def contracted (h : balance U base g) :=
  Cuts.test (lift g.b ∘ G) (rowName U base g h) (colName U base g)
    (l.map (lift g.b)) (matrix U base g [] A showAt β h) (fun _ => true)

theorem test_contract
    (sub : ∀ q ∈ l, q.H ⊆ g.H)
    (mem : ∀ i, G i ∈ l)
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (cover : ∀ q ∈ l, ∃ i, q.H ⊆ (G i).H) :
    Test U base g l A showAt β ↔
      ∃ h, (contracted U base g l A showAt β G h).det ≠ 0 := by
  let K := lift g.b ∘ G
  let L := l.map (lift g.b)
  have m : ∀ i, K i ∈ L := fun i => List.mem_map_of_mem (mem i)
  have dis : ∀ i j, i ≠ j → Disjoint (K i).H (K j).H := by
    intro i j e
    apply disjoint_left.mpr
    rintro (_|x) hx hy
    · exact lift_out _ _ hx
    · exact disjoint_left.mp (sep i j e) ((lift_mem _ _ _).mp hx) ((lift_mem _ _ _).mp hy)
  have cov : ∀ q ∈ L, ∃ i, q.H ⊆ (K i).H := by
    intro q mq
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mq
    obtain ⟨i,si⟩ := cover a ma
    exact ⟨i,image_mono some si⟩
  have ok (h : balance U base g) :
      (∀ q ∈ l, balance U base q) ↔
        ∀ q ∈ L, q.Balanced (rowName U base g h) (colName U base g) := by
    simp only [L,List.forall_mem_map]
    exact forall_congr' fun q => forall_congr' fun mq =>
      (lift_balance U base g h q (sub q mq)).symm
  have det (h : balance U base g)
      (b : ∀ q ∈ L, q.Balanced (rowName U base g h) (colName U base g)) :
      (matrix U base g l A showAt β h).det ≠ 0 ↔
        (contracted U base g l A showAt β G h).det ≠ 0 := by
    have conf : Cuts.Isolated K (rowName U base g h) (colName U base g)
        (matrix U base g [] A showAt β h) (fun _ => true) :=
      fun _ _ _ _ _ _ => rfl
    rw [lift_mask,contracted,Cuts.test_eq dis cov conf (fun i => b _ (m i)) b]
    exact Cuts.arranged_iff _ dis fun i => Gate.mask_respects (m i)
  constructor
  · rintro ⟨good,h,nz⟩
    exact ⟨h,(det h ((ok h).mp good)).mp nz⟩
  · rintro ⟨h,nz⟩
    have b : ∀ q ∈ L, q.Balanced (rowName U base g h) (colName U base g) :=
      fun _ mq => of_not_not fun bad => nz (Cuts.test_bad cov mq bad)
    exact ⟨(ok h).mpr b,h,(det h b).mpr nz⟩

end UMP.HI.PhaseLink.Reduced.Named
