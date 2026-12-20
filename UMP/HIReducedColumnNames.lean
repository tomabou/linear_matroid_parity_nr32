import UMP.HIReducedColumn

/-! # Independent permutations of the two named sides

A slot comparison needs equality of the internal vertex sets only. The
auxiliary labels in different trials may have unrelated slot numbers.
-/

namespace UMP.HI.PhaseLink.Reduced.Named
open Finset UMP.Shell.Contact UMP.Shell.Border

variable {V T I F : Type} [DecidableEq V] [Fintype T] [Field F]
    {L : Frozen.Selection V T} {U H : Finset V} {base : V → Bool}

structure Placed (L : Frozen.Selection V T) (U H : Finset V) (base : V → Bool) : Prop where
  row : ∀ i, base (L.row i) = true
  col : ∀ i, base (L.col i) = false
  mem : ∀ z ∈ H, z ∈ L.vertices ↔ z ∈ U

theorem Placed.sub (a : Placed L U H base) {K} (h : K ⊆ H) : Placed L U K base :=
  ⟨a.row,a.col,fun z m => a.mem z (h m)⟩

theorem Placed.on_axis (a : Placed L U H base) (b : Bool) (z : V) (h : z ∈ H) :
    (z ∈ U ∧ base z = b) ↔ ∃ k, axis b L.row L.col k = z := by
  rw [← a.mem z h]
  constructor
  · rintro ⟨m,rfl⟩
    rcases mem_union.mp m with r|c
    · obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact ⟨i,by simp [axis,a.row]⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp c
      exact ⟨i,by simp [axis,a.col]⟩
  · rintro ⟨k,rfl⟩
    cases b
    · exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ k)),a.col k⟩
    · exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ k)),a.row k⟩

noncomputable def Placed.names (a : Placed L U H base)
    (u : T → V) (b : Bool) (eq : u = axis b L.row L.col) :
    ↥(slots H u) ≃ ↥(inside U H base b) :=
  let f : ↥(slots H u) → ↥(inside U H base b) := fun i =>
    have hz : u i.val ∈ H := (mem_filter.mp i.property).2
    have q := (a.on_axis b _ hz).mpr ⟨i.val,congrFun eq.symm i.val⟩
    ⟨u i.val,mem_filter.mpr ⟨mem_inter.mpr ⟨q.1,hz⟩,q.2⟩⟩
  Equiv.ofBijective f (by
    constructor
    · have inj : Function.Injective u := by
        rw [eq]
        cases b
        · exact L.col_injective
        · exact L.row_injective
      exact fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
    · intro z
      obtain ⟨mem,bz⟩ := mem_filter.mp z.property
      obtain ⟨mz,hz⟩ := mem_inter.mp mem
      obtain ⟨k,e⟩ := (a.on_axis b _ hz).mp ⟨mz,bz⟩
      rw [← eq] at e
      exact ⟨⟨k,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hz⟩⟩,Subtype.ext e⟩)

noncomputable def Placed.left (a : Placed L U H base) (g : Gate V) (sub : g.H ⊆ H) :
    ↥(g.row L.row L.col) ≃ ↥(inside U g.H base g.b) :=
  (a.sub sub).names _ _ rfl

noncomputable def Placed.right (a : Placed L U H base) (g : Gate V) (sub : g.H ⊆ H) :
    ↥(g.row L.col L.row) ≃ ↥(inside U g.H base (!g.b)) :=
  (a.sub sub).names (axis g.b L.col L.row) _ (by cases g.b <;> rfl)

theorem Placed.balanced (a : Placed L U H base) (g : Gate V) (sub : g.H ⊆ H) :
    g.Balanced L.row L.col ↔ balance U base g := by
  have e := Fintype.card_congr (a.left g sub)
  have f := Fintype.card_congr (a.right g sub)
  rw [Fintype.card_coe,Fintype.card_coe] at e f
  rw [Gate.Balanced,e,f]
  rfl

variable {G : I → Gate V} {i : I}
    (a : Placed L U (G i).H base)
    (p : (G i).Balanced L.row L.col)
    (q : balance U base (G i))

noncomputable def Placed.order (a : Placed L U (G i).H base)
    (p : (G i).Balanced L.row L.col) (q : balance U base (G i)) :
    Option (Cuts.Small G L.row L.col i) ≃ Option ↥(inside U (G i).H base (!(G i).b)) :=
  (Cuts.index (G := G) i p).trans ((a.left (G i) (Subset.refl _)).trans (idx U base _ q).symm)

theorem Placed.large_eq (a : Placed L U (G i).H base)
    (p : (G i).Balanced L.row L.col) (q : balance U base (G i))
    (z : Option (Cuts.Small G L.row L.col i)) :
    large U base (G i) q (a.order (G := G) p q z) =
      axis (G i).b L.row L.col (Cuts.index (G := G) i p z).val := by
  rw [large,Placed.order,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem Placed.small_eq (a : Placed L U (G i).H base)
    (z : Cuts.Small G L.row L.col i) :
    (a.right (G i) (Subset.refl _) z).val = axis (G i).b L.col L.row z.val :=
  rfl

include a p q in
theorem rectangle_eq (l : List (Gate V)) (A : V → V → F) :
    Cuts.rectangle G L.row L.col l (L.minor A) i p =
      (rect U base (G i) (Cuts.below (G i) l) A q).submatrix
        (a.order (G := G) p q) (a.right (G i) (Subset.refl _)) := by
  classical
  ext x y
  simp only [rect,Matrix.submatrix_apply,Matrix.of_apply,Placed.large_eq,Placed.small_eq
    (G := G) (i := i) a]
  cases e : (G i).b <;>
    simp [Cuts.rectangle,Cuts.big,Cuts.small,Cuts.alt,e,axis,Gate.mask,Frozen.Selection.minor]

include a p q in
theorem keep_eq (l : List (Gate V)) (showAt : V → Bool) :
    Cuts.flag G L.row L.col l showAt i p =
      keep U base (G i) (Cuts.below (G i) l) showAt q ∘ a.order (G := G) p q := by
  funext x
  simp only [Function.comp_apply,keep,Placed.large_eq]
  cases e : (G i).b <;> simp [Cuts.flag,Cuts.big,Cuts.side,e,axis]

include a p q in
theorem tag_eq :
    (fun k => Sum.map L.row L.col (Cuts.big G L.row L.col i (Cuts.index i p k))) =
      (tag (G i).b ∘ large U base (G i) q) ∘ a.order (G := G) p q := by
  funext x
  simp only [Function.comp_apply,Placed.large_eq]
  cases e : (G i).b <;> simp [Cuts.big,e,tag,axis]

end UMP.HI.PhaseLink.Reduced.Named

namespace UMP.HI.PhaseLink.Reduced.Named
open Finset UMP.Shell.Contact UMP.Shell.Border

variable {V T I F D : Type} [DecidableEq V] [Fintype T] [DecidableEq T] [Field F]
    {L : Frozen.Selection V T} {U : Finset V} {base : V → Bool}
    {G : I → Gate V} {i : I}

theorem scatter_twice [Fintype D] (f : T → V) (p : D → T) (w : D → F) (y : V) :
    (∑ x, if y = f x then ∑ k, if x = p k then w k else 0 else 0) =
      ∑ k, if y = f (p k) then w k else 0 := by
  calc
    _ = ∑ x, ∑ k, if x = p k then (if y = f x then w k else 0) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases e : y = f x <;> simp [e]
    _ = _ := by rw [sum_comm]; simp

theorem Placed.column (a : Placed L U (G i).H base)
    (l : List (Gate V)) (A : V → V → F) (showAt : V → Bool) :
    ∃ w : Fˣ, (fun y => ∑ x, if y = Sum.map L.row L.col x then
      Cuts.column G L.row L.col l (L.minor A) showAt i x else 0) =
      (w : F) • read U base (G i) (Cuts.below (G i) l) A showAt := by
  classical
  have desc : (∀ g ∈ Cuts.below (G i) l, g.Balanced L.row L.col) ↔
      ∀ g ∈ Cuts.below (G i) l, balance U base g :=
    ⟨fun h g m => (a.balanced g (Cuts.mem_below.mp m).2).mp (h g m),
      fun h g m => (a.balanced g (Cuts.mem_below.mp m).2).mpr (h g m)⟩
  by_cases all : ∀ g ∈ Cuts.below (G i) l, g.Balanced L.row L.col
  case neg =>
    exact ⟨1,by funext y; simp [Cuts.column,all,read,mt desc.mpr all]⟩
  have root := a.balanced (G i) (Subset.refl _)
  by_cases p : (G i).Balanced L.row L.col
  case neg =>
    exact ⟨1,by funext y; simp [Cuts.column,p,read,mt root.mpr p]⟩
  have q := root.mp p
  let e := a.order (G := G) p q
  let f := a.right (G i) (Subset.refl _)
  refine ⟨orderSign e f F,?_⟩
  simp only [Cuts.column,ite_eq_left all,dite_eq_left p,read,ite_eq_left (desc.mp all),
    dite_eq_left q]
  have slots :
      (fun y => ∑ x, if y = Sum.map L.row L.col x then
        ∑ k, if x = Cuts.big G L.row L.col i (Cuts.index i p k) then
          UMP.Shell.Border.visible (Cuts.rectangle G L.row L.col l (L.minor A) i p)
            (Cuts.flag G L.row L.col l showAt i p) k else 0 else 0) =
      scatter (Cuts.rectangle G L.row L.col l (L.minor A) i p)
        (Cuts.flag G L.row L.col l showAt i p)
        (fun k => Sum.map L.row L.col (Cuts.big G L.row L.col i (Cuts.index i p k))) :=
    funext (scatter_twice _ (fun k => Cuts.big G L.row L.col i (Cuts.index i p k)) _)
  rw [slots,rectangle_eq (G := G) a p q,keep_eq (G := G) a p q,tag_eq (G := G) a p q]
  exact scatter_reorder _ e f _ _

end UMP.HI.PhaseLink.Reduced.Named
