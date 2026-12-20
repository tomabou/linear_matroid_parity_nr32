import UMP.HIReducedColumn

/-! # A matching inside a single named cofactor

A nonzero coordinate supplies one nonzero determinant term after testing
against the corresponding unit vector.  Removing the test column gives
a matching of the original names with exactly that coordinate deleted.
All edge permissions are read from the same masked rectangle.
-/

namespace UMP.HI.PhaseLink.Reduced.Named
open Finset UMP.Shell.Contact UMP.Shell.Border
variable {V F : Type} [DecidableEq V] [Field F]

private theorem term {C : Type} [Fintype C] [DecidableEq C]
    (B : Matrix (Option C) C F) (k : Option C) (nz : cofactor B k ≠ 0) :
    ∃ σ : Equiv.Perm (Option C), σ none = k ∧ ∀ i, B (σ (some i)) i ≠ 0 := by
  have det : (complete B (Pi.single k 1)).det ≠ 0 := by
    simpa [← complete_test,dotProduct,Pi.single_apply] using nz
  rw [Matrix.det_apply'] at det
  obtain ⟨σ,_,ne⟩ := exists_ne_zero_of_sum_ne_zero det
  have prod (i : Option C) : complete B (Pi.single k 1) (σ i) i ≠ 0 :=
    (prod_ne_zero_iff.mp (right_ne_zero_of_mul ne)) i (mem_univ _)
  exact ⟨σ,by simpa [complete,Pi.single_apply] using prod none,fun i => prod (some i)⟩

/-- Both directions of the selected edges carry the permission for
the endpoint inside any crossed wall. -/
structure Matching (T : Finset V) (base : V → Bool) (l : List (Gate V))
    (A : V → V → F) (f : V → V) : Prop where
  within : ∀ x ∈ T, f x ∈ T
  back : ∀ x ∈ T, f (f x) = x
  flip : ∀ x ∈ T, base x ≠ base (f x)
  link : ∀ x ∈ T, Adj A x (f x)
  passes : ∀ x ∈ T, ∀ c ∈ l, x ∈ c.H → f x ∉ c.H → c.eligible x = true ∧ base x = c.b

variable {U T : Finset V} {base : V → Bool} {g : Gate V}
    {l : List (Gate V)} {A : V → V → F} {showAt : V → Bool} {z : V}

omit [DecidableEq V] in
theorem Matching.inj {f} (m : Matching T base l A f) : Set.InjOn f (T : Set V) := by
  intro x mx y my eq
  exact (m.back x mx).symm.trans ((congrArg f eq).trans (m.back y my))

private def Edge (base : V → Bool) (A : V → V → F) (l : List (Gate V)) (x y : V) : Prop :=
  Adj A x y ∧ ∀ c ∈ l, (x ∈ c.H → y ∉ c.H → c.eligible x = true ∧ base x = c.b) ∧
    (y ∈ c.H → x ∉ c.H → c.eligible y = true ∧ base y = c.b)

omit [DecidableEq V] in
private theorem Edge.symm {x y} (e : Edge base A l x y) : Edge base A l y x :=
  ⟨e.1.symm,fun c mc => (e.2 c mc).symm⟩

omit [DecidableEq V] in
private theorem edge_of_mask {x y} (hx : base x = true) (hy : base y = false)
    (nz : Gate.mask l id id (Matrix.of A) x y ≠ 0) : Edge base A l x y := by
  classical
  simp only [Gate.mask,Matrix.of_apply,id_eq] at nz
  split at nz
  · rename_i perm
    refine ⟨.inl nz,fun c mc => ?_⟩
    have p := perm c mc
    cases e : c.b <;> simp [Gate.permit,Gate.direct,e] at p <;> grind
  · contradiction

private theorem edge_of_rect {h : balance U base g} {k i}
    (nz : rect U base g l A h k i ≠ 0) :
    Edge base A l (large U base g h k) i.val := by
  have x : base (large U base g h k) = g.b := (mem_filter.mp (idx U base g h k).property).2
  have y : base i.val = !g.b := (mem_filter.mp i.property).2
  by_cases b : g.b = true
  · simp [rect,b] at nz x y
    exact edge_of_mask x y nz
  · have e := Bool.eq_false_iff.mpr b
    simp [rect,e] at nz x y
    exact (edge_of_mask y x nz).symm

omit [DecidableEq V] in
private theorem from_pairs {I : Type} (a b : I → V)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (diff : ∀ i j, base (a i) ≠ base (b j))
    (cover : ∀ x, x ∈ T ↔ ∃ i, x = a i ∨ x = b i)
    (edges : ∀ i, Edge base A l (a i) (b i)) (z : V) :
    ∃ f, Matching T base l A f := by
  classical
  let _ : Nonempty V := ⟨z⟩
  have paired : ∀ x ∈ T, ∃ y, ∃ i, (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i) := by
    intro x mx
    obtain ⟨i,rfl|rfl⟩ := (cover x).mp mx
    · exact ⟨_,i,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,i,.inr ⟨rfl,rfl⟩⟩
  choose! f hf using paired
  have ab (i) : f (a i) = b i := by
    obtain ⟨j,⟨e,m⟩|⟨e,_⟩⟩ := hf (a i) ((cover _).mpr ⟨i,.inl rfl⟩)
    · exact m.trans (congrArg b (ia e).symm)
    · exact (diff i j (congrArg base e)).elim
  have ba (i) : f (b i) = a i := by
    obtain ⟨j,⟨e,_⟩|⟨e,m⟩⟩ := hf (b i) ((cover _).mpr ⟨i,.inr rfl⟩)
    · exact (diff j i (congrArg base e.symm)).elim
    · exact m.trans (congrArg a (ib e).symm)
  have spec (x) (mx : x ∈ T) :
      f x ∈ T ∧ f (f x) = x ∧ base x ≠ base (f x) ∧ Edge base A l x (f x) := by
    obtain ⟨i,rfl|rfl⟩ := (cover x).mp mx
    · rw [ab,ba]
      exact ⟨(cover _).mpr ⟨i,.inr rfl⟩,rfl,diff i i,edges i⟩
    · rw [ba,ab]
      exact ⟨(cover _).mpr ⟨i,.inl rfl⟩,rfl,(diff i i).symm,(edges i).symm⟩
  exact ⟨f,fun x m => (spec x m).1,fun x m => (spec x m).2.1,fun x m => (spec x m).2.2.1,
    fun x m => (spec x m).2.2.2.1,fun x m c mc => ((spec x m).2.2.2.2 c mc).1⟩

private theorem from_cofactor (h : balance U base g) (k)
    (atZ : large U base g h k = z) (nz : cofactor (rect U base g l A h) k ≠ 0) :
    ∃ f, Matching ((U ∩ g.H).erase z) base l A f := by
  obtain ⟨σ,none_k,ne⟩ := term _ _ nz
  let I := ↥(inside U g.H base (!g.b))
  let a := fun i : I => large U base g h (σ (some i))
  let b := fun i : I => i.val
  have ma (i) : a i ∈ inside U g.H base g.b := (idx U base g h _).property
  have mb (i) : b i ∈ inside U g.H base (!g.b) := i.property
  have inj : Function.Injective (large U base g h) :=
    fun _ _ e => (idx U base g h).injective (Subtype.ext e)
  have name : large U base g h (σ none) = z := none_k ▸ atZ
  refine from_pairs a b (fun _ _ e => Option.some.inj (σ.injective (inj e)))
    Subtype.val_injective ?_ ?_ (fun i => edge_of_rect (ne i)) z
  · intro i j
    rw [(mem_filter.mp (ma i)).2,(mem_filter.mp (mb j)).2]
    simp
  intro x
  constructor
  · intro mx
    obtain ⟨notZ,mem⟩ := mem_erase.mp mx
    by_cases eq : base x = g.b
    · let y : ↥(inside U g.H base g.b) := ⟨x,mem_filter.mpr ⟨mem,eq⟩⟩
      obtain ⟨i,e⟩ := (σ.trans (idx U base g h)).surjective y
      have same : large U base g h (σ i) = x := congrArg Subtype.val e
      cases i with
      | none => exact (notZ (same.symm.trans name)).elim
      | some i => exact ⟨i,.inl same.symm⟩
    have opp : base x = !g.b := by cases e : g.b <;> cases d : base x <;> simp [d,e] at eq ⊢
    exact ⟨⟨x,mem_filter.mpr ⟨mem,opp⟩⟩,.inr rfl⟩
  · rintro ⟨i,rfl|rfl⟩
    · refine mem_erase.mpr ⟨?_,(mem_filter.mp (ma i)).1⟩
      intro eq
      have : some i = none := σ.injective (inj (eq.trans name.symm))
      contradiction
    · refine mem_erase.mpr ⟨?_,(mem_filter.mp (mb i)).1⟩
      intro eq
      have hz : z ∈ inside U g.H base g.b := atZ ▸ (idx U base g h k).property
      have side := (mem_filter.mp (mb i)).2
      rw [eq,(mem_filter.mp hz).2] at side
      simp at side

/-- A nonzero tagged entry yields a matching, without assuming a
successful global exchange or a nonsingular completion outside the wall. -/
theorem read_matching {d : Bool} (nz : read U base g l A showAt (tag d z) ≠ 0) :
    ∃ f, Matching ((U ∩ g.H).erase z) base l A f := by
  classical
  obtain ⟨h,b⟩ := read_balance U base g l A showAt (fun e => nz (congrFun e _))
  simp only [read,ite_eq_left b,dite_eq_left h,scatter] at nz
  obtain ⟨k,_,m⟩ := exists_ne_zero_of_sum_ne_zero nz
  split at m
  · rename_i eq
    have name : large U base g h k = z := by
      simpa [tag,Function.comp_apply,apply_ite (Sum.elim id id)] using
        (congrArg (Sum.elim id id) eq).symm
    unfold UMP.Shell.Border.visible UMP.Shell.Border.project at m
    split at m
    · exact from_cofactor h k name m
    · contradiction
  · contradiction

end UMP.HI.PhaseLink.Reduced.Named
