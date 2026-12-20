import UMP.ShellBorderSurface

/-!
# A local calculation for one maximal wall

The other maximal walls, their descendants, and the external table are
not queried by this cofactor. There is one output slot per original
vertex slot. In particular a descendant with the wrong imbalance gives a
zero column for this wall alone.
-/
namespace UMP.Shell.Border.Cuts
open UMP.Shell.Contact Matrix Finset Sum

variable {V I T F : Type} [DecidableEq V] [Fintype T] [DecidableEq T] [Field F]
    {G : I → Gate V} {u v : T → V} {l : List (Gate V)} {M : Matrix T T F}

def below (g : Gate V) (l : List (Gate V)) := l.filter (fun b => decide (b.H ⊆ g.H))

theorem mem_below {g b : Gate V} : b ∈ below g l ↔ b ∈ l ∧ b.H ⊆ g.H := by
  simp [below]

variable (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (cover : ∀ g ∈ l, ∃ i, g.H ⊆ (G i).H)

include sep cover in
omit [DecidableEq V] in
theorem restrict_wall (i : I) (g : Gate V) (m : g ∈ l) {x : V}
    (h : x ∈ (G i).H) (a : x ∈ g.H) : g.H ⊆ (G i).H := by
  obtain ⟨j,sub⟩ := cover g m
  have : j = i := of_not_not fun ne => disjoint_left.mp (sep j i ne) (sub a) h
  exact this ▸ sub

include sep cover in
theorem restrict_passes (i : I) (b : Bool) {x : V} (h : x ∈ (G i).H) :
    passes (below (G i) l) b x ↔ passes l b x := by
  exact ⟨fun q g m a => q _ (mem_below.mpr ⟨m,restrict_wall sep cover i g m h a⟩) a,
    fun q g m => q g (mem_below.mp m).1⟩

include sep cover in
theorem restrict_permit (i : I) {x y : V} (a : x ∈ (G i).H) (b : y ∈ (G i).H) :
    (∀ g ∈ below (G i) l, g.permit x y) ↔ (∀ g ∈ l, g.permit x y) := by
  refine ⟨fun q g m => ?_,fun q g m => q _ (mem_below.mp m).1⟩
  by_cases s : g.H ⊆ (G i).H
  · exact q _ (mem_below.mpr ⟨m,s⟩)
  have ax : x ∉ g.H := fun h => s (restrict_wall sep cover i g m a h)
  have by' : y ∉ g.H := fun h => s (restrict_wall sep cover i g m b h)
  cases e : g.b <;> simp [Gate.permit,Gate.direct,e,ax,by']

include sep cover in
omit [Fintype T] [DecidableEq T] in
theorem restrict_edge (i : I) {x y : T ⊕ T} (a : Sum.elim u v x ∈ (G i).H)
    (b : Sum.elim u v y ∈ (G i).H) :
    alt (Gate.mask (below (G i) l) u v M) x y = alt (Gate.mask l u v M) x y := by
  classical
  cases x <;> cases y <;> simp [alt]
  · simp only [Sum.elim_inl,Sum.elim_inr] at a b
    simp only [Gate.mask,of_apply]
    exact if_congr (restrict_permit sep cover i a b) rfl rfl
  · simp only [Sum.elim_inl,Sum.elim_inr] at a b
    simp only [Gate.mask,of_apply]
    exact if_congr (restrict_permit sep cover i b a) rfl rfl

/-- This type does not depend on balance at any other wall. -/
noncomputable def index (i : I) (h : (G i).Balanced u v) :
    Option (Small G u v i) ≃ Large G u v i :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe]
    exact h.symm)

variable (G u v l M) (showAt : V → Bool)

noncomputable def rectangle (i : I) (h : (G i).Balanced u v) :=
  (alt (Gate.mask (below (G i) l) u v M)).submatrix
    (big G u v i ∘ index i h) (small G u v i)

noncomputable def flag (i : I) (h : (G i).Balanced u v) (k : Option (Small G u v i)) : Bool :=
  let z := big G u v i (index i h k)
  mark (below (G i) l) (side z) (Sum.elim u v z) && showAt (Sum.elim u v z)

noncomputable def column (i : I) (x : T ⊕ T) : F := by
  classical
  exact if ∀ g ∈ below (G i) l, g.Balanced u v then
    if h : (G i).Balanced u v then
      ∑ k, if x = big G u v i (index i h k) then
        visible (rectangle G u v l M i h) (flag G u v l showAt i h) k else 0
    else 0
  else 0

variable {G u v l M showAt}

include sep cover in
omit [DecidableEq T] in
theorem rectangle_eq (h : ∀ i, (G i).Balanced u v) (i : I) :
    rectangle G u v l M i (h i) = internal G u v h (Gate.mask l u v M) i := by
  ext x y
  exact restrict_edge sep cover i (big_in G u v i (index i (h i) x)) (small_in G u v i y)

include sep cover in
omit [DecidableEq T] in
theorem flag_eq (h : ∀ i, (G i).Balanced u v) (i : I) :
    flag G u v l showAt i (h i) = retain h l showAt i := by
  classical
  funext k
  let z := big G u v i (index i (h i) k)
  have eq := restrict_passes sep cover i (side z) (big_in G u v i (index i (h i) k))
  apply Bool.eq_iff_iff.mpr
  simp only [flag,retain,Bool.and_eq_true,mark_true,decide_eq_true_eq]
  exact and_congr eq Iff.rfl

theorem column_bad (i : I) {g : Gate V} (m : g ∈ l) (s : g.H ⊆ (G i).H)
    (bad : ¬g.Balanced u v) (x : T ⊕ T) : column G u v l M showAt i x = 0 := by
  classical
  have no : ¬∀ g ∈ below (G i) l, g.Balanced u v :=
    fun h => bad (h g (mem_below.mpr ⟨m,s⟩))
  simp [column,no]

include sep cover in
theorem column_ok (h : ∀ i, (G i).Balanced u v) (b : ∀ g ∈ l, g.Balanced u v)
    (i : I) (x : T ⊕ T) :
    column G u v l M showAt i x = ∑ k, if x = big G u v i (expand h i k) then
      visible (internal G u v h (Gate.mask l u v M) i) (retain h l showAt i) k else 0 := by
  classical
  have q : ∀ g ∈ below (G i) l, g.Balanced u v := fun g m => b g (mem_below.mp m).1
  simp only [column,ite_eq_left q,dite_eq_left (h i),rectangle_eq sep cover h,flag_eq sep cover h]
  rfl

end UMP.Shell.Border.Cuts
