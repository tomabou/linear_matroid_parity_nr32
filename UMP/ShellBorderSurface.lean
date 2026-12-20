import UMP.ShellBorderGates
import UMP.ShellVisibleFamily

/-!
# External masks are simultaneous coordinate projections

Within a top wall the signed rectangle keeps both sides. Between walls
the mask separates into a test at each original endpoint. This makes the
cross terms bilinear evaluations of the projected, full cofactors on
the unmasked external table. An arbitrary hidden coordinate with no
external contact can be dropped at this last step.
-/
namespace UMP.Shell.Border.Cuts
open UMP.Shell.Contact Matrix Finset Sum

variable {V I T F : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] [Field F] {G : I → Gate V} {u v : T → V}
    {M : Matrix T T F} {l : List (Gate V)}

def passes (l : List (Gate V)) (b : Bool) (x : V) : Prop :=
  ∀ g ∈ l, x ∈ g.H → g.b = b ∧ g.eligible x = true

theorem permit_iff {x y : V} (dif : ∀ g ∈ l, x ∈ g.H → y ∉ g.H) :
    (∀ g ∈ l, g.permit x y) ↔ passes l true x ∧ passes l false y := by
  constructor
  · intro q
    constructor
    · intro g m hx
      have hy := dif g m hx
      have t := q g m
      cases e : g.b <;> simp [Gate.permit,Gate.direct,e,hx,hy] at t ⊢
      exact t
    · intro g m hy
      have hx : x ∉ g.H := fun h => dif g m h hy
      have t := q g m
      cases e : g.b <;> simp [Gate.permit,Gate.direct,e,hx,hy] at t ⊢
      exact t
  · rintro ⟨a,b⟩ g m
    have h := a g m
    have k := b g m
    unfold Gate.permit Gate.direct
    cases e : g.b <;> simp [e] at h k ⊢ <;> tauto

def side : T ⊕ T → Bool := Sum.elim (fun _ => true) (fun _ => false)

omit [Fintype T] [DecidableEq T] in
theorem different {x y : T ⊕ T} (nz : alt M x y ≠ 0) : side x ≠ side y := by
  cases x <;> cases y <;> simp [side,alt] at nz ⊢

noncomputable def mark (l : List (Gate V)) (b : Bool) (x : V) : Bool := by
  classical
  exact decide (passes l b x)

omit [DecidableEq V] in
theorem mark_true (b : Bool) (x : V) : mark l b x = true ↔ passes l b x := by
  classical
  exact decide_eq_true_iff

omit [Fintype T] [DecidableEq T] in
theorem pass_edge {x y : T ⊕ T}
    (dif : ∀ g ∈ l, Sum.elim u v x ∈ g.H → Sum.elim u v y ∉ g.H) :
    alt (Gate.mask l u v M) x y =
      if mark l (side x) (Sum.elim u v x) && mark l (side y) (Sum.elim u v y)
      then alt M x y else 0 := by
  classical
  rcases x with i|i <;> rcases y with j|j
  · simp [alt]
  · change ∀ g ∈ l, u i ∈ g.H → v j ∉ g.H at dif
    simp [mark_true, alt, Gate.mask, permit_iff dif, side]
  · have e : ∀ g ∈ l, u j ∈ g.H → v i ∉ g.H := fun g m a b => dif g m b a
    simp [mark_true, alt, Gate.mask, permit_iff e, side, and_comm]
    split <;> simp
  · simp [alt]

variable (h : ∀ i, (G i).Balanced u v)
omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem side_left (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (x : Rows (Small G u v) (Ext G u v)) (i : I)
    (hx : Sum.elim u v (left h x) ∈ (G i).H) :
    side (left h x) = (G i).b := by
  rcases x with ⟨j,k⟩|e
  · have eq : i = j := of_not_not fun n =>
      disjoint_left.mp (sep i j n) hx (big_in G u v j (expand h j k))
    subst j
    cases b : (G i).b <;> simp [side,left,big,b]
  · exact (e.property i hx).elim

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem outer_separate (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    {x y : Rows (Small G u v) (Ext G u v)}
    (nz : outer G u v h M x y ≠ 0) :
    ∀ i, Sum.elim u v (left h x) ∈ (G i).H → Sum.elim u v (left h y) ∉ (G i).H :=
  fun i a b => different (M := M) nz
    ((side_left h sep x i a).trans (side_left h sep y i b).symm)

def Isolated (G : I → Gate V) (u v : T → V) (M : Matrix T T F) (showAt : V → Bool) :=
  ∀ x y, alt M x y ≠ 0 → ∀ i, Sum.elim u v x ∈ (G i).H →
    Sum.elim u v y ∉ (G i).H → showAt (Sum.elim u v x) = true

noncomputable def retain (l : List (Gate V)) (showAt : V → Bool)
    (i : I) (k : Option (Small G u v i)) : Bool := by
  classical
  let z := big G u v i (expand h i k)
  exact decide (passes l (side z) (Sum.elim u v z)) && showAt (Sum.elim u v z)

variable {showAt : V → Bool}
omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem passes_left (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (cover : ∀ g ∈ l, ∃ i, g.H ⊆ (G i).H)
    (conf : Isolated G u v M showAt)
    {x y : Rows (Small G u v) (Ext G u v)}
    (nz : outer G u v h M x y ≠ 0) :
    permit (retain h l showAt) (Ext G u v) x = true ↔
      passes l (side (left h x)) (Sum.elim u v (left h x)) := by
  rcases x with ⟨i,k⟩|e
  · have hi := big_in G u v i (expand h i k)
    have a := conf _ _ nz i hi (outer_separate h sep nz i hi)
    change showAt (Sum.elim u v (big G u v i (expand h i k))) = true at a
    simp [permit,retain,a,left]
  · refine iff_of_true rfl ?_
    intro g m hin
    obtain ⟨i,sub⟩ := cover g m
    exact (e.property i (sub hin)).elim

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem outer_mask (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (cover : ∀ g ∈ l, ∃ i, g.H ⊆ (G i).H)
    (conf : Isolated G u v M showAt)
    (x y : Rows (Small G u v) (Ext G u v)) :
    let p := permit (retain h l showAt) (Ext G u v)
    outer G u v h (Gate.mask l u v M) x y =
      if p x && p y then outer G u v h M x y else 0 := by
  classical
  intro p
  by_cases nz : outer G u v h M x y ≠ 0
  · have dif : ∀ g ∈ l, Sum.elim u v (left h x) ∈ g.H →
        Sum.elim u v (left h y) ∉ g.H := by
      intro g m h₁ h₂
      obtain ⟨i,sub⟩ := cover g m
      exact outer_separate h sep nz i (sub h₁) (sub h₂)
    have ny : outer G u v h M y x ≠ 0 := by
      change alt M _ _ ≠ 0
      rw [flip]
      exact neg_ne_zero.mpr nz
    unfold p
    simp only [outer,submatrix_apply,pass_edge dif]
    apply if_congr _ rfl rfl
    simp only [mark_true, Bool.and_eq_true,passes_left h sep cover conf nz,
      passes_left h sep cover conf ny]
  · have nl := not_ne_iff.mp nz
    rw [nl]
    suffices outer G u v h (Gate.mask l u v M) x y = 0 by
      split <;> assumption
    unfold outer at nl ⊢
    simp only [submatrix_apply] at nl ⊢
    cases l₁ : left h x <;> cases l₂ : left h y <;>
      simp [alt,l₁,l₂] at nl ⊢ <;> simp [Gate.mask,nl]

theorem condensed_surface (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (cover : ∀ g ∈ l, ∃ i, g.H ⊆ (G i).H)
    (conf : Isolated G u v M showAt) :
    condensed G u v h (Gate.mask l u v M) =
      surface (internal G u v h (Gate.mask l u v M)) (retain h l showAt) (outer G u v h M) := by
  unfold condensed surface
  rw [← expose_frame]
  ext s t
  simp only [mul_apply,transpose_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [outer_mask h sep cover conf]
  simp only [exposed,of_apply,project,col_apply,Bool.and_eq_true]
  split_ifs <;> simp_all

end UMP.Shell.Border.Cuts
