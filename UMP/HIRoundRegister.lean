import UMP.HIRoundBirth

/-!
# Cut insertion and the actual first-cut log

The log is a projection of the *current* search state. There is no
separate history argument. Each insertion puts the new cut in the
family and records the current round in its timestamp table.
-/

namespace UMP.HI.Model.Frame
open Frozen Finset

variable {S V F : Type} {m : Model S V} {f g : Frame V F} {s : S}
  {x y : V} {k : ℕ} {H K : Finset V}

def Nested (f : Frame V F) :=
  ∀ H ∈ f.cuts, ∀ K ∈ f.cuts, ∀ x ∈ H, x ∈ K → H ⊆ K ∨ K ⊆ H

/-- Blocks in a union join the new cut entirely. With an inherited bud,
this is possible because the old cut has already omitted the bud. -/
structure Enlarge (f : Frame V F) (H : Finset V) : Prop where
  fresh : H ∉ f.cuts
  inhabited : H.Nonempty
  whole : ∀ K ∈ f.cuts, ∀ x ∈ K, x ∈ H → K ⊆ H

def Stable (f : Frame V F) (o : Tree V) :=
  ∀ x, f.o.labeled x → o.level x = f.o.level x

variable [DecidableEq V]

def add (f : Frame V F) (k : ℕ) (H : Finset V) (A : V → V → F) (o : Tree V) : Frame V F :=
  ⟨A,o,insert H f.cuts,fun K => if K = H then k else f.tick K⟩

variable {o : Tree V} {A : V → V → F}

theorem Enlarge.nested (h : f.Enlarge H) (n : f.Nested) : (f.add k H A o).Nested := by
  intro J hJ K hK x hx hy
  rcases mem_insert.mp hJ with rfl|j <;> rcases mem_insert.mp hK with rfl|l
  · exact .inl le_rfl
  · exact .inr (h.whole K l x hy hx)
  · exact .inl (h.whole J j x hx hy)
  · exact n J j K l x hx hy

theorem Enlarge.outside (h : f.Enlarge H) (u : (f.add k H A o).First x y H) :
    f.Outside x y := by
  intro K hK both
  have le := u.2.2.2 K (mem_insert_of_mem hK) both.1 both.2
  exact h.fresh ((le.antisymm (h.whole K hK x both.1 u.2.1)).symm ▸ hK)

variable [Field F]

def Stamped (f : Frame V F) (x y : V) (p q a : ℕ) : Prop :=
  Adj f.A x y ∧ p = f.o.level x ∧ q = f.o.level y ∧
    ∃ K, f.First x y K ∧ a = f.tick K

/-- A common cut keeps a contact or supplies a birth in its current
round. The proof concerns contacts at their first common cut only. -/
def Progress (m : Model S V) (s : S) (f g : Frame V F) (k : ℕ) :=
  ∀ x y p q a, g.Stamped x y p q a →
    f.Stamped x y p q a ∨ (a = k ∧ m.Birth s k x y p q)

theorem Enlarge.progress (h : f.Enlarge H) (ok : f.Sound m s) (stable : f.Stable o)
    (old : ∀ J ∈ f.cuts, ∀ x ∈ J, ∀ y ∈ J, Adj A x y → Adj f.A x y)
    (new : ∀ x ∈ H, ∀ y ∈ H, f.Outside x y → Adj A x y →
      m.Birth s k x y (o.level x) (o.level y)) :
    Progress m s f (f.add k H A o) k := by
  rintro x y _ _ _ ⟨e,rfl,rfl,J,u,rfl⟩
  rcases u with ⟨hJ,hx,hy,minim⟩
  rcases mem_insert.mp hJ with rfl|prior
  · right
    refine ⟨by simp [add],new _ hx _ hy ?_ e⟩
    exact h.outside (k := k) (o := o) (A := A) ⟨mem_insert_self _ _,hx,hy,minim⟩
  · left
    have ne : J ≠ H := fun eq => h.fresh (eq ▸ prior)
    refine ⟨old _ prior _ hx _ hy e,stable x (ok.covered J prior _ hx),
      stable y (ok.covered J prior _ hy),J,⟨prior,hx,hy,?_⟩,by simp [add,ne]⟩
    exact fun K hK => minim K (mem_insert_of_mem hK)

variable {d : Step2 V} {base : V → Bool}

/-- A new cut excludes the fresh bud. Consequently, neither position
of the fresh pair can belong to a previously recorded cut. The numerical
mask is constant on every such cut. -/
theorem Insertion.past (v : Insertion f g d base H) (h : f.Enlarge H)
    (fresh : ∀ K ∈ f.cuts, ∀ x ∈ K, d.old x) :
    ∀ J ∈ f.cuts, ∀ x ∈ J, ∀ y ∈ J, Adj g.A x y → Adj f.A x y := by
  intro J hj x hx y hy e
  have ox := fresh J hj x hx
  have oy := fresh J hj y hy
  apply v.oldAdj ox oy _ e
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro xi
    have xin := (v.cut x).mpr ⟨xi,ox.1⟩
    exact ((v.cut y).mp (h.whole _ hj x hx xin hy)).1
  · intro yi
    have yin := (v.cut y).mpr ⟨yi,oy.1⟩
    exact ((v.cut x).mp (h.whole _ hj y hy yin hx)).1

/-- The two sorts of labeling after a pivot. -/
inductive Labeling (m : Model S V) (s : S) (f g : Frame V F) (d : Step2 V)
    (H : Finset V) (k : ℕ) : Prop
  | ordinary (branch : m.Branch s f.o d)
      (grant : ∀ x, d.old x → x ∈ H → f.Grant g k x)
  | immediate (pred : f.o.level d.c = k)
      (age : ∀ x, d.old x → x ∈ H → g.o.level x = k+1)

/-- The four forms of local update: ordinary Grow, inherited bud,
new dummy, and immediate merger as part of Grow. -/
inductive Move (m : Model S V) (s : S) (f : Frame V F) (k : ℕ) : Frame V F → Prop
  | grow (o : Tree V) (stable : f.Stable o) : Move m s f k {f with o}
  | reuse (o : Tree V) (H : Finset V) (h : f.Enlarge H) (stable : f.Stable o)
      (grant : ∀ x ∈ H, f.Grant (f.add k H f.A o) k x) :
      Move m s f k (f.add k H f.A o)
  | pivot (o : Tree V) (H : Finset V) (h : f.Enlarge H) (stable : f.Stable o)
      (d : Step2 V) (base : V → Bool)
      (v : Insertion f (f.add k H (d.after f.A) o) d base H)
      (fresh : ∀ K ∈ f.cuts, ∀ x ∈ K, d.old x)
      (assign : Labeling m s f (f.add k H (d.after f.A) o) d H k) :
      Move m s f k (f.add k H (d.after f.A) o)

theorem Move.nested (step : Move m s f k g) (n : f.Nested) : g.Nested := by
  cases step with
  | grow => exact n
  | reuse _ _ h => exact h.nested n
  | pivot _ _ h => exact h.nested n

theorem Move.progress (step : Move m s f k g) (ok : f.Sound m s) :
    Progress m s f g k := by
  cases step with
  | grow o stable =>
    rintro x y _ _ _ ⟨e,rfl,rfl,K,u,rfl⟩
    exact .inl ⟨e,stable _ (ok.covered K u.1 _ u.2.1),
      stable _ (ok.covered K u.1 _ u.2.2.1),K,u,rfl⟩
  | reuse o H h stable grant =>
    apply h.progress ok stable (fun _ _ _ _ _ _ e => e)
    intro x hx y hy outside e
    exact ok.internal outside e (grant x hx) (grant y hy)
  | pivot o H h stable d base v fresh assign =>
    apply h.progress ok stable (v.past h fresh)
    intro x hx y hy outside e
    cases assign with
    | ordinary br grant => exact v.ordinary ok br grant hx hy outside e
    | immediate pred age => exact v.immediate pred age hx hy outside e

end UMP.HI.Model.Frame
