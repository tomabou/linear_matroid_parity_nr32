import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

/-!
# The root panel and the bounded signature in §§6.3–6.4

Empty occupied blocks are allowed. The input to a correction is an actual
solution of the old system. Intermediate withdrawals need not be invertible.
-/

namespace UMP.Profile

open Matrix

section Elementary
variable {F : Type*} [Field F]

/-- A tip-only probe after eliminating a forced wire. -/
theorem dormant_entry (δ c : F) (hδ : δ ≠ 0) :
    0 - c * (-δ) / δ = c := by
  rw [mul_neg, neg_div, zero_sub, neg_neg, mul_div_cancel_right₀ _ hδ]

/-- Including the tip component of the bud itself would erase the probe. -/
theorem whole_bud_erased (δ c : F) (hδ : δ ≠ 0) :
    c - c * δ / δ = 0 := by
  rw [mul_div_cancel_right₀ _ hδ, sub_self]

/-- Recover the negative selector from a nonzero coordinate of the exposure.
The equality to a dedicated selector is only claimed on the given rows. -/
theorem selector_coordinate {A R : Type*} (x : A → F) (a : A) (hx : x a ≠ 0)
    (rows : R → A → F) (hd : ∀ r, rows r a = 0) :
    -(x a) / x a = -1 ∧ ∀ r, -(rows r a) / x a = 0 := by
  constructor
  · rw [neg_div, div_self hx]
  · intro r
    rw [hd, neg_zero, zero_div]

end Elementary

section Panel

variable {F A B X Y : Type*} [Field F]
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- (6.3) as a Schur complement, without identifying the two index sets. -/
theorem panel_identity (C : Matrix A B F) (CY : Matrix A Y F)
    (CX : Matrix X B F) (Linv : Matrix Y X F) :
    fromBlocks C (0 : Matrix A X F) (0 : Matrix Y B F) (0 : Matrix Y X F) -
      fromRows CY (-1 : Matrix Y Y F) * Linv * fromCols CX (-1 : Matrix X X F)
      = fromBlocks (C - CY * Linv * CX) (CY * Linv) (Linv * CX) (-Linv) := by
  rw [fromRows_mul, fromRows_mul_fromCols]
  ext i j
  cases i <;> cases j <;> simp

end Panel

/-- A includes all possible low rows, also linear combinations evaluated
on the raw reserve. I and U index retained and newly occupied low rows.
Y, E, V index retained, removed and newly occupied high columns. -/
structure Change (F A I U Y E V : Type*) where
  CY : Matrix A Y F
  CE : Matrix A E F
  CV : Matrix A V F
  kept : I → A
  fresh : U → A

namespace Change

variable {F A I U Y E V : Type*}
variable (c : Change F A I U Y E V)

def rows : I ⊕ U → A := Sum.elim c.kept c.fresh

def nextCols : Matrix A (Y ⊕ V) F := fromCols c.CY c.CV

def nextCore : Matrix (I ⊕ U) (Y ⊕ V) F := c.nextCols.submatrix c.rows id

/-- Old coordinates retained on Y, extended by zero on V. -/
def pad [Zero F] (h : Y ⊕ E → F) : Y ⊕ V → F := Sum.elim (h ∘ Sum.inl) 0

variable [Field F] [Fintype Y] [Fintype E] [Fintype V]

def oldPred (h : Y ⊕ E → F) : A → F := fromCols c.CY c.CE *ᵥ h

def g (z : A → F) (h : Y ⊕ E → F) : A → F := z - c.oldPred h

/-- The small tuple of selected row readings and deleted shadows. -/
def signature (z : A → F) (h : Y ⊕ E → F) : U ⊕ E → F :=
  Sum.elim (c.g z h ∘ c.fresh) (h ∘ Sum.inr)

def direct (z : A → F) (h : Y ⊕ E → F) : A ⊕ (Y ⊕ V) → F :=
  Sum.elim (c.g z h) (pad h)

def after (z : A → F) (hp : Y ⊕ V → F) : A ⊕ (Y ⊕ V) → F :=
  Sum.elim (z - c.nextCols *ᵥ hp) hp

def removed (s : U ⊕ E → F) : A → F := c.CE *ᵥ (s ∘ Sum.inr)

def rhs (s : U ⊕ E → F) : I ⊕ U → F :=
  Sum.elim (0 : I → F) (s ∘ Sum.inl) + (c.removed s ∘ c.rows)

theorem split_old (z : A → F) (h : Y ⊕ E → F) :
    c.oldPred h = c.nextCols *ᵥ pad h + c.removed (c.signature z h) := by
  rw [oldPred, fromCols_mulVec, nextCols, pad, fromCols_mulVec_sumElim, mulVec_zero, add_zero]
  rfl

omit [Fintype E] in
theorem nextCore_apply (hp : Y ⊕ V → F) (i : I ⊕ U) :
    (c.nextCore *ᵥ hp) i = (c.nextCols *ᵥ hp) (c.rows i) := rfl

/-- Subtract the old equations on the intersection of the two row sets.
The new rows contribute their actual old residual, including inactive values. -/
theorem correction_equation (z : A → F) (h : Y ⊕ E → F) (hp : Y ⊕ V → F)
    (old : ∀ i, c.g z h (c.kept i) = 0)
    (new : c.nextCore *ᵥ hp = z ∘ c.rows) :
    c.nextCore *ᵥ (hp - pad h) = c.rhs (c.signature z h) := by
  have split (a : A) :
      z a - (c.nextCols *ᵥ pad h) a = c.g z h a + c.removed (c.signature z h) a := by
    rw [g, Pi.sub_apply, c.split_old z, Pi.add_apply]
    abel
  rw [mulVec_sub, new]
  funext i
  rw [Pi.sub_apply, Function.comp_apply, nextCore_apply, split]
  cases i with
  | inl i =>
    change c.g z h (c.kept i) + _ = 0 + _
    rw [old]
    rfl
  | inr u => rfl

/-- The correction in all ordinary and shadow rows. -/
def increment (s : U ⊕ E → F) (δ : Y ⊕ V → F) : A ⊕ (Y ⊕ V) → F :=
  Sum.elim (c.removed s - c.nextCols *ᵥ δ) δ

theorem readings (z : A → F) (h : Y ⊕ E → F) (hp : Y ⊕ V → F) :
    c.after z hp =
      c.direct z h + c.increment (c.signature z h) (hp - pad h) := by
  funext i
  cases i with
  | inl a =>
    change (z - c.nextCols *ᵥ hp) a =
      c.g z h a + (c.removed (c.signature z h) - c.nextCols *ᵥ (hp - pad h)) a
    rw [g, c.split_old z, mulVec_sub]
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  | inr y =>
    change hp y = pad (V := V) h y + (hp y - pad (V := V) h y)
    abel

variable [Fintype I] [Fintype U]

/-- Compute the profile increment solely from the tuple and the new inverse. -/
def decode (L : Matrix (Y ⊕ V) (I ⊕ U) F) (s : U ⊕ E → F) :
    A ⊕ (Y ⊕ V) → F := c.increment s (L *ᵥ c.rhs s)

/-- Both parts of (6.4) including the retained- and fresh-shadow rows. -/
theorem correction [DecidableEq Y] [DecidableEq V]
    (L : Matrix (Y ⊕ V) (I ⊕ U) F) (inv : L * c.nextCore = 1)
    (z : A → F) (h : Y ⊕ E → F) (hp : Y ⊕ V → F)
    (old : ∀ i, c.g z h (c.kept i) = 0)
    (new : c.nextCore *ᵥ hp = z ∘ c.rows) :
    hp - pad h = L *ᵥ c.rhs (c.signature z h) ∧
    c.after z hp = c.direct z h + c.decode L (c.signature z h) := by
  have hδ : hp - pad h = L *ᵥ c.rhs (c.signature z h) := by
    rw [← c.correction_equation z h hp old new, mulVec_mulVec, inv, one_mulVec]
  refine ⟨hδ, ?_⟩
  rw [c.readings z h, hδ]
  rfl

/-- A zero direct part need only be certified on the actual post-active rows. -/
theorem share_zero [DecidableEq Y] [DecidableEq V]
    (L : Matrix (Y ⊕ V) (I ⊕ U) F) (inv : L * c.nextCore = 1)
    (z : A → F) (h : Y ⊕ E → F) (hp : Y ⊕ V → F)
    (old : ∀ i, c.g z h (c.kept i) = 0)
    (new : c.nextCore *ᵥ hp = z ∘ c.rows)
    {R : Type*} (active : R → A ⊕ (Y ⊕ V))
    (d0 : ∀ r, c.direct z h (active r) = 0) :
    c.after z hp ∘ active = c.decode L (c.signature z h) ∘ active := by
  rw [(c.correction L inv z h hp old new).2]
  funext r
  simp only [Function.comp_apply, Pi.add_apply, d0, zero_add]

/-- Distinct post-update profiles among all direct-zero targets are bounded
by the field size to the actual border width. No old-class factor occurs. -/
theorem count_distinct [Fintype F] [DecidableEq Y] [DecidableEq V]
    (L : Matrix (Y ⊕ V) (I ⊕ U) F) (inv : L * c.nextCore = 1)
    {R T : Type*} [Fintype T] (active : R → A ⊕ (Y ⊕ V))
    (z : T → A → F) (h : T → Y ⊕ E → F) (hp : T → Y ⊕ V → F)
    (old : ∀ t i, c.g (z t) (h t) (c.kept i) = 0)
    (new : ∀ t, c.nextCore *ᵥ hp t = z t ∘ c.rows)
    (d0 : ∀ t r, c.direct (z t) (h t) (active r) = 0)
    (distinct : Function.Injective fun t => c.after (z t) (hp t) ∘ active) :
    Fintype.card T ≤ Fintype.card F ^ (Fintype.card U + Fintype.card E) := by
  classical
  have hi : Function.Injective (fun t => c.signature (z t) (h t)) := by
    intro t t' he
    apply distinct
    change c.after (z t) (hp t) ∘ active = c.after (z t') (hp t') ∘ active
    change c.signature (z t) (h t) = c.signature (z t') (h t') at he
    rw [c.share_zero L inv (z t) (h t) (hp t) (old t) (new t) active (d0 t),
      c.share_zero L inv (z t') (h t') (hp t') (old t') (new t') active (d0 t'), he]
  simpa only [Fintype.card_fun, Fintype.card_sum] using
    Fintype.card_le_of_injective _ hi

end Change
end UMP.Profile
