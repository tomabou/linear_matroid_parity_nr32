import UMP.ShellBandProbeReverse

/-! # Determinant criterion for the physical anchor and probe test

Position IDs are retained, including private contacts and the two ends
of each central record. The criterion is exact on singular proposals.
-/
namespace UMP.Shell.Chain.Probe
open Finset Matrix Sum

variable {F X I U : Type*} [Field F] {h p f : ℕ} {g : U → ℕ} {M : Matrix U U F}

def swap : V I Bool → V I Bool
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inl i
  | .inr (.inr b) => .inr (.inr b)

def anchor (I : Type*) : V I Bool := .inr (.inr false)
def test (I : Type*) : V I Bool := .inr (.inr true)

theorem layout (i j : I → U) (s : Bool → U)
    (pair : ∀ k, g (i k) + g (j k) = 2*h+1+1)
    (ps : g (s false) = p) (qs : g (s true) = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p) :
    Layout (g ∘ Sum.elim i (Sum.elim j s)) swap (anchor I) (test I) h p f := by
  refine ⟨ph,cap,ps,qs,by simp [anchor,test],?_,?_⟩
  · rintro (k|k|b) <;> rfl
  · rintro (k|k|(_|_)) left right
    · simp [swap,add_comm (g (j k)),pair]
    · simp [swap,pair]
    · exact (left rfl).elim
    · exact (right rfl).elim

variable [Fintype I] [DecidableEq I]

theorem det_iff (tight : Complementary (2*h+1) g M)
    (skew : ∀ u v, M u v = -M v u)
    (i j : I → U) (s : Bool → U)
    (pair : ∀ k, g (i k) + g (j k) = 2*h+1+1)
    (ps : g (s false) = p) (qs : g (s true) = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p) :
    let u := Sum.elim i (Sum.elim j s)
    let B := M.submatrix u u
    let a := g ∘ u
    B.det ≠ 0 ↔ Shape a h p f ∧
      if f ≤ h then Low B a swap (anchor I) (test I) p f
      else High B a swap (anchor I) (test I) h p f := by
  intro u B a
  have L := layout i j s pair ps qs ph cap
  have localTight : Complementary (2*h+1) a B := fun x y => tight (u x) (u y)
  have localSkew : ∀ x y, B x y = -B y x := fun x y => skew (u x) (u y)
  constructor
  · intro nz
    have sh := shape tight i j s pair ps qs ph cap nz
    refine ⟨sh,?_⟩
    split
    · exact forward_low L localTight nz (by assumption)
    · exact forward_high L localTight nz sh (by omega)
  · rintro ⟨sh,pf⟩
    split at pf
    · exact reverse_low localTight localSkew sh (by assumption) pf
    · exact reverse_high localTight localSkew sh L (by omega) pf

/-- The same predecessor u is used in both coefficients. -/
def direction {E : Type*} [AddCommGroup E] [Module F E] (B : Matrix X X F)
    (v : X → E) (u x y : X) := B u x • v y - B u y • v x

theorem direction_test {E : Type*} [AddCommGroup E] [Module F E] (B : Matrix X X F)
    (v : X → E) (β : E →ₗ[F] F) (u t x y : X)
    (tx : B t x = β (v x)) (ty : B t y = β (v y)) :
    minor B u t x y = β (direction B v u x y) := by
  simp [minor,tx,ty,direction,mul_comm (B u y)]

end UMP.Shell.Chain.Probe
