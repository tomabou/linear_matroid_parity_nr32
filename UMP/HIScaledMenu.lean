import UMP.HIScaledBoundary
import UMP.HIShellStagePassMenu
import UMP.ShellRayTests

/-!
# Store representatives only for supports that actually occur

A mathematical extension by the original family supplies the contract.
The physical table is identical to the one using the given representatives,
including the dummy records at interior empty levels.
-/
namespace UMP.HI.Face.Stair
open Finset

variable {I W F : Type} {n r : ℕ} [Field F]

theorem Rescaled.coord {x y : Selection n → W → F} (u : Rescaled F x y)
    (R : Selection n) (z : W) : y R z ≠ 0 ↔ x R z ≠ 0 := by
  rw [u.spec,Pi.smul_apply,smul_eq_mul]
  exact ⟨right_ne_zero_of_mul,mul_ne_zero (u.coeff R).ne_zero⟩

namespace Layout
section
variable {x y : Selection n → W → F} {U : Selection n} {j : ℕ}

theorem StageBasis.rescale {target : Selection n → Prop} {l : List (Selection n)}
    (b : StageBasis x U j target l) (u : Rescaled F x y) :
    StageBasis y U j target l := by
  refine ⟨b.genuine,u.independent b.independent,?_,?_⟩
  · intro P mem
    obtain ⟨a,c,sparse⟩ := b.sparse P mem
    exact ⟨a,c,fun z nz => sparse z ((u.coord P z).mp nz)⟩
  · intro P sub len t
    rw [u.spec]
    exact Submodule.smul_mem _ _ (u.span_le (b.span P sub len t))

/-- The very same charged positions witness coverage after scaling. -/
def Side.rescale {m : ℕ → List (Selection n)} {t : ℕ}
    (s : Side x m U j t) (u : Rescaled F x y) : Side y m U j t :=
  ⟨s.terminal,s.height,s.exitBit,s.bt,s.bu,s.term,s.buds,s.place,s.coord,
    fun k h => u.independent (s.independent k h),
    fun k h R mem z nz => s.cover k h R mem z ((u.coord R z).mp nz)⟩

end

variable {x y : I → Selection n → W → F} {m : Menu I n} {L : I → ℕ}

theorem StagedBases.rescale [DecidableEq I] {g : Fin n → I}
    {T : ∀ i, Fin (L i) → List (Selection n)}
    (b : StagedBases T g x) (u : ∀ i, Rescaled F (x i) (y i)) :
    StagedBases T g y :=
  fun i k => (b i k).rescale (u i)

/-- No constraint on the implementation away from listed supports. -/
def MatchesMenu (m : Menu I n) (x y : I → Selection n → W → F) : Prop :=
  ∀ i j R, R ∈ m i j → ∃ u : Fˣ, y i R = (u : F) • x i R

theorem MatchesMenu.of_tests
    (h : ∀ i j R, R ∈ m i j → ∀ β : (W → F) →ₗ[F] F,
      β (y i R) = 0 ↔ β (x i R) = 0) :
    MatchesMenu m x y :=
  fun i j R mem => Shell.ray_of_all_tests _ _ (h i j R mem)

theorem MatchesMenu.refl (m : Menu I n) (x : I → Selection n → W → F) :
    MatchesMenu m x x := fun _ _ _ _ => ⟨1,by simp⟩

theorem MatchesMenu.coord (u : MatchesMenu m x y) {i j R} (mem : R ∈ m i j) (z : W) :
    y i R z ≠ 0 ↔ x i R z ≠ 0 := by
  obtain ⟨c,e⟩ := u i j R mem
  rw [e,Pi.smul_apply,smul_eq_mul]
  exact ⟨right_ne_zero_of_mul,mul_ne_zero c.ne_zero⟩

/-- Used in the proof, never needed to fill the table. -/
def extendMenu (m : Menu I n) (x y : I → Selection n → W → F) (i : I)
    (R : Selection n) : W → F :=
  if R ∈ m i R.card then y i R else x i R

theorem MatchesMenu.extend (u : MatchesMenu m x y) (i : I) :
    Rescaled F (x i) (extendMenu m x y i) := by
  intro R
  unfold extendMenu
  split
  · next mem => exact u i R.card R mem
  · exact ⟨1,by simp⟩

section
variable [DecidableEq I] {g : Fin n → I}

theorem Genuine.records_extend (ok : Genuine g L m) (x y : I → Selection n → W → F) :
    record (L := L) (m := m) (extendMenu m x y) = record y := by
  funext p
  have mem : support p ∈ entries (m p.1 (offset p + 1)) := List.get_mem _ _
  rcases (entries_mem _ _).mp mem with hm|⟨_,dead⟩
  · have len := (ok _ _ _ hm).2.2.2
    simp [record,safe,extendMenu,len,hm]
  · simp [record,safe,dead]

theorem Genuine.table_extend (ok : Genuine g L m) (B : Table I (W → F) F r)
    (x y : I → Selection n → W → F) :
    table B (extendMenu m x y) L m = table B y L m := by
  unfold table locate
  rw [ok.records_extend x y]

end

theorem Genuine.bandPass_extend [Fintype I] [LinearOrder I] [DecidableEq F]
    {g : Fin n → I} (ok : Genuine g L m) (B : Table I (W → F) F r)
    (x y : I → Selection n → W → F) (start tip : I → ℕ)
    (a : ℕ) (s : Selection n) (Z : Finset (Fin r)) :
    bandPass B (extendMenu m x y) L m start tip a s Z =
    bandPass B y L m start tip a s Z := by
  unfold bandPass
  rw [ok.table_extend B x y]

end Layout
end UMP.HI.Face.Stair
