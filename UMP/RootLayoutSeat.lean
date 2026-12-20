import UMP.RootLayoutOrder
import UMP.HIShellDecodeCodec

/-! # Permutation between grid positions and the two physical ends

An intermediate ID occupies the high side of panel j and the low side
of panel j+1. The middle ID occupies both high seats of panel a.
No grading of the old minor or prefix property of the extra is needed.
-/
namespace UMP.HI.Face.Stair.Layout
open Sum Shell.Chain Root.UnitStep.Stack

variable {I F : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n}
    {start tip : I → ℕ} {a : ℕ} {Z : Finset (Fin r)}

abbrev Places (a : ℕ) := Shell.Chain.V (Batch a) (Fin 2)

/-- Low incidence first. The two central seats follow centerPair. -/
def seat : Places a → Fin 2 × Fin (2*a+1+1)
  | inl (inl _) => (1,⟨a+1,by omega⟩)
  | inl (inr (j,u)) => (u,⟨j.val+1,by omega⟩)
  | inr (inl (inl _)) => (0,⟨a+1,by omega⟩)
  | inr (inl (inr (j,u))) => (u,⟨2*a+1-j.val,by omega⟩)
  | inr (inr u) => (u,0)

theorem seat_inj : Function.Injective (seat (a := a)) := by
  rintro ((⟨⟩|⟨j,u⟩)|((⟨⟩|⟨j,u⟩)|u)) ((⟨⟩|⟨k,v⟩)|((⟨⟩|⟨k,v⟩)|v)) h <;>
    simp only [seat,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff,
      Fin.val_zero,Fin.val_one] at h ⊢ <;> omega

noncomputable def seats (a : ℕ) : Places a ≃ Fin 2 × Fin (2*a+1+1) :=
  Equiv.ofBijective seat ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨seat_inj,by simp [Places,Shell.Chain.V];omega⟩)

/-- Interchange the two occurrences of an option when the entrance
is higher than the exit. -/
def turn (start : I → ℕ) (q : Batch a → Index L m) : Places a → Places a
  | inl z => if 2*a+1-(start (q z).1+offset (q z)) ≤ start (q z).1+offset (q z)+1 then
      inl z else inr (inl z)
  | inr (inl z) => if 2*a+1-(start (q z).1+offset (q z)) ≤ start (q z).1+offset (q z)+1 then
      inr (inl z) else inl z
  | inr (inr u) => inr (inr u)

def turns (start : I → ℕ) (q : Batch a → Index L m) : Equiv.Perm (Places a) := by
  have inv : Function.Involutive (turn start q) := by
    rintro (z|(z|u))
    · by_cases l : 2*a+1-(start (q z).1+offset (q z)) ≤ start (q z).1+offset (q z)+1 <;>
        simp only [turn,l,↓reduceIte]
    · by_cases l : 2*a+1-(start (q z).1+offset (q z)) ≤ start (q z).1+offset (q z)+1 <;>
        simp only [turn,l,↓reduceIte]
    · rfl
  exact ⟨_,_,inv,inv⟩

def pins (start : I → ℕ) (q : Batch a → Index L m) (s : Fin 2 → Fin r) :
    Places a → Cell L m r
  | inl z => port start a (q z) false
  | inr (inl z) => port start a (q z) true
  | inr (inr u) => inr (inr (s u))

theorem pins_eq (start : I → ℕ) (q : Batch a → Index L m) (s : Fin 2 → Fin r) :
    pins start q s = choose q s ∘ turns start q := by
  funext v
  change pins start q s v = choose q s (turn start q v)
  rcases v with z|(z|u)
  · simp [pins,turn,port];split <;> rfl
  · simp [pins,turn,port];split <;> rfl
  · rfl

abbrev Family (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ)
    (a : ℕ) (Z : Finset (Fin r)) :=
  ∀ j, j ≤ a+1 → Fin 2 → Band L m start tip a Z j

def readBatch (c : Tier L m start tip a (a+1)) (h : Family L m start tip a Z) :
    Batch a → Index L m
  | inl _ => c.val
  | inr (j,u) => (h (j.val+1) (by omega) u).1.val

def readSource (h : Family L m start tip a Z) (u : Fin 2) : ↥Z :=
  h 0 (by omega) u

abbrev LastBand (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (Z : Finset (Fin r)) := Band L m start tip a Z (a+1)

variable {b : Tower F (Cell L m r) ↥Z (LastBand L m start tip a Z)}
    {i j : LastBand L m start tip a Z} {t : b.T}
    {h : Family L m start tip a Z} {c : Tier L m start tip a (a+1)}

theorem read_seats [DecidableEq I] [Fintype I]
    (rep : Tower.Rep (Band L m start tip a Z) low high (a+1) b i j t h)
    (top : h (a+1) le_rfl = two i j) (mid : (i,j) = centerPair Z c) :
    ∃ e : Fin 2 × Fin (2*a+1+1) ≃ Places a,
      b.grid.points a i j t = choose (readBatch c h) (Subtype.val ∘ readSource h) ∘ e := by
  have center (u : Fin 2) :
      b.grid.points a i j t (u,⟨a+1,by omega⟩) =
        high a (two (centerPair Z c).1 (centerPair Z c).2 u) := by
    have rv : (⟨a+1,by omega⟩ : Fin (2*a+1+1)).rev.val = a := by simp only [Fin.val_rev];omega
    simp only [Grid.points,Nat.not_succ_le_self,↓reduceIte,rv,rep.hi a (by omega),top,← mid]
  have eq : b.grid.points a i j t ∘ seats a =
      pins start (readBatch c h) (Subtype.val ∘ readSource h) := by
    funext z
    change b.grid.points a i j t (seat z) = _
    rcases z with (u|⟨l,u⟩)|((u|⟨l,u⟩)|u)
    · rw [seat,center];rfl
    · simp only [seat,Grid.points,show l.val+1 ≤ a from l.isLt,↓reduceIte,rep.lo (l.val+1) (by omega)]
      rfl
    · rw [seat,center];rfl
    · have rv : (⟨2*a+1-l.val,by omega⟩ : Fin (2*a+1+1)).rev.val = l.val := by
        simp only [Fin.val_rev];omega
      have no : ¬ 2*a+1-l.val ≤ a := by omega
      simp only [seat,Grid.points,no,↓reduceIte,rv,rep.hi l.val (by omega)]
      have tag := (h (l.val+1) (by omega) u).2.property.resolve_left l.isLt.ne
      rw [high,tag]
      rfl
    · simp only [seat,Grid.points,Fin.val_zero,Nat.zero_le,↓reduceIte,rep.lo 0 (by omega)]
      rfl
  rw [pins_eq] at eq
  refine ⟨(seats a).symm.trans (turns start (readBatch c h)),?_⟩
  funext z
  have v := congrFun eq ((seats a).symm z)
  rw [Function.comp_apply,Equiv.apply_symm_apply] at v
  exact v

end UMP.HI.Face.Stair.Layout
