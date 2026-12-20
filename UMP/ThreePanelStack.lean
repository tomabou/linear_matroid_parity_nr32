import UMP.RootStackBound
import UMP.Problem

/-!
# A single two-panel sweep for all length-three exchanges

The common middle index set consists of the unused labels. The bottom
rectangle has one row per live singleton initially. The top rectangle has
one target per endpoint of an old pair. Only the two targets of one and
the same pair may be queried together.
-/
namespace UMP.Dictionary.Three.Batch
open Root.UnitStep.Stack Finset

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
    (s : Selection n) (Z : Finset (Fin r))

abbrev New := ↥(univ \ s)
abbrev Old := ↥s × Bool
abbrev Trail := Path (New s) (Path (↥Z) Unit)
abbrev Hit := Path (Old s) (Trail s Z)
abbrev Bank (F : Type) :=
  Panel (Old s) (New s) F (Panel (New s) (↥Z) F (↥Z → Bool))
abbrev State := Registry (New s) (Registry (↥Z) Unit)

def unused := (univ \ s).attach.sort (· ≤ ·)
def roots := Z.attach.sort (· ≤ ·)
def centers : List (Old s × Old s) :=
  (s.attach.sort (· ≤ ·)).map fun i => ((i,false),(i,true))

theorem centers_mem {u v : Old s} :
    (u,v) ∈ centers s ↔ ∃ i : ↥s, u = (i,false) ∧ v = (i,true) := by
  simp [centers,eq_comm]

def machine (F : Type) [Field F] [DecidableEq F] :
    Device (Old s) (State s Z) (Trail s Z) (Bank s Z F) :=
  (origin.rise (F := F) (roots Z)).rise (unused s)

def legal (m : Bank s Z F) :=
  Chain m.1 (Chain m.2.1 (Base m.2.2))

def run (m : Bank s Z F) :=
  phase (machine s Z F) (centers s) m

def budget :=
  2*Z.card + 2*(n-s.card)*(5*Z.card+1) + 2*(2*s.card)*(5*(n-s.card)+1)

theorem run_spec (m : Bank s Z F) :
    let z := run s Z m
    Steps (machine s Z F) (legal s Z) m z.pivots z.table ∧
      (¬ ∃ p, Candidate (legal s Z z.table) (centers s) p) ∧
      z.visits ≤ budget s Z := by
  have c₀ : ∀ x, x ∈ roots Z := by intro; simp [roots]
  have c₁ : ∀ x, x ∈ unused s := by intro; simp [unused]
  have o := origin_model F (↥Z)
  have b := o.rise (New s) (roots Z) c₀
  have t := b.rise (Old s) (unused s) c₁
  obtain ⟨_,run,_,neg,_⟩ := t.phase (centers s) m
  have a := (origin_meter (X := ↥Z)).rise o (New s) (roots Z) c₀
  have cost := (a.rise b (Old s) (unused s) c₁).phase t (centers s) m
  refine ⟨run,neg,le_trans cost ?_⟩
  simp only [Old,New,roots,unused,length_sort,card_attach,Fintype.card_coe,
    Fintype.card_prod,Fintype.card_bool,card_sdiff_of_subset (subset_univ s),
    card_univ,Fintype.card_fin,budget]
  exact le_of_eq (by ring)

theorem budget_bound (rank : 2*s.card + Z.card = r) :
    budget s Z ≤ 2*r + 4*n + 20*n*r := by
  have le₀ : Z.card ≤ r := by omega
  have le₂ : 2*s.card ≤ r := by omega
  unfold budget
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show n-s.card ≤ n by omega))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 le₀) 1)
  have lim := Nat.mul_le_mul (Nat.mul_le_mul_left 2 le₂)
    (Nat.mul_le_mul_left 5 (show n-s.card ≤ n by omega))
  rw [Nat.mul_add (2*(2*s.card)),Nat.mul_one]
  rw [Nat.mul_add (2*n),Nat.mul_one] at lo
  rw [show 2*n*(5*r)=10*n*r by ring] at lo
  rw [show 2*r*(5*n)=10*n*r by ring] at lim
  rw [show 20*n*r = 10*n*r + 10*n*r by ring]
  omega

end UMP.Dictionary.Three.Batch
