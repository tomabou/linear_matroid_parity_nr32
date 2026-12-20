import UMP.ShellArea
import UMP.ShellFold
import UMP.ShellBeta
import UMP.ShellOccupiedUpdate

/-!
# Folded shell emissions

The final theorem relates a test on the normalized path family to testing
real signed terminal expansions. The decomposition of each nonzero
cofactor into such an expansion is explicit in the premise. In particular,
it is not enough to supply a locally nonzero matching term in place of
the *sum* giving the actual cofactor.
-/
namespace UMP.Shell

variable {F V E ι : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {x : ι → V} {p f D : ℕ}

/-- Evaluation of a list of signed coordinate contributions. -/
def evaluate (x : ι → V) (l : List (F × ι)) : V :=
  (l.map (fun u => u.1 • x u.2)).sum

theorem sparse_evaluate {l : List (F × ι)} (h : l.length ≤ 2) :
    TwoSparse F x (evaluate x l) := by
  cases l with
  | nil =>
    rw [evaluate,List.map_nil,List.sum_nil]
    exact .zero
  | cons a l =>
    cases l with
    | nil =>
      simp only [evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact .one _ _
    | cons b l =>
      have hl : l = [] := by
        simp only [List.length_cons] at h
        exact List.length_eq_zero_iff.mp (by omega)
      rw [hl]
      simp only [evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      by_cases ha : a.1 = 0
      · rw [ha,zero_smul,zero_add]
        exact .one _ _
      by_cases hb : b.1 = 0
      · rw [hb,zero_smul,add_zero]
        exact .one _ _
      exact .two _ _ _ _ ha hb

/-- Data needed from the one-crossing cofactor expansion. The first case
is an empty selection with its own tip. The other is the representation
with one contracted position per child, each local gate carrying its signed
contributions in the actual cofactor expansion. -/
def Expansion (x : ι → V) (D p f : ℕ) (v : V) : Prop :=
  (p = f ∧ ∃ i, ∃ c : F, v = c • x i) ∨
  ∃ s : List (Fold.Gate D (F × ι)), Fold.Matched [p] [f] s ∧
    (∀ g ∈ s, g.Local) ∧ v = evaluate x (s.flatMap (Fold.Gate.terminals f))

theorem Expansion.sparse {v : V} (e : Expansion (F := F) x D p f v) :
    TwoSparse F x v := by
  rcases e with ⟨_,i,c,rfl⟩ | ⟨s,hm,hl,rfl⟩
  · exact .one i c
  · exact sparse_evaluate (Fold.terminal_bound hm hl)

variable [DecidableEq ι]

/-- Combined §§3.2–3.4 and 5.3 test, valid after any fixed commitment. -/
theorem published_iff_real {l : List ι} {w : Finset E → V} {P : Finset E}
    (cover : ∀ i, i ∈ l)
    (expansions : ∀ Q, P ⊆ Q → p + Q.card = f → w Q ≠ 0 →
      Expansion (F := F) x D p f (w Q)) (z : V →ₗ[F] F) :
    (∃ v ∈ published x (W F w p f P) l, z v ≠ 0) ↔
      ∃ Q, P ⊆ Q ∧ p + Q.card = f ∧ z (w Q) ≠ 0 := by
  apply test_published cover _ z
  intro Q hQ hf
  by_cases h : w Q = 0
  · rw [h]
    exact .zero
  · exact (expansions Q hQ hf h).sparse

end UMP.Shell
