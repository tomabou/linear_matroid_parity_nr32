import UMP.HIShellLinkMarks

/-! # A reusable interior and complementary shell chart -/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

structure Decomposes (M : Matrix I I F) (R C X : Finset I) (σ : Equiv.Perm I) (p : I) :
    Prop where
  represents : Fold.Represents (terminal (inside M R σ) p X) (probe (inside M R σ) p X)
  contracted : M.det = (collapse M R C X σ p).det
  unmarked : M.det = query M C (outside M R C σ) p (terminal (inside M R σ) p X)
  marked : ∀ Z, (mark M R C Z).det =
    query (mark M R C Z) C (outside M R C σ) p (terminal (inside M R σ) p X)
  recover : M.det ≠ 0 → ∃ i ∈ X, ∃ j ∉ C, M i j ≠ 0 ∧
    Restore.slotCofactor (inside M R σ).transpose p i ≠ 0 ∧
    Restore.slotCofactor (outside M R C σ) p j ≠ 0

theorem decompose (h : Exits M R C X) (sub : X ⊆ R) {q : I}
    (a : Through R C X σ q) : Decomposes M R C X σ (σ q) := by
  have c := collapse_det h sub a
  have test := c.trans (query_apply M R C X σ (σ q)).symm
  exact ⟨represents _ _ _,c,test,marked_probe h sub a,
    fun nz => query_witness (test ▸ nz)⟩

variable {V : Type} [DecidableEq V] {H : Finset V}
    {u v : I → V} {good : V → Prop} [DecidablePred good]

theorem chart (h : Exits M (slots H u) (slots H v) (offered H u good))
    (ne : ∀ j, M (σ j) j ≠ 0) :
    ∃ q, Through (slots H u) (slots H v) (offered H u good) σ q ∧
      Decomposes M (slots H u) (slots H v) (offered H u good) σ (σ q) := by
  obtain ⟨q,hq⟩ := h _ ne
  exact ⟨q,hq,decompose h (filter_subset _ _) hq⟩

end UMP.Shell.Contact
