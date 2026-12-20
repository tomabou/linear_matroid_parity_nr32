import UMP.DictionaryFrozen
import UMP.FrozenSchur

/-!
# The frozen realization follows from a sequence of local insertions

The ambient type V contains old names and space for all inserted pairs.
Only a subset of these pairs survives normalization. The map E names the
old columns, singletons and survivors in the ambient chart.
-/

namespace UMP.Dictionary

open Augment Frozen

noncomputable section

variable {F V : Type} [Field F] {n r a : ℕ} {A : PairMatrix F r n}
  {s : UMP.Selection n} {Z : Finset (Fin r)}
  {B : V → V → F} {ps : List (Pivot V)} {side : Fin a → Bool}
  {h : Completed A s Z} {E : Vertex n r a → V}

/-- Names of the surviving dummy rows and columns under an arbitrary enumeration. -/
structure Named (E : Vertex n r a → V) (side : Fin a → Bool) (ps : List (Pivot V))
    (e : Fin a ≃ Fin ps.length) : Prop where
  row : ∀ i, E (extra (i,side i)) = (ps.get (e i)).row
  col : ∀ i, E (extra (i,!(side i))) = (ps.get (e i)).col

def restrict (E : Vertex n r a → V) (B : V → V → F) (x y : Vertex n r a) : F :=
  B (E x) (E y)

omit [Field F] in
theorem Named.core_eq {e : Fin a ≃ Fin ps.length} (hn : Named E side ps e) :
    core side (restrict E B) = Pivot.mandatory B ps e := by
  ext i j
  simp [core,restrict,Pivot.mandatory,hn.row,hn.col]

theorem Named.realizes {e : Fin a ≃ Fin ps.length} (hn : Named E side ps e)
    (hr : Pivot.Reverse B ps)
    (run : ∀ (i : Index s Z) (p : Fin n × Bool), p.1 ∉ s →
      Pivot.run B ps (E (old i)) (E (.inl p)) = fundamental h i p) :
    Realizes h side (restrict E B) := by
  constructor
  · rw [hn.core_eq,hr.mandatory_det]
    exact isUnit_iff_ne_zero.mpr hr.nonzero
  · intro i p hp
    rw [← run i p hp,correction,hn.core_eq]
    simp only [restrict,hn.row,hn.col]
    exact hr.schur e _ _

variable [DecidableEq V] {R C : Set V} {M : V → V → F}

/-- A trace starting at a fundamental chart realizes the same chart after
any partial deletion. The inverse and the determinant of the surviving block
are conclusions of this theorem, including the case of no survivors. -/
theorem from_trace (build : Pivot.Built R C M B ps) (del : Pivot V → Bool)
    (e : Fin a ≃ Fin (ps.filter (fun p => !del p)).length)
    (hn : Named E side (ps.filter (fun p => !del p)) e)
    (rows : ∀ i : Index s Z, E (old i) ∈ R)
    (cols : ∀ p : Fin n × Bool, p.1 ∉ s → E (.inl p) ∈ C)
    (start : ∀ (i : Index s Z) (p : Fin n × Bool), p.1 ∉ s →
      M (E (old i)) (E (.inl p)) = fundamental h i p) :
    Realizes h side (restrict E (Pivot.run B (ps.filter del))) := by
  obtain ⟨rev,eq⟩ := build.normalize del
  apply hn.realizes rev
  intro i p hp
  rw [eq _ (rows i) _ (cols p hp),start i p hp]

end
end UMP.Dictionary
