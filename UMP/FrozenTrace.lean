import UMP.FrozenInsert
import UMP.FrozenPartial

/-!
# Traces of dummy insertions and partial normalization

Use a fixed ambient type with reserved positions for future pairs.
Each extension is an explicit rectangular HI update. A previously created
tip is protected at a merge if none of its current nonzero edges straddles
that merge. This is a local condition on the matrix before that insertion.
It suffices for the reverse-order condition on the final chart.
-/

namespace UMP.Frozen

variable {V F : Type*} [Field F]

namespace Pivot

theorem run_local {A B : V → V → F} {ps : List (Pivot V)}
    {R C : Set V} (onBlock : ∀ i ∈ R, ∀ j ∈ C, A i j = B i j)
    (piv : ∀ p ∈ ps, p.row ∈ R ∧ p.col ∈ C) (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ C) :
    run A ps x y = run B ps x y := by
  induction ps generalizing A B with
  | nil => exact onBlock x hx y hy
  | cons p ps ih =>
    obtain ⟨hr,hc⟩ := piv p List.mem_cons_self
    apply ih (A := p.eliminate A) (B := p.eliminate B) _
      (fun q hq => piv q (List.mem_cons_of_mem _ hq))
    intro i hi j hj
    simp only [eliminate,onBlock i hi j hj,onBlock i hi p.col hc,
      onBlock p.row hr p.col hc,onBlock p.row hr j hj]

end Pivot

namespace Insertion

variable [DecidableEq V] (p : Insertion V V) (q : Pivot V) (A : V → V → F)

/-- Use the reserved row and column of q for the new dummy. -/
def update (i j : V) : F :=
  p.insert A (if i = q.row then none else some i) (if j = q.col then none else some j)

/-- All contacts of an earlier tip are on its own side of this merge. -/
def Protected (r : Pivot V) : Prop :=
  if r.tipRow then ∀ j, p.inRow r.row ≠ p.inCol j → A r.row j = 0
  else ∀ i, p.inRow i ≠ p.inCol r.col → A i r.col = 0

theorem restore_update (h : p.Valid A) {i j : V} (hi : i ≠ q.row) (hj : j ≠ q.col) :
    q.eliminate (p.update q A) i j = A i j := by
  simp only [Pivot.eliminate,update,ite_eq_right hi,ite_eq_right hj]
  exact p.reverse_entry A h i j

theorem protected_avoids (h : p.Valid A) {r : Pivot V} (g : p.Protected A r)
    (hr : r.row ≠ q.row ∧ r.col ≠ q.col) : r.Avoids (p.update q A) q := by
  cases ht : r.tipRow <;> simp [Pivot.Avoids,Protected,ht,update,hr.1,hr.2] at g ⊢
  · exact (p.protected_col A h g).1
  · exact (p.protected_row A h g).1

theorem protected_diag (h : p.Valid A) {r : Pivot V} (g : p.Protected A r)
    (hr : r.row ≠ q.row ∧ r.col ≠ q.col) :
    p.update q A r.row r.col = A r.row r.col := by
  have hv := p.protected_avoids q A h g hr
  exact hv.diagonal.symm.trans (p.restore_update q A h hr.1 hr.2)

theorem protected_keep (h : p.Valid A) {r s : Pivot V} (g : p.Protected A r)
    (hr : r.row ≠ q.row ∧ r.col ≠ q.col) (hs : s.row ≠ q.row ∧ s.col ≠ q.col)
    (old : r.Avoids A s) : r.Avoids (p.update q A) s := by
  cases ht : r.tipRow <;>
    simp [Pivot.Avoids,Protected,ht,update,hr.1,hr.2,hs.1,hs.2] at old g ⊢
  · exact (p.protected_col A h g).2 s.row |>.trans old
  · exact (p.protected_row A h g).2 s.col |>.trans old

theorem protected_preserve (h : p.Valid A) {ps : List (Pivot V)}
    (fresh : ∀ r ∈ ps, r.row ≠ q.row ∧ r.col ≠ q.col)
    (quiet : ∀ r ∈ ps, p.Protected A r) (old : Pivot.Reverse A ps) :
    Pivot.Reverse (p.update q A) ps := by
  induction ps with
  | nil => trivial
  | cons r ps ih =>
    have fr := fresh r List.mem_cons_self
    have qr := quiet r List.mem_cons_self
    refine ⟨(p.protected_diag q A h qr fr).trans_ne old.1,?_,?_⟩
    · intro s hs
      have hs' := List.mem_cons_of_mem r hs
      exact p.protected_keep q A h (quiet s hs') (fresh s hs') fr (old.2.1 s hs)
    · exact ih (fun s hs => fresh s (List.mem_cons_of_mem _ hs))
        (fun s hs => quiet s (List.mem_cons_of_mem _ hs)) old.2.2

end Insertion

namespace Pivot

variable [DecidableEq V] {R C : Set V} {A B : V → V → F} {ps : List (Pivot V)}

/-- The old rows and columns are R and C. The trace is listed newest-first.
The protection hypotheses refer to earlier tips and to the pre-update matrix. -/
inductive Built (R C : Set V) (A : V → V → F) : (V → V → F) → List (Pivot V) → Prop
  | base : Built R C A A []
  | add {B : V → V → F} {ps : List (Pivot V)} (p : Insertion V V) (q : Pivot V)
      (prior : Built R C A B ps) (valid : p.Valid B) (side : p.tipRow = q.tipRow)
      (row : q.row ∉ R) (col : q.col ∉ C)
      (fresh : ∀ r ∈ ps, r.row ≠ q.row ∧ r.col ≠ q.col)
      (quiet : ∀ r ∈ ps, p.Protected B r) :
      Built R C A (p.update q B) (q :: ps)

theorem Built.reverse (h : Built R C A B ps) : Reverse B ps := by
  induction h with
  | base => trivial
  | @add B ps p q prior valid _ _ _ fresh quiet ih =>
    refine ⟨?_,fun r hr => p.protected_avoids q B valid (quiet r hr) (fresh r hr),
      p.protected_preserve q B valid fresh quiet ih⟩
    simpa [Insertion.update] using p.diagonal B valid

theorem Built.restore (h : Built R C A B ps) (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ C) :
    run B ps x y = A x y := by
  induction h with
  | base => rfl
  | @add B ps p q prior valid _ hr hc fresh _ ih =>
    have he : ∀ i ∈ {v : V | v ≠ q.row}, ∀ j ∈ {v : V | v ≠ q.col},
        q.eliminate (p.update q B) i j = B i j :=
      fun _ hi _ hj => p.restore_update q B valid hi hj
    have hx' : x ≠ q.row := fun h => hr (h ▸ hx)
    have hy' : y ≠ q.col := fun h => hc (h ▸ hy)
    exact (run_local he fresh x hx' y hy').trans ih

theorem Built.normalize (h : Built R C A B ps) (del : Pivot V → Bool) :
    Reverse (run B (ps.filter del)) (ps.filter (fun p => !del p)) ∧
      ∀ x ∈ R, ∀ y ∈ C, run (run B (ps.filter del)) (ps.filter (fun p => !del p)) x y =
        A x y := by
  refine ⟨h.reverse.remaining del,fun x hx y hy => ?_⟩
  rw [h.reverse.split_run,h.restore x hx y hy]

theorem Built.normalized_det {n : ℕ} (h : Built R C A B ps) (del : Pivot V → Bool)
    (u v : Fin n → V) (hu : ∀ i, u i ∈ R) (hv : ∀ i, v i ∈ C) :
    (block (run B (ps.filter del)) (ps.filter (fun p => !del p)) u v).det =
      factors B (ps.filter (fun p => !del p)) *
        (Matrix.of fun i j => A (u i) (v j)).det := by
  rw [(h.reverse.remaining del).det_block,h.reverse.remaining_factors,h.reverse.split_run]
  congr 2
  ext i j
  exact h.restore (u i) (hu i) (v j) (hv j)

end Pivot
end UMP.Frozen
