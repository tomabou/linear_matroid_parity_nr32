import UMP.HIPivotContact
import UMP.DictionaryTrace

/-!
# Full elimination without a hypothesis about earlier tips

A Step 2 operation checks that its two new positions have no contacts.
Every old nonempty row or column stays nonempty, by the actual reversal
formula. Consequently a later operation cannot reuse any occupied name.
The matrix before an operation is recovered on the whole older support.
No nesting or avoidance condition is needed for full elimination.
-/

namespace UMP.HI.Reverse
open Frozen

variable {V F : Type} [Field F] {A B : V → V → F}
  {d : Step2 V} {base : V → Bool} {x y : V} {old : Set V}
  {ps : List (Pivot V)} {n : ℕ}

def Live (A : V → V → F) (x : V) := ∃ y, Adj A x y

theorem live_old (h : d.Valid base A) (hx : Live A x) : d.old x := by
  obtain ⟨_,e⟩ := hx
  exact h.old_of_adj e

variable [DecidableEq V]

theorem diagonal (h : d.Valid base A) : d.after A d.pivot.row d.pivot.col ≠ 0 := by
  simpa [Step2.after,Insertion.update] using d.copy.diagonal A h.ins

theorem endpoints (h : d.Valid base A) (hn : A x y ≠ 0) :
    Live (d.after A) x ∧ Live (d.after A) y := by
  have hr := d.copy.restore_update d.pivot A h.ins (h.old_of_adj (.inl hn)).row
    (h.old_of_adj (.inr hn)).col
  change d.pivot.eliminate (d.after A) x y = A x y at hr
  by_cases he : d.after A x y = 0
  · rw [Pivot.eliminate,he] at hr
    refine ⟨⟨d.pivot.col,.inl ?_⟩,⟨d.pivot.row,.inr ?_⟩⟩ <;>
      intro hz <;> apply hn <;> rw [← hr] <;> simp [hz]
  exact ⟨⟨y,.inl he⟩,⟨x,.inr he⟩⟩

theorem live_next (h : d.Valid base A) (hx : Live A x) : Live (d.after A) x := by
  obtain ⟨y,e|e⟩ := hx
  · exact (endpoints h e).1
  · exact (endpoints h e).2

/-- All that is required from a fresh extension is a valid arithmetic
step and a reservation outside the original names, including zero rows. -/
inductive Chain (old : Set V) (A : V → V → F) : (V → V → F) → List (Pivot V) → Prop
  | start : Chain old A A []
  | add {B : V → V → F} {ps : List (Pivot V)} {base : V → Bool} (d : Step2 V)
      (prior : Chain old A B ps) (valid : d.Valid base B)
      (reserve : ∀ x ∈ old, d.old x) : Chain old A (d.after B) (d.pivot :: ps)

theorem Chain.live (h : Chain old A B ps) :
    ∀ p ∈ ps, Live B p.row ∧ Live B p.col := by
  induction h with
  | start => simp
  | add d _ v _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨⟨_,.inl (diagonal v)⟩,⟨_,.inr (diagonal v)⟩⟩
    · exact ⟨live_next v (ih _ hp).1,live_next v (ih _ hp).2⟩

theorem Chain.fresh (h : Chain old A B ps) (v : d.Valid base B) :
    ∀ p ∈ ps, d.old p.row ∧ d.old p.col := by
  intro p hp
  exact ⟨live_old v (h.live p hp).1,live_old v (h.live p hp).2⟩

theorem Chain.restore (h : Chain old A B ps) (hx : x ∈ old) (hy : y ∈ old) :
    Pivot.run B ps x y = A x y := by
  induction h with
  | start => rfl
  | @add B ps base d prior v reserve ih =>
    have he : ∀ i ∈ {z : V | d.old z}, ∀ j ∈ {z : V | d.old z},
        d.pivot.eliminate (d.after B) i j = B i j :=
      fun _ hi _ hj => d.copy.restore_update _ B v.ins hi.row hj.col
    exact (Pivot.run_local he (prior.fresh v) x (reserve x hx) y (reserve y hy)).trans ih

omit [Field F] [DecidableEq V] in
private theorem pad_old (f : Pivot V → V) {u : Fin n → V}
    (hu : ∀ i, d.old (u i)) (hp : ∀ p ∈ ps, d.old (f p)) :
    ∀ i, d.old (Pivot.pad f u ps i) := by
  induction ps with
  | nil => exact hu
  | cons p ps ih =>
    intro i
    cases i using Fin.cases with
    | zero => exact hp p List.mem_cons_self
    | succ j => exact ih (fun _ h => hp _ (List.mem_cons_of_mem p h)) j

/-- A single nonzero factor works for all old minors, including singular
and empty minors. Later updates may change earlier pivot entries. -/
theorem Chain.ratio (h : Chain old A B ps) :
    ∃ α : F, α ≠ 0 ∧ ∀ {n : ℕ} (u v : Fin n → V),
      (∀ i, u i ∈ old) → (∀ j, v j ∈ old) →
      (Pivot.block B ps u v).det = α * (Matrix.of fun i j => A (u i) (v j)).det := by
  induction h with
  | start => exact ⟨1,one_ne_zero,fun _ _ _ _ => (one_mul _).symm⟩
  | @add B ps base d prior valid reserve ih =>
    obtain ⟨α,hα,ratio⟩ := ih
    refine ⟨d.after B d.pivot.row d.pivot.col * α,mul_ne_zero (diagonal valid) hα,?_⟩
    intro n u v hu hv
    rw [Pivot.det_cons (diagonal valid),mul_assoc,← ratio u v hu hv]
    have eq : Pivot.block (d.pivot.eliminate (d.after B)) ps u v = Pivot.block B ps u v := by
      ext i j
      have hi := pad_old (d := d) Pivot.row (u := u) (fun x => reserve _ (hu x))
        (ps := ps) (fun _ hp => (prior.fresh valid _ hp).1) i
      have hj := pad_old (d := d) Pivot.col (u := v) (fun x => reserve _ (hv x))
        (ps := ps) (fun _ hp => (prior.fresh valid _ hp).2) j
      exact d.copy.restore_update _ B valid.ins hi.row hj.col
    rw [eq]

end UMP.HI.Reverse
