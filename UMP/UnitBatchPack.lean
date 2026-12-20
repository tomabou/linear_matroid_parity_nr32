import UMP.UnitBatchBook
import UMP.StoredFast

/-!
# Read a packed basis directly from the final physical rows

Every pair is located once at output. Looking up even the rejected labels
in the recorded list costs at most n times the number accepted. No scalar
pivot or inversion is needed after the last flush.
-/
namespace UMP.UnitBatch
open Augment Dictionary UnitPhase Finset
variable {F : Type} [Field F] {r n : ℕ} {A M : PairMatrix F r n} {a : Book r n}

def emit (a : Book r n) (M : PairMatrix F r n) : Stored.Packed F a.chosen a.active :=
  ⟨Vector.ofFn fun i =>
    match a.slot i false, a.slot i true with
    | some x, some y => some (Stored.line (M x), Stored.line (M y))
    | _, _ => none,
   Vector.ofFn fun z => if a.live[z.val] then some (Stored.line (M z)) else none⟩

theorem Correct.emit_eq (h : Correct A M a) :
    Stored.unpack (emit a M) = fundamental h.basis := by
  ext j c
  obtain ⟨j',b'⟩ := c
  rcases j with ⟨⟨i,hi⟩,b⟩|⟨z,hz⟩
  · obtain ⟨x,sx,ox,kx⟩ := h.held _ hi false
    obtain ⟨y,sy,oy,ky⟩ := h.held _ hi true
    cases b
    · rw [← kx.pair h.basis hi ox]
      cases b' <;> simp [emit,Stored.unpack,Stored.line,sx,sy]
    · rw [← ky.pair h.basis hi oy]
      cases b' <;> simp [emit,Stored.unpack,Stored.line,sx,sy]
  · rw [← (h.singles z hz).single h.basis ⟨z,hz⟩]
    cases b' <;> simp [emit,Stored.unpack,Stored.line,(Book.mem a z).mp hz]

/-- A numerical pivot succeeds exactly for a feasible insertion,
regardless of the physical row order. -/
theorem Correct.can_add [DecidableEq F] (h : Correct A M a)
    {i : Fin n} (fresh : i ∉ a.chosen) :
    match seek a (fun z => M z (i,false)) (fun z => M z (i,true)) with
    | none => ¬ Independent A (insert i a.chosen)
    | some (x,y) => Independent A (insert i a.chosen) ∧
        Correct A (mix M i x y) (a.next i x y) := by
  have q := seek_spec h fresh
  split <;> rename_i e <;> rw [e] at q
  · exact q
  · have h' := h.step fresh q.1 q.2.1 q.2.2
    refine ⟨?_,h'⟩
    rw [← Book.chosen_next]
    exact h'.basis.independent

end UMP.UnitBatch
