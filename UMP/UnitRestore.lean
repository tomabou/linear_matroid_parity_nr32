import UMP.UnitRestoreExchange
import UMP.CostLongBound

/-! # Restoration after an exchange of arbitrary size

The small numerical access counts in the reference proof now upper
bound actual scalar loops after multiplication by explicit constants.
No assumption of success is needed for the equality of outputs.
-/
namespace UMP.UnitRestore
open Panels.Exec.Buffering Panels.Exec Dictionary Root.UnitStep.Stack Augment
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] {q k r n : ℕ}
    {A : PairMatrix F r n} {s t : Selection n} {Z W : Finset (Fin r)} {B δ : ℝ}
    (R : Rect.Seed F q k) (hq : 2 ≤ q)
    (xs : List I) (ys : List J) (ix : I → ℕ) (iy : J → ℕ)

omit [DecidableEq F] [DecidableEq I] in
private theorem ticket_eq (u : Buffer.Ticket I J F) :
    (ticket R hq xs ys u).grid = (u.eager xs ys R hq).value := by
  by_cases ha : 0 < xs.length
  · by_cases hb : 0 < u.width
    · exact (ticket_spec R hq xs ys u ha hb).1
    · simp [ticket,Buffer.Ticket.eager,ha,hb]
  · simp [ticket,Buffer.Ticket.eager,ha]

omit [DecidableEq F] [DecidableEq I] in
private theorem flush_eq (M : Matrix I J F) (us : List (Term I J F)) :
    (flush R hq xs ys ix iy M us).1 = (directFlush R hq xs ys ix iy M us).1 := by
  simp only [flush,directFlush,ticket_eq]
  split <;> rfl

private theorem chunk_eq (fresh : List J) (rs : List I) (M : Matrix I J F) :
    (chunk R hq xs ys ix iy fresh rs M).1 = (directChunk R hq xs ys ix iy fresh rs M).1 := by
  simp only [chunk,directChunk,(prepare_spec _ _ _ _ _ _ _ _).1]
  cases (directPrepare xs ys ix iy fresh M rs []).1 <;> simp [flush_eq]

private theorem panels_eq (b : ℕ) (fresh : List J) (f : ℕ) (rs : List I) (M : Matrix I J F) :
    (panels R hq xs ys ix iy b fresh f rs M).1 =
      (directPanels R hq xs ys ix iy b fresh f rs M).1 := by
  induction f generalizing rs M with
  | zero => rfl
  | succ f ih =>
    simp only [panels,directPanels,chunk_eq]
    cases (directChunk R hq xs ys ix iy fresh (rs.take b) M).1 <;> simp [ih]

private theorem indexed_eq (xs : List (Index s Z)) (ys : List (Fin n × Bool)) (b : ℕ)
    (fresh : List (Fin n × Bool)) (f : ℕ) (rs : List (Index s Z))
    (M : Dictionary.Three.Data s Z F) :
    (indexed R hq xs ys b fresh f rs M).1 =
      (indexedPanels R hq xs ys b fresh f rs M).1.1 := by
  simp only [indexed,indexedPanels,panels_eq]
  cases (directPanels R hq xs ys (makeIndex rowKey xs).1 (makeIndex colKey ys).1
    b fresh f rs M).1 <;> rfl

theorem exchange_eq (t : Selection n) (W : Finset (Fin r)) (T : Stored.Packed F s Z) :
    (exchange R hq t W T).1 = (Stored.packedExchange R hq t W T).1.1 := by
  simp only [exchange,Stored.packedExchange,indexed_eq]

theorem exchange_le (rate : Rate R hq B δ) (pos : 0 < B) (ad : Admissible A)
    (h : Completed A s Z) (g : Completed A t W) (T : Stored.Packed F s Z) :
    ((exchange R hq t W T).2:ℝ) ≤
      6 * HI.Carry.perPanel n r B δ * ((batches s t Z W:ℝ)+1) := by
  have cost := (exchange_spec R hq ad h t W T).2
  have pack := Stored.packedExchange_tight R hq ad h g T
  obtain ⟨reads,products⟩ := Stored.tiledExchange_charge R hq rate pos ad h t W T
  rw [Stored.packedExchange_eq] at cost
  have a := (Nat.cast_le (α := ℝ)).mpr cost
  have b := (Nat.cast_le (α := ℝ)).mpr pack
  have c := (Nat.cast_le (α := ℝ)).mpr reads
  unfold HI.Carry.perPanel
  unfold batches at a ⊢
  push_cast at a b c products ⊢
  let j := (((rows s t Z W).length+r.sqrt)/(r.sqrt+1):ℕ)
  have h1 : 0 ≤ (n:ℝ)*r := by positivity
  have h2 : 0 ≤ (j:ℝ)*n*r := by positivity
  have h3 : 0 ≤ B*(4*(r:ℝ))^δ*n*r := by positivity
  have h4 : 0 ≤ (j:ℝ)*B*(4*(r:ℝ))^δ*n*r := by positivity
  unfold j at h2 h4
  linarith only [a,b,c,products,h1,h2,h3,h4]

end UMP.UnitRestore
