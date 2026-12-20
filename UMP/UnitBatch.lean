import UMP.UnitBatchRun
import UMP.DictionaryThree

/-!
# One-pass greedy start returning the entire fundamental table

The last partial queue is flushed even if empty. The returned table is
already packed for the length-three phase. No reconstruction from the
chosen labels, independence decision or reference sweep runs in finish.
-/
namespace UMP.UnitBatch
open UnitPhase UnitPhase.Buffered Dictionary Augment Virtual Finset
variable {F : Type} [Field F] {q k r n b : ℕ} [DecidableEq F]

structure Output (F : Type) (r n : ℕ) where
  chosen : Selection n
  active : Finset (Fin r)
  table : Stored.Packed F chosen active
  reads : ℕ
  probes : ℕ
  flushes : ℕ
  products : ℕ

variable (p : Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

def finish (A : PairMatrix F r n) : Output F r n :=
  let x := pass p R hq (List.finRange n) (Book.empty r n) (initialBuffer A)
  let T := Buffer.flush p R hq x.buf
  ⟨x.book.chosen,x.book.active,emit x.book (view T),x.reads,x.probes,T.flushes,T.cost⟩

def Result (A : PairMatrix F r n) (z : Output F r n) : Prop :=
  Greedy A ∅ (List.finRange n) z.chosen ∧ Three.Blocked A z.chosen ∧
    ∃ h : Completed A z.chosen z.active, Stored.unpack z.table = fundamental h

theorem finish_full (A : PairMatrix F r n) (hb : 0 < b) {W : ℝ}
    (hw : Buffer.Budget p R hq W) (hw0 : 0 ≤ W) :
    let z := finish p R hq A
    Result A z ∧
    z.reads = 2*r*n + 2*(n*2)*z.chosen.card ∧
    z.probes ≤ 4*b*r*(n*2) ∧
    z.flushes = 2*z.chosen.card / b + 1 ∧
    (z.products : ℝ) ≤ ((r:ℝ)/b + 1) * W := by
  let x := pass p R hq (List.finRange n) (Book.empty r n) (initialBuffer A)
  have start : Correct A (view (initialBuffer A)) (Book.empty r n) := by
    rw [view_initial]
    exact Correct.start A
  obtain ⟨he,hg,hv,hc,hr,hp⟩ := pass_spec p R hq
    (Buffer.init_valid (A.submatrix id (addr n).symm) hb W) hw start rfl
    (List.finRange n) (List.nodup_finRange n) (by simp)
  change Greedy A ∅ (List.finRange n) x.book.chosen at he
  change Correct A (view x.buf) x.book at hg
  change Buffer.Valid x.buf b (2*x.book.history.length) W at hv
  change x.book.history.length = x.book.chosen.card at hc
  change x.reads + 2*(n*2)*0 = 2*r*(List.finRange n).length + 2*(n*2)*x.book.history.length at hr
  rw [List.length_finRange,mul_zero,add_zero,hc] at hr
  rw [hc] at hv
  have hl := hg.basis.independent.bound
  obtain ⟨hm,ht⟩ := hv.final_cost p R hq hw hw0
  refine ⟨⟨he,?_,?_⟩,hr,?_,?_,ht.trans (mul_le_mul_of_nonneg_right (add_le_add_left
    (div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)) _) hw0)⟩
  · change Three.Blocked A x.book.chosen
    obtain ⟨_,history⟩ := he.prefix (independent_empty A)
    exact fun i hi => (history.rejected i (List.mem_finRange i)).resolve_left hi
  · have hview : view (Buffer.flush p R hq x.buf) = view x.buf := by
      ext u j
      rw [view_apply, hm, view_apply]
    rw [← hview] at hg
    exact ⟨hg.basis,hg.emit_eq⟩
  · apply hp.trans
    change 2*b*x.reads ≤ _
    rw [hr]
    nlinarith only [Nat.mul_le_mul_left (2*b*(n*2)) hl]
  · change x.buf.flushes + 1 = 2*x.book.chosen.card / b + 1
    rw [← hv.count, Nat.add_comm (x.buf.flushes * b), Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hv.short,
      zero_add]

omit [DecidableEq F] in
/-- For every seed the actual per-flush work depends only on
the dimensions. No finiteness or bound on field elements is used. -/
theorem budget_exists : ∃ W : ℝ, Buffer.Budget p R hq W ∧ 0 ≤ W := by
  let t := Nat.clog (q^2) p.s
  let price := Rect.recurrence q k t + 48 * ((q^2)^t)^2 + 128*p.s^2
  refine ⟨(∑ _ : Fin (p.x*p.y*p.z), price : ℕ),?_,Nat.cast_nonneg _⟩
  intro l _
  simp only [Buffer.materialize, Plan.product, Rect.vec_get, Plan.piece,
    (Rect.run_spec R hq p.narrow _ _).2,price,t,le_refl]

theorem finish_spec (A : PairMatrix F r n) (hb : 0 < b) :
    Result A (finish p R hq A) := by
  obtain ⟨W,hw,h0⟩ := budget_exists p R hq
  exact (finish_full p R hq A hb hw h0).1

end UMP.UnitBatch
