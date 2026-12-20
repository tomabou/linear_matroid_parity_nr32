import UMP.HITrialRun

/-! # Partial HI solver without an enumeration fallback

The path includes the numerical length-one and length-three prefix.
The counters refer only to HI calls and wave validation after that prefix.
They are pair probes, validation cells and scalar work, not a RAM bound.
-/

namespace UMP.HI.Trial
open Dictionary Config Cover Layers Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r j f : ℕ} {s u : UMP.Selection n}
    {A : PairMatrix F r n}

structure Report (n : ℕ) where
  answer : Option (UMP.Selection n)
  path : List (UMP.Selection n)
  last : UMP.Selection n
  runs : ℕ
  pairs : ℕ
  cells : ℕ
  work : ℕ
  layer : ℕ

def run (A : PairMatrix F r n) : Report n :=
  let h := Stored.fast A
  let z := loop A (r/2+1) h.2
  ⟨if z.fallback = none then some z.answer else none,
    h.1 ++ z.path,z.answer,z.runs,z.pairs,z.cells,z.gaussian,max 2 (z.recovery.getD 2)⟩

def solve (A : PairMatrix F r n) := (run A).answer

theorem full (A : PairMatrix F r n) :
    Spec A (Stored.fast A).2 (r/2+1) (loop A (r/2+1) (Stored.fast A).2) :=
  loop_spec (Adaptive.initial A).1 (by omega)

theorem route (h : solve A = some s) :
    Route A ∅ (run A).path s := by
  have z := full A
  unfold solve run at h
  dsimp only at h
  split at h
  · next good =>
    cases Option.some.inj h
    have tail := z.prefixRun.join (Adaptive.finish (z.success good))
    simp only [List.append_nil] at tail
    exact (Adaptive.initial A).2 tail
  · contradiction

theorem optimal (h : solve A = some s) : Optimal A s := (route h).optimal

theorem failure (h : solve A = none) : Bulk.dry A (run A).last (r/2) := by
  apply (full A).failure
  intro e
  simp [solve,run,e] at h

theorem visited (A : PairMatrix F r n) :
    (run A).last ∈ (Stored.fast A).2 :: (run A).path := by
  rcases List.mem_cons.mp (full A).visited with e|m
  · exact List.mem_cons.mpr (.inl e)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ m)

theorem blocked (h : solve A = none) :
    ∃ u ∈ (Stored.fast A).2 :: (run A).path, Bulk.dry A u (r/2) :=
  ⟨_,visited A,failure h⟩

theorem measured (A : PairMatrix F r n) :
    let z := run A
    z.runs ≤ r/2+1 ∧ z.runs ≤ z.last.card - (Stored.fast A).2.card + 1 ∧
    z.pairs ≤ z.runs * (3*(2*n)*r) ∧
    z.cells ≤ z.runs * (3*(2*n)*r+n+1) ∧ z.work ≤ z.cells * gaussianLimit r n := by
  have h := full A
  refine ⟨h.calls,?_,h.paid.pairs,h.paid.cells.trans
    (Nat.mul_le_mul_right _ h.paid.contacts),h.paid.work⟩
  let z := loop A (r/2+1) (Stored.fast A).2
  have count : z.answer.card = (Stored.fast A).2.card + z.path.length := h.prefixRun.count
  change z.runs ≤ z.answer.card - _ + 1
  rw [count,Nat.add_sub_cancel_left]
  exact h.productive

theorem pair_bound (A : PairMatrix F r n) :
    (run A).pairs ≤ (r/2+1)*3*(2*n)*r := by
  obtain ⟨calls,_,cost,_⟩ := measured A
  exact cost.trans ((Nat.mul_le_mul_right _ calls).trans_eq (by ring))

end UMP.HI.Trial
