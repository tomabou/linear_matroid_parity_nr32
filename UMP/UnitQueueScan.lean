import UMP.UnitQueueTrace

/-! # Accounting for both comparison loops and the retained page -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


open HI HI.Meter
variable (a : Axis V m) [DecidableEq V] [Field F] [DecidableEq F]
    (p : Input V) (k h i j : ℕ)

theorem tick_log (s : Live V F m) (q : Pending V m) (h : Covered a s.data q) :
    ∃ b, Ledger a s.data (tick a s q).1.state.data (tick a s q).2 b := by
  obtain ⟨xs,b,ok,le⟩ := h
  cases eq : q.pivot with
  | none =>
    simp only [tick,eq,Result.state]
    exact ⟨_,.send ok (by omega)⟩
  | some t =>
    cases t
    simp only [tick,eq,Result.state]
    exact ⟨_,.send ok (by omega)⟩

theorem lower_log : Logged a (lowerCell (F:=F) a p k i j) := by
  intro s ok
  rw [lowerCell]
  cases (Queues.tape s.data.queue).read k i with
  | none => exact ⟨_,.stay _ _⟩
  | some x =>
    cases p.targets[j]? with
    | none => exact ⟨_,.stay _ _⟩
    | some y =>
      simp only
      split
      · exact tick_log _ _ _ (grow_covered _ _ _ ok _ _ _ _ _)
      exact ⟨_,.stay _ _⟩

theorem upper_log : Logged a (upperCell (F:=F) a p k h i j) := by
  intro s ok
  rw [upperCell]
  cases (Queues.tape s.data.queue).read h i with
  | none => exact ⟨_,.stay _ _⟩
  | some x =>
    cases (Queues.tape s.data.queue).read (2*k+1-h) j with
    | none => exact ⟨_,.stay _ _⟩
    | some y =>
      simp only
      split
      · split
        · rw [merged_eq]
          exact tick_log _ _ _ (shrink_covered _ _ _ ok _ _ _ _ _)
        exact ⟨_,.stay _ _⟩
      exact ⟨_,.stay _ _⟩

theorem rows_log : Logged a (rows (F:=F) a p k) := by
  unfold rows
  apply Logged.add
  apply Logged.short
  intro i
  apply Logged.add
  apply Logged.short
  exact fun j => lower_log a p k i j

theorem bucket_log : Logged a (bucket (F:=F) a p k h) := by
  unfold bucket
  apply Logged.add
  apply Logged.short
  intro i
  apply Logged.add
  apply Logged.short
  exact fun j => upper_log a p k h i j

theorem buckets_log : Logged a (buckets (F:=F) a p k) :=
  (Logged.full (fun i => bucket_log a p k (k+1+i)) (k+1)).add _

theorem round_log : Logged a (round (F:=F) a p k) :=
  ((rows_log a p k).seq (buckets_log a p k)).seq (fun _ _ => ⟨_,.stay _ _⟩)

end UMP.UnitSearch.Direct
