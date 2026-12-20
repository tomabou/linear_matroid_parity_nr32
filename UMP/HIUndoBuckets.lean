import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Basic

/-! # Indexing retained tips by destination

Processing the pair list from right to left preserves the order at
each destination. Every visited destination issues one prepend, even
when the same source appears in several pairs. The counter records
visits without estimating the cost of a functional lookup. -/

namespace UMP.HI.Reverse.Heads

variable {V : Type} [DecidableEq V]

private def deliver (x : V) (a : (V → List V) × ℕ) :
    List V → (V → List V) × ℕ
  | [] => a
  | y :: ys =>
    let t := deliver x a ys
    (Function.update t.1 y (x :: t.1 y),t.2+1)

private theorem deliver_eq (x : V) (a : (V → List V) × ℕ) {ys : List V}
    (nd : ys.Nodup) (v : V) :
    (deliver x a ys).1 v = if v ∈ ys then x :: a.1 v else a.1 v := by
  induction ys with
  | nil => simp [deliver]
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases e : v = y
    · subst y
      simp [deliver,ih tail,fresh]
    · simp [deliver,ih tail,e]

private theorem deliver_work (x : V) (a : (V → List V) × ℕ) (ys : List V) :
    (deliver x a ys).2 = ys.length + a.2 := by
  induction ys with
  | nil => simp [deliver]
  | cons y ys ih => simp only [deliver,ih,List.length_cons,Nat.succ_add]

def buckets (dest : V × V → List V) :
    List (V × V) → (V → List V) × ℕ
  | [] => (fun _ => [],0)
  | e :: es => deliver e.1 (buckets dest es) (dest e)

theorem buckets_eq {dest : V × V → List V} {L : List (V × V)}
    (nd : ∀ e ∈ L, (dest e).Nodup) (v : V) :
    (buckets dest L).1 v = (L.filter fun e => decide (v ∈ dest e)).map Prod.fst := by
  induction L with
  | nil => rfl
  | cons e es ih =>
    rw [buckets,deliver_eq _ _ (nd e List.mem_cons_self),
      ih (fun q hq => nd q (List.mem_cons_of_mem _ hq))]
    by_cases h : v ∈ dest e <;> simp [h]

theorem buckets_work (dest : V × V → List V) (L : List (V × V)) :
    (buckets dest L).2 = (L.map fun e => (dest e).length).sum := by
  induction L with
  | nil => rfl
  | cons e es ih => rw [buckets,deliver_work,ih,List.map_cons,List.sum_cons]

end UMP.HI.Reverse.Heads
