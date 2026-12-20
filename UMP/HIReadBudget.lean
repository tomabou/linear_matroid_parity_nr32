import UMP.HIReadMask

/-!
# The measured pre-Grow pass over the concrete state

Scan only the basis prefix on odd levels. Each prefix and list end
is checked by the running program. The number returned is the count
of pair tests made, up to and including any successful test.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} [Field F] [DecidableEq V] [DecidableEq F] [Fintype V]
  {c : Config V} {s : State V F} {k r : ℕ} {P : State V F → Prop} {A : V → V → F}

def span (c : Config V) : (c.screen (F := F)).Span where
  limit s := s.vl.size
  vacant := by
    intro s p i hi
    simp only [screen, VL.vacant hi]
    rfl

def Sorted (c : Config V) (r : ℕ) :=
  ∀ j x, c.input[j]? = some x → c.base x = true → j < r

def layout (sorted : c.Sorted r) : Span.Layout (c.screen (F := F)) r where
  base := c.base
  ordered := sorted
  side := by
    intro s p i x slot
    change (s.vl.read p i).filter _ = some x at slot
    cases h : s.vl.read p i with
    | none => simp [h] at slot
    | some y =>
      rw [h] at slot
      simp only [Option.filter] at slot
      split at slot
      · next eq =>
        obtain rfl := Option.some.inj slot
        rw [beq_iff_eq.mp eq]
        simp
      · contradiction
  cross := by
    intro s x y e
    exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp e).1

theorem appendOnly (c : Config V) : (c.span (F := F)).AppendOnly := by
  constructor
  · intro s k x y b p
    change s.vl.size p ≤ (c.discover s k x y b).vl.size p
    cases b <;> exact VL.mono
  · intro s k x y p
    change s.vl.size p ≤ (c.merge s k x y).vl.size p
    unfold merge
    split
    · exact le_rfl
    · split
      · split
        · exact le_rfl
        · exact VL.mono
      · exact VL.mono

def measured (sorted : c.Sorted r) (A : V → V → F) (k : ℕ) :=
  c.span.countRounds (layout sorted).prefixPlan k (c.start A)

theorem SearchTree.measured_result (a : c.SearchTree P) (init : P (c.start A))
    (sorted : c.Sorted r) (k : ℕ) :
    (measured sorted A k).1 = c.before A k := by
  rw [measured,Span.countRounds_val,a.inv.rounds_same init (a.fit init)]
  rfl

theorem measured_cost (sorted : c.Sorted r) (k : ℕ)
    (eq : (measured sorted A k).1 = c.before A k)
    (rows : (part c.base 0 (c.start A).pool).card ≤ r)
    (cols : (part c.base 1 (c.start A).pool).card ≤ c.input.length)
    (stock : let t := (c.before A k).state
             t.vl.Cover t.pool ∧ Pool c.base (c.start A).pool t.pool ∧ t.vl.Good c.base) :
    (measured sorted A k).2 ≤ 3*c.input.length*r := by
  let p := (layout (F := F) sorted).prefixPlan
  have he := ((stock.2.2.total_le stock.1 stock.2.1 k 0).trans rows)
  have ho := ((stock.2.2.total_le stock.1 stock.2.1 k 1).trans cols)
  have ce : ∀ j, j%2 = 0 → p.size j ≤ c.input.length := by
    intro j hj
    simp [p,Span.Layout.prefixPlan,screen,model,interface,hj]
  have co : ∀ j, j%2 = 1 → p.size j ≤ r := by
    intro j hj
    simp [p,Span.Layout.prefixPlan,hj]
  have hs : (measured sorted A k).2 ≤ Span.roundsCost p.size k
      ((measured sorted A k).1.state.vl.size) := (c.appendOnly.rounds p k (c.start A)).2
  rw [eq] at hs
  refine (hs.trans ((Nat.le_add_right _ _).trans (Span.rounds_sum _ ce co))).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ he)
    (Nat.mul_le_mul_right _ ho)) (Nat.mul_le_mul he ho)).trans ?_
  exact le_of_eq (by ring)

end UMP.HI.Config
