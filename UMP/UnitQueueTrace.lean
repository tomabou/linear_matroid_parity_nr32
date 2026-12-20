import UMP.UnitQueueShrink

/-! # Summing queue work over prefixes including early exits -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


open HI HI.Meter Queues
variable (a : Axis V m)

/-- The last counter is the sum of the actual emit prices, including
copies. The previous counter is the charge of the enclosing search. -/
inductive Ledger : Data V m → Data V m → ℕ → ℕ → Prop
  | stay (u : Data V m) (w : ℕ) : Ledger u u w 0
  | send {u v : Data V m} {w b : ℕ} {xs : List V} :
      Debits a u v xs b → 2*b ≤ w → Ledger u v w (posted a u v xs).2
  | chain {u v t : Data V m} {w x b c : ℕ} :
      Ledger u v w b → Ledger v t x c → Ledger u t (w+x) (b+c)

variable {a} {u v : Data V m} {w b : ℕ}

theorem Ledger.clean (h : Ledger a u v w b) (ok : Clean a u) : Clean a v := by
  induction h with
  | stay => exact ok
  | send d _ => exact d.safe
  | chain _ _ i j => exact j (i ok)

theorem Ledger.work (h : Ledger a u v w b) :
    2*(b+Queues.credit v.queue) ≤ w+2*Queues.credit u.queue := by
  induction h with
  | stay => omega
  | send d _ => have := d.cost; omega
  | chain _ _ i j => omega

theorem Ledger.extra (h : Ledger a u v w b) (k : ℕ) :
    Ledger a u v (w+k) b :=
  h.chain (.stay v k)

def Logged (a : Axis V m) (f : Live V F m → Scored (Live V F m) V) :=
  ∀ s, Clean a s.data → ∃ b, Ledger a s.data (f s).1.state.data (f s).2 b

namespace Logged

variable {f g : Live V F m → Scored (Live V F m) V}
    {body : ℕ → Live V F m → Scored (Live V F m) V}

theorem add (h : Logged a f) (k : ℕ) : Logged a (fun s => toll k (f s)) := by
  intro s ok
  obtain ⟨b,hs⟩ := h s ok
  exact ⟨b,hs.extra _⟩

theorem seq (h : Logged a f) (k : Logged a g) :
    Logged a (fun s => Meter.seq (f s) g) := by
  intro s ok
  obtain ⟨b,hs⟩ := h s ok
  dsimp only
  generalize f s = z at *
  rcases z with ⟨z,i⟩
  cases z with
  | hit => exact ⟨b,hs⟩
  | done v =>
    obtain ⟨c,hv⟩ := k v (hs.clean ok)
    exact ⟨_,hs.chain hv⟩

theorem full (h : ∀ i, Logged a (body i)) (k : ℕ) : Logged a (Meter.full body k) := by
  induction k with
  | zero => exact fun s _ => ⟨_,.stay _ _⟩
  | succ i ih => exact ih.seq (h i)

theorem short (lim : Live V F m → ℕ) (h : ∀ i, Logged a (body i)) (k i : ℕ) :
    Logged a (Meter.short lim body k i) := by
  induction k generalizing i with
  | zero => exact fun s _ => ⟨_,.stay _ _⟩
  | succ k ih =>
    intro s ok
    rw [Meter.short]
    split
    · exact (h i).seq (ih (i+1)) s ok
    exact ⟨_,.stay _ _⟩
end Logged

end UMP.UnitSearch.Direct
