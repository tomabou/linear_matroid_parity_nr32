import UMP.HIStampMove
import UMP.HIStampLabels
import UMP.HIConstructRun
import UMP.HIRead

/-!
# Running endpoint histories on the HI machine

Every history is read from the current state, including the exact
dummy names inserted by the pivots. The explicit status function reads
old, unseen and pending labels even at an isolated endpoint.
-/

namespace UMP.HI.Config
open Model Model.Frame Frozen Finset

variable {V F : Type} [DecidableEq V] {c : Config V} {s t : State V F}
    {E : Finset (V × V)} {k : ℕ} {A : V → V → F}

structure Originals (c : Config V) (E : Finset (V × V)) : Prop where
  input : ∀ e ∈ E, e.1 ∈ c.input ∧ e.2 ∈ c.input
  apart : ∀ e ∈ E, e.1 ∉ c.roots ∧ e.2 ∉ c.roots

def Marked (c : Config V) (E : Finset (V × V)) (s : State V F) :=
  (c.view s).Stamps c.roots.toFinset E s.dummy

theorem Originals.start (a : c.Originals E) (A : V → V → F) : c.Marked E (c.start A) := by
  apply Stamps.start rfl
  · intro x hx
    have h := List.mem_toFinset.mp hx
    exact ⟨by simp [view,tree,Config.start,h],root_height h⟩
  · intro e he
    simp [Blank,view,tree,Config.start,(a.apart _ he).1,(a.apart _ he).2]

variable [Field F] [DecidableEq F] [Fintype V] {P : State V F → Prop}

theorem Marked.reads (st : c.Marked E t) (a : c.Originals E) (age : c.Age t k) :
    (c.view t).Reads c.model t k (c.status t) c.roots.toFinset E t.dummy := by
  refine ⟨fun x hx => represents age (.inl (st.roots x hx).1),
    fun e he => ⟨represents age (.inr (.inr (a.input e he).1)),
      represents age (.inr (.inr (a.input e he).2))⟩,?_⟩
  intro e he
  obtain ⟨h,l⟩ := st.dummy _ he
  refine ⟨represents age (.inl h),?_⟩
  rcases l with p|q
  · exact represents age (.inr (.inl p.2.1))
  · exact represents age (.inl q.1)

def Maintains (c : Config V) (P : State V F → Prop) (E : Finset (V × V)) :=
  ∀ ⦃s k t⦄, c.model.Mutation P s k t → c.Marked E s →
    ∃ H, Update (c.view s) (c.view t) k c.roots.toFinset E s.dummy t.dummy H

theorem Maintains.preserve (a : c.Maintains P E) (k : ℕ) :
    c.model.Preserve P k (c.Marked E) := by
  intro s t step st
  obtain ⟨_,update⟩ := a step st
  exact Stamps.update st update

theorem Maintains.stamped (a : c.Maintains P E) (init : c.Originals E) (law : c.model.Law P)
    (ok : P (c.start A)) (fit : c.model.Fits (c.start A))
    (stop : c.model.rounds k (c.start A) = .done t ∨
      c.model.freeze k (c.start A) = .done t) : c.Marked E t := by
  rcases stop with pre|post
  · have q := law.indexed ok fit (I := fun _ => c.Marked E) (init.start A)
      (fun _ _ h => h) a.preserve k
    rw [pre] at q
    exact q.2
  · exact law.invariant ok fit (Q := c.Marked E) (fun {_ k _} step h => a.preserve k step h)
      (init.start A) post

theorem Maintains.labels (a : c.Maintains P E) (init : c.Originals E) (law : c.model.Law P)
    (ok : P (c.start A)) (fit : c.model.Fits (c.start A))
    (stop : c.model.rounds k (c.start A) = .done t ∨
      c.model.freeze k (c.start A) = .done t)
    (age : c.Age t k) {B : Support V} (sub : (c.view t).Slice k c.roots.toFinset E t.dummy B) :
    (c.frozen t k).Labels (c.view t).time B := by
  have st := a.stamped init law ok fit stop
  exact Stamps.labels st (st.reads init age) sub

end UMP.HI.Config
