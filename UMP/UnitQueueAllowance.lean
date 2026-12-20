import UMP.UnitQueueJobs

/-! # The queue work of an actual label batch, charged to its own inputs -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config Queues
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)


def posted (t : Data V m) (l : List V) :=
  Queues.emit (fun i => (read a t.word i).level) l u.queue

structure Debits (v : Data V m) (l : List V) (amount : ℕ) : Prop where
  safe : Clean a v
  output : (posted a u v l).1 = v.queue
  cost : (posted a u v l).2 + Queues.credit v.queue ≤ amount + Queues.credit u.queue

variable {a u} {v w : Data V m} {l : List V} {price amount : ℕ}

omit [DecidableEq V] in
theorem Debits.same (d : Debits a u v l amount) (hs : w.queue = u.queue)
    (us : Data V m) (e : us.word = v.word) (eq : us.queue = v.queue)
    (le : amount ≤ price) : Debits a w us l price := by
  have z : posted a w us l = posted a u v l := by rw [posted,posted,e,hs]
  refine ⟨?_,z ▸ (d.output.trans eq.symm),?_⟩
  · intro x
    rw [e]; exact d.safe x
  rw [z,eq,hs]
  exact d.cost.trans (Nat.add_le_add_right le _)

theorem receipt (ok : Clean a u) (l active : List V) (f : V → Trail V) (k : ℕ)
    (safe : ∀ x, Short (f x)) (sub : ∀ i ∈ active, i ∈ l)
    (lim : ∀ i ∈ active, (f i).level ≤ k) :
    Debits a u (applyJobs a u l active (jobs f l)) active (2+(96+36*k)*active.length) := by
  refine ⟨jobs_clean a _ ok _ _ _ safe,rfl,?_⟩
  apply Queues.emit_le
  intro i m
  simp only [applyJobs,batch_eq,put_eq,ite_eq_left (sub i m)]
  exact lim i m

end UMP.UnitSearch.Direct
