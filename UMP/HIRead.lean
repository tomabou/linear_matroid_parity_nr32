import UMP.HIConstruct
import UMP.HIRoundPaths

/-!
# Executable endpoint status of the working HI table

Unallocated names have no original index and initially have zero
rows and columns. The reader never requests any choice of endpoint
or predecessor: it uses the labels, the parent pointers and the input
array. Its two proof invariants are support of the table and the age
of the parents of pending vertices.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} (c : Config V) (s : State V F)

def height (x : V) := Path.level c.real (s.path x)

def Pending (x : V) := s.known x = true ∧ s.labeled x = false

def Age (k : ℕ) := ∀ x, Pending s x → c.height s (s.parent x) ≤ k

variable [DecidableEq V]

def status (x : V) : Status :=
  if s.labeled x then .old (c.height s x)
  else if s.known x then .pending (c.height s (s.parent x))
  else if x ∈ c.input then .unseen (c.input.idxOf x)
  else .old 0

/-- The actual frozen dual data, computed from the state. -/
def frozen (k : ℕ) := (c.view s).chart k (c.status s)

variable {c s} {t : State V F} {k : ℕ} {x y : V}

omit [DecidableEq V] in
theorem Age.next (a : c.Age s k) : c.Age s (k+1) :=
  fun _ hx => Nat.le_succ_of_le (a _ hx)

theorem age_start (A : V → V → F) : c.Age (c.start A) 0 := by
  intro x h
  simp [Pending,start] at h

theorem root_height {A : V → V → F} (hx : x ∈ c.roots) :
    c.height (c.start A) x = 0 := by
  simp [height,start,hx,Path.level,Path.mass]
  exact List.length_filter_le _ _

variable [Field F] {A : V → V → F}

def OnInput (c : Config V) (s : State V F) :=
  ∀ x y, Adj s.A x y →
    s.labeled x = true ∨ s.known x = true ∨ x ∈ c.input

theorem input_start (supp : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input) :
    c.OnInput (c.start A) := by
  intro x y e
  simp only [start,decide_eq_true_eq,Bool.false_eq_true,false_or]
  exact supp x y e

/-- The nonzero support after an insertion is contained in the previous
support plus the two allocated names. Even an old-old contact created
by cancellation requires both old endpoints in the previous support. -/
theorem pivot_support {d : Step2 V} {base : V → Bool} (v : d.Valid base A)
    (old : d.old x) (e : Adj (d.after A) x y) : ∃ z, Adj A x z := by
  by_cases a : y = d.bud
  · subst y
    exact ⟨_,((v.bud old).mp e.symm).2.symm⟩
  by_cases b : y = d.tip
  · subst y
    exact ⟨_,((v.tip old).mp e.symm).2.symm⟩
  by_cases prior : Adj A x y
  · exact ⟨y,prior⟩
  rcases Step2.added old ⟨a,b⟩ e prior with cause|cause
  · exact ⟨_,cause.2.2.1⟩
  · exact ⟨_,cause.2.2.2.symm⟩

variable [Fintype V] [DecidableEq F]
  {grow : State V F → ℕ → V → V → Bool → State V F}
  {shrink : State V F → ℕ → V → V → State V F}

theorem represents (age : c.Age s k)
    (active : s.labeled x = true ∨ s.known x = true ∨ x ∈ c.input) :
    (c.view s).Represents (c.interface grow shrink) s k x (c.status s x) := by
  unfold status
  split
  · next labeled => exact .old labeled
  next nl =>
    have no : s.labeled x = false := Bool.eq_false_iff.mpr nl
    split
    · next known => exact .pending known nl (age _ ⟨known,no⟩)
    next nk =>
      have mem := (active.resolve_left nl).resolve_left nk
      rw [ite_eq_left mem]
      exact .unseen (c.input.idxOf x) nk nl (List.getElem?_idxOf mem)
        (by simp [interface,no,Bool.eq_false_iff.mpr nk])

theorem read_state (age : c.Age s k) (supp : c.OnInput s) :
    (c.view s).Read (c.interface grow shrink) s k (c.status s) := by
  intro x
  by_cases a : s.labeled x = true ∨ s.known x = true ∨ x ∈ c.input
  · exact .inl (represents age a)
  refine .inr ⟨?_,fun y e => a (supp x y e)⟩
  push Not at a
  simp [status,a.1,a.2.1,a.2.2]

end UMP.HI.Config
