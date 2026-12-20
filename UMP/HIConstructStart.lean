import UMP.HIConstructBudget
import UMP.HIReadGrow

/-!
# Initial labels, positions and reserved names

The starting geometry and the local table assumptions follow from
the original input, a row-side root list and two unused reserved names.
-/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {A : V → V → F}

structure Seed (c : Config V) (A : V → V → F) : Prop where
  nd : c.roots.Nodup
  rows : ∀ z ∈ c.roots, c.base z = true
  singleton : ∀ z ∈ c.roots, c.real z = false
  bi : Bipartite c.base A
  pairs : ∀ y ∈ c.input, c.mate y ∈ c.input ∧ c.mate y ∉ c.roots ∧
    c.base (c.mate y) = c.base y ∧ c.real y = true ∧ c.real (c.mate y) = true
  reserve : ∀ b, c.base (c.reserve 0 b) = b ∧ c.real (c.reserve 0 b) = false ∧
    c.reserve 0 b ∉ c.roots ∧ c.reserve 0 b ∉ c.input ∧ ∀ x, ¬Adj A (c.reserve 0 b) x

omit [DecidableEq F] [Fintype V] in
theorem Seed.space (h : c.Seed A) : c.Space (c.start A) := by
  refine ⟨fun b => (h.reserve b).1,fun _ => rfl,fun b => (h.reserve b).2.2.2.2,
    fun b => ?_,fun b => (h.reserve b).2.1⟩
  simp [start,(h.reserve b).2.2.1]

omit [DecidableEq F] [Fintype V] in
theorem Seed.stock (h : c.Seed A) : c.Stock (c.start A) := by
  refine ⟨?_,?_⟩
  · intro x hx _ _
    simp [start,hx]
  · intro b
    simp [start,(h.reserve b).2.2.1,(h.reserve b).2.2.2.1]

omit [DecidableEq F] [Fintype V] [Field F] in
theorem simple_start (c : Config V) (A : V → V → F) : c.Simple (c.start A) := by
  constructor
  · intro z hz
    simp only [start,decide_eq_true_eq] at hz ⊢
    exact List.idxOf_lt_length_iff.mpr hz
  · intro z hz
    simp [start] at hz
    simp [start,hz]
  · intro z hz
    simp [start] at hz
    simp [start,hz]
  · intro z hz a ha
    simp [start] at hz
    simp [start,hz] at ha
    subst a
    exact Or.inl (by simp [start,hz])

theorem Seed.table (h : c.Seed A) : c.Local (c.start A) := by
  have sm := simple_start c A
  refine ⟨⟨.init h.nd h.rows,h.bi,ordered_start c A,fun _ _ _ eq => eq,?_,?_⟩,
    fun _ _ => rfl,sm.bounded,fun z hz x hx => (sm.lives _ hz x hx).symm⟩
  · intro y inp _ un
    obtain ⟨mem,out,side,orig⟩ := h.pairs y inp
    refine ⟨⟨?_⟩,mem,side,orig⟩
    rintro z (rfl | rfl)
    · exact ⟨rfl,un⟩
    · change _ ∧ (c.start A).labeled (c.mate y) = false
      simp [start,out]
  · intro x hx
    have mem : x ∈ c.roots := by simpa [start] using hx
    rw [root_height mem]
    simp [start,mem,Path.At,Path.mass]
    exact h.singleton _ mem

end UMP.HI.Config
