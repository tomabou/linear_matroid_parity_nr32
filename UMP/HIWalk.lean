import UMP.HISimpleSteps
import Mathlib.Data.List.Chain

/-!
# Paths in the contracted search forest

Whenever the block changes the first vertex is the new block name
and its parent is the previous vertex. A prefix containing a block
must therefore contain its name and the parent of that name.
-/

namespace UMP.HI.Config
variable {V F : Type} {s : State V F} {x y v : V} {p q : List V}

def Link (s : State V F) (x y : V) : Prop :=
  s.block x = s.block y ∨ (s.block y = y ∧ s.parent y = x)

structure Walk (s : State V F) (p : List V) : Prop where
  chain : p.IsChain (Link s)
  root : ∀ z l, p = z :: l → s.block z = z ∧ s.parent z = z ∧ s.known z = false

structure Walks (s : State V F) : Prop where
  path : ∀ x, s.labeled x = true → Walk s (s.path x)
  ends : ∀ x, s.labeled x = true → ∃ p, s.path x = p ++ [x]

theorem Walks.start [DecidableEq V] (c : Config V) (A : V → V → F) :
    Walks (c.start A) := by
  have h : ∀ x, (c.start A).labeled x = true → (c.start A).path x = [x] := by
    intro x hx
    simp [Config.start] at hx
    simp [Config.start,hx]
  constructor
  · intro x hx
    rw [h x hx]
    exact ⟨.singleton _,fun _ _ _ => ⟨rfl,rfl,rfl⟩⟩
  · exact fun x hx => ⟨[],h x hx⟩

theorem enter (a : (x :: p).IsChain (Link s)) (hv : v ∈ p)
    (ne : s.block x ≠ s.block v) :
    s.block v ∈ p ∧ s.parent (s.block v) ∈ x :: p := by
  induction p generalizing x with
  | nil => contradiction
  | cons y p ih =>
    obtain ⟨e,tail⟩ := List.isChain_cons_cons.mp a
    by_cases b : s.block y = s.block v
    · have h := e.resolve_left (fun l => ne (l.trans b))
      rw [← b,h.1,h.2]
      exact ⟨List.mem_cons_self,List.mem_cons_self⟩
    have hy : v ≠ y := by rintro rfl; exact b rfl
    obtain ⟨l,r⟩ := ih tail ((List.mem_cons.mp hv).resolve_left hy) b
    exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r⟩

theorem Walk.prefix (a : Walk s (p ++ q)) : Walk s p := by
  refine ⟨(List.isChain_append.mp a.chain).1,?_⟩
  rintro z l rfl
  exact a.root z (l ++ q) rfl

theorem Walk.closed (a : Walk s p) (hv : v ∈ p) :
    s.block v ∈ p ∧ s.parent (s.block v) ∈ p := by
  cases p with
  | nil => contradiction
  | cons x p =>
    by_cases h : s.block x = s.block v
    · obtain ⟨b,d,_⟩ := a.root _ _ rfl
      rw [← h,b,d]
      exact ⟨List.mem_cons_self,List.mem_cons_self⟩
    have ne : v ≠ x := by rintro rfl; exact h rfl
    obtain ⟨b,d⟩ := enter a.chain ((List.mem_cons.mp hv).resolve_left ne) h
    exact ⟨List.mem_cons_of_mem _ b,d⟩

/-- Once a walk misses an ancestor it misses every descendant. -/
theorem Walk.misses (a : Walk s p) (b : (x :: q).IsChain (Link s))
    (miss : s.block x ∉ p) : ∀ v ∈ q, s.block v ∉ p := by
  induction q generalizing x with
  | nil => simp
  | cons y q ih =>
    obtain ⟨e,tail⟩ := List.isChain_cons_cons.mp b
    have n : s.block y ∉ p := by
      intro h
      apply miss
      rcases e with eq|⟨name,par⟩
      · rwa [eq]
      · rw [name] at h
        have step := (a.closed h).2
        rw [name,par] at step
        exact (a.closed step).1
    intro v hv
    rcases List.mem_cons.mp hv with rfl|mem
    · exact n
    exact ih tail n _ mem

theorem Walk.noReturn (a : Walk s (p ++ x :: q)) (simple : (p ++ x :: q).Nodup)
    (hv : v ∈ q) (ne : s.block x ≠ s.block v) : s.block v ∉ p ++ [x] := by
  have mem := (enter (List.isChain_split.mp a.chain).2 hv ne).1
  rw [show p ++ x :: q = (p ++ [x]) ++ q by simp] at simple
  exact fun h => (List.nodup_append.mp simple).2.2 _ h _ mem rfl

end UMP.HI.Config
