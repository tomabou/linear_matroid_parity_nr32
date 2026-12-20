import UMP.ConnectSplice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Maintaining a cover graph under edits to wide stars

The mathematical graph contains direct contacts on the cover and
ordered lists of neighbors of each vertex outside the cover. Only a
counted index of cover-to-cover edges participates in replacement
searches. Updating an occurrence in one neighbor list edits at most
three index records. The equations allow duplicate occurrences.
-/

namespace UMP.Connect
open Finset

structure Graph (V W : Type) where
  direct : List (Edge V)
  star : W → List V

variable {V W : Type} {G : Graph V W} {s : Index V}

/-- Actual contacts, before replacing each star by its path. -/
def Graph.Adj (G : Graph V W) : V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => (x,y) ∈ G.direct ∨ (y,x) ∈ G.direct
  | .inl x, .inr w => x ∈ G.star w
  | .inr w, .inl x => x ∈ G.star w
  | .inr _, .inr _ => False

theorem Graph.symmetric (G : Graph V W) (x y : V ⊕ W) (h : G.Adj x y) : G.Adj y x := by
  cases x <;> cases y
  · exact Or.symm h
  all_goals exact h

def blank (V W : Type) : Graph V W := ⟨[],fun _ => []⟩

def Graph.write [DecidableEq W] (G : Graph V W) (w : W) (t : List V) :=
  { G with star := Function.update G.star w t }

def Graph.records (G : Graph V W) (order : List W) :=
  G.direct ++ order.flatMap (fun w => path (G.star w))

variable [DecidableEq V]

def Graph.build (G : Graph V W) (order : List W) : Index V :=
  (zero V).addAll (G.records order)

variable [Fintype W]

def Graph.mass (G : Graph V W) (e : Edge V) :=
  G.direct.count e + ∑ w, (path (G.star w)).count e

structure Maintains (G : Graph V W) (s : Index V) : Prop where
  valid : Correct s
  weight : ∀ e, s.count e = G.mass e

theorem blank_maintains : Maintains (blank V W) (zero V) := by
  exact ⟨zero_correct,by simp [Graph.mass,blank,path,Index.count,zero,get]⟩

theorem Graph.build_spec (G : Graph V W) (order : List W) (hn : order.Nodup)
    (hall : ∀ w, w ∈ order) : Maintains G (G.build order) := by
  classical
  refine ⟨zero_correct.addAll _,?_⟩
  intro e
  have hu : order.toFinset = univ := by ext w; simp [hall]
  rw [Graph.build,Index.addAll_count,Graph.records,List.count_append,List.count_flatMap,
    Graph.mass,← hu,List.sum_toFinset _ hn]
  exact Nat.zero_add _

theorem Maintains.witness (h : Maintains G s) (e : Edge V) :
    e ∈ s.view.edges ↔ e ∈ G.direct ∨ ∃ w, e ∈ path (G.star w) := by
  rw [h.valid.present,h.weight,Graph.mass,Nat.add_pos_iff_pos_or_pos,Finset.sum_pos_iff]
  simp only [List.count_pos_iff,mem_univ,true_and]

theorem Maintains.insert_direct (h : Maintains G s) (e : Edge V) :
    Maintains { G with direct := e :: G.direct } (s.set e (s.count e+1)) := by
  refine ⟨h.valid.set _ _,?_⟩
  intro v
  simp only [Index.set_count,h.weight,Graph.mass,List.count_cons,beq_iff_eq]
  split_ifs <;> grind

theorem Maintains.erase_direct (h : Maintains G s) (e : Edge V) (he : e ∈ G.direct) :
    Maintains { G with direct := G.direct.erase e } (s.set e (s.count e-1)) := by
  refine ⟨h.valid.set _ _,?_⟩
  intro v
  have := List.count_pos_iff.mpr he
  simp only [Index.set_count,h.weight,Graph.mass,List.count_erase,beq_iff_eq]
  split_ifs <;> grind

variable [DecidableEq W]

/-- The unchanged stars contribute the same nonnegative count to both totals. -/
theorem Graph.mass_write (G : Graph V W) (w : W) (t : List V) (e : Edge V) :
    ∃ k, G.mass e = k + (path (G.star w)).count e ∧
      (G.write w t).mass e = k + (path t).count e := by
  let f := fun z => (path (G.star z)).count e
  let g := fun z => (path ((G.write w t).star z)).count e
  have hs : ∑ z ∈ univ.erase w, g z = ∑ z ∈ univ.erase w, f z := by
    exact sum_congr rfl fun z hz => by simp [g,f,Graph.write,(mem_erase.mp hz).1]
  refine ⟨G.direct.count e + ∑ z ∈ univ.erase w, f z,?_,?_⟩
  · change G.direct.count e + ∑ z, f z = _ + f w
    rw [Nat.add_assoc,sum_erase_add _ _ (mem_univ w)]
  · change G.direct.count e + ∑ z, g z = _
    have he : g w = (path t).count e := by simp [g,Graph.write]
    rw [← sum_erase_add _ g (mem_univ w),hs,he,Nat.add_assoc]

theorem Maintains.splice (h : Maintains G s) (w : W) (p q : List V) (x : V)
    (hw : G.star w = p ++ q) :
    Maintains (G.write w (p ++ x::q)) ((Connect.splice p.getLast? q.head? x).apply s) := by
  refine ⟨h.valid.apply _,?_⟩
  intro e
  obtain ⟨k,h₁,h₂⟩ := G.mass_write w (p ++ x::q) e
  rw [Edit.apply_count,h.weight,h₁,h₂,hw,path_append,through]
  simp only [Connect.splice,List.count_append]
  omega

theorem Maintains.unsplice (h : Maintains G s) (w : W) (p q : List V) (x : V)
    (hw : G.star w = p ++ x::q) :
    Maintains (G.write w (p ++ q)) ((Connect.unsplice p.getLast? q.head? x).apply s) := by
  refine ⟨h.valid.apply _,?_⟩
  intro e
  obtain ⟨k,h₁,h₂⟩ := G.mass_write w (p ++ q) e
  rw [Edit.apply_count,h.weight,h₁,h₂,hw,through,path_append]
  simp only [Connect.unsplice,List.count_append]
  omega

end UMP.Connect
