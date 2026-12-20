import UMP.ColorPermGraph

/-!
# Visiting a permutation component

A pending entry stores a vertex and a map from the root color to that
vertex's color. First visits emit all outgoing arcs. Repeated visits
discard one entry. The increase in the sum of seen degrees pays for
every newly emitted entry.
-/

namespace UMP.ColorPerm.Walk
open Finset

variable {V D : Type}

structure Store (V D : Type) where
  seen : Finset V
  tab : Reps V D

def push (G : Graph V D) (a : Arc V D) : List (Arc V D) :=
  (G a.1).map fun b => (b.1,a.2.trans b.2)

variable [DecidableEq V]

def mark (s : Store V D) (root : V) (a : Arc V D) : Store V D :=
  ⟨insert a.1 s.seen,Function.update s.tab a.1 (root,a.2)⟩

def visit (G : Graph V D) (root : V) :
    ℕ → Store V D → List (Arc V D) → Store V D × ℕ
  | 0, s, _ => (s,0)
  | _+1, s, [] => (s,0)
  | k+1, s, a :: todo =>
    let out := if a.1 ∈ s.seen then visit G root k s todo else
      visit G root k (mark s root a) (push G a ++ todo)
    (out.1,out.2+1)

structure Progress (P : List (Edge V D)) (root : V) (s : Store V D)
    (todo : List (Arc V D)) (t : Store V D) (d : ℕ) : Prop where
  mono : s.seen ⊆ t.seen
  keep : ∀ x ∈ s.seen, t.tab x = s.tab x
  hit : ∀ a ∈ todo, a.1 ∈ t.seen
  fresh : ∀ x ∈ t.seen, x ∉ s.seen →
    (t.tab x).1 = root ∧ ∀ b ∈ graph P x, b.1 ∈ t.seen
  colors : ∀ f, PermSat P f → (∀ a ∈ todo, f a.1 = a.2 (f root)) →
    ∀ x ∈ t.seen, x ∉ s.seen → decode t.tab f x = f x
  ticks : d + weight (graph P) s.seen ≤ todo.length + weight (graph P) t.seen

variable {P : List (Edge V D)} {root : V} {s t : Store V D} {a : Arc V D}
    {todo : List (Arc V D)} {d : ℕ}

theorem Progress.repeat (ha : a.1 ∈ s.seen) (h : Progress P root s todo t d) :
    Progress P root s (a::todo) t (d+1) := by
  refine ⟨h.mono,h.keep,?_,h.fresh,?_,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact h.mono ha
    · exact h.hit b hb
  · exact fun f hf he => h.colors f hf (fun b hb => he _ (List.mem_cons_of_mem _ hb))
  · have := h.ticks
    rw [List.length_cons]
    omega

theorem marked_degree (ha : a.1 ∉ s.seen) :
    weight (graph P) (mark s root a).seen = (graph P a.1).length + weight (graph P) s.seen :=
  sum_insert ha

theorem Progress.new (ha : a.1 ∉ s.seen)
    (h : Progress P root (mark s root a) (push (graph P) a ++ todo) t d) :
    Progress P root s (a::todo) t (d+1) := by
  have hy : a.1 ∈ (mark s root a).seen := mem_insert_self _ _
  have hv : t.tab a.1 = (root,a.2) := by rw [h.keep _ hy]; simp [mark]
  refine ⟨fun _ hx => h.mono (mem_insert_of_mem hx),?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [h.keep x (mem_insert_of_mem hx)]
    exact Function.update_of_ne (show x ≠ a.1 from fun he => ha (he ▸ hx)) _ _
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact h.mono hy
    · exact h.hit _ (List.mem_append_right _ hb)
  · intro x hx hn
    by_cases he : x = a.1
    · rw [he,hv]
      refine ⟨rfl,fun b hb => ?_⟩
      exact h.hit (b.1,a.2.trans b.2)
        (List.mem_append_left _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
    · exact h.fresh _ hx (by simp [mark,he,hn])
  · intro f hf hl x hx hn
    have head := hl a (by simp)
    by_cases he : x = a.1
    · rw [decode,he,hv]
      exact head.symm
    apply h.colors f hf _ x hx (by simp [mark,he,hn])
    intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact (respects hf hc).trans (congrArg c.2 head)
    · exact hl _ (List.mem_cons_of_mem _ hb)
  · have ht := h.ticks
    rw [marked_degree ha,List.length_append,push,List.length_map] at ht
    rw [List.length_cons]
    omega

theorem visit_spec (P : List (Edge V D)) (root : V) (k : ℕ)
    (s : Store V D) (todo : List (Arc V D))
    (hk : todo.length + 2*P.length ≤ k + weight (graph P) s.seen) :
    let out := visit (graph P) root k s todo
    Progress P root s todo out.1 out.2 := by
  have hw := weight_bound P s.seen
  induction k generalizing s todo with
  | zero =>
    have he : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst todo
    simp [visit]
    exact ⟨Subset.rfl,by simp,by simp,fun _ h hn => (hn h).elim,
        fun _ _ _ _ h hn => (hn h).elim,by simp⟩
  | succ k ih =>
    cases todo with
    | nil =>
      simp [visit]
      exact ⟨Subset.rfl,by simp,by simp,fun _ h hn => (hn h).elim,
        fun _ _ _ _ h hn => (hn h).elim,by simp⟩
    | cons a todo =>
      rw [List.length_cons] at hk
      by_cases ha : a.1 ∈ s.seen
      · simp only [visit,ha,ite_true]
        exact (ih s todo (by omega) hw).repeat ha
      · simp only [visit,ha,ite_false]
        apply Progress.new ha
        apply ih _ _ _ (weight_bound _ _)
        rw [marked_degree ha,List.length_append,push,List.length_map]
        omega

end UMP.ColorPerm.Walk
