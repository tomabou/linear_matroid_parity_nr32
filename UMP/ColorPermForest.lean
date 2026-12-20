import UMP.ColorPermVisit

/-!
# One labelled traversal per component

The processed set is closed under the undirected arcs. Each new
component therefore receives a single representative. At most one
seed per equation and two adjacency entries per equation are popped.
The estimate counts visits with abstract table and set operations.
-/

namespace UMP.ColorPerm.Walk

variable {V D : Type} [DecidableEq V]

structure Stable (P : List (Edge V D)) (s : Store V D) : Prop where
  closed : ∀ x ∈ s.seen, ∀ a ∈ graph P x,
    a.1 ∈ s.seen ∧ (s.tab x).1 = (s.tab a.1).1
  colors : ∀ f, PermSat P f → ∀ x ∈ s.seen, decode s.tab f x = f x

variable {P : List (Edge V D)} {s t : Store V D} {i d : ℕ}

theorem Stable.step (hs : Stable P s) (root : V)
    (h : Progress P root s [(root,Equiv.refl D)] t d) : Stable P t := by
  constructor
  · intro x hx a ha
    by_cases he : x ∈ s.seen
    · obtain ⟨hy,eq⟩ := hs.closed _ he _ ha
      exact ⟨h.mono hy,by rw [h.keep _ he,h.keep _ hy,eq]⟩
    · obtain ⟨hr,hall⟩ := h.fresh _ hx he
      have hy := hall _ ha
      have hn : a.1 ∉ s.seen := by
        intro hc
        obtain ⟨b,hb,hx'⟩ := reverse ha
        exact he (hx' ▸ (hs.closed _ hc _ hb).1)
      exact ⟨hy,hr.trans (h.fresh _ hy hn).1.symm⟩
  · intro f hf x hx
    by_cases he : x ∈ s.seen
    · simpa only [decode,h.keep _ he] using (hs.colors f hf _ he)
    · exact h.colors f hf (by simp) x hx he

def forest (G : Graph V D) (fuel : ℕ) : Store V D → List V → Store V D × ℕ
  | s, [] => (s,0)
  | s, x :: xs =>
    let first := visit G x fuel s [(x,Equiv.refl D)]
    let rest := forest G fuel first.1 xs
    (rest.1,first.2+rest.2)

theorem forest_spec (s : Store V D) (xs : List V) (hs : Stable P s) :
    let out := forest (graph P) (2*P.length+1) s xs
    Stable P out.1 ∧ s.seen ⊆ out.1.seen ∧ (∀ x ∈ xs, x ∈ out.1.seen) ∧
      out.2 + weight (graph P) s.seen ≤ xs.length + weight (graph P) out.1.seen := by
  induction xs generalizing s with
  | nil => exact ⟨hs,Finset.Subset.rfl,by simp,by simp [forest]⟩
  | cons x xs ih =>
    let u := visit (graph P) x (2*P.length+1) s [(x,Equiv.refl D)]
    have hv : Progress P x s [(x,Equiv.refl D)] u.1 u.2 :=
      visit_spec P x _ s _ (by simp; omega)
    obtain ⟨ht,hsub,hxs,hd⟩ := ih u.1 (hs.step x hv)
    rw [forest]
    refine ⟨ht,Finset.Subset.trans hv.mono hsub,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hsub (hv.hit _ (List.mem_singleton_self _))
      · exact hxs y hy
    · have h₁ := hv.ticks
      simp only [List.length_cons,List.length_nil] at h₁
      change u.2 + (forest _ _ u.1 xs).2 + _ ≤ _
      rw [List.length_cons]
      exact by dsimp only [u] at *; omega

def full (t : Store V D) : Reps V D :=
  fun x => if x ∈ t.seen then t.tab x else initial x

def build (P : List (Edge V D)) : Reps V D × ℕ :=
  let out := forest (graph P) (2*P.length+1) ⟨∅,initial⟩ (P.map Prod.fst)
  (full out.1,out.2)

theorem build_spec (P : List (Edge V D)) :
    (∀ p ∈ P, ((build P).1 p.1).1 = ((build P).1 p.2.1).1) ∧
    (∀ f, PermSat P f → decode (build P).1 f = f) ∧ (build P).2 ≤ 3*P.length := by
  let s : Store V D := ⟨∅,initial⟩
  have hs : Stable P s := ⟨by simp [s],by simp [s]⟩
  let out := forest (graph P) (2*P.length+1) s (P.map Prod.fst)
  obtain ⟨ht,_,hh,hd⟩ := forest_spec s (P.map Prod.fst) hs
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have hx : p.1 ∈ out.1.seen := hh _ (List.mem_map_of_mem hp)
    have ha : (p.2.1,p.2.2.symm) ∈ graph P p.1 :=
      (mem_graph _ _ _).mpr ⟨p,hp,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨hy,he⟩ := ht.closed p.1 hx _ ha
    change p.2.1 ∈ out.1.seen at hy
    change (full out.1 p.1).1 = (full out.1 p.2.1).1
    simp only [full,hx,hy,ite_true]
    exact he
  · intro f hf
    funext x
    change decode (full out.1) f x = _
    by_cases hx : x ∈ out.1.seen
    · simp only [decode,full,hx,ite_true]
      exact ht.colors _ hf _ hx
    · simp [decode,full,hx,initial]
  · change out.2 ≤ _
    change out.2 + _ ≤ _ + weight _ out.1.seen at hd
    rw [List.length_map] at hd
    have := weight_bound P out.1.seen
    omega

theorem build_count (P : List (Edge V D)) : (build P).2 ≤ 3*P.length := (build_spec P).2.2

end UMP.ColorPerm.Walk
