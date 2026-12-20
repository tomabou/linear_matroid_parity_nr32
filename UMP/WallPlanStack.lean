import UMP.WallPlanSeed

/-!
# A common stack for propagation and free components

Each arc enters the stack when its source becomes active. `quota` counts
the arcs at inactive sources, with multiplicities. Even if the destination
is already known, popping an arc costs one unit. The number of pops plus
the remaining quota is exactly the initial stack length plus initial quota.
This accounting concerns stack pops, not individual RAM instructions.
-/
namespace UMP.Shell.TreeBasis.Planner

variable {W X S : Type} [DecidableEq W] {ps todo : List (Pick W X)}
    {p : Pick W X} {q : Finset W} {i : W} {idx : W → List (Pick W X)}

def outgoing (ps : List (Pick W X)) (i : W) :=
  ps.filter fun p => decide (p.src = i)

/-- An optional concrete index. The traversal proof below only needs
the same adjacency lists, so it also applies to an array representation. -/
def buckets [Hashable W] : List (Pick W X) → Std.HashMap W (List (Pick W X))
  | [] => ∅
  | p::ps =>
    let m := buckets ps
    m.insert p.src (p :: m.getD p.src [])

theorem buckets_spec [Hashable W] [LawfulHashable W] (ps : List (Pick W X)) (i : W) :
    (buckets ps).getD i [] = outgoing ps i := by
  induction ps with
  | nil => simp [buckets,Std.HashMap.getD_eq_getD_getElem?,outgoing]
  | cons p ps ih =>
    simp only [buckets,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert,
      beq_iff_eq] at *
    by_cases e : p.src = i
    · simp [e,ih,outgoing] at *
    · simp [e,ih,outgoing] at *

def quota (ps : List (Pick W X)) (q : Finset W) :=
  (ps.filter fun p => decide (p.src ∉ q)).length

def initial (ps : List (Pick W X)) (q : Finset W) :=
  ps.filter fun p => decide (p.src ∈ q)

theorem quota_le : quota ps q ≤ ps.length := List.length_filter_le _ _

theorem initial_cost (ps : List (Pick W X)) (q : Finset W) :
    (initial ps q).length + quota ps q = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold initial quota at *
    simp at ih
    by_cases hp : p.src ∈ q <;> simp [hp] <;> omega

theorem quota_insert (index : ∀ i, idx i = outgoing ps i) (h : i ∉ q) :
    (idx i).length + quota ps (insert i q) = quota ps q := by
  rw [index]
  clear index
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold outgoing quota at *
    simp at ih
    by_cases hi : p.src = i
    · simp [hi,h]
      omega
    · by_cases hp : p.src ∈ q <;> simp [hi,hp] <;> omega

structure Pending (ps : List (Pick W X)) (q : Finset W) (todo : List (Pick W X)) : Prop where
  valid : ∀ p ∈ todo, p ∈ ps ∧ p.src ∈ q
  complete : ∀ p ∈ ps, p.src ∈ q → p.dst ∉ q → p ∈ todo

theorem initial_pending (ps : List (Pick W X)) (q : Finset W) :
    Pending ps q (initial ps q) :=
  ⟨fun _ h => (List.mem_filter.mp h).imp_right of_decide_eq_true,
    fun _ h src _ => List.mem_filter.mpr ⟨h,decide_eq_true src⟩⟩

omit [DecidableEq W] in
theorem Pending.skip (h : Pending ps q (p::todo)) (dst : p.dst ∈ q) :
    Pending ps q todo := by
  refine ⟨fun r hr => h.valid r (List.mem_cons_of_mem _ hr),?_⟩
  intro r hr src fresh
  rcases List.mem_cons.mp (h.complete r hr src fresh) with rfl|e
  · exact (fresh dst).elim
  · exact e

theorem Pending.extend (h : Pending ps q (p::todo)) (index : ∀ i, idx i = outgoing ps i) :
    Pending ps (insert p.dst q) (idx p.dst ++ todo) := by
  rw [index]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with new|old
    · obtain ⟨mem,he⟩ := List.mem_filter.mp new
      exact ⟨mem,Finset.mem_insert.mpr (Or.inl (of_decide_eq_true he))⟩
    · exact (h.valid r (List.mem_cons_of_mem _ old)).imp_right Finset.mem_insert_of_mem
  · intro r hr src fresh
    rcases Finset.mem_insert.mp src with eq|prev
    · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hr,decide_eq_true eq⟩))
    · rcases List.mem_cons.mp (h.complete r hr prev
        (fun e => fresh (Finset.mem_insert_of_mem e))) with rfl|e
      · exact (fresh (Finset.mem_insert_self _ _)).elim
      · exact List.mem_append.mpr (Or.inr e)

def Saturated (ps : List (Pick W X)) (q : Finset W) :=
  ∀ p ∈ ps, p.src ∈ q → p.dst ∈ q

theorem Saturated.start (h : Saturated ps q) (index : ∀ i, idx i = outgoing ps i) (i : W) :
    Pending ps (insert i q) (idx i) := by
  rw [index]
  constructor
  · intro r hr
    obtain ⟨mem,he⟩ := List.mem_filter.mp hr
    exact ⟨mem,Finset.mem_insert.mpr (Or.inl (of_decide_eq_true he))⟩
  · intro r hr src fresh
    rcases Finset.mem_insert.mp src with eq|prev
    · exact List.mem_filter.mpr ⟨hr,decide_eq_true eq⟩
    · exact (fresh (Finset.mem_insert_of_mem (h _ hr prev))).elim

variable {seen : S → Finset W} {step : S → Pick W X → S} {s : S} {I : S → Prop}

def fill (idx : W → List (Pick W X)) (seen : S → Finset W) (step : S → Pick W X → S) :
    ℕ → S → List (Pick W X) → S × ℕ
  | 0,s,_ => (s,0)
  | _+1,s,[] => (s,0)
  | n+1,s,p::todo =>
    let result := if p.dst ∈ seen s then fill idx seen step n s todo
      else fill idx seen step n (step s p) (idx p.dst ++ todo)
    (result.1,result.2 + 1)

def Advances (ps : List (Pick W X)) (I : S → Prop) (seen : S → Finset W)
    (step : S → Pick W X → S) : Prop :=
  ∀ s, I s → ∀ p ∈ ps, p.src ∈ seen s → p.dst ∉ seen s →
    I (step s p) ∧ seen (step s p) = insert p.dst (seen s)

structure Filled (ps : List (Pick W X)) (I : S → Prop) (seen : S → Finset W)
    (s : S) (cost : ℕ) (result : S × ℕ) : Prop where
  good : I result.1
  sat : Saturated ps (seen result.1)
  sub : seen s ⊆ seen result.1
  count : result.2 + quota ps (seen result.1) = cost

theorem filled_empty (inv : I s) (hp : Pending ps (seen s) []) :
    Filled ps I seen s ([].length (α := Pick W X) + quota ps (seen s)) (s,0) := by
  refine ⟨inv,?_,Finset.Subset.refl _,rfl⟩
  intro p h src
  by_contra fresh
  exact List.not_mem_nil (hp.complete _ h src fresh)

theorem fill_spec (index : ∀ i, idx i = outgoing ps i) (advance : Advances ps I seen step)
    (inv : I s) (hp : Pending ps (seen s) todo) {fuel : ℕ}
    (enough : todo.length + quota ps (seen s) ≤ fuel) :
    Filled ps I seen s (todo.length + quota ps (seen s)) (fill idx seen step fuel s todo) := by
  induction fuel generalizing todo s with
  | zero =>
    cases todo with
    | nil => exact filled_empty inv hp
    | cons p todo => simp at enough
  | succ fuel ih =>
    cases todo with
    | nil => exact filled_empty inv hp
    | cons p todo =>
      rw [List.length_cons] at enough ⊢
      rw [fill]
      by_cases dst : p.dst ∈ seen s
      · rw [ite_eq_left dst]
        have h := ih inv (hp.skip dst) (by omega)
        refine ⟨h.good,h.sat,h.sub,?_⟩
        dsimp only
        have := h.count
        omega
      · rw [ite_eq_right dst]
        obtain ⟨mem,src⟩ := hp.valid _ List.mem_cons_self
        obtain ⟨ok,eq⟩ := advance _ inv _ mem src dst
        have ready := hp.extend index
        rw [← eq] at ready
        have cost := quota_insert index dst
        rw [← eq] at cost
        have h := ih ok ready (by rw [List.length_append]; omega)
        refine ⟨h.good,h.sat,Finset.Subset.trans ?_ h.sub,?_⟩
        · rw [eq]
          exact Finset.subset_insert _ _
        · dsimp only
          have := h.count
          rw [List.length_append] at this
          omega

end UMP.Shell.TreeBasis.Planner
