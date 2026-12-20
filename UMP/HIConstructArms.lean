import UMP.HIConstructGrow

/-!
# The Step 4 path witnesses from old arm splits

The only level supplied at a split is the old predecessor's level.
When there is a pivot, Step 3 inserts a zero-mass pair into the old
prefix. The result can be passed to the executable upper routine
without changing either the complementary level or the tail.
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t w : State V F} {f : Fork V} {k h i j : ℕ} {x y z u : V} {d : Step2 V}

def arrivals (s : State V F) (f : Fork V) (z : V) := z ∈ f.arms ∧ s.labeled z = false

def split (real : V → Bool) (p : List V) (z : V) (r : ℕ) :=
  ∃ a b, p = a ++ z :: b ∧ z ∉ a ∧ Path.At real a r

def chosen (f : Fork V) (x y z : V) := if z ∈ f.high then x else y

/-- Structural information before the call. No label, rank, level
or pivot entry of a post-state occurs in these hypotheses. -/
structure Route (c : Config V) (s : State V F) (x y : V) (f : Fork V) : Prop where
  high : x ∈ f.high ∨ (x = f.left ∧ f.left ≠ f.right ∧ f.high = [])
  low : y ∈ f.low ∨ y = f.right
  known : ∀ z, f.inside s z = true → s.known z = true
  ancestor : ∀ z, arrivals s f z →
    c.rank s (s.parent z) ≤ c.rank s (s.parent x) ∨ c.rank s (s.parent z) ≤ c.rank s y
  color : ∀ z, s.labeled z = true → (c.base z = true ↔ c.height s z % 2 = 0)
  tree : ∀ z, arrivals s f z → Adj s.A z (s.parent z)
  decomposition : ∀ z, arrivals s f z → ∃ a b,
    s.path (chosen f x y z) = a ++ z :: b ∧ z ∉ a ∧ Path.At c.real a (c.height s (s.parent z)) ∧
    (f.left = f.right → ∃ tail, a = s.path f.left ++ tail)

omit [Fintype V] [DecidableEq F] in
theorem Route.before (r : c.Route s x y f) (n : arrivals s f z) :
    split c.real (s.path (chosen f x y z)) z (c.height s (s.parent z)) := by
  obtain ⟨a,b,e,fr,m,_⟩ := r.decomposition _ n
  exact ⟨a,b,e,fr,m⟩

theorem Core.pivot_mass (a : c.Core s) (sp : c.Splice s d) (lab : s.labeled x = true) :
    Path.At c.real ((s.pivot d).path x) (c.height s x) := by
  simp only [State.pivot,State.liftPath,ite_eq_right (sp.fresh _ lab).2]
  split
  · next e =>
    apply Path.At.splice _ sp.bud sp.tip
    rw [← sp.meet _ lab e]
    exact a.mass x lab
  · exact a.mass x lab

omit [Fintype V] [DecidableEq F] in
theorem Route.after (r : c.Route s x y f) (sp : c.Splice s d)
    (same : f.left = f.right) (root : d.c = f.left)
    (n : arrivals s f z) (old : d.old z)
    (lab : s.labeled (chosen f x y z) = true) :
    split c.real ((s.pivot d).path (chosen f x y z)) z (c.height s (s.parent z)) := by
  simp only [State.pivot,State.liftPath,ite_eq_right (sp.fresh _ lab).2]
  split
  · next hit =>
    obtain ⟨a,b,e,fr,m,p⟩ := r.decomposition z n
    obtain ⟨tail,rfl⟩ := p same
    rw [← root] at e fr m
    have eq : suffix (s.path (chosen f x y z)) d.c = tail ++ z :: b := by
      rw [sp.meet _ lab hit,List.append_assoc] at e
      exact List.append_cancel_left e
    exact ⟨Path.splice (s.path d.c) d.bud d.tip tail,b,by simp [Path.splice,eq],
      by simpa [Path.splice,old.1,old.2] using fr,m.splice sp.bud sp.tip⟩
  · exact r.before n

omit [Fintype V] [DecidableEq F] in
theorem Route.high_of_joint (r : c.Route s x y f) (same : f.left = f.right) : x ∈ f.high :=
  r.high.resolve_right (fun h => h.2.1 same)

omit [Fintype V] [DecidableEq F] in
theorem Route.left (r : c.Route s x y f) : f.inside s x = true := by
  rcases r.high with h | ⟨eq,diff,_⟩
  · exact f.contains s (List.mem_append_left _ h)
  · simp [Fork.inside,Fork.seeds,eq,diff]

omit [Fintype V] [DecidableEq F] in
theorem Route.right (r : c.Route s x y f) (eq : s.block f.left = s.block f.right)
    (diff : f.left ≠ f.right) : f.inside s y = true := by
  rcases r.low with hy|rfl
  · exact f.contains s (by simp [Fork.arms,hy])
  · rw [← f.whole s eq]
    simp [Fork.inside,Fork.seeds,diff]

/-- The real active batch, without any assumption on its length
or on the order in which slots are assigned. -/
theorem Route.arms (r : c.Route s x y f) (a : c.Core s)
    (high : Path.At c.real (w.path x) h) (low : Path.At c.real (w.path y) (2*k+1-h))
    (old : ∀ z, s.labeled z = true → w.labeled z = true)
    (parts : ∀ z, arrivals s f z →
      split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z)))
    (joined : t.block x = t.block y)
    (write : t.vl = s.vl.assign (w.live (w.batch c f)) c.real (w.armsPath f x y)) :
    c.model.Arms s t s.A s.vl c.base c.real (w.armsPath f x y)
      (c.tree s) (arrivals s f) (w.live (w.batch c f)) k h x y := by
  have batch : ∀ z ∈ w.live (w.batch c f), arrivals s f z := by
    intro z hz
    obtain ⟨mem,free⟩ := State.batch_mem.mp (List.mem_filter.mp hz).1
    exact ⟨mem,Bool.eq_false_iff.mpr fun h => Bool.noConfusion (free.symm.trans (old z h))⟩
  refine ⟨a.ord,by simp [model,interface,joined],r.known _ r.left,
    fun _ n hz => Bool.noConfusion (n.2.symm.trans hz),fun z n => ⟨r.known _ (f.contains s n.1),r.ancestor z n⟩,
    batch,State.batch_live,r.color,fun z hz => r.tree z (batch z hz),?_,congrArg VL.read write⟩
  intro z hz
  obtain ⟨p,b,eq,fr,m⟩ := parts z (batch z hz)
  by_cases hi : z ∈ f.high
  · simp only [chosen,hi,ite_true] at eq
    left
    rw [eq] at high
    simp only [State.armsPath,hi,ite_true,eq]
    exact Path.Turn.of_split fr m high low
  · simp only [chosen,ite_eq_right hi] at eq
    right
    rw [eq] at low
    simp only [State.armsPath,ite_eq_right hi,eq]
    exact Path.Turn.of_split fr m low high

end UMP.HI.Config
