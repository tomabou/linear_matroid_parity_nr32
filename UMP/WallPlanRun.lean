import UMP.WallPlanGrow

/-!
# Run both passes, including root discovery

Scan source candidates only once. A new root is allowed precisely when
the previous stack has drained and the source is still unseen. The second
pass telescopes over all components. In both passes, the accumulated
numbers of arc pops (including failed destination tests) add up to
exactly the length of the directed list, not twice its length.
-/
namespace UMP.Shell.TreeBasis.Planner
open UMP.Shell.Beta UMP.Shell.HubCut

variable {W X F : Type} [Field F] {a : W → X → F} {G : W → W → Prop}
    {t : W → Bool} {ps rs : List (Pick W X)} {s : State W X}
    {idx : W → List (Pick W X)} [DecidableEq W]

def roots (idx : W → List (Pick W X)) (fuel : ℕ) :
    List (Pick W X) → State W X → State W X × ℕ
  | [],s => (s,0)
  | p::rs,s =>
    if p.src ∈ seen s then roots idx fuel rs s
    else
      let r := fill idx seen visit fuel (root s p.src) (idx p.src)
      let next := roots idx fuel rs r.1
      (next.1,r.2 + next.2)

theorem roots_spec (index : ∀ i, idx i = outgoing ps i)
    (sym : ∀ i j, G i j → G j i) (cov : Covers G a ps)
    (v : Valid G a ps) (b : Visits G a t ps s) (sat : Saturated ps (seen s))
    (valid : Valid G a rs) :
    Filled ps (Visits G a t ps) seen s (quota ps (seen s)) (roots idx ps.length rs s) ∧
      ∀ p ∈ rs, p.src ∈ seen (roots idx ps.length rs s).1 := by
  induction rs generalizing s with
  | nil =>
    exact ⟨⟨b,sat,Finset.Subset.refl _,Nat.zero_add _⟩,by simp⟩
  | cons p rs ih =>
    have vr : Valid G a rs := fun r hr => valid r (List.mem_cons_of_mem _ hr)
    rw [roots]
    split
    next known =>
      obtain ⟨result,all⟩ := ih b sat vr
      refine ⟨result,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|h
      · exact result.sub known
      · exact all r h
    next fresh =>
      have live : Live a p.src := ⟨p.row,(valid _ List.mem_cons_self).2⟩
      obtain ⟨ok,add⟩ := b.root sat sym cov live fresh
      have ready := sat.start index p.src
      rw [← add] at ready
      have cost := quota_insert index fresh
      rw [← add] at cost
      have h := fill_spec index (visit_advance v) ok ready (cost.le.trans quota_le)
      obtain ⟨result,all⟩ := ih h.good h.sat vr
      have sub := Finset.Subset.trans h.sub result.sub
      rw [add] at sub
      refine ⟨⟨result.good,result.sat,Finset.Subset.trans (Finset.subset_insert _ _) sub,?_⟩,?_⟩
      · dsimp only
        rw [Nat.add_assoc,result.count,h.count,cost]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact sub (Finset.mem_insert_self _ _)
        · exact all r hr

theorem quota_empty (q : Finset W) (all : ∀ p ∈ ps, p.src ∈ q) : quota ps q = 0 := by
  apply List.length_eq_zero_iff.mpr
  exact List.filter_eq_nil_iff.mpr (fun p hp h => of_decide_eq_true h (all _ hp))

structure Run (W X : Type) where
  state : State W X
  pinnedPops : ℕ
  freePops : ℕ

def passes (idx : W → List (Pick W X)) (ps : List (Pick W X)) (s : State W X) : Run W X :=
  let fuel := ps.length
  let pinned := fill idx State.q pin fuel s (initial ps s.q)
  let free := roots idx fuel ps pinned.1
  ⟨free.1,pinned.2,free.2⟩

structure Finished (G : W → W → Prop) (a : W → X → F) (t : W → Bool)
    (ps : List (Pick W X)) (run : Run W X) : Prop where
  visits : Visits G a t ps run.state
  sat : Saturated ps (seen run.state)
  all : ∀ p ∈ ps, p.src ∈ seen run.state
  count : run.pinnedPops + run.freePops = ps.length

theorem passes_spec (index : ∀ i, idx i = outgoing ps i)
    (sym : ∀ i j, G i j → G j i) (cov : Covers G a ps)
    (v : Valid G a ps) (b : Fixed G a t ps s) :
    Finished G a t ps (passes idx ps s) := by
  have h := fill_spec index (pin_advance v) b (initial_pending ps s.q) (initial_cost ps s.q).le
  obtain ⟨ok,sat⟩ := h.good.visits h.sat
  obtain ⟨last,all⟩ := roots_spec index sym cov v ok sat v
  refine ⟨last.good,last.sat,all,?_⟩
  have count := last.count
  rw [quota_empty _ all,Nat.add_zero,seen,h.good.empty,Finset.union_empty] at count
  dsimp only [passes]
  rw [count,h.count,initial_cost]

variable {run : Run W X}

theorem Finished.complete (h : Finished G a t ps run)
    (sym : ∀ i j, G i j → G j i) (cov : Covers G a ps)
    (z : W → F) (zero : ∀ i, t i = false → z i = 0)
    (rows : ∀ p ∈ run.state.rows, a p.src p.row * z p.dst = a p.dst p.row * z p.src) :
    Vanishes G a z := by
  have b := h.visits
  obtain ⟨pin,edges⟩ := b.build.equations z zero rows
  have van : Vanishes (tree run.state.es) a z := by
    rintro i j (e|e)
    · exact edges i j e
    · exact (edges j i e).symm
  obtain ⟨dead,bal⟩ := (summarize (fun _ _ he => Or.symm he)).mp van
  have marked (i j : W) (e : G i j) (hi : Live a i) (dj : ¬Live a j) : z j = 0 := by
    obtain ⟨x,hx⟩ := cov _ _ e hi
    rcases Finset.mem_union.mp (h.sat _ hx (h.all _ hx)) with qj|uj
    · exact pin _ qj
    · exact dead _ dj (b.flag _ uj dj)
  have vanish (i : W) (di : ¬Live a i) (x : X) : a i x = 0 := by
    by_contra nz
    exact di ⟨x,nz⟩
  intro i j e
  by_cases hi : Live a i
  · by_cases hj : Live a j
    · obtain ⟨x,hx⟩ := cov _ _ e hi
      have src := h.all _ hx
      have dst := h.sat _ hx src
      by_cases qi : i ∈ run.state.q
      · intro y
        rw [pin i qi,pin j (b.closed _ hx qi),mul_zero,mul_zero]
      · have qj : j ∉ run.state.q := fun hq => qi (b.closed.close cov (sym _ _ e) hj hq)
        apply bal i j hi hj
        intro c hc
        obtain ⟨d,kd,heq⟩ := b.extend c hc
        rw [← heq i ((Finset.mem_union.mp src).resolve_left qi) hi,
          ← heq j ((Finset.mem_union.mp dst).resolve_left qj) hj,kd i j e hi hj]
    · intro x
      rw [marked _ _ e hi hj,vanish _ hj x,mul_zero,zero_mul]
  · intro x
    by_cases hj : Live a j
    · rw [marked _ _ (sym _ _ e) hj hi,vanish _ hi x,mul_zero,zero_mul]
    · rw [vanish _ hi x,vanish _ hj x,zero_mul,zero_mul]

end UMP.Shell.TreeBasis.Planner
