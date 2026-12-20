import UMP.HIOriginFork

/-!
# Residual obligations for the guarded search

The user of SearchRules can reason in the old forest with its reserve
and paths already available. There is no call to a preservation lemma
requiring the very invariant being constructed.
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] {s : State V F} {c : Config V}
  {x y : V} {f : Fork V} {P : State V F → Prop}

structure Joint (c : Config V) (s : State V F) (f : Fork V) : Prop where
  ancestor : ∀ z, f.inside s z = true → c.rank s f.left ≤ c.rank s (s.parent z)
  cross : ∀ z, s.labeled z = true → (s.path z).any (f.inside s) = true →
    s.path z = s.path f.left ++ suffix (s.path z) f.left

structure ArmData (c : Config V) (s : State V F) (x y : V) (f : Fork V) : Prop where
  strict : f.left = f.right → x ≠ f.left
  ancestor : ∀ z, arrivals s f z →
    c.rank s (s.parent z) ≤ c.rank s (s.parent x) ∨ c.rank s (s.parent z) ≤ c.rank s y
  color : ∀ z, s.labeled z = true → (c.base z = true ↔ c.height s z % 2 = 0)
  tree : ∀ z, arrivals s f z → Adj s.A z (s.parent z)
  decomposition : ∀ z, arrivals s f z → ∃ a b,
    s.path (chosen f x y z) = a ++ z :: b ∧ z ∉ a ∧ Path.At c.real a (c.height s (s.parent z)) ∧
    (f.left = f.right → ∃ tail, a = s.path f.left ++ tail)

theorem Forest.common (a : Forest s) (old : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f)
    (eq : f.left = f.right) (r : c.Route s x y f) (j : c.Joint s f) :
    c.Common s f := by
  refine ⟨a.tracked.exits.last found,j.ancestor,j.cross,?_,old.firstEdge a lx ly found r⟩
  intro z inside un
  apply a.walks.entry a.simple a.tracked.dormant a.tracked.names found z ⟨r.known _ inside,un⟩
  obtain ⟨w,hw,e⟩ := List.any_eq_true.mp inside
  rw [Fork.seeds,ite_eq_left eq] at hw
  exact ⟨w,hw,beq_iff_eq.mp e⟩

omit [DecidableEq V] [Field F] in
theorem Forest.paths (a : Forest s) (z : V) (h : s.labeled z = true) : s.path z ≠ [] := by
  obtain ⟨b,e⟩ := a.walks.ends z h
  simp [e]

omit [Field F] in
def Context (c : Config V) (P : State V F → Prop) (s : State V F) :=
  P s ∧ c.Supply s ∧ Forest s ∧ Origins s

variable [Fintype V] [DecidableEq F]

theorem ArmData.route (data : c.ArmData s x y f) (a : Forest s) (old : Origins s)
    (core : c.Core s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) : c.Route s x y f := by
  obtain ⟨_,⟨b,h,e,_⟩,⟨d,l,m,_⟩,hi,lo⟩ := s.fork_spec found
  refine ⟨?_,?_,old.known core a lx ly found,data.ancestor,data.color,data.tree,data.decomposition⟩
  · rw [hi]
    rcases a.walks.lastSide lx (y := f.left) (by rw [e]; simp) with mem|eq
    · exact .inl mem
    · refine .inr ⟨eq,fun same => data.strict same eq,?_⟩
      obtain ⟨pre,path⟩ := a.walks.ends _ lx
      have nd := a.simple _ lx
      rw [path] at nd
      rw [path,← eq]
      exact suffix_of_simple (b := []) nd
  · rw [lo]
    exact a.walks.lastSide ly (by rw [m]; simp)

structure SearchRules (c : Config V) (P : State V F → Prop) : Prop where
  core : ∀ s, c.Context P s → c.Core s
  fork : ∀ {s k h i j u v}, c.model.Inspecting (c.Context P) k h i j s →
    k < h → h ≤ 2*k+1 → i < (c.model (F := F)).width → j < (c.model (F := F)).width →
    c.model.vl s h i = some u → c.model.vl s (2*k+1-h) j = some v →
    c.model.edge s u v = true → c.model.separate s u v = true →
    c.model.sameRoot s u v = true → ∀ f, s.fork u v = some f →
      c.ArmData s u v f ∧ (f.left = f.right → c.Joint s f)
  safe : ∀ {s k t}, c.model.Mutation (c.Context P) s k t → P t

theorem SearchRules.preOf (bank : c.Bank)
    (getCore : ∀ s, c.Context P s → c.Core s)
    (getFork : ∀ {s k h i j u v}, c.model.Inspecting (c.Context P) k h i j s →
    k < h → h ≤ 2*k+1 → i < (c.model (F := F)).width → j < (c.model (F := F)).width →
    c.model.vl s h i = some u → c.model.vl s (2*k+1-h) j = some v →
    c.model.edge s u v = true → c.model.separate s u v = true →
    c.model.sameRoot s u v = true → ∀ f, s.fork u v = some f →
      c.ArmData s u v f ∧ (f.left = f.right → c.Joint s f)) : c.BeforeStep (c.Context P) where
  core := getCore
  space _ h := h.2.1.space bank
  shape := by
    intro s k h i j u v scan kh hh hi hj high low edge sep same
    have core := getCore _ scan.good
    obtain ⟨p,old⟩ := scan.good.2.2
    have lx := (core.ord.slots _ _ _ high).1
    have ly := (core.ord.slots _ _ _ low).1
    have simple : c.Simple s := ⟨p.tracked.table.budget,p.simple,p.paths,
      fun z _ w e => (p.tracked.table.paths z w e).symm⟩
    apply simple.geometry (scan.good.2.1.space bank) (core.ord.slots _ _ _ high).1
      (core.ord.slots _ _ _ low).1 same
    intro f found
    obtain ⟨data,m⟩ := getFork scan kh hh hi hj high low edge sep same f found
    have r := data.route p old core lx ly found
    exact ⟨r,fun eq => p.common old lx ly found eq r (m eq)⟩

theorem SearchRules.pre (a : c.SearchRules P) (bank : c.Bank) : c.BeforeStep (c.Context P) :=
  preOf bank a.core a.fork

theorem SearchRules.invariant (a : c.SearchRules P) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) : c.Invariant (c.Context P) := by
  have pre := a.pre bank
  refine ⟨pre.core,pre.space,pre.shape,?_⟩
  intro s k t m
  have ok := m.ready.good
  have core := pre.core _ ok
  have init := ok.2.1
  refine ⟨a.safe m,?_,pre.forest ne m ok.2.2.1,pre.origins ne m ok.2.2.1 ok.2.2.2⟩
  cases m with
  | grow _ _ _ slot inp un edge =>
    exact (init.grow bank core slot inp un edge (ne _ (List.mem_of_getElem? inp)) _).1
  | blossom scan kh hh hi hj high low edge sep same =>
    have shape := pre.shape scan kh hh hi hj high low edge sep same
    exact (init.blossom bank core shape high edge sep _).1

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r N a : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}

theorem metered_from_rules (hs : Independent A s) (bound : 2*n ≤ N)
    {P : State (Vertex n r (N+1)) F → Prop}
    (rules : (setup s (Blocks.active A s) N).SearchRules P)
    (ok : P ((setup s (Blocks.active A s) N).start (chartAt A s N))) (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let z := execute A s N k
    let t := z.1.state
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      c.Context P t ∧ c.Space t ∧
      (∃ m, c.Changes (c.Context P) (c.start (chartAt A s N)) m t ∧
        t.used ≤ m ∧ m + (c.inputBlocks t).card ≤ 2*n) ∧
      Ensures (Pause A s N k) (c.model.Hit (c.Context P)) z.1 := by
  let c := setup s (Blocks.active A s) N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have inv := rules.invariant (setup_bank bound) ne
  have init : c.Context P (c.start (chartAt A s N)) := ⟨ok,setup_supply _ _ _,.start _ _,.start _ _⟩
  obtain ⟨eq,cost,_,_,sp,tr,res⟩ := metered_forest hs bound inv.geometryLaw init k
  exact ⟨eq,cost,by rw [eq]; exact inv.finish init k,sp,tr,res⟩

theorem fastStep_from_rules (ha : 1 ≤ a) (hs : Ready A a s)
    {P : State (Vertex n r (2*n+r+1)) F → Prop}
    (rules : (setup s (Blocks.active A s) (2*n+r)).SearchRules P)
    (ok : P ((setup s (Blocks.active A s) (2*n+r)).start (chartAt A s (2*n+r)))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r := by
  have inv := rules.invariant (setup_bank (Nat.le_add_right _ _))
    (fun y hy => (setup_lines.distinct y hy).symm)
  exact fastStep_of_search ha hs inv.geometryLaw ⟨ok,setup_supply _ _ _,.start _ _,.start _ _⟩

end UMP.HI.Reverse
