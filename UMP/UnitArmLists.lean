import UMP.UnitHIArms

/-!
# Recording the pending names while finding the fork

The search is driven by the block and predecessor columns and one
comparison of predecessor keys. Two stacks collect the names in path
order. No path, suffix or set is searched by the procedure.
-/

namespace UMP.HI.Config
variable {V F : Type} {s : State V F} {c : Config V}
    {p q l : List V} {x y u v z : V} {f : Fork V}

def waiting (s : State V F) (p : List V) := p.filter fun z => !s.labeled z

@[simp]
theorem mem_waiting : z ∈ waiting s p ↔ z ∈ p ∧ s.labeled z = false := by
  simp [waiting]

theorem ToJoint.chain (a : ToJoint s u x p) (w : Walks s) : (u :: p).IsChain (Link s) := by
  obtain ⟨b,eq⟩ := a.cut
  have m := (w.path _ a.label).chain
  rw [eq] at m
  exact (List.isChain_append.mp m).2.1

theorem ToJoint.group (a : ToJoint s u x p) (w : Walks s) (old : Origins s)
    (fixed : ∀ z, s.block (s.block z) = s.block z) (m : z ∈ p) :
    s.block z ∈ waiting s p := by
  have chain := a.chain w
  exact mem_waiting.mpr ⟨(enter chain m (a.away _ m)).1,
    old.name _ (entered old chain m (a.away _ m)) (fixed _)⟩

theorem ToJoint.first (a : ToJoint s u x p) (w : Walks s) (old : Origins s) :
    (waiting s p).head? = p.head? := by
  cases p with
  | nil => rfl
  | cons z p =>
    have e := a.away _ List.mem_cons_self
    have h := a.chain w
    have known := entered old h List.mem_cons_self e
    have name := ((List.isChain_cons_cons.mp h).1.resolve_left e).1
    rw [name] at known
    simp [waiting,old.name z known name]

variable [DecidableEq V]

omit [DecidableEq V] in
theorem walk_tail (w : Forest s) (lx : s.labeled x = true)
    (eq : s.path x = p ++ s.block x :: l) : waiting s l = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z m
  obtain ⟨mem,un⟩ := mem_waiting.mp m
  obtain ⟨i,j,rfl⟩ := List.append_of_mem mem
  have walk := w.walks.path _ lx
  have nd := w.simple _ lx
  have split : s.path x = ((p ++ [s.block x]) ++ i) ++ z :: j := by simp [eq]
  rw [split] at walk nd
  have prev : s.block x ∈ (p ++ [s.block x]) ++ i := by simp
  have ne : s.block z ≠ s.block x := by
    rw [w.tracked.names.waiting z un]
    intro h
    exact (List.nodup_append.mp nd).2.2 _ prev z List.mem_cons_self h.symm
  have last : x ∈ j := by
    obtain ⟨b,endp⟩ := w.walks.ends _ lx
    have hit := congrArg List.getLast? (endp.symm.trans split)
    rw [List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_singleton] at hit
    exact (List.mem_cons.mp (List.mem_of_getLast? hit.symm)).resolve_left
      (fun h => ne (congrArg s.block h.symm))
  exact walk.noReturn nd last ne (List.mem_append_left _ prev)

variable [Field F] [Fintype V] [DecidableEq F]

theorem ToJoint.take (a : ToJoint s u x p) (m : x ∈ p)
    (bank : c.Bank) (ok : c.ChartSource s) :
    ∃ p', ToJoint s u (jump s x) p' ∧ p' ⊆ p ∧
      waiting s p = waiting s p' ++ [s.block x] := by
  obtain ⟨_,_,p',next,sub,_⟩ := a.climb m bank ok
  refine ⟨p',next,sub,?_⟩
  obtain ⟨w,old⟩ := ok.2.2
  have known := entered old (a.chain w.walks) m (a.away x m)
  obtain ⟨mb,un⟩ := mem_waiting.mp (a.group w.walks old ok.1.2.2.fixed m)
  obtain ⟨b,path⟩ := a.cut
  obtain ⟨l,cut⟩ := ok.1.1.entry.path _ a.label _ ⟨known,un⟩
    (show s.block x ∈ s.path x by rw [path]; simp [mb])
  have none := walk_tail w a.label cut
  obtain ⟨d,eq⟩ := next.cut
  change s.path x = s.path (jump s x) ++ s.block x :: l at cut
  rw [eq,List.append_assoc,List.cons_append] at cut
  have nd := w.simple _ a.label
  have r : suffix (s.path x) u = p := by rw [path] at nd ⊢; exact suffix_of_simple nd
  rw [cut] at nd r
  rw [suffix_of_simple nd] at r
  simp [← r,waiting,un,show l.filter (fun z => !s.labeled z) = [] from none]

end UMP.HI.Config

namespace UMP.UnitSearch
open HI HI.Config

/-- The columns are direct references to the current class directory,
the predecessor array and the two columns of stored keys. -/
structure Guide (V : Type) where
  block : V → V
  parent : V → V
  level : V → ℕ
  stamp : V → ℕ

structure Arms (V : Type) where
  left : V
  right : V
  high : List V
  low : List V

variable {V F : Type}

/-- The block name and its predecessor are both cached. -/
def Guide.prev (g : Guide V) (x : V) := g.parent (g.block x)

variable [DecidableEq V]

def Guide.earlier (g : Guide V) (x y : V) :=
  decide (g.level x < g.level y) ||
    (g.level x == g.level y && decide (g.stamp x < g.stamp y))

def Guide.dir (g : Guide V) (x y : V) :=
  g.earlier (g.prev x) (g.prev y) || (g.block (g.prev x) == g.block x)

/-- Count all address calculations, reads and comparisons, stack pushes,
and control transfers in each hop. -/
def ascend (g : Guide V) : ℕ → V → V → List V → List V → Arms V × ℕ
  | 0, x, y, a, b => (⟨x,y,a,b⟩,8)
  | i+1, x, y, a, b =>
    if g.block x = g.block y then (⟨x,y,a,b⟩,40)
    else
      let t := if g.dir x y then ascend g i x (g.prev y) a (g.block y :: b)
        else ascend g i (g.prev x) y (g.block x :: a) b
      (t.1, 200 + t.2)

variable {s : State V F} {c : Config V} {g : Guide V}
    {x y u v : V} {p q : List V}

structure Guides (g : Guide V) (c : Config V) (s : State V F) : Prop where
  block : g.block = s.block
  prev : ∀ x, s.labeled x = true → g.prev x = jump s x
  dir : ∀ x y, s.labeled x = true → s.labeled y = true → g.dir x y = c.moveRight s x y

omit [DecidableEq V] in
theorem finish (a : ToJoint s u x p) (b : ToJoint s v y q)
    (w : Walks s) (same : s.block u = s.block v)
    (apart : ∀ i ∈ p, ∀ j ∈ q, s.block i ≠ s.block j)
    (done : s.block x = s.block y) : (p = [] ∧ x = u) ∧ (q = [] ∧ y = v) := by
  rcases a.endpt w with e|hx <;> rcases b.endpt w with d|hy
  · exact ⟨e,d⟩
  · exact (b.away y hy (same.symm.trans ((congrArg s.block e.2.symm).trans done))).elim
  · exact (a.away x hx (same.trans ((congrArg s.block d.2.symm).trans done.symm))).elim
  · exact (apart x hx y hy done).elim

variable [Field F] [Fintype V] [DecidableEq F]

theorem ascend_spec (bank : c.Bank) (ok : c.ChartSource s) (read : Guides g c s)
    (lu : s.labeled u = true) (lv : s.labeled v = true)
    (same : s.block u = s.block v) (i : ℕ)
    (a : ToJoint s u x p) (b : ToJoint s v y q)
    (apart : ∀ z ∈ p, ∀ w ∈ q, s.block z ≠ s.block w)
    (fuel : (waiting s p).length + (waiting s q).length ≤ i) (l r : List V) :
    let t := ascend g i x y l r
    t.1 = ⟨u,v,waiting s p ++ l,waiting s q ++ r⟩ ∧
      t.2 ≤ 40 + 200*((waiting s p).length + (waiting s q).length) := by
  induction i generalizing x y p q l r with
  | zero =>
    have done : s.block x = s.block y := by
      by_contra diff
      obtain ⟨hi,lo⟩ := pushRight bank ok a b lu lv same diff
      cases dir : c.moveRight s x y with
      | true =>
        obtain ⟨_,_,_,eq⟩ := b.take (hi dir) bank ok
        simp [eq] at fuel
      | false =>
        obtain ⟨_,_,_,eq⟩ := a.take (lo dir) bank ok
        simp [eq] at fuel
    obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := finish a b ok.2.2.1.walks same apart done
    simp [ascend,waiting]
  | succ i ih =>
    dsimp only [ascend]
    rw [read.block,read.dir x y a.label b.label,read.prev x a.label,read.prev y b.label]
    by_cases done : s.block x = s.block y
    · obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := finish a b ok.2.2.1.walks same apart done
      simp [done,waiting]
    rw [ite_eq_right done]
    obtain ⟨hi,lo⟩ := pushRight bank ok a b lu lv same done
    cases dir : c.moveRight s x y with
    | true =>
      obtain ⟨q',next,sub,eq⟩ := b.take (hi dir) bank ok
      rw [eq,List.length_append,List.length_singleton] at fuel
      obtain ⟨ret,cost⟩ := ih a next (fun z h w m => apart z h w (sub m)) (by omega)
        l (s.block y :: r)
      simp only [ite_true,ret,eq,List.append_assoc,List.singleton_append,List.length_append,
        List.length_singleton,true_and]
      omega
    | false =>
      obtain ⟨p',next,sub,eq⟩ := a.take (lo dir) bank ok
      rw [eq,List.length_append,List.length_singleton] at fuel
      obtain ⟨ret,cost⟩ := ih next b (fun z h w m => apart z (sub h) w m) (by omega)
        (s.block x :: l) r
      simp only [Bool.false_eq_true,ite_false,ret,eq,List.append_assoc,List.singleton_append,
        List.length_append,List.length_singleton,true_and]
      omega

end UMP.UnitSearch

namespace UMP.UnitSearch
open HI HI.Config

variable {V F : Type} {s : State V F} {c : Config V}
    {x y z : V} {f : Fork V} {g : Guide V}

structure Joint (s : State V F) (x y : V) (f : Fork V) : Prop where
  same : s.block f.left = s.block f.right
  left : ToJoint s f.left x f.high
  right : ToJoint s f.right y f.low
  apart : ∀ i ∈ f.high, ∀ j ∈ f.low, s.block i ≠ s.block j

variable [DecidableEq V]

theorem joint (forest : Forest s) (lx : s.labeled x = true)
    (ly : s.labeled y = true) (found : s.fork x y = some f) : Joint s x y f := by
  have px := forest.simple _ lx
  have py := forest.simple _ ly
  obtain ⟨same,⟨a,p,ep,miss⟩,⟨b,q,eq,_⟩,hi,lo⟩ := s.fork_spec found
  have hp : f.high = p := by
    rw [ep] at px hi
    exact hi.trans (suffix_of_simple px)
  have hq : f.low = q := by
    rw [eq] at py lo
    exact lo.trans (suffix_of_simple py)
  refine ⟨same,⟨lx,⟨a,by rw [hp,ep]⟩,fun w m e =>
      fork_misses found px py e.symm (List.mem_append_left _ m)⟩,
    ⟨ly,⟨b,by rw [hq,eq]⟩,fun w m e =>
      fork_misses found px py (same.trans e).symm (List.mem_append_right _ m)⟩,?_⟩
  intro i mi j mj e
  have yes : s.meets i y = true :=
    List.any_eq_true.mpr ⟨j,tail_sub (lo ▸ mj),beq_iff_eq.mpr e⟩
  exact Bool.noConfusion (yes.symm.trans (miss i (hp ▸ mi)))

omit [DecidableEq V] in
theorem Joint.simple (h : Joint s x y f) (forest : Forest s) :
    (waiting s f.arms).Nodup := by
  obtain ⟨a,hi⟩ := h.left.cut
  obtain ⟨b,lo⟩ := h.right.cut
  have px := forest.simple _ h.left.label
  have py := forest.simple _ h.right.label
  rw [hi] at px
  rw [lo] at py
  refine List.Nodup.filter _ (List.nodup_append.mpr ⟨(List.nodup_append.mp px).2.1.tail,
    (List.nodup_append.mp py).2.1.tail,?_⟩)
  exact fun i mi j mj e => h.apart i mi j mj (congrArg _ e)

def Arms.arr (a : Arms V) := a.high ++ a.low

def Arms.groups (a : Arms V) (block : V → V) :=
  if a.left = a.right then a.arr else block a.left :: a.arr

def traceArms (s : State V F) (f : Fork V) : Arms V :=
  ⟨f.left,f.right,waiting s f.high,waiting s f.low⟩

omit [DecidableEq V] in
@[simp] theorem traceArr (s : State V F) (f : Fork V) :
    (traceArms s f).arr = waiting s f.arms := by
  simp [traceArms,Arms.arr,waiting,Fork.arms]

theorem Joint.touched (h : Joint s x y f) (w : Walks s) (old : Origins s)
    (fixed : ∀ z, s.block (s.block z) = s.block z)
    (z : V) : s.block z ∈ (traceArms s f).groups s.block ↔ f.inside s z = true := by
  have iff : s.block z ∈ waiting s f.arms ↔ ∃ i ∈ f.arms, s.block z = s.block i := by
    constructor
    · intro m
      exact ⟨_,(mem_waiting.mp m).1,(fixed z).symm⟩
    · rintro ⟨i,m,e⟩
      rw [e,Fork.arms,waiting,List.filter_append]
      rcases List.mem_append.mp m with a|a
      · exact List.mem_append_left _ (h.left.group w old fixed a)
      · exact List.mem_append_right _ (h.right.group w old fixed a)
  simp only [Arms.groups,Fork.inside,List.any_eq_true,beq_iff_eq,Fork.seeds,
    traceArr,show (traceArms s f).left = f.left from rfl,
    show (traceArms s f).right = f.right from rfl]
  split <;> simp [iff]

variable [Field F] [Fintype V] [DecidableEq F]

theorem collect (bank : c.Bank) (ok : c.ChartSource s) (read : Guides g c s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f) :
    let t := ascend g (Fintype.card V) x y [] []
    t.1 = traceArms s f ∧ t.2 ≤ 40 + 200*(waiting s f.arms).length := by
  have forest := ok.2.2.1
  have a := joint forest lx ly found
  have len : (waiting s f.arms).length = (waiting s f.high).length + (waiting s f.low).length :=
    by simp [waiting,Fork.arms]
  have le : (waiting s f.arms).length ≤ Fintype.card V :=
    (List.toFinset_card_of_nodup (a.simple forest)) ▸ Finset.card_le_univ _
  obtain ⟨eq,cost⟩ := ascend_spec bank ok read (forest.tracked.exits.last found)
    (forest.tracked.exits.right found) a.same (Fintype.card V) a.left a.right a.apart
    (len ▸ le) [] []
  simp only [List.append_nil] at eq
  exact ⟨eq,len.symm ▸ cost⟩

end UMP.UnitSearch
