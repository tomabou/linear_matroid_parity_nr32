import UMP.UnitSearchFront

/-!
# The non-numerical columns of the HI scan

One desk is threaded through a search. Packed slots, membership marks
and direct-address columns have independent write streams. A tip receives
the trail of its anchor. Only a bud needs a new predecessor. Parents of
vertices which cease to be pending are no longer read.
-/

namespace UMP.UnitSearch
open HI HI.Config UnitClasses

structure Desk (V : Type) where
  seen : V → Bool
  lit : V → Bool
  dead : V → Bool
  par : V → V
  word : V → Trail V
  age : V → ℕ
  time : ℕ
  used : ℕ
  queue : Tape V
  dir : Dir V
  born : V → Option ℕ

variable {V F : Type} {p : Desk V} {s t : State V F} {c : Config V} {d : Step2 V}

namespace Desk

def guide (p : Desk V) : Guide V :=
  ⟨p.dir.name,p.par,fun x => (p.word x).level,p.age⟩

variable [DecidableEq V]

def start (c : Config V) : Desk V :=
  ⟨fun _ => false,mark c.roots,fun _ => false,id,root,
    number (fun _ => 0) 0 c.roots,c.roots.length,0,Tape.start c.roots,init V,fun _ => none⟩

def prepare (p : Desk V) (u y z : V) : Desk V :=
  {p with
    seen := put p.seen (fun _ => true) [y,z]
    par := Function.update p.par y u}

def make (p : Desk V) (c : Config V) (u g : V) (mask : V → Bool) : Step2 V :=
  let t := c.reserve p.used (c.base u)
  let b := c.reserve p.used (!c.base u)
  ⟨u,g,b,t,fun x => mask x || x == b || x == t,c.base u⟩

def pivot (p : Desk V) (d : Step2 V) : Desk V :=
  {p with
    seen := put p.seen (fun _ => true) [d.bud,d.tip]
    lit := Function.update p.lit d.tip true
    dead := Function.update p.dead d.g true
    par := Function.update p.par d.bud d.c
    word := Function.update p.word d.tip (p.word d.c)
    time := p.time+1
    used := p.used+1}

def assign (p : Desk V) (l active : List V) (f : V → Trail V) : Desk V :=
  let paths := put p.word f l
  {p with
    lit := put p.lit (fun _ => true) l
    word := paths
    age := number p.age p.time l
    time := p.time + l.length
    queue := Tape.emit (fun z => (paths z).level) active p.queue}

/-- The assignment is made by a single traversal followed by a
traversal of the active records. In particular the turn is computed
just once for every newly labeled vertex. -/
def install (p : Desk V) (l : List V) (f : V → Trail V) : Desk V :=
  p.assign l (l.filter fun z => !p.dead z) f

def record (p : Desk V) (b : V) (k : ℕ) : Desk V :=
  {p with born := Function.update p.born b (some k)}

def clear (p : Desk V) (b : V) (l : List V) : Desk V × ℕ :=
  let w := Dir.fuse b l p.dir
  ({p with dir := w.1},w.2)

end Desk

/-- The metadata common to initial, pivoted and installed states. -/
structure Fields (p : Desk V) (c : Config V) (s : State V F) : Prop where
  seen : p.seen = s.known
  lit : p.lit = s.labeled
  dead : p.dead = s.retired
  time : p.time = s.bound
  used : p.used = s.used
  queue : p.queue = Tape.tape s.vl
  word : ∀ z, s.labeled z = true → p.word z = trail c (s.path z)

def Pred (p : Desk V) (s : State V F) :=
  ∀ z, s.known z = false ∨ s.labeled z = false → p.par z = s.parent z

variable [DecidableEq V] [Fintype V]

structure Fits (p : Desk V) (c : Config V) (s : State V F) : Prop extends Fields p c s where
  pred : Pred p s
  clock : Stamps p.age s
  good : p.dir.Good
  names : p.dir.name = s.block
  front : Front p.born s

omit [DecidableEq V] [Fintype V] in
theorem Fields.height (h : Fields p c s) (z : V) (l : s.labeled z = true) :
    p.guide.level z = c.height s z := by
  change (p.word z).level = _
  rw [h.word z l]
  rfl

theorem Fits.reading (h : Fits p c s) : Reading p.guide c s :=
  ⟨h.names,h.pred,h.height,h.clock⟩

theorem Fits.start (A : V → V → F) (nd : c.roots.Nodup) (roots : ∀ x ∈ c.roots, c.real x = false) :
    Fits (Desk.start c) c (c.start A) := by
  refine ⟨⟨rfl,?_,rfl,rfl,rfl,Tape.start_eq _,?_⟩,fun _ _ => rfl,Stamps.start c _ nd,
    Dir.good_init,rfl,Front.start _ _⟩
  · funext z; exact mark_eq _ _
  · intro z hz
    have mem := of_decide_eq_true (show decide (z ∈ c.roots) = true from hz)
    simp [Desk.start,Config.start,mem,trail,root,roots z mem,Path.level,Path.mass]

omit [Fintype V] in
theorem Fields.prepare (h : Fields p c s) (u y : V) :
    Fields (p.prepare u y (c.mate y)) c (c.prepare s u y) := by
  refine ⟨?_,h.lit,h.dead,h.time,h.used,h.queue,h.word⟩
  funext z
  simp [Desk.prepare,put_eq,Config.prepare,pair,h.seen]
  apply Bool.eq_iff_iff.mpr; simp; tauto

omit [Fintype V] in
theorem Fields.make (h : Fields p c s) (u y : V) (m : V → Bool) :
    p.make c u y m = c.make s u y m := by
  rw [Desk.make,h.used]
  rfl

omit [Fintype V] in
theorem Fields.assign {l active : List V} {f : V → Trail V} {q : V → List V}
    (h : Fields p c s) (sub : active ⊆ l)
    (eq : ∀ z ∈ l, f z = trail c (q z))
    (seen : t.known = s.known) (lit : ∀ z, t.labeled z = (s.labeled z || l.contains z))
    (dead : t.retired = s.retired) (time : t.bound = s.bound + l.length)
    (used : t.used = s.used) (vl : t.vl = s.vl.assign active c.real q)
    (paths : ∀ z, t.path z = if z ∈ l then q z else s.path z) :
    Fields (p.assign l active f) c t := by
  refine ⟨h.seen.trans seen.symm,?_,h.dead.trans dead.symm,?_,h.used.trans used.symm,?_,?_⟩
  · funext z
    simp only [Desk.assign,put_eq,lit,h.lit]
    by_cases m : z ∈ l <;> simp [m]
  · simp [Desk.assign,h.time,time]
  · simp only [Desk.assign,vl,h.queue]
    apply Tape.assign
    intro z hz
    rw [put_eq,ite_eq_left (sub hz)]
    exact eq z (sub hz)
  · intro z hz
    simp only [Desk.assign,put_eq,paths]
    by_cases m : z ∈ l
    · simpa only [ite_eq_left m] using eq z m
    · rw [ite_eq_right m,ite_eq_right m]
      exact h.word _ (by simpa [lit,m] using hz)

omit [Fintype V] in
theorem Fields.install (h : Fields p c s) (l : List V) (f : V → Trail V)
    (q : V → List V) (r : Option (V × V)) (eq : ∀ z ∈ l, f z = trail c (q z)) :
    Fields (p.install l f) c (s.install c l q r) := by
  simp only [Desk.install,h.dead]
  exact h.assign (fun _ hz => (List.mem_filter.mp hz).1) eq rfl (fun _ => rfl) rfl rfl rfl rfl
    (fun _ => rfl)

omit [Fintype V] in
theorem Fields.register (h : Fields p c s) (k : ℕ) (m : V → Bool) (b v : V)
    [Fintype V] : Fields (p.record b k) c (s.join k m b v) :=
  ⟨h.seen,h.lit,h.dead,h.time,h.used,h.queue,h.word⟩

omit [Fintype V] in
theorem Fields.pivot [Field F] (h : Fields p c s) (sp : c.Splice s d)
    (walk : Config.Walks s) : Fields (p.pivot d) c (s.pivot d) := by
  refine ⟨?_,?_,?_,congrArg (·+1) h.time,congrArg (·+1) h.used,h.queue,?_⟩
  · funext z
    simp [Desk.pivot,put_eq,State.pivot,h.seen]
    apply Bool.eq_iff_iff.mpr; simp; tauto
  · funext z
    by_cases e : z = d.tip <;> simp [Desk.pivot,State.pivot,h.lit,e]
  · funext z
    by_cases e : z = d.g <;> simp [Desk.pivot,State.pivot,h.dead,e]
  · intro z hz
    by_cases e : z = d.tip
    · subst z
      simp [Desk.pivot,State.pivot,State.liftPath,h.word _ sp.anchor,
        trail_skip (Walks.nonempty walk sp.anchor) sp.bud sp.tip]
    have l : s.labeled z = true := by simpa [State.pivot,e] using hz
    rw [trail_stable sp walk l]
    exact (Function.update_of_ne e _ _).trans (h.word _ l)

end UMP.UnitSearch
