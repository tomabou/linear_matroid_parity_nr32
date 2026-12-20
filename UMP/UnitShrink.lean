import UMP.UnitInstant

/-!
# A merger using only indexed observations and the two collected stacks

The old block marks are consumed by the numerical pivot before the
destructive coalescence. The marks on the high arm are used for turns.
Only incoming records are sorted, copied and appended to level queues.
-/
namespace UMP.UnitSearch
open HI HI.Config

variable {V F : Type} [DecidableEq V] {p q : Desk V} {s t w : State V F} {c : Config V}
    {f : Fork V} {x y b u v : V} {k a r : ℕ}

def Arms.mask (A : Arms V) (name : V → V) : V → Bool :=
  let bits := mark (A.groups name)
  fun z => bits (name z)

def paths (p : Desk V) (c : Config V) (x y : V) (A : Arms V) : V → Trail V :=
  let hi := mark A.high
  turn p.guide c.real hi (p.word x) (p.word y)

/-- The fee includes setup and clearing of the two masks, the turns,
all queue and timestamp writes, and the smaller-to-larger joins. -/
def assemble (p q : Desk V) (c : Config V) (k : ℕ) (x y b : V) (A : Arms V)
    (groups : List V) (op : Option (Step2 V × V)) (walk : ℕ) : Act V :=
  let l := sorted p.guide q.dead A
  let h := (q.install l.1 (paths p c x y A)).record b k
  let d := h.clear b groups
  let span := (p.word x).line.length + (p.word y).line.length
  ⟨d.1,op,walk + l.2 + d.2 + 1900 + (800 + 140*span)*l.1.length⟩

def shrinkAt (p : Desk V) (c : Config V) (k : ℕ) (x y : V) (A : Arms V)
    (walk : ℕ) : Act V :=
  let names := A.groups p.dir.name
  if A.left = A.right then
    match A.high.head? with
    | none => ⟨p,none,walk+80⟩
    | some g =>
      let d := p.make c A.left g (A.mask p.dir.name)
      assemble p (p.pivot d) c k x y d.bud A (d.bud :: d.tip :: names)
        (some (d,A.low.head?.getD g)) walk
  else assemble p p c k x y (p.dir.name A.left) A names none walk

def shrink (c : Config V) (size : ℕ) (p : Desk V) (k : ℕ) (x y : V) : Act V :=
  let z := ascend p.guide size x y [] []
  shrinkAt p c k x y z.1 z.2

theorem Joint.mask (j : Joint s x y f) (w : Config.Walks s) (o : Origins s)
    (fix : ∀ z, s.block (s.block z) = s.block z) :
    (traceArms s f).mask s.block = f.inside s := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [Arms.mask,mark_eq,decide_eq_true_eq]
  exact j.touched w o fix z

theorem Joint.groups (j : Joint s x y f) (w : Forest s) (o : Origins s)
    (fix : ∀ z, s.block (s.block z) = s.block z) (z : V) :
    (∃ i ∈ (traceArms s f).groups s.block, s.block z = s.block i) ↔ f.inside s z = true := by
  rw [← j.touched w.walks o fix]
  constructor
  · rintro ⟨i,m,e⟩
    rw [e]
    unfold Arms.groups at m ⊢
    rw [traceArr] at m ⊢
    split at m <;> rename_i cond
    · rw [ite_eq_left cond,w.tracked.names.waiting _ (mem_waiting.mp m).2]
      exact m
    · rw [ite_eq_right cond]
      rcases List.mem_cons.mp m with rfl|mi
      · rw [fix]; exact List.mem_cons_self
      · rw [w.tracked.names.waiting _ (mem_waiting.mp mi).2]
        exact List.mem_cons_of_mem _ mi
  · exact fun h => ⟨_,h,(fix z).symm⟩

omit [DecidableEq V] in
theorem Joint.positive (j : Joint s x y f) (w : Forest s) (o : Origins s)
    (fix : ∀ z, s.block (s.block z) = s.block z) (diff : s.block x ≠ s.block y) :
    0 < (waiting s f.arms).length := by
  have inhabited : ∃ z, z ∈ waiting s f.arms := by
    simp only [Fork.arms,waiting,List.filter_append]
    rcases j.left.endpt w.walks with hx|hx
    · rcases j.right.endpt w.walks with hy|hy
      · exact (diff (by rw [hx.2,hy.2,j.same])).elim
      exact ⟨_,List.mem_append_right _ (j.right.group w.walks o fix hy)⟩
    · exact ⟨_,List.mem_append_left _ (j.left.group w.walks o fix hx)⟩
  obtain ⟨z,m⟩ := inhabited
  exact List.length_pos_of_mem m

variable [Fintype V] [Field F] [DecidableEq F]

/-- Local data read once at a guarded fork. -/
structure Join (c : Config V) (s : State V F) (k : ℕ) (x y : V) (f : Fork V) : Prop where
  bank : c.Bank
  scan : c.MergeScan s k x y
  found : s.fork x y = some f

namespace Join
variable (h : Join c s k x y f)
include h

theorem ok : c.ChartSource s := h.scan.step.ready.good
theorem loc : c.Local s := h.bank.beforeChart.table s ⟨h.ok,h.ok.2.2.1.tracked.table⟩
theorem lx : s.labeled x = true := (h.scan.contacts h.bank).1
theorem ly : s.labeled y = true := (h.scan.contacts h.bank).2.1
theorem route : c.Route s x y f := (h.scan.found h.bank h.found).1
theorem joint : Joint s x y f := UnitSearch.joint h.ok.2.2.1 h.lx h.ly h.found

theorem separate : s.block x ≠ s.block y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sep,_⟩ := h.scan
  exact bne_iff_ne.mp sep

theorem fresh : 0 < (waiting s f.arms).length :=
  h.joint.positive h.ok.2.2.1 h.ok.2.2.2 h.ok.1.2.2.fixed h.separate

theorem span (rd : Fits p c s) :
    (p.word x).line.length + (p.word y).line.length = 4*k+2 := by
  obtain ⟨_,_,_,_,_,hh,_,_,hi,lo,_⟩ := h.scan
  rw [rd.length h.loc.toCore hi,rd.length h.loc.toCore lo]
  omega

theorem fields (rd : Fits p c s) (mid : Fields q c w) (turns : Bends c s w x y f)
    (order : EntryOrder c s w f) (b v : V) (m : V → Bool) (rt : Option (V × V)) :
    let fwd := paths p c x y (traceArms s f)
    let l := w.batch c f
    Fields ((q.install l fwd).record b k) c
      ((w.install c l (w.armsPath f x y) rt).join k
        m b v) := by
  apply Fields.register
  apply mid.install
  intro z hz
  have az : arrivals s f z :=
    mem_waiting.mp (order.arms ▸ (mem_waiting.mpr (State.batch_mem.mp hz) :
      z ∈ waiting w f.arms))
  simp only [paths,rd.word _ h.lx,rd.word _ h.ly]
  exact turns.turn h.loc.toCore h.ok.2.2.1.walks h.route rd.reading h.lx h.ly az

theorem rise (order : EntryOrder c s w f)
    (old : ∀ z, s.labeled z = true → t.labeled z = true)
    (add : ∀ z ∈ w.batch c f, t.labeled z = true) :
    count s + (waiting s f.arms).length ≤ count t := by
  apply count_add s t _ (h.joint.simple h.ok.2.2.1) old
  intro z m
  refine ⟨(mem_waiting.mp m).2,add z (State.batch_mem.mpr ?_)⟩
  rw [← order.arms] at m
  exact mem_waiting.mp m

end Join
end UMP.UnitSearch

namespace UMP.UnitSearch
open HI HI.Config
variable {V F : Type} [DecidableEq V] {p q : Desk V} {s t w : State V F} {c : Config V}
    {f : Fork V} {x y b : V} {k a r : ℕ}

private theorem fee {d count₀ count₁ h₀ h₁ j l w m : ℕ}
    (lim : k ≤ r) (pos : 0 < d) (rise : count₀ + d ≤ count₁)
    (walk : w ≤ 40 + 200*d) (sort : l ≤ 3 + d * (4+a*180))
    (groups : m ≤ d + 3) (fuse : j + 16*h₀ ≤ 1 + 28*m + 16*h₁) :
    w + l + j + 1900 + (800 + 140*(4*k+2))*d + (tariff r a * count₀ + 16*h₀) ≤
      tariff r a * count₁ + 16*h₁ := by
  have le := Nat.mul_le_mul_left (tariff r a) rise
  rw [Nat.mul_add] at le
  have work : w + l + 1900 + (800 + 140*(4*k+2))*d + (1+28*m) ≤ tariff r a*d := by
    unfold tariff
    nlinarith [Nat.mul_le_mul_right d lim]
  omega

variable [Fintype V] [Field F] [DecidableEq F]
namespace Join
theorem assemble_spec (h : Join c s k x y f) (rd : Fits p c s) (lim : k ≤ r)
    (cap : Fintype.card V ≤ 2^a) (mid : Fields q c w) (dir : q.dir = p.dir)
    (order : EntryOrder c s w f) (rise : count s + (waiting s f.arms).length ≤ count t)
    (bc : Change s t k) (b : V) (groups : List V)
    (n : groups.length ≤ (waiting s f.arms).length + 3)
    (op : Option (Step2 V × V)) {walk : ℕ} (bill : walk ≤ 40 + 200*(waiting s f.arms).length)
    (ok : let j := ((q.install (w.batch c f) (paths p c x y (traceArms s f))).record b k)
      Fits (j.clear b groups).1 c t ∧
        (j.clear b groups).2 + 16*j.dir.bank ≤ 1+28*groups.length + 16*(j.clear b groups).1.dir.bank) :
    Correct p c s t k r a (assemble p q c k x y b (traceArms s f) groups op walk) := by
  obtain ⟨sorted,budget⟩ := rd.reading.sorted h.bank h.ok h.found h.lx h.ly h.route
    order q.dead mid.dead cap
  have len : (w.batch c f).length = (waiting s f.arms).length := by
    unfold State.batch
    dsimp only
    rw [(List.mergeSort_perm _ _).length_eq]
    change (waiting w f.arms).dedup.length = _
    rw [order.arms,List.dedup_eq_self.mpr (h.joint.simple h.ok.2.2.1)]
  obtain ⟨fit,amt⟩ := ok
  dsimp only [assemble]
  rw [sorted,h.span rd,len]
  refine ⟨fit,bc,?_⟩
  apply fee lim h.fresh rise bill budget n
  rw [← dir]
  exact amt

theorem ascertain (h : Join c s k x y f) (rd : Fits p c s) :
    let z := ascend p.guide (Fintype.card V) x y [] []
    shrink c (Fintype.card V) p k x y = shrinkAt p c k x y (traceArms s f) z.2 ∧
      z.2 ≤ 40 + 200*(waiting s f.arms).length := by
  obtain ⟨eq,bill⟩ := collect h.bank h.ok (rd.reading.guides h.ok h.bank) h.lx h.ly h.found
  exact ⟨congrArg (fun a => shrinkAt p c k x y a _) eq,bill⟩

end Join
end UMP.UnitSearch
