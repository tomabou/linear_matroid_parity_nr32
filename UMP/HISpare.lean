import UMP.HICredit

/-!
# Unused names stay isolated

A column outside the current pivot never acquires its first contact
from elimination. The only new labels in a blossom are its tip and
the vertices on the two strict arms.
-/

namespace UMP.HI.Config
variable {V F : Type} [Field F] {c : Config V} {s t : State V F}
    {k i j h : ℕ} {x y z u : V} {d : Step2 V} {f : Fork V}

/-- Only indices up to the number of original endpoints matter. -/
structure Bank (c : Config V) : Prop where
  row : ∀ i b, c.base (c.reserve i b) = b
  dummy : ∀ i b, c.real (c.reserve i b) = false
  outside : ∀ i b, c.reserve i b ∉ c.input
  separate : ∀ i j, i < j → j ≤ c.input.length → ∀ b e, c.reserve j b ≠ c.reserve i e

structure Isolated (s : State V F) (z : V) : Prop where
  free : s.known z = false
  spare : s.labeled z = false
  clean : ∀ v, ¬Adj s.A z v

variable [DecidableEq V]

structure Supply (c : Config V) (s : State V F) : Prop where
  credit : c.Credit s
  unused : ∀ i, s.used ≤ i → i ≤ c.input.length → ∀ b, Isolated s (c.reserve i b)

theorem Supply.space (h : c.Supply s) (bank : c.Bank) : c.Space s :=
  let a := h.unused _ le_rfl h.credit.limit
  ⟨bank.row _,fun b => (a b).free,fun b => (a b).clean,fun b => (a b).spare,bank.dummy _⟩

theorem Supply.start (c : Config V) (A : V → V → F)
    (roots : ∀ i b, c.reserve i b ∉ c.roots)
    (empty : ∀ i b v, ¬Adj A (c.reserve i b) v) : c.Supply (c.start A) :=
  ⟨.start _ _,fun i _ _ b => ⟨rfl,by simp [Config.start,roots],empty i b⟩⟩

omit [Field F] in
theorem Bank.old (bank : c.Bank) (lt : s.used < i) (le : i ≤ c.input.length)
    {b : Bool} {mask : V → Bool} :
    (c.make s u y mask).old (c.reserve i b) :=
  ⟨bank.separate _ _ lt le _ _,bank.separate _ _ lt le _ _⟩

theorem Isolated.after (a : Isolated s z) (valid : d.Valid c.base s.A)
    (old : d.old z) (v : V) : ¬Adj (d.after s.A) z v := by
  intro e
  obtain ⟨w,hw⟩ := pivot_support valid old e
  exact a.clean w hw

variable [Fintype V] [DecidableEq F]

theorem Supply.grow (a : c.Supply s) (bank : c.Bank) (core : c.Core s)
    (slot : c.model.vl s k i = some u) (inp : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) (edge : c.model.edge s u y = true)
    (ne : c.mate y ≠ y) (flag : Bool) :
    let t := c.discover s k u y flag
    c.Supply t ∧ (c.inputBlocks t).card < (c.inputBlocks s).card := by
  have sp := a.space bank
  obtain ⟨p,hm,_⟩ := core.virgin inp un
  obtain ⟨credit,drop⟩ := a.credit.grow (u := u) (k := k) core sp inp un ne flag
  refine ⟨⟨credit,?_⟩,drop⟩
  intro l used le b
  let z := c.reserve l b
  have hy : z ≠ y := fun e => bank.outside l b (show z ∈ c.input by rw [e]; exact List.mem_of_getElem? inp)
  have hy' : z ≠ c.mate y := fun e => bank.outside l b (show z ∈ c.input by rw [e]; exact hm)
  change Isolated _ z
  cases flag with
  | false =>
    have prior : Isolated s z := a.unused _ used le b
    refine ⟨?_,?_,prior.clean⟩ <;>
      simp [discover,lower,prepare,pair,prior.free,prior.spare,hy,hy']
  | true =>
    let d := c.make s u y (c.pair y)
    have lt : s.used < l := used
    have old : d.old z := bank.old lt le
    have prior : Isolated s z := a.unused _ lt.le le b
    have valid := core.instant_valid sp p slot edge
    refine ⟨?_,?_,prior.after valid old⟩
    · change (s.known z || c.pair y z || z == d.bud || z == d.tip) = false
      simp [pair,hy,hy',prior.free,old.1,old.2]
    · change (s.labeled z || z == d.tip || z == c.mate y || (z == y && true)) = false
      simp [prior.spare,old.2,hy,hy']

theorem Supply.blossom (a : c.Supply s) (bank : c.Bank) (core : c.Core s)
    (shape : c.Geometry s x y) (high : c.model.vl s h i = some x)
    (hit : c.model.edge s x y = true) (sep : c.model.separate s x y = true) (k : ℕ) :
    let t := c.merge s k x y
    c.Supply t ∧ (c.inputBlocks t).card < (c.inputBlocks s).card := by
  have sp := a.space bank
  obtain ⟨credit,drop⟩ := a.credit.blossom core sp shape high hit sep k
  refine ⟨⟨credit,?_⟩,drop⟩
  intro l used le b
  let z := c.reserve l b
  obtain ⟨f,found,r,branch⟩ := shape.found
  have miss (prior : Isolated s z) : z ∉ f.arms :=
    fun mem => Bool.noConfusion (prior.free.symm.trans (r.known _ (f.contains s mem)))
  change Isolated (c.merge s k x y) z
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found] at used ⊢
    let d := c.step s f g
    have lt : s.used < l := used
    have old : d.old z := bank.old lt le
    have prior : Isolated s z := a.unused _ lt.le le b
    refine ⟨?_,?_,prior.after (m.valid core sp) old⟩
    · change (s.known z || z == d.bud || z == d.tip) = false
      simp [prior.free,old.1,old.2]
    · change (s.labeled z || z == d.tip || ((s.pivot d).batch c f).contains z) = false
      simp [prior.spare,old.2,State.batch_mem,miss prior]
  · rw [reuse_eq eq found] at used ⊢
    have prior : Isolated s z := a.unused _ used le b
    refine ⟨prior.free,?_,prior.clean⟩
    simp [reuse,State.join,State.install,State.batch_mem,miss prior,prior.spare]

end UMP.HI.Config
