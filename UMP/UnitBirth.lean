import UMP.UnitArmLists
import UMP.UnitSort

/-!
# Maintaining the order actually observed by HI

The only position reads are for parents of waiting names and for roots.
A slot may become such a parent in a grow. Inserting a tip shifts absolute
positions, but does not change comparisons on this set. New entries are
stamped by one pass over the incoming batch. The radix is never multiplied
into a key at run time.
-/

namespace UMP.UnitSearch
open HI HI.Config

variable {V F X : Type} {c : Config V} {s t : State V F} {x y z : V}

/-- The three possible sources of an observed name. -/
inductive Seen (s : State V F) : V → Prop
  | root (x : V) : s.known x = false → s.labeled x = true → Seen s x
  | slot {i j : ℕ} {x : V} : s.vl.read i j = some x → Seen s x
  | via (z : V) : Pending s z → Seen s (s.parent z)

structure Stamps (st : V → ℕ) (s : State V F) : Prop where
  bound : ∀ x, Seen s x → st x < s.bound
  order : ∀ x y, Seen s x → Seen s y → (st x ≤ st y ↔ s.pos x ≤ s.pos y)

variable [DecidableEq V]

/-- A completed column. The structure keeps the write loop outside
the binders for subsequent probes, including in compiled evaluations. -/
structure StoredCol (V X : Type) where
  get : V → X

def fillCol (a f : V → X) : List V → StoredCol V X
  | [] => ⟨a⟩
  | x::xs => fillCol (Function.update a x (f x)) f xs

/-- Point writes, once per occurrence. Callback arguments in the
closed procedure are fixed record constructors or constants. -/
@[macro_inline] def put (a : V → X) (f : V → X) (xs : List V) : V → X :=
  (fillCol a f xs).get

theorem put_cons (a f : V → X) (b : V) (l : List V) :
    put a f (b :: l) = put (Function.update a b (f b)) f l := rfl

theorem put_eq (a : V → X) (f : V → X) (xs : List V) (x : V) :
    put a f xs x = if x ∈ xs then f x else a x := by
  induction xs generalizing a with
  | nil => simp [put,fillCol]
  | cons b l ih =>
    rw [put_cons,ih]
    by_cases h : x = b
    · subst x; simp
    · simp [h]

@[macro_inline] def mark (xs : List V) := put (fun _ => false) (fun _ => true) xs

@[simp] theorem mark_eq (xs : List V) (z : V) : mark xs z = decide (z ∈ xs) := by
  simp [mark,put_eq]

/-- The workspace used for a mask is cleared by the same list before
reuse, so only one initialization is needed in the whole search. -/
theorem clear_mark (xs : List V) :
    put (mark xs) (fun _ => false) xs = fun _ => false := by
  funext z
  simp [put_eq]

@[macro_inline] def number (st : V → ℕ) (b : ℕ) (l : List V) : V → ℕ :=
  (l.foldl (fun (z : (V → ℕ) × ℕ) x => (Function.update z.1 x z.2,z.2+1)) (st,b)).1

theorem number_cons (st : V → ℕ) (b : ℕ) (x : V) (l : List V) :
    number st b (x :: l) = number (Function.update st x b) (b+1) l := rfl

theorem number_eq (st : V → ℕ) (b : ℕ) {l : List V} (nd : l.Nodup) (x : V) :
    number st b l x = if x ∈ l then b + l.idxOf x else st x := by
  induction l generalizing st b with
  | nil => simp [number]
  | cons y l ih =>
    rw [number_cons,ih _ _ nd.tail]
    by_cases e : x = y
    · subst y
      simp [(List.nodup_cons.mp nd).1]
    · simp [e,List.idxOf_cons_ne l (Ne.symm e),add_assoc,add_comm 1]

variable {st : V → ℕ} {l : List V} {b : ℕ}

theorem Stamps.start (c : Config V) (A : V → V → F) (nd : c.roots.Nodup) :
    Stamps (number (fun _ => 0) 0 c.roots) (c.start A) := by
  have live (z) (h : Seen (c.start A) z) : z ∈ c.roots := by
    cases h with
    | root _ _ hz => exact of_decide_eq_true hz
    | via u p => exact Bool.noConfusion p.1
    | @slot i j y r =>
      have m := VL.member r
      simp only [Config.start,VL.init] at m
      split at m <;> simp_all
  constructor
  · intro z hz
    simp [number_eq _ _ nd,live z hz,Config.start,List.idxOf_lt_length_of_mem (live z hz)]
  · intro x y hx hy
    simp [number_eq _ _ nd,live x hx,live y hy,Config.start]

/-- All old labels precede the new batch, including the case where
an extra place was consumed by a new tip. -/
theorem Stamps.next (h : Stamps st s) (nd : l.Nodup) (hb : s.bound ≤ b)
    (bt : t.bound = b + l.length)
    (new : ∀ z ∈ l, t.pos z = b + l.idxOf z)
    (prior : ∀ z, Seen t z → z ∉ l → Seen s z ∧ t.pos z < b)
    (keep : ∀ x y, Seen t x → Seen t y → x ∉ l → y ∉ l →
      (t.pos x ≤ t.pos y ↔ s.pos x ≤ s.pos y)) :
    Stamps (number st b l) t := by
  constructor
  · intro z hz
    rw [number_eq _ _ nd,bt]
    split
    · next m => exact Nat.add_lt_add_left (List.idxOf_lt_length_of_mem m) _
    · next m =>
      have := h.bound z (prior z hz m).1
      omega
  · intro x y hx hy
    rw [number_eq _ _ nd,number_eq _ _ nd]
    split_ifs with mx my my
    · rw [new _ mx,new _ my]
    · have a := prior y hy my
      have := h.bound _ a.1
      rw [new _ mx]
      omega
    · have a := prior x hx mx
      have := h.bound _ a.1
      rw [new _ my]
      omega
    · rw [keep _ _ hx hy mx my]
      exact h.order _ _ (prior _ hx mx).1 (prior _ hy my).1

variable [Field F] [Fintype V] [DecidableEq F]

theorem Seen.label (h : Seen s x) (a : c.Core s) : s.labeled x = true := by
  cases h with
  | root _ _ l => exact l
  | slot p => exact (a.ord.slots _ _ _ p).1
  | via _ p => exact a.ord.pred _ p.1

theorem seen_prev (ok : c.ChartSource s) (bank : c.Bank) (lx : s.labeled x = true) :
    Seen s (jump s x) ∧ (s.known (s.block x) = false ∨ s.labeled (s.block x) = false) := by
  have loc := bank.beforeChart.table s ⟨ok,ok.2.2.1.tracked.table⟩
  cases e : s.known x with
  | false =>
    rw [jump,loc.fixed _ e,ok.2.2.2.root _ e]
    exact ⟨.root _ e lx,.inl e⟩
  | true =>
    have a := loc.blockKnown e
    have b := ok.2.2.2.name _ a (ok.1.2.2.fixed _)
    exact ⟨.via _ ⟨a,b⟩,.inr b⟩

structure Reading (g : Guide V) (c : Config V) (s : State V F) : Prop where
  block : g.block = s.block
  parent : ∀ z, s.known z = false ∨ s.labeled z = false → g.parent z = s.parent z
  height : ∀ z, s.labeled z = true → g.level z = c.height s z
  stamp : Stamps g.stamp s

variable {g : Guide V}

theorem Reading.earlier (r : Reading g c s) (a : c.Local s)
    (hx : Seen s x) (hy : Seen s y) :
    g.earlier x y = decide (c.rank s x < c.rank s y) := by
  have lx := hx.label a.toCore
  have ly := hy.label a.toCore
  apply Bool.eq_iff_iff.mpr
  simp only [Guide.earlier,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
    r.height _ lx,r.height _ ly]
  rw [← not_le (a := c.rank s y),← not_le (a := g.stamp y),r.stamp.order _ _ hy hx,
    rank_le (a.budget _ ly).le (a.budget _ lx).le]
  omega

theorem Reading.guides (r : Reading g c s) (ok : c.ChartSource s)
    (bank : c.Bank) : Guides g c s := by
  have eq (x) (lx : s.labeled x = true) : g.prev x = jump s x := by
    rw [Guide.prev,r.block,r.parent _ (seen_prev ok bank lx).2,jump]
  refine ⟨r.block,eq,?_⟩
  intro x y lx ly
  have a := bank.beforeChart.table s ⟨ok,ok.2.2.1.tracked.table⟩
  rw [Guide.dir,eq x lx,eq y ly,r.block,r.earlier a (seen_prev ok bank lx).1
    (seen_prev ok bank ly).1]
  rfl

end UMP.UnitSearch
