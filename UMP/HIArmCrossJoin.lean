import UMP.HIArmCrossFrag

/-!
# Reassemble both arms in decreasing order of fragment endpoints

A separator belongs to the preceding fragment for bookkeeping, but it
may be adjacent to arbitrary vertices in the remainder. Only the parent
conditions of the following fragment are needed to protect that remainder.
The two arms do not have to alternate, and a retired exceptional vertex
is allowed if its neighbours are in its own fragment.
-/

namespace UMP.HI.Reverse
open Config Finset
variable {V F : Type} [DecidableEq V] [Field F]
    {t : State V F} {c : Config V} {x y z w u v a b : V} {U W : Finset V}

structure Piece (c : Config V) (t : State V F) (z : V) : Prop where
  tip : z ∈ t.frag z
  label : ∀ u ∈ t.frag z, t.labeled u = true
  cap : ∀ u ∈ t.frag z, c.rank t u ≤ c.rank t z ∨ ∀ v, Adj t.A u v → v ∈ t.frag z
  odd : Odd (t.frag z).toFinset.card
  inner : Rigid t ((t.frag z).toFinset.erase z)

/-- Lower bound on the parent of every vertex strictly after the separator. -/
def Later (c : Config V) (t : State V F) (z : V) (U : Finset V) :=
  ∀ v ∈ U, t.known v = true ∧ c.rank t z ≤ c.rank t (t.parent v) ∧
    (t.parent v = z → ¬Adj t.A z v)

structure PrependPiece (c : Config V) (t : State V F) (z a x : V) (U : Finset V) : Prop where
  piece : Piece c t z
  earlier : c.rank t z < c.rank t x
  apart : Disjoint (t.frag z).toFinset (insert a U)
  fresh : a ∉ U
  known : t.known a = true
  parent : t.parent a = z
  later : Later c t z U

inductive Segments (c : Config V) (t : State V F) : V → Finset V → Prop
  | last {x : V} (piece : Piece c t x) : Segments c t x (t.frag x).toFinset
  | cons {z a x : V} {U : Finset V} (head : PrependPiece c t z a x U) (tail : Segments c t x U) :
      Segments c t x ((t.frag z).toFinset ∪ insert a U)

/-- The statement supplied by the executed cursor. -/
def CrossOrder (c : Config V) (t : State V F) (x y : V) (U W : Finset V) :=
  ∀ u ∈ U, ∀ v ∈ W, t.labeled u = true → t.labeled v = true →
    c.rank t u ≤ c.rank t x → c.rank t v ≤ c.rank t y → Adj t.A u v → u = x ∧ v = y

omit [DecidableEq V] in
theorem CrossOrder.flip (h : CrossOrder c t x y U W) : CrossOrder c t y x W U :=
  fun _ mv _ mu lv lu rv ru e => (h _ mu _ mv lu lv ru rv e.symm).symm

theorem CrossOrder.drop (h : CrossOrder c t x y ((t.frag z).toFinset ∪ insert a U) W) :
    CrossOrder c t x y U W := fun _ m => h _ (mem_union_right _ (mem_insert_of_mem m))

theorem Piece.outside (p : Piece c t z) (m : u ∈ t.frag z) (n : v ∉ (t.frag z).toFinset)
    (e : Adj t.A u v) : c.rank t u ≤ c.rank t z :=
  (p.cap _ m).resolve_right fun bad => n (List.mem_toFinset.mpr (bad v e))

def Protected (c : Config V) (t : State V F) (z y : V) (W : Finset V) :=
  ∀ v ∈ W, (t.known v = true ∧ c.rank t z < c.rank t (t.parent v)) ∨
    (t.labeled v = true ∧ (c.rank t v ≤ c.rank t y ∨ ∀ u, Adj t.A v u → u ∈ W))

theorem Piece.protected_last (p : Piece c t y) : Protected c t z y (t.frag y).toFinset := by
  intro v m
  have mv := List.mem_toFinset.mp m
  exact .inr ⟨p.label _ mv,(p.cap _ mv).imp_right fun h _ e => List.mem_toFinset.mpr (h _ e)⟩

theorem PrependPiece.protected_cons (p : PrependPiece c t w b y W)
    (lt : c.rank t z < c.rank t w) :
    Protected c t z y ((t.frag w).toFinset ∪ insert b W) := by
  intro v m
  rcases mem_union.mp m with h|h
  · have mv := List.mem_toFinset.mp h
    exact .inr ⟨p.piece.label _ mv,(p.piece.cap _ mv).imp
      (fun le => le.trans p.earlier.le)
      (fun exc _ e => mem_union_left _ (List.mem_toFinset.mpr (exc _ e)))⟩
  rcases mem_insert.mp h with rfl|m
  · exact .inl ⟨p.known,by rwa [p.parent]⟩
  · exact .inl ⟨(p.later _ m).1,lt.trans_le (p.later _ m).2.1⟩

variable [Fintype V] [DecidableEq F]

theorem PrependPiece.attach (head : PrependPiece c t z a x U)
    (core : c.Core t) (d : Disjoint ((t.frag z).toFinset ∪ insert a U) W)
    (cross : CrossOrder c t x y ((t.frag z).toFinset ∪ insert a U) W)
    (high : Protected c t z y W) (rest : Rigid t (U ∪ W)) :
    Rigid t ((t.frag z).toFinset ∪ insert a U ∪ W) := by
  obtain ⟨d₁,d₂⟩ := disjoint_union_left.mp d
  obtain ⟨n,_⟩ := disjoint_insert_left.mp d₂
  have ex : ∀ v ∈ insert a (U ∪ W), v ∉ (t.frag z).toFinset := by
    intro v mv hv
    rw [← insert_union] at mv
    exact disjoint_left.mp (disjoint_union_right.mpr ⟨head.apart,d₁⟩) hv mv
  have p := head.piece
  rw [union_assoc,insert_union]
  refine Rigid.attach_frag core.bi p.tip (by simp [head.fresh,n])
    (by rw [← insert_union]; exact disjoint_union_right.mpr ⟨head.apart,d₁⟩)
    p.odd ?_ ?_ p.inner rest
  · intro u m e
    have lu := p.label u m
    have le : c.rank t (t.parent a) ≤ c.rank t u := core.ord.so1 _ _ head.known lu e.symm
    rw [head.parent] at le
    exact core.ord.unique _ _ lu (p.label _ p.tip)
      (le_antisymm (p.outside m (ex a (mem_insert_self _ _)) e) le)
  · intro u m v mv e
    have lu := p.label u m
    have ru := p.outside m (ex v (mem_insert_of_mem mv)) e
    have pred (kv : t.known v = true) : c.rank t (t.parent v) ≤ c.rank t u :=
      core.ord.so1 _ _ kv lu e.symm
    rcases mem_union.mp mv with l|r
    · obtain ⟨known,le,no⟩ := head.later _ l
      have e₁ := core.ord.unique _ _ lu (p.label _ p.tip)
        (le_antisymm ru (le.trans (pred known)))
      have e₂ := core.ord.unique _ _ (core.ord.pred _ known) (p.label _ p.tip)
        (le_antisymm ((pred known).trans ru) le)
      exact no e₂ (e₁ ▸ e)
    · rcases high _ r with ⟨kv,lt⟩|⟨lv,rv⟩
      · exact lt.not_ge ((pred kv).trans ru)
      have mu : u ∈ (t.frag z).toFinset ∪ insert a U := mem_union_left _ (List.mem_toFinset.mpr m)
      have le := rv.resolve_right fun exc => disjoint_left.mp d mu (exc _ e.symm)
      have lt := ru.trans_lt head.earlier
      exact lt.ne (congrArg (c.rank t) (cross _ mu _ r lu lv lt.le le e).1)

theorem Piece.close (p : Piece c t x) (q : Piece c t y) (core : c.Core t)
    (d : Disjoint (t.frag x).toFinset (t.frag y).toFinset)
    (cross : CrossOrder c t x y (t.frag x).toFinset (t.frag y).toFinset) :
    Rigid t ((t.frag x).toFinset ∪ (t.frag y).toFinset) := by
  refine Rigid.link core.bi d (List.mem_toFinset.mpr p.tip) (List.mem_toFinset.mpr q.tip)
    p.odd ?_ p.inner q.inner
  intro u mu v mv e
  have a := List.mem_toFinset.mp mu
  have b := List.mem_toFinset.mp mv
  exact cross _ mu _ mv (p.label _ a) (q.label _ b)
    (p.outside a (disjoint_left.mp d.symm mv) e)
    (q.outside b (disjoint_left.mp d mu) e.symm) e

theorem Segments.rigid (left : Segments c t x U) (right : Segments c t y W)
    (core : c.Core t) (d : Disjoint U W) (cross : CrossOrder c t x y U W) :
    Rigid t (U ∪ W) := by
  induction left generalizing W y with
  | last p =>
    induction right with
    | last q => exact p.close q core d cross
    | cons head tail ih =>
      rw [union_comm]
      refine head.attach core d.symm cross.flip p.protected_last ?_
      rw [union_comm]
      exact ih (disjoint_insert_right.mp (disjoint_union_right.mp d).2).2 cross.flip.drop.flip
  | @cons z a x U p l ih =>
    induction right with
    | last q =>
      exact p.attach core d cross q.protected_last
        (ih (.last q) (disjoint_insert_left.mp (disjoint_union_left.mp d).2).2 cross.drop)
    | @cons w b y W q r jh =>
      rcases lt_trichotomy (c.rank t z) (c.rank t w) with lt|eq|gt
      · exact p.attach core d cross (q.protected_cons lt)
          (ih (.cons q r) (disjoint_insert_left.mp (disjoint_union_left.mp d).2).2 cross.drop)
      · have same := core.ord.unique _ _ (p.piece.label _ p.piece.tip)
          (q.piece.label _ q.piece.tip) eq
        subst w
        exact (disjoint_left.mp d (mem_union_left _ (List.mem_toFinset.mpr p.piece.tip))
          (mem_union_left _ (List.mem_toFinset.mpr q.piece.tip))).elim
      · rw [union_comm]
        refine q.attach core d.symm cross.flip (p.protected_cons gt) ?_
        rw [union_comm]
        exact jh (disjoint_insert_right.mp (disjoint_union_right.mp d).2).2 cross.flip.drop.flip

end UMP.HI.Reverse
