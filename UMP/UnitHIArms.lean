import UMP.HIMergeRank

/-! # Jumping to the preceding block in an actual guarded fork

Proof indices keep the as-yet unconsumed suffixes. The machine uses
only the two current labels, their block names and the parents of the
names. The ordering and entry facts all come from ChartSource.
-/
namespace UMP.HI.Config
open Finset
variable {V F : Type} {c : Config V} {s : State V F}
    {x y u v z : V} {p q a b : List V}

def jump (s : State V F) (x : V) := s.parent (s.block x)

/-- The endpoint x of the current stored path still has u on its path.
The entire tail p after u avoids the target block. -/
structure ToJoint (s : State V F) (u x : V) (p : List V) : Prop where
  label : s.labeled x = true
  cut : ∃ a, s.path x = a ++ u :: p
  away : ∀ z ∈ p, s.block u ≠ s.block z

theorem ToJoint.endpt (w : ToJoint s u x p) (walks : Walks s) :
    (p = [] ∧ x = u) ∨ x ∈ p := by
  obtain ⟨a,eq⟩ := w.cut
  obtain ⟨l,hl⟩ := walks.ends x w.label
  cases p with
  | nil =>
    exact .inl ⟨rfl,List.singleton_inj.mp (List.append_inj_right' (hl.symm.trans eq) rfl)⟩
  | cons z p =>
    right
    have last := congrArg List.getLast? (hl.symm.trans eq)
    rw [List.getLast?_append_of_ne_nil l (by simp),List.getLast?_append_of_ne_nil a (by simp)] at last
    simp only [List.getLast?_singleton,List.getLast?_cons_cons] at last
    exact List.mem_of_getLast? last.symm

theorem entered (old : Origins s) (chain : (u :: p).IsChain (Link s))
    (hx : x ∈ p) (ne : s.block u ≠ s.block x) : s.known (s.block x) = true := by
  induction p generalizing u with
  | nil => contradiction
  | cons y p ih =>
    obtain ⟨e,h⟩ := List.isChain_cons_cons.mp chain
    by_cases eq : s.block y = s.block x
    · obtain ⟨b,d⟩ := e.resolve_left (fun g => ne (g.trans eq))
      rw [← eq,b]
      exact Bool.eq_true_of_not_eq_false fun miss =>
        ne ((congrArg s.block (d.symm.trans (old.root _ miss))).trans eq)
    · exact ih h ((List.mem_cons.mp hx).resolve_left (fun ex => eq (ex ▸ rfl))) eq

variable [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]

def incoming (s : State V F) (p : List V) :=
  p.toFinset.filter (fun z => s.labeled z = false)

theorem ToJoint.climb (w : ToJoint s u x p) (hx : x ∈ p)
    (bank : c.Bank) (ok : c.ChartSource s) :
    s.block (jump s x) ≠ s.block x ∧ c.rank s u ≤ c.floorRank s x ∧
    ∃ p', ToJoint s u (jump s x) p' ∧ p' ⊆ p ∧
      (incoming s p').card < (incoming s p).card := by
  obtain ⟨a,cut⟩ := w.cut
  obtain ⟨forest,orig⟩ := ok.2.2
  have core := bank.beforeChart.core s ok
  have order := ok.1.2.2
  have walk := forest.walks.path _ w.label
  have chain : (u :: p).IsChain (Link s) := by
    rw [cut] at walk
    exact (List.isChain_append.mp walk.chain).2.1
  have zmem := (enter chain hx (w.away x hx)).1
  have known := entered orig chain hx (w.away x hx)
  have un := orig.name _ known (order.fixed x)
  have lab := core.ord.pred _ known
  have mz : s.block x ∈ s.path x := by rw [cut]; simp [zmem]
  obtain ⟨rest,entry⟩ := ok.1.1.entry.path _ w.label _ ⟨known,un⟩ mz
  have out : s.block x ∉ s.path (jump s x) := by
    have nd := forest.simple _ w.label
    rw [entry] at nd
    exact fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  have off : s.block (jump s x) ≠ s.block x := by
    intro eq
    have mem := ((forest.walks.path _ lab).closed (forest.walks.last lab)).1
    exact out (eq ▸ mem)
  refine ⟨off,arm_bound (fun _ _ => order.link orig core.ord.pred) chain hx w.away,?_⟩
  obtain ⟨r,l,pr⟩ := List.append_of_mem zmem
  have split : s.path x = (a ++ u :: r) ++ s.block x :: l := by
    simp only [cut,pr,List.append_assoc,List.cons_append]
  have tail : rest = l := by
    have nd := forest.simple _ w.label
    have h : suffix (s.path x) (s.block x) = rest := by
      rw [entry] at nd ⊢
      exact suffix_of_simple nd
    rw [split] at h nd
    exact (h.symm.trans (suffix_of_simple nd))
  rw [tail] at entry
  have sub : r ⊆ p := by rw [pr]; exact List.subset_append_left _ _
  refine ⟨r,⟨lab,⟨a,List.append_cancel_right (entry.symm.trans split)⟩,
    fun z hz => w.away _ (sub hz)⟩,sub,card_lt_card ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (sub (List.mem_toFinset.mp m)),e⟩
  · intro rev
    have m := rev (show s.block x ∈ incoming s p by simp [incoming,zmem,un])
    have mr := List.mem_toFinset.mp (mem_filter.mp m).1
    apply out
    change s.block x ∈ s.path (s.parent (s.block x))
    rw [List.append_cancel_right (entry.symm.trans split)]
    simp [mr]


/-- Advance the right endpoint on a strict comparison or when the left
parent stays in its block. The other tie case advances the left. -/
def moveRight (c : Config V) (s : State V F) (x y : V) : Bool :=
  decide (c.floorRank s x < c.floorRank s y) || (s.block (jump s x) == s.block x)

theorem pushRight (bank : c.Bank) (ok : c.ChartSource s)
    (a : ToJoint s u x p) (b : ToJoint s v y q)
    (lu : s.labeled u = true) (lv : s.labeled v = true)
    (same : s.block u = s.block v) (diff : s.block x ≠ s.block y) :
    (c.moveRight s x y = true → y ∈ q) ∧ (c.moveRight s x y = false → x ∈ p) := by
  have order := ok.1.2.2
  have core := bank.beforeChart.core s ok
  have forest := ok.2.2.1
  have joint : c.floorRank s u = c.floorRank s v := by rw [floorRank,floorRank,same]
  constructor
  · intro h
    rcases b.endpt forest.walks with ⟨_,rfl⟩|m
    · have mem := (a.endpt forest.walks).resolve_left (fun e => diff (e.2 ▸ same))
      obtain ⟨out,ge,_⟩ := a.climb mem bank ok
      have hle := joint.symm.le.trans ((order.label _ lu).trans ge)
      simp [moveRight,not_lt.mpr hle,out] at h
    · exact m
  · intro h
    rcases a.endpt forest.walks with ⟨_,rfl⟩|m
    · have mem := (b.endpt forest.walks).resolve_left (fun e => diff (e.2 ▸ same))
      obtain ⟨_,ge,_⟩ := b.climb mem bank ok
      have low := joint.le.trans (order.label _ lv)
      have ne : s.block (jump s x) ≠ s.block x := by
        intro e
        simp [moveRight,e] at h
      have known : s.known (s.block x) = true := by
        apply Bool.eq_true_of_not_eq_false
        intro root
        apply ne
        rw [jump,ok.2.2.2.root _ root,order.fixed]
      have lt : c.floorRank s x < c.rank s v := by
        refine lt_of_le_of_ne low (fun e => ne ?_)
        have eq : jump s x = v := core.ord.unique _ _ (core.ord.pred _ known) lv e
        rw [eq,same]
      simp [moveRight,lt.trans_le ge] at h
    · exact m

end UMP.HI.Config
