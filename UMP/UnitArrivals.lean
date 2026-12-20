import UMP.UnitBirth

/-!
# Scalar batch generation

On an insertion, every pending name of either arm having the anchor
as parent is redirected to the new tip. Within the batch this inserts
one gap, preserving the entire preorder of parent keys. Retired flags
are read after the update. Two scalar key comparisons suffice.
-/

namespace UMP.UnitSearch
open HI HI.Config

variable {V F : Type} {s w : State V F} {c : Config V} {g : Guide V}
    {d : Step2 V} {f : Fork V} {u v x y z : V}

def precedes (g : Guide V) (ret : V → Bool) (x y : V) :=
  let i := g.parent x
  let j := g.parent y
  g.earlier j i || (!g.earlier i j && (ret x || !ret y))

def sorted (g : Guide V) (ret : V → Bool) (a : Arms V) :=
  UnitOrder.stable (precedes g ret) 140 a.arr

variable [DecidableEq V]

def moved (d : Step2 V) (x : V) := if x = d.c then d.tip else x

variable [Field F]

theorem moved_spec (h : c.Splice s d) (uniq : DistinctPos s) (lx : s.labeled x = true) :
    c.height (s.pivot d) (moved d x) = c.height s x ∧
    (s.pivot d).pos (moved d x) = (if s.pos d.c ≤ s.pos x then s.pos x + 1 else s.pos x) ∧
    (s.pivot d).pos (moved d x) ≤ (s.pivot d).bound := by
  have lt := h.budget x lx
  by_cases e : x = d.c
  · subst x
    rw [moved,ite_eq_left rfl]
    refine ⟨h.level_tip,?_⟩
    simp [State.pivot,State.shift]
    omega
  have ne : s.pos x ≠ s.pos d.c := fun eq => e (uniq _ _ lx h.anchor eq)
  rw [moved,ite_eq_right e]
  refine ⟨h.stable _ lx,?_⟩
  simp only [State.pivot,State.shift,ite_eq_right (h.fresh _ lx).2]
  split_ifs <;> omega

theorem moved_rank (h : c.Splice s d) (uniq : DistinctPos s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) :
    c.rank (s.pivot d) (moved d x) < c.rank (s.pivot d) (moved d y) ↔
      c.rank s x < c.rank s y := by
  obtain ⟨a,b,e⟩ := moved_spec h uniq lx
  obtain ⟨p,q,r⟩ := moved_spec h uniq ly
  rw [← not_le,← not_le (a := c.rank s y),rank_le r e,
    rank_le (h.budget _ ly).le (h.budget _ lx).le,p,q,a,b]
  split_ifs <;> omega

theorem redirect (inside : d.inside x = true) (old : d.old x) :
    (s.pivot d).parent x = moved d (s.parent x) := by
  simp [State.pivot,State.redirect,old.1,old.2,inside,moved]

variable [Fintype V] [DecidableEq F]

/-- The input for the two branches of the stable sort. -/
structure EntryOrder (c : Config V) (s w : State V F) (f : Fork V) : Prop where
  arms : waiting w f.arms = waiting s f.arms
  lt : ∀ u, arrivals s f u → ∀ v, arrivals s f v →
    (c.rank w (w.parent u) < c.rank w (w.parent v) ↔
      c.rank s (s.parent u) < c.rank s (s.parent v))

omit [DecidableEq V] [Field F] [Fintype V] [DecidableEq F] in
theorem EntryOrder.same (c : Config V) (s : State V F) (f : Fork V) :
    EntryOrder c s s f := ⟨rfl,fun _ _ _ _ => Iff.rfl⟩

theorem EntryOrder.pivot (ok : c.ChartSource s) (bank : c.Bank) (r : c.Route s x y f)
    (m : c.NewArm s f u) : EntryOrder c s (s.pivot (c.step s f u)) f := by
  let d := c.step s f u
  have sp := bank.beforeChart.space _ ok
  have old (z) (h : z ∈ f.arms) : d.old z :=
    sp.old (.inr (r.known z (f.contains _ h)))
  constructor
  · apply List.filter_congr
    intro z hz
    change (!(s.labeled z || z == d.tip)) = _
    simp [(old z hz).2]
  · intro i hi j hj
    have pen (v) (hv : arrivals s f v) := ok.1.1.places.parent v (r.known v (f.contains _ hv.1))
    have red (v) (hv : arrivals s f v) : (s.pivot d).parent v = moved d (s.parent v) := by
      apply redirect _ (old v hv.1)
      simp [d,make,f.contains _ hv.1]
    rw [red i hi,red j hj]
    exact moved_rank m.splice ok.1.1.places.pos (pen i hi) (pen j hj)

theorem Reading.sorted (rd : Reading g c s) (bank : c.Bank) (ok : c.ChartSource s)
    (found : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (r : c.Route s x y f) (order : EntryOrder c s w f)
    (ret : V → Bool) (he : ret = w.retired) {a : ℕ} (cap : Fintype.card V ≤ 2^a) :
    let t := sorted g ret (traceArms s f)
    t.1 = w.batch c f ∧ t.2 ≤ 3 + (waiting s f.arms).length * (4+a*180) := by
  have forest := ok.2.2.1
  have nd := (joint forest lx ly found).simple forest
  have lit : (waiting s f.arms).length ≤ 2^a := by
    rw [← List.toFinset_card_of_nodup nd]
    exact (Finset.card_le_univ _).trans cap
  dsimp only [UnitSearch.sorted]
  rw [traceArr]
  obtain ⟨eq,cost⟩ := UnitOrder.stable_spec (precedes g ret) 140 a _ lit
  refine ⟨eq.trans ?_,cost⟩
  let cmp := fun x y =>
    let i := c.rank w (w.parent x)
    let j := c.rank w (w.parent y)
    decide (j < i) || (i == j && (w.retired x || !w.retired y))
  change _ = (waiting w f.arms).dedup.mergeSort cmp
  rw [order.arms,List.dedup_eq_self.mpr nd]
  suffices h : ∀ i ∈ waiting s f.arms, ∀ j ∈ waiting s f.arms,
      precedes g ret i j = cmp (id i) (id j) by
    simpa only [List.map_id] using List.map_mergeSort h
  have loc := bank.beforeChart.table _ ⟨ok,forest.tracked.table⟩
  intro i mi j mj
  have ai : arrivals s f i := mem_waiting.mp mi
  have aj : arrivals s f j := mem_waiting.mp mj
  have via (z) (az : arrivals s f z) : Seen s (s.parent z) :=
    .via _ ⟨r.known _ (f.contains _ az.1),az.2⟩
  have pre (z) (az : arrivals s f z) : g.parent z = s.parent z := rd.parent _ (.inr az.2)
  simp only [precedes,cmp,id,pre i ai,pre j aj,he,rd.earlier loc (via i ai) (via j aj),
    rd.earlier loc (via j aj) (via i ai)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',decide_eq_false_iff_not,order.lt j aj i ai]
  have h₁ := order.lt i ai j aj
  have h₂ := order.lt j aj i ai
  by_cases e : w.retired i = true ∨ w.retired j = false <;> simp only [e,and_true,and_false,or_false]
  omega

end UMP.UnitSearch
