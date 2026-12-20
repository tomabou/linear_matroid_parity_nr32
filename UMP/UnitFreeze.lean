import UMP.UnitReversal

/-! # A single pass to unroll the retained graph and the reduced table -/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Dictionary Augment Cover Finset Frozen

set_option synthInstance.maxSize 4096
variable {V F : Type} [Field F] [DecidableEq F]
    {n r N k j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {T : Stored.Packed F s Z} {t : State (Node n r N) F}
    {m : Memory (Node n r N) F} {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {es : List (Step2 (Node n r N) × Node n r N)}

structure ReducedData (V F : Type) where
  grid : Grid V F
  edges : List (V × V)

/-- Each journal entry incurs two complete owner comparisons
and at most one chronological search for the least enclosing cut.
An initial linear pass reverses the page pointers and clears buckets. -/
def freeze [DecidableEq V] (width : ℕ) (m : Memory V F) : ReducedData V F × ℕ :=
  let book := m.book.reverse
  let E := sources m.book m.log
  let idx := buckets (destination book) E
  let z := backwards m.lanes idx.1 (discard m.book) m.grid m.log
  (⟨z.1,E⟩,200*((m.log.length+1)*(m.book.length+1)+idx.2+width+1)+z.2)

theorem freeze_eq {h : Completed A s Z} (a : Contacts h t j (toSteps es))
    (p : Contact s Z m t j x y) (log : m.log = es.map thin)
    (lanes : m.lanes = Heads.lanes (setup s Z N) (es.map Prod.fst)) :
    let z := freeze (width n r N) m
    let u := undoFreeze s Z t j es
    z.1.grid.view = u.1.A ∧ z.1.edges = undoSources s Z t j (toSteps es) ∧
      z.2 ≤ 200*((es.length+1)*(j+1)+width n r N+1)+2720*u.2 := by
  let c := setup s Z N
  have src := sources_eq p.book c a.src.log.stored
  have idx := deliveries (destination m.book.reverse) (undoDest s Z t j)
    (undoSources s Z t j (toSteps es)) (fun _ m => destinations p.book a m)
  have mem (p) (m : p ∈ toSteps es) : Model.Frame.Named p ∈ t.dummy := by
    rw [a.src.log.stored,mem_pairs]
    exact ⟨p,m,rfl⟩
  have back := back_spec m.lanes (undoIndex s Z t j (toSteps es)).1 p.book c m.grid mem
  have eq : m.grid.view = t.A := p.actual
  dsimp only at back
  rw [eq,lanes] at back
  change sources m.book (List.map thin es) = undoSources s Z t j (toSteps es) at src
  dsimp only [freeze]
  rw [log,src,idx,lanes,p.book.size,List.length_map]
  refine ⟨back.1,rfl,?_⟩
  have work := back.2
  unfold c undoIndex at work
  dsimp only [undoFreeze,applyUndo,undoIndex]
  omega

theorem freeze_spec (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (size : N = 2*n+r) (lo : 2 ≤ j) (hi : j < longLayer r)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (p : Contact s Z m t j x y) (log : m.log = (Heads.run T N k).1.state.2.map thin)
    (lanes : m.lanes = Heads.lanes (setup s Z N) ds) :
    let z := freeze (width n r N) m
    z.1.grid.view = reduced (setup s Z N) t j (ds.map Step2.pivot) ∧
    z.1.edges = undoSources s Z t j (ds.map Step2.pivot) ∧
    z.2 ≤ 600000*(n*r) := by
  have big : 2*n ≤ N := by omega
  have a := scheduleLog_contacts h good big hit
  let es := (Heads.run T N k).1.state.2
  have ids : es.map Prod.fst = ds := by
    unfold es
    rw [Heads.project,hit]; rfl
  have proj : toSteps es = ds.map Step2.pivot := by rw [toSteps,ids]
  have kept : Contacts h t j (toSteps es) := proj.symm ▸ a
  have le := undoFreeze_spec ad h good size lo hi hit
  rw [online_heads h good big k] at le
  obtain ⟨same,price⟩ := le
  obtain ⟨eq,out,cost⟩ := freeze_eq kept p log (by rw [ids,lanes])
  rw [proj] at out
  refine ⟨eq.trans (congrArg State.A same),out,cost.trans ?_⟩
  have trace : (scheduleLog T N k).1.state = (t,ds) := by rw [hit]; rfl
  have len := (scheduleLog_terminal h good big trace).2.1
  have count : es.length ≤ 2*n := (List.length_map (f := Prod.fst) (as := es)) ▸
    (by rw [ids]; exact len)
  have hr := ad.1
  have nr := dim ad
  have bound : j+1 ≤ r := by have := Nat.sqrt_le_self (r-1); unfold longLayer at hi; omega
  have cap : (es.length+1)*(j+1) ≤ 3*(n*r) :=
    (Nat.mul_le_mul (show es.length+1 ≤ 3*n by omega) bound).trans_eq (by ring)
  have := Nat.le_mul_of_pos_right n hr
  change (undoFreeze s Z t j es).2 ≤ 216*(n*r) at price
  unfold width
  omega

end UMP.UnitSearch
