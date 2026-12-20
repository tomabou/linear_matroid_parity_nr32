import UMP.HIMergeCutPath

/-!
# The last bad vertex is a separator on the opposite arm

The missing label of the current block name forces a cut. On the turned
path, a pending separator has strictly earlier parent by the local entry
lemma. For a labeled separator use the clock and the actual batch order.
Either conclusion excludes the reversed part of the originating arm.
-/

namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {s t w : State V F} {x y z u v a g : V} {c : Config V} {k m h i j : ℕ}
    {A : V → V → F} {f : Fork V}

theorem pending_merge_scan (bank : c.Bank) (step : c.model.Mutation c.ChartSource s k t)
    (pend : Pending s z) (lab : t.labeled z = true) :
    ∃ x y, t = c.merge s k x y ∧ c.MergeScan s k x y := by
  have pre := bank.beforeChart (F := F)
  cases step with
  | blossom a b c d e f g h i j => exact ⟨_,_,rfl,_,_,_,a,b,c,d,e,f,g,h,i,j⟩
  | @grow i j u v scan _ _ slot inp unseen hit =>
    have line := ((pre.core _ scan.good).virgin inp unseen).1
    have sp := pre.space _ scan.good
    obtain ⟨a,b⟩ := line.away (.inr pend.1)
    let d := c.make s u v (c.pair v)
    have old : d.old z := sp.old (.inr pend.1)
    change (c.discover s k u v (c.model.edge s u (c.mate v))).labeled z = true at lab
    cases flag : c.model.edge s u (c.mate v) with
    | false =>
      rw [flag] at lab
      simp [discover,lower,prepare,pend.2,b] at lab
    | true =>
      rw [flag] at lab
      change (s.labeled z || z == d.tip || z == c.mate v || (z == v && true)) = true at lab
      simp [pend.2,old.2,a,b] at lab

theorem basic_opposite_cut (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (init : c.StageData (c.start A)) (tr : c.Changes c.ChartSource (c.start A) m s)
    (step : c.model.Mutation c.ChartSource s k t) (ok : c.ChartSource t)
    (term : c.Terminals s) (pend : Pending s z) (lab : t.labeled z = true)
    (live : t.retired z = false) :
    ∃ (x y u v a : V) (L R : List V) (f : Fork V),
      t = c.merge s k x y ∧ c.MergeScan s k x y ∧ s.fork x y = some f ∧
      t.labeled x = true ∧ t.retired x = false ∧ t.labeled y = true ∧ t.retired y = false ∧
      ((u = x ∧ v = y ∧ ∀ i ∈ L, i ∈ f.high) ∨ (u = y ∧ v = x ∧ ∀ i ∈ L, i ∈ f.low)) ∧
      t.path u = t.path (t.parent z) ++ z :: L ∧
      t.path v = t.path (t.parent a) ++ a :: R ∧
      t.path z = t.path v ++ L.reverse ++ [z] ∧ t.frag z = R ++ L.reverse ++ [z] ∧
      c.rank t (t.parent a) < c.rank t (t.parent z) ∧
      (t.labeled a = false ∨ c.rank t z < c.rank t a) := by
  obtain ⟨x,y,rfl,h⟩ := pending_merge_scan bank step pend lab
  let t := c.merge s k x y
  obtain ⟨f,w,d⟩ := h.layout bank
  have terms := h.merge_terminals_below bank ne init tr term ok
  have core := bank.beforeChart.core _ ok
  have move := ArmStep.mutation bank ne step
  obtain ⟨lx,ly,_⟩ := h.contacts bank
  have listed : s.Listed x ∧ s.Listed y := by
    obtain ⟨b,i,j,_,_,_,_,_,high,low,_⟩ := h
    exact ⟨⟨b,VL.member high⟩,⟨_,VL.member low⟩⟩
  have slots := (State.LiveSlots.trace bank ne tr).1
  have rx := (move.live _ lx).trans (slots _ listed.1)
  have ry := (move.live _ ly).trans (slots _ listed.2)
  have bound : ∀ j, j = x ∨ j = y →
      t.labeled j = true ∧ t.retired j = false ∧ c.rank t j ≤ c.rank t x := by
    rintro j (rfl|rfl)
    · exact ⟨move.labeled _ lx,rx,le_rfl⟩
    · exact ⟨move.labeled _ ly,ry,(h.contact_lt bank).le⟩
  let u := chosen f x y z
  obtain ⟨lu,ru,bu⟩ := bound u (by unfold u chosen; split <;> simp)
  have mz := (d.new lab (d.old _ pend)).1
  have p := h.step.ready.good.2.2.1
  have q := ok.2.2.1
  obtain ⟨L,pl,left⟩ := terms.locate core lu ru bu
    (fun _ => h.avoid bank ne tr d.found pend rfl lab (.inr le_rfl)) (d.location mz lx ly p)
  obtain ⟨v,side,path⟩ := d.turn mz lx ly p q lab lu pl
  obtain ⟨lv,rv,bv⟩ := bound v (side.symm.imp (fun e => e.2.1) (fun e => e.2.1))
  obtain ⟨a,ma,frag,bad⟩ := d.bad mz q lab live
  have order (ka : t.known a = true) : c.rank t (t.parent a) < c.rank t (t.parent z) := by
    cases la : t.labeled a with
    | true =>
      exact d.invert h bank ne init tr ok pend lab live ka la
        (bad.resolve_left (by simp [show (c.merge s k x y).labeled a = true from la]))
    | false =>
      obtain ⟨_,_,_,_,facts,_⟩ := init.trace bank (tr.next step)
      obtain ⟨_,cut⟩ := pending_cut bank ne (tr.next step) ok facts.active lab ma la
      exact cut.lower_at_end ok left.edge
  have mv : a ∈ t.path v := by
    have az : a ≠ z := by rintro rfl; simp [lab] at bad
    rw [path,List.mem_append,List.mem_append,List.mem_reverse,List.mem_singleton] at ma
    rcases (ma.resolve_right az) with m|m
    · exact m
    obtain ⟨ka,ge,_⟩ := left.later _ (List.mem_toFinset.mpr m)
    exact ((order ka).not_ge ge).elim
  obtain ⟨R,pr,right⟩ := terms.locate core lv rv bv
    (fun _ => h.avoid bank ne tr d.found pend rfl lab (bad.imp_right LT.lt.le)) mv
  refine ⟨x,y,u,v,a,L,R,f,rfl,h,d.found,move.labeled _ lx,rx,move.labeled _ ly,ry,
    side,pl,pr,path,?_,order right.known,bad⟩
  have eq : t.path z = t.path (t.parent a) ++ a :: (R ++ L.reverse ++ [z]) := by
    change (c.merge s k x y).path z = _
    rw [path,pr]
    simp only [List.append_assoc,List.cons_append]
    rfl
  rw [frag,eq]
  exact suffix_of_simple (by rw [← eq]; exact q.simple _ lab)

end UMP.HI.Config
