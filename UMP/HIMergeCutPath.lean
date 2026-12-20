import UMP.HIMergeCutBatch
import UMP.HIMergeAvoid

/-!
# Recognizing a separator in a bounded terminal decomposition

The order on the opposite path is proved at the actual post-state.
In particular a pending cut is compared on the *turned* path, where
its suffix includes the new endpoint.
-/

namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {s t w : State V F} {x y z u v a g : V} {c : Config V} {k m h i j : ℕ}
    {A : V → V → F} {f : Fork V}


theorem TerminalsBelow.locate (h : c.TerminalsBelow t k) (core : c.Core t)
    (lx : t.labeled x = true) (rx : t.retired x = false) (le : c.rank t x ≤ k)
    (miss : ∀ y, t.labeled y = true → t.retired y = false → c.rank t y ≤ k → a ∉ t.frag y)
    (ma : a ∈ t.path x) :
    ∃ L, t.path x = t.path (t.parent a) ++ a :: L ∧ c.ArmSuffix t a x L := by
  suffices ∀ n, ∀ w, t.labeled w = true → t.retired w = false → c.rank t w ≤ k →
      c.rank t w < n → a ∈ t.path w →
      ∃ L, t.path w = t.path (t.parent a) ++ a :: L by
    obtain ⟨L,eq⟩ := this _ x lx rx le (Nat.lt_succ_self _) ma
    exact ⟨L,eq,h.merge_suffix_segments core lx rx le miss eq⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ e => (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    intro w lw rw le b m
    have e := h _ lw rw le
    have no := miss _ lw rw le
    rcases e.cut with eq|⟨j,bd,live,eq⟩
    · exact (no (eq ▸ m)).elim
    have lt := bd.lt core
    by_cases aj : a = j
    · subst j
      exact ⟨_,eq⟩
    rw [eq] at m
    obtain ⟨P,prior⟩ := ih (t.parent j) (core.ord.pred _ bd.known) live (lt.le.trans le)
      (lt.trans_le (Nat.le_of_lt_succ b))
      ((List.mem_append.mp m).resolve_right (by simp [aj,no]))
    refine ⟨P ++ j :: t.frag w,?_⟩
    rw [eq,prior,List.append_assoc,List.cons_append]

theorem PendingCut.lower_at_end {L : List V} (cut : c.PendingCut t z a L)
    (ok : c.ChartSource t) (edge : Adj t.A z (t.parent z)) :
    c.rank t (t.parent a) < c.rank t (t.parent z) := by
  have p := ok.2.2.1
  have core := ok.1.1.core p ok.1.2.1
  have last := List.getLast?_eq_some_iff.mpr (p.walks.ends _ cut.endLab)
  rw [cut.route,List.getLast?_append_of_ne_nil _ (by simp)] at last
  have mz := List.mem_of_getLast? last
  have diff : z ≠ a := by
    intro e
    exact Bool.noConfusion (cut.endLab.symm.trans (e.symm ▸ cut.pending.2))
  have m := (List.mem_cons.mp mz).resolve_left diff
  obtain ⟨kz,le,none⟩ := cut.later ok z (List.mem_toFinset.mpr m)
  refine lt_of_le_of_ne le fun eq => ?_
  have same : t.parent z = t.parent a :=
    core.ord.unique _ _ (core.ord.pred _ kz) (core.ord.pred _ cut.pending.1) eq.symm
  exact none same (same ▸ edge.symm)

omit [DecidableEq F] in
theorem CutLayout.frag (d : c.CutLayout s t w x y f k)
    (mz : z ∈ w.batch c f) (rz : t.retired z = false) : t.frag z = t.basic c none z := by
  obtain ⟨ret,mask,b,d',rfl,no⟩ := d.install
  generalize eq : w.armsPath f x y = path at *
  let p := {w with
    path := fun x => if x ∈ w.batch c f then path x else w.path x
    pos := fun x => if x ∈ w.batch c f then w.bound + (w.batch c f).idxOf x else w.pos x
    bound := w.bound + (w.batch c f).length
    labeled := fun x => w.labeled x || (w.batch c f).contains x
    vl := w.vl.assign (w.live (w.batch c f)) c.real path}
  change (if z ∈ w.batch c f then p.basic c ret z else w.frag z) = _
  rw [ite_eq_left mz]
  cases ret with
  | none => rfl
  | some u =>
    obtain ⟨g,b'⟩ := u
    have diff : z ≠ g := fun e => Bool.noConfusion (rz.symm.trans (e.symm ▸ no g b' rfl))
    simp only [State.basic,ite_eq_right diff]
    rfl

omit [DecidableEq F] in
theorem CutLayout.location (d : c.CutLayout s t w x y f k)
    (mz : z ∈ w.batch c f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (p : Forest s) : z ∈ t.path (chosen f x y z) := by
  have lc : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  obtain ⟨pre,tail,eq,fresh,_⟩ := d.route.before (d.arrival mz)
  have last := List.getLast?_eq_some_iff.mpr (p.walks.ends _ lc)
  have nl := (d.arrival mz).2
  have avail : tail ≠ [] := by
    rintro rfl
    rw [eq,List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_singleton] at last
    exact Bool.noConfusion (nl.symm.trans ((Option.some.inj last).symm ▸ lc))
  rw [(d.prev (d.has _ lc)).1]
  by_contra no
  have empty : suffix (w.path (chosen f x y z)) z = [] := by
    suffices ∀ l : List V, z ∉ l → suffix l z = [] from this _ no
    intro l
    induction l with
    | nil => simp [suffix]
    | cons b L ih =>
      intro n
      rw [List.mem_cons,not_or] at n
      simpa [suffix,Ne.symm n.1] using ih n.2
  rw [d.strict _ mz,eq,suffix_split fresh] at empty
  exact avail empty

omit [DecidableEq F] in
theorem CutLayout.bad (d : c.CutLayout s t w x y f k)
    (mz : z ∈ w.batch c f) (p : Forest t) (lz : t.labeled z = true)
    (rz : t.retired z = false) :
    ∃ a, a ∈ t.path z ∧ t.frag z = suffix (t.path z) a ∧
      (t.labeled a = false ∨ c.rank t z < c.rank t a) := by
  let bad := fun a => !t.labeled a || decide (c.rank t z < c.rank t a)
  have mem := ((p.walks.path _ lz).closed (p.walks.last lz)).1
  have yes : bad (t.block z) = true := by simp [bad,d.block _ mz]
  rw [d.frag mz rz]
  cases eq : lastHit (t.path z) bad with
  | none =>
    have e := List.find?_eq_none.mp eq _ (List.mem_reverse.mpr mem)
    simp [yes] at e
  | some a =>
    obtain ⟨e,P,Q,r,_⟩ := lastHit_spec eq
    exact ⟨a,by rw [r]; simp,by simp [State.basic,bad] at eq ⊢; rw [eq],by simpa [bad] using e⟩

omit [DecidableEq F] in
theorem CutLayout.turn {L : List V} (d : c.CutLayout s t w x y f k)
    (mz : z ∈ w.batch c f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (p : Forest s) (q : Forest t) (lz : t.labeled z = true)
    (lab : t.labeled (chosen f x y z) = true)
    (eq : t.path (chosen f x y z) = t.path (t.parent z) ++ z :: L) :
    ∃ v, ((chosen f x y z = x ∧ v = y ∧ ∀ i ∈ L, i ∈ f.high) ∨
      (chosen f x y z = y ∧ v = x ∧ ∀ i ∈ L, i ∈ f.low)) ∧
      t.path z = t.path v ++ L.reverse ++ [z] := by
  have path := (d.new lz (State.batch_mem.mp mz).2).2.1
  have lc : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  have nd := q.simple _ lab
  have sub : suffix (t.path (chosen f x y z)) z = L := by
    rw [eq] at nd ⊢
    exact suffix_of_simple nd
  rw [(d.prev (d.has _ lc)).1] at sub
  have suf := (d.strict _ mz).symm.trans sub
  obtain ⟨_,_,_,hi,lo⟩ := s.fork_spec d.found
  by_cases side : z ∈ f.high
  · simp only [State.armsPath,chosen,side,ite_true] at path sub suf ⊢
    refine ⟨y,.inl ⟨trivial,rfl,?_⟩,?_⟩
    · rw [hi] at side ⊢
      rw [← suf]
      exact fun _ m => after_sub (p.simple _ lx) side m
    · rw [path,(d.prev (d.has _ ly)).1,← sub]
      rfl
  · have low := (List.mem_append.mp (d.arrival mz).1).resolve_left side
    simp only [State.armsPath,chosen,ite_eq_right side] at path sub suf ⊢
    refine ⟨x,.inr ⟨trivial,rfl,?_⟩,?_⟩
    · rw [lo] at low ⊢
      rw [← suf]
      exact fun _ m => after_sub (p.simple _ ly) low m
    · rw [path,(d.prev (d.has _ lx)).1,← sub]
      rfl

end UMP.HI.Config
