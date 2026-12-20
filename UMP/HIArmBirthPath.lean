import UMP.HIArmBirthTrace

/-! # Transport the last actual path cut, including a redirected parent -/

namespace UMP.HI.Config
open Reverse Finset

variable {V F : Type} [DecidableEq V] [Field F] {s t : State V F}
    {x y z a v u g : V} {c : Config V} {b P : List V} {k m : ℕ} {f : Fork V}

/-- A local condition on a single label. Only its own fragment is
tested. The path of the previous endpoint needs no certificate here. -/
structure ArmTerminal (c : Config V) (s : State V F) (x : V) : Prop where
  inner : InnerPiece s x
  cut : s.path x = s.frag x ∨ ∃ a, c.ArmBoundary s a x ∧ s.retired (s.parent a) = false ∧
    s.path x = s.path (s.parent a) ++ a :: s.frag x

def Terminals (c : Config V) (s : State V F) :=
  ∀ x, s.labeled x = true → s.retired x = false → c.ArmTerminal s x

theorem ArmTerminal.start (c : Config V) (A : V → V → F) : c.Terminals (c.start A) := by
  intro x lx rx
  exact ⟨.single lx rx (by simpa [Config.start] using lx),.inl rfl⟩

variable [Fintype V] [DecidableEq F]

theorem ArmTerminal.still (h : c.ArmTerminal s z) (part : c.ArmPart s z)
    (core : c.Core s) (step : c.ArmStep s t)
    (same : ∀ v, s.labeled v = true → t.path v = s.path v)
    (par : ∀ v, s.known v = true → t.parent v = s.parent v) :
    c.ArmTerminal t z := by
  refine ⟨step.inner part h.inner,?_⟩
  rw [same _ h.inner.labeled,step.frag _ h.inner.labeled]
  rcases h.cut with eq|⟨a,w,live,path⟩
  · exact .inl eq
  have lp : s.labeled (s.parent a) = true := core.ord.pred _ w.known
  refine .inr ⟨a,w.step core step,?_⟩
  rw [par _ w.known,same _ lp,step.live _ lp]
  exact ⟨live,path⟩

theorem ArmTerminal.insert (h : c.ArmTerminal s z) (part : c.ArmPart s z)
    (p : Forest s) (o : Origins s) (loc : c.Local s) (sp : c.Space s)
    (r : c.Route s x y f) (found : s.fork x y = some f)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (br : c.NewArm s f g) (quiet : s.Quiet) :
    c.ArmTerminal (c.insertArm s k x y f (c.step s f g)) z := by
  let d := c.step s f g
  let t := c.insertArm s k x y f d
  let w := s.pivot d
  have step : c.ArmStep s t := ArmStep.insert loc sp r br
  have gate : Gate s (f.inside s) d.c := p.gate lx ly found br.same r.known
  have old (v : V) (lv : s.labeled v = true) (i : V) (mi : i ∈ s.path v) :
      d.inside i = f.inside s i := make_old (loc.fresh sp lv mi)
  have keep (v : V) (lv : w.labeled v = true) : t.path v = s.liftPath d v :=
    (State.install_old (c := c) (paths := w.armsPath f x y) (ret := some (d.g,d.bud))
      (State.old_batch (c := c) (f := f) lv)).1
  have path (v : V) (lv : s.labeled v = true) : t.path v =
      if (s.path v).any d.inside then Path.splice (s.path d.c) d.bud d.tip (suffix (s.path v) d.c)
      else s.path v := by
    rw [keep _ (by simp [w,State.pivot,lv]),State.liftPath,ite_eq_right (br.splice.fresh _ lv).2]
  have lz := h.inner.labeled
  change c.ArmTerminal t z
  refine ⟨step.inner part h.inner,?_⟩
  rw [step.frag _ lz,path _ lz]
  rcases h.cut with eq|⟨a,bd,alive,route⟩
  · left
    rw [ite_eq_right _]
    · exact eq
    intro hit
    obtain ⟨b,q,first,un,_⟩ := br.entry_after p o loc sp r found lx ly lz hit
    have mem : b ∈ s.frag z := by
      rw [← eq]
      exact tail_sub (by rw [first]; exact List.mem_cons_self)
    exact Bool.noConfusion (un.symm.trans (part.member mem).1)
  have lp : s.labeled (s.parent a) = true := loc.ord.pred _ bd.known
  have oa : d.old a := sp.old (.inr bd.known)
  have redirect : t.parent a =
      if d.inside a = true ∧ s.parent a = d.c then d.tip else s.parent a := by
    change s.redirect d a = _
    simp [State.redirect,oa.1,oa.2]
  right
  refine ⟨a,bd.step loc.toCore step,?_⟩
  rw [redirect]
  have off : (s.path d.c).any d.inside = false := by
    refine List.any_eq_false.mpr fun i mi => Bool.eq_false_iff.mp ?_
    exact (old _ br.splice.anchor _ mi).trans
      (gate.anchor (p.walks.track br.splice.anchor) (p.simple _ br.splice.anchor) i mi)
  by_cases met : (s.path (s.parent a)).any d.inside = true
  · have ne : s.parent a ≠ d.c := fun e => Bool.noConfusion (off.symm.trans (e ▸ met))
    have full : (s.path z).any d.inside = true := by rw [route,List.any_append,met]; rfl
    have tail : suffix (s.path z) d.c =
        suffix (s.path (s.parent a)) d.c ++ a :: s.frag z := by
      apply List.append_cancel_left (as := s.path d.c)
      rw [← List.append_assoc,← br.splice.meet _ lp met,← br.splice.meet _ lz full,route]
    simp only [ne,and_false,ite_false,step.live _ lp,alive,path _ lp,full,met,
      ite_true,Path.splice,tail,List.append_assoc,and_self]
  by_cases full : (s.path z).any d.inside = true
  · have inside : d.inside a = true := by
      obtain ⟨i,mi,hi⟩ := List.any_eq_true.mp full
      rw [route] at mi
      have tail := (List.mem_append.mp mi).resolve_left fun m =>
        met (List.any_eq_true.mpr ⟨i,m,hi⟩)
      rcases List.mem_cons.mp tail with e|m
      · exact e ▸ hi
      · exact ((br.register (k := k) loc sp r).whole _ _ (bd.together _ m)).trans hi
    have link : Link s (s.parent a) a := by
      have chain := (p.walks.path _ lz).chain
      rw [route] at chain
      exact (List.isChain_append.mp chain).2.2 _ (List.getLast?_eq_some_iff.mpr
        (p.walks.ends _ lp)) _ (by simp)
    have miss := gate.cross _ _ link
      (by rw [← old _ lp _ (p.walks.last lp)]
          exact Bool.eq_false_iff.mpr fun e =>
            met (List.any_eq_true.mpr ⟨_,p.walks.last lp,e⟩))
      ((make_old oa).symm.trans inside)
    have tail : suffix (s.path z) d.c = a :: s.frag z := by
      apply List.append_cancel_left (as := s.path d.c)
      rw [← br.splice.meet _ lz full,route,miss]
    have tip : t.path d.tip = s.path d.c ++ [d.bud,d.tip] := by
      rw [keep _ (by simp [w,State.pivot]),State.liftPath,ite_eq_left rfl]
    have live : s.retired d.tip = false := Bool.eq_false_iff.mpr fun e =>
      (br.splice.fresh _ (quiet _ e)).2 rfl
    have ne := (br.valid loc.toCore sp).old_g.2.symm
    rw [ite_eq_left ⟨inside,miss⟩,ite_eq_left full,tip,tail]
    refine ⟨?_,rfl⟩
    change (s.retired d.tip || d.tip == d.g) = false
    simp [live,show d.tip ≠ d.g from ne]
  have no : d.inside a ≠ true := fun e => full
    (List.any_eq_true.mpr ⟨a,by rw [route]; exact List.mem_append_right _ List.mem_cons_self,e⟩)
  rw [ite_eq_right full,ite_eq_right (fun w => no w.1),step.live _ lp,path _ lp,ite_eq_right met]
  exact ⟨alive,route⟩

end UMP.HI.Config
