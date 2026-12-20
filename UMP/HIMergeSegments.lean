import UMP.HIMergeRank

/-!
# Cutting a bounded decomposition and joining the two suffixes

Only the pieces below the contact are used. We recover the boundary at
the particular occurrence of the separator, including its current parent,
even if the separator has acquired a label in the same batch.
-/

namespace UMP.HI.Config
open Reverse Finset
variable {V F : Type} [DecidableEq V] [Field F] {c : Config V} {t : State V F}
    {u v z a x y : V} {L R : List V} {q : ℕ}

structure ArmSuffix (c : Config V) (t : State V F) (a x : V) (L : List V) : Prop where
  pieces : ∃ w, SplitArm c t w x L
  known : t.known a = true
  edge : Adj t.A a (t.parent a)
  alive : t.retired (t.parent a) = false
  less : c.rank t (t.parent a) < c.rank t x
  later : Reverse.Later c t (t.parent a) L.toFinset

theorem ArmSuffix.extend (p : c.ArmSuffix t a x L) (i : InnerPiece t y)
    (b : c.ArmBoundary t z y) (e : t.parent z = x)
    (lt : c.rank t x < c.rank t y) :
    c.ArmSuffix t a y (L ++ z :: t.frag y) := by
  subst x
  obtain ⟨w,h⟩ := p.pieces
  refine ⟨⟨w,append_piece h b.known rfl lt b.later i⟩,p.known,p.edge,p.alive,
    p.less.trans lt,?_⟩
  intro j hj
  rw [List.toFinset_append,List.toFinset_cons] at hj
  rcases mem_union.mp hj with h|h
  · exact p.later _ h
  suffices t.known j = true ∧ c.rank t (t.parent a) < c.rank t (t.parent j) from
    ⟨this.1,this.2.le,fun e => (this.2.ne (congrArg (c.rank t) e.symm)).elim⟩
  rcases mem_insert.mp h with rfl|h
  · exact ⟨b.known,p.less⟩
  exact ⟨(b.later _ h).1,p.less.trans_le (b.later _ h).2.1⟩

variable [Fintype V] [DecidableEq F]

theorem TerminalsBelow.merge_suffix_segments (h : c.TerminalsBelow t q) (core : c.Core t)
    (lx : t.labeled x = true) (rx : t.retired x = false) (le : c.rank t x ≤ q)
    (miss : ∀ y, t.labeled y = true → t.retired y = false → c.rank t y ≤ q → a ∉ t.frag y)
    (path : t.path x = t.path (t.parent a) ++ a :: L) :
    c.ArmSuffix t a x L := by
  suffices ∀ n, ∀ w, t.labeled w = true → t.retired w = false → c.rank t w ≤ q →
      c.rank t w < n → a ∈ t.path w →
      ∃ P, t.path w = t.path (t.parent a) ++ a :: P ∧ c.ArmSuffix t a w P by
    obtain ⟨P,eq,r⟩ := this _ x lx rx le (Nat.lt_succ_self _)
      (by rw [path]; exact List.mem_append_right _ List.mem_cons_self)
    exact (List.cons.inj (List.append_cancel_left (eq.symm.trans path))).2 ▸ r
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
      exact ⟨_,eq,⟨_,.last e.inner⟩,bd.known,bd.edge,live,lt,bd.later⟩
    rw [eq] at m
    obtain ⟨P,prior,p⟩ := ih (t.parent j) (core.ord.pred _ bd.known) live (lt.le.trans le)
      (lt.trans_le (Nat.le_of_lt_succ b))
      ((List.mem_append.mp m).resolve_right (by simp [aj,no]))
    refine ⟨_,?_,p.extend e.inner bd rfl lt⟩
    rw [eq,prior,List.append_assoc,List.cons_append]

omit [Fintype V] [DecidableEq F] in
theorem split_odd (h : SplitArm c t u x L) (nd : L.Nodup) : Odd L.length := by
  induction h with
  | last i => simpa [List.toFinset_card_of_nodup nd] using i.odd
  | cons i _ _ _ _ _ ih =>
    obtain ⟨d,b,_⟩ := List.nodup_append.mp nd
    have a := i.odd
    rw [List.toFinset_card_of_nodup d] at a
    obtain ⟨m,hm⟩ := a
    obtain ⟨n,hn⟩ := ih (List.nodup_cons.mp b).2
    exact ⟨m+n+1,by rw [List.length_append,List.length_cons,hm,hn]; omega⟩

/-- The separator block condition follows from the first step after
the cut. This argument also works if the separator is now labeled. -/
theorem terminal_from_suffix (ok : c.ChartSource t)
    (p : c.ArmPart t z) (i : InnerPiece t z)
    (cut : c.ArmSuffix t a v R) (le : c.rank t v ≤ c.rank t z)
    (path : t.path z = t.path (t.parent a) ++ a :: t.frag z)
    (late : Reverse.Later c t (t.parent a) (t.frag z).toFinset) :
    c.ArmTerminal t z := by
  obtain ⟨fr,o⟩ := ok.2.2
  have lt := cut.less.trans_le le
  refine ⟨i,.inr ⟨a,⟨cut.known,cut.edge,i.labeled,fun _ m => (p.member m).1,
    ?_,lt.le,fun e => lt.ne (congrArg (c.rank t) e),late⟩,cut.alive,path⟩⟩
  intro w mw
  have ch := (fr.walks.path _ i.labeled).chain
  have nd := fr.simple _ i.labeled
  rw [path] at ch nd
  have chain := (List.isChain_append.mp ch).2.1
  have simple := (List.nodup_append.mp nd).2.1
  cases eq : t.frag z with
  | nil => simp [eq] at mw
  | cons j l =>
    rw [eq] at chain simple
    have first : j ∈ t.frag z := by rw [eq]; exact List.mem_cons_self
    have ne : a ≠ j := fun e => (List.nodup_cons.mp simple).1 (e.symm ▸ List.mem_cons_self)
    exact ((List.isChain_cons_cons.mp chain).1.of_label o ne (p.member first).1).trans
      ((p.block fr o i.labeled first).trans (p.block fr o i.labeled mw).symm)

/-- No uniqueness premise on unrestricted cross edges is needed. -/
theorem join_suffix_segments (ok : c.ChartSource t)
    (parts : c.ArmParts t) (seals : c.ArmSeals t)
    (lz : t.labeled z = true) (rz : t.retired z = false)
    (left : c.ArmSuffix t z u L) (right : c.ArmSuffix t a v R)
    (cross : CrossOrder c t u v L.toFinset R.toFinset)
    (order : c.rank t (t.parent a) < c.rank t (t.parent z))
    (le : c.rank t v ≤ c.rank t z)
    (path : t.path z = t.path (t.parent a) ++ a :: t.frag z)
    (frag : t.frag z = R ++ L.reverse ++ [z]) :
    c.ArmTerminal t z := by
  have p := parts _ lz rz
  have core := ok.1.1.core ok.2.2.1 ok.1.2.1
  have nd := (ok.2.2.1.simple _ lz).sublist p.suffix.sublist
  rw [frag] at nd
  obtain ⟨pair,_,away⟩ := List.nodup_append.mp nd
  obtain ⟨dr,dl,sep⟩ := List.nodup_append.mp pair
  have dl' : L.Nodup := List.nodup_reverse.mp dl
  obtain ⟨_,l⟩ := left.pieces
  obtain ⟨_,r⟩ := right.pieces
  refine terminal_from_suffix ok p ⟨lz,rz,?_,?_⟩ right le path ?_
  · obtain ⟨m,hm⟩ := split_odd l dl'
    obtain ⟨n,hn⟩ := split_odd r dr
    rw [frag,List.toFinset_card_of_nodup nd]
    exact ⟨n+m+1,by simp only [List.length_append,List.length_reverse,hm,hn,
      List.length_cons,List.length_nil]; omega⟩
  · have disj : Disjoint L.toFinset R.toFinset := by
      exact disjoint_left.mpr fun _ a b => sep _ (List.mem_toFinset.mp b)
        _ (List.mem_reverse.mpr (List.mem_toFinset.mp a)) rfl
    have no : z ∉ (R ++ L.reverse).toFinset := fun m =>
      away _ (List.mem_toFinset.mp m) _ List.mem_cons_self rfl
    have e : (t.frag z).toFinset.erase z = L.toFinset ∪ R.toFinset := by
      rw [frag,List.toFinset_append,show [z].toFinset = ({z} : Finset V) by simp,union_singleton,
        erase_insert no,List.toFinset_append,List.toFinset_reverse,union_comm]
    rw [e]
    exact (l.segments parts seals dl').rigid (r.segments parts seals dr) core disj cross
  · intro j m
    rw [frag,List.toFinset_append,List.toFinset_append,List.toFinset_reverse,
      show [z].toFinset = ({z} : Finset V) by simp] at m
    suffices j ∈ R.toFinset ∨ t.known j = true ∧
        c.rank t (t.parent a) < c.rank t (t.parent j) by
      rcases this with b|⟨k,lt⟩
      · exact right.later _ b
      exact ⟨k,lt.le,fun eq => (lt.ne (congrArg (c.rank t) eq.symm)).elim⟩
    rcases mem_union.mp m with m|m
    · rcases mem_union.mp m with m|m
      · exact .inl m
      exact .inr ⟨(left.later _ m).1,order.trans_le (left.later _ m).2.1⟩
    · obtain rfl := mem_singleton.mp m
      exact .inr ⟨left.known,order⟩

end UMP.HI.Config
