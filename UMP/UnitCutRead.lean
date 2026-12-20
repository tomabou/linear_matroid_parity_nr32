import UMP.UnitSignal

/-! # Scalar tests and ordered readers for positive cuts

Each completed page contains disjoint maximal cuts. The two owner
identifiers on one page suffice to test crossing. The first nonempty
slot for a tip gives its smallest enclosing positive cut.
-/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Dictionary Augment Cover Finset

variable {V F : Type} [DecidableEq V] {k j i : ℕ}
    {l : List (Page V)} {L : List V} {s : State V F} {c : Config V} {H : Finset V}
    {q : Page V} {e : V × V}

theorem Diary.back (h : Diary L l s k) {q : Page V} (m : q ∈ l) :
    ∃ i < k, Page.Valid L q s i := by
  obtain ⟨i,atQ⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr m)
  have lt : i < k := by
    simpa [h.size] using (List.getElem?_eq_some_iff.mp atQ).choose
  obtain ⟨p,eq,v⟩ := h.rows i lt
  cases Option.some.inj (eq.symm.trans atQ)
  exact ⟨i,lt,v⟩

theorem Page.Valid.split (v : Page.Valid L q s i) (e : V × V) :
    q.owner e.1 ≠ q.owner e.2 ↔ ∃ b ∈ q.names, Frozen.Cross (q.set b) e := by
  have mk (x y : V) {b} (hx : q.owner x = some b) (hy : q.owner y ≠ some b) :
      b ∈ q.names ∧ x ∈ q.set b ∧ y ∉ q.set b := by
    obtain ⟨inQ,m⟩ := (v.owner _ _).mp hx
    exact ⟨inQ,m,fun l => hy ((v.owner _ _).mpr ⟨inQ,l⟩)⟩
  constructor
  · intro ne
    cases h : q.owner e.1 with
    | some b =>
      obtain ⟨p,m,n⟩ := mk _ _ h (h ▸ Ne.symm ne)
      exact ⟨b,p,fun eq => n (eq.mp m)⟩
    | none =>
      cases f : q.owner e.2 with
      | none => exact (ne (h.trans f.symm)).elim
      | some b =>
        obtain ⟨p,m,n⟩ := mk _ _ f (f ▸ ne)
        exact ⟨b,p,fun eq => n (eq.mpr m)⟩
  · rintro ⟨b,m,cross⟩ eq
    exact cross (by simpa only [v.owner,m,true_and] using
      (show q.owner e.1 = some b ↔ q.owner e.2 = some b by rw [eq]))

def separated (l : List (Page V)) (e : V × V) :=
  l.any fun q => decide (q.owner e.1 ≠ q.owner e.2)

theorem Diary.appears (h : Diary L l s k) (c : Config V) (H : Finset V) :
    (∃ q ∈ l, ∃ b ∈ q.names, q.set b = H) ↔
      H ∈ s.cuts ∧ s.tick H < (c.view s).nextTick k H := by
  constructor
  · rintro ⟨q,m,b,u,rfl⟩
    obtain ⟨i,lt,v⟩ := h.back m
    obtain ⟨a,r,w⟩ := (active_time c lt).mp (v.source _ u).1
    exact ⟨a,r.trans_lt w⟩
  · intro p
    obtain ⟨lt,act⟩ := (active_first c s H k).mpr p
    obtain ⟨q,m,v⟩ := h.rows _ lt
    exact ⟨q,List.mem_reverse.mp (List.mem_of_getElem? m),v.covers H act⟩

theorem Diary.keeps (h : Diary L l s k) (c : Config V) (mem : e ∈ s.dummy) :
    separated l e = true ↔ e ∈ (c.view s).retained k s.dummy := by
  simp only [separated,List.any_eq_true,decide_eq_true_eq,
    Model.Frame.retained,mem_filter,mem,true_and]
  constructor
  · rintro ⟨q,m,ne⟩
    obtain ⟨_,_,v⟩ := h.back m
    obtain ⟨b,u,cross⟩ := (v.split e).mp ne
    obtain ⟨a,lt⟩ := (h.appears c _).mp ⟨q,m,b,u,rfl⟩
    exact ⟨_,a,lt,cross⟩
  · rintro ⟨H,a,lt,cross⟩
    obtain ⟨q,m,b,u,rfl⟩ := (h.appears c H).mpr ⟨a,lt⟩
    obtain ⟨_,_,v⟩ := h.back m
    exact ⟨q,m,(v.split _).mpr ⟨b,u,cross⟩⟩

def discard (l : List (Page V)) (p : Frozen.Pivot V) :=
  !separated l (Model.Frame.Named p)

theorem Diary.drop (h : Diary L l s k) (c : Config V) {p : Frozen.Pivot V}
    (mem : Model.Frame.Named p ∈ s.dummy) : discard l p = c.dropPivot s k p := by
  apply Bool.eq_iff_iff.mpr
  simp only [discard,Bool.not_eq_true',dropPivot,decide_eq_true_eq]
  rw [← h.keeps c mem]
  simp

end UMP.UnitSearch
