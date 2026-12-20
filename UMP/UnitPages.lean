import UMP.UnitEpoch
import UMP.UnitDesk

/-!
# A linear scan for the level of maximal cuts

The vertex list is in physical ID order. Distributing its entries by
representative, from right to left, builds the different ordered
member lists simultaneously. Pages contain copies of scalar values
and never retain a reference into a mutable desk.
-/

namespace UMP.UnitSearch
open HI HI.Config

structure Page (V : Type) where
  names : List V
  groups : V → List V
  owner : V → Option V
  time : V → ℕ

variable {V F : Type} {L : List V} {s t : State V F} {q : Page V} {p : Desk V}
    {c : Config V} {k i : ℕ}

def All (L : List V) := L.Nodup ∧ ∀ z, z ∈ L

variable [DecidableEq V]

def fillBins (who : V → Option V) : List V → StoredCol V (List V)
  | [] => ⟨fun _ => []⟩
  | z :: l =>
    let a := fillBins who l
    match who z with
    | some b => ⟨Function.update a.get b (z :: a.get b)⟩
    | none => a

/-- A single backwards distribution. Force the traversal before
the resulting column is read at an individual representative. -/
@[macro_inline] def collectBins (who : V → Option V) (l : List V) : V → List V :=
  (fillBins who l).get

theorem collectBins_cons (who : V → Option V) (z : V) (l : List V) :
    collectBins who (z :: l) =
      let a := collectBins who l
      match who z with
      | some b => Function.update a b (z :: a b)
      | none => a := by
  unfold collectBins
  rw [fillBins]
  cases who z <;> rfl

theorem collectBins_eq (who : V → Option V) (l : List V) (b : V) :
    collectBins who l b = l.filter fun z => who z == some b := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [collectBins_cons]
    cases h : who z with
    | none => simp [h,ih]
    | some a =>
      by_cases eq : b = a
      · subst a; simp [h,ih]
      · simp [h,eq,Ne.symm eq,ih]

def current (p : Desk V) (b : V) := p.dir.name b == b && (p.born b).isSome

def bidder (p : Desk V) (x : V) : Option V :=
  let b := p.dir.name x
  if x != b && current p b then some b else none

def page (p : Desk V) (L : List V) : Page V :=
  let keys := L.filter (current p)
  let own := put (fun _ => none) (bidder p) L
  ⟨keys,collectBins own L,own,put (fun _ => 0) (fun z => (p.born z).getD 0) keys⟩

namespace Page

def set (q : Page V) (b : V) := (q.groups b).toFinset

structure Valid (L : List V) (q : Page V) (s : State V F) (k : ℕ) : Prop where
  nd : q.names.Nodup
  owner : ∀ b z, q.owner z = some b ↔ b ∈ q.names ∧ z ∈ q.set b
  source : ∀ b ∈ q.names, Active s k (q.set b) ∧ q.time b = s.tick (q.set b)
  order : ∀ b ∈ q.names, q.groups b = L.filter (fun x => decide (x ∈ q.set b))
  covers : ∀ H, Active s k H → ∃ b ∈ q.names, q.set b = H
  nonempty : ∀ b ∈ q.names, (q.set b).Nonempty

theorem bidder_eq (p : Desk V) (b z : V) :
    bidder p z = some b ↔ current p b = true ∧ p.dir.name z = b ∧ z ≠ b := by
  dsimp only [bidder]
  by_cases e : p.dir.name z = b
  · simp [e]; tauto
  · split <;> simp [e]

theorem valid [Fintype V] (ok : Fits p c s) (byk : By s k) (all : All L) :
    Valid L (page p L) s k := by
  have names (b) : b ∈ (page p L).names ↔ current p b = true := by
    simp [page,all.2]
  have act (b) : b ∈ (page p L).names ↔ s.block b = b ∧ ∃ i, p.born b = some i := by
    simp only [names,current,ok.names,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists]
  have owners (b z) : (page p L).owner z = some b ↔
      b ∈ (page p L).names ∧ s.block z = b ∧ z ≠ b := by
    rw [names]
    change put (fun _ => none) (bidder p) L z = some b ↔ _
    rw [put_eq,ite_eq_left (all.2 z),bidder_eq,ok.names]
  have members (b z) : z ∈ (page p L).set b ↔ (page p L).owner z = some b := by
    change z ∈ (collectBins (page p L).owner L b).toFinset ↔ _
    simp [collectBins_eq,all.2]
  have asSet (b) (m : b ∈ (page p L).names) : (page p L).set b = body s b := by
    ext z
    simp only [members,owners,m,true_and,in_body]
  constructor
  · exact all.1.filter _
  · intro b z; simp only [members,owners,and_self_left]
  · intro b m
    obtain ⟨e,i,v⟩ := (act b).mp m
    rw [asSet b m]
    refine ⟨(ok.front.active byk).mpr ⟨b,i,e,v,rfl⟩,?_⟩
    change put _ (fun z => (p.born z).getD 0) (page p L).names b = _
    rw [put_eq,ite_eq_left m,v,(ok.front.sound b i e v).2]
    rfl
  · intro b _
    change collectBins (page p L).owner L b = _
    rw [collectBins_eq]
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    simp [members]
  · intro H m
    obtain ⟨b,i,e,v,rfl⟩ := (ok.front.active byk).mp m
    have mem := (act b).mpr ⟨e,i,v⟩
    exact ⟨b,mem,asSet b mem⟩
  · intro b m
    obtain ⟨e,i,v⟩ := (act b).mp m
    rw [asSet b m]
    exact ok.front.nonempty _ (ok.front.sound _ _ e v).1

theorem Valid.step (v : Valid L q s i) (a : Change s t k) (lt : i < k) :
    Valid L q t i := by
  refine ⟨v.nd,v.owner,?_,v.order,fun H h => v.covers H ((a.prior lt).mp h),v.nonempty⟩
  intro b m
  obtain ⟨h,e⟩ := v.source _ m
  exact ⟨(a.prior lt).mpr h,e.trans (a.keep _ h.1).2.symm⟩

end Page

/-- Newest completed round first. The final conversion to an array
is one reversal and one indexed copy. -/
structure Diary (L : List V) (book : List (Page V)) (s : State V F) (k : ℕ) : Prop where
  bound : By s k
  size : book.length = k
  rows : ∀ i < k, ∃ row, book.reverse[i]? = some row ∧ Page.Valid L row s i

variable {book : List (Page V)}

theorem Diary.start (L : List V) (c : Config V) (A : V → V → F) :
    Diary L [] (c.start A) 0 := by
  constructor <;> simp [By,Config.start]

theorem Diary.next (h : Diary L book s k) (a : Change s t k) : Diary L book t k := by
  refine ⟨h.bound.step a,h.size,?_⟩
  intro i hi
  obtain ⟨r,e,v⟩ := h.rows i hi
  exact ⟨r,e,v.step a hi⟩

theorem Diary.endRound [Fintype V] (h : Diary L book s k) (fit : Fits p c s) (all : All L) :
    Diary L (page p L :: book) s (k+1) := by
  refine ⟨fun H m => Nat.le_succ_of_le (h.bound H m),by simp [h.size],?_⟩
  intro i hi
  rw [List.reverse_cons]
  by_cases e : i < k
  · obtain ⟨r,p,v⟩ := h.rows _ e
    rw [List.getElem?_append_left (by simpa [h.size] using e)]
    exact ⟨r,p,v⟩
  have eq : i = k := by omega
  rw [List.getElem?_append_right (by simp [h.size,eq])]
  exact ⟨_,by simp [h.size,eq],eq.symm ▸ Page.valid fit h.bound all⟩

end UMP.UnitSearch
