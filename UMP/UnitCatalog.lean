import UMP.UnitAtlasSplit
import UMP.WallSkip

/-!
# The physical data supplied to all wall and root computations

Each record contains two scalar endpoints, four lengths and pointers
to lists. Only the construction scan reads the retained pairs. The
predicate on a pair of original coordinates uses the two owner pages
selected by its price, even for coordinates at the root.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}

abbrev ID (n r N : ℕ) := Slot (Node n r N)

structure Info (n r N : ℕ) where
  tip : Node n r N
  bud : Node n r N
  support : List (Fin n)
  direct : List (Fin n)
  cap : ℕ
  start : ℕ
  room : ℕ
  least : ℕ

def Info.nil (n r N : ℕ) : Info n r N :=
  ⟨.inr (.inr (0,false)),.inr (.inr (0,false)),[],[],0,0,0,0⟩

structure Catalog (n r N : ℕ) (F : Type) where
  atlas : Atlas (Node n r N)
  base : Node n r N → Bool
  level : Node n r N → ℤ
  entry : Node n r N → Node n r N → F
  info : ID n r N → Info n r N
  children : ID n r N → List (ID n r N)
  order : List (ID n r N)
  top : List (ID n r N)
  mate : Node n r N → Option (Node n r N)

variable {d : Desk (Node n r N)} {f : Node n r N → Option (Node n r N)}
    {B : Catalog n r N F}

def countSide (side : Node n r N → Bool) (L : List (Fin n)) (w : Node n r N) (b : Bool) :=
  2 * (L.filter (fun i => side (.inl (i,false)) == b)).length + (decide (side w = b)).toNat

def record (a : Atlas (Node n r N)) (base : Node n r N → Bool)
    (level : Node n r N → ℤ) (f : Node n r N → Option (Node n r N)) (p : ID n r N) :
    Info n r N :=
  let e := a.splitEdge f p
  let L := a.pairs p
  let w := level e.1
  let u := countSide base L e.1
  let room := min L.length (min (2*(p.1:ℤ)+1 - 2*w).toNat (min (u true) (u false)))
  ⟨e.1,e.2,L,a.direct p,L.length,w.toNat,room,a.firstID p⟩

/-- The catalogs are indexed by two-word IDs. This table is initialized
once for all (time, representative) slots. At most one record is kept in
each slot, and values are materialized by one scan in the order shown. -/
def describe [Zero F] (a : Atlas (Node n r N)) (base : Node n r N → Bool)
    (d : Desk (Node n r N)) (R : ReducedData (Node n r N) F) : Catalog n r N F :=
  let f := Atlas.buddy R.edges
  let level := Atlas.price d a.rows.size
  let I := put (fun _ => Info.nil n r N) (record a base level f) a.ring
  let L := a.schedule
  ⟨a,base,level,a.lookup d R.grid,I,collectBins a.parent L,L,
    L.filter (fun p => (a.parent p).isNone),f⟩

def Rows (B : Catalog n r N F) (p : ID n r N) (s : UMP.Selection n)
    (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ) :=
  let H := B.atlas.set p
  let w := B.info p
  w.tip = lookupTip s Z t j H ∧ w.bud = Records.wallBud s Z t j H ∧
  w.support.toFinset = localSupport univ H ∧ w.direct = (Records.directIds s Z t j H).sort (· ≤ ·) ∧
  w.cap = capacity H ∧ w.start = Records.beginAt s Z t j H ∧
  w.room = limit s Z t j H ∧ w.least = minimumID H

structure Fits (B : Catalog n r N F) (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Pivot (Node n r N))) [Field F] : Prop where
  sound : B.atlas.Sound t j
  base : B.base = (setup s Z N).base
  level : B.level = ((setup s Z N).frozen t j).positivePart.level
  tight : B.entry = tightTable s Z t j ps
  info : ∀ p ∈ B.atlas.ring, Rows B p s Z t j
  kids : B.children = B.atlas.children
  order : B.order = B.atlas.schedule
  top : B.top = B.atlas.maximal
  mate : B.mate = Atlas.buddy (undoSources s Z t j ps)

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}

theorem countSide_eq (v : a.Sound t j) (c : Contacts h t j ps)
    (m : p ∈ a.ring) (b : Bool) :
    countSide (setup s Z N).base (a.pairs p) (lookupTip s Z t j (a.set p)) b =
      sideCap s Z t j (a.set p) b := by
  let g := fun i : Fin n => (setup s Z N).base (.inl (i,false)) == b
  have e : ((a.pairs p).filter g).toFinset = localSupport (sideSet s b) (a.set p) := by
    ext i
    have u : (∃ d, Sum.inl (i,d) ∈ a.set p) ↔ Sum.inl (i,false) ∈ a.set p :=
      ⟨by rintro ⟨d,w⟩; exact (c.src.real_complete (v.here s Z m) i d).mp w,fun w => ⟨false,w⟩⟩
    simp only [List.mem_toFinset,List.mem_filter,Atlas.in_pairs,localSupport,mem_filter,u]
    cases b <;> simp [g,setup,sideSet,and_comm]
  have nd := ((v.indices m).imp (fun w => ne_of_lt w)).filter g
  rw [sideCap,← e,List.toFinset_card_of_nodup nd,countSide]

variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}

theorem describe_eq (v : a.Sound t j) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (ok : UnitSearch.Fits d (setup s Z N) t) {R : ReducedData (Node n r N) F}
    (table : R.grid.view = reduced (setup s Z N) t j (ds.map Step2.pivot))
    (edges : R.edges = undoSources s Z t j (ds.map Step2.pivot)) :
    Fits (describe a (setup s Z N).base d R) s Z t j (ds.map Step2.pivot) := by
  have c := scheduleLog_contacts h good big hit
  have lv : Atlas.price d a.rows.size = ((setup s Z N).frozen t j).positivePart.level := by
    rw [v.size]
    exact funext (Atlas.price_eq ok j (Atlas.pred_at h good big hit))
  refine ⟨v,rfl,lv,v.lookup_eq h good big hit ok table,?_,rfl,rfl,rfl,congrArg Atlas.buddy edges⟩
  intro p m
  change p ∈ a.ring at m
  have sup : (a.pairs p).toFinset = localSupport univ (a.set p) := by
    ext i; rw [List.mem_toFinset,Atlas.in_pairs,Atlas.Valid.support c (v.here s Z m)]
  have tm := logged_nodeTime h good big hit (v.here s Z m)
  simp only [Rows,describe,put_eq,ite_eq_left m,record,edges,v.edge c m,lv,v.direct_eq c m,
    sup,v.capacity_eq c m,Records.beginAt,limit,tm,v.stamp m,countSide_eq v c m,v.min_eq m,
    and_self]

end UMP.UnitWall
