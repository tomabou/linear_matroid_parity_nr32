import UMP.UnitBank

/-!
# Physical names for the shared entrances and individual exits

Each child row is already an array. The option of an offset identifies
an exit, including a single placeholder when the entire row is empty.
The special helper is also used to label the anchor in the full table.
The test slot will have no label. No support comparison is needed.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}

abbrev Ticket (n r N : ℕ) := Fin n ⊕ ID n r N × ℕ × Option ℕ

inductive Tag (n r N : ℕ) where
  | atom (e : Fin n) (b : Bool)
  | enter (q : ID n r N) (k : ℕ)
  | exit (q : ID n r N) (k : ℕ) (i : Option ℕ)
  | helper
  deriving DecidableEq

def label : Ticket n r N → Bool → Tag n r N
  | .inl i,b => .atom i b
  | .inr (q,k,i),b => if b then .exit q k i else .enter q k

def indices (v : Row n r N F) : List (Option ℕ) :=
  if v.size = 0 then [none] else (List.range v.size).map some

def stairs (D : Bank n r N F) (q : ID n r N) (L : ℕ) :=
  (List.range' 1 L).flatMap fun k => (indices (D q k)).map (Prod.mk k)

def tickets (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) : List (Ticket n r N) :=
  (B.info p).direct.map Sum.inl ++
  (B.children p).flatMap fun q =>
    (stairs D q (highest B D q)).map fun z => .inr (q,z)

def support (D : Bank n r N F) (q : ID n r N) (k i : ℕ) :=
  members (choiceAt (D q k) i)

def Tag.see (a : Atlas (Node n r N)) (D : Bank n r N F) : Tag n r N → Visible.PortID n r N
  | .atom u b => .atom u b
  | .enter q k => .enter (a.set q) k
  | .exit q k i => .exit (a.set q) k (i.map (support D q k))
  | .helper => .helper

def Tag.Good (a : Atlas (Node n r N)) (D : Bank n r N F) : Tag n r N → Prop
  | .atom .. | .helper => True
  | .enter q _ => q ∈ a.ring
  | .exit q k i => q ∈ a.ring ∧ i ∈ indices (D q k)

def legal (a : Atlas (Node n r N)) (D : Bank n r N F) : Ticket n r N → Prop
  | .inl _ => True
  | .inr (q,k,i) => q ∈ a.ring ∧ i ∈ indices (D q k)

theorem label_good {D : Bank n r N F} {z : Ticket n r N} (m : legal a D z) (b : Bool) :
    Tag.Good a D (label z b) := by
  rcases z with e|⟨q,k,i⟩
  · trivial
  cases b
  · exact m.1
  exact m

theorem index_bound {v : Row n r N F} {i : ℕ} (m : some i ∈ indices v) :
    i < v.size := by
  unfold indices at m
  split at m
  · simp at m
  · simpa using m

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}

theorem seen_unique (w : a.Sound t j) (d : Aligned a D prev) {x y : Tag n r N}
    (mx : Tag.Good a D x) (my : Tag.Good a D y)
    (e : Tag.see a D x = Tag.see a D y) : x = y := by
  cases x <;> cases y <;> simp only [Tag.see,reduceCtorEq,Tag.atom.injEq,
    Tag.enter.injEq,Tag.exit.injEq,Visible.PortID.atom.injEq,Visible.PortID.enter.injEq,
    Visible.PortID.exit.injEq] at e ⊢ <;> try contradiction
  · exact e
  · exact ⟨w.inj mx my e.1,e.2⟩
  · rename_i u k b v l c
    obtain ⟨eq,ek,o⟩ := e
    have sv := w.inj mx.1 my.1 eq
    subst v l
    refine ⟨rfl,rfl,?_⟩
    cases b <;> cases c <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,
      reduceCtorEq] at o ⊢
    rw [← (d u mx.1 k).unique (index_bound mx.2),← (d u mx.1 k).unique (index_bound my.2)]
    exact congrArg (fun r => (prev (a.set u) k).ids.idxOf r) o

def explain (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (H : Wall n r N) (prev : Cache n r N F) (a : Atlas (Node n r N))
    (D : Bank n r N F) : Ticket n r N → Records.Pair n r N F
  | .inl e => Records.direct s Z t j e
  | .inr (q,k,i) => Records.materialize s Z t j H (a.set q) (prev (a.set q))
      (k,i.map (support D q k))

theorem see_label (z : Ticket n r N) (b : Bool) :
    Tag.see a D (label z b) = Visible.label (explain s Z t j H prev a D z,b) := by
  rcases z with e|⟨q,k,i⟩ <;> cases b <;> rfl

theorem indices_eq (d : Aligned a D prev) (m : q ∈ a.ring) (k : ℕ) :
    (indices (D q k)).map (Option.map (support D q k)) = Records.options (prev (a.set q)) k := by
  have z := d q m k
  unfold indices Records.options
  by_cases e : (D q k).size = 0
  · rw [ite_eq_left e,ite_eq_left (z.empty.mp e)]; rfl
  rw [ite_eq_right e,ite_eq_right (mt z.empty.mpr e),← z.all]
  simp only [List.map_map,Function.comp_def,Option.map_some,support]

theorem stairs_eq (w : Fits B s Z t j ps) (d : Aligned B.atlas D prev) (m : q ∈ B.atlas.ring) :
    (stairs D q (highest B D q)).map (fun z => (z.1,z.2.map (support D q z.1))) =
      Records.ladder (B.atlas.set q) (prev (B.atlas.set q)) := by
  rw [stairs,highest_eq w d m,Records.ladder,List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  simp only [← indices_eq d m,List.map_map,Function.comp_def]

end UMP.UnitWall
