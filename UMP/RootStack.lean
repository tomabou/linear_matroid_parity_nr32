import UMP.RootProfileOrder

/-!
# Stateful comparisons of same-level targets

A source comparator is extended by rectangular numerical panels. An actual
answer contains the pair of rows at every panel, ending at two distinct live
sources. The mutable registry is a product of permanent class maps, one
per input level. There is no oracle for comparing lower directions.

The field towers occur only in correctness proofs. Visits include live-row
filter passes, the three cursors including the stopping rows, and all child
visits. They do not measure RAM instructions or class-map implementation.
-/

namespace UMP.Root.UnitStep.Stack
open UMP.Profile Cursor

variable {F K R S T X J : Type} [Field F] [Field K]

structure Answer (S T : Type) where
  state : S
  out : Option T
  visits : ℕ

structure Engine (R S T : Type) where
  active : R → Bool
  ask : R → R → S → Answer S T
  cap : ℕ
  toll : ℕ
  bank : S → ℕ

/-- A successful answer includes all earlier row pairs. -/
abbrev Path (R T : Type) := (R × R) × T
abbrev Registry (R S : Type) := (R → R) × S

/-- The price of a miss is at most the local cap, after charging the
drop in the registry potential. A hit additionally pays the lower stack. -/
def Check (q : Engine R S T) (r : R → X → K) (ok : S → Prop)
    (chain : R → R → T → Prop) (trace : R → R → T → S → Prop)
    (u v : R) (s : S) (b : Answer S T) : Prop :=
  ok b.state ∧
  b.visits + q.bank b.state ≤ q.bank s + q.cap + (if b.out.isSome then q.toll else 0) ∧
  (∀ t, b.out = some t → chain u v t ∧ trace u v t b.state) ∧
  (b.out = none → ¬ Independent (r u) (r v))

structure Exact (q : Engine R S T) (r : R → X → K) (ok : S → Prop)
    (chain : R → R → T → Prop) (trace : R → R → T → S → Prop) : Prop where
  screen : ∀ i, q.active i = true ↔ r i ≠ 0
  sound : ∀ i j t, chain i j t → Independent (r i) (r j)
  run : ∀ i j s, ok s → Check q r ok chain trace i j s (q.ask i j s)

variable {q : Engine R S T} {r : R → X → K} {ok : S → Prop}
    {chain : R → R → T → Prop} {trace : R → R → T → S → Prop}

theorem Exact.none_iff (h : Exact q r ok chain trace) (i j : R) {s : S} (hs : ok s) :
    (q.ask i j s).out = none ↔ ¬ ∃ t, chain i j t := by
  obtain ⟨_,_,yes,no⟩ := h.run i j s hs
  constructor
  · rintro eq ⟨t,ht⟩
    exact no eq (h.sound _ _ _ ht)
  · intro neg
    cases eq : (q.ask i j s).out with
    | none => rfl
    | some t => exact False.elim (neg ⟨t,(yes t eq).1⟩)

theorem Exact.success_iff (h : Exact q r ok chain trace) (i j : R) {s : S} (hs : ok s) :
    (q.ask i j s).out.isSome = true ↔ Independent (r i) (r j) := by
  obtain ⟨_,_,yes,no⟩ := h.run i j s hs
  cases eq : (q.ask i j s).out with
  | none => simp [no eq]
  | some t => exact ⟨fun _ => h.sound _ _ _ (yes t eq).1,fun _ => rfl⟩

def start [DecidableEq R] (a : R → Bool) : Engine R Unit Unit where
  active := a
  ask i j _ := ⟨(),if (initial a).test i j then some () else none,1⟩
  cap := 1
  toll := 0
  bank _ := 0

def Base (a : R → Bool) (i j : R) (_ : Unit) : Prop :=
  a i = true ∧ a j = true ∧ i ≠ j

theorem start_exact (F : Type) [Field F] [DecidableEq R] (a : R → Bool) :
    Exact (start a) (source F a) (fun _ => True) (Base a) (fun _ _ _ _ => True) := by
  refine ⟨fun i => (source_live F a i).symm,?_,?_⟩
  · rintro i j _ ⟨hi,hj,ne⟩
    exact source_pair F hi hj ne
  · intro i j s _
    have iff' := (initial_exact F a).2 i j
    cases eq : (initial a).test i j
    · rw [eq] at iff'
      simp [Check,start,eq,← iff']
    · have yes : Base a i j () := by simpa [initial,Base] using eq
      simp [Check,start,eq,Base]
      exact yes

/-- Evaluate the lookups on an explicit order once. This is a list-based
reference implementation. A lookup index need not be declared on every
type, and the correctness equation holds even for incomplete orders. -/
def cache [DecidableEq R] (xs : List R) (f : R → S) : R → S :=
  let data := xs.map (fun i => (i,f i))
  fun i => match data.lookup i with
  | some z => z
  | none => f i

theorem cache_eq [DecidableEq R] (xs : List R) (f : R → S) : cache xs f = f := by
  funext i
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases eq : i = j
    · subst j
      simp [cache]
    · simpa [cache,List.lookup,show (i == j) = false from beq_eq_false_iff_ne.mpr eq] using ih

/-- Capture both current names before creating the replacement function. -/
def combine [DecidableEq R] (color : R → R) (e f : R) : R → R :=
  let x := color e
  let y := color f
  fun i => let z := color i; if z = y then x else z

section Step

variable [DecidableEq F] [DecidableEq R]

/-- Alpha and gamma remain fixed. Beta stops on the hit itself. The
child's registry survives both branches, including every failed descent. -/
def climb (q : Engine R S T) (c d : R → F) (a : R) (g : Option R) :
    ℕ → (R → R) → S → List R → Answer (Registry R S) (Path R T)
  | 0, color, s, _ => ⟨(color,s),none,0⟩
  | fuel + 1, color, s, tail =>
    let p := seek (beta c d a color) tail
    match choose c d color a p.rest.head? g with
    | none => ⟨(color,s),none,p.visits⟩
    | some (e,f) =>
      let b := q.ask e f s
      match b.out with
      | some t => ⟨(color,b.state),some ((e,f),t),p.visits+b.visits⟩
      | none =>
        let u := climb q c d a g fuel (combine color e f) b.state p.rest
        ⟨u.state,u.out,p.visits+b.visits+u.visits⟩

variable [Fintype R]

def compare (q : Engine R S T) (xs : List R) (c d : R → F) (s : Registry R S) :
    Answer (Registry R S) (Path R T) :=
  let rows := xs.filter q.active
  let u := seek (fun i => decide (Incident c d i)) rows
  match u.rest.head? with
  | none => ⟨s,none,xs.length+u.visits⟩
  | some a =>
    let v := seek (fun i => decide (Cross c d a i)) rows
    let z := climb q c d a v.rest.head? (Fintype.card R + 1) s.1 s.2 rows
    ⟨z.state,z.out,xs.length+u.visits+v.visits+z.visits⟩

def Engine.step (q : Engine R S T) (xs : List R) (A : J → R → F) :
    Engine J (Registry R S) (Path R T) where
  active := let live := cache xs q.active
            fun i => (xs.find? (nz (masked live (A i)))).isSome
  ask i j := compare q xs (A i) (A j)
  cap := 4*xs.length + Fintype.card R + 1
  toll := q.cap + q.toll
  bank s := q.bank s.2 + numClasses s.1 * q.cap

end Step

def Valid (r : R → X → K) (ok : S → Prop) (s : Registry R S) : Prop :=
  Sound r s.1 ∧ ok s.2

/-- All stacks of nonzero minors are candidates, including those never
selected by the cursor order. -/
def Chain (A : J → R → F) (chain : R → R → T → Prop) (i j : J) (path : Path R T) : Prop :=
  Cross (A i) (A j) path.1.1 path.1.2 ∧ chain path.1.1 path.1.2 path.2

def Trace [DecidableEq R] (rows : List R) (A : J → R → F)
    (trace : R → R → T → S → Prop) (i j : J) (path : Path R T) (s : Registry R S) : Prop :=
  OrderedPivot rows (A i) (A j) s.1 path.1.1 path.1.2 ∧ trace path.1.1 path.1.2 path.2 s.2

theorem Valid.fresh (r : R → X → K) {s : S} (hs : ok s) : Valid r ok (id,s) := by
  refine ⟨?_,hs⟩
  intro i j eq
  change i = j at eq
  subst j
  exact fun _ _ => mul_comm _ _


section Verification

variable [DecidableEq F] [DecidableEq R] [Fintype R]
variable {rows : List R} {c d : R → F} {color : R → R} {s : S}

omit [Fintype R] in
private theorem no_pair (order : ∀ i, i ∈ rows ↔ r i ≠ 0) (hc : Sound r color)
    (miss : scan rows c d color = none) (i j : R) (cross : Cross c d i j) :
    ¬ Independent (r i) (r j) := by
  intro ind
  exact (independent_iff _ _).mp ind (hc _ _ <| scan_miss miss i
    ((order i).mpr (liveLeft ind)) j ((order j).mpr (liveLeft (swap ind))) cross)

/-- Before the outer filtering and alpha/gamma costs. The extra unit of
fuel pays for re-reading beta after each rejected child. -/
private def PartialCheck (q : Engine R S T) (r : R → X → K) (ok : S → Prop)
    (chain : R → R → T → Prop) (trace : R → R → T → S → Prop)
    (rows : List R) (c d : R → F) (color : R → R) (s : S) (budget : ℕ)
    (b : Answer (Registry R S) (Path R T)) : Prop :=
  Valid r ok b.state ∧
  b.visits + (q.bank b.state.2 + numClasses b.state.1 * q.cap) ≤
    q.bank s + numClasses color * q.cap + budget + (if b.out.isSome then q.cap + q.toll else 0) ∧
  (∀ t, b.out = some t →
    (Cross c d t.1.1 t.1.2 ∧ chain t.1.1 t.1.2 t.2) ∧
    (OrderedPivot rows c d b.state.1 t.1.1 t.1.2 ∧ trace t.1.1 t.1.2 t.2 b.state.2)) ∧
  (b.out = none → ∀ i j, Cross c d i j → ¬ Independent (r i) (r j))

private theorem Exact.climb (h : Exact q r ok chain trace)
    (order : ∀ i, i ∈ rows ↔ r i ≠ 0) {a : R}
    (ha : rows.find? (fun i => decide (Incident c d i)) = some a)
    {tail : List R} {fuel : ℕ}
    (hc : Sound r color) (hs : ok s) (enough : numClasses color < fuel)
    (ready : Ready rows tail (beta c d a color)) :
    PartialCheck q r ok chain trace rows c d color s (tail.length + fuel)
      (Stack.climb q c d a (rows.find? (fun i => decide (Cross c d a i))) fuel color s tail) := by
  induction fuel generalizing color s tail with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    have cost := seek_bound (beta c d a color) tail
    rw [Stack.climb]
    simp only [choose_eq_scan c d color ha ready]
    cases out : scan rows c d color with
    | none =>
      refine ⟨⟨hc,hs⟩,?_,fun _ eq => by contradiction,fun _ => no_pair order hc out⟩
      dsimp
      omega
    | some pair =>
      obtain ⟨e,f⟩ := pair
      have picked := scan_order out
      dsimp only
      obtain ⟨next,work,yes,no⟩ := h.run e f s hs
      cases ans : (q.ask e f s).out with
      | some t =>
        obtain ⟨win,tr⟩ := yes t ans
        refine ⟨⟨hc,next⟩,?_,?_,fun eq => by contradiction⟩
        · simp only [ans,Option.isSome_some,↓reduceIte] at work
          dsimp
          omega
        · rintro t' eq
          cases eq
          exact ⟨⟨picked.cross,win⟩,picked,tr⟩
      | none =>
        obtain ⟨me,mf⟩ := scan_mem out
        have failed : Parallel (r e) (r f) :=
          of_not_not fun hn => no ans ((independent_iff _ _).mpr hn)
        have sound' := joinSound hc ((order _).mp me) ((order _).mp mf) failed
        have dec := merge_decreases color e f picked.diff
        have paid := Nat.mul_le_mul_right q.cap dec
        rw [Nat.succ_mul] at paid
        obtain ⟨ok',cost',yes',no'⟩ := ih sound' next (by omega)
          (ready.coarsen (coarser_merge color e f))
        refine ⟨ok',?_,yes',no'⟩
        simp only [ans,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at work
        simp only [show combine color e f = merge color e f from rfl]
        omega

theorem Exact.step (h : Exact q r ok chain trace) (σ : F →+* K)
    (xs : List R) (covers : ∀ i, i ∈ xs) (A : J → R → F) :
    Exact (q.step xs A) (fun j => pass r (σ ∘ A j)) (Valid r ok)
      (Chain A chain) (Trace (xs.filter q.active) A trace) := by
  have order : ∀ i, i ∈ xs.filter q.active ↔ r i ≠ 0 := by simp [covers,h.screen]
  have iff' (i j : J) : Independent (pass r (σ ∘ A i)) (pass r (σ ∘ A j)) ↔
      ∃ e f, Cross (A i) (A j) e f ∧ Independent (r e) (r f) := by
    rw [pass_pair]
    simp only [Cross,Function.comp_apply,← map_mul,ne_eq,σ.injective.eq_iff]
  constructor
  · intro i
    have gap : Gap xs xs (masked q.active (A i)) := ⟨[],rfl,by simp⟩
    have eq := probe_zero σ covers h.screen gap
    rw [gap.hit] at eq
    simp only [Engine.step,cache_eq,Option.isSome_iff_ne_none,ne_eq,eq]
  · intro i j t win
    exact (iff' _ _).mpr ⟨_,_,win.1,h.sound _ _ _ win.2⟩
  · rintro i j ⟨color,s⟩ ⟨hc,hs⟩
    change Sound r color at hc
    change ok s at hs
    have first := (seek_bound (fun e => decide (Incident (A i) (A j) e)) (xs.filter q.active)).2
    have size := List.length_filter_le q.active xs
    simp only [Engine.step,compare,seek_first]
    cases ha : (xs.filter q.active).find? (fun e => decide (Incident (A i) (A j) e)) with
    | none =>
      refine ⟨⟨hc,hs⟩,?_,fun _ eq => by contradiction,?_⟩
      · dsimp
        omega
      · intro _ yes
        obtain ⟨e,f,cross,ind⟩ := (iff' _ _).mp yes
        exact List.find?_eq_none.mp ha e ((order _).mpr (liveLeft ind)) (decide_eq_true cross.left)
    | some a =>
      have third := (seek_bound (fun e => decide (Cross (A i) (A j) a e)) (xs.filter q.active)).2
      have bound : numClasses color ≤ Fintype.card R :=
        (Finset.card_image_le).trans (Finset.card_univ.le)
      obtain ⟨next,work,yes,no⟩ := h.climb order ha hc hs (Nat.lt_succ_of_le bound)
        (tail := xs.filter q.active) (fun _ _ => rfl)
      refine ⟨next,?_,yes,?_⟩
      · simp only [Nat.succ_eq_add_one] at work
        dsimp only
        omega
      · intro eq ind
        obtain ⟨e,f,cross,hit⟩ := (iff' _ _).mp ind
        exact no eq e f cross hit

end Verification
end UMP.Root.UnitStep.Stack
