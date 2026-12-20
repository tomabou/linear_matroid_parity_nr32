import UMP.HIRecord

/-!
# A single guarded trace for the pivot certificate and the step recorder

Every real transition either keeps both payloads or prepends the same
insertion to both. Suffix lengths fix the two possible ordered names.
The resulting pivot order only depends on the orientations, so comparing
the copy masks of two records is unnecessary.
-/

namespace UMP.HI.Reverse.Recorder
open Frozen Model

variable {V F : Type} [DecidableEq V] [Field F] {O : Set V}
    {M : V → V → F} {s t : State V F} {x y : V} {c : Config V}
    {P : State V F → Prop} {k : ℕ}

/-- A directed name cannot also be present in the opposite direction. -/
def Oriented (D : Finset (V × V)) : Prop :=
  ∀ a b, (a,b) ∈ D → (b,a) ∉ D

/-- Two lists may differ as copy instructions. At each equal suffix
length, the two choices of tip side would give opposite directed names.
Both lists are tested against the same final directed set. -/
theorem Allocated.pivots_eq {ds es : List (Step2 V)} {D : Finset (V × V)}
    (left : Allocated c ds) (right : Allocated c es)
    (len : ds.length = es.length) (orient : Oriented D)
    (a : names ds ⊆ D) (b : names es ⊆ D) :
    ds.map Step2.pivot = es.map Step2.pivot := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons => simp at len
  | cons d ds ih =>
    cases es with
    | nil => simp at len
    | cons e es =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [Allocated,len] at left
      rw [Allocated] at right
      simp only [names,List.map_cons,List.toFinset_cons,Finset.insert_subset_iff] at a b
      have md := a.1
      have me := b.1
      rw [left.1,left.2.1] at md
      rw [right.1,right.2.1] at me
      have same : d.tipRow = e.tipRow := by
        by_contra ne
        have flip : e.tipRow = !d.tipRow := by
          cases hd : d.tipRow <;> cases he : e.tipRow <;> simp [hd,he] at ne ⊢
        rw [flip,Bool.not_not] at me
        exact orient _ _ md me
      have eq : d.pivot = e.pivot := by
        simp only [Step2.pivot,left.1,left.2.1,right.1,right.2.1,same]
      rw [List.map_cons,List.map_cons,eq,ih left.2.2.2 right.2.2.2 len a.2 b.2]

theorem Spec.pivots_eq {ds es : List (Step2 V)}
    (a : Spec c M (s,ds)) (b : Spec c M (s,es)) (h : Oriented s.dummy) :
    ds.map Step2.pivot = es.map Step2.pivot :=
  a.order.pivots_eq b.order (a.length.trans b.length.symm) h a.pairs.le b.pairs.le

/-- The two invariants on exactly the same insertion history. -/
def PairedTrace (c : Config V) (O : Set V) (M : V → V → F) (s : State V F) : Prop :=
  ∃ ds, Spec c M (s,ds) ∧ Log O M s (ds.map Step2.pivot)

theorem PairedTrace.initial (c : Config V) (O : Set V) (M : V → V → F) :
    PairedTrace c O M (c.start M) :=
  ⟨[],start _ _,Log.start _ _⟩

variable [Fintype V]

theorem PairedTrace.discover (h : PairedTrace c O M s) (k : ℕ) {both : Bool}
    (whole : Whole s (c.pair y))
    (good : both = true → Check O c.base s (c.make s x y (c.pair y))) :
    PairedTrace c O M (c.discover s k x y both) := by
  obtain ⟨ds,sp,lg⟩ := h
  cases both
  · refine ⟨ds,sp.keep rfl rfl rfl,lg.keep rfl rfl rfl ?_⟩
    intro i j e
    change (if c.pair y i then y else s.block i) = (if c.pair y j then y else s.block j)
    rw [whole i j e,e]
  · refine ⟨c.make s x y (c.pair y) :: ds,sp.push x y (c.pair y) rfl rfl rfl,
      lg.pivot (good rfl) (coherent_make whole) rfl rfl rfl ?_⟩
    intro i
    let d := c.make s x y (c.pair y)
    change (if d.inside i then d.bud else if c.pair y i then y else s.block i) =
      (if d.inside i then d.bud else s.block i)
    cases e : c.pair y i
    · simp
    · simp [d,Config.make,e]

theorem PairedTrace.merge (h : PairedTrace c O M s) (k : ℕ)
    (good : ∀ f, s.fork x y = some f → f.left = f.right → ∀ g, f.high.head? = some g →
      Check O c.base s (c.make s f.left g (f.inside s))) :
    PairedTrace c O M (c.merge s k x y) := by
  rw [Config.merge]
  cases e : s.fork x y with
  | none => exact h
  | some f =>
    by_cases eq : f.left = f.right
    · simp only [ite_eq_left eq]
      cases he : f.high.head? with
      | none => exact h
      | some g =>
        obtain ⟨ds,sp,lg⟩ := h
        have hw : Whole s (f.inside s) := fun _ _ e => f.whole s e
        refine ⟨c.make s f.left g (f.inside s) :: ds,
          sp.push f.left g (f.inside s) rfl rfl rfl,
          lg.pivot (good f e eq g he) (coherent_make hw) rfl rfl rfl (fun _ => rfl)⟩
    · simp only [ite_eq_right eq]
      obtain ⟨ds,sp,lg⟩ := h
      refine ⟨ds,sp.keep rfl rfl rfl,lg.keep rfl rfl rfl ?_⟩
      intro i j he
      change (if f.inside s i then s.bud f.left else s.block i) =
        (if f.inside s j then s.bud f.left else s.block j)
      rw [f.whole s he,he]

variable [DecidableEq F]

theorem PairedTrace.preserve (h : PairedTrace c O M s) (a : Rules c P O)
    (step : c.model.Mutation P s k t) : PairedTrace c O M t := by
  cases step with
  | grow g hi hj hx hy free arc =>
    obtain ⟨whole,good⟩ := a.grow g hi hj hx hy free arc
    exact h.discover k whole good
  | blossom g hk hl hi hj hx hy arc cross same =>
    exact h.merge k (a.blossom g hk hl hi hj hx hy arc cross same)

theorem PairedTrace.of_changes (a : Rules c P O) {m : ℕ}
    (tr : c.Changes P (c.start M) m s) : PairedTrace c O M s := by
  induction tr with
  | refl => exact .initial _ _ _
  | next _ step ih => exact ih.preserve a step

end UMP.HI.Reverse.Recorder

namespace UMP.HI.Reverse
open Dictionary Cover Config Meter.Augmented Recorder
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Vertex n r (N+1)) F}
    {x y : Vertex n r (N+1)} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Vertex n r (N+1)))}

theorem scheduleLog_spec (T : Stored.Packed F s Z) (N k : ℕ) :
    Good (Spec (setup s Z N) (fill (Stored.unpack T) (N+1)))
      (scheduleLog T N k) (schedule T N k) :=
  measuredSteps_spec (sorted (s := s) (Z := Z) (N := N)) (fill (Stored.unpack T) (N+1)) k

theorem scheduleLog_hit (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    (schedule T N k).1 = .hit t j x y ∧
      Spec (setup s Z N) (fill (Stored.unpack T) (N+1)) (t,ds) := by
  obtain ⟨erase,sp⟩ := scheduleLog_spec T N k
  rw [hit] at sp
  rw [← erase,erasure,hit]
  exact ⟨rfl,sp⟩

theorem scheduleLog_done (done : (scheduleLog T N k).1 = .done (t,ds)) :
    (schedule T N k).1 = .done t ∧
      Spec (setup s Z N) (fill (Stored.unpack T) (N+1)) (t,ds) := by
  obtain ⟨erase,sp⟩ := scheduleLog_spec T N k
  rw [done] at sp
  rw [← erase,erasure,done]
  exact ⟨rfl,sp⟩

theorem execute_paired (hs : Independent A s) (bound : 2*n ≤ N) (k : ℕ) :
    PairedTrace (setup s (Blocks.active A s) N) (Set.range (embed n r (N+1)))
      (chartAt A s N) (execute A s N k).1.state := by
  let c := setup s (Blocks.active A s) N
  let P := c.Context (c.History (chartAt A s N))
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have rules : Rules c P (Set.range (embed n r (N+1))) := rules_of_invariant
    (((input_rankRules hs bound).search (setup_bank bound) ne setup_lines.inv).invariant
      (setup_bank bound) ne) setup_free
  have h := (metered_input hs bound k).2.2.2.2.1
  obtain ⟨m,tr,_⟩ := h
  exact PairedTrace.of_changes rules tr

end UMP.HI.Reverse
