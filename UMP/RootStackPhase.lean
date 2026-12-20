import UMP.RootStackUpdate

/-!
# From a list of central pairs to a persistent numerical run

A rejected central target is never opened again. A successful pair
commits all pivots and is retired too. Thus one pass suffices even
though the numerical panels and the active sets change after each hit.
-/

namespace UMP.Root.UnitStep.Stack
open UMP.Profile

variable {F K R S T X M : Type} [Field F] [Field K] [DecidableEq R]
    {q : Engine R S T} {r : R → X → K} {ok : S → Prop}
    {chain : R → R → T → Prop} {trace : R → R → T → S → Prop}

def openPair (q : Engine R S T) (i j : R) (s : Registry R S) : Answer (Registry R S) T :=
  if q.active i = true ∧ q.active j = true ∧ s.1 i ≠ s.1 j then
    let b := q.ask i j s.2
    match b.out with
    | some t => ⟨(s.1,b.state),some t,b.visits⟩
    | none => ⟨(combine s.1 i j,b.state),none,b.visits⟩
  else ⟨s,none,0⟩

variable [Fintype R]

def credit (q : Engine R S T) (s : Registry R S) : ℕ := q.bank s.2 + numClasses s.1 * q.cap

theorem Exact.openPair (h : Exact q r ok chain trace) (i j : R)
    {s : Registry R S} (hs : Valid r ok s) :
    let b := Stack.openPair q i j s
    Valid r ok b.state ∧
    b.visits + credit q b.state ≤ credit q s + (if b.out.isSome then q.cap + q.toll else 0) ∧
    (∀ t, b.out = some t → chain i j t ∧ trace i j t b.state.2) ∧
    (b.out = none → ¬ Independent (r i) (r j)) := by
  unfold Stack.openPair
  split
  · rename_i live
    obtain ⟨next,cost,win,neg⟩ := h.run i j _ hs.2
    dsimp only
    cases eq : (q.ask i j s.2).out with
    | none =>
      have fail := neg eq
      have tied : Parallel (r i) (r j) :=
        of_not_not fun hn => fail ((independent_iff _ _).mpr hn)
      have paid := Nat.mul_le_mul_right q.cap (merge_decreases s.1 i j live.2.2)
      rw [Nat.succ_mul] at paid
      refine ⟨⟨joinSound hs.1 ((h.screen _).mp live.1) ((h.screen _).mp live.2.1) tied,next⟩,
        ?_,fun _ eq' => by contradiction,fun _ => fail⟩
      simp only [eq,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at cost
      simp [credit,show combine s.1 i j = merge s.1 i j from rfl]
      omega
    | some t =>
      refine ⟨⟨hs.1,next⟩,?_,?_,fun eq' => by contradiction⟩
      · simp only [eq,Option.isSome_some,↓reduceIte] at cost
        simp [credit]
        omega
      · intro t' hit
        cases hit
        exact win t eq
  · rename_i inactive
    refine ⟨hs,by simp,fun _ eq => by contradiction,?_⟩
    intro _ ind
    exact inactive ⟨(h.screen _).mpr (liveLeft ind),(h.screen _).mpr (liveLeft (swap ind)),
      fun eq => (independent_iff _ _).mp ind (hs.1 _ _ eq)⟩

omit [Fintype R] in
def findNext (q : Engine R S T) :
    List (R × R) → Registry R S → Answer (Registry R S) (Path R T)
  | [], s => ⟨s,none,0⟩
  | (i,j) :: qs, s =>
    let b := openPair q i j s
    match b.out with
    | some t => ⟨b.state,some ((i,j),t),b.visits⟩
    | none =>
      let u := findNext q qs b.state
      ⟨u.state,u.out,b.visits+u.visits⟩

omit [Fintype R] [DecidableEq R] in
def Candidate (chain : R → R → T → Prop) (qs : List (R × R)) (p : Path R T) : Prop :=
  p.1 ∈ qs ∧ chain p.1.1 p.1.2 p.2

theorem Exact.findNext (h : Exact q r ok chain trace) (qs : List (R × R))
    {s : Registry R S} (hs : Valid r ok s) :
    let b := Stack.findNext q qs s
    Valid r ok b.state ∧
    b.visits + credit q b.state ≤ credit q s + (if b.out.isSome then q.cap + q.toll else 0) ∧
    (∀ t, b.out = some t → Candidate chain qs t ∧ trace t.1.1 t.1.2 t.2 b.state.2) ∧
    (b.out = none → ¬ ∃ t, Candidate chain qs t) := by
  induction qs generalizing s with
  | nil => exact ⟨hs,by simp [Stack.findNext],fun _ eq => by contradiction,
      fun _ ⟨_,yes⟩ => List.not_mem_nil yes.1⟩
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    obtain ⟨ok',cost,win,neg⟩ := h.openPair i j hs
    rw [Stack.findNext]
    dsimp only
    cases eq : (Stack.openPair q i j s).out with
    | some t =>
      refine ⟨ok',?_,?_,fun eq' => by contradiction⟩
      · rw [eq] at cost
        exact cost
      · intro t' hit
        cases hit
        exact ⟨⟨List.mem_cons_self,(win t eq).1⟩,(win t eq).2⟩
    | none =>
      obtain ⟨ok'',bound,yes,no⟩ := ih ok'
      refine ⟨ok'',?_,?_,?_⟩
      · simp only [eq,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at cost
        dsimp only
        omega
      · intro t' hit
        obtain ⟨⟨mem,path⟩,tr⟩ := yes _ hit
        exact ⟨⟨List.mem_cons_of_mem _ mem,path⟩,tr⟩
      · rintro miss ⟨⟨⟨u,v⟩,p⟩,mem,path⟩
        rcases List.mem_cons.mp mem with he | he
        · cases he
          exact neg eq (h.sound _ _ _ path)
        · exact no miss ⟨_,he,path⟩

theorem Exact.findNext_none_iff (h : Exact q r ok chain trace) (qs : List (R × R))
    {s : Registry R S} (hs : Valid r ok s) :
    (Stack.findNext q qs s).out = none ↔ ¬ ∃ p, Candidate chain qs p := by
  obtain ⟨_,_,win,no⟩ := h.findNext qs hs
  refine ⟨no,?_⟩
  intro miss
  cases eq : (Stack.findNext q qs s).out with
  | none => rfl
  | some t => exact False.elim (miss ⟨t,(win t eq).1⟩)


structure Run (R S T M : Type) where
  table : M
  state : Registry R S
  pivots : List (Path R T)
  visits : ℕ

/-- Execute the entire list once. Reuse the snapshot across failures.
A complete stack is returned before any numerical entry is updated. -/
def sweep (d : Device R S T M) :
    List (R × R) → M → Engine R S T → Registry R S → Run R S T M
  | [], m, _, s => ⟨m,s,[],0⟩
  | (i,j) :: qs, m, q, s =>
    let b := openPair q i j s
    match b.out with
    | none =>
      let u := sweep d qs m q b.state
      {u with visits := b.visits + u.visits}
    | some t =>
      let n := d.commit m i j t
      let u := sweep d qs n (d.snap n) b.state
      {u with pivots := ((i,j),t) :: u.pivots, visits := b.visits + u.visits}

def phase (d : Device R S T M) (qs : List (R × R)) (m : M) : Run R S T M :=
  sweep d qs m (d.snap m) (id,d.init)

omit [Fintype R] in
theorem sweep_head (d : Device R S T M) (qs : List (R × R)) (m : M)
    (q : Engine R S T) (s : Registry R S) :
    (sweep d qs m q s).pivots.head? = (findNext q qs s).out := by
  induction qs generalizing s with
  | nil => rfl
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    rw [sweep,findNext]
    dsimp only
    cases (openPair q i j s).out
    · exact ih _
    · rfl

/-- A path through the successive snapshots. Failure records are
unnecessary for correctness but their visits are included in the price. -/
inductive Steps (d : Device R S T M) (chain : M → R → R → T → Prop) :
    M → List (Path R T) → M → Prop where
  | done (m : M) : Steps d chain m [] m
  | more {m n : M} {i j : R} {p : T} {ps : List (Path R T)}
      (yes : chain m i j p)
      (later : Steps d chain (d.commit m i j p) ps n) :
      Steps d chain m (((i,j),p) :: ps) n

variable [DecidableEq X] {σ : F →+* K} {d : Device R S T M}
    {directions : M → R → X → K} {valid : M → S → Prop}
    {legal : M → R → R → T → Prop} {record : M → R → R → T → S → Prop}

theorem Model.sweep (h : Model σ d directions valid legal record)
    (qs : List (R × R)) (m : M) (s : Registry R S)
    (hs : Valid (directions m) (valid m) s) :
    let u := Stack.sweep d qs m (d.snap m) s
    Valid (directions u.table) (valid u.table) u.state ∧
    Steps d legal m u.pivots u.table ∧
    History R X K u.pivots.length (directions m) ∧
    (∀ i j, Independent (directions u.table i) (directions u.table j) →
      Independent (directions m i) (directions m j)) ∧
    (∀ i j, (i,j) ∈ qs → ¬ Independent (directions u.table i) (directions u.table j)) ∧
    u.visits + credit (d.snap u.table) u.state ≤ credit (d.snap m) s +
      u.pivots.length * ((d.snap m).cap + (d.snap m).toll) := by
  induction qs generalizing m s with
  | nil => exact ⟨hs,.done m,.empty _,fun _ _ ind => ind,fun _ _ mem =>
      False.elim (List.not_mem_nil mem),by simp [Stack.sweep]⟩
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    obtain ⟨ok',cost,win,neg⟩ := (h.correct m).openPair i j hs
    rw [Stack.sweep]
    dsimp only
    cases eq : (openPair (d.snap m) i j s).out with
    | none =>
      obtain ⟨endOK,moves,hist,back,stop,bound⟩ := ih _ _ ok'
      refine ⟨endOK,moves,hist,back,?_,?_⟩
      · intro a b mem
        rcases List.mem_cons.mp mem with same | later
        · cases same
          exact fun ind => neg eq (back _ _ ind)
        · exact stop _ _ later
      · simp only [eq,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at cost
        dsimp only
        omega
    | some t =>
      obtain ⟨yes,_⟩ := win t eq
      obtain ⟨run,next⟩ := h.next m i j t _ ok'.2 yes
      let n := d.commit m i j t
      have progress := run.valid
      obtain ⟨endOK,moves,hist,back,stop,bound⟩ := ih n _
        ⟨progress.sound ok'.1,next⟩
      refine ⟨endOK,.more yes moves,.step progress hist,
        fun a b ind => progress.ties a b (back _ _ ind),?_,?_⟩
      · intro a b mem
        rcases List.mem_cons.mp mem with same | later
        · cases same
          intro ind
          have self := progress.left _ (liveLeft (back _ _ ind))
          exact (independent_iff _ _).mp self (fun _ _ => mul_comm _ _)
        · exact stop _ _ later
      · simp only [eq,Option.isSome_some,↓reduceIte] at cost
        obtain ⟨cap,toll,bank⟩ := h.price n m
        have credit_eq (z : Registry R S) : credit (d.snap n) z = credit (d.snap m) z := by
          simp only [credit,bank,cap]
        rw [credit_eq,cap,toll] at bound
        simp only [List.length_cons,Nat.succ_mul]
        dsimp only [n] at bound
        omega

theorem Model.phase (h : Model σ d directions valid legal record)
    (qs : List (R × R)) (m : M) :
    let u := Stack.phase d qs m
    Valid (directions u.table) (valid u.table) u.state ∧
    Steps d legal m u.pivots u.table ∧
    2*u.pivots.length ≤ Fintype.card R ∧
    (¬ ∃ t, Candidate (legal u.table) qs t) ∧
    u.visits ≤ credit (d.snap m) (id,d.init) +
      u.pivots.length * ((d.snap m).cap + (d.snap m).toll) := by
  obtain ⟨good,steps,hist,_,stop,bound⟩ := h.sweep qs m _ (Valid.fresh _ (h.fresh m))
  refine ⟨good,steps,hist.capacity,?_,(Nat.le_add_right _ _).trans bound⟩
  rintro ⟨t,mem,path⟩
  exact stop _ _ mem ((h.correct _).sound _ _ _ path)

end UMP.Root.UnitStep.Stack
