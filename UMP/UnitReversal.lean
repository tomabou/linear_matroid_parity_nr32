import UMP.UnitCutOwner

/-! # Sparse reverse edits from a compact journal

Each drop test may walk a complete diary. The charge for the two
journal scans, including these tests, is added by the caller. A
nonempty work list below also pays for the axis concatenation.
-/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Dictionary Augment Cover Finset Frozen

variable {V F : Type} [DecidableEq V] {k : ℕ} {c : Config V} {s : State V F}
    {L : List V} {book : List (Page V)} {es : List (Step2 V × V)}

def sources (book : List (Page V)) (es : List (Step2 V × V)) :=
  (kept (toSteps es) (discard book)).map Model.Frame.Named

omit [DecidableEq V] in
theorem thin_steps (es : List (Step2 V × V)) : toSteps (es.map thin) = toSteps es := by
  induction es with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨d,b⟩ := z
    exact congrArg (d.pivot :: ·) ih

theorem sources_eq (d : Diary L book s k) (c : Config V) (stored : s.dummy = pairs (toSteps es)) :
    sources book (es.map thin) = (survivors c s k (toSteps es)).map Model.Frame.Named := by
  unfold sources survivors kept
  rw [thin_steps]
  refine congrArg (List.map _) (List.filter_congr fun p m => congrArg Bool.not (d.drop c ?_))
  rw [stored,mem_pairs]
  exact ⟨p,m,rfl⟩

theorem deliveries (f g : V × V → List V) (l : List (V × V)) (eq : ∀ e ∈ l, f e = g e) :
    buckets f l = buckets g l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [buckets,buckets,ih (fun y m => eq y (List.mem_cons_of_mem _ m)),eq e List.mem_cons_self]

variable [Field F] [DecidableEq F]

def backwards (ax : Lanes V) (idx : V → List V) (drop : Pivot V → Bool) (B : Grid V F) :
    List (Step2 V × V) → Grid V F × ℕ
  | [] => (B,0)
  | (d,b)::l =>
    if drop d.pivot then
      let xs := undoAxis ax idx d
      let a := B.kernel d b true xs
      let t := backwards ax idx drop a.1 l
      (t.1,200*(xs.length+1)+80*a.2+t.2)
    else backwards ax idx drop B l

theorem back_spec (ax : Lanes V) (idx : V → List V)
    (d : Diary L book s k) (c : Config V) (B : Grid V F)
    (mem : ∀ p ∈ toSteps es, Model.Frame.Named p ∈ s.dummy) :
    let a := backwards ax idx (discard book) B (es.map thin)
    let u := undoSweep ax idx (c.dropPivot s k) B.view es
    a.1.view = u.1 ∧ a.2 ≤ 200*u.2.1+2720*u.2.2 := by
  induction es generalizing B with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons e es ih =>
    obtain ⟨w,b⟩ := e
    have drop := d.drop c (mem w.pivot List.mem_cons_self)
    have tail := fun Y => ih Y (fun p m => mem p (List.mem_cons_of_mem _ m))
    let thinW := (thin (w,b)).1
    have flag : discard book thinW.pivot = c.dropPivot s k w.pivot := drop
    simp only [List.map_cons,show thin (w,b) = (thinW,b) from rfl,backwards,undoSweep,flag,
      show undoAxis ax idx thinW = undoAxis ax idx w from rfl]
    split
    · let xs := undoAxis ax idx w
      obtain ⟨eq,cost⟩ := B.kernel_eq thinW b true xs
      obtain ⟨same,le⟩ := Cells.undo_spec B.view thinW b xs
      have m : (B.kernel thinW b true xs).1.view = (undoStep B.view w b xs).1 := eq.trans same
      have p : (B.kernel thinW b true xs).2 ≤ 34*(undoStep B.view w b xs).2 := cost.trans_le le
      obtain ⟨out,work⟩ := tail (B.kernel thinW b true xs).1
      rw [m] at out work
      refine ⟨out,?_⟩
      change 200*(xs.length+1)+80*(B.kernel thinW b true xs).2+
        (backwards ax idx (discard book) _ _).2 ≤
          200*(xs.length+1+_) + 2720*((undoStep B.view w b xs).2+_)
      unfold xs at work p ⊢
      omega
    · exact tail B

end UMP.UnitSearch
