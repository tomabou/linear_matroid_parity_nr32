import UMP.WallRecoverSweep
import UMP.WallRecoverShare

/-! # A single canonical probe grade for all retained upper edges

Slice the forward tape at the complementary grade. No active row has to
be found by re-running the forward search. At zero test the new slice
and the transfer matrix are independent of the terminal grade whenever
that grade lies strictly above the middle. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f : ℕ}

local instance posHash : Hashable (Position m) where
  hash
    | .inl i => hash (2*i.val)
    | .inr (.inl i) => hash (2*i.val+1)
    | .inr (.inr false) => hash (2*m)
    | .inr (.inr true) => hash (2*m+1)

def transferAt (B : Position m → Position m → F) (live : Position m → Bool)
    (l : List (Position m × Position m)) :=
  let b := fun x (_ : Unit) => if live x then (1 : F) else 0
  let read := fun x => if q : live x then
    some (⟨x,⟨(),by simp [b,q]⟩⟩ :
      ActiveRows b id) else none
  let D := fun x => ((positions m).filter (fun y => decide (B y x ≠ 0))).filterMap read
  let s := Planner.thin D l
  let e := s.state.es.map Prod.swap
  let S := fun y => (positions m).filter fun x => decide (B y x ≠ 0)
  let o := Twins.run (singles m) live [] B b D e S (positions m)
  (s.pinnedPops+s.freePops,o.1,o.2)

theorem transferAt_eq (l : List (Position m × Position m)) :
    transferAt (panel M a h f) (active M a h p (f+1)) l = advance M a h p f l := by
  rfl

theorem same_rows (agree : ∀ x, x ≠ test _ → g x = a x)
    (row : ∀ x, M (test _) x = 0) (col : ∀ x, M x (test _) = 0) :
    rowsAt M g h p f = rowsAt M a h p f := by
  dsimp only [rowsAt]
  rw [same_forward agree row col]
  apply List.filter_congr
  intro x _
  by_cases e : x = test _
  · simp [e]
  · rw [agree _ e]

omit [DecidableEq F] [Field F] in
theorem same_center (agree : ∀ x, x ≠ test _ → g x = a x)
    (gs : g (test _) ≤ h) (as : a (test _) ≤ h) : center g h = center a h := by
  have hi (x : Position m) : g x = h+1 ↔ a x = h+1 := by
    by_cases e : x = test _
    · rw [e]; omega
    · rw [agree x e]
  simp only [center,hi]

omit [DecidableEq F] in
theorem same_panel (agree : ∀ x, x ≠ test _ → g x = a x)
    (gs : g (test _) ≤ h) (as : a (test _) ≤ h) (hi : h ≤ f) :
    panel M g h f = panel M a h f := by
  funext x
  by_cases e : x = test _
  · simp [e,panel,show g (test _) ≠ f+1 by omega,show a (test _) ≠ f+1 by omega]
  have ne : swap x ≠ test _ := by
    rcases x with x|x|(_|_)
    · simp [swap,test]
    · simp [swap,test]
    · exact e
    · exact e
  rw [panel,panel,agree _ e,agree _ ne]

def flags (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ) (b : ℕ)
    (ls : List (Links (Fin m))) :=
  let reached := ((ls.headD []).map Prod.fst).filter fun u => decide (g u = b ∧ u ≠ test _)
  fun x => reached.any fun u => decide (M u x ≠ 0)

def leftRows (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ) (p : ℕ) :=
  fun n => (forward M g (indexed g) p n).history

def stepOn (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ) (h p : ℕ)
    (left : ℕ → List (Links (Fin m))) (f : ℕ) :=
  let b := 2*h+1-(f+1)
  transferAt (panel M g h f) (flags M g b (left (b-p)))

theorem stepOn_eq (agree : ∀ x, x ≠ test _ → g x = a x)
    (gs : g (test _) ≤ h) (as : a (test _) ≤ h)
    (row : ∀ x, M (test _) x = 0) (col : ∀ x, M x (test _) = 0) (hi : h ≤ f) :
    stepOn M g h p (leftRows M g p) f = advance M a h p f := by
  have live : flags M g (2*h+1-(f+1)) (leftRows M g p (2*h+1-(f+1)-p)) =
      active M a h p (f+1) := by
    funext x
    rw [active,← same_rows agree row col]
    rfl
  dsimp only [stepOn]
  rw [live,same_panel agree gs as hi]
  rfl

end UMP.Shell.Chain.Probe.Sweep
