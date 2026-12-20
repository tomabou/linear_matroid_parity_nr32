import UMP.WallRecoverAdvance

/-! # Store the retained ordered edge and its continuation together

Each page contains the edge IDs used by the next transfer and the
oriented witnesses used for restoration. Dropping newer pages is exact.
No earlier transfer is invoked while tracing a selected edge. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeTransfer TreeTransfer.Twins
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f : ℕ}

abbrev LayerEdges (m : ℕ) := List (Position m × Position m)
abbrev Origins (m : ℕ) := List (Edge (Position m) (Position m))
abbrev Pages (m : ℕ) := List (LayerEdges m × Origins m)
abbrev Next (m : ℕ) := ℕ → LayerEdges m → ℕ × ℕ × Origins m

def current (pages : Pages m) := (pages.headD ([],[])).1

def record (seed : LayerEdges m) (next : Next m) : ℕ → Pages m
  | 0 => [(seed,[])]
  | n+1 =>
    let old := record seed next n
    let out := (next n (current old)).2.2
    (Twins.pairs out,oriented out) :: old

def follow : ℕ → Pages m → Position m → Position m → List (Fin m)
  | 0,_,x,_ => slot x
  | n+1,pages,x,y =>
    let q := match (pages.headD ([],[])).2.find? (fun z => decide (z.i = x ∧ z.j = y)) with
      | some z => (z.x,z.y)
      | none => (x,y)
    slot x ++ slot y ++ follow n pages.tail q.1 q.2

theorem record_drop {k l : ℕ} {seed : LayerEdges m} {next : Next m} (kl : k ≤ l) :
    (record seed next l).drop (l-k) = record seed next k := by
  induction l,kl using Nat.le_induction with
  | base => simp
  | succ l le ih =>
    rw [Nat.succ_sub le]
    exact ih

section
variable (M a h p)

def saved := record (center a h) (fun n => advance M a h p (h+1+n))

theorem current_saved (n : ℕ) : current (saved M a h p n) = pass M a h p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pass,← ih]
    rfl

theorem follow_saved (n : ℕ) (x y : Position m) :
    follow n (saved M a h p n) x y = recoverTail M a h p n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [recoverTail,← ih,previous,← current_saved M a h p n]
    rfl

def makePages (left : ℕ → List (Links (Fin m))) :=
  record (center a h) (fun n => stepOn M a h p left (h+1+n))

end

theorem makePages_eq (agree : ∀ x, x ≠ test _ → g x = a x)
    (gs : g (test _) ≤ h) (as : a (test _) ≤ h)
    (row : ∀ x, M (test _) x = 0) (col : ∀ x, M x (test _) = 0) :
    makePages M g h p (leftRows M g p) = saved M a h p := by
  have eq : (fun n => stepOn M g h p (leftRows M g p) (h+1+n)) =
      fun n => advance M a h p (h+1+n) :=
    funext fun _ => stepOn_eq agree gs as row col (by omega)
  rw [makePages,saved,same_center agree gs as,eq]

end UMP.Shell.Chain.Probe.Sweep
