import UMP.WallRecoverPages
import UMP.WallBandsDetect

/-! # Backtracking through changed transfer choices

The retained list may differ from the physical all-row sweep.  Store the
origin of each oriented edge on the very page that produced it.  The
invariant is preservation of the live-edge space and a nonzero minor
over the previous page. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut

variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a : Position m → ℕ}
    {h p f top : ℕ} {step : Next m}

def ValidSteps (M : Matrix (Position m) (Position m) F) (a : Position m → ℕ)
    (h p top : ℕ) (step : Next m) : Prop :=
  ∀ n, h+1+n+1 ≤ top → ∀ l : LayerEdges m,
    Preserves (marks M a h p (h+1+n)) (tree l) (tails M a h (h+1+n)) →
    let o := step n l
    Preserves (marks M a h p (h+1+n+1)) (tree (Twins.pairs o.2.2)) (tails M a h (h+1+n+1)) ∧
      ∀ z ∈ oriented o.2.2, tree l z.x z.y ∧ minor M (swap z.i) (swap z.j) z.x z.y ≠ 0

namespace Adapt

def page (a : Position m → ℕ) (h : ℕ) (step : Next m) :=
  record (center a h) step

def links (a : Position m → ℕ) (h : ℕ) (step : Next m) (n : ℕ) :=
  current (page a h step n)

def result (a : Position m → ℕ) (h : ℕ) (step : Next m) (f : ℕ) :=
  links a h step (f-(h+1))

variable (run : ValidSteps M a h p top step)
include run in
theorem links_spec (i : ℕ) (cap : h+1+i ≤ top) :
    Preserves (marks M a h p (h+1+i)) (tree (links a h step i)) (tails M a h (h+1+i)) := by
  induction i with
  | zero =>
    rw [show links a h step 0 = center a h from rfl,Nat.add_zero,
      show tree (center a h) = tails M a h (h+1) by
        funext x y; exact propext center_iff]
    exact ⟨fun _ _ e => e,fun _ k => k,fun _ _ e => e⟩
  | succ i ih =>
    rw [← Nat.add_assoc]
    exact (run i cap _ (ih (by omega))).1

variable (ok : ValidSteps M a h p f step)

include ok in
theorem result_spec (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f) :
    Preserves (marks M a h p f) (tree (result a h step f)) (tree (linksAt M a h f)) := by
  rw [edges_eq tight high (L.cap.trans (Nat.sub_le _ _))]
  have eq : h+1+(f-(h+1)) = f := by omega
  have proof := links_spec ok (f-(h+1)) eq.le
  rwa [eq] at proof

def priorPair (a : Position m → ℕ) (h : ℕ) (step : Next m)
    (n : ℕ) (x y : Position m) :=
  let o := step n (links a h step n)
  match (oriented o.2.2).find? (fun z => decide (z.i = x ∧ z.j = y)) with
  | some z => (z.x,z.y)
  | none => (x,y)

include ok in
theorem prior_spec (n : ℕ) (cap : h+1+(n+1) ≤ f)
    {x y : Position m} (mem : tree (links a h step (n+1)) x y) :
    let q := priorPair a h step n x y
    tree (links a h step n) q.1 q.2 ∧ minor M (swap x) (swap y) q.1 q.2 ≠ 0 := by
  let o := step n (links a h step n)
  have check := (ok n cap _ (links_spec ok n (by omega))).2
  change tree (Twins.pairs o.2.2) x y at mem
  obtain ⟨e,me,ex,ey⟩ := oriented_iff.mp mem
  cases eq : (oriented o.2.2).find? (fun z => decide (z.i = x ∧ z.j = y)) with
  | none => exact (List.find?_eq_none.mp eq e me (decide_eq_true ⟨ex,ey⟩)).elim
  | some z =>
    have chosen := List.find?_some eq
    obtain ⟨i,j⟩ : z.i = x ∧ z.j = y := of_decide_eq_true chosen
    have proof := check z (List.mem_of_find?_eq_some eq)
    rw [i,j] at proof
    have same : priorPair a h step n x y = (z.x,z.y) := by
      unfold priorPair
      dsimp only
      rw [eq]
    rw [same]
    exact proof

end Adapt
end UMP.Shell.Chain.Probe.Sweep
