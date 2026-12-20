import UMP.WallBandsSweep

/-! # Backtracking on an actual retained transfer edge -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a : Position m → ℕ} {h p f : ℕ}

def previous (M : Matrix (Position m) (Position m) F) (a : Position m → ℕ)
    (h p n : ℕ) (x y : Position m) :=
  let o := advance M a h p (h+1+n) (pass M a h p n)
  match (oriented o.2.2).find? (fun z => decide (z.i = x ∧ z.j = y)) with
  | some z => (z.x,z.y)
  | none => (x,y)

theorem previous_spec (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (n : ℕ) (cap : h+1+(n+1) ≤ f)
    {x y : Position m} (mem : tree (pass M a h p (n+1)) x y) :
    let q := previous M a h p n x y
    tree (pass M a h p n) q.1 q.2 ∧ minor M (swap x) (swap y) q.1 q.2 ≠ 0 := by
  let o := advance M a h p (h+1+n) (pass M a h p n)
  have check := (advance_spec (f := h+1+n) L tight (by omega) cap _
    (pass_spec L tight n (by omega))).2.2.2.2
  rw [pass] at mem
  obtain ⟨e,me,ex,ey⟩ := oriented_iff.mp mem
  cases eq : (oriented o.2.2).find? (fun z => decide (z.i = x ∧ z.j = y)) with
  | none => exact (List.find?_eq_none.mp eq e me (decide_eq_true ⟨ex,ey⟩)).elim
  | some z =>
    have chosen := List.find?_some eq
    obtain ⟨i,j⟩ : z.i = x ∧ z.j = y := of_decide_eq_true chosen
    have ok := check z (List.mem_of_find?_eq_some eq)
    rw [i,j] at ok
    have same : previous M a h p n x y = (z.x,z.y) := by
      unfold previous
      dsimp only
      rw [eq]
    rw [same]
    exact ok

end UMP.Shell.Chain.Probe.Sweep
