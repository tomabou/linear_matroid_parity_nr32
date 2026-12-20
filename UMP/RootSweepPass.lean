import UMP.RootSweepBand
import UMP.HIShellDecodePass

/-! # Execute the logged endpoint decoder on the tiled sweep -/

namespace UMP.HI.Face.Stair.Layout
open Finset Real Root.UnitStep.Stack Shell.Chain

variable {I W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a q h : ℕ} {L start tip : I → ℕ} {m : Menu I n} {g : Fin n → I}
    {x : I → Selection n → W → F} {B : Table I (W → F) F r}
    {A : PairMatrix F r n} {s : Selection n} {δ C : ℝ}
    (seed : Rect.Seed F q h) (hq : 2 ≤ q)

def tiledPass (B : Table I (W → F) F r) (x : I → Selection n → W → F)
    (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (s : Selection n) (Z : Finset (Fin r)) : Logged.Pass n r :=
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let o := bandOrder L m start tip a Z
  let w := Tower.staged F R low high o (a+1)
  ⟨_,_,_,_,inferInstance,Tower.tiled seed hq R low high o (a+1),
    centralPairs L m start tip a Z,w.pack (b.load (table B x L m) fun _ => true),
    fun ps z => readStack s a b ps (w.get z)⟩

private theorem decoded {R S T M : Type} [DecidableEq R] {d : Device R S T M}
    (w : Stage d) (engine : Device R S T w.Store)
    (qs : List (R × R)) (m : M) (read : List (Path R T) → M → Selection n × Finset (Fin r))
    (eq : w.project (phase engine qs (w.pack m)) = phase d qs m) :
    (Logged.Pass.mk R S T w.Store inferInstance engine qs (w.pack m)
      (fun ps z => read ps (w.get z))).run =
    (Logged.Pass.mk R S T M inferInstance d qs m read).run := by
  let finish (z : Run R S T M) : Logged.Outcome n r :=
    let u := read z.pivots z.table
    ⟨u.1,u.2,z.pivots.length,z.visits⟩
  exact congrArg finish eq

theorem tiledPass_run (B : Table I (W → F) F r) (x : I → Selection n → W → F)
    (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (s : Selection n) (Z : Finset (Fin r)) :
    (tiledPass seed hq B x L m start tip a s Z).run =
      (bandPass B x L m start tip a s Z).run := by
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let o := bandOrder L m start tip a Z
  let w := Tower.staged F R low high o (a+1)
  exact decoded w (Tower.tiled seed hq R low high o (a+1)) (centralPairs L m start tip a Z)
    (b.load (table B x L m) fun _ => true) (readStack s a b)
    (tiledSweep_spec seed hq start tip a Z (table B x L m)).1

theorem tiledPass_charge (rate : Rate seed hq C δ) (pos : 0 < C)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (ha : Admissible A)
    (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (skew : ∀ u v, B u v = -B v u) (Z : Finset (Fin r)) :
    let R := Band L m start tip a Z
    let D := table B x L m
    let z := (tiledPass seed hq B x L m start tip a s Z).run
    Tower.fits R (a+1) z.gains ∧
      (readCharge seed hq start tip a Z D : ℝ) ≤ 3625*(2*n)*r*√(1+(z.gains:ℝ)) ∧
      (tensorCharge seed hq start tip a Z D : ℝ) ≤
        540*C*(4*(r:ℝ))^δ*(2*n)*r*√(1+(z.gains:ℝ)) :=
  tiledSweep_charge seed hq rate pos cap ha ind P Q grade skew Z

end UMP.HI.Face.Stair.Layout
