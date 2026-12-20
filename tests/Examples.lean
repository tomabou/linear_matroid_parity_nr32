import UMP
import Mathlib.Algebra.Field.ZMod

/-! Examples reduce the fixed program inside the ordinary kernel. -/
open UMP UnitCost

private def examplePair : PairMatrix (ZMod 2) 2 2 :=
  Matrix.of fun i j => if j.1.val = 0 then 0 else
    if i.val = j.2.toNat then 1 else 0

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

example : (Probe.one.run examplePair ()).1 = #[false,true] := by decide

example : (Probe.one.run (0 : PairMatrix (ZMod 2) 2 2) ()).1 = #[false,false] := by
  decide

example : (Probe.one.run (0 : PairMatrix (ZMod 2) 0 0) ()).1 = #[] := by decide

example : (outputCode.run examplePair #[1,1,2]).1 = #[false,true] := by decide

example {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
    (A : PairMatrix F r n) (h : Admissible A) (small : r < 4) (ε : ℝ) (he : 0 < ε) :
    Solves Probe.one A 100 ε := by
  apply Probe.solves_one A h he
  intro s hs
  have := hs.bound
  omega

example {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
    (A : PairMatrix F r n) (p : Program F) (none : ∀ j, ¬Independent A {j}) :
    ((withPrelude p).run A ()).2 ≤ 50 + n * (31 + r*102) := by
  rcases prelude_spec A p with ⟨⟨_,j,hj⟩,_⟩|⟨_,_,cost⟩
  · exact (none j hj).elim
  · exact cost

/-- The closed form for tabulation agrees with a traversal that evaluates
the body once per index and pushes one cell per iteration. -/
private def buildLoop {Y : Type} (f : ℕ → Y × ℕ) : ℕ → Array Y × ℕ
  | 0 => (#[],2)
  | i+1 =>
    let z := buildLoop f i
    let y := f i
    (z.1.push y.1, z.2 + (y.2+3))

example {Y : Type} (f : ℕ → Y × ℕ) (m : ℕ) : buildLoop f m = build m f := by
  induction m with
  | zero => simp [buildLoop,build]
  | succ i h =>
    rw [buildLoop,h]
    simp only [build,Array.ofFn_succ,Finset.sum_range_succ,Fin.val_castSucc,Nat.add_assoc]

example : (outputCode.run examplePair #[1,1,2]).2 = 50 := by decide

example :
    (Code.run examplePair (Code.branch (.bit false) Probe.one (.tab .zero (.bit true))) ()) =
    (#[],5) := by decide
