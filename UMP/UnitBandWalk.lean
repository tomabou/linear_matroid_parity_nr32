import UMP.CostCursorSweep

/-!
# Interleaving comparisons, numerical updates and cursor refreshes

The first counter is in scalar accesses to data which may still have
a pending correction. The second counter is the actual scalar cost of
all numerical commits. Both follow the same list, including failures.
-/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack
set_option synthInstance.maxSize 4096

variable {R R' S S' T T' M M' V V' F : Type}
open ScanCost

structure Kit (R S T M : Type) where
  live : M → R → Bool
  ask : M → Ask R S T
  advance : M → R → R → T → M × ℕ × ℕ

namespace Kit
variable (a : Kit R S T M) [DecidableEq R]

/-- Snapshots are prepared only on entry and on a numerical change. -/
def proceed : List (R × R) → M → (R → Bool) → Ask R S T → Registry R S →
    Run R S T M × ℕ × ℕ
  | [], m, _, _, s => (⟨m,s,[],0⟩,1,0)
  | (i,j)::qs, m, live, ask, s =>
    let b := openOne live ask i j s
    match b.1.out with
    | none =>
      let u := proceed qs m live ask b.1.state
      ({u.1 with visits := b.1.visits + u.1.visits},b.2+5+u.2.1,u.2.2)
    | some t =>
      let z := a.advance m i j t
      let u := proceed qs z.1 (a.live z.1) (a.ask z.1) b.1.state
      ({u.1 with pivots := ((i,j),t)::u.1.pivots,visits := b.1.visits+u.1.visits},
        b.2+8+z.2.1+u.2.1,z.2.2+u.2.2)

def walk (l : List (R × R)) (m : M) (s : Registry R S) :=
  a.proceed l m (a.live m) (a.ask m) s

structure Correct (d : Device R S T M) (bank : M → ℕ) (fee : M → List (Path R T) → ℕ)
    (step : ℕ) : Prop where
  live : ∀ m, a.live m = (d.snap m).active
  ask : ∀ m, ScanCost.Correct (a.ask m) (d.snap m)
  base : ∀ m, fee m [] = 0
  update : ∀ m i j t,
    let z := a.advance m i j t
    z.1 = d.commit m i j t ∧ z.2.1 + bank z.1 ≤ step + bank m ∧
    ∀ l, fee m (((i,j),t)::l) = z.2.2+fee z.1 l

variable {a} {d : Device R S T M} {bank : M → ℕ} {fee : M → List (Path R T) → ℕ}
    {step : ℕ}
theorem Correct.spec (v : a.Correct d bank fee step)
    {qs : List (R × R)} (m : M) (s : Registry R S) (pd : Private qs) (h : Fresh qs s.1) :
    let t := a.proceed qs m (a.live m) (a.ask m) s
    let z := sweep d qs m (d.snap m) s
    t.1 = z ∧ t.2.1 + bank t.1.table ≤
      180*z.visits + 68*qs.length + 1 + step*z.pivots.length + bank m ∧
      t.2.2 = fee m z.pivots := by
  induction qs generalizing m s with
  | nil => simp [proceed,sweep,v.base]
  | cons p qs ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨eq,le,fr⟩ := openOne_spec (v.ask m) pd h
    rw [eq] at le fr
    rw [proceed,sweep]
    have e' : (openOne (a.live m) (a.ask m) i j s).1 =
        openPair (d.snap m) i j s := by rw [v.live,eq]
    rw [← v.live] at le
    simp only [e',List.length_cons]
    have pd' := (List.pairwise_cons.mp pd).2
    cases e : (openPair (d.snap m) i j s).out with
    | none =>
      obtain ⟨u,b,c⟩ := ih m _ pd' fr
      rw [u] at b
      simp only [u,c,and_true,true_and]
      omega
    | some t =>
      obtain ⟨a1,a2,a3⟩ := v.update m i j t
      rw [a1] at a2 a3
      obtain ⟨u,b,c⟩ := ih (d.commit m i j t) _ pd' fr
      rw [u] at b
      simp only [a1,u,c,a3,List.length_cons,Nat.mul_add,Nat.mul_one,and_true,true_and]
      omega

end Kit
end UMP.UnitBand
