import UMP.UnitScheduler

/-! # Composition of the scans, the round record and early termination -/
namespace UMP.UnitSearch.Scope
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter HI.Model Finset

variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {D : Scope V F} {k : ℕ}

def stage (D : Scope V F) (k : ℕ) := D.At k (D.c.model.Ready D.P k)

def roundCost (D : Scope V F) (k : ℕ) :=
  64*D.sizes k+64+topCost D k+(40+220*Fintype.card V)

theorem scanSave (ok : D.Valid) (k : ℕ) :
    Flow D.rules (D.At k (D.c.model.Ready D.P (k+1))) (D.stage (k+1))
      (40+220*Fintype.card V) (save D.layout) (fun s => (.done s,0)) := by
  refine ⟨fun _ b => b,?_⟩
  rintro t s ⟨rd,post⟩ _
  refine ⟨.done ⟨⟨rd.fit,rd.book.endRound rd.fit ok.all,rd.quiet,rd.actual,
    rd.replay,rd.lanes,rd.log,rd.ids⟩,post⟩,?_⟩
  dsimp only [save,layout,HI.Result.state,rules,funds]
  omega

theorem scanRound (ok : D.Valid) (le : k ≤ D.r) :
    Flow D.rules (D.stage k) (D.stage (k+1)) (roundCost D k)
      (runRound D.layout k) (D.window.countRound (plan ok) k) := by
  have seq_null (z : Scored (Ref V F) V) :
      Meter.seq z (fun s => (.done s,0)) = z := by
    obtain ⟨u,w⟩ := z
    cases u <;> rfl
  have h := ((scanLower ok le).join (scanUpper ok le)).join (scanSave ok k)
  simp only [seq_null] at h
  exact h

def Outcome (D : Scope V F) (k : ℕ) :=
  Related D.rules (D.At k D.P)

theorem Outcome.state {m : HI.Result (Memory V F) V} {z : HI.Result (Ref V F) V}
    (p : D.Outcome k m z) :
    (∃ i, D.Match i m.state z.state) ∧ D.P z.state.1.1 := by
  cases p with
  | done h => exact ⟨⟨_,h.1⟩,h.2⟩
  | hit h => exact ⟨⟨_,h.1⟩,h.2.1⟩

theorem sim (ok : D.Valid) (le : k ≤ D.r)
    (pre : D.before (Heads.measured ok.sorted D.M k).1.state) :
    let v := machine D.layout D.M k
    let w := Heads.measured ok.sorted D.M k
    D.Outcome k v.1 w.1 ∧
    v.2 ≤ D.funds v.1.state w.1.state + 400*w.2 + ((∑ i ∈ range k, roundCost D i)+32*(k+1)) := by
  let t := Memory.start D.c D.M
  let s : Ref V F := ((D.c.start D.M,[]),[])
  have a := ok.inv.core _ ok.init
  have tab := a.readout (t := D.c.start D.M) (fun _ l => l) (fun _ _ e => e)
  have fit := (Model.Bins.of_table tab.read a.good ok.inv.paths.width tab.input).fits a.bi tab.old
  have init : D.stage 0 t s := ⟨ok.start,initial ok.init fit⟩
  have flow := ((Flow.fullScan (d := D.rules) D.stage D.roundCost k
    (fun i hi => scanRound ok (k := i) (by omega))).extra (32*(k+1))).post
    (K := D.At k D.P) (fun _ _ g => ⟨g.1,g.2.good⟩)
  obtain ⟨end',paid⟩ := flow.sim t s init pre
  exact ⟨end',(Nat.le_add_right _ _).trans paid⟩

end UMP.UnitSearch.Scope
