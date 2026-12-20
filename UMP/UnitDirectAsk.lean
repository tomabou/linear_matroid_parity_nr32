import UMP.UnitDirectRetry

/-! # One level uses a private vector for each of the two columns -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
set_option synthInstance.maxSize 4096
variable {F X U J S T : Type} [Field F] [DecidableEq F] {a b : ℕ}

open ScanCost

def snapshot (c d : Fin a → F) :=
  ((Arrays.tab c,Arrays.tab d),5*a+1,2*a)

omit [DecidableEq F] in
theorem snapshot_eq (c d : Fin a → F) :
    snapshot c d = ScanCost.columns c d (List.finRange a) := by
  simp only [snapshot,Arrays.tab_eq,ScanCost.columns_spec c d _ (List.mem_finRange ·),List.length_finRange]

def query (child : Ask (Fin a) S T) (live : Fin a → Bool) (A : J → Fin a → F) :
    Ask J (Registry (Fin a) S) (Path (Fin a) T) := fun i j s =>
  let cols := snapshot (A i) (A j)
  let c := cols.1.1
  let d := cols.1.2
  let xs := activeRows live (List.finRange a)
  let u := ScanCost.scan (.incident c d) xs.1
  let n := 2+cols.2.1+cols.2.2+xs.2+u.2+1
  match u.1.rest.head? with
  | none => (⟨s,none,a+u.1.visits⟩,n)
  | some e =>
    let g := ScanCost.scan (.cross c d e) xs.1
    let ρ := s.1 e
    let M := marks ρ
    let z := retry child c d e g.1.rest.head? s.1 (a+1) M ρ s.2 xs.1
    (⟨z.1.state,z.1.out,a+u.1.visits+g.1.visits+z.1.visits⟩,
      n+1+g.2+2+1+(5*a+1)+1+1+z.2)

theorem query_eq (child : Ask (Fin a) S T) (live : Fin a → Bool) (A : J → Fin a → F) :
    query child live A = ScanCost.step child live (List.finRange a) A := by
  funext i j s
  simp only [query,ScanCost.step,List.length_finRange,snapshot_eq,Fintype.card_fin,
    retry_eq,marks_get]
  split <;> rename_i e <;> simp only [e]

end UMP.UnitBand.Direct
