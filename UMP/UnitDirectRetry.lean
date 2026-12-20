import UMP.UnitDirectMarks

/-! # A failed recursive comparison writes two bits and retries -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
set_option synthInstance.maxSize 4096
variable {F X U J S T : Type} [Field F] [DecidableEq F] {a b : ℕ}

open ScanCost
variable (child : Ask (Fin a) S T) (c d : Fin a → F)
    (i : Fin a) (g : Option (Fin a)) (C : Fin a → Fin a)

def retry :
    ℕ → Vector Bool a → Fin a → S → List (Fin a) →
      Answer (Registry (Fin a) S) (Path (Fin a) T) × ℕ
  | 0, M, u, s, _ =>
    let t := colors C M u
    (⟨(t.1,s),none,0⟩,1+t.2)
  | k+1, M, u, s, rows =>
    let p := scan (.both (.incident c d) (.different C M.get u i)) rows
    let w := pick c d C M.get u i p.1.rest.head? g
    let n := 1+p.2+w.2+1
    match w.1 with
    | none =>
      let t := colors C M u
      (⟨(t.1,s),none,p.1.visits⟩,n+t.2)
    | some (e,f) =>
      let b := child e f s
      let m := n+2+1+b.2+1
      match b.1.out with
      | some t =>
        let z := colors C M u
        (⟨(z.1,b.1.state),some ((e,f),t),p.1.visits+b.1.visits⟩,m+3+z.2)
      | none =>
        let r := color C M.get u e
        let v := touch M (C e) (C f)
        let z := retry k v r.1 b.1.state p.1.rest
        (⟨z.1.state,z.1.out,p.1.visits+b.1.visits+z.1.visits⟩,m+2+2+r.2+1+z.2)

theorem retry_eq (k : ℕ) (M : Vector Bool a) (u : Fin a) (s : S) (l : List (Fin a)) :
    retry child c d i g C k M u s l =
      ScanCost.loop child (List.finRange a) c d i g C k M.get u s l := by
  induction k generalizing M u s l with
  | zero => simp only [retry,ScanCost.loop,colors_eq]
  | succ k ih =>
    simp only [retry,ScanCost.loop,colors_eq,ih,touch_get]
    split <;> rename_i e <;> simp only [e]
    split <;> rename_i f <;> simp only [f]

end UMP.UnitBand.Direct
