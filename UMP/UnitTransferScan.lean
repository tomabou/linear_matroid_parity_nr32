import UMP.UnitTransferFill

/-! # Charging just the ticket prefix inspected, including a final hit -/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

variable (u : C → F)

def check (t : Ticket C R) : Option (Answer C R) × ℕ :=
  let b := first A M u t.x t.y t.rows
  (b.1.map (fun i => ⟨t.x,t.y,i⟩),b.2+14)

theorem check_spec (t : Ticket C R) (h : t.rows.length ≤ 2) :
    (check A M u t).1 = inspect M u t ∧ (check A M u t).2 ≤ 19278 := by
  obtain ⟨e,c⟩ := first_eq A M u t.x t.y t.rows
  exact ⟨by simp only [check,inspect,e],by dsimp only [check]; omega⟩

abbrev Reply (C R : Type) := ℕ × Option (Answer C R)

def walk : List (Ticket C R) → Reply C R × ℕ
  | [] => ((0,none),2)
  | t::l =>
    let z := check A M u t
    match z.1 with
    | some a => ((1,some a),z.2+12)
    | none =>
      let p := walk l
      ((p.1.1+1,p.1.2),p.2+z.2+14)

theorem walk_spec (l : List (Ticket C R)) (h : ∀ e ∈ l, e.rows.length ≤ 2) :
    (walk A M u l).1 = scan M u l ∧
    (walk A M u l).2 ≤ 2+19300*(scan M u l).1 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons t l ih =>
    obtain ⟨e,c⟩ := check_spec A M u t (h t (by simp))
    obtain ⟨b,k⟩ := ih (fun _ a => h _ (List.mem_cons_of_mem t a))
    simp only [walk,scan,e,b]
    cases inspect M u t <;> exact ⟨rfl,by dsimp only; omega⟩

end UMP.UnitCost.Transfer
