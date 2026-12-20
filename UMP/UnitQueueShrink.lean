import UMP.UnitQueueGrow

/-! # Queue allocation and copies are paid out of the shrink fee -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config Queues
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)

open HI.Reverse HI.Reverse.Heads

def Covered (q : Pending V m) : Prop :=
  ∃ xs amount, Debits a u q.state xs amount ∧ 2*amount ≤ q.cost

theorem grow_covered (ok : Clean a u) (c : Config V) (k : ℕ) (x y : V) (both : Bool) :
    Covered a u (grow a u g c k x y both) := by
  obtain ⟨d,le⟩ := grow_bill a u g ok c k x y both
  exact ⟨_,_,d,(Nat.le_add_right _ _).trans le⟩

theorem assembly_covered (ok : Clean a u) (c : Config V) (k : ℕ) (x y b : V)
    (arms : Arms V) (groups : List V) (op : Option (Step2 V × V)) (walk : ℕ) :
    Covered a u (assemble a u g c k x y b arms groups op walk) := by
  let res := assemble a u g c k x y b arms groups op walk
  let l := sorted (desk a u g).guide (retiring a u op) arms
  let active := l.1.filter fun z => !retiring a u op z
  let span := (read a u.word x).line.length+(read a u.word y).line.length
  have after : Clean a (afterPivot a u op) ∧ u.queue = (afterPivot a u op).queue := by
    match op with
    | none => exact ⟨ok,rfl⟩
    | some (d,_) => exact ⟨pivot_clean _ _ ok d,rfl⟩
  have d := receipt after.1 l.1 active (paths (desk a u g) c x y arms) (span+1)
    (fun i => (paths_clean a u g c x y i arms).1)
    (fun _ h => (List.mem_filter.mp h).1)
    (fun i _ => (paths_clean a u g c x y i arms).2)
  refine ⟨_,_,d.same after.2 res.state rfl rfl le_rfl,?_⟩
  change 2*(2+(96+36*(span+1))*active.length) ≤
    walk+l.2+1900+(800+140*span)*l.1.length
  have le : active.length ≤ l.1.length := List.length_filter_le _ _
  have mul := Nat.mul_le_mul_left (96+36*(span+1)) le
  have coef := Nat.mul_le_mul_right l.1.length
    (show 2*(96+36*(span+1)) ≤ 800+140*span by omega)
  rw [Nat.mul_assoc] at coef
  omega

theorem shrinkAt_covered (ok : Clean a u) (c : Config V) (k : ℕ) (x y : V)
    (arms : Arms V) (walk : ℕ) :
    Covered a u (shrinkAt a u g c k x y arms walk) := by
  simp only [shrinkAt,schedule,← assemble.eq_def]
  split
  · cases arms.high.head? with
    | none =>
      refine ⟨[],2,⟨ok,rfl,?_⟩,?_⟩
      · exact le_rfl
      dsimp only; omega
    | some t => apply assembly_covered _ _ _ ok
  apply assembly_covered _ _ _ ok

theorem shrink_covered (ok : Clean a u) (c : Config V) (size k : ℕ) (x y : V) :
    Covered a u (shrink a u g c size k x y) :=
  shrinkAt_covered _ _ _ ok _ _ _ _ _ _

end UMP.UnitSearch.Direct
