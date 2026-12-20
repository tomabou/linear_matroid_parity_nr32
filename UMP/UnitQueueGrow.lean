import UMP.UnitQueueAllowance

/-! # Each grow emits exactly the mate at its stored level -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config Queues
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)


omit [DecidableEq V] in
theorem extended {t : Trail V} (old : Short t) (x y : V) :
    Short (t.extend x y) ∧ (t.extend x y).level ≤ t.line.length+1 := by
  simp only [Short,Trail.extend,List.length_append,List.length_cons,List.length_nil] at *
  omega

theorem lower_bill (ok : Clean a u) {t : Trail V} (old : Short t) (y z : V) (both : Bool) :
    Debits a u (lower a u t y z both) [z] (134+36*t.line.length) := by
  let f := fun x => if x = z then t.extend y z else t.extend z y
  have val (x) : Short (f x) ∧ (f x).level ≤ t.line.length+1 := by
    unfold f
    split <;> exact extended old _ _
  have sub (i) (v : i ∈ [z]) : i ∈ bornList y z both := by
    obtain rfl := List.mem_singleton.mp v
    cases both <;> simp [bornList]
  have work := receipt ok _ _ f _ (fun x => (val x).1) sub (fun i _ => (val i).2)
  rw [show 2+(96+36*(t.line.length+1))*[z].length = 134+36*t.line.length by
    rw [List.length_cons,List.length_nil]; omega] at work
  exact work

theorem grow_bill (ok : Clean a u) (c : Config V) (k : ℕ) (x y : V) (both : Bool) :
    let q := grow a u g c k x y both
    let n := (read a u.word x).line.length
    Debits a u q.state [c.mate y] (134+36*n) ∧ 2*(134+36*n)+200 ≤ q.cost := by
  have o := ok x
  have pr := prepare_clean a u ok x y (c.mate y)
  cases both
  · have d := lower_bill a _ pr o y (c.mate y) false
    refine ⟨?_,by simp only [grow,Bool.false_eq_true,ite_false]; omega⟩
    exact d.same (w := u) rfl (grow a u g c k x y false).state rfl rfl le_rfl
  let step := (desk a u g).make c x y (c.pair y)
  have d := lower_bill a _ (pivot_clean a _ pr step) o y (c.mate y) true
  refine ⟨?_,by simp only [grow,ite_true]; omega⟩
  exact d.same (w := u) rfl (grow a u g c k x y true).state rfl rfl le_rfl

end UMP.UnitSearch.Direct
