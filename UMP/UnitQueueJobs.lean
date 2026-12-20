import UMP.UnitGroupRounds

/-! # Bounding each new queue level by stored trail lengths -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config Queues
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)


def Short (v : Trail V) := 2*v.level ≤ v.line.length

def Clean (a : Axis V m) (u : Data V m) : Prop :=
  ∀ i, Short (read a u.word i)

omit [DecidableEq V] in
theorem initial_clean (c : Config V) : Clean a (start a c) := by
  intro i
  simp [start,read_init,root,Short]

omit [DecidableEq V] in
theorem prepare_clean (ok : Clean a u) (x y z : V) :
    Clean a (prepare a u x y z) := ok

theorem pivot_clean (ok : Clean a u) (d : Step2 V) : Clean a (pivot a u d) := by
  intro i
  simp only [pivot,read_set,Function.update_apply]
  split <;> apply ok

omit [DecidableEq V] in
theorem turn_clean (l r : Trail V) (real : V → Bool) (z : V) (i : ℕ) :
    let t := r.back l real z i
    Short t ∧ t.level ≤ l.line.length + r.line.length + 1 := by
  intro t
  dsimp only [t,Short,Trail.back]
  have b := List.length_drop (l := l.line) (i := 2*i + if real z then 1 else 0)
  rw [List.length_append,List.length_append,List.length_reverse,b]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem paths_clean (c : Config V) (x y i : V) (arms : Arms V) :
    let t := paths (desk a u g) c x y arms i
    Short t ∧ t.level ≤ (read a u.word x).line.length+(read a u.word y).line.length+1 := by
  dsimp only [paths,turn]
  split
  · apply turn_clean
  rw [Nat.add_comm (read a u.word x).line.length]
  apply turn_clean

theorem jobs_clean (ok : Clean a u) (l active : List V) (f : V → Trail V)
    (fresh : ∀ i, Short (f i)) :
    Clean a (applyJobs a u l active (jobs f l)) := by
  intro i
  simp only [applyJobs,batch_eq,put_eq]
  split
  · apply fresh
  exact ok i

end UMP.UnitSearch.Direct
