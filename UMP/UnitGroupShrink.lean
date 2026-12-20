import UMP.UnitGroupAssemble

/-! # A pending merge for both choices of the joining bud -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config HI.Reverse HI.Reverse.Heads
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)


def schedule (pathsAt : V → Trail V) (inside : V → Bool) (c : Config V) (k : ℕ) (x y : V) (arms : Arms V) (walk : ℕ) :
    Pending V m :=
  let p := desk a u g
  let old := arms.groups (name a g)
  if arms.left = arms.right then
    match arms.high.head? with
    | none => ⟨u,none,none,walk+80⟩
    | some t =>
      let d := p.make c arms.left t inside
      fromLabels a u g pathsAt k x y d.bud arms (d.bud::d.tip::old)
        (some (d,arms.low.head?.getD t)) walk
  else fromLabels a u g pathsAt k x y (name a g arms.left) arms old none walk

def shrinkAt (c : Config V) (k : ℕ) (x y : V) (arms : Arms V) (walk : ℕ) :=
  schedule a u g (paths (desk a u g) c x y arms) (arms.mask (name a g)) c k x y arms walk

def shrink (c : Config V) (size k : ℕ) (x y : V) :=
  let z := ascend (desk a u g).guide size x y [] []
  shrinkAt a u g c k x y z.1 z.2

theorem shrinkAt_eq (c : Config V) (k : ℕ) (x y : V) (arms : Arms V) (walk : ℕ) :
    action a g (shrinkAt a u g c k x y arms walk) =
      UnitSearch.shrinkAt (desk a u g) c k x y arms walk := by
  have same : (desk a u g).dir.name = name a g := rfl
  simp only [shrinkAt,schedule,← assemble.eq_def,UnitSearch.shrinkAt,same]
  split
  · cases arms.high.head? with
    | none => rfl
    | some t =>
      simp only [assemble_eq,afterPivot,pivot_eq]
  rw [assemble_eq]
  rfl

theorem shrink_eq (c : Config V) (size k : ℕ) (x y : V) :
    action a g (shrink a u g c size k x y) = UnitSearch.shrink c size (desk a u g) k x y :=
  shrinkAt_eq _ _ _ _ _ _ _ _ _

end UMP.UnitSearch.Direct
