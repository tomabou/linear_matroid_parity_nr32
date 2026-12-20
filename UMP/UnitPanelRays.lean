import UMP.UnitTinyCode
import UMP.UnitIndexQuery

/-! # Computing the stored scalar for an oriented contact

A ray uses at most two slots. Allow for the two row requests, decoding
their four slots, and up to four signed numerical requests from the
frozen catalog. The scalar expression for the products always has the
same size. Only an actual reversal performs the last subtraction.
-/
namespace UMP.UnitCost.Panel
open UnitSearch UnitWall Sparse HI.PhaseLink Shell.Chain Shell.Chain.Probe DirectIndex
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {r n N m : ℕ} (A : PairMatrix F r n)
    (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)

def evaluate (x y : UnitWall.Tag n r N) :=
  let d : UnitWall.Axis n r N := .inl (.inr (.inr (0,false)))
  let t := Rays.sample (alt B) d (column B D p x) (column B D p y)
  let z := Rays.expression.run A t
  (z.1,2*350+4*650+60+z.2)

theorem evaluate_eq (x y : UnitWall.Tag n r N) :
    evaluate A B D p x y =
      (Tiny.product (alt B) (column B D p x) (column B D p y),3397) := by
  let d : UnitWall.Axis n r N := .inl (.inr (.inr (0,false)))
  exact congrArg (fun a : F × ℕ => (a.1,2*350+4*650+60+a.2))
    (Rays.product A (alt B) d (column B D p x) (column B D p y))

def wire : Wire n r N → F × ℕ
  | .cross e =>
    let a := evaluate A B D p e.1 e.2
    (a.1,a.2+8)
  | .spoke z =>
    if gated B p z then (0,160) else
      let a := evaluate A B D p .helper z
      (a.1,a.2+160)
  | .link _ =>
    let a := Code.sub.run A (0,1)
    (a.1,a.2+6)

theorem wire_spec (e : Wire n r N) :
    (wire A B D p e).1 = UnitWall.scalar B D p e ∧
    (wire A B D p e).2 ≤ 3557 := by
  cases e with
  | cross v => simp [wire,UnitWall.scalar,evaluate_eq]
  | spoke v =>
    simp only [wire,UnitWall.scalar,evaluate_eq]
    split <;> simp
  | link v => simp [wire,UnitWall.scalar,Code.run]

def oriented (e : Arc n r N) :=
  let a := wire A B D p e.1
  if e.2 then
    let b := Code.sub.run A (0,a.1)
    (b.1,a.2+b.2+6)
  else (a.1,a.2+4)

theorem oriented_spec (e : Arc n r N) :
    (oriented A B D p e).1 = UnitWall.value B D p e ∧
    (oriented A B D p e).2 ≤ 3564 := by
  obtain ⟨eq,c⟩ := wire_spec A B D p e.1
  simp only [oriented,UnitWall.value,Code.run,eq,zero_sub]
  split <;> exact ⟨rfl,by omega⟩

end UMP.UnitCost.Panel
