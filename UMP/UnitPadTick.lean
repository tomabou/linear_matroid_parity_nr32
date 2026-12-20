import UMP.UnitGroupTick

/-! # Two reusable scratch vectors span the label batch and numerical pivot -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


open HI HI.Config HI.Meter

theorem samePad (z w : Pad m) : z = w := by
  apply Subtype.ext
  apply Vector.ext
  intro i h
  exact (z.2 ⟨i,h⟩).trans (w.2 ⟨i,h⟩).symm

def restorePads (t : Scored (Live V F m) V) (l r : Pad m) :=
  mapScore (fun s => {s with labelBits := l, classBits := r}) t

theorem restorePads_eq (t : Scored (Live V F m) V) (l r : Pad m) :
    restorePads t l r = t := by
  have e : (fun s : Live V F m => {s with labelBits := l, classBits := r}) = id := by
    funext s
    rw [samePad l s.labelBits,samePad r s.classBits]; rfl
  rw [restorePads,e]
  rcases t with ⟨t,b⟩
  cases t <;> rfl

variable (a : Axis V m) [DecidableEq V] [Field F] [DecidableEq F]
    (s : Live V F m) (c : Config V) (size k : ℕ) (x y : V)

/-- One bit per label on the high arm and one per touched class.
Both lists remain available until the numerical pivot has consumed
the old class map. Clearing visits just these lists, not the domain. -/
def merged : Scored (Live V F m) V :=
  let p := desk a s.data s.groups
  let v := ascend p.guide size x y [] []
  let l := v.1.high
  let r := v.1.groups (name a s.groups)
  let left := color a s.labelBits l
  let right := color a s.classBits r
  let line := turn p.guide c.real (read a left.1) (p.word x) (p.word y)
  let inside := fun z => read a right.1 (name a s.groups z)
  let q := schedule a s.data s.groups line inside c k x y v.1 v.2
  let t := tick a s q
  restorePads t (wipe a l left) (wipe a r right)

theorem merged_eq : merged a s c size k x y =
    tick a s (shrink a s.data s.groups c size k x y) := by
  simp only [merged,restorePads_eq,mask_eq]
  rfl

end UMP.UnitSearch.Direct
