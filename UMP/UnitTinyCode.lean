import UMP.UnitModel

/-!
# Scalar expansion of the two-coordinate bilinear form

There are two positions per argument, with an arbitrary base address
and a zero coefficient in an unused slot. The input makes exactly four
coefficient requests. The same expression works for both alternating
forms used in wall generation and in loading the root panels.
-/
namespace UMP.UnitCost.Rays
open UnitWall
variable {W F : Type} [Field F] [DecidableEq F] {r n : ℕ} (A : PairMatrix F r n)

def slots (w : W) (v : Tiny W F) : (W × F) × W × F :=
  match v.terms with
  | [] => ((w,0),w,0)
  | [x] => (x,w,0)
  | x::y::_ => (x,y)

omit [DecidableEq F] in
theorem dot (w : W) (v : Tiny W F) (f : W → F) :
    let t := slots w v
    v.dot f = t.1.2 * f t.1.1 + t.2.2 * f t.2.1 := by
  obtain ⟨l,h⟩ := v
  match l with
  | [] => simp [slots,Tiny.dot]
  | [_] => simp [slots,Tiny.dot]
  | [_,_] => simp [slots,Tiny.dot]
  | _::_::_::_ => simp at h

abbrev Row (F : Type) := (F × F) × F × F
abbrev Piece (F : Type) := F × Row F

def row : Code F (Row F) F :=
  .pipe (.both (.pipe .fst .mul) (.pipe .snd .mul)) .add

def piece : Code F (Piece F) F :=
  .pipe (.both .fst (.pipe .snd row)) .mul

def expression : Code F (Piece F × Piece F) F :=
  .pipe (.both (.pipe .fst piece) (.pipe .snd piece)) .add

def sample (M : W → W → F) (d : W) (x y : Tiny W F) : Piece F × Piece F :=
  let a := slots d x
  let b := slots d y
  let f := fun t : W × F => (t.2,(b.1.2,M t.1 b.1.1),b.2.2,M t.1 b.2.1)
  (f a.1,f a.2)

theorem product (M : W → W → F) (d : W) (x y : Tiny W F) :
    expression.run A (sample M d x y) = (Tiny.product M x y,37) := by
  simp only [sample,expression,piece,row,Code.run,Tiny.product,dot d]

omit [Field F] [DecidableEq F] in
theorem support_length (x y : Tiny W F) :
    (x.terms.map Prod.fst ++ y.terms.map Prod.fst).length ≤ 4 := by
  simp only [List.length_append,List.length_map]
  exact Nat.add_le_add x.small y.small

end UMP.UnitCost.Rays
