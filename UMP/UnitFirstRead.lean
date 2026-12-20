import UMP.UnitModel
import UMP.UnitFirstPack
import UMP.UnitFirstBank

/-! # Scalar access to a first-phase dictionary by closed pseudocode

The numerical algorithm receives four ordinary arrays. A row address
contains a pair/singleton bit, an ID, and an endpoint bit. Empty arrays
represent absent lines. Every lookup is guarded, including the defaults.
-/
namespace UMP.UnitFirst
open UnitCost Dictionary
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}
    {s : Selection n} {Z : Finset (Fin r)}

abbrev Key := Bool × ℕ × Bool

def key : Index s Z → Key
  | .inl (x,b) => (true,x.val.val,b)
  | .inr z => (false,z.val.val,false)

private def emptyLine {X : Type} : Code F X (Row F) :=
  .tab .zero (.both (.scalar 0) (.scalar 0))

private theorem emptyLine_run {X : Type} (A : PairMatrix F r n) (x : X) :
    emptyLine.run A x = (#[],3) := by
  simp [emptyLine,Code.run,build]

abbrev Query (F : Type) := Encoded F × Key × ℕ

private def pairRows : Code F (Query F) (Row F × Row F) :=
  .pipe (.both (.both (.pipe .fst (.pipe .snd (.pipe .snd .fst)))
      (.pipe .snd (.pipe .fst (.pipe .snd .fst))))
    (.both emptyLine emptyLine)) .read

private def row : Code F (Query F) (Row F) :=
  .branch (.pipe .snd (.pipe .fst .fst))
    (.branch (.pipe .snd (.pipe .fst (.pipe .snd .snd)))
      (.pipe pairRows .snd) (.pipe pairRows .fst))
    (.pipe (.both (.both (.pipe .fst (.pipe .snd (.pipe .snd .snd)))
      (.pipe .snd (.pipe .fst (.pipe .snd .fst)))) emptyLine) .read)

def readBoth : Code F (Query F) (F × F) :=
  .pipe (.both (.both row (.pipe .snd .snd)) (.both (.scalar 0) (.scalar 0))) .read

theorem readBoth_run (A : PairMatrix F r n) (T : Stored.Packed F s Z)
    (i : Index s Z) (j : Fin n) :
    readBoth.run A (encode s Z T,key i,j.val) =
      ((Stored.unpack T i (j,false),Stored.unpack T i (j,true)),
       if (key i).1 then 53 else 39) := by
  rcases i with ⟨x,b⟩|z
  · cases b <;>
      simp [readBoth,row,pairRows,Code.run,emptyLine_run,key,encode,Stored.unpack,Vector.get]
    all_goals
      cases T.pairs[x.val.val] <;> simp [pairValue]
  · simp [readBoth,row,Code.run,emptyLine_run,key,encode,Stored.unpack,Vector.get]
    cases T.singles[z.val.val] <;> simp [singleValue]

def read : Code F (Query F × Bool) F :=
  .branch .snd (.pipe (.pipe .fst readBoth) .snd) (.pipe (.pipe .fst readBoth) .fst)

theorem read_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z)
    (i : Index s Z) (j : Fin n × Bool) :
    let z := read.run A ((encode s Z T,key i,j.1.val),j.2)
    z.1 = Stored.unpack T i j ∧ z.2 ≤ 59 := by
  rcases j with ⟨j,b⟩
  cases b <;> simp [read,Code.run,readBoth_run] <;> split <;> decide

end UMP.UnitFirst
