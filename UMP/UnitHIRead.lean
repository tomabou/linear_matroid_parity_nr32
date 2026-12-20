import UMP.UnitHIFork

/-! # Eliminating the eager vertex table and the list of loop indices

This evaluation strategy reads only the requested block/parent/rank
fields. It has the same answer and the exact same charge as the scalar
program for every state, including malformed states. Maintaining those
fields itself is a separate task. -/
namespace UMP.UnitCost.HIFork
open HI HI.Config

variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V] {n r m : ℕ}
    (A : PairMatrix F r n) (e : V ≃ Fin m) (c : Config V) (s : State V F)

/-- The upper bound is decremented only on a continuing step. -/
def readLoop : ℕ → V → V → Pair × ℕ
  | 0,x,y => (ids e x y,1)
  | t+1,x,y =>
    if s.block x = s.block y then (ids e x y,47+2)
    else
      let below := decide (c.floorRank s x < c.floorRank s y)
      let w := if below || s.block (jump s x) == s.block x then readLoop t x (jump s y)
               else readLoop t (jump s x) y
      (w.1,(if below then 211 else 289)+3+w.2)

theorem readLoop_eq (j : Pair) (l : List ℕ) (x y : V) :
    readLoop e c s l.length x y = loop A e (view e c s) j l x y := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    dsimp only [loop,stopping,List.length_cons,readLoop]
    rw [(step_spec A e c s j i x y).1,step_price]
    by_cases done : s.block x = s.block y
    · simp only [ite_eq_left done,ite_true]
    · simp only [ite_eq_right done,Bool.false_eq_true,ite_false,moveRight,decide_eq_true_eq]
      rw [ih,ih]
      unfold loop
      erw [apply_ite (stopping (fun i z => step.run A (((view e c s,j),i),z)) l)]
      rfl

/-- The ambient input is passed through untouched, as in code.run. -/
def direct (_ : PairMatrix F r n) (e : V ≃ Fin m) (c : Config V) (s : State V F) (x y : V) :=
  let a := readLoop e c s m x y
  (a.1,5+a.2)

theorem direct_eq (x y : V) :
    direct A e c s x y = exits A e c s x y := by
  have eq := readLoop_eq A e c s (ids e x y) (List.range m) x y
  rw [List.length_range] at eq
  have sz : (view e c s).size = m := by simp [view]
  dsimp only [direct,exits,code,Code.run]
  rw [eq,sz]
  rfl

end UMP.UnitCost.HIFork
