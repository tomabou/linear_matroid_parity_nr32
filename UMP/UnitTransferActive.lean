import UMP.UnitTransferSpoke

/-! # The second pivot pass with direct marks before both support traversals -/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Chain.Probe UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

open UnitPlanner.ArrayPass
variable (pos : C → Fin w)

def links : List (C × C) → (Vector Bool w × List (Edge C R)) × ℕ
  | [] => ((Vector.ofFn (fun _ => false),[]),5+5*w)
  | (x,y)::es =>
    let a := links es
    let b := seekPair A M D x y
    match b.1 with
    | none => (a.1,a.2+b.2+6)
    | some (i,j) =>
      let visit := follow A M D x y i j (a.1.1.get ∘ pos)
      let p := visit x
      let q := visit y
      let l := ⟨x,y,i,j⟩ :: (p.1 ++ q.1 ++ a.1.2)
      let marks := put pos (put pos a.1.1 y true) x true
      ((marks,l),a.2+b.2+p.2+q.2+100+12*p.1.length+12*q.1.length)

theorem links_spec (es : List (C × C)) :
    (links A M D pos es).1 = extend pos M D es ∧
    (links A M D pos es).2 ≤ 5+5*w+350*es.length+
      9700*(vol D es + (extend pos M D es).2.length) := by
  induction es with
  | nil => exact ⟨rfl,by simp [links,vol,extend]⟩
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨a,b⟩ := seek_eq A M D x y
    simp only [links,extend,a,ih.1,List.length_cons,vol_cons]
    cases probe M D x y with
    | none => exact ⟨rfl,by dsimp only; omega⟩
    | some p =>
      obtain ⟨i,j⟩ := p
      let mark := (extend pos M D es).1.get ∘ pos
      obtain ⟨u,cu⟩ := follow_spec A M D x y i j mark x
      obtain ⟨v,cv⟩ := follow_spec A M D x y i j mark y
      dsimp only [mark] at u v cu cv
      simp only [u,v,List.length_cons,List.length_append]
      exact ⟨by first | rfl | trivial,by omega⟩

end UMP.UnitCost.Transfer

