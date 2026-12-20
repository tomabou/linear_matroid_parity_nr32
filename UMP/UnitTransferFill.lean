import UMP.UnitTransferPool

/-! # Building two-row tickets from the first pivot pass -/
namespace UMP.UnitCost.Transfer
open Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Chain.Probe UnitFold UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {F R C I : Type} [Field F] [DecidableEq F] {n r w : ℕ} (A : PairMatrix F r n)
    (M : R → C → F) (D : C → List R)

variable (pos : C → Fin w)

def pass : List (C × C) → Vector (List (Ticket C R)) w × ℕ
  | [] => (Vector.ofFn (fun _ => []),4+5*w)
  | (x,y)::es =>
    let a := pass es
    let p := seekPair A M D x y
    let l := match p.1 with
      | some (i,j) => [i,j]
      | none => (D x).head?.toList ++ (D y).head?.toList
    (addPair pos D a.1 ⟨x,y,l⟩,a.2+p.2+200)

theorem pass_spec (es : List (C × C)) :
    (pass A M D pos es).1 = fill pos M D es ∧
    (pass A M D pos es).2 ≤ 4+5*w+340*es.length+9700*vol D es := by
  induction es with
  | nil => exact ⟨rfl,by simp [pass,vol]⟩
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨a,b⟩ := seek_eq A M D x y
    simp only [pass,fill,a,ih.1,ticket,pivots,List.length_cons,vol_cons]
    exact ⟨rfl,by omega⟩

def Narrow (t : Vector (List (Ticket C R)) w) :=
  ∀ i, ∀ e ∈ t.get i, e.rows.length ≤ 2

theorem narrow_add (t : Vector (List (Ticket C R)) w) (e : Ticket C R) (x : C)
    (h : Narrow t) (a : e.rows.length ≤ 2) : Narrow (addTicket pos t x e) := by
  intro i f m
  change f ∈ (addTicket pos t x e)[i.val] at m
  simp only [addTicket,UnitPlanner.ArrayPass.put,Vector.getElem_set] at m
  split at m
  · rcases List.mem_cons.mp m with rfl|mem
    · exact a
    · exact h (pos x) _ mem
  · exact h i _ m

theorem narrow (es : List (C × C)) : Narrow (fill pos M D es) := by
  induction es with
  | nil => simp [fill,Narrow]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have a : (ticket M D x y).rows.length ≤ 2 := pivots_length M D x y
    simp only [fill,addPair]
    split <;> split
    · exact ih
    · exact narrow_add pos _ _ _ ih a
    · exact narrow_add pos _ _ _ ih a
    · exact narrow_add pos _ _ _ (narrow_add pos _ _ _ ih a) a

end UMP.UnitCost.Transfer

