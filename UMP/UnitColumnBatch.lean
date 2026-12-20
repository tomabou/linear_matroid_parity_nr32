import UMP.UnitColumnStore

/-! # Filling a sparse column, charging each write even at a repeated row -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

variable {b : Space F} {c : UnitColumn F} {z : Column F} {i : ℕ}

def fill (h : ℕ) : Column F → List (ℕ × F) → Column F × ℕ
  | z,[] => (z,2)
  | z,p::l =>
    let t := store A h z p.1 p.2
    let u := fill h t.1 l
    (u.1,t.2+u.2)

def build (h : ℕ) (b : Space F) (l : List (ℕ × F)) :=
  let u := fill A h (start b) l
  (u.1,10+u.2)

theorem fill_eq (l : List (ℕ × F)) (old : Holds h c z)
    (lim : ∀ p ∈ l, p.1 < h) (fit : z.used + l.length ≤ z.buf.2.size) :
    Holds h (c.insertMany l) (fill A h z l).1 ∧ (fill A h z l).2 ≤ 2+48*l.length := by
  induction l generalizing z c with
  | nil => exact ⟨old,le_rfl⟩
  | cons p l ih =>
    rw [List.length_cons] at fit
    obtain ⟨ok,sz,num,pay⟩ := store_eq A old (lim p (by simp)) p.2 (by omega)
    obtain ⟨rest,w⟩ := ih ok (fun q m => lim q (List.mem_cons_of_mem p m)) (by omega)
    rw [fill,UnitColumn.insertMany_cons,List.length_cons]
    exact ⟨rest,by dsimp only; omega⟩

theorem build_eq (l : List (ℕ × F)) (domain : h ≤ b.1.size)
    (lim : ∀ p ∈ l, p.1 < h) (fit : l.length ≤ b.2.size) :
    Holds h (UnitColumn.ofList l) (build A h b l).1 ∧
      (build A h b l).2 ≤ (UnitColumn.build l).2 := by
  obtain ⟨ok,pay⟩ := fill_eq A l (initial domain) lim (by simpa [start])
  exact ⟨ok,by dsimp only [build,UnitColumn.build]; omega⟩

end UMP.UnitCost.Columns
