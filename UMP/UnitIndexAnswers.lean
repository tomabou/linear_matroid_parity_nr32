import UMP.UnitIndexDecode
import UMP.UnitColumnSolve

/-! # Reusing the same address area throughout a forest -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Traces
open HI.PhaseLink HI.PhaseLink.Reduced
variable {h l : ℕ} {b : Buffers ℕ} {a : Atlas (Node n r N)} {D : Bank n r N F}
    {xs : List (Ticket n r N)} {t : Table} {q : ID n r N}

open Shell.TreeBasis HI.PhaseLink.Reduced.Static HI.PhaseLink.Reduced.Static.Stream
variable {g : Graph n r N F} {c : Vector (Columns.Column F) g.size}

def Allowed (a : Atlas (Node n r N)) (D : Bank n r N F) (g : Graph n r N F) : Prop :=
  ∀ e ∈ g.chosen.1, ∀ x ∈ g.path e, legal a D x

/-- Each entry of a row is finished before the scratch region is
handed on to the next path. -/
def answers (D : Bank n r N F) (l : ℕ) (g : Graph n r N F) (h : ℕ)
    (c : Vector (Columns.Column F) g.size) :
    List (Pick (Fin g.size) ℕ) → Buffers ℕ → (List (Answer n r N F) × Buffers ℕ) × ℕ
  | [],b => (([],b),0)
  | e::es,b =>
    let x := Columns.coeff A h c e.src e.row
    let y := Columns.coeff A h c e.dst e.row
    let w := g.path e
    let z := decode A D w b
    let out := Tiny.combine x.1 y.1 (g.vector e.src) (g.vector e.dst)
    let rest := answers D l g h c es z.1.2
    let pay := x.2+y.2+470*(1+l)+76*w.length+10*z.1.1.length+z.2+20
    (((z.1.1,out)::rest.1.1,rest.1.2),pay+rest.2)

theorem run_answers (legal : Allowed a D g) (paths : Columns.Bounded D l g)
    (room : Space a l b) (es : List (Pick (Fin g.size) ℕ)) (sub : es ⊆ g.chosen.1) :
    let z := answers A D l g h c es b
    let old := es.map (Columns.answer A D l g h c)
    z.1.1 = old.map Prod.fst ∧ Space a l z.1.2 ∧ z.2 ≤ (old.map Prod.snd).sum := by
  induction es generalizing b with
  | nil => exact ⟨rfl,room,le_rfl⟩
  | cons e es ih =>
    have m := sub List.mem_cons_self
    obtain ⟨out,sz,cost⟩ := decoded A room (paths e m).1 (legal e m)
    obtain ⟨eq,space,fee⟩ := ih sz (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    simp only [answers,List.map_cons,List.sum_cons]
    refine ⟨?_,space,Nat.add_le_add ?_ fee⟩
    · rw [eq,out]
      rfl
    dsimp only [Columns.answer]
    rw [out] at cost ⊢
    omega

end Traces

end UMP.UnitCost.DirectIndex
