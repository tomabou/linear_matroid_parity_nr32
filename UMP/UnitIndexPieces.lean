import UMP.UnitIndexTop

/-! # The second pass pays for all returned support labels -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Traces
open HI.PhaseLink HI.PhaseLink.Reduced
variable {h l : ℕ} {b : Buffers ℕ} {a : Atlas (Node n r N)} {D : Bank n r N F}
    {xs : List (Ticket n r N)} {t : Table} {q : ID n r N}

def part (D : Bank n r N F) (t : Table) : Ticket n r N → List (Fin n) × ℕ
  | .inl e => ([e],5)
  | .inr (q,k,i) =>
    let p := t.probe A (page n r N) q
    let test := Code.eq.run A (k,p.1)
    if test.1 then ((i.map fun u => (choiceAt (D q k) u).1).getD [],p.2+test.2+37)
    else ([],p.2+test.2+9)

theorem part_eq (D : Bank n r N F) (t : Table) (x : Ticket n r N) :
    (part A D t x).1 = piece D (t.get (page n r N)) x ∧
    (part A D t x).2 ≤ 100 := by
  rcases x with e|⟨p,k,i⟩
  · exact ⟨rfl,by change 5 ≤ 100; decide⟩
  obtain ⟨get,fee⟩ := Table.probe_spec A (page n r N) t p
  have len : (page n r N).fee = 32 := rfl
  simp only [part,piece,Code.run,decide_eq_true_eq,get]
  split <;> exact ⟨rfl,by dsimp only; omega⟩

def copy (D : Bank n r N F) (t : Table) : List (Ticket n r N) → List (Fin n) × ℕ
  | [] => ([],2)
  | x :: l =>
    let p := part A D t x
    let z := copy D t l
    (p.1 ++ z.1,p.2+z.2+12+20*p.1.length)

theorem copy_eq (D : Bank n r N F) (t : Table) (xs : List (Ticket n r N)) :
    let z := copy A D t xs
    z.1 = xs.flatMap (piece D (t.get (page n r N))) ∧
    z.2 ≤ 2 + 112*xs.length + 20*z.1.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨eq,pay⟩ := part_eq A D t x
    obtain ⟨a,b⟩ := ih
    simp only [copy,List.flatMap_cons,List.length_cons,List.length_append]
    exact ⟨by rw [eq,a],by omega⟩

end Traces

end UMP.UnitCost.DirectIndex
