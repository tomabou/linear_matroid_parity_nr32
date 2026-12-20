import UMP.UnitCellFlags

/-!
# Marking and clearing the very same list of names

There is one reusable bit array per search. The cost of a cycle on
a list of k names, including both final guards, is at most 34 k + 2.
Neither allocation nor full initialization recurs at a pivot.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

def paint (v : Bool) (u : Array Bool) : List (Site n r N) → Array Bool × ℕ
  | [] => (u,1)
  | x::xs =>
    let p := (Code.both .arg (.bit v)).run A (wallID x)
    let t := (Local.array (Plain.flag (F:=F))).put u p.1
    let z := paint v t.1 xs
    (z.1,p.2+t.2+10+z.2)

theorem paint_cons (v : Bool) (u : Array Bool) (x : Site n r N) (l : List (Site n r N)) :
    paint A v u (x::l) =
      let z := paint A v (u.setIfInBounds (wallID x) v) l
      (z.1,17+z.2) := by
  simp only [paint,Code.run,Local.put]

theorem paint_spec (v : Bool) (u : Array Bool) (l : List (Site n r N)) :
    let z := paint A v u l
    z.1.size = u.size ∧ z.2 = 17*l.length+1 ∧ ∀ x : Site n r N, wallID x < u.size →
      z.1[wallID x]? = if wallID x ∈ l.map wallID then some v else u[wallID x]? := by
  induction l generalizing u with
  | nil => simp [paint]
  | cons x l ih =>
    obtain ⟨sz,cost,read⟩ := ih (u.setIfInBounds (wallID x) v)
    simp only [Array.size_setIfInBounds] at sz read
    rw [paint_cons]
    refine ⟨sz,?_,?_⟩
    · dsimp only [List.length_cons]; omega
    intro y h
    rw [read y h]
    by_cases e : y = x
    · subst y
      simp [Array.getElem?_setIfInBounds_self_of_lt h]
    · rw [Array.getElem?_setIfInBounds_ne (wallID_inj.ne (Ne.symm e))]
      exact if_congr (by rw [List.map_cons,List.mem_cons,or_iff_right (wallID_inj.ne e)]) rfl rfl

def Clear (n r N : ℕ) (u : Array Bool) :=
  ∀ x : Site n r N, u[wallID x]? = some false

theorem cycle (l : List (Site n r N)) {u : Array Bool} (clear : Clear n r N u) :
    let t := paint A true u l
    let z := paint A false t.1 l
    (∀ x : Site n r N, t.1[wallID x]? = some (mark l x)) ∧
      Clear n r N z.1 ∧ t.2+z.2 = 34*l.length + 2 := by
  obtain ⟨size,cost,read⟩ := paint_spec A true u l
  obtain ⟨_,pay,erase⟩ := paint_spec A false (paint A true u l).1 l
  have lt (x : Site n r N) := (Array.getElem?_eq_some_iff.mp (clear x)).choose
  refine ⟨?_,?_,by omega⟩
  · intro x
    rw [read x (lt x),clear x]
    by_cases e : x ∈ l <;> simp [List.mem_map,wallID_inj.eq_iff,e]
  · intro x
    rw [erase x (by rw [size]; exact lt x),read x (lt x),clear x]
    simp

end UMP.UnitCost.ProbeCell
