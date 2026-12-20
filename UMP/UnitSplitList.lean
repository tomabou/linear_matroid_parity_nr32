import UMP.UnitSplitClass
import UMP.UnitCompress

/-!
# Compile the finite field into a list of scalar tests

This list depends only on the field. No enumeration, ordering, hashing
or conversion of field elements to integers occurs at run time.
-/
namespace UMP.UnitCost.Split
variable {F : Type} [Field F] [DecidableEq F] {n r m q : ℕ}
    (A : PairMatrix F r n) (d : Test F)
open UnitAlphabet

def cascade : List (Test F) → Code F Row Names
  | [] => .snd
  | h :: t => .pipe (.both .fst (cascade t)) (divide h)

theorem NamesFor.change {R S : Fin n → Fin n → Prop} {a : Names}
    (ok : NamesFor a R) (h : ∀ x y, R x y ↔ S x y) : NamesFor a S :=
  ⟨ok.size,ok.selected,fun x y => (ok.classes x y).trans (h x y)⟩

theorem cascade_spec (i : ℕ) {a : Names} {R : Fin n → Fin n → Prop}
    (ok : NamesFor a R) (l : List (Test F)) :
    let z := (cascade l).run A (i,a)
    NamesFor z.1 (fun x y => R x y ∧ ∀ h ∈ l, flag A h i x = flag A h i y) ∧
      z.2 ≤ 1 + (23 + 150*n)*l.length := by
  induction l with
  | nil =>
    exact ⟨ok.change (by intro x y; simp),by simp [cascade,Code.run]⟩
  | cons h t ih =>
    obtain ⟨yes,bill⟩ := ih
    have cap := (divide_spec A h (i,((cascade t).run A (i,a)).1)).2.2
    simp only [cascade,Code.run,List.length_cons]
    refine ⟨(refined A h i yes).change ?_,?_⟩
    · intro x y
      simp only [List.forall_mem_cons]
      tauto
    · rw [Nat.mul_succ]
      omega

def letters (L : Letters F q) :=
  (List.finRange q).flatMap fun i =>
    [(⟨false,L.vals[i.val]⟩ : Test F), ⟨true,L.vals[i.val]⟩]

omit [Field F] [DecidableEq F] in
theorem length (L : Letters F q) : (letters L).length = 2*q := by
  simp [letters,List.length_flatMap,Nat.mul_comm]

omit [Field F] [DecidableEq F] in
theorem includes (L : Letters F q) (d : Test F) : d ∈ letters L := by
  rcases d with ⟨b,x⟩
  obtain ⟨i,e⟩ := L.complete.2 x
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by cases b <;> simp [e]⟩

theorem flags (L : Letters F q) (i : Fin r) (x y : Fin n) :
    (∀ h ∈ letters L, flag A h i x = flag A h i y) ↔
      ∀ b, A i (x,b) = A i (y,b) := by
  constructor
  · intro h b
    let t : Test F := ⟨b,A i (y,b)⟩
    simpa [flag,cell,t,sub_eq_zero,i.isLt,x.isLt,y.isLt] using h t (includes L t)
  · intro h t _
    simp [flag,cell,i.isLt,x.isLt,y.isLt,h]

end UMP.UnitCost.Split
