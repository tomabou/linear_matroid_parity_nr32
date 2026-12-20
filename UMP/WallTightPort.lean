import UMP.WallTight
import UMP.WallTightArc

/-! # Ordinary contacts have different owners

At a shared entrance every first record has the same grade. The first
entrance and any exit of that owner would exceed the deadline. A pair
of exits is either masked or at a repeated direct grade.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse
open Records Records.Plan Shell.Chain Sum Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {h : Completed A s Z} {ps : List (Frozen.Pivot (Node n r N))}
    {p q : Records.Pair n r N F} {u v : V (Fin xs.length) Bool}

def portAt (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (xs : List (Records.Pair n r N F)) (k : ℕ) :
    V (Fin xs.length) Bool → Port n r N F
  | inl i => (xs.get i).enter
  | inr (inl i) => (xs.get i).exit
  | inr (inr false) => Records.anchor s Z t j H
  | inr (inr true) => ⟨2*t.tick H+1-(beginAt s Z t j H+k),.plain,0⟩

theorem portAt_grade (u : V (Fin xs.length) Bool) :
    (portAt s Z t j H xs k u).grade = recoveryGrade s Z t j H k xs u := by
  rcases u with i|i|(_|_) <;> rfl

theorem portAt_column (u : V (Fin xs.length) Bool) :
    (portAt s Z t j H xs k u).value = recoveryColumn s Z t j H xs u := by
  rcases u with i|i|(_|_) <;> rfl

theorem portAt_cases (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (early : later (Plan.step xs) u = false) (nu : project (owner xs) u ≠ probe xs) (k : ℕ) :
    (portAt s Z t j H xs k u = Records.anchor s Z t j H ∧
      collapseKey xs (project (owner xs) u) = inr false) ∨
    ∃ p ∈ table s Z t j H prev, ∃ b : Bool,
      portAt s Z t j H xs k u = port (p,b) ∧
      collapseKey xs (project (owner xs) u) = inl (p.owner,b) ∧ (b = false → p.index = 1) := by
  rcases u with i|i|(_|_)
  · have m := onTable _ (xs.get_mem i)
    have pos := table_pos c mh m
    have zero : (xs.get i).index-1 = 0 := by_contra fun no =>
      Bool.false_ne_true (early.symm.trans (decide_eq_true no))
    exact .inr ⟨_,m,false,rfl,rfl,fun _ => by omega⟩
  · exact .inr ⟨_,onTable _ (xs.get_mem i),true,rfl,rfl,fun h => nomatch h⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact (nu rfl).elim

theorem hidden_mask (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (mp : p ∈ table s Z t j H prev) {b : Bool} (early : b = false → p.index = 1) :
    hiddenExit (lookupTip s Z t j H) (port (p,b)) =
      clash (lookupTip s Z t j H) (inr false) (inl (p.owner,b)) := by
  rcases (mem_table c mh).mp mp with ⟨_,_,rfl⟩|⟨C,_,m,_,_,rfl⟩
  · cases b <;> rfl
  cases b
  · have one : m = 1 := early rfl
    by_cases inside : lookupTip s Z t j H ∈ C <;>
      simp [hiddenExit,port,Records.materialize,Records.entrance,one,inside,clash]
  · rfl

theorem exit_compare (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (mp : p ∈ table s Z t j H prev) (mq : q ∈ table s Z t j H prev)
    (eq : p.owner = q.owner) (one : p.index = 1) : p.exit.grade ≤ q.exit.grade := by
  cases e : p.owner with
  | inl i =>
    have same := (table_atom c mh mp e).2.symm.trans (table_atom c mh mq (eq.symm.trans e)).2
    exact le_of_eq (congrArg (fun a => a.exit.grade) same)
  | inr C =>
    have pos := table_pos c mh mq
    have a : p.exit.grade = beginAt s Z t j C + p.index :=
      congrArg (fun a => a.exit.grade) (table_child c mh mp e).2.2.symm
    have b : q.exit.grade = beginAt s Z t j C + q.index :=
      congrArg (fun a => a.exit.grade) (table_child c mh mq (eq.symm.trans e)).2.2.symm
    omega

theorem different_owner (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (mp : p ∈ table s Z t j H prev) (mq : q ∈ table s Z t j H prev)
    (gp : p.enter.grade + p.exit.grade = 2*t.tick H+1+1)
    (gq : q.enter.grade + q.exit.grade = 2*t.tick H+1+1)
    {b d : Bool} (ep : b = false → p.index = 1) (eq : d = false → q.index = 1)
    (clear : clash (lookupTip s Z t j H) (inl (p.owner,b)) (inl (q.owner,d)) = false)
    (grade : (port (p,b)).grade + (port (q,d)).grade = 2*t.tick H+1) :
    p.owner ≠ q.owner := by
  intro same
  cases b <;> cases d <;> simp only [port,Bool.false_eq_true,ite_true,ite_false] at grade
  · have := exit_compare c mh mp mq same (ep rfl)
    have := exit_compare c mh mq mp same.symm (eq rfl)
    omega
  · have := exit_compare c mh mp mq same (ep rfl)
    omega
  · have := exit_compare c mh mq mp same.symm (eq rfl)
    omega
  · cases e : p.owner with
    | inl i =>
      have id := (table_atom c mh mp e).2.symm.trans (table_atom c mh mq (same.symm.trans e)).2
      rw [id] at grade
      omega
    | inr C => simp [← same,e,clash] at clear

end UMP.HI.PhaseLink.Reduced.Static.Join
