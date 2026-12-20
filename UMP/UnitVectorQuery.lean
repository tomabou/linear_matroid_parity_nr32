import UMP.UnitDirectSweep

/-! # Direct-address updates of the outer class register -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower ScanCost
set_option synthInstance.maxSize 4096
variable {F X U J S T M W W' R : Type} {a b : ℕ}

abbrev Register (b : ℕ) (S : Type) := Vector (Fin b) b × S

def reveal (r : Register b S) : Registry (Fin b) S := (r.1.get,r.2)

def respond (z : Answer (Register b S) T × ℕ) : Answer (Registry (Fin b) S) T × ℕ :=
  (⟨reveal z.1.state,z.1.out,z.1.visits⟩,z.2)

def load (live : Fin b → Bool) (ask : Ask (Fin b) S T) (i j : Fin b)
    (s : Register b S) : Answer (Register b S) T × ℕ :=
  let n := 2+2+1+2+1
  if live i = true ∧ live j = true ∧ s.1.get i ≠ s.1.get j then
    let u := ask i j s.2
    match u.1.out with
    | none =>
      let v := s.1.set j.val (s.1.get i) j.isLt
      (⟨(v,u.1.state),none,u.1.visits⟩,n+1+u.2+1+1+1)
    | some t => (⟨(s.1,u.1.state),some t,u.1.visits⟩,n+1+u.2+1)
  else (⟨s,none,0⟩,n)

theorem updated (v : Vector X b) (i : Fin b) (x : X) :
    (v.set i.val x i.isLt).get = Function.update v.get i x := by
  funext j
  change (v.set i.val x i.isLt)[j.val] = _
  simp only [Vector.getElem_set,Fin.val_inj,Function.update_apply]
  by_cases h : i = j
  · subst j; simp
  simp only [h,Ne.symm h,ite_false]; rfl

private theorem pair_if {A B : Type} {f : A → B} {p : Prop} {d t : Decidable p}
    {x y : A} {u v : B} (a : f x = u) (b : f y = v) :
    f (@ite A p d x y) = @ite B p t u v := by
  cases Subsingleton.elim d t
  cases d <;> assumption

theorem load_eq (live : Fin b → Bool) (ask : Ask (Fin b) S T) (i j : Fin b)
    (s : Register b S) :
    respond (load live ask i j s) = openOne live ask i j (reveal s) := by
  simp only [load,openOne,reveal]
  apply pair_if
  · cases (ask i j s.2).1.out <;> simp only [respond,reveal,updated]
  rfl

end UMP.UnitBand.Direct
