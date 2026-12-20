import UMP.UnitBirth

/-! # Mark a list of physical indices with exactly one Boolean array -/
namespace UMP.UnitSearch
variable {n : ℕ}

def addBits : List (Fin n) → Vector Bool n → Vector Bool n
  | [],v => v
  | i::l,v => addBits l (v.set i.val true i.isLt)

@[macro_inline] def bitmap (l : List (Fin n)) :=
  (addBits l (Vector.ofFn fun _ => false)).get

theorem addBits_eq (l : List (Fin n)) (v : Vector Bool n) :
    (addBits l v).get = put v.get (fun _ => true) l := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    have h : (v.set i.val true i.isLt).get = Function.update v.get i true := by
      funext j
      change (v.set i.val true i.isLt)[j.val] = _
      by_cases e : i = j
      · subst j; simp
      simp only [Vector.getElem_set,Fin.val_inj,Function.update_apply,e,Ne.symm e,ite_false]; rfl
    rw [addBits,ih,h,put_cons]

theorem bitmap_eq (l : List (Fin n)) : bitmap l = mark l := by
  have init : (Vector.ofFn (fun _ : Fin n => false)).get = fun _ => false := by
    funext j; change (Vector.ofFn (fun _ : Fin n => false))[j.val] = false; simp
  rw [bitmap,addBits_eq,init]
  rfl

end UMP.UnitSearch
