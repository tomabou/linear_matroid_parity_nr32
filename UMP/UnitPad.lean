import UMP.UnitGroupData

/-! # Linear clearing on the written coordinates, even with repeated names -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


/-- One reusable clean bit vector. The proof is erased. -/
abbrev Pad (m : ℕ) := {v : Vector Bool m // ∀ i : Fin m, v[i.val] = false}

def fresh (m : ℕ) : Pad m := ⟨Vector.ofFn fun _ => false,by simp⟩

variable (a : Axis V m)

def flags (v : Vector Bool m) (l : List V) (b : Bool) := write a (fun _ => b) l v

theorem at_index (v : Vector Bool m) (l : List V) (b : Bool) (i : Fin m) :
    (flags a v l b)[i.val] = if i ∈ l.map a.id then b else v[i.val] := by
  unfold flags
  induction l generalizing v with
  | nil => simp [write]
  | cons x l ih =>
    rw [write,ih,List.map_cons]
    simp only [List.mem_cons,setAt,Vector.getElem_set,Fin.val_inj]
    by_cases e : i = a.id x
    · subst i; simp
    simp [e,Ne.symm e]

abbrev Marked (l : List V) := {v : Vector Bool m //
  ∀ i : Fin m, v[i.val] = if i ∈ l.map a.id then true else false}

def color (z : Pad m) (l : List V) : Marked a l :=
  ⟨flags a z.1 l true,fun i => by rw [at_index,z.2]⟩

def wipe (l : List V) (t : Marked a l) : Pad m :=
  ⟨flags a t.1 l false,fun i => by rw [at_index,t.2]; split <;> rfl⟩

theorem wipe_eq (l : List V) (t : Marked a l) (z : Pad m) : wipe a l t = z := by
  apply Subtype.ext
  apply Vector.ext
  intro i h
  exact ((wipe a l t).2 ⟨i,h⟩).trans (z.2 ⟨i,h⟩).symm

theorem mask_eq [DecidableEq V] (z : Pad m) (l : List V) :
    read a (color a z l).1 = mark l := by
  funext i
  change (color a z l).1[(a.id i).val] = _
  rw [(color a z l).2,mark_eq]
  simp [List.mem_map,a.back.injective.eq_iff]

end UMP.UnitSearch.Direct
