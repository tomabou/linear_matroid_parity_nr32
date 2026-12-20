import UMP.WallRecoverMenu

/-! # Consuming a bucket once for all copies of a forward source

The scan consumes each outgoing bucket on its *first* reached physical
source.  On return, that source overwrites later winners for its target
ports. Thus the order of the descriptors inside a bucket is irrelevant.
The order of the physical sources, including copies, is preserved. -/
namespace UMP.Shell.Chain.Probe.Front
open Finset
variable {X : Type} {d : ℕ}

def put {α : Type} (v : Vector α d) (i : Fin d) (a : α) :=
  v.set i.val a i.isLt

@[simp] theorem get_put {α : Type} (v : Vector α d) (i j : Fin d) (a : α) :
    (put v i a).get j = if i = j then a else v.get j := by
  change (v.set i.val a i.isLt)[j.val] = if i = j then a else v[j.val]
  rw [Vector.getElem_set]
  simp [Fin.val_inj]

@[simp] theorem get_const {α : Type} (a : α) (i : Fin d) :
    (Vector.replicate d a).get i = a := by
  exact Vector.getElem_replicate i.isLt

abbrev Boxes (d : ℕ) := Vector (List (Fin d)) d
abbrev Winners (X : Type) (d : ℕ) := Vector (Option X) d

def build : List (Fin d × Fin d) → Boxes d
  | [] => Vector.replicate d []
  | (i,j) :: l =>
    let old := build l
    put old i (j :: old.get i)

def load (v : Boxes d) := ∑ i, (v.get i).length

theorem build_mem (l : List (Fin d × Fin d)) (i j : Fin d) :
    j ∈ (build l).get i ↔ (i,j) ∈ l := by
  induction l with
  | nil => simp [build]
  | cons e l ih =>
    rcases e with ⟨x,y⟩
    by_cases h : x = i
    · subst x
      simp [build,ih]
    · simp [build,h,Ne.symm h,ih]

theorem build_load (l : List (Fin d × Fin d)) : load (build l) = l.length := by
  induction l with
  | nil => simp [load,build]
  | cons e l ih =>
    rcases e with ⟨x,y⟩
    have val (i : Fin d) :
        ((build ((x,y) :: l)).get i).length =
          ((build l).get i).length + if x = i then 1 else 0 := by
      by_cases h : x = i
      · subst i; simp [build]
      · simp [build,h]
    simp only [load,val,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    rw [← load,ih,List.length_cons]

theorem load_deplete (b : Boxes d) (i : Fin d) :
    load (put b i []) + (b.get i).length = load b := by
  have val (j : Fin d) :
      ((put b i []).get j).length + (if i = j then (b.get i).length else 0) =
        (b.get j).length := by
    by_cases e : i = j
    · subst i; simp
    · simp [e]
  simpa only [load,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] using
    (sum_congr (s₁ := Finset.univ) rfl (fun j _ => val j))

def advertise (x : X) (l : List (Fin d)) (a : Winners X d) :=
  l.foldl (fun b i => put b i (some x)) a

theorem advertised (x : X) (l : List (Fin d)) (a : Winners X d) (i : Fin d) :
    (advertise x l a).get i = if i ∈ l then some x else a.get i := by
  induction l generalizing a with
  | nil => simp [advertise]
  | cons j l ih =>
    change (advertise x l (put a j (some x))).get i = _
    rw [ih,get_put]
    by_cases e : i ∈ l <;> simp [e,eq_comm]

/-- The counter measures the number of individual advertised entries. -/
def consume (src : X → Fin d) : List X → Boxes d → Winners X d × ℕ
  | [],_ => (Vector.replicate d none,0)
  | x :: xs,b =>
    let i := src x
    let ls := b.get i
    let old := consume src xs (put b i [])
    (advertise x ls old.1,old.2 + ls.length)

theorem consume_le (src : X → Fin d) (xs : List X) (b : Boxes d) :
    (consume src xs b).2 ≤ load b := by
  induction xs generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact (Nat.add_le_add_right (ih (put b (src x) [])) _).trans_eq (load_deplete b (src x))

theorem consume_eq (src : X → Fin d) (xs : List X) (b : Boxes d) (j : Fin d) :
    (consume src xs b).1.get j = xs.find? (fun x => decide (j ∈ b.get (src x))) := by
  induction xs generalizing b with
  | nil => simp [consume]
  | cons x xs ih =>
    simp only [consume,advertised,List.find?_cons]
    by_cases h : j ∈ b.get (src x)
    · simp [h]
    · simp only [h,ite_false,decide_false,ih]
      apply List.find?_congr
      intro y _
      by_cases e : src x = src y
      · simp [← e,h]
      · simp [e]

end UMP.Shell.Chain.Probe.Front
