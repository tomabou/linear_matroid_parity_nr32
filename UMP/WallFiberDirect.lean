import UMP.WallFiber
import UMP.WallBandsBucket

/-! # Stable support extraction by direct physical addressing

No hashed pair keys are used. Scatter the candidate stream by the first
index, traverse these buckets in the prescribed order and scatter the
result by the second index. All occurrences of a fixed pair are now
consecutive. Only equality of adjacent representatives is tested. -/
namespace UMP.Shell.Chain.Probe.Fiber
open UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
variable {R C : Type} [DecidableEq R] [DecidableEq C] {p q : ℕ}

def squeeze : List R → List R
  | [] => []
  | x::xs =>
    let ys := squeeze xs
    if ys.head? = some x then ys else x::ys

@[macro_inline] def directRead (slot : R → Fin p) (xs : List (R × C)) :=
  let t := Buckets.build (fun e : R × C => (slot e.1).val) p xs
  fun x => (t[(slot x).val]?.getD []).map Prod.snd

def ordered (rs : List R) (r : R → Fin p) (c : C → Fin q) (xs : List (R × C)) :=
  let a := directRead r xs
  let ys := rs.flatMap fun x => (a x).map (fun y => (y,x))
  let b := directRead c ys
  fun y => squeeze (b y)

variable [Hashable R] [Hashable C]

omit [DecidableEq C] [Hashable C] in
theorem directRead_eq (slot : R → Fin p) (inj : Function.Injective slot)
    (xs : List (R × C)) : directRead slot xs = read xs := by
  funext x
  simp only [directRead,Buckets.lookup _ _ _ (slot x).isLt]
  induction xs with
  | nil => simp [read_nil]
  | cons a xs ih =>
    obtain ⟨y,z⟩ := a
    have eq : (slot y).val = (slot x).val ↔ y = x := Fin.ext_iff.symm.trans inj.eq_iff
    by_cases e : y = x <;> simp [eq,e,read_cons,ih]

omit [Hashable R] in
theorem squeeze_append (x : R) (k : C) (xs : List R) (ys : List C)
    (fresh : x ∉ squeeze xs) :
    squeeze (read (ys.map (fun y => (y,x))) k ++ xs) =
      if k ∈ ys then x::squeeze xs else squeeze xs := by
  have no : (squeeze xs).head? ≠ some x := by
    intro e
    obtain ⟨_,h⟩ := List.head?_eq_some_iff.mp e
    exact fresh (by rw [h];simp)
  induction ys with
  | nil => simp [read_nil]
  | cons y ys ih =>
    rw [List.map_cons,read_cons]
    by_cases e : y = k
    · subst y
      rw [ite_eq_left rfl,List.cons_append,squeeze,ih]
      by_cases m : k ∈ ys <;> simp [m,no]
    · simp [e,Ne.symm e,ih]

theorem squeeze_invert (rs : List R) (nr : rs.Nodup) (xs : List (R × C)) (k : C) :
    squeeze (read (invert rs xs) k) = rs.filter fun x => decide ((x,k) ∈ xs) := by
  induction rs with
  | nil => simp [invert,read_nil,squeeze]
  | cons x rs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nr
    have avoid : x ∉ squeeze (read (invert rs xs) k) := by
      rw [ih tail]
      simp [fresh]
    change squeeze (read (((read xs x).map (fun y => (y,x))) ++ invert rs xs) k) = _
    rw [read_append,squeeze_append _ _ _ _ avoid,ih tail,List.filter_cons]
    by_cases e : (x,k) ∈ xs <;> simp [read_mem,e]

omit [Hashable R] [Hashable C] in
theorem ordered_eq (rs : List R) (nr : rs.Nodup) (r : R → Fin p) (c : C → Fin q)
    (ir : Function.Injective r) (ic : Function.Injective c) (xs : List (R × C)) :
    ordered rs r c xs = fun y => rs.filter fun x => decide ((x,y) ∈ xs) := by
  -- The dictionaries in this proof are used only for their lookup equations.
  let : Hashable R := ⟨fun x => hash (r x).val⟩
  let : Hashable C := ⟨fun y => hash (c y).val⟩
  funext y
  simp only [ordered,directRead_eq _ ir,directRead_eq _ ic]
  exact squeeze_invert rs nr xs y

/- Number of cells in the intermediate stream. Neither input order nor
multiplicity nor gaps in the direct-address universe affect the equality. -/
omit [DecidableEq C] [Hashable C] in
theorem ordered_size (rs : List R) (nr : rs.Nodup) (ar : ∀ y, y ∈ rs)
    (r : R → Fin p) (ir : Function.Injective r) (xs : List (R × C)) :
    (rs.flatMap fun x => (directRead r xs x).map fun y => (y,x)).length = xs.length := by
  rw [directRead_eq _ ir]
  exact invert_length rs nr ar xs

end UMP.Shell.Chain.Probe.Fiber
