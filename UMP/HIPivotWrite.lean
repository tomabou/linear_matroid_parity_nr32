import UMP.HIPivotScatter

/-! # Explicit list of scalar assignments for an HI update

First form every scalar using the previous matrix. In particular, writing
an entrance cannot destroy a source still needed later in this pivot.
Coincident entrance names are legal and write the same value twice.
-/
namespace UMP.HI.Step2
variable {V F : Type} [DecidableEq V] [Field F] {base : V → Bool} {A : V → V → F}
    {d : Step2 V} {x y a b : V} {vs : List V}

def lines (d : Step2 V) (b : V) (vs : List V) : List (V × V) :=
  (d.tip :: vs).flatMap fun x =>
    if d.tipRow then [(x,d.bud),(x,d.g),(x,b)] else [(d.bud,x),(d.g,x),(b,x)]

def edits (d : Step2 V) (A : V → V → F) (b : V) (vs : List V) : List ((V × V) × F) :=
  (d.lines b vs).map fun p => (p,d.after A p.1 p.2)

def commit (A : V → V → F) (es : List ((V × V) × F)) : V → V → F :=
  let m := es.foldl (fun acc e => Function.update acc e.1 e.2) (Function.uncurry A)
  fun x y => m (x,y)

omit [DecidableEq V] [Field F] in
theorem lines_length (d : Step2 V) (b : V) (vs : List V) :
    (d.lines b vs).length = 3*(vs.length+1) := by
  have aux (l : List V) : (l.flatMap fun x =>
      if d.tipRow then [(x,d.bud),(x,d.g),(x,b)] else [(d.bud,x),(d.g,x),(b,x)]).length =
      3*l.length := by
    induction l with
    | nil => simp
    | cons z zs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      split <;> simp only [List.length_cons,List.length_nil] <;> omega
  exact aux (d.tip :: vs)

theorem edits_length (d : Step2 V) (A : V → V → F) (b : V) (vs : List V) :
    (d.edits A b vs).length = 3*(vs.length+1) := by
  rw [edits,List.length_map,lines_length]

omit [Field F] in
theorem write_list (f g : V × V → F) (l : List (V × V)) (p : V × V) :
    (l.map (fun e => (e,g e))).foldl (fun acc e => Function.update acc e.1 e.2) f p =
      if p ∈ l then g p else f p := by
  induction l generalizing f with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    by_cases m : p = q
    · subst q; simp
    · simp [m]

theorem Two.lines (two : d.Two A d.g b) (ok : d.Valid base A)
    (cover : ∀ z, d.Outside A z → z ∈ vs) (ne : d.after A x y ≠ A x y) :
    (x,y) ∈ d.lines b vs := by
  have g := two.band ok ne
  apply List.mem_flatMap.mpr
  split at g
  · next h =>
    refine ⟨x,List.mem_cons.mpr (g.1.imp_right (cover x)),?_⟩
    simpa [h] using g.2
  · next h =>
    refine ⟨y,List.mem_cons.mpr (g.1.imp_right (cover y)),?_⟩
    simpa [h] using g.2

theorem Two.commit (two : d.Two A d.g b) (ok : d.Valid base A)
    (cover : ∀ z, d.Outside A z → z ∈ vs) : Step2.commit A (d.edits A b vs) = d.after A := by
  funext x y
  rw [Step2.commit,edits]
  refine (write_list (Function.uncurry A) (Function.uncurry (d.after A))
    (d.lines b vs) (x,y)).trans ?_
  split
  · rfl
  · next h => exact (Classical.byContradiction fun ne => h (two.lines ok cover ne)).symm

end UMP.HI.Step2
