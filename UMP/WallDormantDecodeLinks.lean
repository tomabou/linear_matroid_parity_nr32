import UMP.ShellTreeBasis

/-! # First physical witness for every edge of a retained forest

Register each directed parent at its distinct child address. Sweep the
original list backwards, checking both orientations of each link against
the parent array. Thus earlier occurrences override later ones, including
reversed copies. Both an ordinary pick and a two-row seed can use the
same lookup on the resulting arrays.
-/

namespace UMP.Shell.TreeBasis.LinkIndex
variable {n : ℕ} {I : Type} {x y : Fin n} {edges : List (Fin n × Fin n)}

def parents (n : ℕ) (edges : List (Fin n × Fin n)) : Array (Option (Fin n)) :=
  edges.foldr (fun e z => z.setIfInBounds e.2.val (some e.1)) (Array.replicate n none)

def matchesEdge (a : Array (Option (Fin n))) (x y : Fin n) :=
  a[y.val]? = some (some x)

instance (a : Array (Option (Fin n))) (x y : Fin n) :
    Decidable (matchesEdge a x y) := by unfold matchesEdge; infer_instance

theorem parents_size : (parents n edges).size = n := by
  induction edges with
  | nil => simp [parents]
  | cons e l ih =>
    change ((parents n l).setIfInBounds _ _).size = _
    rw [Array.size_setIfInBounds,ih]

theorem parents_iff (nd : (edges.map Prod.snd).Nodup) :
    matchesEdge (parents n edges) x y ↔ (x,y) ∈ edges := by
  induction edges with
  | nil => simp [matchesEdge,parents]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    change matchesEdge ((parents n l).setIfInBounds b.val (some a)) _ _ ↔ _
    by_cases h : b = y
    · subst b
      have no : (x,y) ∉ l := fun m => ne (List.mem_map.mpr ⟨_,m,rfl⟩)
      simp [matchesEdge,parents_size,no,eq_comm]
    · have diff : b.val ≠ y.val := fun e => h (Fin.ext e)
      simp [matchesEdge,diff,← ih nd,Ne.symm h]

def touch (a : Array (Option (Fin n))) (u v : Fin n) (item : I)
    (z : Array (Option I)) : Array (Option I) :=
  if matchesEdge a u v then z.setIfInBounds v.val (some item) else z

theorem touch_size {a : Array (Option (Fin n))} {u v : Fin n} {item : I}
    {z : Array (Option I)} : (touch a u v item z).size = z.size := by
  unfold touch
  split <;> simp

theorem touch_get {a : Array (Option (Fin n))} (m : matchesEdge a x y)
    (u v : Fin n) (item : I) {z : Array (Option I)} (sz : z.size = n) :
    (touch a u v item z)[y.val]? =
      if u = x ∧ v = y then some (some item) else z[y.val]? := by
  by_cases same : v = y
  · subst v
    have match_iff : matchesEdge a u y ↔ u = x := by
      unfold matchesEdge at *
      rw [m]; simp [eq_comm]
    by_cases eq : u = x <;> simp [touch,match_iff,eq,sz,m]
  have diff : v.val ≠ y.val := fun e => same (Fin.ext e)
  unfold touch
  split <;> simp [diff,same]

abbrev Tail (I : Type) := I × I

def fill (owner : I → Fin n) (a : Array (Option (Fin n)))
    (xy : List (Tail I)) : Array (Option (Tail I)) :=
  xy.foldr (fun e z =>
    let u := owner e.1
    let v := owner e.2
    touch a u v e (touch a v u e z)) (Array.replicate n none)

def both (owner : I → Fin n) (x y : Fin n) (e : Tail I) : Bool :=
  decide ((owner e.1 = x ∧ owner e.2 = y) ∨ (owner e.1 = y ∧ owner e.2 = x))

theorem fill_size (owner : I → Fin n) (a : Array (Option (Fin n))) (xy : List (Tail I)) :
    (fill owner a xy).size = n := by
  induction xy with
  | nil => simp [fill]
  | cons e l ih =>
    unfold fill at *
    rw [List.foldr_cons,touch_size,touch_size,ih]

theorem fill_first (owner : I → Fin n) {a : Array (Option (Fin n))}
    (m : matchesEdge a x y) (xy : List (Tail I)) :
    (fill owner a xy)[y.val]? = some (xy.find? (both owner x y)) := by
  induction xy with
  | nil => simp [fill]
  | cons e l ih =>
    let u := owner e.1
    let v := owner e.2
    let z := fill owner a l
    change (touch a u v e (touch a v u e z))[y.val]? = _
    have sz : z.size = n := fill_size _ _ _
    rw [touch_get m _ _ _ (touch_size.trans sz),touch_get m _ _ _ sz,List.find?_cons]
    by_cases left : u = x ∧ v = y
    · have yes : both owner x y e = true := decide_eq_true (.inl left)
      rw [ite_eq_left left,yes]
    by_cases right : v = x ∧ u = y
    · have yes : both owner x y e = true := decide_eq_true (.inr right.symm)
      rw [ite_eq_right left,ite_eq_left right,yes]
    have zero : both owner x y e = false := by
      exact decide_eq_false (not_or.mpr ⟨left,fun q => right q.symm⟩)
    simp [left,right,zero,z,ih]

structure Table (n : ℕ) (I : Type) where
  fromVertex : Array (Option (Fin n))
  edge : Array (Option (Tail I))

def build (owner : I → Fin n) (edges : List (Fin n × Fin n))
    (xy : List (Tail I)) : Table n I :=
  let a := parents n edges
  ⟨a,fill owner a xy⟩

def Table.get (q : Table n I) (x y : Fin n) : Option (Tail I) :=
  if matchesEdge q.fromVertex x y then q.edge[y.val]?.join else q.edge[x.val]?.join

theorem get_eq (owner : I → Fin n) (xy : List (Tail I))
    (nd : (edges.map Prod.snd).Nodup) (hit : tree edges x y) :
    (build owner edges xy).get x y = xy.find? (both owner x y) := by
  change (if matchesEdge (parents n edges) x y then
    (fill owner (parents n edges) xy)[y.val]?.join else
    (fill owner (parents n edges) xy)[x.val]?.join) = _
  by_cases m : matchesEdge (parents n edges) x y
  · rw [ite_eq_left m,fill_first owner m]
    rfl
  · rw [ite_eq_right m]
    have rev := (parents_iff nd).mpr (hit.resolve_left (mt (parents_iff nd).mpr m))
    have same : both owner y x = both owner x y := by
      funext e
      simp [both,or_comm]
    rw [fill_first owner rev,same]
    rfl

end UMP.Shell.TreeBasis.LinkIndex
