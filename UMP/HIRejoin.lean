import UMP.HIPrefixRepair

/-! # Joining two old prefixes through a different middle pair -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Finset Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


omit [DecidableEq F] in
theorem Chain.append {l m : List (UMP.Selection n)} (h : Chain A j s l u)
    (q : Chain A j u m v) : Chain A j s (l ++ m) v := by
  induction h with
  | nil => exact q
  | step rd g len _ ih => exact .step rd g len (ih q)

theorem Chain.position {l : List (UMP.Selection n)} (h : Chain A j u l v)
    (pos : Position A s j u) : Position A s j v := by
  induction h with
  | nil => exact pos
  | step _ g len _ ih => exact ih (pos.move g len)

def Wave.join (w z : Wave n) : Wave n :=
  ⟨w.path ++ z.path,z.last,w.cells + z.cells,w.work + z.work⟩

def Wave.debit (w : Wave n) (d : ℕ) : Wave n :=
  {w with cells := w.cells + d}

omit [DecidableEq F] in
theorem Valid.debit {m : ℕ} {w : Wave n} (h : Valid A j u m w) (d : ℕ) :
    Valid A j u (m+d) (w.debit d) :=
  ⟨h.steps,Nat.add_le_add_right h.size d,h.bound.trans
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

def repair (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F) (j : ℕ)
    (paths : Vertex n r (N+1) → List (Vertex n r (N+1)))
    (L : List (Vertex n r (N+1))) : List (Fin n) → UMP.Selection n → Wave n
  | [],u => restAt u
  | i :: is,u =>
    if skip r j u then restAt u else
    if i ∈ s ∆ u then repair s t j paths L is u else
    let out := match rewire s {t with path := paths} j u i L with
      | none => (repair s t j paths L is u).record [] 0
      | some v =>
        let a := attempt s t j u v
        if a.1 then (repair s t j paths L is v).record [v] a.2
        else (repair s t j paths L is u).record [] a.2
    out.debit (2*L.length)

theorem repair_spec (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (pos : Position A s j u)
    (paths : Vertex n r (N+1) → List (Vertex n r (N+1)))
    (L : List (Vertex n r (N+1))) (is : List (Fin n)) :
    Valid A j u (is.length * (2*L.length+1)) (repair s t j paths L is u) := by
  induction is generalizing u with
  | nil => exact idle pos.ready
  | cons i is ih =>
    rw [repair,List.length_cons,Nat.succ_mul]
    split
    · exact idle pos.ready
    split
    · have h := ih pos
      exact ⟨h.steps,h.size.trans (Nat.le_add_right _ _),h.bound⟩
    rw [show is.length * (2*L.length+1)+(2*L.length+1) =
      is.length * (2*L.length+1)+1+2*L.length by omega]
    dsimp only
    cases e : rewire s {t with path := paths} j u i L with
    | none => exact ((ih pos).miss (Nat.zero_le _)).debit _
    | some v =>
      obtain ⟨test,cost⟩ := attempt_spec hs bound hit pos v
      dsimp only
      split
      · next ok =>
        obtain ⟨g,len⟩ := test.mp ok
        exact ((ih (pos.move g len)).take pos.ready g len cost).debit _
      · exact ((ih pos).miss cost).debit _

def collect (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) :=
  let w := front s t j x y
  if skip r j w.last then w else
    let q := repair s t j (restored s w.last t) (parents s t j) (centers s j) w.last
    w.join (q.debit (grid s t).length)

theorem collect_spec (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Valid A j s (3*(2*n)*r+n+1) (collect s t j x y) := by
  have h := front_spec hs bound hit
  have pos := h.steps.position (opening (hit_ready hs bound hit).2)
  rw [collect]
  dsimp only
  split
  · exact ⟨h.steps,h.size.trans (by nlinarith),h.bound⟩
  have q := (repair_spec hs bound hit pos (restored s (front s t j x y).last t)
    (parents s t j) (centers s j)).debit (grid s t).length
  refine ⟨h.steps.append q.steps,?_,?_⟩
  · exact (Nat.add_le_add h.size (q.size.trans (Nat.add_le_add (arm_bound hs bound hit) (grid_bound hs bound hit)))).trans_eq (by ring)
  · exact (Nat.add_le_add h.bound q.bound).trans_eq (Nat.add_mul _ _ _).symm

theorem collect_empty (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (empty : (collect s t j x y).path = []) :
    ¬ Independent A (project s t x y) ∧ 0 < t.used ∧
    ∀ e ∈ grid s t, visible t e = true →
      ¬ (Gain A s (project s t e.1 e.2) ∧ distance s (project s t e.1 e.2) = 2*j+1) := by
  apply front_empty hs bound hit
  rw [collect] at empty
  dsimp only at empty
  split at empty
  · exact empty
  · exact (List.append_eq_nil_iff.mp empty).1

end UMP.HI.Bulk
