import UMP.CostSets
import UMP.HIMergeSolver

/-!
# Reading a hit into the next dictionary's two index sets

The two paths can contain both endpoints of a pair. Mark occurrence, then
toggle once per *name*. A singleton is deleted, never toggled. Paths and
the old sets are the input of this procedure. Enumeration of the bounded
integer range is a counted index loop.
-/
namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Finset CostSets
open scoped symmDiff
variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}

private def mark : List (Vertex n r (N+1)) → (Vector Bool n × Vector Bool r) × Trace
  | [] =>
    let a := clear n
    let b := clear r
    ((a.1,b.1), .test :: (a.2 ++ b.2))
  | i :: xs =>
    let z := mark xs
    match i with
    | .inl (x,_) =>
      ((z.1.1.set x.val true,z.1.2),[.test,.step,.read,.test,.write] ++ z.2)
    | .inr (.inl y) =>
      ((z.1.1,z.1.2.set y.val true),[.test,.step,.read,.test,.test,.write] ++ z.2)
    | .inr (.inr _) => (z.1,[.test,.step,.read,.test,.test] ++ z.2)

private theorem mark_spec (p : List (Vertex n r (N+1))) :
    (∀ i : Fin n, (mark p).1.1[i.val] = true ↔ i ∈ UMP.Reserve.names p) ∧
    (∀ i : Fin r, (mark p).1.2[i.val] = true ↔ i ∈ Reverse.spent p) ∧
    (mark p).2.length ≤ 3*(n+r)+3+6*p.length := by
  induction p with
  | nil => simp [mark,clear_spec,UMP.Reserve.names,Reverse.spent]; omega
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ih
    rcases x with ⟨x,e⟩ | y | w
    · refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · by_cases h : x = i
        · subst x; simp [mark,UMP.Reserve.names]
        · have ne : x.val ≠ i.val := fun hh => h (Fin.ext hh)
          simp [mark,ne,a,UMP.Reserve.names,Ne.symm h]
      · simpa [mark,Reverse.spent] using b i
      · simp [mark]; omega
    · refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · simpa [mark,UMP.Reserve.names] using a i
      · by_cases h : y = i
        · subst y; simp [mark,Reverse.spent]
        · have ne : y.val ≠ i.val := fun hh => h (Fin.ext hh)
          simp [mark,ne,b,Reverse.spent,Ne.symm h]
      · simp [mark]; omega
    · refine ⟨fun i => ?_, fun i => ?_, ?_⟩
      · simpa [mark,UMP.Reserve.names] using a i
      · simpa [mark,Reverse.spent] using b i
      · simp [mark]; omega

/-- Scan slots once. Use a sorted occurrence list with its no-duplicate
proof, so conversion of the output to a Finset requires no comparisons. -/
private def combine (u : Finset (Fin n)) (marks : Vector Bool n) (toggle : Bool) :
    Finset (Fin n) × Trace :=
  let a := scatterSet u
  let keep := fun i : Fin n =>
    if toggle then (a.1[i.val] != marks[i.val]) else (a.1[i.val] && !marks[i.val])
  let indices := List.finRange n
  let out : Finset (Fin n) :=
    ⟨↑(indices.filter keep),List.Nodup.filter keep (List.nodup_finRange n)⟩
  (out,a.2 ++ [.test] ++ (indices.map fun _ =>
    [.test,.step,.read,.read,.test,.test,.test,.write,.step]).flatten)

private theorem combine_le (u : Finset (Fin n)) (marks : Vector Bool n) (toggle : Bool) :
    (combine u marks toggle).2.length ≤ 16*n+3 := by
  have := scatterSet_le u
  simp [combine]
  omega

private theorem combine_eq (u v : Finset (Fin n)) (marks : Vector Bool n)
    (ok : ∀ i : Fin n, marks[i.val] = true ↔ i ∈ v) (toggle : Bool) :
    (combine u marks toggle).1 = if toggle then u ∆ v else u \ v := by
  ext i
  have a := scatterSet_bit u i
  have b := ok i
  cases toggle <;> cases e : (scatterSet u).1[i.val] <;> cases f : marks[i.val] <;>
    simp [e,f] at a b <;> simp [combine,e,f,a,b,Finset.mem_symmDiff]

def decode (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Vertex n r (N+1)) F) (x y : Vertex n r (N+1)) :
    (UMP.Selection n × Finset (Fin r)) × ℕ :=
  let a := t.path x
  let b := t.path y
  let p := mark (a ++ b)
  let cs := combine s p.1.1 true
  let ds := combine Z p.1.2 false
  let link : Trace := [.read,.read,.test] ++
    (a.map fun _ => [.test,.read,.write,.step]).flatten
  ((cs.1,ds.1),link.length+p.2.length+cs.2.length+ds.2.length)

theorem decode_eq (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Vertex n r (N+1)) F) (x y : Vertex n r (N+1)) :
    (decode s Z t x y).1 = (project s t x y,Z \ Reverse.spent (t.path x ++ t.path y)) := by
  have h := mark_spec (t.path x ++ t.path y)
  simp only [decode,combine_eq s _ _ h.1,combine_eq Z _ _ h.2.1,project]
  rfl

variable [Field F] [DecidableEq F] {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {t : State (Vertex n r (2*n+r+1)) F} {x y : Vertex n r (2*n+r+1)}

theorem decode_le (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h)
    (hit : (schedule T (2*n+r) (r/2)).1 = .hit t j x y) :
    (decode s Z t x y).2 ≤ 160*(2*n)*r := by
  rw [schedule_normal h good] at hit
  have hs := (Coord.independent h s).mpr h.independent
  obtain ⟨ctx,lx,ly,_⟩ := hit_data hs (Nat.le_add_right (2*n) r) hit
  have cap (i) (l : t.labeled i = true) : (t.path i).length ≤ 6*n+3*r+2 := by
    have nd := ctx.2.2.1.simple i l
    have u := card_le_univ (t.path i).toFinset
    rw [List.toFinset_card_of_nodup nd] at u
    simp only [Vertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at u
    omega
  have hr := ad.1
  have hn : 0 < n := by
    have u := Matrix.rank_le_card_width A
    rw [ad.2] at u
    have : r ≤ 2*n := by simpa [Nat.mul_comm] using u
    omega
  have c := cap x lx
  have d := cap y ly
  have p := (mark_spec (t.path x ++ t.path y)).2.2
  rw [List.length_append] at p
  have a := combine_le s (mark (t.path x ++ t.path y)).1.1 true
  have b := combine_le Z (mark (t.path x ++ t.path y)).1.2 false
  have un := Nat.le_mul_of_pos_right n hr
  have ur := Nat.le_mul_of_pos_left r hn
  simp [decode]
  rw [Nat.mul_assoc 160,Nat.mul_assoc 2]
  omega

end UMP.HI.Carry
