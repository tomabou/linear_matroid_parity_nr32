import UMP.UnitTriPairs

/-! # A complete scalar-language factor extraction

The input holds the two panel dimensions, the base and pending arrays,
and four physical slots. The output is two arrays of scalar pairs.
The result and the bound refer to the same run, with any ambient input.
-/
namespace UMP.Root.UnitStep.Stack.Buffer.Physical
open UnitCost
variable {F : Type} [Field F] [DecidableEq F] {r n a c : ℕ}

abbrev Pivot (F : Type) := (ℕ × ℕ) × Data F × (ℕ × ℕ) × (ℕ × ℕ)

def pull : Code F (Pivot F) (Vec F × Vec F) :=
  let d : Code F (Pivot F) (Data F) := .pipe .snd .fst
  let p : Code F (Pivot F) ((ℕ × ℕ) × (ℕ × ℕ)) := .pipe .snd .snd
  let cols := Code.pipe (.both (.pipe .fst .fst) (.both d (.pipe p .fst))) (collect true)
  let rs := Code.pipe (.both (.pipe .fst .snd) (.both d (.pipe p .snd))) (collect false)
  .both (.pipe (.both cols (.pipe p .snd)) factor) rs

variable (A : PairMatrix F r n)

theorem pull_spec (s : Buffer (Fin a) (Fin c) F) (i j : Fin c) (e f : Fin a) :
    let z := pull.run A ((a,c),encode s,(i.val,j.val),(e.val,f.val))
    let p := Buffer.gather (List.finRange a) (List.finRange c) s.read i j e f
    z.1 = (Array.ofFn fun x => (p.1.1 x,p.2.1 x), Array.ofFn fun v => (p.1.2 v,p.2.2 v)) ∧
      z.2 ≤ 250*(a+c+1)*(s.tail.length+1) := by
  have h := factor_spec A (fun x => (s.read i x,s.read j x)) e f
  simp only [pull,Code.run,columns,rows,h.1]
  refine ⟨?_,?_⟩
  · simp only [Buffer.gather,cache_eq,minor2,delta]
  · nlinarith only [h.2,Nat.zero_le a,Nat.zero_le c,Nat.zero_le s.tail.length,
      Nat.zero_le (a*s.tail.length),Nat.zero_le (c*s.tail.length)]

section Reindex
variable {R J : Type} (xs : List R) (ys : List J) (s : Buffer R J F)

/-- The view of a panel in its physical row and column order. It only
appears in the representation relation for the arrays. -/
def slots : Buffer (Fin xs.length) (Fin ys.length) F :=
  ⟨fun v x => s.base (ys.get v) (xs.get x),
    s.tail.map (fun p => (fun x => p.1 (xs.get x),fun v => p.2 (ys.get v))),s.full⟩

omit [DecidableEq F] in
theorem slots_read (x : Fin xs.length) (v : Fin ys.length) :
    (slots xs ys s).read v x = s.read (ys.get v) (xs.get x) := by
  simp [read,slots,correction,Function.comp_def]

/-- The closed program and the scalar recurrence implement the same
probe. The interpreter also pays for the projections, bindings, and
constructors of this particular array representation. -/
theorem lookup_probe (x : Fin xs.length) (v : Fin ys.length) :
    let u := lookup.run A (encode (slots xs ys s),x.val,v.val)
    let t := Gather.probe s (ys.get v) (xs.get x)
    u.1 = t.1 ∧ u.2 ≤ 4*t.2 := by
  have len : (slots xs ys s).tail.length = s.tail.length := List.length_map _
  simp only [lookup_spec,slots_read,Gather.probe_spec,len,true_and]
  omega

variable [DecidableEq R] [DecidableEq J]

/-- In any order, including orders with repeated IDs, the two arrays
agree with the exact factors used by a buffered commit at those slots. -/
theorem pull_slots (i j : Fin ys.length) (e f : Fin xs.length) :
    let z := pull.run A ((xs.length,ys.length),encode (slots xs ys s),
      (i.val,j.val),(e.val,f.val))
    let p := Buffer.gather xs ys s.read (ys.get i) (ys.get j) (xs.get e) (xs.get f)
    z.1 = (Array.ofFn fun x => (p.1.1 (xs.get x),p.2.1 (xs.get x)),
           Array.ofFn fun v => (p.1.2 (ys.get v),p.2.2 (ys.get v))) ∧
      z.2 ≤ 250*(xs.length+ys.length+1)*(s.tail.length+1) := by
  have h := pull_spec A (slots xs ys s) i j e f
  have len : (slots xs ys s).tail.length = s.tail.length := List.length_map _
  simp only [Buffer.gather,cache_eq,minor2,slots_read,len] at h ⊢
  exact h

/-- Interpret two arrays at the caller's physical indices. -/
def decode (ix : R → ℕ) (iy : J → ℕ) (z : Vec F × Vec F) : Ticket R J F :=
  let l := fun x => z.1[ix x]?.getD (0,0)
  let u := fun y => z.2[iy y]?.getD (0,0)
  ⟨s.base,(fun x => (l x).1,fun y => (u y).1) ::
    (fun x => (l x).2,fun y => (u y).2) :: s.tail⟩

omit [DecidableEq F] [DecidableEq R] [DecidableEq J] in
private theorem readback {I : Type} [DecidableEq I] (is : List I) (hi : ∀ x, x ∈ is)
    (p : I → Gather.Pair F) :
    (fun x => ((Array.ofFn fun i => p (is.get i))[is.idxOf x]?).getD (0,0)) = p := by
  funext x
  have lt := List.idxOf_lt_length_of_mem (hi x)
  simp [lt,List.getElem_idxOf]

/-- The output includes exactly the two materialized factors in
packedTicket. The bound holds for the execution on the given slots. -/
theorem pull_ticket (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys)
    (i j : Fin ys.length) (e f : Fin xs.length) :
    let ix := fun x => xs.idxOf x
    let iy := fun v => ys.idxOf v
    let z := pull.run A ((xs.length,ys.length),encode (slots xs ys s),
      (i.val,j.val),(e.val,f.val))
    decode s ix iy z.1 =
      (Gather.packedTicket xs ys ix iy s (ys.get i) (ys.get j) (xs.get e) (xs.get f)).1 ∧
      z.2 ≤ 250*(xs.length+ys.length+1)*(s.tail.length+1) := by
  obtain ⟨eq,le⟩ := pull_slots A xs ys s i j e f
  refine ⟨?_,le⟩
  rw [eq,Gather.packedTicket_eq xs ys hx hy]
  let p := Buffer.gather xs ys s.read (ys.get i) (ys.get j) (xs.get e) (xs.get f)
  have l := readback xs hx (fun x => (p.1.1 x,p.2.1 x))
  have u := readback ys hy (fun v => (p.1.2 v,p.2.2 v))
  simp only [decode,ticket]
  congr 1
  exact congrArg₂ (fun (a : R → Gather.Pair F) (b : J → Gather.Pair F) =>
    (fun x => (a x).1,fun v => (b v).1) ::
      (fun x => (a x).2,fun v => (b v).2) :: s.tail) l u

end Reindex
end UMP.Root.UnitStep.Stack.Buffer.Physical
