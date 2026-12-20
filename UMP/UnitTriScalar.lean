import UMP.CostLongIndex
import UMP.RootSweepPrice

/-! # Gathering the two factors at a rank-two pivot

The two input columns, two input rows, and both computed coefficients
are materialized once. Access uses a physical index table supplied by
the caller. No source access is retained by the resulting factors.
UnitTriFactor checks the exact costs of the scalar expressions against
the interpreter. Keeping this data path independent of the interpreter
allows the complete phase to be a closed subroutine.
-/

namespace UMP.Root.UnitStep.Stack.Buffer
namespace Gather
variable {I R J F : Type} [Field F] [DecidableEq F]

abbrev Pair (F : Type) := F × F

/-- Each coordinate projection costs three, each paired product adds
three, and the final paired subtraction adds three. -/
def closedDet (p : Pair F × Pair F) : F × ℕ :=
  (p.1.1*p.2.2 - p.2.1*p.1.2, 2*(2*3+3)+3)

/-- The guard costs five plus the branch. The zero branch constructs
a pair of zeros. Each other branch component includes the two argument
projections, pairing, determinant binding, divisor and division. -/
def closedRatios (p : (Pair F × Pair F) × (F × Pair F)) : Pair F × ℕ :=
  let d := p.2.1
  if d = 0 then ((0,0),5+3+1)
  else
    let u := closedDet (p.2.2,p.1.2)
    let v := closedDet (p.1.1,p.2.2)
    let overhead := 2*3+1+1+3+1+1+1
    ((u.1/d,v.1/d),5+((u.2+overhead)+(v.2+overhead)+1)+1)

omit [DecidableEq F] in
theorem closedDet_spec (x y : Pair F) :
    closedDet (x,y) = (x.1*y.2 - y.1*x.2,21) := rfl

theorem closedRatios_spec (x y z : Pair F) (d : F) :
    let u := closedRatios ((x,y),d,z)
    u.1 = ((z.1*y.2-y.1*z.2)/d,(x.1*z.2-z.1*x.2)/d) ∧ u.2 ≤ 96 := by
  by_cases h : d = 0 <;> simp [closedRatios,closedDet,h]

/-- One factor access uses the tag, ID and endpoint arithmetic, the
inverse position lookup and two guarded reads. The numerical loop pays
a head test, two references, the two scalar accesses, multiply, add,
and the next link. A base access uses both inverse positions. -/
private def scalarAccess := 1+1+2+1+2+2
private def dot (v : J) (x : R) : List (Atom R J F) → F × ℕ
  | [] => (0,2)
  | a :: q =>
    let z := dot v x q
    (a.1 x * a.2 v + z.1,1+2+2*scalarAccess+1+1+1+z.2)

def probe (s : Buffer R J F) (v : J) (x : R) :=
  let z := dot v x s.tail
  (s.base v x - z.1,2*scalarAccess+z.2+1)

omit [DecidableEq F] in
theorem probe_spec (s : Buffer R J F) (v : J) (x : R) :
    probe s v x = (s.read v x,21+24*s.tail.length) := by
  have aux (q : List (Atom R J F)) : dot v x q = (correction q v x,2+24*q.length) := by
    induction q with
    | nil => simp [dot,correction]
    | cons a q ih =>
      simp [dot,ih,correction,scalarAccess]
      omega
  simp [probe,read,aux,scalarAccess]
  omega

/-- Gather an array of pairs. The event sum is the work of the same
cell evaluations. The per-slot overhead covers the loop, the input link,
the pair of output scalars, and the copy to the indexed array. -/
private def snapshot (xs : List I) (ix : I → ℕ) (f : I → Pair F × ℕ) :
    (I → Pair F) × ℕ :=
  let a := xs.map f
  let t := (a.map Prod.fst).toArray
  (fun x => t[ix x]?.getD (0,0),2 + (a.map fun y => y.2+12).sum)

omit [DecidableEq F] in
private theorem snapshot_eq [DecidableEq I] (xs : List I) (hx : ∀ x, x ∈ xs)
    (f : I → Pair F × ℕ) :
    (snapshot xs (fun i => xs.idxOf i) f).1 = (fun x => (f x).1) := by
  funext x
  simp [snapshot,List.getElem?_idxOf (hx x)]

omit [DecidableEq F] in
private theorem snapshot_le (xs : List I) (ix : I → ℕ) (f : I → Pair F × ℕ)
    {K : ℕ} (cap : ∀ x, (f x).2 ≤ K) :
    (snapshot xs ix f).2 ≤ 2 + xs.length*(K+12) := by
  induction xs with
  | nil => simp [snapshot]
  | cons x xs ih =>
    simp only [snapshot,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    have := cap x
    omega

private def pairRead (s : Buffer R J F) (v w : J) (x y : R) : Pair F × ℕ :=
  let a := probe s v x
  let b := probe s w y
  ((a.1,b.1),a.2+b.2+1)

private def normalized (u v : Pair F) (d : F) (c : R → Pair F) (x : R) :=
  let a := closedRatios ((u,v),d,c x)
  (a.1,scalarAccess + 3 + a.2)

variable (xs : List R) (ys : List J)

def packedTicket (ix : R → ℕ) (iy : J → ℕ) (s : Buffer R J F) (i j : J) (e f : R) :
    Ticket R J F × ℕ :=
  let c := snapshot xs ix fun x => pairRead s i j x x
  let u := c.1 e
  let v := c.1 f
  let d := closedDet (u,v)
  let a := snapshot xs ix (normalized u v d.1 c.1)
  let b := snapshot ys iy fun z => pairRead s z z e f
  let p : Atom R J F := (fun x => (a.1 x).1,fun y => (b.1 y).1)
  let q : Atom R J F := (fun x => (a.1 x).2,fun y => (b.1 y).2)
  (⟨s.base,p :: q :: s.tail⟩,c.2+2*scalarAccess+d.2+a.2+b.2+10)

theorem packedTicket_le (ix : R → ℕ) (iy : J → ℕ) (s : Buffer R J F) (i j : J) (e f : R) :
    (packedTicket xs ys ix iy s i j e f).2 ≤
       300*(xs.length+ys.length+1)*(s.tail.length+1) := by
  have bound (v w : J) (x y : R) : (pairRead s v w x y).2 ≤ 43+48*s.tail.length := by
    simp only [pairRead,probe_spec]
    omega
  let c := snapshot xs ix fun x => pairRead s i j x x
  let u := c.1 e
  let v := c.1 f
  let d := closedDet (u,v)
  have h₁ := snapshot_le xs ix _ (fun x => bound i j x x)
  have h₂ := snapshot_le ys iy _ (fun z => bound z z e f)
  have h₃ := snapshot_le xs ix (normalized u v d.1 c.1)
    (K := 108) (fun x => by
      have := (closedRatios_spec u v (c.1 x) d.1).2
      simp only [normalized,scalarAccess]
      omega)
  have hz : d.2 = 21 := congrArg Prod.snd (closedDet_spec u v)
  change c.2+2*scalarAccess+d.2+_+_+10 ≤ _
  rw [hz]
  unfold scalarAccess
  dsimp only [c] at h₃ ⊢
  nlinarith only [h₁,h₂,h₃,Nat.zero_le (xs.length*s.tail.length),
    Nat.zero_le (ys.length*s.tail.length),Nat.zero_le s.tail.length,
    Nat.zero_le xs.length,Nat.zero_le ys.length]

variable [DecidableEq R] [DecidableEq J]
theorem packedTicket_eq (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (s : Buffer R J F) (i j : J) (e f : R) :
    (packedTicket xs ys (fun i => xs.idxOf i) (fun j => ys.idxOf j) s i j e f).1 =
      ticket xs ys s i j e f := by
  simp only [packedTicket,snapshot_eq xs hx,snapshot_eq ys hy,normalized,pairRead,
    probe_spec,closedDet_spec,(closedRatios_spec _ _ _ _).1,ticket,gather,cache_eq,minor2]

end Gather
end UMP.Root.UnitStep.Stack.Buffer
