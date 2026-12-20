import UMP.UnitThreeWalk
import UMP.UnitThreeSlots

/-!
# The indexed length-three sweep

All accepted pivots, the resulting numerical table (viewed through the
final buffers), the registries and the visit count agree with Dense.pass.
No sorted reference order, delayed unbuffered matrix or list of preceding
commits is an argument of the algorithm.
-/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack Finset HI.Carry

variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    (seed : Rect.Seed F q k) (hq : 2 ≤ q) (s : Selection n) (Z : Finset (Fin r))

/-- The packed result retains both terminal buffers. -/
def execute (m : Bank s Z F) : Walk s Z F × ℕ :=
  let layout := orders s Z
  let a := Frame.reset m layout.1
  let w := initClasses layout.1
  let z := sweepRows seed hq layout.1 layout.1.requests a.1 w.1
  (z.1,layout.2+a.2+w.2+z.2)

/-- Only the mathematical interface exposes the terminal table as a
function. No scalar of it is read during the application of hits. -/
def pass (m : Bank s Z F) :=
  let z := execute seed hq s Z m
  ((cursors F s Z).project (stages F s Z) (projectWalk z.1),z.2)

def setupBound (o : Orders s Z) :=
  200*(n+r+1) +
  (2+3*r+5*o.single.length+(2+3*(2*n))+(2+3*n)+2*(2+3*n)+2*(2+3*r) +
      (scale r * (o.old.length*o.fresh.length + o.fresh.length*o.single.length) +
       (scale r+7)*(o.fresh.length+o.old.length)+2)) +
  (2+3*(2*n)+6*o.old.length+(2+3*n+6*o.fresh.length)+(2+3*r+6*o.single.length))

def remaining (o : Orders s Z) (vis hits : ℕ) :=
  setupBound s Z o + (180+scale r)*vis + 74*o.requests.length+1 + scanPrice o * hits

theorem pass_spec (m : Bank s Z F) :
    let z := pass seed hq s Z m
    let v := Dense.pass s Z m
    z.1 = v ∧ z.2 ≤ remaining s Z (canonical s Z) v.visits v.pivots.length +
      fees seed hq (Buffer.start m.1) (Buffer.start m.2.1) v.pivots := by
  let o := canonical s Z
  let x := Frame.reset m o
  let w := initClasses o
  let u := sweep (model F s Z) o.requests x.1.view ((model F s Z).snap x.1.view)
    (id,(model F s Z).init)
  have ref : (cursors F s Z).project (stages F s Z) u = Dense.pass s Z m := by
    unfold u x
    rw [show (Frame.reset m o).1.view = beginView m from reset_eq m]
    exact project m
  have ps : u.pivots = (Dense.pass s Z m).pivots := congrArg Run.pivots ref
  have vis : u.visits = (Dense.pass s Z m).visits := congrArg Run.visits ref
  have cap : 0+u.pivots.length ≤ r := by
    rw [ps]
    have := (lengths m).1
    have h : Z.card ≤ r := by simpa using card_le_univ Z
    omega
  obtain ⟨sync,init⟩ := reset_bound m o
  obtain ⟨same,le⟩ := sweepRows_spec seed hq (a := x.1) (w := (id,(model F s Z).init))
    (centers_private s) (fun _ _ _ => Iff.rfl) sync cap
  obtain ⟨ord,vol⟩ := orders_spec s Z
  change (orders s Z).1 = o at ord
  have wi : w.1 = (id,(model F s Z).init) := by unfold w; rw [initClasses_spec]; rfl
  have wc : w.2 = 2+3*(2*n)+6*o.old.length+(2+3*n+6*o.fresh.length)+(2+3*r+6*o.single.length) :=
    congrArg Prod.snd (initClasses_spec o)
  simp only [pass,execute,ord]
  change (cursors F s Z).project (stages F s Z)
      (projectWalk (sweepRows seed hq o o.requests x.1 w.1).1) = _ ∧
    (orders s Z).2 + x.2 + w.2 + (sweepRows seed hq o o.requests x.1 w.1).2 ≤ _
  rw [wi,wc]
  constructor
  · exact (congrArg ((cursors F s Z).project (stages F s Z)) same).trans ref
  · change (sweepRows seed hq o o.requests x.1 (id,(model F s Z).init)).2 ≤
      (180+scale r)*u.visits + 74*o.requests.length+1 +
      fees seed hq (Buffer.start m.1) (Buffer.start m.2.1) u.pivots +
      scanPrice o*u.pivots.length + scale r*x.1.weight o at le
    rw [vis,ps] at le
    unfold remaining setupBound
    rw [show canonical s Z = o from rfl]
    unfold x at le ⊢
    omega

theorem pass_eq (m : Bank s Z F) : (pass seed hq s Z m).1 = Dense.pass s Z m :=
  (pass_spec seed hq s Z m).1

end UMP.Dictionary.Three.Batch.Indexed
