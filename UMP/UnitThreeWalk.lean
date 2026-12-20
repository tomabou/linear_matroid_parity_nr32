import UMP.UnitThreePush
import UMP.UnitTriPrice

/-!
# One pass over central pairs, with the cost of this very pass

Live masks, registry updates and the two indexed commits happen on the
same path as the accepted output. The reference device appears only in
the proof. The numerical costs of its successes are discharged via
the two journals on that path. There is no history replay in the program.
-/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack Root.UnitStep.Stack.ScanCost

variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)}
    (seed : Rect.Seed F q k) (hq : 2 ≤ q)

abbrev Walk (s : Selection n) (Z : Finset (Fin r)) (F : Type) :=
  Run (Old s) (State s Z) (Trail s Z) (Frame s Z F)

/-- The outer loop reads two endpoint IDs. The top cursor address
uses twice the selected label plus the endpoint bit. We include the
two key computations and two head tests in addition to the logical
open, plus the writes of a path on success. -/
def sweepRows (o : Orders s Z) :
    List (Old s × Old s) → Frame s Z F → Registry (Old s) (State s Z) → Walk s Z F × ℕ
  | [], a, w => (⟨a,w,[],0⟩,1)
  | (i,j)::qs, a, w =>
    let b := openOne a.screen (a.ask o) i j w
    let n := 1+2+2*(2+1)+b.2+1+1
    match b.1.out with
    | none =>
      let z := sweepRows o qs a b.1.state
      ({z.1 with visits := b.1.visits + z.1.visits},n+z.2)
    | some p =>
      let g := push seed hq o a i j p
      let z := sweepRows o qs g.1 b.1.state
      ({z.1 with visits := b.1.visits + z.1.visits,pivots := ((i,j),p)::z.1.pivots},
        n+g.2+3+z.2)

def projectWalk (z : Walk s Z F) := Run.mk z.table.view z.state z.pivots z.visits

private theorem cost_more (a : Frame s Z F) (i j : Old s) (p : Trail s Z)
    (ps : List (Hit s Z)) :
    let b := push seed hq (canonical s Z) a i j p
    fees seed hq a.hi a.lo (((i,j),p)::ps) + 4 =
      (stage seed hq (canonical s Z) a i j p).2 + fees seed hq b.1.hi b.1.lo ps := by
  simp only [fees,Buffer.commitFees,List.map_cons,push,stage,canonical,Frame.rescan]
  ring

def scanPrice (o : Orders s Z) :=
  (scale r + 7)*(o.fresh.length + o.old.length) + 6

theorem sweepRows_spec {qs : List (Old s × Old s)} {a : Frame s Z F}
    {w : Registry (Old s) (State s Z)} {t : ℕ}
    (pd : Private qs) (fresh : ScanCost.Fresh qs w.1) (sync : a.sync t)
    (cap : t + (sweep (model F s Z) qs a.view ((model F s Z).snap a.view) w).pivots.length ≤ r) :
    let o := canonical s Z
    let z := sweepRows seed hq o qs a w
    let u := sweep (model F s Z) qs a.view ((model F s Z).snap a.view) w
    projectWalk z.1 = u ∧
    z.2 ≤
      (180+scale r)*u.visits + 74*qs.length+1 +
      fees seed hq a.hi a.lo u.pivots + scanPrice o * u.pivots.length +
      scale r * a.weight o := by
  dsimp only
  induction qs generalizing a w t with
  | nil => simp [sweepRows,sweep,projectWalk,fees,Buffer.commitFees]
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    have ht : t ≤ r := by omega
    obtain ⟨e,le,fr⟩ := openBuffered_spec (track a sync ht) pd fresh
    rw [e] at le fr
    let d := model F s Z
    let b := openPair (d.snap a.view) i j w
    have tail := (List.pairwise_cons.mp pd).2
    rw [sweep] at cap
    rw [sweepRows,sweep]
    dsimp only at cap ⊢
    rw [screen_eq,e]
    cases hit : (openPair ((model F s Z).snap a.view) i j w).out with
    | none =>
      rw [hit] at cap
      obtain ⟨same,bound⟩ := ih (a := a) (w := b.state) tail fr sync cap
      unfold b d at same bound
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      constructor
      · rw [← same]; rfl
      · omega
    | some p =>
      rw [hit] at cap
      simp only [List.length_cons] at cap
      let x := push seed hq (canonical s Z) a i j p
      have lim : t+1 ≤ r := by omega
      obtain ⟨next,pay⟩ := push_cost seed hq a i j p sync lim
      have cap' : t+1+(sweep d qs x.1.view (d.snap x.1.view) b.state).pivots.length ≤ r := by
        unfold x b d
        rw [push_view]
        omega
      obtain ⟨same,bound⟩ := ih (a := x.1) (w := b.state) tail fr next cap'
      let rest := sweep d qs x.1.view (d.snap x.1.view) b.state
      have extra := cost_more seed hq a i j p rest.pivots
      unfold rest x b d at extra
      unfold x b d at same bound
      dsimp only
      rw [← push_view seed hq a i j p]
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      constructor
      · rw [← same]; rfl
      · unfold scanPrice at bound ⊢
        omega

end UMP.Dictionary.Three.Batch.Indexed
