import UMP.UnitThreeBudget
import UMP.UnitTriCommit

/-! # A successful path updates two indexed panels and two source slots -/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack Root.Cursor Finset

variable {F : Type} [Field F] [DecidableEq F] {n r t q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)}
    (seed : Rect.Seed F q k) (hq : 2 ≤ q)

def stage (o : Orders s Z) (a : Frame s Z F) (i j : Old s) (p : Trail s Z) :
    Frame s Z F × ℕ :=
  let b := Buffer.indexedCommit seed hq o.fresh o.old (fun x : New s => x.val) (key s)
    a.hi i j p.1.1 p.1.2
  let c := Buffer.indexedCommit seed hq o.single o.fresh
    (fun x : ↥Z => x.val) (fun x : New s => x.val)
    a.lo p.1.1 p.1.2 p.2.1.1 p.2.1.2
  let e := a.live.set p.2.1.1.val.val false
  let live := e.set p.2.1.2.val.val false
  ({a with hi := b.1, lo := c.1, live := live},b.2+c.2+2+2)

def push (o : Orders s Z) (a : Frame s Z F) (i j : Old s) (p : Trail s Z) :
    Frame s Z F × ℕ :=
  let b := stage seed hq o a i j p
  let z := b.1.rescan o
  (z.1,b.2+z.2)

theorem stage_panels (a : Frame s Z F) (i j : Old s) (p : Trail s Z) :
    let b := (stage seed hq (canonical s Z) a i j p).1
    b.hi = Buffer.commit (unused s) (Dense.pairs s) a.hi i j p.1.1 p.1.2 ∧
    b.lo = Buffer.commit (roots Z) (unused s) a.lo p.1.1 p.1.2 p.2.1.1 p.2.1.2 := by
  have all : ∀ i, i ∈ unused s := by intro; simp [unused]
  exact ⟨Buffer.indexedCommit_eq seed hq _ _ (fun x : New s => x.val) _ all
    (pairs_spec s).2.1 Subtype.val_injective (key_inj s) _ _ _ _ _,
    Buffer.indexedCommit_eq seed hq (roots Z) (unused s) (fun x : ↥Z => x.val) (fun x : New s => x.val)
      (by intro; simp [roots]) all Subtype.val_injective Subtype.val_injective _ _ _ _ _⟩

theorem stage_view (a : Frame s Z F) (i j : Old s) (p : Trail s Z) :
    let b := (stage seed hq (canonical s Z) a i j p).1
    b.view.1 = (stages F s Z).put a.view.1 i j p := by
  obtain ⟨hi,lo⟩ := stage_panels seed hq a i j p
  refine Prod.ext hi (Prod.ext lo ?_)
  funext v
  change (((a.live.set p.2.1.1.val.val false).set p.2.1.2.val.val false)[v.val.val]) =
    Root.UnitStep.erase a.src p.2.1.1 p.2.1.2 v
  by_cases h : v = p.2.1.2
  · subst v; simp [Root.UnitStep.erase]
  have ne : v.val.val ≠ p.2.1.2.val.val := fun eq => h (Subtype.ext (Fin.ext eq))
  by_cases e : v = p.2.1.1
  · simp [Vector.getElem_set,Root.UnitStep.erase,e] at *
  have ne' : v.val.val ≠ p.2.1.1.val.val := fun eq => e (Subtype.ext (Fin.ext eq))
  simp [Root.UnitStep.erase,Frame.src,Ne.symm ne,Ne.symm ne',h,e]

theorem push_view (a : Frame s Z F) (i j : Old s) (p : Trail s Z) :
    (push seed hq (canonical s Z) a i j p).1.view =
      (model F s Z).commit a.view i j p := by
  unfold push
  dsimp only
  rw [rescan_eq,stage_view]
  rfl

theorem push_cost (a : Frame s Z F) (i j : Old s) (p : Trail s Z)
    (sync : a.sync t) (lt : t+1 ≤ r) :
    let o := canonical s Z
    let v := push seed hq o a i j p
    v.1.sync (t+1) ∧
    v.2 + scale r * v.1.weight o ≤
      (stage seed hq o a i j p).2 + scale r * a.weight o +
      ((scale r + 7)*(o.fresh.length + o.old.length)+2) := by
  intro o v
  let b := (stage seed hq o a i j p).1
  obtain ⟨hi,lo⟩ := stage_panels seed hq a i j p
  have ok : b.sync (t+1) := by
    unfold Frame.sync b o
    rw [hi,lo]
    exact ⟨sync.1.next _ _ _ _ _ _,sync.2.next _ _ _ _ _ _⟩
  have pay := rescan_bound b ok lt o
  refine ⟨ok,?_⟩
  change (stage seed hq o a i j p).2 + (b.rescan o).2 +
    scale r * (b.rescan o).1.weight o ≤ _
  have eq : b.weight o = a.weight o := rfl
  dsimp only at pay
  rw [eq] at pay
  omega

end UMP.Dictionary.Three.Batch.Indexed
