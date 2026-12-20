import UMP.UnitThreeBase

/-! # Variable-cost masked reads, including zero-length scans -/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack Root.Cursor Finset UMP.Cost.ChainPanel

variable {F : Type} [Field F] [DecidableEq F] {n r t : ℕ} {s : Selection n} {Z : Finset (Fin r)}

/-- Analysis only. The actual probes have the costs of the scalar loops. -/
def scale (r : ℕ) := 300*(r.sqrt+1)

omit [DecidableEq F] [Field F] in
theorem delay {R J : Type} {b : Buffer R J F} (sync : b.Sync t) (ht : t ≤ r) :
    48+48*b.tail.length ≤ scale r := by
  obtain ⟨le,eq⟩ := inventory t
  have bound : (UMP.Cost.ChainPanel.after t).flushed ≤ 2*(r.sqrt+1) := by
    by_contra! no
    have sq := Nat.lt_succ_sqrt' r
    have sq2 := Nat.mul_le_mul no.le no.le
    nlinarith
  unfold scale
  rw [sync.2]
  omega

theorem track (a : Frame s Z F) (sync : a.sync t) (ht : t ≤ r) :
    ScanCost.Tracks (scale r) (a.ask (canonical s Z)) ((model F s Z).snap a.view) :=
  ask_spec a (delay sync.1 ht) (delay sync.2 ht)

theorem rescan_bound (a : Frame s Z F) (sync : a.sync t) (ht : t ≤ r) (o : Orders s Z) :
    let b := a.rescan o
    b.2 + scale r * b.1.weight o ≤ scale r * a.weight o +
      (scale r + 7)*(o.fresh.length + o.old.length) + 2 := by
  have thin := delay sync.2 ht
  have tall := delay sync.1 ht
  let keep (i : New s) :=
    (load (fun i : New s => i.val)
      (renew (fun i : New s => i.val) a.lo a.src a.mid o.fresh).1 i).head?.isSome
  have lo := renew_cost (fun i : New s => i.val) Subtype.val_injective a.lo a.src a.mid o.fresh
    (c := scale r) (by omega)
  have hi := renew_cost (key s) (key_inj s) a.hi keep a.top o.old
    (c := scale r) (by omega)
  dsimp only [Frame.rescan,Frame.weight,keep] at lo hi ⊢
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
  omega

theorem reset_bound (m : Bank s Z F) (o : Orders s Z) :
    let z := Frame.reset m o
    z.1.sync 0 ∧ z.2 + scale r * z.1.weight o ≤
      2+3*r+5*o.single.length+(2+3*(2*n))+(2+3*n)+2*(2+3*n)+2*(2+3*r) +
      (scale r * (o.old.length*o.fresh.length + o.fresh.length*o.single.length) +
       (scale r+7)*(o.fresh.length+o.old.length)+2) := by
  let a : Frame s Z F := ⟨Buffer.start m.1,Buffer.start m.2.1,(sourceBits m.2.2 o.single).1,
    Vector.replicate (2*n) o.fresh,Vector.replicate n o.single,
    (Vector.replicate n 0,Vector.replicate n 0),(Vector.replicate r 0,Vector.replicate r 0)⟩
  have sync : a.sync 0 := ⟨Buffer.start_sync _,Buffer.start_sync _⟩
  have fee := rescan_bound a sync (Nat.zero_le r) o
  have init : a.weight o = o.old.length * o.fresh.length + o.fresh.length * o.single.length := by
    simp only [Frame.weight,a,potential_init]
  rw [init] at fee
  refine ⟨sync,?_⟩
  dsimp only [Frame.reset]
  rw [(sourceBits_spec _ _).2,Nat.add_assoc _ (Frame.rescan _ _).2]
  exact Nat.add_le_add_left fee _

end UMP.Dictionary.Three.Batch.Indexed
