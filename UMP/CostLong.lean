import UMP.CostLongBound
import UMP.CostSetsPackExchange
import UMP.CostSetsHit

/-! # Batched dictionary restoration on the long suffix

Every hit runs the same decoder, mask scan and tiled exchange used to compute the
new table. The first counter records the lane visits and emitted edits.
The second adds decoding, mask, index and packing costs to the numerical counters.
-/
namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Meter.Augmented Finset Real Root.UnitStep.Stack

variable {F : Type} [Field F] [DecidableEq F] {n r q e : ℕ} {s t : UMP.Selection n}
    {Z W : Finset (Fin r)} {T : Stored.Packed F s Z} {A : PairMatrix F r n}
    {B δ : ℝ} (seed : Rect.Seed F q e) (hu : 2 ≤ q)

def tiledDrive : ℕ → (s : UMP.Selection n) → (Z : Finset (Fin r)) →
    Stored.Packed F s Z → Report F r n × ℕ × ℕ
  | 0,s,Z,T => (⟨⟨[],s,Z,T⟩,0,0⟩,0,0)
  | f+1,s,Z,T =>
    let z := Heads.Online.schedule T (2*n+r) (r/2)
    let scan := erasure z.1
    let work := z.2.1 + z.2.2
    match scan.1 with
    | .done _ => (⟨⟨[],s,Z,T⟩,1,scan.2⟩,work,0)
    | .hit t _ x y =>
      let d := decode s Z t x y
      let u := d.1.1
      let W := d.1.2
      let a := Stored.packedExchange seed hu u W T
      let rest := tiledDrive f u W a.1.1
      let out := rest.1
      ({out with path := u :: out.path, calls := out.calls + 1, probes := scan.2 + out.probes},
        work + rest.2.1, d.2 + a.2 + a.1.2.1 + a.1.2.2 + rest.2.2)

theorem tiledDrive_online (f : ℕ) (T : Stored.Packed F s Z) :
    let z := tiledDrive seed hu f s Z T
    (z.1,z.2.1) = onlineDrive f s Z T := by
  induction f generalizing s Z with
  | zero => rfl
  | succ f ih =>
    rw [tiledDrive,onlineDrive]
    dsimp only
    cases (erasure (Heads.Online.schedule T (2*n+r) (r/2)).1).1
    · rfl
    · dsimp only
      rw [decode_eq]
      dsimp only
      rw [Stored.packedExchange_eq seed hu _ _ T, Stored.tiledExchange_eq, ← ih]

theorem tiledDrive_eq (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (rd : Ready A (longLayer r) s) :
    (tiledDrive seed hu (r/2+1) s Z T).1 = drive (r/2+1) s Z T :=
  (congrArg Prod.fst (tiledDrive_online seed hu (r/2+1) T)).trans
    (onlineDrive_spec h good ad.1 rd).1

private theorem packed_bound (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (h : Completed A s Z) (g : Completed A t W)
    (hw : W ⊆ Z) (gain : Gain A s t) (T : Stored.Packed F s Z)
    {decodeWork : ℕ} (hd : decodeWork ≤ 160*(2*n)*r) :
    let a := Stored.packedExchange seed hu t W T
    (↑(decodeWork + a.2 + a.1.2.1 + a.1.2.2) : ℝ) ≤ perPanel n r B δ * roundsAt r (distance s t) := by
  let k := roundsAt r (distance s t)
  have hk : 1 ≤ k := by
    unfold k roundsAt
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have same := Stored.packedExchange_eq seed hu t W T
  have pack := Stored.packedExchange_tight seed hu ad h g T
  have mask : decodeWork + (Stored.packedExchange seed hu t W T).2 ≤ 400*(2*n)*r :=
    (Nat.add_le_add hd pack).trans_eq (by ring)
  have small : 400*(2*n)*r ≤ k * (400*(2*n)*r) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨reads,products⟩ := Stored.tiledExchange_charge seed hu rate pos ad h t W T
  dsimp only at reads products ⊢
  rw [roundsAt_spec h g hw gain] at reads products
  rw [same,Nat.cast_add,Nat.cast_add]
  refine (add_le_add (add_le_add (Nat.cast_le.mpr (mask.trans small))
    (Nat.cast_le.mpr reads)) products).trans_eq ?_
  unfold perPanel k
  push_cast
  ring

private theorem tiledDrive_bill (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (f : ℕ) (h : Completed A s Z) (good : Stored.unpack T = fundamental h) :
    let z := tiledDrive seed hu f s Z T
    (z.2.2 : ℝ) ≤ perPanel n r B δ * panelVolume r s z.1.path := by
  induction f generalizing s Z with
  | zero => simp [tiledDrive,panelVolume]
  | succ f ih =>
    have bound := Nat.le_add_right (2*n) r
    let z := Heads.Online.schedule T (2*n+r) (r/2)
    obtain ⟨eq,_,_⟩ := Heads.Online.schedule_spec h good ad.1 bound (r/2)
    have scan : erasure z.1 = schedule T (2*n+r) (r/2) :=
      (congrArg erasure eq).trans (scheduleLog_spec _ _ _).1
    rw [tiledDrive]
    dsimp only
    rw [scan]
    cases hit : (schedule T (2*n+r) (r/2)).1 with
    | done t => simp [panelVolume]
    | hit t j x y =>
      obtain ⟨sh,g,update⟩ := schedule_hit h good bound hit
      have cost := packed_bound seed hu rate pos ad h g sdiff_subset sh.1 T
        (decode_le ad h good hit)
      have next : Stored.unpack (Stored.packedExchange seed hu _ _ T).1.1 = fundamental g := by
        rw [Stored.packedExchange_eq seed hu _ _ T,Stored.tiledExchange_eq]
        exact update
      dsimp only
      rw [decode_eq]
      dsimp only
      rw [Nat.cast_add,panelVolume,Nat.cast_add (roundsAt _ _),mul_add]
      exact add_le_add cost (ih g next)

theorem tiledDrive_spec (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A (longLayer r) s) :
    let z := tiledDrive seed hu (r/2+1) s Z T
    z.1 = drive (r/2+1) s Z T ∧ z.2.1 ≤ 76*(n*r)*r.sqrt ∧ (z.2.2 : ℝ) ≤ longCost n r B δ := by
  obtain ⟨path,_⟩ := drive_spec (f := r/2+1) h good (by omega)
  have eq := tiledDrive_eq seed hu ad h good rd
  have co := tiledDrive_bill seed hu rate pos ad (r/2+1) h good
  dsimp only at co
  rw [eq] at co
  exact ⟨eq,(congrArg Prod.snd (tiledDrive_online seed hu (r/2+1) T)).trans_le
    (onlineDrive_spec h good ad.1 rd).2,co.trans (mul_le_mul_of_nonneg_left
      (panelVolume_bound ad.1 path rd) (by unfold perPanel; positivity))⟩

end UMP.HI.Carry
