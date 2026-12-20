import UMP.HIMergeSolver
import UMP.HIOnlineRun

/-! # Sparse numerical callbacks in the long suffix

The final negative search and all successful searches use the same online
scheduler. The supplementary count covers the opposite-lane visits and
the emitted scalar edits. Pair tests remain in the original report.
-/

namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Meter.Augmented

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {A : PairMatrix F r n}

def onlineDrive : ℕ → (s : UMP.Selection n) → (Z : Finset (Fin r)) →
    Stored.Packed F s Z → Report F r n × ℕ
  | 0,s,Z,T => (⟨⟨[],s,Z,T⟩,0,0⟩,0)
  | f+1,s,Z,T =>
    let z := Heads.Online.schedule T (2*n+r) (r/2)
    let scan := erasure z.1
    let work := z.2.1 + z.2.2
    match scan.1 with
    | .done _ => (⟨⟨[],s,Z,T⟩,1,scan.2⟩,work)
    | .hit t _ x y =>
      let u := project s t x y
      let W := Z \ spent (t.path x ++ t.path y)
      let rest := onlineDrive f u W (Stored.exchange u W T)
      let out := rest.1
      ({out with path := u :: out.path, calls := out.calls + 1, probes := scan.2 + out.probes},
        work + rest.2)

theorem onlineDrive_calls (f : ℕ) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (hr : 0 < r) :
    let z := onlineDrive f s Z T
    z.1 = drive f s Z T ∧ z.2 ≤ 38*(n*r)*(drive f s Z T).calls := by
  induction f generalizing s Z with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ f ih =>
    have bound := Nat.le_add_right (2*n) r
    let z := Heads.Online.schedule T (2*n+r) (r/2)
    obtain ⟨eq,visits,edits⟩ := Heads.Online.schedule_spec h good hr bound (r/2)
    have scan : erasure z.1 = schedule T (2*n+r) (r/2) :=
      (congrArg erasure eq).trans (scheduleLog_spec _ _ _).1
    have work : z.2.1 + z.2.2 ≤ 38*(n*r) :=
      (Nat.add_le_add visits edits).trans_eq (by rw [← Nat.add_mul])
    rw [onlineDrive,drive]
    dsimp only
    rw [scan]
    cases hit : (schedule T (2*n+r) (r/2)).1 with
    | done t => exact ⟨rfl,by simpa only [Nat.mul_one] using work⟩
    | hit t j x y =>
      obtain ⟨_,g,update⟩ := schedule_hit h good bound hit
      obtain ⟨same,bill⟩ := ih g update
      dsimp only
      rw [same,Nat.mul_succ,Nat.add_comm (_ * _) (38*(n*r))]
      exact ⟨rfl,Nat.add_le_add work bill⟩

theorem onlineDrive_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (hr : 0 < r) (rd : Ready A (longLayer r) s) :
    let z := onlineDrive (r/2+1) s Z T
    z.1 = drive (r/2+1) s Z T ∧ z.2 ≤ 76*(n*r)*r.sqrt := by
  obtain ⟨same,bill⟩ := onlineDrive_calls (r/2+1) h good hr
  obtain ⟨path,_,_,calls,_⟩ := drive_spec (f := r/2+1) h good (by omega)
  have len := (path.long_count rd (longLayer_large r)).2
  have cap : (drive (r/2+1) s Z T).calls ≤ 2*r.sqrt := by
    have := Nat.sqrt_pos.mpr hr
    rw [calls]
    omega
  exact ⟨same,bill.trans ((Nat.mul_le_mul_left _ cap).trans_eq (by ring))⟩

end UMP.HI.Carry
