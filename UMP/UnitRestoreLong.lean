import UMP.UnitRestoreBound
import UMP.CostLong

/-! # A suffix run with scalar restoration after each successful hit

The first counter retains the charge for the recorded sparse search
visits and edits. The second counter accounts for decoding and the
entire scalar dictionary update. In particular, neither the tiles nor
the pivot-factor arrays are recomputed to obtain the output.
-/
namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Meter.Augmented Finset Real Root.UnitStep.Stack

variable {F : Type} [Field F] [DecidableEq F] {n r q e : ℕ} {s t : UMP.Selection n}
    {Z W : Finset (Fin r)} {T : Stored.Packed F s Z} {A : PairMatrix F r n}
    {B δ : ℝ} (seed : Rect.Seed F q e) (hu : 2 ≤ q)

def scalarDrive : ℕ → (s : UMP.Selection n) → (Z : Finset (Fin r)) →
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
      let a := UnitRestore.exchange seed hu u W T
      let rest := scalarDrive f u W a.1
      let out := rest.1
      ({out with path := u :: out.path, calls := out.calls + 1, probes := scan.2 + out.probes},
        work + rest.2.1, d.2 + a.2 + rest.2.2)

theorem scalarDrive_online (f : ℕ) (T : Stored.Packed F s Z) :
    let z := scalarDrive seed hu f s Z T
    (z.1,z.2.1) = onlineDrive f s Z T := by
  induction f generalizing s Z with
  | zero => rfl
  | succ f ih =>
    rw [scalarDrive,onlineDrive]
    dsimp only
    cases (erasure (Heads.Online.schedule T (2*n+r) (r/2)).1).1
    · rfl
    · dsimp only
      rw [decode_eq]
      dsimp only
      rw [UnitRestore.exchange_eq seed hu _ _ T,Stored.packedExchange_eq seed hu _ _ T, Stored.tiledExchange_eq, ← ih]

theorem scalarDrive_eq (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (rd : Ready A (longLayer r) s) :
    (scalarDrive seed hu (r/2+1) s Z T).1 = drive (r/2+1) s Z T :=
  (congrArg Prod.fst (scalarDrive_online seed hu (r/2+1) T)).trans
    (onlineDrive_spec h good ad.1 rd).1

private theorem scalar_bound (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (h : Completed A s Z) (g : Completed A t W)
    (hw : W ⊆ Z) (gain : Gain A s t) (T : Stored.Packed F s Z)
    {decodeWork : ℕ} (hd : decodeWork ≤ 160*(2*n)*r) :
    let a := UnitRestore.exchange seed hu t W T
    (↑(decodeWork + a.2) : ℝ) ≤ 13 * perPanel n r B δ * roundsAt r (distance s t) := by
  have hk : 1 ≤ roundsAt r (distance s t) := by
    unfold roundsAt
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h0 : (decodeWork:ℝ) ≤ perPanel n r B δ := by
    apply (Nat.cast_le.mpr hd).trans
    unfold perPanel
    push_cast
    gcongr
    exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  have h1 := h0.trans (le_mul_of_one_le_right (by unfold perPanel; positivity)
    (show (1:ℝ) ≤ roundsAt r (distance s t) by exact_mod_cast hk))
  have he := UnitRestore.exchange_step_le seed hu T rate pos ad h g hw gain
  dsimp only
  rw [Nat.cast_add]
  linarith only [he,h1]

theorem scalarDrive_bill (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (f : ℕ) (h : Completed A s Z) (good : Stored.unpack T = fundamental h) :
    let z := scalarDrive seed hu f s Z T
    (z.2.2 : ℝ) ≤ 13*perPanel n r B δ * panelVolume r s z.1.path := by
  induction f generalizing s Z with
  | zero => simp [scalarDrive,panelVolume]
  | succ f ih =>
    have bound := Nat.le_add_right (2*n) r
    let z := Heads.Online.schedule T (2*n+r) (r/2)
    obtain ⟨eq,_,_⟩ := Heads.Online.schedule_spec h good ad.1 bound (r/2)
    have scan : erasure z.1 = schedule T (2*n+r) (r/2) :=
      (congrArg erasure eq).trans (scheduleLog_spec _ _ _).1
    rw [scalarDrive]
    dsimp only
    rw [scan]
    cases hit : (schedule T (2*n+r) (r/2)).1 with
    | done t => simp [panelVolume]
    | hit t j x y =>
      obtain ⟨sh,g,update⟩ := schedule_hit h good bound hit
      have cost := scalar_bound seed hu rate pos ad h g sdiff_subset sh.1 T
        (decode_le ad h good hit)
      have next : Stored.unpack (UnitRestore.exchange seed hu _ _ T).1 = fundamental g := by
        rw [UnitRestore.exchange_eq seed hu _ _ T,Stored.packedExchange_eq seed hu _ _ T,Stored.tiledExchange_eq]
        exact update
      dsimp only
      rw [decode_eq]
      dsimp only
      rw [Nat.cast_add,panelVolume,Nat.cast_add (roundsAt _ _),mul_add]
      exact add_le_add cost (ih g next)

theorem scalarDrive_spec (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A (longLayer r) s) :
    let z := scalarDrive seed hu (r/2+1) s Z T
    z.1 = drive (r/2+1) s Z T ∧ z.2.1 ≤ 76*(n*r)*r.sqrt ∧ (z.2.2 : ℝ) ≤ 13*longCost n r B δ := by
  obtain ⟨path,_⟩ := drive_spec (f := r/2+1) h good (by omega)
  have eq := scalarDrive_eq seed hu ad h good rd
  have co := scalarDrive_bill seed hu rate pos ad (r/2+1) h good
  dsimp only at co
  rw [eq] at co
  exact ⟨eq,(congrArg Prod.snd (scalarDrive_online seed hu (r/2+1) T)).trans_le
    (onlineDrive_spec h good ad.1 rd).2,co.trans ((mul_le_mul_of_nonneg_left
      (panelVolume_bound ad.1 path rd) (by unfold perPanel; positivity)).trans_eq
        (by unfold longCost; ring))⟩

end UMP.HI.Carry
