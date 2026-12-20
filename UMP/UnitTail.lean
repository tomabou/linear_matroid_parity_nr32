import UMP.UnitSearchDecode

/-! # A charged long suffix, including the terminating call

The comparison report is confined to the proof. The run returns the
selected list and a single meter. Only successful iterations exchange
the dictionary and recurse.
-/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink Dictionary
open Augment Cover Meter.Augmented Layers
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r u v q : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    (seed : Rect.Seed F u v) (hu : 2 ≤ u)

def suffix : ℕ → {s : Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
    Selection n × ℕ
  | 0,s,_,_ => (s,10)
  | f+1,s,Z,T =>
    let z := launch T (r/2)
    match z.1 with
    | .done _ => (s,z.2+100)
    | .hit m _ x y =>
      let d := decode s Z (m.desk.word x) (m.desk.word y)
      let c := UnitRestore.exchange seed hu d.1.1 d.1.2 T
      let w := suffix f c.1
      (w.1,z.2+d.2+c.2+100+w.2)

def unitFee (n r q : ℕ) := 2300000*(q+1)*(n*r)

omit [DecidableEq F] in
private theorem overhead (ad : Admissible A) {x y : ℕ}
    (a : x ≤ 2250000*(q+1)*(n*r)) (b : y ≤ 3200*(n*r)) :
    x+y+100 ≤ unitFee n r q := by
  have nr := dim ad
  have hr := ad.1
  have := Nat.le_mul_of_pos_right n hr
  unfold unitFee
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at a ⊢
  omega

theorem suffix_spec (f : ℕ) (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (cap : FitsSize n r q) :
    let p := suffix seed hu f T
    let z := Carry.scalarDrive seed hu f s Z T
    p.1 = z.1.last ∧ p.2 ≤ 10 + unitFee n r q * z.1.calls + z.2.2 := by
  induction f generalizing s Z with
  | zero => exact ⟨rfl,by simp [suffix,Carry.scalarDrive]⟩
  | succ f ih =>
    have big := Nat.le_add_right (2*n) r
    obtain ⟨g,_,_,w⟩ := signal ad h good cap (Nat.div_le_self r 2)
    obtain ⟨eq,_,_⟩ := Online.schedule_spec h good ad.1 big (r/2)
    have er := (scheduleLog_spec T (2*n+r) (r/2)).1
    have scan := (congrArg erasure eq).trans er
    rw [suffix,Carry.scalarDrive]
    dsimp only
    rw [scan]
    cases e : (scheduleLog T (2*n+r) (r/2)).1 with
    | done z =>
      obtain ⟨t,ds⟩ := z
      rw [e] at g
      obtain ⟨m,p⟩ := g.done_eq
      have done : (schedule T (2*n+r) (r/2)).1 = .done t := by
        rw [← er,erasure,e]; rfl
      rw [p,done]
      have := overhead ad w (Nat.zero_le (3200*(n*r)))
      exact ⟨rfl,by dsimp only; omega⟩
    | hit z j x y =>
      obtain ⟨t,ds⟩ := z
      rw [e] at g
      obtain ⟨m,p,contact⟩ := g.hit_eq
      have hit : (schedule T (2*n+r) (r/2)).1 = .hit t j x y := by
        rw [← er,erasure,e]; rfl
      obtain ⟨_,cert,update⟩ := Carry.schedule_hit h good big hit
      have next : Stored.unpack (UnitRestore.exchange seed hu _ _ T).1 = fundamental cert := by
        rw [UnitRestore.exchange_eq seed hu _ _ T,Stored.packedExchange_eq seed hu _ _ T,
          Stored.tiledExchange_eq]
        exact update
      have le := overhead ad w (contact.price ad h good big le_rfl hit)
      obtain ⟨same,work⟩ := ih cert next
      rw [p,hit]
      dsimp only
      rw [contact.decode h good big hit,Carry.decode_eq]
      dsimp only
      rw [Nat.mul_succ]
      exact ⟨same,by omega⟩

theorem suffix_le (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (cap : FitsSize n r q) (rd : Ready A (longLayer r) s) :
    let p := suffix seed hu (r/2+1) T
    let z := Carry.scalarDrive seed hu (r/2+1) s Z T
    p.1 = z.1.last ∧ p.2 ≤ 10 + unitFee n r q * (r.sqrt+1) + z.2.2 := by
  obtain ⟨same,le⟩ := suffix_spec seed hu (r/2+1) ad h good cap
  obtain ⟨route,_,_,calls,_⟩ := Carry.drive_spec (f := r/2+1) h good (by omega)
  have count := (route.long_count rd (longLayer_large r)).2
  refine ⟨same,le.trans (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ?_)) le_rfl)⟩
  rw [Carry.scalarDrive_eq seed hu ad h good rd,calls]
  exact Nat.succ_le_succ count

end UMP.UnitSearch
