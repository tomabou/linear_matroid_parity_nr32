import UMP.UnitLater
import UMP.UnitRestoreLoop

/-! # Match the next state and charge on both branches of a short round -/
namespace UMP.UnitLater
open UnitSearch UnitRoot HI HI.Config HI.Reverse HI.PhaseLink Dictionary Cover Augment Layers
open HI.Face.Stair.Logged Root.UnitStep.Stack
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r a f q d m : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    {δ C : ℝ} (seed : Rect.Seed F q d) (hq : 2 ≤ q)
open HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static.Stream.Prune
open HI.Face.Stair.Logged.Compact

def bundle (z : HI.Face.Stair.Logged.End F n r) : UnitSecond.Input F r n :=
  ⟨z.last,z.active,z.data⟩

theorem turn_spec (rate : Rate seed hq C δ) (pos : 0 < C) (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := turn seed hq T a
    let w := scalarStep seed hq T a
    z.1 = bundle w.1.1.1 ∧
      (z.2:ℝ) ≤ ceilingFee C δ n r * UnitBand.multiple w.1.1.2.gains +
        w.1.1.2.repair + widthFee m n r := by
  have big := Nat.le_add_right (2*n) r
  have k : a+1 ≤ r := by have := Nat.sqrt_le_self (r-1); unfold longLayer at hi; omega
  obtain ⟨g,log,lanes,bill⟩ := signal ad h good cap k
  obtain ⟨recorded,heads,_⟩ := Heads.Cells.recorded_spec h good ad.1 big (a+1)
  dsimp only [turn,scalarStep]
  rw [recorded,heads]
  cases hit : (scheduleLog T (2*n+r) (a+1)).1 with
  | done z =>
    obtain ⟨t,ds⟩ := z
    rw [hit] at g
    obtain ⟨p,eq⟩ := g.done_eq
    rw [eq]
    refine ⟨rfl,?_⟩
    have other := mul_nonneg (rootPrice_pos pos δ n r)
      (zero_le_one.trans (UnitBand.one_le 0))
    have bound := turn_price (C := C) (δ := δ) (g := 0) (u := 0) (e := 0) ad bill
      (by rw [Nat.cast_zero]; exact add_nonneg (by positivity) other)
    simpa only [Nat.add_zero] using bound
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    obtain ⟨eq,_⟩ := scheduleLog_open h good rd big hit
    subst j
    rw [hit] at g lanes
    obtain ⟨p,same,contact⟩ := g.hit_eq
    rw [same] at log lanes ⊢
    obtain ⟨result,work⟩ := solveHit_spec seed hq rate pos ad rfl lo hi h good hit contact log lanes
    unfold targetHit at result work
    rw [UnitRoot.pass_eq] at result work
    have fz := (Heads.fastFreeze_spec ad h good rfl lo hi hit).1
    have table := (Heads.Cells.freezeRun_spec s Z t a
      (Heads.Online.search T (2*n+r) (a+1)).1.state.1.2).1
    dsimp only
    rw [table,fz,frozenHit_eq,WallOutput.frozenCompared_eq,WallOutput.frozenTiled_eq,
      WallOutput.tiled_eq,result]
    exact ⟨rfl,turn_price ad bill work⟩

end UMP.UnitLater
