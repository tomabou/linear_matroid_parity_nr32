import UMP.UnitBandMachine

/-! # Equality of all outputs and simultaneous control of both meters -/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
open Finset UMP.Cost.ChainPanel
set_option synthInstance.maxSize 4096

variable (F : Type) [Field F] [DecidableEq F] {U : Type}
    (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (o : ∀ j, List (B j))
variable {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q)
    (ix : ∀ j, B j → Fin (Fintype.card (B j)))

theorem run_spec (rows : Covers B o) (inj : ∀ j, Function.Injective (ix j))
    (k : ℕ) (qs : List (B k × B k)) (pd : ScanCost.Private qs) (A : Matrix U U F) :
    let b := build F B x y o k
    let m := b.load A fun _ => true
    let z := run F B x y o seed hq ix k qs A
    let r := phase b.d qs m
    z.1 = r ∧
      z.2.1 ≤ 180*r.visits + 68*qs.length + 2 + r.pivots.length + k + bill B k ∧
      z.2.2 = tariffs F B x y o seed hq ix k ((staged F B x y o k).pack m) r.pivots ∧
      fits B k r.pivots.length := by
  intro b m z r
  let w := staged F B x y o k
  let c := cursors F B x y o k
  let d := c.device w w.put
  let a := kit F B x y o seed hq ix k
  let v := (w.pack m,c.refresh m c.empty)
  let steps := a.walk qs v (id,b.d.init)
  let out := phase d qs v
  have all := fun j => (rows j).2
  have project : c.project w out = r :=
    c.project_sweep w (observed_phase F B x y o k (fun j _ => all j) qs m)
      _ (w.unpack m) _ (c.fresh m)
  have vp : out.visits = r.visits := congrArg Run.visits project
  have ep : out.pivots = r.pivots := congrArg Run.pivots project
  have fit : fits B k r.pivots.length :=
    (budget_le B k F x y o qs m (fun j _ => all j)).1
  obtain ⟨eq,price⟩ := renew_spec F B x y o k m c.empty
  have comp : z = (c.project w steps.1,(renew F B x y o k m c.empty).2+steps.2.1,steps.2.2) := by
    dsimp only [z,run]
    rw [load_eq]
    dsimp only [m,b,c] at eq
    rw [eq]
    rfl
  have ok := kit_spec F B x y o seed hq ix rows inj k
  obtain ⟨same,paid,fee⟩ := ok.spec v (id,b.d.init) pd (fun _ _ _ => Iff.rfl)
  change steps.1 = out at same
  change steps.2.2 = tariffs F B x y o seed hq ix k (w.pack m) out.pivots at fee
  change steps.2.1 + balance F B x y o k steps.1.table.2 ≤
    180*out.visits + 68*qs.length + 1 + overhead B o k*out.pivots.length +
      balance F B x y o k (c.refresh m c.empty) at paid
  rw [eq] at price
  rw [vp,ep] at paid
  rw [ep] at fee
  rw [comp]
  refine ⟨(congrArg (c.project w) same).trans project,?_,fee,fit⟩
  have allPaid := refresh_total F x y rows fit
  rw [Nat.mul_add,Nat.mul_one] at allPaid
  change (renew F B x y o k m c.empty).2 + steps.2.1 ≤ _
  dsimp only [c] at paid price ⊢
  omega

end UMP.UnitBand
