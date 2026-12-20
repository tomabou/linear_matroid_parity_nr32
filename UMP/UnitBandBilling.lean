import UMP.UnitBandClock

/-!
# Billing the whole comparison phase in scalar units

The initial allocation and load cost a constant block per level, row,
column and panel cell, covered by 1+k+bill. The snapshot is made once
per successful commit and at entry. Its setup, the flag tests and
position writes are included with the cursor passes. A row probe and
a two-column copy use the scalar reader. The bound of 10000 per
counted visit and correction term also allows for address arithmetic,
class accesses, branch and loop control, and recording the final path.
The triangular counter is advanced once per committed path. Numerical
commits have their own fee, with no extra multiplier.
-/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
open Finset UMP.Cost.ChainPanel
set_option synthInstance.maxSize 4096

variable (F : Type) [Field F] [DecidableEq F] {U : Type}
    (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (o : ∀ j, List (B j))
variable {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q)
    (ix : ∀ j, B j → Fin (Fintype.card (B j)))

def pricedRun (k : ℕ) (qs : List (B k × B k)) (A : Matrix U U F) :=
  let z := run F B x y o seed hq ix k qs A
  let t := z.1.pivots.length
  (z.1,10000*ticks t*(1+k+bill B k+qs.length+z.2.1+t)+z.2.2)

theorem every_read (rows : Covers B o) (inj : ∀ j, Function.Injective (ix j))
    (k : ℕ) (qs : List (B k × B k)) (A : Matrix U U F) :
    let w := staged F B x y o k
    let c := cursors F B x y o k
    let m := load F B x y o A k
    let z := pricedRun F B x y o seed hq ix k qs A
    let t := z.1.pivots.length
    onTrace (kit F B x y o seed hq ix k) (fun z => light F B x y o t k z.1)
      qs (w.pack m,(renew F B x y o k m c.empty).1) (id,(build F B x y o k).d.init) := by
  intro w c m z t
  have step := (kit_spec F B x y o seed hq ix rows inj k).update
  refine onTrace_of_next _ (sync := fun s : Store F B x y o k => w.sync s.1)
    (t:=t) (fun u j le h => light_of_sync F B x y o t k j le u.1 h)
    ?_ _ _ _ 0 (w.init m) (by rw [Nat.zero_add]; exact le_rfl)
  intro u j h i l p
  rw [(step u i l p).1]
  exact w.tick _ _ h _ _ _

variable {C δ : ℝ} {r P : ℕ}

private theorem final_estimate {k b z v l t f : ℕ}
    (base : 1 ≤ P) (layers : k ≤ P) (setup : b ≤ P)
    (queries : l ≤ P) (probes : v ≤ P) (count : t ≤ P)
    (other : z ≤ 180*v+68*l+2+t+k+b)
    (prod : (f:ℝ) ≤ 10*t + factor C δ r t * b) (pos : 0 < C) :
    (↑(10000*ticks t*(1+k+b+l+z+t)+f) : ℝ) ≤
      (20000000+54*C*(4*(r:ℝ))^δ)*P*multiple t := by
  have small : 1+k+b+l+z+t ≤ 260*P := by omega
  have a : (↑(10000*ticks t*(1+k+b+l+z+t)):ℝ) ≤ 10000*(5*multiple t)*(260*P) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ticks_le t) (by norm_num))
      (by exact_mod_cast small) (by positivity) (by have := one_le t; positivity)
  have b0 := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr setup)
    (cost_pos (δ:=δ) pos r t)
  have h1 := mul_le_mul_of_nonneg_left (one_le t) (Nat.cast_nonneg (α:=ℝ) P)
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr count
  rw [Nat.cast_add]
  unfold factor at prod b0
  linarith only [prod,a,b0,h1,h2,Nat.cast_nonneg (α:=ℝ) P]

theorem pricedRun_spec (rate : Rate seed hq C δ) (pos : 0 < C)
    (rows : Covers B o) (inj : ∀ j, Function.Injective (ix j))
    (k : ℕ) (qs : List (B k × B k)) (pd : ScanCost.Private qs) (A : Matrix U U F)
    (base : 1 ≤ P) (layers : k ≤ P) (setup : bill B k ≤ P) (queries : qs.length ≤ P)
    (source : Fintype.card (B 0) ≤ r) (rP : r ≤ P) (active : 0 < k)
    (probes : (phase (build F B x y o k).d qs
      ((build F B x y o k).load A fun _ => true)).visits ≤ P) :
    let b := build F B x y o k
    let m := b.load A fun _ => true
    let z := pricedRun F B x y o seed hq ix k qs A
    let out := phase b.d qs m
    z.1 = out ∧ (z.2 : ℝ) ≤ (20000000+54*C*(4*(r:ℝ))^δ)*P*multiple out.pivots.length ∧
      2*out.pivots.length ≤ r := by
  intro b m z out
  obtain ⟨eq,read,fee,fit⟩ := run_spec F B x y o seed hq ix rows inj k qs pd A
  have hr : 2*out.pivots.length ≤ r := (le_min_iff.mp (fit ⟨0,active⟩)).1.trans source
  have cnt : out.pivots.length ≤ P := by omega
  refine ⟨eq,?_,hr⟩
  dsimp only [z,pricedRun]
  rw [eq,fee]
  exact final_estimate base layers setup queries probes cnt read
    (tariffs_total F B x y o seed hq ix rate pos rows inj k m out.pivots hr fit) pos

end UMP.UnitBand
