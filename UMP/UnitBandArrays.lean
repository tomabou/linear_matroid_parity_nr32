import UMP.UnitBandBilling

/-!
# Concrete arrays for the two stack-wide passes

At the root, every level really is a consecutive interval. Store the
whole initial panel and all refreshed row pointers in explicit vectors.
The projection to the generic stack preserves the entire result, both
meters, and the work of every recurrence, even on invalid input.
-/
namespace UMP.UnitBand.Arrays
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
set_option synthInstance.maxSize 4096

variable (F : Type) [Field F] [DecidableEq F] {U : Type} (w : ℕ → ℕ)

abbrev Rows (w : ℕ → ℕ) (j : ℕ) := Fin (w j)
abbrev order (w : ℕ → ℕ) (j : ℕ) : List (Rows w j) := List.finRange _

/-- Keep the vector construction outside the returned accessor. -/
@[macro_inline] def tab {m : ℕ} {X : Type} (f : Fin m → X) :=
  let a := Vector.ofFn f
  fun i => a.get i

theorem tab_eq {m : ℕ} {X : Type} (f : Fin m → X) : tab f = f := by
  funext i
  exact Rect.vec_get f i

variable (x : ∀ j, Rows w j → U) (y : ∀ j, Rows w (j+1) → U)

def init (A : Matrix U U F) : (k : ℕ) → (build F (Rows w) x y (order w) k).M
  | 0 => tab (fun _ => true)
  | k+1 => (tab (fun v => tab (fun u => A (x k u) (y k v))),init A k)

theorem init_eq (A : Matrix U U F) (k : ℕ) :
    init F w x y A k = load F (Rows w) x y (order w) A k := by
  induction k with
  | zero => simp only [init,load,cache_eq,tab_eq]; rfl
  | succ k ih => simp only [init,load,cache_eq,tab_eq,ih]; rfl

def refresh : (k : ℕ) → (build F (Rows w) x y (order w) k).M →
    (cursors F (Rows w) x y (order w) k).H → (cursors F (Rows w) x y (order w) k).H × ℕ
  | 0 => fun _ _ => ((),1)
  | k+1 => fun m h =>
    let u := refresh k m.2 h.2
    let keep := lit F (Rows w) x y (order w) k m.2 u.1
    let a := tab fun v => seek (nz (masked keep (m.1 v))) (h.1 v)
    ((fun v => (a v).rest,u.1),u.2+1+((order w (k+1)).map fun v => 1+(a v).visits).sum)

theorem refresh_eq (k : ℕ) :
    refresh F w x y k = renew F (Rows w) x y (order w) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [refresh,renew,ih,cache_eq,tab_eq]

variable {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q)
    (ix : ∀ j, Rows w j → Fin (Fintype.card (Rows w j)))

def driver (k : ℕ) : Kit (Rows w k) (build F (Rows w) x y (order w) k).S
    (build F (Rows w) x y (order w) k).T (Store F (Rows w) x y (order w) k) where
  live m := lit F (Rows w) x y (order w) k (view F (Rows w) x y (order w) k m.1) m.2
  ask m := ask F (Rows w) x y (order w) k (view F (Rows w) x y (order w) k m.1) m.2
  advance m i j p :=
    let a := write F (Rows w) x y (order w) seed hq ix k m.1 i j p
    let b := refresh F w x y k (view F (Rows w) x y (order w) k a.1) m.2
    ((a.1,b.1),b.2,a.2)

theorem driver_eq (k : ℕ) : driver F w x y seed hq ix k =
    kit F (Rows w) x y (order w) seed hq ix k := by
  simp only [driver,kit,refresh_eq]

def sweep (k : ℕ) (qs : List (Rows w k × Rows w k)) (A : Matrix U U F) :=
  let b := build F (Rows w) x y (order w) k
  let t := staged F (Rows w) x y (order w) k
  let c := cursors F (Rows w) x y (order w) k
  let m := init F w x y A k
  let u := refresh F w x y k m c.empty
  let z := (driver F w x y seed hq ix k).walk qs (t.pack m,u.1) (id,b.d.init)
  let out : Run (Rows w k) b.S b.T b.M :=
    ⟨view F (Rows w) x y (order w) k z.1.table.1,z.1.state,z.1.pivots,z.1.visits⟩
  let j := out.pivots.length
  (out,10000*ticks j*(1+k+bill (Rows w) k+qs.length+(u.2+z.2.1)+j)+z.2.2)

theorem sweep_eq (k : ℕ) (qs : List (Rows w k × Rows w k)) (A : Matrix U U F) :
    sweep F w x y seed hq ix k qs A =
      pricedRun F (Rows w) x y (order w) seed hq ix k qs A := by
  simp only [sweep,driver_eq,init_eq,refresh_eq,view_eq,pricedRun,run]

end UMP.UnitBand.Arrays
