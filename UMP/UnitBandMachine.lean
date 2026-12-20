import UMP.UnitTowerCost
import UMP.UnitBandWalk
import UMP.CostCursorBuffered

/-!
# A single indexed stack with delayed reads

The packed table and the list cursors advance together. The column
reader for a snapshot is the base entry minus the list of pending
outer products. The same snapshot is retained across rejected probes.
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

abbrev Store (k : ℕ) := (staged F B x y o k).Store × (cursors F B x y o k).H

def view : (k : ℕ) → (staged F B x y o k).Store → (build F B x y o k).M
  | 0 => id
  | k+1 => fun m => ((fun j i => (ScanCost.readScalar m.1 j i).1),view k m.2)

theorem view_eq (k : ℕ) : view F B x y o k = (staged F B x y o k).get := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext m
    simp only [view,ScanCost.readScalar_spec,ih]
    rfl

def kit (k : ℕ) : Kit (B k) (build F B x y o k).S (build F B x y o k).T
    (Store F B x y o k) where
  live m := lit F B x y o k (view F B x y o k m.1) m.2
  ask m := ask F B x y o k (view F B x y o k m.1) m.2
  advance m i j p :=
    let a := write F B x y o seed hq ix k m.1 i j p
    let b := renew F B x y o k (view F B x y o k a.1) m.2
    ((a.1,b.1),b.2,a.2)

theorem kit_spec (rows : Covers B o) (inj : ∀ j, Function.Injective (ix j)) (k : ℕ) :
    let w := staged F B x y o k
    let c := cursors F B x y o k
    (kit F B x y o seed hq ix k).Correct (c.device w w.put)
      (fun m => balance F B x y o k m.2)
      (fun m => tariffs F B x y o seed hq ix k m.1) (overhead B o k) := by
  intro w c
  simp only [kit,view_eq]
  refine ⟨fun m => lit_eq F B x y o k _ _,fun m => ask_spec F B x y o
    (fun i => (rows i).2) k _ _,fun m => rfl,?_⟩
  intro m i j t
  let a := write F B x y o seed hq ix k m.1 i j t
  obtain ⟨eq,b⟩ := renew_spec F B x y o k (w.get a.1) m.2
  refine ⟨?_,b,?_⟩
  · have e : a.1 = w.put m.1 i j t := write_eq F x y seed hq rows inj k m.1 i j t
    change (a.1,(renew F B x y o k (w.get a.1) m.2).1) = _
    rw [eq,e]
    rfl
  · intro l
    rw [tariffs]

def load (A : Matrix U U F) : (k : ℕ) → (build F B x y o k).M
  | 0 => cache (o 0) (fun _ => true)
  | k+1 =>
    (cache (o (k+1)) (fun v => cache (o k) (fun u => A (x k u) (y k v))),load A k)

theorem load_eq (A : Matrix U U F) (k : ℕ) :
    load F B x y o A k = (build F B x y o k).load A (fun _ => true) := by
  induction k with
  | zero => rw [load,cache_eq];rfl
  | succ k ih =>
    simp only [load,cache_eq,ih]
    rfl

def run (k : ℕ) (qs : List (B k × B k)) (A : Matrix U U F) :=
  let w := staged F B x y o k
  let c := cursors F B x y o k
  let m := load F B x y o A k
  let u := renew F B x y o k m c.empty
  let z := (kit F B x y o seed hq ix k).walk qs (w.pack m,u.1) (id,(build F B x y o k).d.init)
  ((⟨w.get z.1.table.1,z.1.state,z.1.pivots,z.1.visits⟩ :
    Run (B k) (build F B x y o k).S (build F B x y o k).T (build F B x y o k).M),
    u.2+z.2.1,z.2.2)

end UMP.UnitBand
