import UMP.RootSweepMasks
import UMP.CostCursorStack

/-!
# Numerical comparisons with indexed mask cursors

An upper active bit is just a test of a stored pointer. Refreshes move
pointers monotonically down each list. A failed comparison makes no
writes to these pointers. The refresh counter counts a constant block
per level, a constant block per column and the actual row probes.
-/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
open Finset UMP.Cost.ChainPanel
set_option synthInstance.maxSize 4096

variable (F : Type) [Field F] [DecidableEq F] {U : Type}
    (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (o : ∀ j, List (B j))

def lit : (k : ℕ) → (build F B x y o k).M → (cursors F B x y o k).H → B k → Bool
  | 0 => fun m _ => m
  | _+1 => fun _ h v => (h.1 v).head?.isSome

theorem lit_eq (k : ℕ) (m : (build F B x y o k).M) (h : (cursors F B x y o k).H) :
    lit F B x y o k m h = ((cursors F B x y o k).engine m h).active := by
  cases k with
  | zero => rfl
  | succ k =>
    change _ = cache (o (k+1)) (fun v => (h.1 v).head?.isSome)
    rw [cache_eq]; rfl

def renew : (k : ℕ) → (build F B x y o k).M → (cursors F B x y o k).H →
    (cursors F B x y o k).H × ℕ
  | 0 => fun _ _ => ((),1)
  | k+1 => fun m h =>
    let u := renew k m.2 h.2
    let keep := lit F B x y o k m.2 u.1
    let data := cache (o (k+1)) fun v => seek (nz (masked keep (m.1 v))) (h.1 v)
    ((fun v => (data v).rest,u.1),u.2+1+((o (k+1)).map fun v => 1+(data v).visits).sum)

def balance : (k : ℕ) → (cursors F B x y o k).H → ℕ
  | 0 => fun _ => 0
  | k+1 => fun h => balance k h.2 + ((o (k+1)).map fun v => (h.1 v).length).sum

def overhead : ℕ → ℕ
  | 0 => 1
  | k+1 => overhead k + (1+2*(o (k+1)).length)

private theorem probe (p : U → Bool) (l : List U) :
    (seek p l).visits + (seek p l).rest.length ≤ 1+l.length := by
  induction l with
  | nil => simp [seek]
  | cons a l ih =>
    rw [seek]
    split <;> simp only [List.length_cons] <;> omega

private theorem within {V : Type} (vs : List V) (a : V → List U) (p : V → U → Bool) :
    (vs.map fun v => 1+(seek (p v) (a v)).visits).sum +
      (vs.map fun v => (seek (p v) (a v)).rest.length).sum ≤
      2*vs.length + (vs.map fun v => (a v).length).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have := probe (p v) (a v)
    simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

theorem renew_spec (k : ℕ) (m : (build F B x y o k).M) (h : (cursors F B x y o k).H) :
    let z := renew F B x y o k m h
    z.1 = (cursors F B x y o k).refresh m h ∧
    z.2 + balance F B x y o k z.1 ≤ overhead B o k + balance F B x y o k h := by
  induction k with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨eq,b⟩ := ih m.2 h.2
    let low := renew F B x y o k m.2 h.2
    let keep := lit F B x y o k m.2 low.1
    have paid := within (o (k+1)) h.1 (fun v => nz (masked keep (m.1 v)))
    dsimp only [renew]
    constructor
    · simp only [eq,lit_eq,cursors,Masks.add,Masks.reseek,cache_eq]
    · simp only [balance,overhead,cache_eq]
      dsimp only [keep,low] at paid
      omega

def ask : (k : ℕ) → (build F B x y o k).M → (cursors F B x y o k).H →
    ScanCost.Ask (B k) (build F B x y o k).S (build F B x y o k).T
  | 0 => fun m _ => ScanCost.source m
  | k+1 => fun m h =>
    ScanCost.step (ask k m.2 h.2) (lit F B x y o k m.2 h.2) (o k) m.1

theorem ask_spec (all : ∀ j, ∀ v, v ∈ o j)
    (k : ℕ) (m : (build F B x y o k).M) (h : (cursors F B x y o k).H) :
    ScanCost.Correct (ask F B x y o k m h) ((cursors F B x y o k).engine m h) := by
  induction k with
  | zero => exact ScanCost.source_spec m
  | succ k ih =>
    simp only [ask,lit_eq]
    intro i j s
    exact ScanCost.step_spec (ih m.2 h.2) (all k) m.1 i j s

end UMP.UnitBand
