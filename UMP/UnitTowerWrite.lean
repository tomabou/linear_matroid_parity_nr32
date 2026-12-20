import UMP.UnitRefreshCost
import UMP.UnitTriCommit

/-!
# One pivot across the full stack using scalar row indices

Each level takes both pivot rows and columns from the same old buffer,
and performs the triangular batch update, flushing only at a boundary.
The final two bit writes retire the two source rows.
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

def write : (k : ℕ) →
    let w := staged F B x y o k
    w.Store → B k → B k → (build F B x y o k).T → w.Store × ℕ
  | 0 => fun m i j _ => (Function.update (Function.update m i false) j false,10)
  | k+1 => fun m i j p =>
    let a := Buffer.indexedCommit seed hq (o k) (o (k+1)) (ix k) (ix (k+1)) m.1 i j p.1.1 p.1.2
    let b := write k m.2 p.1.1 p.1.2 p.2
    ((a.1,b.1),a.2+b.2+20)

def tariffs (k : ℕ) :
    (staged F B x y o k).Store → List (Path (B k) (build F B x y o k).T) → ℕ
  | _,[] => 0
  | m,((i,j),p)::l =>
    let a := write F B x y o seed hq ix k m i j p
    a.2 + tariffs k a.1 l

variable {B o ix}
theorem write_eq (valid : Covers B o) (inj : ∀ j, Function.Injective (ix j))
    (k : ℕ) (m : (staged F B x y o k).Store) (i j : B k) (p : (build F B x y o k).T) :
    (write F B x y o seed hq ix k m i j p).1 = (staged F B x y o k).put m i j p := by
  induction k with
  | zero =>
    change B 0 → Bool at m
    change Function.update (Function.update m i false) j false = Root.UnitStep.erase m i j
    funext z
    by_cases hj : z = j
    · subst z; simp [Root.UnitStep.erase]
    by_cases hi : z = i
    · subst z; simp [Root.UnitStep.erase,hj]
    simp [Root.UnitStep.erase,hj,hi]
  | succ k ih =>
    simp only [write,Buffer.indexedCommit_eq seed hq (o k) (o (k+1)) (ix k) (ix (k+1))
      (valid k).2 (valid (k+1)).2 (inj k) (inj (k+1)),ih]
    rfl

variable (B o ix)
theorem tariffs_zero (m : (staged F B x y o 0).Store)
    (ps : List (Path (B 0) (build F B x y o 0).T)) :
    tariffs F B x y o seed hq ix 0 m ps = 10*ps.length := by
  induction ps generalizing m with
  | nil => simp [tariffs]
  | cons a ps ih =>
    obtain ⟨⟨i,j⟩,p⟩ := a
    rw [tariffs,ih,List.length_cons]
    simp only [write]
    omega

theorem tariffs_step (k : ℕ) (m : (staged F B x y o (k+1)).Store)
    (ps : List (Path (B (k+1)) (build F B x y o (k+1)).T)) :
    tariffs F B x y o seed hq ix (k+1) m ps =
      Buffer.commitFees seed hq (o k) (o (k+1)) (ix k) (ix (k+1)) m.1 ps +
      tariffs F B x y o seed hq ix k m.2 (ps.map Prod.snd) + 20*ps.length := by
  induction ps generalizing m with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨⟨i,j⟩,⟨⟨e,f⟩,p⟩⟩ := a
    erw [tariffs,ih,List.map_cons,tariffs,Buffer.commitFees,List.length_cons]
    simp only [write]
    omega

end UMP.UnitBand
