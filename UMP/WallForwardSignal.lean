import UMP.WallForwardScan
import UMP.WallRecoverCache

/-! # Turning the same bucket scan into live bits for the upper pass -/

namespace UMP.Shell.Chain.Probe.Front
open Finset
variable {K : Type} [DecidableEq K] [Hashable K] {m : ℕ}

def signal (key : Position m → K) (es : List (K × K)) (ys : List (Position m)) :=
  let s := src es
  let d := dst es
  let z := consume (s ∘ key) ys (build (es.map (Prod.map s d)))
  (Sweep.cells (fun x => (z.1.get (d (key x))).isSome),
    8*es.length + 2 + 3*ys.length + 2*(2*m+2) + z.2)

theorem signal_iff (key : Position m → K) (es : List (K × K))
    (ys : List (Position m)) (x : Position m) :
    (signal key es ys).1 x = true ↔ ∃ y ∈ ys, (key y,key x) ∈ es := by
  simp only [signal,Sweep.cells_eq,consume_eq,Function.comp_apply,build_mem,edge_mem]
  simp [List.find?_isSome]

theorem signal_le (key : Position m → K) (es : List (K × K))
    (ys : List (Position m)) :
    (signal key es ys).2 ≤ 9*es.length + 2 + 3*ys.length + 2*(2*m+2) := by
  have h := consume_le (src es ∘ key) ys (build (es.map (Prod.map (src es) (dst es))))
  rw [build_load,List.length_map] at h
  dsimp only [signal]
  omega

theorem rows_le {F : Type} [Field F] [DecidableEq F]
    (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ)
    (p b : ℕ) :
    (((Sweep.leftRows M g p b).headD []).map Prod.fst).length ≤ 2*m+2 := by
  simp only [Sweep.leftRows,Tape.history,List.headD_cons,List.length_map]
  cases b with
  | zero => simp [forward]
  | succ b =>
    rw [forward]
    refine (List.length_filterMap_le _ _).trans ((List.length_filter_le _ _).trans ?_)
    simp [positions]
    omega


end UMP.Shell.Chain.Probe.Front

namespace UMP.Shell.Chain.Probe.Front
open Finset
def back (h p i : ℕ) := 2*h+1-(h+1+i+1)-p

theorem reverse_bound (h p n : ℕ) (cap : p+n ≤ 2*h+1-p) (f : ℕ → ℕ) :
    (∑ i : Fin (p+n-(h+1)), f (back h p i)) ≤ ∑ i ∈ range n, f i := by
  let q := p+n-(h+1)
  let fn := fun i : Fin q => back h p i
  have inj : Set.InjOn fn (univ : Finset (Fin q)) := by
    intro a _ b _ e
    have ha := a.isLt
    have hb := b.isLt
    dsimp only [fn,back,q] at *
    exact Fin.ext (by omega)
  have sub : univ.image fn ⊆ range n := by
    intro a ma
    obtain ⟨i,_,rfl⟩ := mem_image.mp ma
    have hi := i.isLt
    rw [mem_range]
    dsimp only [fn,back,q] at *
    omega
  refine (sum_image (f := f) inj).symm.le.trans ?_
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
end UMP.Shell.Chain.Probe.Front
