import UMP.WallForwardIndex

/-! # A forward tape using only locally numbered directed edges -/
namespace UMP.Shell.Chain.Probe.Front
open Finset UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
variable {K F : Type} [DecidableEq K] [Hashable K]
    {m p h l : ℕ} {g : Position m → ℕ}
    {M : Matrix (Position m) (Position m) F}

def walk (key : Position m → K) (es : ℕ → List (K × K))
    (ids : ℕ → List (Position m)) (p : ℕ) : ℕ → Tape (Fin m) × ℕ
  | 0 => (⟨[(anchor _,anchor _)],[]⟩,0)
  | n+1 =>
    let z := walk key es ids p n
    let u := stage key (key ∘ swap) (es n) (ids (p+n+1)) (z.1.now.map Prod.fst)
    (⟨u.1,z.1.history⟩,z.2 + u.2)

theorem walk_eq [Field F] [DecidableEq F] (key : Position m → K) (es : ℕ → List (K × K))
    (ids : ℕ → List (Position m)) (p l : ℕ)
    (ok : ∀ n < l, ∀ u v, (key u,key v) ∈ es n ↔ g u = p+n ∧ M u v ≠ 0) :
    (walk key es ids p l).1 = forward M g ids p l := by
  induction l with
  | zero => rfl
  | succ n ih =>
    rw [walk,forward]
    simp only [stage_eq,ih (fun i hi => ok i (by omega)),Function.comp_apply,
      ok n n.lt_succ_self,Tape.history]

theorem walk_le (key : Position m → K) (es : ℕ → List (K × K))
    (ids : ℕ → List (Position m)) (p l : ℕ) :
    let z := walk key es ids p l
    z.2 + 3*z.1.now.length ≤
      3 + 9*(∑ i ∈ range l, (es i).length) + 2*l +
        5*(∑ i ∈ range l, (ids (p+i+1)).length) := by
  induction l with
  | zero => simp [walk]
  | succ n ih =>
    let z := walk key es ids p n
    let xs := ids (p+n+1)
    let ys := z.1.now.map Prod.fst
    let w := stage key (key ∘ swap) (es n) xs ys
    have a : w.2 ≤ 9*(es n).length + 2 + 3*z.1.now.length + 2*xs.length := by
      simpa only [ys,List.length_map] using stage_le key (key ∘ swap) (es n) xs ys
    have b : w.1.length ≤ xs.length := List.length_filterMap_le _ _
    rw [sum_range_succ,sum_range_succ]
    change z.2 + w.2 + 3*w.1.length ≤ _
    dsimp only [z,xs] at *
    omega

theorem widths (g : Position m → ℕ) (p h l : ℕ) :
    (∑ i ∈ range l, (Scatter.ids (Scatter.index g p h l) p h l (p+i+1)).length) ≤
      2*m+2 := by
  let v := Scatter.index g p h l
  have eq : (∑ i ∈ range l, (Scatter.ids v p h l (p+i+1)).length) =
      ∑ i ∈ range l, (v[i]?.getD []).length := by
    apply sum_congr rfl
    intro i mi
    have hi := mem_range.mp mi
    have e : Scatter.key p h l (p+i+1) = i := by unfold Scatter.key; split_ifs <;> omega
    rw [Scatter.ids,e]
  refine eq.le.trans ((sum_le_sum_of_subset_of_nonneg (range_mono (show l ≤ 2*l+1 by omega))
    (fun _ _ _ => Nat.zero_le _)).trans ?_)
  exact Scatter.total

def full (key : Position m → K) (es : ℕ → List (K × K))
    (g : Position m → ℕ) (p h l : ℕ) :=
  let ids := Scatter.ids (Scatter.index g p h l) p h l
  walk key es ids p l

theorem full_eq [Field F] [DecidableEq F] (key : Position m → K) (es : ℕ → List (K × K))
    (ok : ∀ n < l, ∀ u v, (key u,key v) ∈ es n ↔ g u = p+n ∧ M u v ≠ 0) :
    (full key es g p h l).1 = forward M g (indexed g) p l := by
  rw [full,walk_eq key es _ _ _ ok,Scatter.forward_eq le_rfl]

theorem full_le (key : Position m → K) (es : ℕ → List (K × K)) (g : Position m → ℕ)
    (p h l : ℕ) :
    (full key es g p h l).2 ≤ 3 + 9*(∑ i ∈ range l, (es i).length) + 2*l + 5*(2*m+2) := by
  have w := walk_le key es (Scatter.ids (Scatter.index g p h l) p h l) p l
  have b := widths g p h l
  dsimp only [full]
  omega

end UMP.Shell.Chain.Probe.Front
