import UMP.WallBandsEvents
import UMP.WallRecoverMenu

/-! # Instrumenting one physical sweep, including stored witnesses

Each new list of transfer records costs one copy of the endpoint pairs
and two orientations for backtracking. The center has no continuations.
The two extraction branches are retained so the returned slices have
exactly the original order, including for out-of-range arguments.
-/
namespace UMP.Shell.Chain.Probe.Sweep
open Finset TreeTransfer TreeTransfer.Twins

variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f l : ℕ}

def size (pages : Pages m) :=
  (pages.map (fun layer => layer.1.length + layer.2.length)).sum

def book (seed : LayerEdges m) (next : Next m) : ℕ → Pages m × ℕ
  | 0 => ([(seed,[])],0)
  | n+1 =>
    let old := book seed next n
    let z := next n (current old.1)
    let out := z.2.2
    ((Twins.pairs out,oriented out) :: old.1,old.2 + (z.1+z.2.1))

theorem erase_book (seed : LayerEdges m) (next : Next m) (n : ℕ) :
    (book seed next n).1 = record seed next n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [book,record,ih]

theorem book_bound (M : Matrix (Position m) (Position m) F) (a : Position m → ℕ)
    (h p n : ℕ) :
    let b := book (center a h) (fun i => advance M a h p (h+1+i)) n
    b.2 + size b.1 ≤ (center a h).length + 3*(∑ i ∈ range n, events M a h p i) := by
  induction n with
  | zero => simp [size,book]
  | succ n ih =>
    let prev := book (center a h) (fun i => advance M a h p (h+1+i)) n
    let o := advance M a h p (h+1+n) (pass M a h p n)
    have same : current prev.1 = pass M a h p n := by
      rw [show prev.1 = saved M a h p n from erase_book _ _ _, current_saved]
    change (prev.2 + _) + size ((_ ,_) :: prev.1) ≤ _
    rw [sum_range_succ]
    simp only [size,List.map_cons,List.sum_cons,Twins.pairs,List.length_map,oriented_length]
    change prev.2 + size prev.1 ≤ _ at ih
    change (prev.2 + _) + (_ + size prev.1) ≤ _
    rw [same]
    have rhs : events M a h p n = o.1+o.2.1+o.2.2.length := rfl
    rw [rhs]
    dsimp only [o]
    omega

section
variable (M g h p l)

/-- The same lower and upper readers as `shelf`, with the counts
of stack pops, minor trials and retained page entries. -/
def chargedShelf :=
  let left := lower M g h p l
  let top := p+l-(h+1)
  let run := makePages M g h p left
  let b := if h < p+l then
    book (center g h) (fun i => stepOn M g h p left (h+1+i)) top
    else ([],0)
  ((left,fun f =>
    if h < f ∧ f ≤ p+l then b.1.drop (top-(f-(h+1))) else run (f-(h+1))),
    b.2 + size b.1)

theorem erase_chargedShelf : (chargedShelf M g h p l).1 = shelf M g h p l := by
  by_cases high : h < p+l
  · simp only [chargedShelf,shelf,ite_eq_left high,erase_book,makePages]
  · simp only [chargedShelf,shelf,ite_eq_right high]

end

theorem shelf_bound (L : Layout a swap (anchor _) (test _) h p (p+l))
    (tight : Complementary (2*h+1) a M)
    (agree : ∀ x, x ≠ test _ → g x = a x) (gs : g (test _) ≤ h)
    (row : ∀ x, M (test _) x = 0) (col : ∀ x, M x (test _) = 0) :
    (chargedShelf M g h p l).2 ≤ (7 + 45*l)*(2*m+2) + 132*mass M := by
  by_cases hi : h < p+l
  · have low := L.ph
    have grade : a (test _) ≤ h := by rw [L.probe];omega
    have eq : (fun i => stepOn M g h p (leftRows M g p) (h+1+i)) =
        fun i => advance M a h p (h+1+i) :=
      funext fun _ => stepOn_eq agree gs grade row col (by omega)
    dsimp only [chargedShelf]
    rw [ite_eq_left hi,lower_eq,same_center agree gs grade,eq]
    let n := p+l-(h+1)
    have paid := events_le L tight n (by dsimp [n];omega)
    have small : n ≤ l := by dsimp [n]; omega
    have cost : (2+15*n)*(2*m+2) ≤ (2+15*l)*(2*m+2) :=
      Nat.mul_le_mul_right _ (by omega)
    have first : (center a h).length ≤ 2*m+2 := by
      rw [center,List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      simp [positions]
      omega
    refine (book_bound M a h p n).trans ?_
    rw [show (7+45*l)*(2*m+2) = (2*m+2)+3*((2+15*l)*(2*m+2)) by ring]
    omega
  · simp [chargedShelf,hi,size]

end UMP.Shell.Chain.Probe.Sweep
