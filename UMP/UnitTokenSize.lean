import UMP.UnitSlotFill
import UMP.UnitRootItem

/-! # Bounded row and column numbers for the tip bitmap -/
namespace UMP.UnitRoot.Flags
open UnitSearch UnitWall UnitWall.Packed UnitFold.Packed HI HI.PhaseLink
set_option synthInstance.maxSize 4096
variable {X F : Type} {n r N : ℕ}

abbrev Key (n r N : ℕ) := Block n r N × ℕ

def idOf : Block n r N → ℕ
  | .inl p => n + UnitWall.Packed.slot p
  | .inr i => i.val

theorem idOf_inj : Function.Injective (idOf (n:=n) (r:=r) (N:=N)) := by
  rintro (p|i) (q|j) e
  · exact congrArg Sum.inl (UnitWall.Packed.injective (Nat.add_left_cancel e))
  · simp only [idOf] at e; omega
  · simp only [idOf] at e; omega
  exact congrArg Sum.inr (Fin.ext e)

def span (f : X → ℕ) : List X → ℕ
  | [] => 0
  | x::l => max (f x+1) (span f l)

theorem below (f : X → ℕ) {x : X} {xs : List X} (h : x ∈ xs) : f x < span f xs := by
  induction xs with
  | nil => contradiction
  | cons y l ih =>
    rw [span]
    rcases List.mem_cons.mp h with e|m
    · subst y; omega
    have := ih m
    omega

theorem span_le (f : X → ℕ) {d : ℕ} {xs : List X} (h : ∀ x ∈ xs, f x < d) :
    span f xs ≤ d := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    rw [span]
    exact max_le (h y List.mem_cons_self) (ih fun x m => h x (List.mem_cons_of_mem _ m))

def sizeX (xs : List (Key n r N)) := span (fun p => idOf p.1) xs

def sizeY (xs : List (Key n r N)) := span Prod.snd xs

def address (w : ℕ) (x : Key n r N) := x.2 * w + idOf x.1

theorem address_lt {x : Key n r N} {w h : ℕ} (a : idOf x.1 < w) (b : x.2 < h) :
    address w x < h*w := by
  have := Nat.mul_le_mul_right w (show x.2+1 ≤ h from b)
  rw [Nat.succ_mul] at this
  unfold address
  omega

theorem address_inj {x y : Key n r N} {w : ℕ} (a : idOf x.1 < w)
    (b : idOf y.1 < w) (e : address w x = address w y) : x = y := by
  have eq : x.2 = y.2 := by
    rcases lt_trichotomy x.2 y.2 with lt|eq|lt
    · have u := address_lt a lt
      unfold address at *; omega
    · exact eq
    have u := address_lt b lt
    unfold address at *; omega
  rw [address,address,eq] at e
  exact Prod.ext (idOf_inj (Nat.add_left_cancel e)) eq

end UMP.UnitRoot.Flags
