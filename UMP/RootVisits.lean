import UMP.RootStackList

/-! # Recursive construction of a numerical stack with changing index types

The same level ID occurs on the high side of one panel and the low
side of its successor. A nested path is equivalent to such a family
of pairs, including the two source IDs and a prescribed central pair.
-/

namespace UMP.Root.UnitStep.Stack
open UMP.Profile

structure Tower (F U X J : Type) where
  S : Type
  T : Type
  M : Type
  d : Device J S T M
  grid : Grid J T U
  base : M → J → J → T → Prop
  chain : M → J → J → T → Prop
  rel : Matrix U U F → M → Prop
  load : Matrix U U F → (X → Bool) → M
  mask : M → X → Bool

namespace Tower
variable (F : Type) [Field F] [DecidableEq F] {U X Y J : Type}

def seed [DecidableEq X] (x : X → U) : Tower F U X X where
  S := Unit
  T := Unit
  M := X → Bool
  d := origin
  grid := seedGrid x
  base := Base
  chain := Base
  rel _ _ := True
  load _ := id
  mask := id

variable {F} in
def lift [Fintype Y] [DecidableEq Y] (b : Tower F U X Y)
    (k : ℕ) (x : Y → U) (y : J → U) (xs : List Y) : Tower F U X J where
  S := Registry Y b.S
  T := Path Y b.T
  M := Panel J Y F b.M
  d := b.d.rise xs
  grid := b.grid.add k x y
  base := Ground b.base
  chain m := Chain m.1 (b.chain m.2)
  rel := Reads b.rel x y
  load D a := (fun j i => D (x i) (y j),b.load D a)
  mask m := b.mask m.2

variable (R : ℕ → Type) [∀ j, DecidableEq (R j)] [∀ j, Fintype (R j)]
    (x : ∀ j, R j → U) (y : ∀ j, R (j+1) → U) (order : ∀ j, List (R j))

def build : (k : ℕ) → Tower F U (R 0) (R k)
  | 0 => seed F (x 0)
  | k+1 => (build k).lift k (x k) (y k) (order k)

variable {F} in
structure Rep (k : ℕ) (b : Tower F U (R 0) (R k))
    (i j : R k) (t : b.T) (h : ∀ l, l ≤ k → Fin 2 → R l) : Prop where
  lo : ∀ l (hl : l < k) u, b.grid.lo i j t l u = x l (h l hl.le u)
  hi : ∀ l (hl : l < k) u, b.grid.hi i j t l u = y l (h (l+1) hl u)
  src : ∀ m, b.base m i j t ↔ Base (b.mask m)
    (h 0 (Nat.zero_le k) 0) (h 0 (Nat.zero_le k) 1) ()
  pop : ∀ m, b.mask (b.d.commit m i j t) =
    erase (b.mask m) (h 0 (Nat.zero_le k) 0) (h 0 (Nat.zero_le k) 1)

omit [Field F] [DecidableEq F] [∀ j, Fintype (R j)] in
private theorem zero (i j : R 0) (t : (seed F (x 0)).T)
    (h : ∀ l, l ≤ 0 → Fin 2 → R l) (top : h 0 le_rfl = two i j) :
    Rep R x y 0 (seed F (x 0)) i j t h := by
  refine ⟨fun _ hl => False.elim (Nat.not_lt_zero _ hl),
    fun _ hl => False.elim (Nat.not_lt_zero _ hl),?_,?_⟩
  · intro m
    rw [top]
    rfl
  · intro m
    rw [top]
    rfl

private theorem step (k : ℕ) (b : Tower F U (R 0) (R k))
    (i j : R (k+1)) (e f : R k) (t : b.T) (h : ∀ l, l ≤ k+1 → Fin 2 → R l)
    (top : h (k+1) le_rfl = two i j) (mid : h k (Nat.le_succ k) = two e f)
    (rep : Rep R x y k b e f t (fun l hl => h l (hl.trans (Nat.le_succ k)))) :
    Rep R x y (k+1) (b.lift k (x k) (y k) (order k)) i j ((e,f),t) h := by
  refine ⟨?_,?_,fun m => rep.src m.2,fun m => rep.pop m.2⟩
  · intro l hl u
    by_cases e : l = k
    · subst l
      simp only [lift,Grid.add,↓reduceIte,Function.comp_apply,mid]
    · simpa only [lift,Grid.add,e,↓reduceIte] using rep.lo l (by omega) u
  · intro l hl u
    by_cases e : l = k
    · subst l
      simp only [lift,Grid.add,↓reduceIte,Function.comp_apply,top]
    · simpa only [lift,Grid.add,e,↓reduceIte] using rep.hi l (by omega) u

/-- Read a nested stack path. The source condition is independent of
the panel values, and committing the path clears exactly those two IDs. -/
theorem decode (k : ℕ) (i j : R k) (t : (build F R x y order k).T) :
    ∃ h : ∀ l, l ≤ k → Fin 2 → R l, h k le_rfl = two i j ∧
      Rep R x y k (build F R x y order k) i j t h := by
  induction k with
  | zero =>
    let h (l : ℕ) (hl : l ≤ 0) : Fin 2 → R l := (Nat.eq_zero_of_le_zero hl).symm ▸ two i j
    exact ⟨h,rfl,zero F R x y i j t h rfl⟩
  | succ k ih =>
    change Path (R k) (build F R x y order k).T at t
    obtain ⟨⟨e,f⟩,p⟩ := t
    obtain ⟨z,eq,rep⟩ := ih e f p
    let h (l : ℕ) (hl : l ≤ k+1) : Fin 2 → R l :=
      if he : l ≤ k then z l he else (show k+1 = l by omega) ▸ two i j
    have top : h (k+1) le_rfl = two i j := by simp [h]
    have mid : h k (Nat.le_succ k) = two e f := by simp [h,eq]
    refine ⟨h,top,step F R x y order k _ i j e f p h top mid ?_⟩
    have rest : (fun l hl => h l (Nat.le_trans hl (Nat.le_succ k))) = z := by
      funext l hl
      simp [h,hl]
    rwa [rest]

/-- Construct a path respecting shared IDs, without choosing a separate
ordering for the two appearances of an intermediate level. -/
theorem encode (k : ℕ) (i j : R k) (h : ∀ l, l ≤ k → Fin 2 → R l)
    (top : h k le_rfl = two i j) :
    ∃ t, Rep R x y k (build F R x y order k) i j t h := by
  induction k with
  | zero => exact ⟨(),zero F R x y i j () h top⟩
  | succ k ih =>
    let z (l : ℕ) (hl : l ≤ k) := h l (hl.trans (Nat.le_succ k))
    have mid : z k le_rfl = two (z k le_rfl 0) (z k le_rfl 1) := by
      funext u
      fin_cases u <;> rfl
    obtain ⟨p,rep⟩ := ih _ _ z mid
    exact ⟨_,step F R x y order k _ i j _ _ p h top mid rep⟩

end Tower
end UMP.Root.UnitStep.Stack
