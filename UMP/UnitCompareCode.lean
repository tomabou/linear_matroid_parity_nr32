import UMP.UnitModel

/-!
# The scalar comparator used by the stable merge of HI arm entries

Read a parent, its two numeric fields, and one retirement flag for each
endpoint. Compare in reverse lexicographic order, keeping input order if
all three fields agree. The program below compares scalar indices only.
-/
namespace UMP.UnitCost.Arrivals
open UnitSearch
variable {V F : Type} [Field F] [DecidableEq F] {r n : ℕ} (A : PairMatrix F r n)
    (g : Guide V) (ret : V → Bool)

abbrev Row := (ℕ × ℕ) × Bool
abbrev Pair := Row × Row

def load (x : V) : Row :=
  let i := g.parent x
  ((g.level i,g.stamp i),ret x)

def cmp : Code F Pair Bool :=
  let a : Code F Pair ℕ := .pipe (.pipe .fst .fst) .fst
  let b : Code F Pair ℕ := .pipe (.pipe .snd .fst) .fst
  let c : Code F Pair ℕ := .pipe (.pipe .fst .fst) .snd
  let d : Code F Pair ℕ := .pipe (.pipe .snd .fst) .snd
  let t : Code F Pair Bool := .branch (.pipe .fst .snd) (.bit true) (.pipe (.pipe .snd .snd) .flip)
  .branch (.pipe (.both b a) .lt) (.bit true)
    (.branch (.pipe (.both a b) .lt) (.bit false)
      (.branch (.pipe (.both d c) .lt) (.bit true)
        (.branch (.pipe (.both c d) .lt) (.bit false) t)))

theorem cmp_eval (a b c d : ℕ) (s t : Bool) :
    let z := cmp.run A (((a,c),s),((b,d),t))
    z.1 = ((decide (b < a) || (b == a && decide (d < c))) ||
      (!(decide (a < b) || (a == b && decide (c < d))) && (s || !t))) ∧ z.2 ≤ 65 := by
  rcases lt_trichotomy b a with e|e|e
  · simp [cmp,Code.run,e]
  · subst b
    rcases lt_trichotomy d c with e|e|e
    · simp [cmp,Code.run,e]
    · subst d; cases s <;> simp [cmp,Code.run]
    · simp [cmp,Code.run,e,not_lt.mpr e.le]
  · simp [cmp,Code.run,e,not_lt.mpr e.le,Ne.symm (ne_of_lt e)]

/-- The eight loads, their index checks and the two records of scalar
fields all fit in the remaining 75 units. -/
def compare (x y : V) :=
  let z := cmp.run A (load g ret x,load g ret y)
  (z.1,75+z.2)

theorem compare_spec (x y : V) :
    (compare A g ret x y).1 = precedes g ret x y ∧ (compare A g ret x y).2 ≤ 140 := by
  obtain ⟨eq,le⟩ := cmp_eval A (g.level (g.parent x)) (g.level (g.parent y))
    (g.stamp (g.parent x)) (g.stamp (g.parent y)) (ret x) (ret y)
  exact ⟨eq,Nat.add_le_add_left le 75⟩

theorem sorted_code (u : Arms V) :
    UnitOrder.stable (fun x y => (compare A g ret x y).1) 140 u.arr = sorted g ret u := by
  have f : (fun x y => (compare A g ret x y).1) = precedes g ret :=
    funext fun x => funext fun y => (compare_spec A g ret x y).1
  rw [f,sorted]

end UMP.UnitCost.Arrivals
