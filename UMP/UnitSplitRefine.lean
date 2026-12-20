import UMP.UnitSplitStep

/-!
# Read back a representative for each of the two truth values
-/
namespace UMP.UnitCost.Split
variable {F : Type} [Field F] [DecidableEq F] {n r m q : ℕ}
    (A : PairMatrix F r n) (d : Test F)
open Finset

def choose : Code F Lookup ℕ :=
  let h : Code F Lookup Request := .both (.pipe .fst .fst) .snd
  let f : Code F Lookup Bool := .pipe h (probe d)
  let t : Code F Lookup (Names × Names) := .pipe .fst .snd
  let tab := Code.branch f (.pipe t .fst) (.pipe t .snd)
  .pipe (.both (.both tab (.pipe h previous)) .zero) .read

def divide : Code F Row Names :=
  let a := Code.both (scratch d true) (scratch d false)
  .pipe (.both .arg a) (.tab .pairs (choose d))

def fetch (w : Row) (y z : Names) (i : ℕ) :=
  get (if flag A d w.1 i then y else z) (get w.2 i)

def representative (w : Row) (i : ℕ) :=
  get (sweep A d (flag A d w.1 i) w n).1 (get w.2 i)

theorem choose_spec (w : Row) (y z : Names) (i : ℕ) :
    let u := (choose d).run A ((w,y,z),i)
    u.1 = fetch A d w y z i ∧ u.2 ≤ 55 := by
  cases h : flag A d w.1 i <;>
    simp [choose,Code.run,probe_run,h,previous,fetch,get]

theorem divide_spec (w : Row) :
    let z := (divide d).run A w
    z.1.size = n ∧ (∀ i : Fin n, get z.1 i.val = representative A d w i.val) ∧
      z.2 ≤ 20+150*n := by
  obtain ⟨a,c⟩ := scratch_spec A d true w
  obtain ⟨b,e⟩ := scratch_spec A d false w
  let x := (w,(sweep A d true w n).1,(sweep A d false w n).1)
  have price : (build n fun i => (choose d).run A (x,i)).2 ≤ 2+58*n := by
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ ∈ range n, (55+3) := sum_le_sum fun i _ =>
        Nat.add_le_add_right (choose_spec A d w _ _ i).2 3
      _ = _ := by simp [sum_const,smul_eq_mul,Nat.mul_comm]
  simp only [divide,Code.run,a,b]
  refine ⟨by simp [build],?_,?_⟩
  · intro i
    have h := (choose_spec A d w x.2.1 x.2.2 i.val).1
    unfold fetch at h
    unfold representative
    simp only [build,get,Array.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]
    cases t : flag A d w.1 i.val <;> simpa [t,x,get] using h
  · unfold x at price
    omega

end UMP.UnitCost.Split
