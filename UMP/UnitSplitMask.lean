import UMP.UnitSplitRows

/-!
# Marking the fixed points and enumerating them in input order

Each equivalence class has exactly one fixed point. The existing
position builder computes both the forward order and the inverse map.
-/
namespace UMP.UnitCost.Split
variable {F : Type} [Field F] [DecidableEq F] {n r m q : ℕ}
    (A : PairMatrix F r n) (L : UnitAlphabet.Letters F q)
open Dedup
open Positions

structure Marks (A : PairMatrix F r n) (b : Array Bool) : Prop where
  size : b.size = n
  covers : ∀ x, ∃ y : Fin n, b[y.val]?.getD false = true ∧ word A y = word A x
  unique : ∀ x y : Fin n, b[x.val]?.getD false = true → b[y.val]?.getD false = true →
    word A x = word A y → x = y

def fixed : Code F (Names × ℕ) Bool :=
  .pipe (.both (.pipe (.both .arg .zero) .read) .snd) .eq

def mark : Code F Names (Array Bool) := .tab .pairs fixed

def mask : Code F Unit (Array Bool) := .pipe (grouping L) mark

def directory : Code F Unit State := .pipe (mask L) compact

theorem marked (a : Names) (x : Fin n) :
    ((mark.run A a).1[x.val]?.getD false = true) ↔ get a x.val = x.val := by
  simp [mark,fixed,Code.run,build,x.isLt,get]
  exact decide_eq_true_iff

theorem mark_spec {a : Names} (ok : NamesFor a (fun x y => word A x = word A y)) :
    let z := mark.run A a
    Marks A z.1 ∧ z.2 = 3 + 13*n := by
  refine ⟨⟨by simp [mark,Code.run,build],?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,e,f⟩ := ok.selected x
    exact ⟨y,(marked A a y).2 (f.symm.trans e),((ok.classes x y).1 f).symm⟩
  · intro x y hx hy e
    exact Fin.ext (((marked A a x).1 hx).symm.trans (((ok.classes x y).2 e).trans
      ((marked A a y).1 hy)))
  · simp [mark,fixed,Code.run,build,Finset.sum_const,smul_eq_mul]
    omega

theorem mask_spec :
    let z := (mask L).run A ()
    Marks A z.1 ∧ z.2 ≤ 10+17*n+perRow q n*r := by
  obtain ⟨g,c⟩ := grouping_spec A L
  obtain ⟨ok,m⟩ := mark_spec A g
  simp only [mask,Code.run]
  exact ⟨ok,by omega⟩

def indicators := ((mask L).run A ()).1
def index := ((directory L).run A ()).1

theorem directory_spec :
    Marks A (indicators A L) ∧ Valid (indicators A L) n (index A L) ∧
      ((directory L).run A ()).2 ≤ 32+106*n+perRow q n*r := by
  obtain ⟨h,t⟩ := mask_spec A L
  obtain ⟨v,b⟩ := compact_spec A ((mask L).run A ()).1
  rw [h.size] at v b
  exact ⟨h,v,by simp only [directory,Code.run]; omega⟩

end UMP.UnitCost.Split
