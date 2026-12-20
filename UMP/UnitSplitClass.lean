import UMP.UnitSplitRefine

/-!
# Invariant of the class names

Every name denotes a representative that has that same name. Agreement
of names is exactly agreement on the tests performed so far. The proof
does not require a decidability or computability assumption on the
specification relation.
-/
namespace UMP.UnitCost.Split
variable {F : Type} [Field F] [DecidableEq F] {n r m q : ℕ}
    (A : PairMatrix F r n) (d : Test F)

structure NamesFor (a : Names) (R : Fin n → Fin n → Prop) : Prop where
  size : a.size = n
  selected : ∀ i : Fin n, ∃ j : Fin n, get a i = j.val ∧ get a i = get a j
  classes : ∀ i j : Fin n, get a i = get a j ↔ R i j

variable {a : Names} {R : Fin n → Fin n → Prop}

theorem NamesFor.lt (ok : NamesFor a R) (i : Fin n) : get a i < n := by
  obtain ⟨j,e,_⟩ := ok.selected i
  exact e ▸ j.isLt

theorem written (w : Row) (b : Bool) (x : ℕ) (lt : x < n)
    (m : ℕ) (ltm : m ≤ n) (covered : ∃ j < m, target A d b w j = x) :
    ∃ j < m, get (sweep A d b w m).1 x = j ∧ target A d b w j = x := by
  induction m with
  | zero => simp at covered
  | succ m ih =>
    rw [(sweep_next A d b w m).1]
    by_cases e : target A d b w m = x
    · refine ⟨m,Nat.lt_succ_self _,?_,e⟩
      have h : x < (sweep A d b w m).1.size := lt.trans_eq (sweep_spec A d b w m).1.symm
      simp [get,e,Array.getElem?_setIfInBounds_self_of_lt h]
    · obtain ⟨j,v,eq⟩ := covered
      have t : j < m := lt_of_le_of_ne (Nat.le_of_lt_succ v) (fun h => e (h ▸ eq))
      obtain ⟨k,less,u,g⟩ := ih (by omega) ⟨j,t,eq⟩
      exact ⟨k,Nat.lt_succ_of_lt less,by simp [get,Array.getElem?_setIfInBounds_ne e];exact u,g⟩

theorem choose_same (w : Row) (x y : ℕ) (h : get w.2 x = get w.2 y)
    (f : flag A d w.1 x = flag A d w.1 y) :
    representative A d w x = representative A d w y := by rw [representative,h,f]; rfl

theorem belongs (i : ℕ) (ok : NamesFor a R) (x : Fin n) :
    ∃ y : Fin n, representative A d (i,a) x = y.val ∧ get a x = get a y ∧
      flag A d i x = flag A d i y := by
  have hx := ok.lt x
  obtain ⟨j,lt,e,same⟩ := written A d (i,a) (flag A d i x) (get a x) hx n le_rfl
    ⟨x.val,x.isLt,by simp [target]⟩
  refine ⟨⟨j,lt⟩,e,?_⟩
  simp only [target] at same
  split at same
  · exact ⟨same.symm,(by assumption : flag A d i j = flag A d i x).symm⟩
  · exact False.elim (hx.ne same.symm)

theorem refined (i : ℕ) (ok : NamesFor a R) :
    NamesFor ((divide d).run A (i,a)).1
      (fun x y => R x y ∧ flag A d i x = flag A d i y) := by
  obtain ⟨sz,val,_⟩ := divide_spec A d (i,a)
  refine ⟨sz,?_,?_⟩
  · intro x
    obtain ⟨y,e,h,f⟩ := belongs A d i ok x
    exact ⟨y,(val x).trans e,(val x).trans
      ((choose_same A d (i,a) x y h f).trans (val y).symm)⟩
  · intro x y
    rw [val,val,← ok.classes]
    constructor
    · intro eq
      obtain ⟨u,r1,a1,b1⟩ := belongs A d i ok x
      obtain ⟨v,r2,a2,b2⟩ := belongs A d i ok y
      have uv : u = v := Fin.ext (r1.symm.trans (eq.trans r2))
      subst v
      exact ⟨a1.trans a2.symm,b1.trans b2.symm⟩
    · exact fun ⟨h,f⟩ => choose_same A d (i,a) x y h f

end UMP.UnitCost.Split
