import UMP.UnitColumnImage

/-! # Appending a checked entry and linking the first occurrence only -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

variable {b : Space F} {c : UnitColumn F} {z : Column F} {i : ℕ}

def store (h : ℕ) (z : Column F) (i : ℕ) (x : F) : Column F × ℕ :=
  let seen := get A h z i
  let ks := if seen.1.isSome then z.keys else i::z.keys
  let p := (cells (F:=F) (.pair .flag .field)).put z.buf ((i,z.used),z.used,i,true,x)
  let a := Code.inc.run A z.used
  (⟨a.1,p.1,ks⟩,seen.2+p.2+a.2+10)

omit [Field F] [DecidableEq F] in
theorem inserted (c : UnitColumn F) (i : ℕ) (x : F) (j : ℕ) :
    (c.insert i x).read j = if i = j then some x else c.read j := by
  change (c.insert i x)[j]? = if i = j then some x else c[j]?
  simp only [UnitColumn.getElem?_insert,beq_iff_eq]

theorem store_eq (old : Holds h c z) (lt : i < h) (x : F)
    (fit : z.used < z.buf.2.size) :
    let q := store A h z i x
    Holds h (c.insert i x) q.1 ∧ q.1.buf.2.size = z.buf.2.size ∧
      q.1.used = z.used+1 ∧ q.2 ≤ 48 := by
  obtain ⟨e,w⟩ := get_eq A old i
  obtain ⟨s,ok,sz,items⟩ := old.image
  have good : s.size < z.buf.2.size := sz.trans_lt fit
  have packed := ok.put Fin.val_injective good ⟨i,lt⟩ (true,x)
  have same : put z.buf i s.size (true,x) = (store A h z i x).1.buf := by
    rw [sz]
    rfl
  rw [show (⟨i,lt⟩ : Fin h).val = i from rfl,same] at packed
  refine ⟨⟨?_,?_,s.write ⟨i,lt⟩ (true,x),packed,?_,?_⟩,?_,rfl,?_⟩
  · change (if (get A h z i).1.isSome then z.keys else i::z.keys) =
      if (c.read i).isSome then c.keys else i::c.keys
    rw [e,old.keys]
  · intro j hi
    rw [inserted,ite_eq_right (by omega),old.off j hi]
  · exact congrArg Nat.succ sz
  · intro j
    rw [Scratch.write_get,inserted]
    by_cases eq : (⟨i,lt⟩ : Fin h) = j
    · subst j; simp [decode]
    · rw [Function.update_of_ne (Ne.symm eq),ite_eq_right (mt Fin.ext eq),items]
  · simp [store,Sparse.cells,Local.put]
  · change (get A h z i).2+13+1+10 ≤ 48
    omega

end UMP.UnitCost.Columns
