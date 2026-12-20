import UMP.UnitRestorePrepare
import UMP.UnitRestoreFlush

/-! # Accumulation over the actually visited restoration panels

Failed preparations stop immediately. The same successful pivots produce
the factor lists and the ownership log. The last short panel uses its
actual inner length for the tensor product.
-/

namespace UMP.UnitRestore
open Panels.Exec.Buffering Panels.Exec
variable {I J F : Type} [Field F] [DecidableEq I] [DecidableEq F] {q k : ℕ}
variable (R : Rect.Seed F q k) (hq : 2 ≤ q) (xs : List I) (ys : List J)
    (ix : I → ℕ) (iy : J → ℕ)

private theorem width (fresh : List J) (M : Matrix I J F) (rs : List I)
    (us ts : List (Term I J F)) (l : PivotLog I J)
    (h : (directPrepare xs ys ix iy fresh M rs us).1 = some (ts,l)) :
    ts.length = us.length + rs.length := by
  induction rs generalizing us l with
  | nil =>
    simp [directPrepare] at h
    simp [h.1]
  | cons i is ih =>
    rw [directPrepare] at h
    dsimp only at h
    cases e : (seek (Buffering.read M us i) fresh).1 with
    | none => simp [e] at h
    | some j =>
      rw [e] at h
      simp only [Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at h
      obtain ⟨t,l',he,rfl,_⟩ := h
      have h' := ih _ l' he
      simp only [List.length_append,List.length_nil,List.length_cons] at h' ⊢
      omega

def chunk (fresh : List J) (rs : List I) (M : Matrix I J F) :
    Option (Matrix I J F × PivotLog I J) × ℕ :=
  let z := prepare xs ys ix iy fresh M rs []
  match z.1 with
  | none => (none,z.2+2)
  | some (ts,src) =>
    let a := flush R hq xs ys ix iy M ts
    (some (a.1,src),z.2+a.2+5)

theorem chunk_spec (fresh : List J) (rs : List I) (M : Matrix I J F)
    (hx : 0 < xs.length) (ht : xs.length ≤ ys.length) (hr : rs.length ≤ xs.length) :
    let z := chunk R hq xs ys ix iy fresh rs M
    let t := directChunk R hq xs ys ix iy fresh rs M
    z.1 = t.1 ∧ z.2 ≤ 13+256*(xs.length*ys.length)+96*t.2.1+3*t.2.2 := by
  obtain ⟨e,h⟩ := prepare_spec xs ys ix iy fresh M rs []
  simp only [chunk,directChunk,e]
  cases he : (directPrepare xs ys ix iy fresh M rs []).1 with
  | none =>
    dsimp only
    exact ⟨rfl,by omega⟩
  | some p =>
    obtain ⟨ts,l⟩ := p
    have size := width xs ys ix iy fresh M rs [] ts l he
    simp only [List.length_nil,zero_add] at size
    obtain ⟨eq,hh⟩ := flush_spec R hq xs ys ix iy M ts hx ht (size.trans_le hr)
    dsimp only
    rw [eq]
    exact ⟨rfl,by omega⟩

/-- A panel splits the row spine by a counted take/drop. Budget both
traversals with 12 units per visited row for reading a tagged index,
copying a node, decrementing the remaining width, and testing bounds.
Successful joins retain two references and a tag. -/
def panels (b : ℕ) (fresh : List J) :
    ℕ → List I → Matrix I J F → Option (Matrix I J F × PivotLog I J) × ℕ
  | 0,_,M => (some (M,.empty),4)
  | f+1,rs,M =>
    let s := chunk R hq xs ys ix iy fresh (rs.take b) M
    match s.1 with
    | none => (none,s.2+6+12*(rs.take b).length)
    | some z =>
      let a := panels b fresh f (rs.drop b) z.1
      (a.1.map (fun t => (t.1,PivotLog.or z.2 t.2)),
       s.2+15+24*(rs.take b).length+a.2)

theorem panels_spec (b : ℕ) (fresh : List J) (f : ℕ) (rs : List I) (M : Matrix I J F)
    (hx : 0 < xs.length) (ht : xs.length ≤ ys.length) (hr : rs.length ≤ xs.length) :
    let z := panels R hq xs ys ix iy b fresh f rs M
    let t := directPanels R hq xs ys ix iy b fresh f rs M
    z.1 = t.1 ∧ z.2 ≤ 4+f*(320*(xs.length*ys.length))+96*t.2.1+3*t.2.2 := by
  induction f generalizing rs M with
  | zero => simp [panels,directPanels]
  | succ f ih =>
    have h1 : (rs.take b).length ≤ xs.length := by rw [List.length_take]; omega
    obtain ⟨e,h⟩ := chunk_spec R hq xs ys ix iy fresh (rs.take b) M hx ht h1
    have h2 := Nat.le_mul_of_pos_right xs.length (hx.trans_le ht)
    dsimp only
    rw [panels,directPanels]
    dsimp only
    rw [e,Nat.succ_mul f]
    cases he : (directChunk R hq xs ys ix iy fresh (rs.take b) M).1 with
    | none =>
      dsimp only
      exact ⟨rfl,by omega⟩
    | some w =>
      obtain ⟨e',h'⟩ := ih (rs.drop b) w.1 (by rw [List.length_drop]; omega)
      dsimp only
      rw [e']
      exact ⟨rfl,by omega⟩

end UMP.UnitRestore
