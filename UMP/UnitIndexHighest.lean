import UMP.UnitIndexPage
import UMP.UnitIndexAccess

/-! # Remembering only a child's highest occupied level -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Traces
open HI.PhaseLink HI.PhaseLink.Reduced
variable {h l : ℕ} {b : Buffers ℕ} {a : Atlas (Node n r N)} {D : Bank n r N F}
    {xs : List (Ticket n r N)} {t : Table} {q : ID n r N}

def update (t : Table) (q : ID n r N) (k : ℕ) :=
  let z := t.probe A (page n r N) q
  let test := Code.lt.run A (k,z.1)
  let v := if test.1 then z.1 else k
  let w := t.write A (page n r N) q v
  (w.1,z.2+test.2+w.2+16)

theorem step (ok : Table.Valid h t) (space : t.used < t.left)
    (lim : (page n r N).addr q < h) (k : ℕ) :
    let a := update A t q k
    Table.Valid h a.1 ∧ a.1.left = t.left ∧ a.1.used = t.used+1 ∧ a.2 ≤ 200 ∧
    ∀ p : ID n r N, a.1.get (page n r N) p =
      if p = q then max k (t.get (page n r N) q) else t.get (page n r N) p := by
  let d := page n r N
  let v := max k (t.get d q)
  have inside : d.addr q < t.room := lim.trans_eq ok.span.symm
  obtain ⟨pr,cp⟩ := Table.probe_spec A d t q
  obtain ⟨wr,cw⟩ := Table.write_spec A d t inside v
  obtain ⟨valid,next⟩ := Table.extend_spec ok space lim v
  have eq : (if (Code.lt.run A (k,(t.probe A d q).1)).1 then (t.probe A d q).1 else k) = v := by
    simp only [Code.run,pr,decide_eq_true_eq,v]
    split <;> omega
  have price : d.fee = 32 := rfl
  dsimp only [update]
  rw [eq,wr]
  refine ⟨valid,(Table.extent _ _ _).2,rfl,?_,?_⟩
  · change (t.probe A d q).2 + 1 + (t.write A d q v).2 + 16 ≤ 200
    omega
  intro p
  change (t.extend (d.addr q) v).raw (d.addr p) =
    if p = q then v else t.raw (d.addr p)
  rw [next]
  simp only [d,(page n r N).inj.eq_iff]

end Traces

end UMP.UnitCost.DirectIndex
