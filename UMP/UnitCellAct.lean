import UMP.UnitCellRequest

/-!
# A successful cell on the represented table

The inspection uses the fixed 200-unit cell budget. At a pivot 100
further units pay for the two lanes and the journal. A piece of the
action fee, isolated in Request.Covers, is replaced by its actual
component costs. The numerical factor 80 applies only to the scan and
kernel, including reads from the packed fallback.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open HI.Meter
variable {T : Stored.Packed F s Z} {m : Mem n r N F} {b : Buffers F} {u : Array Bool}

def act (e : Encoded F) (l : Live n r N F) (front : ℕ)
    (req : Request n r N) (w : Act (Site n r N)) : Scored (Live n r N F) (Site n r N) :=
  let rest := w.price - req.part w.pivot
  match w.pivot with
  | none => (.done {l with desk := w.desk},front+30+rest+req.idle)
  | some (d,k) =>
    let h := req.openJob A l.desk l.marks d
    let lane := if d.tipRow then l.lanes.1 else l.lanes.2
    let v := advance A e l.buf l.pos h.guard d k lane
    let z := paint A false h.marked h.reset
    (.done ⟨w.desk,v.1.2,v.1.1,z.1,Lanes.add l.lanes d,thin (d,k)::l.log,l.book⟩,
      front+30+rest+h.work+v.2+z.2+100)

theorem act_spec (rep : Image m.grid b) (init : m.grid.base = origin T N)
    (clear : Clear n r N u) {w : Act (Site n r N)} {req : Request n r N}
    (ok : req.Covers A m.desk u w) {front : ℕ} (test : front ≤ 170)
    (room : (applyAct m w).2 ≤ free (layout m b u)) :
    Linked T (layout m b u) (act A (encode s Z T) (layout m b u) front req w)
      (applyAct m w) := by
  have reserve := ok.reserve
  cases eq : w.pivot with
  | none =>
    have h := ok.miss eq
    rw [eq] at reserve
    simp only [act,applyAct,eq]
    refine ⟨.done (.state (m:={m with desk := w.desk}) rep init clear),?_,?_⟩
    · omega
    · exact Nat.le_add_right _ _
  | some p =>
    obtain ⟨d,k⟩ := p
    let lane := if d.tipRow then m.lanes.1 else m.lanes.2
    let y := m.grid.forward d k lane
    have space := At.left rep room
    simp only [applyAct,eq] at space
    change m.grid.cells.size + (w.price+300+80*y.2) ≤ b.2.size at space
    obtain ⟨hit,reset,le⟩ := ok.hit d k eq
    have z := advanced A rep init hit k lane (by change _ + y.2 ≤ _; omega)
    let nm : Mem n r N F := ⟨w.desk,y.1,Lanes.add m.lanes d,thin (d,k)::m.log,m.book⟩
    rw [eq] at reserve
    simp only [act,applyAct,eq,layout]
    rw [z.count]
    refine ⟨.done (.state (m:=nm) z.image (z.base.trans init) reset),?_,?_⟩
    · have fee := z.fee
      dsimp only [lane] at fee
      omega
    · have used := z.used
      dsimp only [lane] at used
      dsimp only [free,HI.Result.state]
      rw [z.space]
      dsimp only [lane]
      omega

end UMP.UnitCost.ProbeCell
