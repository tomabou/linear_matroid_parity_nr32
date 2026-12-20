import UMP.UnitSpaceProgram

/-! # The same uniform program works with dirty numerical scratch -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Root.UnitStep.Stack

omit [Field F] [DecidableEq F] in
/-- Exact sizes suffice. The witness here only establishes that the
storage condition is inhabited. Execution does not construct it. -/
theorem room_exists (n r m : ℕ) (x : F) :
    ∃ b : Buffers F, Room n r m b ∧
      b.1.size = width n r (2*n+r) * width n r (2*n+r) ∧ b.2.size = slots n r m := by
  let w := width n r (2*n+r)
  refine ⟨(Array.replicate (w*w) 0,Array.replicate (slots n r m) (0,x)),?_,?_,?_⟩
  · constructor <;> simp [Sized,w]
  · simp [w]
  · simp

/-- In addition to the scalar theorem, an explicit two-array
implementation of the changing HI grid works for any old contents.
The directory is addressed by two site IDs and never bulk-cleared.
The packed entry area needs only a constant multiple of the input
size. This is a bound on the numerical grid, not total program space. -/
theorem uniform (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ) (he : 0 < ε) :
    ∃ (q d : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q d)
      (L : UnitAlphabet.Letters F (Fintype.card F)) (K : ℝ), 0 < K ∧
      ∀ r n : ℕ, ∀ A : PairMatrix F r n, Admissible A →
        let p := Complete.program L R hq
        Solves p A K ε ∧ ∀ b : Buffers F, Room n r (Fintype.card F) b →
          let z := run A R hq L b
          z.1 = (p.run A ()).1 ∧ z.2 ≤ (p.run A ()).2 ∧ z.1.size = n ∧
            Optimal A (selected n z.1) ∧ (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  obtain ⟨q,d,hq,R,C,pos,rate⟩ := rate_exists F (half_pos he)
  let L := UnitAlphabet.Letters.fixed (F:=F)
  obtain ⟨K,hK,h⟩ := Complete.uniform L rate pos he
  refine ⟨q,d,hq,R,L,K,hK,?_⟩
  intro r n A ad p
  refine ⟨h r n A ad,?_⟩
  intro b room z
  obtain ⟨size,opt,cost⟩ := h r n A ad
  obtain ⟨out,le⟩ := room.execution A R hq L rate pos he ad
  refine ⟨out,le,?_,?_,(Nat.cast_le.mpr le).trans cost⟩
  · exact (congrArg Array.size out).trans size
  · change Optimal A (selected n (run A R hq L b).1)
    rw [out]
    exact opt

end UMP.UnitCost.ProbeCell
