import UMP.UnitIndexHighest

/-! # One backwards pass over the selected tickets -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Traces
open HI.PhaseLink HI.PhaseLink.Reduced
variable {h l : ℕ} {b : Buffers ℕ} {a : Atlas (Node n r N)} {D : Bank n r N F}
    {xs : List (Ticket n r N)} {t : Table} {q : ID n r N}

def build (b : Buffers ℕ) : List (Ticket n r N) → Table × ℕ
  | [] => (Table.start b,2)
  | x::l =>
    let a := build b l
    match x with
    | .inl _ => (a.1,a.2+12)
    | .inr (q,k,_) =>
      let v := update A a.1 q k
      (v.1,a.2+v.2+12)

structure Ready (b : Buffers ℕ) (xs : List (Ticket n r N)) (z : Table × ℕ) : Prop where
  ok : Table.Valid b.1.size z.1
  room : z.1.left = b.2.size
  used : z.1.used ≤ xs.length
  out : ∀ q, z.1.get (page n r N) q = (tops xs).get (fun _ => 0) q
  fee : z.2 ≤ 2 + 212 * xs.length

theorem built (ok : Fit b xs) : Ready b xs (build A b xs) := by
  induction xs with
  | nil =>
    refine ⟨Table.initial b,rfl,le_rfl,?_,le_rfl⟩
    intro q
    simp [Table.get,build,Table.blank,tops,Scratch.empty_get]
  | cons x l ih =>
    obtain ⟨h,bound⟩ := ok
    rw [List.length_cons] at h
    have prev := ih ⟨by omega,fun x m => bound _ (List.mem_cons_of_mem _ m)⟩
    have used := prev.used
    have fee := prev.fee
    rcases x with i|⟨q,k,u⟩
    · simp only [build]
      refine ⟨prev.ok,prev.room,used.trans (Nat.le_succ _),?_,by simp only [List.length_cons]; omega⟩
      intro p
      rw [tops,prev.out]
    have room : (build A b l).1.used < (build A b l).1.left := by
      rw [prev.room]
      omega
    have small : (page n r N).addr q < b.1.size := bound _ List.mem_cons_self
    obtain ⟨good,sz,next,price,get⟩ := step A prev.ok room small k
    simp only [build]
    refine ⟨good,sz.trans prev.room,next.trans_le (Nat.succ_le_succ used),?_,by simp only [List.length_cons]; omega⟩
    intro p
    simp only [get,prev.out,tops,Scratch.write_get,Function.update_apply]

end Traces

end UMP.UnitCost.DirectIndex
