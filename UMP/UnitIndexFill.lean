import UMP.UnitIndexAccess
import UMP.UnitIndexOrder

/-! # Populating a directory and extracting the last occurrences -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


variable (d : Layout K) (f : X → K) (b : Buffers ℕ)

/-- Two traversals of the constant-size key are paid for on a step
even if the probe hits a previously written key. The value vector
is the original record stream in forward order. -/
def fill : List X → (Table × List X) × ℕ
  | [] => ((Table.start b,[]),2)
  | x::l =>
    let u := fill l
    let k := f x
    let q := Table.probe A d u.1.1 k
    let v := Table.write A d u.1.1 k (u.1.1.used+1)
    let add := Code.eq.run A (q.1,0)
    let keep := if add.1 then x::u.1.2 else u.1.2
    ((v.1,keep),u.2+q.2+v.2+add.2+20)

structure Fits (l : List X) : Prop where
  small : ∀ x ∈ l, d.addr (f x) < b.1.size
  space : l.length ≤ b.2.size

variable [DecidableEq K]

structure Done (l : List X) (z : (Table × List X) × ℕ) : Prop where
  ok : Table.Valid b.1.size z.1.1
  room : z.1.1.left = b.2.size
  used : z.1.1.used = l.length
  first : ∀ k, Table.get d z.1.1 k = number f l k
  last : z.1.2 = (UnitWall.unique f l).2
  charge : z.2 ≤ 2+(2*d.fee+140)*l.length

theorem complete {l : List X} (fits : Fits d f b l) : Done d f b l (fill A d f b l) := by
  induction l with
  | nil =>
    refine ⟨Table.initial b,rfl,rfl,?_,rfl,?_⟩
    · intro k
      simp [Table.get,fill,Table.blank,nil]
    · simp [fill]
  | cons x l ih =>
    have space := fits.space
    rw [List.length_cons] at space
    have prev := ih ⟨fun y m => fits.small y (List.mem_cons_of_mem _ m),by omega⟩
    let u := fill A d f b l
    have sm := fits.small x List.mem_cons_self
    have fit : u.1.1.used < u.1.1.left := by
      rw [show u.1.1.used = l.length from prev.used,show u.1.1.left = b.2.size from prev.room]
      exact space
    obtain ⟨good,next⟩ := Table.extend_spec prev.ok fit sm (u.1.1.used+1)
    obtain ⟨pr,cp⟩ := Table.probe_spec A d u.1.1 (f x)
    obtain ⟨wr,cw⟩ := Table.write_spec A d u.1.1 (x:=f x) (sm.trans_eq prev.ok.span.symm) (u.1.1.used+1)
    rw [fill]
    change Done _ _ _ _ (( (Table.write A d u.1.1 (f x) (u.1.1.used+1)).1, _ ),_)
    rw [wr]
    refine ⟨good,(Table.extent _ _ _).2.trans prev.room,congrArg Nat.succ prev.used,?_,?_,?_⟩
    · intro k
      dsimp only [Table.get]
      rw [next,cons]
      simp only [u,d.inj.eq_iff,prev.used]
      exact congrArg (fun a => if k = f x then l.length+1 else a) (prev.first k)
    · dsimp only [Code.run]
      rw [pr]
      simp only [u,prev.first,prev.last,decide_eq_true_eq,latest]
    · dsimp only [Code.run]
      have fee := prev.charge
      rw [List.length_cons,Nat.mul_add,Nat.mul_one]
      unfold u at cp cw
      omega

end UMP.UnitCost.DirectIndex
