import UMP.UnitReceipt

/-! # Concatenation of the actual charges, including both loop guards -/
namespace UMP.UnitCost.Receipt
open UnitSearch UnitRoot UnitFirst
variable {F : Type} [Field F] [DecidableEq F] {r n q d : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (R : Rect.Seed F q d) (hq : 2 ≤ q)

def shorts (r n : ℕ) : ℕ → ℕ → Encoded F → Report (Encoded F)
  | _,0,x => (x,[(.control,1)])
  | i,f+1,x =>
    let a := frame R hq r n ((false,i+2),x)
    let z := shorts r n (i+1) f a.1.1
    (z.1,a.2 ++ ((.control,16)::z.2))

theorem shorts_eq (r n i f : ℕ) (x : Encoded F) :
    collapse (shorts R hq r n i f x) = Phased.sweep R hq r n i f x := by
  induction f generalizing i x with
  | zero => rfl
  | succ f ih =>
    rw [shorts,Phased.sweep_next]
    simp only [← ih,Phased.firstAt,← frame_eq,collapse,amount_append,amount_cons,Prod.mk.injEq,
      true_and]
    omega

def longs (r n : ℕ) : ℕ → ℕ → Encoded F → Report (Encoded F)
  | _,0,x => (x,[(.control,1)])
  | i,f+1,x =>
    let a := frame R hq r n ((true,0),x)
    if a.1.2 then (a.1.1,a.2 ++ [(.control,8)])
    else
      let z := longs r n (i+1) f a.1.1
      (z.1,a.2 ++ ((.control,9)::z.2))

theorem longs_eq (r n i f : ℕ) (x : Encoded F) :
    collapse (longs R hq r n i f x) = Phased.finish R hq r n i f x := by
  induction f generalizing i x with
  | zero => rfl
  | succ f ih =>
    rw [longs,Phased.finish_next]
    simp only [← ih,Phased.lastAt,← frame_eq,collapse]
    cases eq : (frame R hq r n ((true,0),x)).1.2 with
    | true =>
      simp only [ite_true,amount_append,amount_cons,amount_nil,Prod.mk.injEq,true_and]
      omega
    | false =>
      simp only [Bool.false_eq_true,ite_false,amount_append,amount_cons,Prod.mk.injEq,true_and]
      omega

def phases (r n : ℕ) (x : Phased.Start F) : Report (Array Bool) :=
  let a := shorts R hq r n 0 x.1 x.2
  let b := longs R hq r n 0 (r/2+1) a.1
  (b.1.1,a.2 ++ b.2 ++ [(.control,19)])

theorem phases_eq (r n : ℕ) (x : Phased.Start F) :
    collapse (phases R hq r n x) = Phased.exe R hq r n x := by
  simp only [Phased.exe,← shorts_eq,← longs_eq,phases,collapse,amount_append,amount_cons,
    amount_nil,Prod.mk.injEq,true_and]
  omega

end UMP.UnitCost.Receipt
