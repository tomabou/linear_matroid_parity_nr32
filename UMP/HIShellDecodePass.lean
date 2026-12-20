import UMP.HIShellDecodePhase
import UMP.HIShellDecodeForest
import UMP.RootVisitsRun
import UMP.HIRecordedPass

/-! # One logged pass, with an executable endpoint decoder -/
namespace UMP.HI.Face.Stair.Layout
open Finset Shell.Chain Root.UnitStep.Stack Augment

variable {I E W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a : ℕ} {L start tip : I → ℕ} {m : Menu I n}
    {g : Fin n → I} {s : Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}

/-- Table, ordered bands, central scan and output all use the same physical ID. -/
def bandPass [Zero E] (B : Table I E F r) (x : I → Selection n → E)
    (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (s : Selection n) (Z : Finset (Fin r)) : Logged.Pass n r :=
  let b := bandStack F L m start tip a Z
  ⟨_,_,_,_,inferInstance,b.d,centralPairs L m start tip a Z,
    b.load (table B x L m) fun _ => true,readStack s a b⟩

variable {B : Table I (W → F) F r} {x : I → Selection n → W → F}

/-- The same run supplies all success positions, the final failure,
the output read from the stack, and the visits charged for that sweep. -/
theorem bandPass_of_addresses (h : Completed A s Z) (ha : Admissible A)
    (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup)
    (c : Contracts B g x h a) (law : Law B) (sp : Spans g m x F)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (bi : Complementary 1 (exterior tip) B)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (read : Unroll a (Batch a) (bandStack F L m start tip a Z) (centralPairs L m start tip a Z))
    (cover : Rolls start tip a (Batch a) (bandStack F L m start tip a Z)
      (centralPairs L m start tip a Z)) :
    Logged.Certified h a (bandPass B x L m start tip a s Z).run := by
  obtain ⟨visits,_,w,path,_,stop⟩ := decoded_phase ok nd law cap bits grade bi
    (batch_card a) read cover (bandSound cap) x s
  exact ⟨I,W → F,_,_,_,_,B,g,m,x,w,c,law,sp,path.run,stop,
    visits.trans (admissible_bill cap ha h.independent P Q Z)⟩

end UMP.HI.Face.Stair.Layout
