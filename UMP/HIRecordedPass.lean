import UMP.HIRecordedTrace
import UMP.HICoordHistory
import UMP.RootStackList

/-!
# One opening, one root sweep on a hit, one terminal dictionary update

A builder is supplied with the actual frozen state and recorded pivots.
Its stack types may depend on that input. The root sweep, success count
and visit count are fixed here. No list of intermediate gains is required
at run time. The builder and its correctness remain parameters.
-/

namespace UMP.HI.Face.Stair.Logged
open Dictionary Augment Reverse Layers Root.UnitStep

variable {F : Type} [Field F] {n r a : ℕ} {s : Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n}

/-- Existentially package runtime types without fixing panel sizes across phases. -/
structure Pass (n r : ℕ) where
  R : Type
  S : Type
  T : Type
  M : Type
  eqR : DecidableEq R
  device : Stack.Device R S T M
  targets : List (R × R)
  load : M
  read : List (Stack.Path R T) → M → Selection n × Finset (Fin r)

structure Outcome (n r : ℕ) where
  last : Selection n
  active : Finset (Fin r)
  gains : ℕ
  visits : ℕ

def Pass.run (p : Pass n r) : Outcome n r :=
  letI := p.eqR
  let z := Stack.phase p.device p.targets p.load
  let endpt := p.read z.pivots z.table
  ⟨endpt.1,endpt.2,z.pivots.length,z.visits⟩

abbrev Name (n r : ℕ) := Vertex n r (2*n+r+1)

abbrev Builder (F : Type) (n r : ℕ) :=
  Selection n → Finset (Fin r) → ℕ → State (Name n r) F →
    List (Frozen.Pivot (Name n r)) → Pass n r

structure End (F : Type) (n r : ℕ) extends Outcome n r where
  data : Stored.Packed F last active
  tests : ℕ
  records : ℕ

variable [DecidableEq F]

def compressedPhase (make : Builder F n r) (T : Stored.Packed F s Z) (a : ℕ) :
    End F n r :=
  let z := scheduleLog T (2*n+r) (a+1)
  match z.1 with
  | .done (_,ds) => ⟨⟨s,Z,0,0⟩,T,z.2,ds.length⟩
  | .hit (t,ds) j _ _ =>
    let p := make s Z j t (ds.map Step2.pivot)
    let u := p.run
    ⟨u,Stored.exchange u.last u.active T,z.2,ds.length⟩

omit [DecidableEq F] in
/-- Local obligations for the decoded output of one actual root sweep.
These conditions contain neither a route nor an optimality hypothesis. -/
def Certified (h : Completed A s Z) (a : ℕ) (z : Outcome n r) : Prop :=
  ∃ (I E : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : AddCommGroup E) (_ : Module F E)
      (B : Table I E F r) (g : Fin n → I) (m : Menu I n)
      (x : I → Selection n → E) (w : Tape I n),
    Contracts B g x h a ∧ Law B ∧ Spans g m x F ∧
    History B g m x Z a s z.gains z.last z.active w ∧
    (¬ ∃ u Y v, Trial B g m x w Z a s z.last z.active u Y v) ∧
    z.visits ≤ 324*(2*n)*r

omit [DecidableEq F] in
def Closed (h : Completed A s Z) (a : ℕ) (z : Outcome n r) : Prop :=
  PivotOK h z.last z.active ∧ distance s z.last = z.gains*(2*a+1) ∧
    z.gains*(2*a+2) ≤ r ∧ z.visits ≤ 324*(2*n)*r ∧
    ∃ l : List (Selection n), l.length = z.gains ∧ Segment A s (a+1) (l,z.last) ∧
      ∀ tail q, lengths s (l ++ tail) q =
        if tail.length < q ∧ q ≤ tail.length + z.gains then 2*a+1 else lengths z.last tail q

omit [DecidableEq F] in
theorem Certified.close {h : Completed A s Z} {z : Outcome n r}
    (c : Certified h a z) (rd : Ready A a s) : Closed h a z := by
  obtain ⟨I,E,eqI,fI,ad,module,B,g,m,x,w,con,law,sp,hist,stop,cost⟩ := c
  obtain ⟨pivot,_,dist,_,l,len,seg,idx⟩ := hist.close rd con law sp stop
  have width := (hist.panel rd con).2.2.2.2
  exact ⟨pivot,dist,width,cost,l,len,seg,idx⟩

end UMP.HI.Face.Stair.Logged
