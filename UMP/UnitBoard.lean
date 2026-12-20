import UMP.UnitArcs
import UMP.UnitRanks
import UMP.UnitFoldBook

/-!
# Physical positions and grades

The two real positions for each ticket share the same cached array.
Both special slots have the visible helper name, but only the test
slot uses the missing port key.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}

@[macro_inline] def loadAt {X : Type} (l : List X) (d : X) (m : ℕ) :=
  let a := l.toArray
  fun i : Fin m => a[i.val]?.getD d

theorem loadAt_eq {X Y : Type} {l : List X} {f : X → Y} {xs : List Y}
    (eq : l.map f = xs) (d : X) (i : Fin xs.length) :
    loadAt l d _ i ∈ l ∧ f (loadAt l d _ i) = xs.get i := by
  have hi : i.val < l.length := by simpa [← eq] using i.isLt
  have a : loadAt l d _ i = l[i.val] := by simp [loadAt,List.getElem?_eq_getElem hi]
  rw [a]
  refine ⟨List.getElem_mem _,?_⟩
  subst xs; simp

@[macro_inline] def read (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (m : ℕ) :=
  loadAt (tickets B D p) (.inr (p,0,none)) m

def name (f : Fin m → Ticket n r N) : Position m → Tag n r N
  | .inl i => label (f i) false
  | .inr (.inl i) => label (f i) true
  | .inr (.inr _) => .helper

def code (f : Fin m → Ticket n r N) (x : Position m) :=
  if x = Probe.test _ then none else some (name f x)

def gradeAt (B : Catalog n r N F) (p : ID n r N) (f : Fin m → Ticket n r N) (k : ℕ)
    (x : Position m) :=
  if x = Probe.test _ then 2*p.1+1-((B.info p).start+k) else level B p (name f x)

namespace Here

variable {x' y' : Join.PointAt s Z t j (B.atlas.set p) prev} {z : Tag n r N}
variable (w : Here h t j ps B D p prev)
include w

theorem width :
    (tickets B D p).length = (Records.table s Z t j (B.atlas.set p) prev).length := by
  rw [← w.table,List.length_map]

theorem atIndex (i : Fin (Records.table s Z t j (B.atlas.set p) prev).length) :
    read B D p _ i ∈ tickets B D p ∧
    explain s Z t j (B.atlas.set p) prev B.atlas D (read B D p _ i) =
      (Records.table s Z t j (B.atlas.set p) prev).get i :=
  loadAt_eq w.table _ i

theorem present (x : Join.PointAt s Z t j (B.atlas.set p) prev) :
    Present B D p s Z t j prev (name (read B D p _) x) := by
  rcases x with i|i|b
  · exact (w.at_ticket (w.atIndex i).1 false).1
  · exact (w.at_ticket (w.atIndex i).1 true).1
  exact helper_present

theorem point (x : Join.PointAt s Z t j (B.atlas.set p) prev) :
    Tag.see B.atlas D (name (read B D p _) x) =
      Visible.ofPos (Records.table s Z t j (B.atlas.set p) prev) x := by
  rcases x with i|i|b
  · rw [name,Visible.ofPos,← (w.atIndex i).2]; exact see_label _ _
  · rw [name,Visible.ofPos,← (w.atIndex i).2]; exact see_label _ _
  rfl

theorem cell (nT : x' ≠ Probe.test _) (k : ℕ) :
    denotes s Z t j (B.atlas.set p) prev B.atlas D (name (read B D p _) x') =
      Join.cell s Z t j (B.atlas.set p) prev k x' := by
  rcases x' with i|i|(_|_)
  · rw [name,(w.at_ticket (w.atIndex i).1 false).2,(w.atIndex i).2]; rfl
  · rw [name,(w.at_ticket (w.atIndex i).1 true).2,(w.atIndex i).2]; rfl
  · rfl
  exact (nT rfl).elim

theorem levels (k : ℕ) :
    gradeAt B p (read B D p _) k =
      Records.Plan.recoveryGrade s Z t j (B.atlas.set p) k
        (Records.table s Z t j (B.atlas.set p) prev) := by
  funext x
  by_cases m : x = Probe.test _
  · subst x; rw [gradeAt,ite_eq_left rfl,w.start,← w.stamp]; rfl
  rw [gradeAt,ite_eq_right m,w.grade (w.present x).1,w.cell m k]
  exact Join.portAt_grade _

theorem key (x : Join.PointAt s Z t j (B.atlas.set p) prev) :
    (code (read B D p _) x).map (denotes s Z t j (B.atlas.set p) prev B.atlas D) =
      Join.portClass s Z t j (B.atlas.set p) prev x := by
  by_cases e : x = Probe.test _
  · simp [code,Join.portClass,e]
  simp [code,Join.portClass,e,w.cell e 0]

end Here
end UMP.UnitWall
