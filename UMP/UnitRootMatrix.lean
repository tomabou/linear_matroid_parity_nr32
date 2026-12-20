import UMP.UnitRootSurface

/-! # Forced links, matrix entries and both endpoint maps -/
namespace UMP.UnitRoot
open UnitWall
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
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}
open Stream.Bands
variable {z : Token n r N}
open Shell.Chain Matrix

def site (B : Catalog n r N F) (j : ℕ) (z : Token n r N) (high : Bool) : Site n r N :=
  let k := origin B j z.1 + z.2.1
  if 2*j+1-k ≤ k+1 then
    if high then .inr (.inl z) else .inl z
  else if high then .inl z else .inr (.inl z)

def bottom (B : Catalog n r N F) (U : Book n r N) (j : ℕ) :
    (i : ℕ) → Number U i → Site n r N
  | 0, z => .inr (.inr (fetch U 0 z))
  | i+1, z => site B j (fetch U (i+1) z).1 false

def upper (B : Catalog n r N F) (U : Book n r N) (j i : ℕ) (z : Number U (i+1)) :=
  let q := fetch U (i+1) z
  site B j q.1 (!q.2)

def bottomRef (o : WallOutput s Z t j) : (i : ℕ) → Levels o i → Vertex o := Layout.low
def upperRef (o : WallOutput s Z t j) : (i : ℕ) → Levels o (i+1) → Vertex o := Layout.high

namespace Linked
variable (v : Linked h t j ps B D o)
include v

theorem later_eq (u : Vertex o) :
    later (fun p => p.2.1) (v.castSite u) = later (fun p => p.2.1) (locate o.vector u) := by
  rcases u with p|p|i <;> rfl

theorem forced_eq (u w : Vertex o) :
    forced Prod.fst (fun p => p.2.1) (v.castSite u) (v.castSite w) =
      forced Prod.fst (fun p => p.2.1) (locate o.vector u) (locate o.vector w) := by
  rcases u with p|p|i <;> rcases w with q|q|k <;> try rfl
  change decide (v.name q.1 = v.name p.1 ∧ offset q + 1 = offset p) =
    decide (q.1 = p.1 ∧ offset q + 1 = offset p)
  simp [v.inj.eq_iff]

theorem static_eq (u w : Vertex o) :
    small B D j (v.address u) (v.address w) =
      (readPorts s Z t j).matrix (gradedForm s Z t j ps) (contact u) (contact w) := by
  rw [small,of_apply,product_form,v.probe_eq,v.probe_eq,v.signed_eq]
  rfl

theorem cell_eq (u w : Vertex o) :
    matrix B D j (v.castSite u) (v.castSite w) = truth o ps u w := by
  simp only [matrix,truth,Layout.table,submatrix_apply,full,expanded,of_apply,
    v.later_eq,v.forced_eq]
  split
  · rfl
  split
  · rfl
  exact v.static_eq u w

theorem site_eq (p : Item o) (b : Bool) :
    site B j (v.encode p) b = v.castSite (port (startOf s Z t j) j p b) := by
  simp only [site,encode,v.origin_eq,Layout.port,startOf,offset]
  split <;> split <;> rfl

theorem bottom_eq (i) (z) :
    bottom B (book B D j Z) j i z = v.castSite (bottomRef o i (v.equiv i z)) := by
  cases i with
  | zero =>
    rw [bottom,v.index_eq]
    rfl
  | succ l =>
    rw [bottom,v.index_eq]
    exact v.site_eq _ false

theorem upper_eq (i) (z) :
    upper B (book B D j Z) j i z = v.castSite (upperRef o i (v.equiv (i+1) z)) := by
  unfold upper
  rw [v.index_eq]
  exact v.site_eq _ _

end Linked
end UMP.UnitRoot
