import UMP.HIShellDecodeBuilt
import UMP.HIReducedColumnTrim
import UMP.HIReducedColumnHeight

/-! # Assemble a pass from the real groups and the cutoff forests

The order is an input to the numeric sweep. The noncomputable report
here specifies what an implementation using the actual contacts has
to produce. It need not enumerate all possible cofactor supports.
-/
namespace UMP.HI.Face.Stair.Layout

open Finset
variable {I W X F : Type} {n : ℕ} [Field F] {L : I → ℕ}
    {T : ∀ i, Fin (L i) → Forest W X F n} {U : Selection n} {b : ℕ} {i : I}

/-- Keep the native equality on the groups when choosing the sweep order. -/
abbrev imposed {I : Type} [d : DecidableEq I] (o : LinearOrder I) : LinearOrder I :=
  { o with
    toDecidableEq := d
    compare_eq_compareOfLessAndEq := by
      have eq : d = o.toDecidableEq := Subsingleton.elim _ _
      subst d
      exact o.compare_eq_compareOfLessAndEq }

def Footprint.trimmed (p : Footprint T U b i) : Footprint (trim T) U b i where
  buds := p.buds
  place := p.place
  coord := p.coord
  active k := p.active ⟨k.val,k.isLt.trans_le (extent_le T i)⟩

theorem extent_stop [DecidableEq I] {g : Fin n → I} {x : I → Selection n → W → F}
    (sp : Spans g (generate T) x F) (i : I) (R : Selection n)
    (sub : R ⊆ block g i) (gt : extent T i < R.card) : x i R = 0 := by
  have mem := sp i R sub (Nat.zero_le _ |>.trans_lt gt)
  have empty : {z | ∃ S ∈ generate T i R.card,
      S ⊆ block g i ∧ S.card = R.card ∧ x i S = z} = ∅ := by
    ext z
    exact iff_of_false (fun ⟨S,hS,_⟩ => (not_le.mpr gt) (extent_of_mem T hS)) (by simp)
  rwa [empty,Submodule.span_empty,Submodule.mem_bot] at mem

end UMP.HI.Face.Stair.Layout

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Face.Stair Face.Stair.Layout
set_option synthInstance.maxSize 1024
variable {F X : Type} [Field F] [DecidableEq F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}

/-- Reference value at the actual recorded pivots. Only the trimmed
extent is used to allocate the physical table. -/
noncomputable def Contacts.reportPass (c : Contacts h t j ps)
    (order : LinearOrder (ShellGroup s Z t j))
    (T : ∀ i, Fin (cutoff c i) → Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n) :
    Logged.Pass n r :=
  letI := imposed order
  bandPass ((ports c).matrix (gradedForm s Z t j ps)) (groupColumn s Z t j ps)
    (extent T) (generate (trim T)) (ports c).start (tipBit s Z t j) j s Z

theorem Contacts.assembled (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (contracts : Contracts ((ports c).matrix (gradedForm s Z t j ps))
      (groupOf s Z t j) (groupColumn s Z t j ps) h j)
    (order : LinearOrder (ShellGroup s Z t j))
    {T : ∀ i, Fin (cutoff c i) → Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n}
    (build : Built T (groupOf s Z t j) (groupColumn s Z t j ps))
    (rows : ∀ i, Footprint T (Face.Stair.part (groupOf s Z t j) s i) (tipBit s Z t j i) i)
    (cols : ∀ i, Footprint T (Face.Stair.part (groupOf s Z t j) (univ \ s) i)
      (1-tipBit s Z t j i) i) :
    Logged.Assembled h j (c.reportPass order T) := by
  obtain ⟨law,grade,bi⟩ := ports_law c
  have ht := trim_built T build
  have cap := c.menu_cap levels ht (trim_last T)
  have stop := extent_stop (c.cutoff_spans levels build)
  exact ⟨ShellGroup s Z t j,Node n r N ⊕ Node n r N,X,_,imposed order,_,
    _,groupOf s Z t j,groupColumn s Z t j ps,extent T,(ports c).start,tipBit s Z t j,
    trim T,rfl,contracts,law,cap,tipBit_le,grade,bi,ht,stop,trim_last T,c.src.group_count,
    ⟨fun i => (rows i).trimmed⟩,⟨fun i => (cols i).trimmed⟩⟩

end UMP.HI.PhaseLink.Reduced
