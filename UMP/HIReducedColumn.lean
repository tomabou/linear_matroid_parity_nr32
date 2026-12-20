import UMP.HIReducedTipReport
import UMP.HIReducedFrameAll
import UMP.ShellBorderReindex

/-! # A named cofactor for an arbitrary local support

Only physical names within the given wall are indexed. No completion of the
support or exchange of the full dictionary is needed to define the column.
The two copies of a name in the output space are distinct.
-/

namespace UMP.HI.PhaseLink.Reduced
open Finset UMP.Shell.Contact UMP.Shell.Border

variable {V F : Type} [DecidableEq V] [Field F]

def inside (U H : Finset V) (base : V → Bool) (b : Bool) :=
  (U ∩ H).filter (fun z => base z = b)

namespace Named

variable (U : Finset V) (base : V → Bool) (g : Gate V)
    (l : List (Gate V)) (A : V → V → F) (showAt : V → Bool)

def balance :=
  (inside U g.H base g.b).card = (inside U g.H base (!g.b)).card + 1

def tag (b : Bool) (z : V) : V ⊕ V := if b then .inl z else .inr z

noncomputable def idx (h : balance U base g) :
    Option ↥(inside U g.H base (!g.b)) ≃ ↥(inside U g.H base g.b) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe]
    exact h.symm)

noncomputable def large (h : balance U base g) (k : Option ↥(inside U g.H base (!g.b))) :=
  (idx U base g h k).val

noncomputable def rect (h : balance U base g) :
    Matrix (Option ↥(inside U g.H base (!g.b))) ↥(inside U g.H base (!g.b)) F :=
  let T := Gate.mask l id id (Matrix.of A)
  Matrix.of fun k i => if g.b then T (large U base g h k) i.val else -T i.val (large U base g h k)

noncomputable def keep (h : balance U base g) (k : Option ↥(inside U g.H base (!g.b))) :=
  let z := large U base g h k
  Cuts.mark l g.b z && showAt z

noncomputable def read : V ⊕ V → F := by
  classical
  exact if ∀ q ∈ l, balance U base q then
    if h : balance U base g then
      scatter (rect U base g l A h) (keep U base g l showAt h)
        (tag g.b ∘ large U base g h)
    else 0
  else 0

theorem read_balance (nz : read U base g l A showAt ≠ 0) :
    balance U base g ∧ ∀ q ∈ l, balance U base q := by
  classical
  unfold read at nz
  split at nz
  · split at nz
    · exact ⟨by assumption,by assumption⟩
    · contradiction
  · contradiction

theorem read_support {x} (nz : read U base g l A showAt x ≠ 0) :
    ∃ z ∈ inside U g.H base g.b, x = tag g.b z ∧ Cuts.passes l g.b z ∧ showAt z = true := by
  classical
  obtain ⟨h,b⟩ := read_balance U base g l A showAt (fun e => nz (congrFun e x))
  simp only [read,ite_eq_left b,dite_eq_left h,scatter] at nz
  obtain ⟨k,_,m⟩ := exists_ne_zero_of_sum_ne_zero nz
  split at m
  · refine ⟨_,(idx U base g h k).property,by assumption,?_⟩
    unfold UMP.Shell.Border.visible UMP.Shell.Border.project at m
    split at m
    · rename_i b'
      exact ⟨(Cuts.mark_true _ _).mp (Bool.and_eq_true_iff.mp b').1,(Bool.and_eq_true_iff.mp b').2⟩
    · contradiction
  · contradiction

end Named

open Dictionary Config Cover Augment Peel Reverse
open scoped symmDiff

variable {n r N j : ℕ} {s v P : UMP.Selection n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {ps : List (Frozen.Pivot (Node n r N))}
    {H : Finset (Node n r N)}

def localSupport (Q : UMP.Selection n) (H : Finset (Node n r N)) :=
  Q.filter (fun e => ∃ d, Sum.inl (e,d) ∈ H)

noncomputable def localColumn (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Frozen.Pivot (Node n r N)))
    (H : Finset (Node n r N)) (P : UMP.Selection n) : Node n r N ⊕ Node n r N → F :=
  let u := s ∆ P
  let g := gate s Z t j u H
  Named.read (region s Z t j u) (setup s Z N).base g (Cuts.below g (cutOrder s Z t j u))
    (tightTable s Z t j ps) (visible s Z t j)

theorem localColumn_balance (nz : localColumn s Z t j ps H P ≠ 0) :
    let U := region s Z t j (s ∆ P)
    let b := (gate s Z t j (s ∆ P) H).b
    (inside U H (setup s Z N).base b).card = (inside U H (setup s Z N).base (!b)).card + 1 :=
  (Named.read_balance _ _ _ _ _ _ nz).1

theorem localColumn_support {x} (nz : localColumn s Z t j ps H P x ≠ 0) :
    let u := s ∆ P
    let g := gate s Z t j u H
    ∃ z ∈ inside (region s Z t j u) H (setup s Z N).base g.b, x = Named.tag g.b z ∧
      Cuts.passes (Cuts.below g (cutOrder s Z t j u)) g.b z ∧ visible s Z t j z = true :=
  Named.read_support _ _ _ _ _ _ nz

end UMP.HI.PhaseLink.Reduced
