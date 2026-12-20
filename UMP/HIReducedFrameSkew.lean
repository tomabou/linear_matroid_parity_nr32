import UMP.HIReducedFrameMask
import UMP.HICutContractSkew

/-! # All support sizes on the same reduced table -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 512
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {I : Type} [Fintype I] [DecidableEq I] {h : Completed A s Z}
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

open Face.Stair.Direct
open scoped symmDiff

def rowName (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) (W : Finset (Fin r)) :=
  let qs := survivors (setup s Z N) t j ps
  let E := names (embed n r (N+1)) qs
  fun (i : ↥(removed s v Z W) ⊕ Fin qs.length) =>
    E (Sum.elim (fun i => old i.val) (fun l => extra (l,side qs l)) i)

def colName (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) :=
  let qs := survivors (setup s Z N) t j ps
  let E := names (embed n r (N+1)) qs
  fun (q : Fresh s v ⊕ Fin qs.length) =>
    E (Sum.elim (fun i => Sum.inl (name i)) (fun l => extra (l,!(side qs l))) q)

def rect (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) (W : Finset (Fin r)) :=
  Matrix.of fun i q => masked s Z t j ps v
    (rowName s Z t j ps v W i) (colName s Z t j ps v q)

theorem Source.reindex (src : Source h t j ps)
    (e : ↥(removed s v Z W) ≃ Fresh s v) :
    let qs := survivors (setup s Z N) t j ps
    let L := place src.injective (Dictionary.view e (side qs))
    (skew (rect s Z t j ps v W)).det ≠ 0 ↔
      (L.minor (masked s Z t j ps v)).det ≠ 0 := by
  intro qs L
  let p := Equiv.sumCongr (Equiv.refl (↥(removed s v Z W) ⊕ Fin qs.length))
    (Equiv.sumCongr e (Equiv.refl (Fin qs.length)))
  have eq : (skew (rect s Z t j ps v W)).submatrix p p =
      skew (L.minor (masked s Z t j ps v)) := by
    ext i q
    rcases i with _|(_|_) <;> rcases q with _|(_|_) <;> rfl
  rw [← Matrix.det_submatrix_equiv_self p,eq,skew_square]

theorem rect_dimension (h : Completed A s Z) (sub : W ⊆ Z)
    (nz : (skew (rect s Z t j ps v W)).det ≠ 0) : 2*v.card + W.card = r := by
  have eq := skew_card nz
  rw [Fintype.card_sum,Fintype.card_sum] at eq
  exact (dimensions h sub).mp (Nat.add_right_cancel eq)

theorem Source.assess (src : Source h t j ps)
    (sub : W ⊆ Z) (size : (Z \ W).card = 2*a)
    (dist : distance s v = a*(2*j+1)) :
    PivotOK h v W ↔ (skew (rect s Z t j ps v W)).det ≠ 0 := by
  rw [pivot_iff h,and_iff_right sub]
  have agree (dim : 2*v.card + W.card = r) :
      Completed A v W ↔ (skew (rect s Z t j ps v W)).det ≠ 0 := by
    have cnt : v.card = s.card + a := by
      rw [card_sdiff_of_subset sub] at size
      have := card_le_card sub
      have := h.2
      omega
    let e := Fintype.equivOfCardEq ((dimensions (t := v) h sub).mpr dim)
    exact ((src.reindex e).trans (src.materialize ⟨cnt,dist⟩ sub size e).masked_test).symm
  exact ⟨fun ok => (agree ok.2).mp ok,fun nz => (agree (rect_dimension h sub nz)).mpr nz⟩

/-- Same release and volume constraints as in `Stair.Contracts`.
The matrix still has internal rows and columns. -/
def AllTests (h : Completed A s Z) (t : State (Node n r N) F) (j : ℕ)
    (ps : List (Pivot (Node n r N))) : Prop :=
  ∀ (a : ℕ) (W : Finset (Fin r)), W ⊆ Z → (Z \ W).card = 2*a →
    ∀ Q : UMP.Selection n, Q.card = a*(2*j+1) →
      (PivotOK h (s ∆ Q) W ↔ (skew (rect s Z t j ps (s ∆ Q) W)).det ≠ 0)

theorem Source.allTests (src : Source h t j ps) : AllTests h t j ps := by
  intro a W sub size Q cnt
  apply src.assess sub size
  rw [distance_card,symmDiff_symmDiff_cancel_left,cnt]

theorem schedule_all [DecidableEq F] {T : Stored.Packed F s Z}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (schedule T N k).1 = .hit t j x y) :
    ∃ ps, Source h t j ps ∧ AllTests h t j ps := by
  obtain ⟨ps,src⟩ := schedule_source h good bound hit
  exact ⟨ps,src,src.allTests⟩

theorem hit_all [DecidableEq F] (h : Completed A s (Blocks.active A s))
    (bound : 2*n ≤ N) (hit : (execute A s N k).1 = .hit t j x y) :
    ∃ ps, Source h t j ps ∧ AllTests h t j ps := by
  obtain ⟨ps,src⟩ := hit_source h bound hit
  exact ⟨ps,src,src.allTests⟩

end UMP.HI.PhaseLink.Reduced
