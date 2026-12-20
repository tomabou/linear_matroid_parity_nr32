import UMP.HIReducedFrameGate

/-! # Simultaneous pruning and a single schedule on all positive cuts -/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact

variable {F : Type} [Field F] {n r N j k a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))}
    {I : Type} [Fintype I] [DecidableEq I] {h : Completed A s Z}
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

abbrev cuts (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) := ((setup s Z N).frozen t j).positivePart.cuts

def Ordered (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : UMP.Selection n) (l : List (Gate (Node n r N))) : Prop :=
  l.map Gate.H = Gate.postorder (cuts s Z t j) ∧ l.Pairwise Gate.Before ∧
    ∀ g, g ∈ l ↔ ∃ H ∈ cuts s Z t j, gate s Z t j v H = g

theorem Source.order (src : Source h t j ps) (v : UMP.Selection n) :
    ∃ l, Ordered s Z t j v l := by
  obtain ⟨l,all,order,read⟩ := Gate.schedule (C := cuts s Z t j)
    (P := fun g => gate s Z t j v g.H = g) src.lam
    (fun H _ => ⟨gate s Z t j v H,rfl,rfl⟩)
  have mem (H) : H ∈ l.map Gate.H ↔ H ∈ cuts s Z t j := by
    rw [all]
    simp [Gate.postorder]
  refine ⟨l,all,order,fun g => ⟨fun m => ⟨_,(mem g.H).mp (List.mem_map_of_mem m),read g m⟩,?_⟩⟩
  rintro ⟨H,m,rfl⟩
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp ((mem H).mpr m)
  exact (read q mq).symm ▸ mq

variable {l : List (Gate (Node n r N))}

theorem Frame.schedule (f : Frame h t j ps v W a L B) (ord : Ordered s Z t j v l) :
    ∀ g ∈ l, g.Valid L.row L.col (L.minor (tightTable s Z t j ps)) := by
  intro g hg
  obtain ⟨H,m,rfl⟩ := (ord.2.2 g).mp hg
  exact f.valid H m

theorem Frame.contract (f : Frame h t j ps v W a L B) (ord : Ordered s Z t j v l) :
    Gate.contract l L.row L.col (L.minor (tightTable s Z t j ps)) =
      (L.minor (reduced (setup s Z N) t j ps)).det :=
  (Gate.contract_eq ord.2.1 (f.schedule ord)).trans f.tight_det

private instance decPermit {V : Type} [DecidableEq V] (g : Gate V) (x y : V) :
    Decidable (g.permit x y) := by
  unfold Gate.permit Gate.direct
  cases g.b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> infer_instance

/-- No minor, row set, dummy reindexing, or gate ordering is used here. -/
def masked (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (v : UMP.Selection n) (x y : Node n r N) :=
  if ∀ H ∈ cuts s Z t j, (gate s Z t j v H).permit x y then tightTable s Z t j ps x y else 0

omit [Fintype I] [DecidableEq I] in
theorem Ordered.prune (ord : Ordered s Z t j v l) (L : Frozen.Selection (Node n r N) I) :
    Gate.mask l L.row L.col (L.minor (tightTable s Z t j ps)) =
      L.minor (masked s Z t j ps v) := by
  classical
  ext i q
  have eq : (∀ g ∈ l, g.permit (L.row i) (L.col q)) ↔
      ∀ H ∈ cuts s Z t j, (gate s Z t j v H).permit (L.row i) (L.col q) := by
    refine ⟨fun yes H m => yes _ ((ord.2.2 _).mpr ⟨_,m,rfl⟩),?_⟩
    intro yes g m
    obtain ⟨H,mH,rfl⟩ := (ord.2.2 _).mp m
    exact yes H mH
  simp only [Gate.mask,Frozen.Selection.minor,Matrix.of_apply,masked]
  split <;> rename_i hh
  · rw [ite_eq_left (eq.mp hh)]
  · rw [ite_eq_right (mt eq.mpr hh)]

theorem Frame.masked_det (f : Frame h t j ps v W a L B) :
    (L.minor (masked s Z t j ps v)).det = (L.minor (reduced (setup s Z N) t j ps)).det := by
  obtain ⟨l,ord⟩ := f.src.order v
  rw [← ord.prune,Gate.mask_det (f.schedule ord),f.tight_det]

theorem Frame.masked_test (f : Frame h t j ps v W a L B) :
    (L.minor (masked s Z t j ps v)).det ≠ 0 ↔ Completed A v W := by
  rw [f.masked_det,f.test]

end UMP.HI.PhaseLink.Reduced
