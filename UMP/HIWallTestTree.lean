import UMP.HIWallTestTrim
import UMP.HIWallMaskPanel

/-! # One descent step of a probe in the actual positive-cut tree

No augmented support or completed dictionary is requested for the local
proposal. The source of the frozen wall family is the actual hit.
-/
namespace UMP.HI.PhaseLink.Reduced

set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border Face.Stair
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s v P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)}

abbrev lowerWalls (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Finset (Node n r N)) :=
  (cuts s Z t j).filter fun K => K ⊆ H ∧ K ≠ H

abbrev wallKids (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Finset (Node n r N)) :=
  let l := lowerWalls s Z t j H
  l.filter fun K => ∀ J ∈ l, K ⊆ J → K = J

omit [Field F] in
theorem wallKids_at_lowerWalls (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Finset (Node n r N)) :
    let l := lowerWalls s Z t j H
    wallKids s Z t j H = @Finset.filter _ (fun K => ∀ J ∈ l, K ⊆ J → K = J)
      (fun K => Finset.decidableDforallFinset (s := l)
        (p := fun J _ => K ⊆ J → K = J)) l := by
  rfl

def kidGate (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : UMP.Selection n) (H : Finset (Node n r N)) (i : ↥(wallKids s Z t j H)) :=
  gate s Z t j v i.val

omit [Field F] in
theorem kid_data (i : ↥(wallKids s Z t j H)) :
    i.val ∈ cuts s Z t j ∧ i.val ⊆ H ∧ i.val ≠ H :=
  mem_filter.mp (mem_filter.mp i.property).1

theorem Source.kid_disjoint (src : Source h t j ps)
    (i k : ↥(wallKids s Z t j H)) (ne : i ≠ k) : Disjoint i.val k.val := by
  obtain ⟨mi,topi⟩ := mem_filter.mp i.property
  obtain ⟨mk,topk⟩ := mem_filter.mp k.property
  apply disjoint_left.mpr
  intro z zi zk
  rcases src.lam _ (kid_data i).1 _ (kid_data k).1 z zi zk with e|e
  · exact ne (Subtype.ext (topi _ mk e))
  · exact ne (Subtype.ext (topk _ mi e).symm)

theorem Source.kid_cover (src : Source h t j ps)
    {q} (m : q ∈ Named.proper (gate s Z t j v H) (cutOrder s Z t j v)) :
    ∃ i : ↥(wallKids s Z t j H), q.H ⊆ i.val := by
  obtain ⟨mq,sub,ne⟩ := Named.mem_proper.mp m
  obtain ⟨K,mK,rfl⟩ := ((src.ordered v).2.2 q).mp mq
  let l := lowerWalls s Z t j H
  let D := l.filter fun J => K ⊆ J
  have small : K ∈ l := mem_filter.mpr ⟨mK,sub,ne⟩
  have d : D.Nonempty := ⟨K,mem_filter.mpr ⟨small,Subset.rfl⟩⟩
  obtain ⟨X,mX,large⟩ := D.exists_max_image Finset.card d
  obtain ⟨mx,sx⟩ := mem_filter.mp mX
  exact ⟨⟨X,mem_filter.mpr ⟨mx,fun J mj y => eq_of_subset_of_card_le y
    (large J (mem_filter.mpr ⟨mj,sx.trans y⟩))⟩⟩,sx⟩

theorem Source.kid_read (src : Source h t j ps) (i : ↥(wallKids s Z t j H)) :
    let u := s ∆ P
    let l := Named.proper (gate s Z t j u H) (cutOrder s Z t j u)
    let G := kidGate s Z t j u H
    Named.maskedChild (U := region s Z t j u) (base := (setup s Z N).base) G l
      (tightTable s Z t j ps) (fun k => visibleLocal s Z t j (G k).H) i =
        wallColumn s Z t j ps i.val (localSupport P i.val) := by
  intro u l G
  have sub := (kid_data i).2
  have trim : Cuts.below (G i) l =
      Cuts.below (gate s Z t j u i.val) (cutOrder s Z t j u) :=
    Named.below_proper (g := gate s Z t j u H) (q := G i) sub.1 sub.2 _
  have eq := (src.ordered u).below_local i.val
  dsimp only [u] at eq
  rw [touch_toggle] at eq
  let w := s ∆ localSupport P i.val
  have gn : G i = gate s Z t j w i.val := by
    have a := restrict_gate s (s ∆ P) Z t j (Subset.refl i.val)
    rwa [touch_toggle] at a
  have agree (z) (hz : z ∈ i.val) :
      z ∈ region s Z t j u ↔ z ∈ region s Z t j w := by
    have a := restrict_region s (s ∆ P) Z t j i.val z hz
    rwa [touch_toggle] at a
  unfold Named.maskedChild
  rw [trim,eq,gn]
  exact Named.read_local agree (fun _ m => (Cuts.mem_below.mp m).2)

/-- One complete probe step, including singular and locally imbalanced
supports. Both sides use only the same fixed real proposal. -/
theorem Contacts.child_probe (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (P : UMP.Selection n) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    let u := s ∆ P
    let U := region s Z t j u
    let b := (setup s Z N).base
    let g := gate s Z t j u H
    let l := Named.proper g (cutOrder s Z t j u)
    let T := tightTable s Z t j ps
    let showAt := fun z => g.eligible z && visibleLocal s Z t j H z
    let G := kidGate s Z t j u H
    β (wallColumn s Z t j ps H P) ≠ 0 ↔
      (∀ q ∈ l, Named.balance U b q) ∧ ∃ a : Named.balance U b g,
        (Named.full_test a T showAt β G
          (fun i => wallColumn s Z t j ps i.val (localSupport P i.val))).det ≠ 0 := by
  intro u U b g l T showAt G
  have ord := c.src.ordered u
  have self : g ∈ cutOrder s Z t j u := (ord.2.2 _).mpr ⟨H,cut,rfl⟩
  have same : ∀ q ∈ cutOrder s Z t j u, q.H = g.H → q = g := by
    intro q m e
    obtain ⟨K,_,rfl⟩ := (ord.2.2 _).mp m
    exact congrArg (gate s Z t j u) e
  have sub : ∀ q ∈ l, q.H ⊆ g.H := fun _ m => (Named.mem_proper.mp m).2.1
  have mem : ∀ i, G i ∈ l := fun i => Named.mem_proper.mpr
    ⟨(ord.2.2 _).mpr ⟨i.val,(kid_data i).1,rfl⟩,(kid_data i).2⟩
  have sep : ∀ i k, i ≠ k → Disjoint (G i).H (G k).H := c.src.kid_disjoint
  have cov : ∀ q ∈ l, ∃ i, q.H ⊆ (G i).H := fun _ => c.src.kid_cover
  change β (Named.read U b g (Cuts.below g (cutOrder s Z t j u)) T
    (visibleLocal s Z t j H)) ≠ 0 ↔ _
  rw [Named.split_probe self same,← Named.test_iff,Named.test_full sub mem sep cov]
  apply and_congr_right
  intro _
  apply exists_congr
  intro a
  have mask := c.panel_mask a G l β (fun i => (kid_data i).2.1) (fun i => (kid_data i).1) sep
  have names := funext (c.src.kid_read (P := P) (H := H))
  dsimp only at mask names
  have sameMatrix := mask.symm.trans (congrArg (Named.full_test a T showAt β G) names)
  exact iff_of_eq (congrArg (fun M => M.det ≠ 0) sameMatrix)

set_option maxHeartbeats 1000000 in
/-- Every successful test of the parent survives replacement of all
children by real records of the same lengths. The extension never needs
to enumerate the Cartesian product of these lists for this theorem. -/
theorem Contacts.replace_probe (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (P : UMP.Selection n) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F)
    (nz : β (wallColumn s Z t j ps H P) ≠ 0)
    {records : ↥(wallKids s Z t j H) → List (UMP.Selection n)}
    (bases : ∀ i : ↥(wallKids s Z t j H), Layout.StageBasis
      (wallColumn s Z t j ps i.val) (localSupport univ i.val)
      (localSupport P i.val).card (fun _ => True) (records i)) :
    let u := s ∆ P
    let g := gate s Z t j u H
    let showAt := fun z => g.eligible z && visibleLocal s Z t j H z
    ∃ (a : Named.balance (region s Z t j u) (setup s Z N).base g)
      (Q : ↥(wallKids s Z t j H) → UMP.Selection n),
      (∀ i, Q i ∈ records i ∧ Q i ⊆ localSupport univ i.val ∧
        (Q i).card = (localSupport P i.val).card) ∧
      (Named.full_test a (tightTable s Z t j ps) showAt β (kidGate s Z t j u H)
          (fun i => wallColumn s Z t j ps i.val (Q i))).det ≠ 0 := by
  obtain ⟨_,a,good⟩ := (c.child_probe cut P β).mp nz
  have inc (i : ↥(wallKids s Z t j H)) : localSupport P i.val ⊆ localSupport univ i.val :=
    filter_subset_filter _ (subset_univ _)
  exact ⟨a,Named.replace_panel (I := ↥(wallKids s Z t j H)) (G := kidGate s Z t j (s ∆ P) H)
    (A := tightTable s Z t j ps) (β := β)
    (showAt := fun z => (gate s Z t j (s ∆ P) H).eligible z && visibleLocal s Z t j H z)
    (x := fun i => wallColumn s Z t j ps i.val)
    (P := fun i => localSupport P i.val) (S := fun i => localSupport univ i.val) a inc bases good⟩

end UMP.HI.PhaseLink.Reduced
