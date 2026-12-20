import UMP.HIShellGroupColumn
import UMP.HIShellProjectedLaw
import UMP.HIReducedFixed

/-! # The graded root form on actual frozen groups -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z} {H : Finset (Node n r N)}

def GoodLevels (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) : Prop :=
  let D := ((setup s Z N).frozen t j).positivePart
  ∀ z, 0 ≤ D.level z ∧ ((setup s Z N).real z = true → 0 < D.level z)

def tagged (s : UMP.Selection n) (Z : Finset (Fin r)) (z : Node n r N) :=
  Named.tag ((setup s Z N).base z) z

def slotLevel (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (x : Node n r N ⊕ Node n r N) :=
  (((setup s Z N).frozen t j).positivePart.level (Sum.elim id id x)).toNat

def slotSide : Node n r N ⊕ Node n r N → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

noncomputable def ports (c : Contacts h t j ps) :
    Face.Stair.Layout.Ports (ShellGroup s Z t j) (Node n r N ⊕ Node n r N) F r (2*j+1) where
  start := fun i => 2*j+1 - (((setup s Z N).frozen t j).positivePart.level (bud c i)).toNat
  tip := tipBit s Z t j
  bud := fun i => Pi.single (tagged s Z (bud c i)) 1
  src := fun z => Pi.single (Sum.inl (unitRow n N z)) 1
  level := slotLevel s Z t j
  side := slotSide

def gradedForm (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) :=
  Matrix.of fun u v => if slotLevel s Z t j u + slotLevel s Z t j v = 2*j+1 then
      fixedForm s Z t j ps u v else 0

open Shell.Chain Face.Stair

theorem graded_level (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) :
    Complementary (2*j+1) (slotLevel s Z t j) (gradedForm s Z t j ps) := by
  intro u v nz
  simp only [gradedForm,Matrix.of_apply] at nz
  split at nz
  · assumption
  · contradiction

theorem graded_side (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) :
    Complementary 1 slotSide (gradedForm s Z t j ps) := by
  intro u v nz
  have ne : fixedForm s Z t j ps u v ≠ 0 := fun zero => nz (by simp [gradedForm,zero])
  cases u <;> cases v <;> simp [fixedForm,Direct.skew,slotSide] at ne ⊢

theorem graded_skew (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) (u v : Node n r N ⊕ Node n r N) :
    gradedForm s Z t j ps u v = -gradedForm s Z t j ps v u := by
  simp only [gradedForm,Matrix.of_apply,add_comm (slotLevel s Z t j v) (slotLevel s Z t j u)]
  split
  · cases u <;> cases v <;> simp [fixedForm,Direct.skew]
  · simp

theorem ports_law (c : Contacts h t j ps) :
    let B := (ports c).matrix (gradedForm s Z t j ps)
    Law B ∧ Complementary (2*j+1) (Face.Stair.Layout.stage (ports c).start (2*j+1)) B ∧
      Complementary 1 (Face.Stair.Layout.exterior (tipBit s Z t j)) B :=
  ⟨(ports c).law _ (graded_side s Z t j ps) (graded_skew s Z t j ps),
   (ports c).grade _ (graded_level s Z t j ps),
   (ports c).bipartite _ (graded_side s Z t j ps)⟩

theorem GoodLevels.outer_edge (levels : GoodLevels s Z t j)
    {u v : Node n r N} (apart : ∀ H ∈ cuts s Z t j, u ∈ H → v ∉ H)
    (ne : tightTable s Z t j ps u v ≠ 0) :
    let D := ((setup s Z N).frozen t j).positivePart
    (D.level u).toNat + (D.level v).toNat = 2*j+1 := by
  intro D
  have eq : D.slack (u,v) = 0 := by
    unfold tightTable Chart.keepTight at ne
    split at ne
    · assumption
    · contradiction
  have root : D.deadline u v = D.d :=
    Chart.root_deadline fun H m a => apart H m a.1 a.2
  change D.level u + D.level v - D.deadline u v = 0 at eq
  rw [root] at eq
  change D.level u + D.level v - (2*(j:ℤ)+1) = 0 at eq
  have hu : 0 ≤ D.level u := (levels u).1
  have hv : 0 ≤ D.level v := (levels v).1
  omega

/-- Interior tight coefficients are *not* assumed to be complementary.
Only contacts without a common positive cut are used across columns. -/
theorem GoodLevels.unchanged (levels : GoodLevels s Z t j) (ps : List (Pivot (Node n r N)))
    {u v : Node n r N ⊕ Node n r N}
    (apart : ∀ H ∈ cuts s Z t j, Sum.elim id id u ∈ H → Sum.elim id id v ∉ H) :
    gradedForm s Z t j ps u v = fixedForm s Z t j ps u v := by
  by_cases z : fixedForm s Z t j ps u v = 0
  · simp [gradedForm,z]
  apply ite_eq_left
  cases u <;> cases v <;> simp [fixedForm,Direct.skew] at z
  · exact levels.outer_edge apart z
  · rw [add_comm]
    exact levels.outer_edge (fun H m a b => apart H m b a) z

theorem bud_outside (c : Contacts h t j ps) (i : ShellGroup s Z t j)
    (m : H ∈ cuts s Z t j) : bud c i ∉ H := by
  rcases i with i|e
  · exact ExternalBuds.outside (bud_external c i) m
  · obtain ⟨K,mK,top,sub⟩ := ExternalBuds.top_over m
    exact fun a => e.property ⟨K,mem_filter.mpr ⟨mK,top⟩⟩ (sub a)

theorem bud_pair (c : Contacts h t j ps) (i : ↥(maxima s Z t j)) {e}
    (m : e ∈ keptPairs s Z t j) (l : e.1 ∈ i.val) (r : e.2 ∉ i.val) :
    bud c (.inl i) = e.2 :=
  (c.reduced_external_buds.unique_boundary (mem_filter.mp i.property).1).unique
    (bud_spec c i) ⟨e,m,l,r,rfl⟩

theorem dummy_height (c : Contacts h t j ps) (i : ↥(maxima s Z t j)) {e}
    (m : e ∈ keptPairs s Z t j) (l : e.1 ∈ i.val) (r : e.2 ∉ i.val) :
    let D := ((setup s Z N).frozen t j).positivePart
    D.level (bud c (.inl i)) + ((setup s Z N).height t e.1 : ℤ) = 2*(j:ℤ)+1 := by
  intro D
  have eq : D.slack e = 0 := c.src.dummy_labels.2 _ m
  have root : D.deadline e.1 e.2 = D.d := by
    apply Chart.root_deadline
    exact fun H mh a => bud_outside c (.inl i) mh ((bud_pair c i m l r).symm ▸ a.2)
  have lab := c.src.covered i.val (mem_filter.mp i.property).1 _ l
  have level : D.level e.1 = ((setup s Z N).height t e.1 : ℤ) := by
    change Model.Status.price j ((setup s Z N).status t e.1) = _
    simp [status,lab,Model.Status.price]
  rw [Chart.slack,root,level] at eq
  have d : D.d = 2*(j:ℤ)+1 := rfl
  rw [bud_pair c i m l r]
  omega

theorem direct_height (c : Contacts h t j ps) (e : Stray s Z t j) :
    let D := ((setup s Z N).frozen t j).positivePart
    D.level (bud c (.inr e)) + D.level (Sum.inl (e.val,true)) = 2*(j:ℤ)+1+1 := by
  intro D
  have mem : e.val ∈ touched s sᶜ := by simp [touched]
  have eq := (c.src.pool_adm sᶜ).real_levels _ (mem_image_of_mem realPair mem)
  have root : D.deadline (bud c (.inr e)) (Sum.inl (e.val,true)) = D.d :=
    Chart.root_deadline fun H m a => bud_outside c (.inr e) m a.1
  change D.level (bud c (.inr e)) + D.level (Sum.inl (e.val,true)) -
      D.deadline (bud c (.inr e)) (Sum.inl (e.val,true)) = 1 at eq
  rw [root] at eq
  have d : D.d = 2*(j:ℤ)+1 := rfl
  omega

theorem bud_le (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (i : ShellGroup s Z t j) :
    (((setup s Z N).frozen t j).positivePart.level (bud c i)).toNat ≤ 2*j+1 := by
  rcases i with i|e
  · obtain ⟨p,m,l,r,_⟩ := c.src.dummy_labels.1 i.val (mem_filter.mp i.property).1
    have := dummy_height c i m l r
    omega
  · have := direct_height c e
    have := (levels (.inl (e.val,true))).2 rfl
    omega

theorem slot_tag (b : Bool) (z : Node n r N) : slotSide (Named.tag b z) = b.toNat := by
  cases b <;> rfl

omit [Field F] in
theorem level_tag (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (b : Bool) (z : Node n r N) :
    slotLevel s Z t j (Named.tag b z) =
      (((setup s Z N).frozen t j).positivePart.level z).toNat := by
  cases b <;> rfl

theorem bud_allowed (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (i : ShellGroup s Z t j) {z} (nz : (ports c).bud i z ≠ 0) :
    (ports c).allowed (.inl i) z := by
  have eq : z = tagged s Z (bud c i) := by
    by_contra ne
    exact nz (by simp [ports,ne])
  subst z
  constructor
  · simp only [ports,tagged,level_tag,Face.Stair.Layout.stage,staticAge]
    have := bud_le c levels i
    omega
  · exact (slot_tag _ _).trans (bud_side c i)

theorem root_allowed (c : Contacts h t j ps) {q} (m : q ∈ Z) {z}
    (nz : (ports c).src q z ≠ 0) : (ports c).allowed (.inr (.inr q)) z := by
  have eq : z = Sum.inl (unitRow n N q) := by
    by_contra ne
    exact nz (by simp [ports,ne])
  subst z
  have zero := (c.src.pool_adm s).source (unitRow n N q) (mem_image_of_mem _ m)
  exact ⟨congrArg Int.toNat zero,rfl⟩

theorem active_height (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (i : ↥(maxima s Z t j)) {P : UMP.Selection n}
    (sub : P ⊆ block (groupOf s Z t j) (.inl i)) {z}
    (nz : localColumn s Z t j ps i.val P z ≠ 0) :
    slotLevel s Z t j z = (ports c).start (.inl i) + P.card := by
  obtain ⟨x,m,eq,pass,_⟩ := localColumn_support nz
  have mem := (mem_inter.mp (mem_filter.mp m).1).2
  let v := s ∆ P
  have mi := (mem_filter.mp i.property).1
  have ord := c.src.ordered v
  have mg : gate s Z t j v i.val ∈ Shell.Border.Cuts.below (gate s Z t j v i.val)
      (cutOrder s Z t j v) :=
    Shell.Border.Cuts.mem_below.mpr ⟨(ord.2.2 _).mpr ⟨i.val,mi,rfl⟩,Subset.rfl⟩
  have elig := (pass _ mg mem).2
  simp only [gate,decide_eq_true_eq] at elig
  obtain ⟨lab,p,hp,l,r,height⟩ := elig
  change (setup s Z N).height t x = (setup s Z N).height t p.1 +
    (Frozen.interior i.val ((touched s (s ∆ P)).image realPair)).card at height
  rw [c.src.internal_real i sub,card_image_of_injective _ realPair_inj] at height
  rw [eq,level_tag]
  have hx : ((setup s Z N).frozen t j).positivePart.level x =
      ((setup s Z N).height t x : ℤ) := by
    change Model.Status.price j ((setup s Z N).status t x) = _
    simp [status,lab,Model.Status.price]
  have start := dummy_height c i hp l r
  have := (levels (bud c (.inl i))).1
  rw [hx]
  simp only [ports]
  omega

theorem exit_height (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (i : ShellGroup s Z t j) {P : UMP.Selection n}
    (sub : P ⊆ block (groupOf s Z t j) i) (pos : 0 < P.card) {z}
    (nz : groupColumn s Z t j ps i P z ≠ 0) :
    slotLevel s Z t j z = (ports c).start i + P.card := by
  rcases i with i|e
  · exact active_height c levels i sub nz
  · have eq : z = Named.tag (decide (e.val ∈ s)) (Sum.inl (e.val,true) : Node n r N) := by
      by_contra ne
      exact nz (by simp [groupColumn,ne])
    rw [eq,level_tag,direct_unique e sub pos,card_singleton]
    have rel := direct_height c e
    have := (levels (bud c (.inr e))).1
    have := (levels (.inl (e.val,true))).2 rfl
    simp only [ports]
    omega

theorem exit_allowed (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (i : ShellGroup s Z t j) {P : UMP.Selection n}
    (sub : P ⊆ block (groupOf s Z t j) i) (pos : 0 < P.card) {z}
    (nz : groupColumn s Z t j ps i P z ≠ 0) :
    (ports c).allowed (.inr (.inl (i,P.card-1,groupColumn s Z t j ps i P))) z := by
  constructor
  · change slotLevel s Z t j z = (ports c).start i + (P.card - 1) + 1
    rw [exit_height c levels i sub pos nz]
    omega
  · have ne : groupColumn s Z t j ps i P ≠ 0 := fun eq => nz (congrFun eq z)
    have trig := c.src.group_sides i P sub pos ne
    have cap := tipBit_le i
    have sign : 2*(P ∩ s).card + tipBit s Z t j i = P.card + slotSide z := by
      rcases i with i|e
      · obtain ⟨x,_,eq,_,_⟩ := localColumn_support
          (show localColumn s Z t j ps i.val P z ≠ 0 from nz)
        rw [eq,slot_tag]
        exact c.src.local_bit i sub ne
      · have eq : z = Named.tag (decide (e.val ∈ s)) (Sum.inl (e.val,true) : Node n r N) := by
          by_contra ne
          exact nz (by simp [groupColumn,ne])
        rw [eq,slot_tag,direct_unique e sub pos]
        by_cases m : e.val ∈ s
        · rw [inter_eq_left.mpr (singleton_subset_iff.mpr m)]
          simp [tipBit,m]
        · have dis : ({e.val} : UMP.Selection n) ∩ s = ∅ := by ext; simp; grind
          rw [dis]
          simp [tipBit,m]
    change slotSide z = Face.Stair.Layout.exterior (r := r) (tipBit s Z t j)
      (.inr (.inl (i,P.card-1,groupColumn s Z t j ps i P)))
    change 1 - tipBit s Z t j i + _ + _ = _ at trig
    omega

end UMP.HI.PhaseLink.Reduced
