import UMP.HIShellStagePassSites

/-! # Only internal bud coordinates require extra slots -/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Face.Stair Face.Stair.Layout
open Shell.ChainWidth
set_option synthInstance.maxSize 1024
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {z : Node n r N ⊕ Node n r N}
    {L : ShellGroup s Z t j → ℕ} {T : ∀ i, Fin (L i) → List (UMP.Selection n)}

/-- The remaining accounting witness is required only when the
retained bud actually occurs at a nonzero coordinate in a stored ray.
No witness or list of sites is needed for a stray. -/
structure BudSites (T : ∀ i, Fin (L i) → List (UMP.Selection n))
    (ps : List (Frozen.Pivot (Node n r N))) (H : ↥(maxima s Z t j)) (b : Bool) where
  buds : Buds (Face.Stair.part (groupOf s Z t j) (sideSet s b) (.inl H))
  name : Fin buds.n → Node n r N
  pays : ∀ k, ∀ R ∈ T (.inl H) k, ∀ q ∈ keptPairs s Z t j,
    q.1 ∈ H.val → q.2 ∈ H.val → (setup s Z N).base q.2 = b →
    localColumn s Z t j ps H.val R (tagged s Z q.2) ≠ 0 → ∃ l, name l = q.2

private def vacuousBuds (U : UMP.Selection n) : Buds U where
  n := 0
  child := fun i => Fin.elim0 i
  parent := fun i => Fin.elim0 i
  sub := fun i => Fin.elim0 i
  placed := fun i => Fin.elim0 i
  position := fun i => Fin.elim0 i
  witness := fun i => Fin.elim0 i

/-- No supplementary sites are needed if all bud entries in the given
lists vanish, even when the shell has positive descendants. -/
noncomputable def BudSites.silent (T : ∀ i, Fin (L i) → List (UMP.Selection n))
    (ps : List (Frozen.Pivot (Node n r N))) (H : ↥(maxima s Z t j)) (b : Bool)
    (zero : ∀ k, ∀ R ∈ T (.inl H) k, ∀ q ∈ keptPairs s Z t j,
      q.1 ∈ H.val → q.2 ∈ H.val → (setup s Z N).base q.2 = b →
      localColumn s Z t j ps H.val R (tagged s Z q.2) = 0) :
    BudSites T ps H b where
  buds := vacuousBuds _
  name := fun i => Fin.elim0 i
  pays := fun k R mem q mq left right eq nz =>
    (nz (zero k R mem q mq left right eq)).elim

/-- Any retained pair lying entirely in a maximal group witnesses a
strictly smaller positive cut. -/
theorem Contacts.internal_descendant (c : Contacts h t j ps)
    (H : ↥(maxima s Z t j)) {q} (mq : q ∈ keptPairs s Z t j)
    (left : q.1 ∈ H.val) (right : q.2 ∈ H.val) :
    ∃ K ∈ cuts s Z t j, K ⊂ H.val ∧ q.1 ∈ K ∧ q.2 ∉ K := by
  have ext := c.reduced_external_buds
  obtain ⟨K,mK,split⟩ := ext.useful q mq
  have inside : q.1 ∈ K := by
    by_contra out
    exact split ⟨fun hi => (out hi).elim,ext.bud_inside mK mq⟩
  have outside : q.2 ∉ K := fun m => split ⟨fun _ => m,fun _ => inside⟩
  have no : ¬ H.val ⊆ K := fun inc => outside (inc right)
  have inc := (ext.tree K mK H.val (mem_filter.mp H.property).1 _ inside left).resolve_right no
  exact ⟨K,mK,⟨inc,no⟩,inside,outside⟩

/-- Every leaf of the positive cut forest has empty bud accounting. -/
noncomputable def Contacts.leaf_sites (c : Contacts h t j ps)
    (T : ∀ i, Fin (L i) → List (UMP.Selection n)) (H : ↥(maxima s Z t j))
    (leaf : ∀ K ∈ cuts s Z t j, ¬ K ⊂ H.val) (b : Bool) :
    BudSites T ps H b :=
  BudSites.silent T ps H b (by
    intro _ _ _ _ mq left right _
    obtain ⟨K,mK,sub,_⟩ := c.internal_descendant H mq left right
    exact (leaf K mK sub).elim)

variable (sites : ∀ H b, BudSites T ps H b)
    (i : ShellGroup s Z t j) (b : Bool)

noncomputable def chargedBuds (sites : ∀ H b, BudSites T ps H b) (i : ShellGroup s Z t j) (b : Bool) :
    Buds (Face.Stair.part (groupOf s Z t j) (sideSet s b) i) :=
  match i with
  | .inl H => (sites H b).buds
  | .inr _ => vacuousBuds _

def budName (sites : ∀ H b, BudSites T ps H b) (i : ShellGroup s Z t j) (b : Bool) :
    Fin (chargedBuds sites i b).n → Node n r N :=
  match i with
  | .inl H => (sites H b).name
  | .inr _ => fun l => Fin.elim0 l

def cellName (sites : ∀ H b, BudSites T ps H b) (i : ShellGroup s Z t j) (b : Bool) :
    Raw (Face.Stair.part (groupOf s Z t j) (sideSet s b) i) (chargedBuds sites i b).n →
      Node n r N ⊕ Node n r N :=
  Sum.elim (fun p => tagged s Z (.inl (p.1.val,p.2)))
    (fun l => tagged s Z (budName sites i b l))

theorem Contacts.name_of_exit (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (sub : P ⊆ block (groupOf s Z t j) i) (pos : 0 < P.card)
    (nz : groupColumn s Z t j ps i P z ≠ 0)
    (pay : (P.card-1)%2 = paidBit (tipBit s Z t j i) b)
    (k : Fin (L i)) (mem : P ∈ T i k) : ∃ a, cellName sites i b a = z := by
  have sd := c.side_exit levels i sub pos nz b pay
  rcases c.exit_sites levels i sub pos nz with ⟨e,me,d,eq⟩|⟨H,rfl,q,mq,left,right,eq⟩
  · rw [eq,tagged,slot_tag] at sd
    change (decide (e ∈ s)).toNat = b.toNat at sd
    have paid : e ∈ sideSet s b := by
      cases b <;> by_cases p : e ∈ s <;> simp [sideSet,p] at sd ⊢
    exact ⟨.inl (⟨e,mem_inter.mpr ⟨paid,sub me⟩⟩,d),eq.symm⟩
  · subst z
    rw [tagged,slot_tag] at sd
    have same : (setup s Z N).base q.2 = b := by
      cases t1 : (setup s Z N).base q.2 <;> cases b <;> simp [t1] at sd ⊢
    obtain ⟨l,el⟩ := (sites H b).pays k P mem q mq left right same nz
    exact ⟨.inr l,congrArg (tagged s Z) el⟩

end UMP.HI.PhaseLink.Reduced
