import UMP.HIShellStagePassMenu
import UMP.HIShellContracts
import UMP.HIReducedColumnTransfer

/-! # Locating the true coordinates of each exit

A tip internal to a maximal group is hidden by the projection if its
partner is inside. Otherwise it has level equal to the entrance offset,
so it cannot occur in a positive stage. Only real ends and internal
retained buds have to be charged.
-/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Face.Stair Face.Stair.Layout
open Shell.ChainWidth
open scoped symmDiff
set_option synthInstance.maxSize 1024
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {z : Node n r N ⊕ Node n r N}

omit [Field F] in
private theorem visible_out (H : ↥(maxima s Z t j))
    {u : Node n r N} (vis : visible s Z t j u = true) (mem : u ∈ H.val) {q}
    (mq : q ∈ keptPairs s Z t j) (eq : q.1 = u) : q.2 ∉ H.val := by
  simp only [visible,decide_eq_true_eq] at vis
  exact vis H.val H.property mem q mq eq

/-- The two tags carry their original, physical row or column orientation. -/
theorem Contacts.exit_sites (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (i : ShellGroup s Z t j) (sub : P ⊆ block (groupOf s Z t j) i)
    (pos : 0 < P.card) (nz : groupColumn s Z t j ps i P z ≠ 0) :
    (∃ e ∈ P, ∃ b, z = tagged s Z (.inl (e,b))) ∨
    ∃ H : ↥(maxima s Z t j), i = .inl H ∧ ∃ q ∈ keptPairs s Z t j,
      q.1 ∈ H.val ∧ q.2 ∈ H.val ∧ z = tagged s Z q.2 := by
  rcases i with H|e
  · obtain ⟨u,m,eq,_,vis⟩ := localColumn_support
      (show localColumn s Z t j ps H.val P z ≠ 0 from nz)
    have tag : z = tagged s Z u := by
      unfold tagged
      rw [(mem_filter.mp m).2]
      exact eq
    obtain ⟨mu,inH⟩ := mem_inter.mp (mem_filter.mp m).1
    rw [region,mem_band] at mu
    rcases mu with ⟨e,me,b,rfl⟩|⟨q,mq,eq'⟩
    · rw [touch_toggle] at me
      exact .inl ⟨e,me,b,tag⟩
    change q ∈ keptPairs s Z t j at mq
    rcases eq' with rfl|rfl
    · have out := visible_out H vis inH mq rfl
      have lt := dummy_height c H mq inH out
      have lab := c.src.covered H.val (mem_filter.mp H.property).1 _ inH
      have hx : ((setup s Z N).frozen t j).positivePart.level q.1 =
          ((setup s Z N).height t q.1 : ℤ) := by
        change Model.Status.price j ((setup s Z N).status t q.1) = _
        simp [status,lab,Model.Status.price]
      have ht := exit_height c levels _ sub pos nz
      rw [tag,tagged,level_tag,hx] at ht
      simp only [ports] at ht
      have := (levels (bud c (.inl H))).1
      omega
    · exact .inr ⟨H,rfl,q,mq,
        c.reduced_external_buds.bud_inside (mem_filter.mp H.property).1 mq inH,inH,tag⟩
  · have eq : z = Named.tag (decide (e.val ∈ s)) (Sum.inl (e.val,true) : Node n r N) := by
      by_contra ne
      exact nz (by simp [groupColumn,ne])
    exact .inl ⟨e.val,by rw [direct_unique e sub pos]; simp,true,eq⟩

def sideSet (s : UMP.Selection n) (b : Bool) : UMP.Selection n :=
  if b then s else univ \ s

def paidBit (t : ℕ) (b : Bool) : ℕ := if b then t else 1 - t

theorem Contacts.side_exit (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (i : ShellGroup s Z t j) (sub : P ⊆ block (groupOf s Z t j) i)
    (pos : 0 < P.card) (nz : groupColumn s Z t j ps i P z ≠ 0) (b : Bool)
    (pay : (P.card-1)%2 = paidBit (tipBit s Z t j i) b) :
    slotSide z = b.toNat := by
  have sd := (exit_allowed c levels i sub pos nz).2
  change slotSide z = if (P.card-1)%2 = tipBit s Z t j i then 1 else 0 at sd
  have := tipBit_le i
  rw [sd,pay]
  cases b <;> simp [paidBit]
  omega

end UMP.HI.PhaseLink.Reduced
