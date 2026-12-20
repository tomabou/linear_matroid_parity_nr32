import UMP.HIWallBalance
import UMP.WallRecordList

/-!
# Total width of the positive length records at an arbitrary wall

A stored vector may be scaled. We count the genuine columns recovered
by all linear tests. A coordinate in any such column determines the
length by the difference of the two signed levels. In particular, when
we sum ranks over the lengths, each available position is paid once.
-/

namespace UMP.HI.PhaseLink.Reduced.Static
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {q : Node n r N × Node n r N} {b : Bool}
    {row : ℕ → Entry n r N F} {L i : ℕ}

theorem pack_width {W X : Type} [Fintype X] (I : Finset ℕ)
    (m : ℕ → List (UMP.Selection n)) (x : UMP.Selection n → W → F)
    (name : X → W) (grade : W → ℕ)
    (ind : ∀ i ∈ I, LinearIndependent F (fun a : Fin (m i).length => x ((m i).get a)))
    (cover : ∀ i ∈ I, ∀ R ∈ m i, ∀ z, x R z ≠ 0 → grade z = i ∧ ∃ u, name u = z) :
    ∑ i ∈ I, (m i).length ≤ Fintype.card X := by
  classical
  let slot := fun i => univ.filter fun u : X => grade (name u) = i
  have cap := disjoint_entries univ I slot (fun _ _ => subset_univ _) (by
    intro i _ j _ p pi pj
    exact (mem_filter.mp pi).2.symm.trans (mem_filter.mp pj).2)
  rw [card_univ] at cap
  refine le_trans ?_ cap
  apply sum_le_sum
  intro i mi
  have li := restrict_basis (ind i mi) (fun p : ↥(slot i) => name p.val) (by
    intro a z nz
    obtain ⟨e,u,rfl⟩ := cover i mi _ (List.get_mem _ a) z nz
    exact ⟨⟨u,mem_filter.mpr ⟨mem_univ _,e⟩⟩,rfl⟩)
  have lim := li.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_fin] at lim
  exact lim

/-- A positive record of length i+1 exits on side b at parity i%2. -/
def tipSide (s : UMP.Selection n) (Z : Finset (Fin r)) (u : Node n r N) (b : Bool) :=
  (decide ((setup s Z N).base u = b)).toNat

def exitWidth (row : ℕ → Entry n r N F) (bit L : ℕ) :=
  ∑ i ∈ stages bit L, (row (i+1)).ids.length

def widthGrade (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (tip : Node n r N) (z : Node n r N ⊕ Node n r N) :=
  let D := ((setup s Z N).frozen t j).positivePart
  (D.level (Sum.elim id id z) - D.level tip - 1).toNat

private theorem bit_le (u v : Bool) : (decide (u = v)).toNat ≤ 1 := by
  cases u <;> cases v <;> decide

theorem width_site {z : Node n r N ⊕ Node n r N}
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (mq : q ∈ keptPairs s Z t j) (l : q.1 ∈ H) (o : q.2 ∉ H)
    (sub : P ⊆ localSupport univ H) (num : P.card = i+1)
    (bit : i%2 = tipSide s Z q.1 b)
    (nz : localColumn s Z t j ps H P z ≠ 0) :
    widthGrade s Z t j q.1 z = i ∧
      ((∃ e ∈ localSupport (sideSet s b) H, ∃ d : Bool, z = tagged s Z (.inl (e,d))) ∨
        ∃ p ∈ keptPairs s Z t j, p.1 ∈ H ∧ p.2 ∈ H ∧
          (setup s Z N).base p.2 = b ∧ z = tagged s Z p.2) := by
  obtain ⟨u,m,eq,_,vis⟩ := localColumn_support nz
  have tag : z = tagged s Z u := by
    unfold tagged
    rw [(mem_filter.mp m).2]
    exact eq
  clear eq
  subst z
  obtain ⟨mu,inH⟩ := mem_inter.mp (mem_filter.mp m).1
  have pass := c.src.below_pass cut (Subset.refl H) inH nz
  have ht := c.eligible_level cut mq l o pass.2
  dsimp only at ht
  rw [localSupport_of_subset sub,num] at ht
  have side : (setup s Z N).base u = b := by
    have count := c.src.below_count cut (Subset.refl H) mq l o
      (fun e => nz (congrFun e _)) b
    rw [localSupport_of_subset sub,num,pass.1] at count
    unfold tipSide at bit
    by_contra ne
    simp only [decide_eq_false ne,Bool.toNat_false] at count
    have := bit_le ((setup s Z N).base q.1) b
    omega
  constructor
  · have proj : Sum.elim id id (tagged s Z u) = u := by
      simp [tagged,Named.tag,apply_ite]
    dsimp only [widthGrade]
    rw [proj,ht]
    omega
  rw [region,mem_band] at mu
  rcases mu with ⟨e,me,d,rfl⟩|⟨p,mp,eq'⟩
  · rw [touch_toggle] at me
    change decide (e ∈ s) = b at side
    have paid : e ∈ sideSet s b := by
      cases b <;> by_cases p : e ∈ s <;> simp [sideSet,p] at side ⊢
    exact .inl ⟨e,mem_filter.mpr ⟨paid,(mem_filter.mp (sub me)).2⟩,d,rfl⟩
  change p ∈ keptPairs s Z t j at mp
  rcases eq' with rfl|rfl
  · have out := visibleLocal_iff.mp (visible_local_of_global cut inH vis) p mp rfl
    have bad := c.eligible_level cut mp inH out pass.2
    dsimp only at bad
    rw [localSupport_of_subset sub,num] at bad
    omega
  · exact .inr ⟨p,mp,c.reduced_external_buds.bud_inside cut mp inH,inH,side,rfl⟩

open Records

/-- Empty intermediate positions can be charged once per stage on the
given side using only a genuine support at the largest stored length. -/
theorem CorrectAt.stages_le (ok : CorrectAt s Z t j ps H row) (c : Contacts h t j ps)
    (cut : H ∈ cuts s Z t j) (mq : q ∈ keptPairs s Z t j)
    (l : q.1 ∈ H) (o : q.2 ∉ H) (b : Bool) :
    (stages (tipSide s Z q.1 b) (last H row)).card ≤ (localSupport (sideSet s b) H).card := by
  have bit : tipSide s Z q.1 b ≤ 1 := bit_le _ _
  rw [stages_count _ _ bit]
  by_cases pos : 0 < last H row
  · let a : Fin (row (last H row)).ids.length := ⟨0,List.length_pos_iff.mpr (last_nonempty pos)⟩
    let R := (row (last H row)).ids.get a
    have valid := ok _ pos (last_le H row)
    obtain ⟨sub,num⟩ := valid.actual R (List.get_mem _ a)
    have nz : localColumn s Z t j ps H R ≠ 0 :=
      (valid.basis (Named.localTest_iff s Z t j ps H)).independent.ne_zero a
    have count := c.src.below_count cut (Subset.refl H) mq l o nz b
    rw [localSupport_of_subset sub,num] at count
    have := card_le_card (inter_subset_right : R ∩ localSupport (sideSet s b) H ⊆ _)
    unfold tipSide
    omega
  · omega

/-- The first entrance is counted once, before any duplication for reachability.
An inherited bud can also be conservatively charged by this upper bound. -/
def entranceWidth (s : UMP.Selection n) (Z : Finset (Fin r)) (bud : Node n r N)
    (b : Bool) (L : ℕ) := if 0 < L ∧ (setup s Z N).base bud = b then 1 else 0

theorem CorrectAt.entranceWidth_le (ok : CorrectAt s Z t j ps H row) (c : Contacts h t j ps)
    (cut : H ∈ cuts s Z t j) (mq : q ∈ keptPairs s Z t j)
    (l : q.1 ∈ H) (o : q.2 ∉ H) (b : Bool) :
    entranceWidth s Z q.2 b (last H row) ≤ (localSupport (sideSet s b) H).card := by
  unfold entranceWidth
  split
  · next yes =>
      have diff : (setup s Z N).base q.1 ≠ b := yes.2 ▸ c.src.aux_opposite mq
      have bound := ok.stages_le c cut mq l o b
      rw [tipSide,stages_count _ _ (bit_le _ _)] at bound
      simp only [decide_eq_false diff,Bool.toNat_false] at bound
      omega
  · exact Nat.zero_le _

end UMP.HI.PhaseLink.Reduced.Static
