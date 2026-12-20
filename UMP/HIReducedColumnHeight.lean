import UMP.HIShellGroupGrade

/-! # Uniform height bound without any external completion

The surplus of a real edge over its deadline is one. Positivity of the
opposite real endpoint cancels exactly this surplus. For retained pairs
the surplus is zero and nonnegativity suffices.
-/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse

variable {F : Type} [Field F] {n r N j : ℕ} {s v P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {z : Node n r N ⊕ Node n r N}

theorem Source.deadline_le (src : Source h t j ps) (x y : Node n r N) :
    ((setup s Z N).frozen t j).positivePart.deadline x y ≤ 2*(j:ℤ)+1 := by
  let D := ((setup s Z N).frozen t j).positivePart
  have cap : 0 ≤ ∑ K ∈ D.cuts, D.weight K * Frozen.inside K (x,y) := by
    apply sum_nonneg
    intro K m
    have pos : 0 < D.weight K := (src.pool_adm s).positive _ m
    unfold Frozen.inside
    split <;> simp [pos.le]
  exact sub_le_self _ (mul_nonneg (by decide : (0:ℤ) ≤ 2) cap)

theorem GoodLevels.all_le (a : GoodLevels s Z t j) (src : Source h t j ps)
    (x : Node n r N) (m : x ∈ region s Z t j v) :
    (((setup s Z N).frozen t j).positivePart.level x).toNat ≤ 2*j+1 := by
  let D := ((setup s Z N).frozen t j).positivePart
  rw [region,mem_band] at m
  rcases m with ⟨e,me,b,rfl⟩|⟨e,me,eq⟩
  · have sum := (src.pool_adm v).real_levels _ (mem_image_of_mem realPair me)
    let x : Node n r N := .inl (e,false)
    let y : Node n r N := .inl (e,true)
    change D.level x + D.level y - D.deadline x y = 1 at sum
    have cap : D.deadline x y ≤ 2*(j:ℤ)+1 := src.deadline_le x y
    have hx : 0 < D.level x := (a x).2 rfl
    have hy : 0 < D.level y := (a y).2 rfl
    cases b
    · change (D.level x).toNat ≤ _
      omega
    · change (D.level y).toNat ≤ _
      omega
  · have sum : D.level e.1 + D.level e.2 - D.deadline e.1 e.2 = 0 :=
      src.dummy_labels.2 _ me
    have cap : D.deadline e.1 e.2 ≤ 2*(j:ℤ)+1 := src.deadline_le _ _
    have hx : 0 ≤ D.level e.1 := (a e.1).1
    have hy : 0 ≤ D.level e.2 := (a e.2).1
    change (D.level x).toNat ≤ _
    rcases eq with rfl|rfl <;> omega

theorem GoodLevels.exposed_le (a : GoodLevels s Z t j) (src : Source h t j ps)
    (nz : localColumn s Z t j ps H P z ≠ 0) :
    slotLevel s Z t j z ≤ 2*j+1 := by
  obtain ⟨x,m,rfl,_⟩ := localColumn_support nz
  have bound := a.all_le src x (mem_inter.mp (mem_filter.mp m).1).1
  unfold Named.tag
  split <;> exact bound

end UMP.HI.PhaseLink.Reduced

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Face.Stair Face.Stair.Layout
set_option synthInstance.maxSize 1024
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}

theorem Contacts.exit_cap (c : Contacts h t j ps) (a : GoodLevels s Z t j)
    (i : ShellGroup s Z t j) (sub : P ⊆ block (groupOf s Z t j) i) (pos : 0 < P.card)
    (nz : groupColumn s Z t j ps i P ≠ 0) : (ports c).start i + P.card ≤ 2*j+1 := by
  rcases i with i|e
  · have exists_z : ∃ z, localColumn s Z t j ps i.val P z ≠ 0 := by
      by_contra! zero
      exact nz (funext zero)
    obtain ⟨z,m⟩ := exists_z
    rw [← active_height c a i sub m]
    exact a.exposed_le c.src m
  · rw [direct_unique e sub pos,card_singleton]
    have pos' := (a (bud c (.inr e))).2 rfl
    simp only [ports]
    omega

/-- An upper cutoff computable without enumerating any subsets. It need
not itself be attainable. Trailing empty levels can be removed later. -/
noncomputable def cutoff (c : Contacts h t j ps) (i : ShellGroup s Z t j) :=
  min (block (groupOf s Z t j) i).card (2*j+1 - (ports c).start i)

theorem Contacts.cutoff_total (c : Contacts h t j ps) : ∑ i, cutoff c i ≤ n := by
  have all := Face.Stair.volume (groupOf s Z t j) univ
  simp only [Face.Stair.size,Face.Stair.part,univ_inter,card_univ,Fintype.card_fin] at all
  exact (sum_le_sum (fun i _ => min_le_left _ _)).trans_eq all

theorem Contacts.cutoff_cap (c : Contacts h t j ps) (i : ShellGroup s Z t j) :
    (ports c).start i + cutoff c i ≤ 2*j+1 := by
  have h : (ports c).start i ≤ 2*j+1 := Nat.sub_le _ _
  unfold cutoff
  omega

theorem Contacts.cutoff_stop (c : Contacts h t j ps) (a : GoodLevels s Z t j)
    (i : ShellGroup s Z t j) (P : UMP.Selection n)
    (sub : P ⊆ block (groupOf s Z t j) i) (gt : cutoff c i < P.card) :
    groupColumn s Z t j ps i P = 0 := by
  by_contra nz
  have bound := c.exit_cap a i sub (Nat.zero_le _ |>.trans_lt gt) nz
  exact (not_le.mpr gt) (le_min (card_le_card sub) (by omega))

theorem Contacts.cutoff_spans (c : Contacts h t j ps) (a : GoodLevels s Z t j)
    {X : Type}
    {T : ∀ i, Fin (cutoff c i) → Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n}
    (build : Built T (groupOf s Z t j) (groupColumn s Z t j ps)) :
    Spans (groupOf s Z t j) (generate T) (groupColumn s Z t j ps) F :=
  generate_spans T build (c.cutoff_stop a)

theorem Contacts.menu_cap (c : Contacts h t j ps) (a : GoodLevels s Z t j)
    {X : Type} {L : ShellGroup s Z t j → ℕ}
    {T : ∀ i, Fin (L i) → Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n}
    (build : Built T (groupOf s Z t j) (groupColumn s Z t j ps))
    (last : ∀ i, 0 < L i → ∃ R, R ∈ generate T i (L i))
    (i : ShellGroup s Z t j) : (ports c).start i + L i ≤ 2*j+1 := by
  by_cases pos : 0 < L i
  · obtain ⟨R,m⟩ := last i pos
    obtain ⟨_,_,sub,len⟩ := generate_genuine T build i _ R m
    obtain ⟨k,e⟩ := List.mem_iff_get.mp m
    have ind := generate_independent T build i (L i-1) (by omega)
    rw [Nat.sub_add_cancel pos] at ind
    have nz : groupColumn s Z t j ps i R ≠ 0 := by
      rw [← e]
      exact ind.ne_zero k
    rw [← len]
    exact c.exit_cap a i sub (by omega) nz
  · have := c.cutoff_cap i
    omega

end UMP.HI.PhaseLink.Reduced
