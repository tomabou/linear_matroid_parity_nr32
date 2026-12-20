import UMP.HIReducedColumnHeight

/-!
# Direct real pairs need just one forced forest branch

The tagged first endpoint is a pinned anchor, and the tagged second
endpoint is the only live coordinate. The unique row label is arbitrary.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z} {H : Finset (Node n r N)}

open Shell.TreeBasis Shell.ChainWidth Face.Stair Face.Stair.Layout
variable {X : Type}

def strayAxis (e : Stray s Z t j) (b : Bool) :=
  tagged s Z (Sum.inl (e.val,b) : Node n r N)

omit [Field F] in
theorem stray_ne (e : Stray s Z t j) : strayAxis e false ≠ strayAxis e true := by
  unfold strayAxis tagged Named.tag
  simp only [setup]
  by_cases m : e.val ∈ s <;> simp [m]

def strayTree (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (e : Stray s Z t j) (x : X) :
    Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n where
  graph := tree [(strayAxis e false,strayAxis e true)]
  coeff := fun _ _ => 1
  live := fun z => decide (z = strayAxis e true)
  edges := [(strayAxis e false,strayAxis e true)]
  picks := [⟨strayAxis e false,strayAxis e true,x⟩]
  decode := fun _ => {e.val}

theorem stray_ray (ps : List (Pivot (Node n r N))) (e : Stray s Z t j)
    (x : X) (P : UMP.Selection n) :
    groupColumn s Z t j ps (.inr e) P =
      (strayTree s Z t j e x).dir ⟨strayAxis e false,strayAxis e true,x⟩ := by
  simp [Face.Stair.Layout.Forest.dir,strayTree,ray,Shell.TreeBasis.axis,stray_ne]
  rfl

theorem stray_sound (ps : List (Pivot (Node n r N))) (e : Stray s Z t j) (x : X) :
    (strayTree s Z t j e x).Sound (groupColumn s Z t j ps (.inr e))
      (block (groupOf s Z t j) (.inr e)) 1 := by
  refine ⟨?_,fun _ _ he => Or.symm he,fun _ _ he => he,fun _ he => he,fun _ _ he => he,?_,?_⟩
  · exact ⟨_,Build.branch Build.start (stray_ne e) (by simp [Shell.TreeBasis.Fresh]) (by simp [strayTree])
      (by simp [strayTree]) (Or.inl (by simp [strayTree,stray_ne]))⟩
  · intro p m
    obtain rfl := List.mem_singleton.mp m
    rw [group_singleton]
    exact ⟨Subset.rfl,card_singleton _,1,by rw [one_smul]; exact stray_ray ps e x _⟩
  · intro R _ _
    refine ⟨1,fun _ => ⟨strayAxis e false,strayAxis e true,x⟩,fun _ => 1,?_,?_⟩
    · intro _
      exact Or.inl List.mem_cons_self
    · simpa using stray_ray ps e x R

theorem stray_cutoff (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (e : Stray s Z t j) : cutoff c (.inr e) = 1 := by
  have pos := (levels (bud c (.inr e))).2 rfl
  rw [cutoff,group_singleton,card_singleton,min_eq_left]
  simp only [ports]
  omega

private def noBuds (U : UMP.Selection n) : Buds U where
  n := 0
  child := fun i => Fin.elim0 i
  parent := fun i => Fin.elim0 i
  sub := fun i => Fin.elim0 i
  placed := fun i => Fin.elim0 i
  position := fun i => Fin.elim0 i
  witness := fun i => Fin.elim0 i

variable {L : ShellGroup s Z t j → ℕ}
    {T : ∀ i, Fin (L i) → Face.Stair.Layout.Forest (Node n r N ⊕ Node n r N) X F n}

private noncomputable def stray_slots (e : Stray s Z t j) (x : X)
    (bound : L (.inr e) ≤ 1) (trees : ∀ k, T (.inr e) k = strayTree s Z t j e x)
    (U : UMP.Selection n) (b : ℕ) (pay : b = 0 → e.val ∈ U) :
    Footprint T U b (.inr e) where
  buds := noBuds U
  place := fun _ => 0
  coord := Sum.elim (fun a => tagged s Z (.inl (a.1.val,a.2) : Node n r N)) (fun i => Fin.elim0 i)
  active := by
    intro k pos p _ z _ live
    rw [trees] at live
    have eq : z = strayAxis e true := of_decide_eq_true live
    have hk : k.val = 0 := by omega
    have mem := pay (by omega)
    exact ⟨⟨.inl (⟨e.val,mem⟩,true),mem_filter.mpr ⟨mem_univ _,hk.symm⟩⟩,eq.symm⟩

noncomputable def stray_rows (e : Stray s Z t j) (x : X)
    (bound : L (.inr e) ≤ 1) (trees : ∀ k, T (.inr e) k = strayTree s Z t j e x) :
    Footprint T (Face.Stair.part (groupOf s Z t j) s (.inr e))
      (tipBit s Z t j (.inr e)) (.inr e) :=
  stray_slots e x bound trees _ _ (by
    intro pay
    rw [Face.Stair.part,group_singleton,mem_inter,mem_singleton]
    exact ⟨by by_contra no; simp [tipBit,no] at pay,rfl⟩)

noncomputable def stray_cols (e : Stray s Z t j) (x : X)
    (bound : L (.inr e) ≤ 1) (trees : ∀ k, T (.inr e) k = strayTree s Z t j e x) :
    Footprint T (Face.Stair.part (groupOf s Z t j) (univ \ s) (.inr e))
      (1-tipBit s Z t j (.inr e)) (.inr e) :=
  stray_slots e x bound trees _ _ (by
    intro pay
    rw [Face.Stair.part,group_singleton,mem_inter,mem_singleton,mem_sdiff]
    exact ⟨⟨mem_univ _,by intro yes; simp [tipBit,yes] at pay⟩,rfl⟩)

end UMP.HI.PhaseLink.Reduced
