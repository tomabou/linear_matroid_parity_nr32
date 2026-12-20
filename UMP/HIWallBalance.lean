import UMP.HIWallCounts

/-!
# Gate invariance under balanced replacement

The signed excess is determined by the number of selected real IDs,
the number on the basic side and the fixed split tip. Two balanced
supports of equal local length have the same basic count, since a
change by one on the basic side changes the excess by four. We also
compare gates with arbitrary data outside the wall.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P P' : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)}

theorem localSupport_of_subset (sub : P ⊆ localSupport univ H) :
    localSupport P H = P :=
  filter_eq_self.mpr fun _ m => (mem_filter.mp (sub m)).2

theorem Source.wall_excess (src : Source h t j ps) (m : H ∈ cuts s Z t j)
    {e} (me : e ∈ keptPairs s Z t j) (l : e.1 ∈ H) (out : e.2 ∉ H)
    (P : UMP.Selection n) :
    Chart.excess (setup s Z N).base (region s Z t j (s ∆ P)) H =
      4 * ((localSupport P H ∩ s).card : ℤ) - 2 * ((localSupport P H).card : ℤ) +
        (2 * (((setup s Z N).base e.1).toNat : ℤ) - 1) := by
  have a := src.region_excess m me l out (s ∆ P)
  have eq : ((localSupport P H).image (realPair (r := r) (a := N+1))).filter
      (fun q => (setup s Z N).base q.1 = true) = (localSupport P H ∩ s).image realPair := by
    rw [filter_image]
    congr 1
    ext i
    simp [realPair,setup]
  simpa only [Shell.ChainWidth.side,src.local_interior m,eq,
    card_image_of_injective _ realPair_inj] using a

omit [Field F] in
theorem balance_iff_excess (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (v : UMP.Selection n) (H : Finset (Node n r N)) :
    Named.balance (region s Z t j v) (setup s Z N).base (gate s Z t j v H) ↔
      Chart.excess (setup s Z N).base (region s Z t j v) H = 1 ∨
      Chart.excess (setup s Z N).base (region s Z t j v) H = -1 := by
  simp only [Named.balance,gate,excess_inside]
  by_cases e : ((inside (region s Z t j v) H (setup s Z N).base true).card : ℤ) -
      ((inside (region s Z t j v) H (setup s Z N).base false).card : ℤ) = 1
  · simp only [decide_eq_true e,Bool.not_true]
    omega
  · simp only [decide_eq_false e,Bool.not_false]
    omega

theorem Contacts.same_gate_local (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (size : (localSupport P H).card = (localSupport P' H).card)
    (eq : (localSupport P H ∩ s).card = (localSupport P' H ∩ s).card) :
    gate s Z t j (s ∆ P) H = gate s Z t j (s ∆ P') H := by
  obtain ⟨e,me,l,out,_⟩ := c.src.dummy_labels.1 H m
  simp only [gate,c.src.wall_excess m me l out,c.src.local_interior m,
    card_image_of_injective _ realPair_inj,size,eq]

theorem Contacts.same_balance_local (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (size : (localSupport P H).card = (localSupport P' H).card)
    (eq : (localSupport P H ∩ s).card = (localSupport P' H ∩ s).card) :
    Named.balance (region s Z t j (s ∆ P)) (setup s Z N).base (gate s Z t j (s ∆ P) H) ↔
      Named.balance (region s Z t j (s ∆ P')) (setup s Z N).base (gate s Z t j (s ∆ P') H) := by
  obtain ⟨e,me,l,out,_⟩ := c.src.dummy_labels.1 H m
  simp only [balance_iff_excess,c.src.wall_excess m me l out,size,eq]

theorem Contacts.same_count_local (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (size : (localSupport P H).card = (localSupport P' H).card)
    (bal : Named.balance (region s Z t j (s ∆ P)) (setup s Z N).base (gate s Z t j (s ∆ P) H))
    (bal' : Named.balance (region s Z t j (s ∆ P')) (setup s Z N).base (gate s Z t j (s ∆ P') H)) :
    (localSupport P H ∩ s).card = (localSupport P' H ∩ s).card := by
  obtain ⟨e,me,l,out,_⟩ := c.src.dummy_labels.1 H m
  simp only [balance_iff_excess,c.src.wall_excess m me l out] at bal bal'
  omega

theorem Contacts.same_gate (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (sub : P ⊆ localSupport univ H) (sub' : P' ⊆ localSupport univ H)
    (size : P.card = P'.card) (eq : (P ∩ s).card = (P' ∩ s).card) :
    gate s Z t j (s ∆ P) H = gate s Z t j (s ∆ P') H :=
  c.same_gate_local m (by rw [localSupport_of_subset sub,localSupport_of_subset sub',size])
    (by rw [localSupport_of_subset sub,localSupport_of_subset sub',eq])

theorem Contacts.same_balance (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (sub : P ⊆ localSupport univ H) (sub' : P' ⊆ localSupport univ H)
    (size : P.card = P'.card) (eq : (P ∩ s).card = (P' ∩ s).card) :
    Named.balance (region s Z t j (s ∆ P)) (setup s Z N).base (gate s Z t j (s ∆ P) H) ↔
      Named.balance (region s Z t j (s ∆ P')) (setup s Z N).base (gate s Z t j (s ∆ P') H) :=
  c.same_balance_local m (by rw [localSupport_of_subset sub,localSupport_of_subset sub',size])
    (by rw [localSupport_of_subset sub,localSupport_of_subset sub',eq])

theorem Contacts.same_count (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (sub : P ⊆ localSupport univ H) (sub' : P' ⊆ localSupport univ H)
    (size : P.card = P'.card)
    (bal : Named.balance (region s Z t j (s ∆ P)) (setup s Z N).base (gate s Z t j (s ∆ P) H))
    (bal' : Named.balance (region s Z t j (s ∆ P')) (setup s Z N).base (gate s Z t j (s ∆ P') H)) :
    (P ∩ s).card = (P' ∩ s).card := by
  have same : (localSupport P H).card = (localSupport P' H).card := by
    rw [localSupport_of_subset sub,localSupport_of_subset sub',size]
  simpa only [localSupport_of_subset sub,localSupport_of_subset sub'] using
    c.same_count_local m same bal bal'

end UMP.HI.PhaseLink.Reduced
