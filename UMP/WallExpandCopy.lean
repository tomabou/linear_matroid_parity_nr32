import UMP.WallJoinMatrix
import UMP.WallVisiblePos

/-! # Physical copies give one numerical profile

Every copy of an entrance has the same full column, including private
edge entries. The exit label retains its saved support, so copies of
an exit give the same column as well. Neither the physical positions
nor the identities of the selected predecessors need be discarded.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Matrix
open Records Records.Plan Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {j : ℕ} {H : Wall n r N}
    {A : PairMatrix F r n} {ps : List (Frozen.Pivot (Node n r N))}
    {h : Completed A s Z} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}

private theorem copy_enter (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Wall n r N)
    (ps : List (Frozen.Pivot (Node n r N))) (k : ℕ) (β : Test n r N F)
    {i l : Fin xs.length} (own : owner xs i = owner xs l) (st : Plan.step xs i = Plan.step xs l)
    (u : V (Fin xs.length) Bool) :
    expandedTest s Z t j H ps xs k β u (.inl i) =
      expandedTest s Z t j H ps xs k β u (.inl l) := by
  rcases u with q|q|b <;>
    simp [expandedTest,physical,expanded,later,forced,Shell.Chain.prev,Shell.Chain.project,own,st]

private theorem copy_exit (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Wall n r N)
    (ps : List (Frozen.Pivot (Node n r N))) (k : ℕ) (β : Test n r N F)
    {i l : Fin xs.length} (eq : xs.get i = xs.get l) (u : V (Fin xs.length) Bool) :
    expandedTest s Z t j H ps xs k β u (.inr (.inl i)) =
      expandedTest s Z t j H ps xs k β u (.inr (.inl l)) := by
  let y (i : Fin xs.length) : EndsAt xs := .inr (.inl i)
  let P := physicalPanel s Z t j H xs
  have cols : P.col (y i) = P.col (y l) := by
    unfold P
    rw [panel_col _ _ _ _ _ _ _ (by simp [y,probe]),panel_col _ _ _ _ _ _ _ (by simp [y,probe])]
    simp only [y,rawValue,eq]
  have names : collapseKey xs (y i) = collapseKey xs (y l) := by
    simp only [y,collapseKey,owner,eq]
  let B := numeric s Z t j H ps xs k β
  have same (x : EndsAt xs) : B x (y i) = B x (y l) := by
    unfold B
    unfold P at cols
    rw [numeric,of_apply,of_apply,names,raw,Face.Stair.Wall.entry,Face.Stair.Wall.entry,cols]
  have field (x : EndsAt xs) :
      installPin s Z t j H xs B x (.inr (.inl i)) =
      installPin s Z t j H xs B x (.inr (.inl l)) := by
    simp [installPin,pin]
    rw [show B x (.inr (.inl i)) = B x (.inr (.inl l)) from same x]
  have link : forced (owner xs) (Plan.step xs) u (.inr (.inl i) : V (Fin xs.length) Bool) =
      forced (owner xs) (Plan.step xs) u (.inr (.inl l)) := by
    rcases u with a|b
    · apply Bool.eq_iff_iff.mpr
      rw [forced,forced,decide_eq_true_eq,decide_eq_true_eq]
      simp only [Shell.Chain.prev,owner,Plan.step,eq]
    · rfl
  simp only [expandedTest,physical,expanded,of_apply,link,later,Bool.false_eq_true,ite_false,
    Shell.Chain.project,Sum.map_inr,id_eq]
  unfold B at field
  rw [field]

private theorem label_data (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    {p q : Records.Pair n r N F} {b d : Bool}
    (mp : p ∈ table s Z t j H prev) (mq : q ∈ table s Z t j H prev)
    (same : Visible.label (p,b) = Visible.label (q,d)) :
    b = d ∧ p.owner = q.owner ∧ p.index = q.index ∧ (b = true → p = q) := by
  rcases (mem_table c mh).mp mp with ⟨e,_,rfl⟩|⟨C,_,i,a,_,rfl⟩ <;>
    rcases (mem_table c mh).mp mq with ⟨f,_,rfl⟩|⟨D,_,l,z,_,rfl⟩
  · have he : Visible.PortID.atom e b = Visible.PortID.atom (r := r) (N := N) f d := same
    obtain ⟨rfl,rfl⟩ := Visible.PortID.atom.inj he
    exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  · cases d <;> exact nomatch same
  · cases b <;> exact nomatch same
  · cases b <;> cases d
    · have he : Visible.PortID.enter C i = Visible.PortID.enter D l := same
      obtain ⟨rfl,rfl⟩ := Visible.PortID.enter.inj he
      exact ⟨rfl,rfl,rfl,fun e => nomatch e⟩
    · exact nomatch same
    · exact nomatch same
    · have he : Visible.PortID.exit C i a = Visible.PortID.exit D l z := same
      obtain ⟨rfl,rfl,rfl⟩ := Visible.PortID.exit.inj he
      exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

/-- Valid on the whole list of available records, even if it includes
several choices at one entrance and so is not itself a prefix. -/
theorem copy_col (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (k : ℕ) (β : Test n r N F)
    {x y : Visible.Pos xs} (ok : Visible.ofPos xs x ≠ .helper)
    (eq : Visible.ofPos xs x = Visible.ofPos xs y) (u : Visible.Pos xs) :
    expandedTest s Z t j H ps xs k β u x = expandedTest s Z t j H ps xs k β u y := by
  rcases x with i|i|b <;> rcases y with l|l|d <;> try exact (ok rfl).elim
  all_goals try exact (ok eq).elim
  · obtain ⟨_,own,st,_⟩ := label_data c mh (b := false) (d := false)
      (onTable _ (xs.get_mem i)) (onTable _ (xs.get_mem l)) eq
    exact copy_enter _ _ _ _ _ _ _ _ own (congrArg (· - 1) st) _
  · exact nomatch (label_data c mh (b := false) (d := true)
      (onTable _ (xs.get_mem i)) (onTable _ (xs.get_mem l)) eq).1
  · exact nomatch (label_data c mh (b := true) (d := false)
      (onTable _ (xs.get_mem i)) (onTable _ (xs.get_mem l)) eq).1
  · have same := (label_data c mh (b := true) (d := true)
      (onTable _ (xs.get_mem i)) (onTable _ (xs.get_mem l)) eq).2.2.2 rfl
    exact copy_exit _ _ _ _ _ _ _ _ same _

end UMP.HI.PhaseLink.Reduced.Static.Join
