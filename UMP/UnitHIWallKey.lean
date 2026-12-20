import UMP.HIUndoOwnerCost

/-! # The actual descending wall schedule has two bounded scalar keys

At equal cardinality, a shared minimum is already a shared vertex.
Laminarity then forces equality. All cuts are included, regardless of
any later activity decisions. -/
namespace UMP.HI.PhaseLink.Reduced.Static
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
set_option synthInstance.maxSize 2048
variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {X Y : Wall n r N}

def minimumID (X : Wall n r N) :=
  let U := X.image wallID
  if e : U.Nonempty then U.min' e else 0

def smallKey (X : Wall n r N) : ℕ ×ₗ ℕ := toLex (X.card,minimumID X)

theorem minimum_present (nonempty : X.Nonempty) : minimumID X ∈ X.image wallID := by
  have h := nonempty.image wallID
  simp only [minimumID,dite_eq_left h]
  exact min'_mem _ _

theorem key_bounds (X : Wall n r N) :
    X.card ≤ 2*n+r+2*(N+1) ∧ minimumID X < 2*n+r+2*(N+1) := by
  constructor
  · have sub : X.image wallID ⊆ range (2*n+r+2*(N+1)) := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (wallID_lt x)
    simpa [card_image_of_injective X wallID_inj] using card_le_card sub
  · by_cases ne : X.Nonempty
    · obtain ⟨x,_,hx⟩ := mem_image.mp (minimum_present ne)
      rw [← hx]
      exact wallID_lt x
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp [minimumID]

theorem key_head (ne : X.Nonempty) : ∃ l, wallKey X = minimumID X :: l := by
  have hm := ne.image wallID
  have len : 0 < (wallKey X).length := by simpa [wallKey] using card_pos.mpr hm
  have h : (wallKey X).get ⟨0,len⟩ = minimumID X := by
    simp only [minimumID,dite_eq_left hm]
    exact sorted_zero_eq_min'_aux _ _ _
  cases q : wallKey X with
  | nil => simp [q] at len
  | cons x l =>
    have e : x = minimumID X := by
      rw [← h]
      simp [q]
    exact ⟨l,by rw [e]⟩

theorem equal_of_min (a : Contacts h t j ps)
    (mx : X ∈ cuts s Z t j) (my : Y ∈ cuts s Z t j)
    (size : X.card = Y.card) (eq : minimumID X = minimumID Y) : X = Y := by
  by_cases ne : X.Nonempty
  · have ny : Y.Nonempty := card_pos.mp (size ▸ card_pos.mpr ne)
    obtain ⟨x,hx,idx⟩ := mem_image.mp (minimum_present ne)
    obtain ⟨y,hy,idy⟩ := mem_image.mp (minimum_present ny)
    have same : x = y := wallID_inj (idx.trans (eq.trans idy.symm))
    subst y
    rcases a.src.lam _ mx _ my x hx hy with sub|sub
    · exact eq_of_subset_of_card_le sub size.ge
    · exact (eq_of_subset_of_card_le sub size.le).symm
  · have ex := not_nonempty_iff_eq_empty.mp ne
    have ey := card_eq_zero.mp (size.symm.trans (card_eq_zero.mpr ex))
    exact ex.trans ey.symm

theorem compare_key (a : Contacts h t j ps) (mx : X ∈ cuts s Z t j) (my : Y ∈ cuts s Z t j) :
    smallKey X ≤ smallKey Y ↔ key X ≤ key Y := by
  simp only [smallKey,key,Prod.Lex.toLex_le_toLex']
  refine and_congr_right fun _ => forall_congr' fun size => ?_
  by_cases eq : minimumID X = minimumID Y
  · simp [equal_of_min a mx my size eq]
  have ne : X.Nonempty := by
    by_contra no
    have ex := not_nonempty_iff_eq_empty.mp no
    have ey := card_eq_zero.mp (size.symm.trans (card_eq_zero.mpr ex))
    exact eq (congrArg minimumID (ex.trans ey.symm))
  obtain ⟨p,ep⟩ := key_head ne
  obtain ⟨q,eq'⟩ := key_head (show Y.Nonempty from card_pos.mp (size ▸ card_pos.mpr ne))
  rw [ep,eq']
  constructor
  · intro le
    exact le_of_lt (List.Lex.rel (lt_of_le_of_ne le eq))
  · intro le
    exact le_of_not_gt fun gt => (not_lt.mpr le) (List.Lex.rel gt)

private theorem rank_iff {I K : Type} [DecidableEq I] [LinearOrder K] (d : I → K)
    (inj : Function.Injective d) (l : List I) (nd : l.Nodup) :
    (let _ := LinearOrder.lift' d inj
     l.toFinset.sort (· ≥ ·)) = l ↔ l.Pairwise (fun x y => d y ≤ d x) := by
  let _ := LinearOrder.lift' d inj
  exact List.toFinset_sort (· ≥ ·) nd

theorem scalar_schedule_iff (a : Contacts h t j ps) (l : List (Wall n r N))
    (nd : l.Nodup) (all : l.toFinset = cuts s Z t j) :
    scheduleWalls (cuts s Z t j) = l ↔ l.Pairwise (fun X Y => smallKey Y ≤ smallKey X) := by
  have mem (C) (m : C ∈ l) : C ∈ cuts s Z t j := by rw [← all]; exact List.mem_toFinset.mpr m
  have eq : scheduleWalls (cuts s Z t j) = l ↔ l.Pairwise (fun X Y => key Y ≤ key X) := by
    rw [← all]
    exact rank_iff key key_inj l nd
  rw [eq]
  exact ⟨fun q => q.imp_of_mem fun {_ _} x y le =>
    (compare_key a (mem _ y) (mem _ x)).mpr le,
    fun q => q.imp_of_mem fun {_ _} x y le => (compare_key a (mem _ y) (mem _ x)).mp le⟩

end UMP.HI.PhaseLink.Reduced.Static
