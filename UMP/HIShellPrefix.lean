import UMP.HIStaticPivot

/-! # Literal prefix extension for a partition of the actual pair labels

A history stores a witness per level. Only its last witness is read back.
Empty intermediate menus contribute a dummy. No dummy can be exposed.
-/
namespace UMP.HI.Face.Stair
open Finset
open scoped symmDiff
variable {n : ℕ} {I : Type} [DecidableEq I] (g : Fin n → I)

def block (i : I) : Selection n := univ.filter (fun x => g x = i)
def part (P : Selection n) (i : I) := P ∩ block g i
def size (P : Selection n) (i : I) := (part g P i).card
def Grow (P Q : Selection n) : Prop :=
  ∀ i, part g P i = part g Q i ∨ size g P i < size g Q i

variable {P Q : Selection n}
variable [Fintype I]

noncomputable def cells : List (Selection n) := univ.toList.map (block g)

theorem refresh_iff : refresh (cells g) P Q = true ↔ Grow g P Q := by
  simp [cells, refresh, Grow, size, part]

theorem volume (P : Selection n) : ∑ i, size g P i = P.card := by
  have e (i : I) : part g P i = P.filter (fun x => g x = i) := by
    ext
    simp [part, block]
  simp only [size, e, sum_card_fiberwise_eq_card_filter]
  simp

theorem volume_delta (s t : Selection n) : ∑ i, size g (s ∆ t) i = distance s t := by
  rw [volume,Finset.symmDiff_def,card_union_of_disjoint]
  · rfl
  · simp only [disjoint_left,mem_sdiff]
    tauto

omit [Fintype I] in
theorem Grow.le {g : Fin n → I} (h : Grow g P Q) (i : I) :
    size g P i ≤ size g Q i := by
  rcases h i with e|e
  · exact (congrArg card e).le
  · exact e.le

def added (P Q : Selection n) := ∑ i, (size g Q i - size g P i)

theorem added_delta {s t u : Selection n} (h : Grow g (s ∆ t) (s ∆ u)) :
    distance s u = distance s t + added g (s ∆ t) (s ∆ u) := by
  rw [added,← volume_delta g,← volume_delta g s t,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (h.le i)).symm

section
omit [Fintype I]
abbrev Menu (I : Type) (n : ℕ) := I → ℕ → List (Selection n)
abbrev Tape (I : Type) (n : ℕ) := I → ℕ → Selection n

variable (m : Menu I n) (w v : Tape I n)

def Live (P : Selection n) : Prop :=
  ∀ i, 0 < size g P i → part g P i ∈ m i (size g P i)

def Fits (P : Selection n) : Prop :=
  Live g m P ∧
  (∀ i j, 0 < j → j ≤ size g P i →
    w i j ∈ m i j ∨ (m i j = [] ∧ w i j = ∅)) ∧
  (∀ i, 0 < size g P i → w i (size g P i) = part g P i)

def Keeps (P : Selection n) : Prop :=
  ∀ i j, 0 < j → j ≤ size g P i → v i j = w i j

theorem start : Fits g m w ∅ := by
  simp [Fits, Live, size, part]
  intro i j h e
  omega

/-- An executable choice for the previously unoccupied slots.
Only the slots up to the new top are queried. -/
def extend (P Q : Selection n) : Tape I n := fun i j =>
  if j ≤ size g P i then w i j else
  if j = size g Q i then part g Q i else (m i j).headD ∅

theorem fill (h : Fits g m w P) (gr : Grow g P Q) (l : Live g m Q) :
    Fits g m (extend g m w P Q) Q ∧ Keeps g w (extend g m w P Q) P := by
  refine ⟨⟨l,?_,?_⟩,?_⟩
  · intro i j hj _
    unfold extend
    split
    · next e => exact h.2.1 i j hj e
    split
    · next e => subst j; exact Or.inl (l i hj)
    cases m i j <;> simp
  · intro i hq
    unfold extend
    split
    · next e =>
      have c := (gr i).resolve_right (not_lt.mpr e)
      have eq := le_antisymm e (gr.le i)
      rw [eq,h.2.2 i (hq.trans_le e),c]
    · simp
  · intro i j _ e
    simp [extend,e]

theorem readback (h : Fits g m w P) (l : Fits g m v Q)
    (keep : Keeps g w v P) (inc : ∀ i, size g P i ≤ size g Q i) :
    Grow g P Q := by
  intro i
  rcases (inc i).eq_or_lt with eq|lt
  · left
    by_cases pos : 0 < size g P i
    · rw [← h.2.2 i pos,← l.2.2 i (pos.trans_le (inc i)),← eq,keep i _ pos le_rfl]
    · have z : size g P i = 0 := by omega
      have y := eq.symm.trans z
      exact (card_eq_zero.mp z).trans (card_eq_zero.mp y).symm
  · exact .inr lt

theorem extension_iff (h : Fits g m w P) :
    (∃ v, Fits g m v Q ∧ Keeps g w v P ∧ ∀ i, size g P i ≤ size g Q i) ↔
    Grow g P Q ∧ Live g m Q := by
  constructor
  · rintro ⟨v,hv,k,e⟩
    exact ⟨readback g m w v h hv k e,hv.1⟩
  · rintro ⟨gr,l⟩
    obtain ⟨e,k⟩ := fill g m w h gr l
    exact ⟨_,e,k,gr.le⟩
end

end UMP.HI.Face.Stair
