import UMP.UnitHIWallKey
import UMP.UnitModel

/-! # Costed scalar wall keys from unordered arrays of vertex IDs

All item permutations give the same result and cost. The total bound
charges one key computation per positive wall. It does not include
producing the membership arrays or distributing the keys into buckets.
-/
namespace UMP.UnitCost.Wall
open HI HI.PhaseLink HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static Dictionary Finset Augment Cover
set_option synthInstance.maxSize 2048

variable {F : Type} [Field F] [DecidableEq F] {n r N j : ℕ}
    (A : PairMatrix F r n)

/-- Detect the minimum with two truncated scalar subtractions.
For the empty input the initial load defaults to zero. -/
def keyCode : Code F (Array ℕ) (ℕ × ℕ) :=
  let first : Code F (Array ℕ) ℕ := .pipe (.both (.both .arg .zero) .zero) .read
  let item : Code F ((Array ℕ × ℕ) × ℕ) ℕ := .pipe (.both .fst .zero) .read
  let excess := Code.pipe (.both .snd item) (.minus : Code F _ _)
  .both .size (.fold .size first (.pipe (.both .snd excess) .minus))

def cell (a : Array ℕ) (i s : ℕ) : ℕ × ℕ := (s - (s - a[i]?.getD 0),14)

private theorem visit (a : Array ℕ) (l : List ℕ) (s : ℕ) :
    let z := iterate (cell a) l s
    z.2 = 1+16*l.length ∧ z.1 ≤ s ∧ (∀ i ∈ l, z.1 ≤ a[i]?.getD 0) ∧
      (z.1 = s ∨ ∃ i ∈ l, z.1 = a[i]?.getD 0) := by
  induction l generalizing s with
  | nil => simp [iterate]
  | cons i l ih =>
    let v := a[i]?.getD 0
    obtain ⟨cost,le,all,mem⟩ := ih (s-(s-v))
    let z := iterate (cell a) l (s-(s-v))
    change 14+2+z.2 = _ ∧ z.1 ≤ s ∧ (∀ j ∈ i :: l, z.1 ≤ a[j]?.getD 0) ∧
      (z.1 = s ∨ ∃ j ∈ i :: l, z.1 = a[j]?.getD 0)
    refine ⟨by rw [cost,List.length_cons]; omega,le.trans (Nat.sub_le _ _),?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact le.trans (by unfold v; omega)
      · exact all j hj
    · rcases mem with e|⟨j,hj,e⟩
      · by_cases w : s ≤ v
        · exact .inl (e.trans (by omega))
        · exact .inr ⟨i,List.mem_cons_self,e.trans (by unfold v at *; omega)⟩
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,e⟩

theorem keyCode_spec (l : List (Node n r N)) :
    let z := keyCode.run A (l.map wallID).toArray
    z.1 = (l.length,minimumID l.toFinset) ∧ z.2 = 13+16*l.length := by
  let a := (l.map wallID).toArray
  let start := a[0]?.getD 0
  let z := iterate (cell a) (List.range a.size) start
  have size : a.size = l.length := by simp [a]
  obtain ⟨cost,_,all,mem⟩ := visit a (List.range a.size) start
  have mine : z.1 = minimumID l.toFinset := by
    by_cases empty : l = []
    · subst l
      rfl
    have nonempty : (l.toFinset.image wallID).Nonempty := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l empty
      exact ⟨wallID x,mem_image_of_mem _ (List.mem_toFinset.mpr hx)⟩
    have item (i : ℕ) (hi : i < a.size) : a[i]?.getD 0 ∈ l.toFinset.image wallID := by
      have lt : i < l.length := hi.trans_eq size
      have eq : a[i]?.getD 0 = wallID l[i] := by simp [a,lt]
      exact eq.symm ▸ mem_image_of_mem _ (List.mem_toFinset.mpr (List.getElem_mem lt))
    simp only [minimumID,dite_eq_left nonempty]
    apply le_antisymm
    · obtain ⟨x,hx,eq⟩ := mem_image.mp (min'_mem _ nonempty)
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      rw [← eq]
      have lt : i < a.size := by omega
      exact (all i (List.mem_range.mpr lt)).trans_eq (by simp [a,hi])
    · apply min'_le
      rcases mem with e|⟨i,hi,e⟩
      · rw [show z.1 = start from e]
        exact item 0 (by rw [size]; exact List.length_pos_of_ne_nil empty)
      · rw [show z.1 = _ from e]
        exact item i (List.mem_range.mp hi)
  change (a.size,z.1) = _ ∧ 1+(1+8+1+z.2)+1 = _
  refine ⟨Prod.ext size mine,?_⟩
  rw [cost,List.length_range,size]
  omega

private theorem order_free {x y : List (Node n r N)} (e : x.Perm y) :
    keyCode.run A (x.map wallID).toArray = keyCode.run A (y.map wallID).toArray := by
  have eq : x.toFinset = y.toFinset := by ext; simp only [List.mem_toFinset,e.mem_iff]
  obtain ⟨ax,bx⟩ := keyCode_spec A x
  obtain ⟨ay,by'⟩ := keyCode_spec A y
  exact Prod.ext (by rw [ax,ay,eq,e.length_eq]) (by rw [bx,by',e.length_eq])

def readKey (X : Static.Wall n r N) : (ℕ × ℕ) × ℕ :=
  Quot.lift (fun xs => keyCode.run A (xs.map wallID).toArray)
    (fun _ _ e => order_free A e) X.val

theorem readKey_spec (X : Static.Wall n r N) :
    (readKey A X).1 = (X.card,minimumID X) ∧ (readKey A X).2 = 13+16*X.card := by
  rcases X with ⟨⟨xs⟩,hs⟩
  have eq : xs.toFinset = (⟨xs,hs⟩ : Static.Wall n r N) := by
    ext; exact List.mem_toFinset
  obtain ⟨v,p⟩ := keyCode_spec A xs
  rw [eq] at v
  exact ⟨v,p⟩

variable {A} {s : UMP.Selection n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}

theorem actual_schedule (a : Contacts h t j ps) (l : List (Static.Wall n r N))
    (nd : l.Nodup) (all : l.toFinset = cuts s Z t j) :
    scheduleWalls (cuts s Z t j) = l ↔
      l.Pairwise (fun X Y => toLex (readKey A Y).1 ≤ toLex (readKey A X).1) := by
  simp only [readKey_spec]
  exact scalar_schedule_iff a l nd all

theorem total (a : Contacts h t j ps) (bound : N = 2*n+r) (dim : r ≤ 2*n)
    (lo : 2 ≤ j) (hi : j < longLayer r) :
    (∑ X ∈ cuts s Z t j, (readKey A X).2)*j ≤ 406*(n*r) := by
  have le : (∑ X ∈ cuts s Z t j, (readKey A X).2) ≤
      29 * ∑ X ∈ cuts s Z t j, X.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hx => ?_
    obtain ⟨d,_,belongs,_⟩ := a.reduced_external_buds.split X hx
    have pos : 0 < X.card := Finset.card_pos.mpr ⟨_,belongs⟩
    rw [(readKey_spec A X).2]
    omega
  refine (Nat.mul_le_mul_right j le).trans ?_
  rw [Nat.mul_assoc]
  have := a.src.positive_volume_short bound dim lo hi
  omega

/-- Both claims start at the actual hit in the packed search, including
the saved list of insertion steps. The schedule comparison uses all walls. -/
theorem at_hit {k : ℕ} {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (bound : N = 2*n+r)
    (hit : (Reverse.scheduleLog T N k).1 = .hit (t,ds) j x y)
    (lo : 2 ≤ j) (hi : j < longLayer r) :
    (∑ X ∈ cuts s Z t j, (readKey A X).2)*j ≤ 406*(n*r) ∧
    ∀ l : List (Static.Wall n r N), l.Nodup → l.toFinset = cuts s Z t j →
      (scheduleWalls (cuts s Z t j) = l ↔
        l.Pairwise (fun X Y => toLex (readKey A Y).1 ≤ toLex (readKey A X).1)) := by
  have a := scheduleLog_contacts h good (show 2*n ≤ N by omega) hit
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  exact ⟨total a bound dim lo hi,actual_schedule a⟩

end UMP.UnitCost.Wall
