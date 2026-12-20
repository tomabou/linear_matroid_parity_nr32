import UMP.UnitBinOwner

/-!
# One fixed expression for the owner table and the linked lists

Compute the physical destinations from the desk references. The table
uses descending addresses so that prepending records restores the
original increasing order. All out-of-range stores are charged.
-/
namespace UMP.UnitCost.Bins
open UnitSearch HI.PhaseLink HI.PhaseLink.Reduced Finset
variable {F : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    (M : PairMatrix F r n)

def point : Code F Request ℕ :=
  let w : Code F Request ℕ := .pipe (.pipe .fst .fst) .size
  let i : Code F Request ℕ := .pipe (.both (.pipe w .dec) .snd) .minus
  .pipe (.both .fst i) destination

def owners : Code F Columns Input :=
  let w : Code F Columns ℕ := .pipe .fst .size
  .both w (.tab w point)

def dispatch : Code F Columns Positions.State := .pipe owners distribute

theorem point_spec (d : Desk (Site n r N)) (i : ℕ) :
    let z := point.run M (columns d,i)
    z.1 = value (columns d) (width n r N - 1 - i) ∧ z.2 ≤ 100 := by
  have e : point.run M (columns d,i) =
      let t := destination.run M (columns d,(columns d).1.size - 1 - i)
      (t.1,13+t.2+1) := rfl
  rw [e,show (columns d).1.size = width n r N by simp [columns,cells]]
  obtain ⟨h,cost⟩ := destination_spec M (columns d) (width n r N - 1 - i)
  exact ⟨h,by dsimp; omega⟩

def tags (d : Desk (Site n r N)) :=
  encode (width n r N) wallID (bidder d) (vertices n r N).reverse

theorem order (i : ℕ) (h : i < (vertices n r N).reverse.length) :
    wallID ((vertices n r N).reverse[i]) = width n r N - 1 - i := by
  rw [List.getElem_reverse]
  simp [vertices,atID_eq]

theorem build_eq (d : Desk (Site n r N)) :
    let z := build (width n r N) (fun i => point.run M (columns d,i))
    z.1 = (tags d).2 ∧ z.2 ≤ 2 + width n r N * 103 := by
  constructor
  · apply Array.ext
    · simp [build,tags,encode,vertices]
    · intro i hi _
      have h : i < (vertices n r N).reverse.length := by simpa [build,vertices] using hi
      have own := value_eq d ((vertices n r N).reverse[i]'h)
      rw [order] at own
      simp only [build,tags,encode,Array.getElem_ofFn,List.getElem_toArray,List.getElem_map]
      exact (point_spec M d i).1.trans own
  · apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ ∈ range (width n r N), (100+3) := sum_le_sum fun i _ =>
        Nat.add_le_add_right (point_spec M d i).2 3
      _ = _ := by simp [sum_const,smul_eq_mul]

theorem owners_eq (d : Desk (Site n r N)) :
    let z := owners.run M (columns d)
    z.1 = tags d ∧ z.2 ≤ 9 + 103*width n r N := by
  have size : (columns d).1.size = width n r N := by simp [columns,cells]
  obtain ⟨e,cost⟩ := build_eq M d
  simp only [owners,Code.run,size,e]
  exact ⟨rfl,by omega⟩

theorem dispatch_eq (d : Desk (Site n r N)) :
    let z := dispatch.run M (columns d)
    z.1 = (distribute.run M (tags d)).1 ∧ z.2 ≤ 35 + 197*width n r N := by
  obtain ⟨e,cost⟩ := owners_eq M d
  obtain ⟨_,linkCost⟩ := distribute_spec M (tags d)
  have size : (tags d).2.size = width n r N := by simp [tags,encode,vertices]
  rw [size,show (tags d).1 = width n r N by rfl] at linkCost
  simp only [dispatch,Code.run,e]
  exact ⟨trivial,by omega⟩


/-- The total allocation, copy, destination and list-link charges fall
within the actual page tariff, leaving 23 units per vertex and five
for control. The name and time columns need only a single scan. -/
theorem saved (a : Fin n → Bool) (b : Fin r → Bool)
    (m : Memory (Site n r N) F) :
    let p := shape a b N
    let z := dispatch.run M (columns m.desk)
    z.2 + (5 + 23 * p.width) ≤ (save p m).2 ∧
    ∀ x : Site n r N,
      let row := read p.vertices.reverse.toArray z.1.2.2 p.width (start z.1 (wallID x))
      row.1 = (page m.desk p.vertices).groups x ∧
        row.2 ≤ 8 + 12*((page m.desk p.vertices).groups x).length := by
  obtain ⟨eq,fee⟩ := dispatch_eq M m.desk
  constructor
  · change _ + (5 + 23 * width n r N) ≤ 40 + 220 * width n r N
    omega
  intro x
  have v := page_eq M (width n r N) (bidder m.desk) (vertices n r N)
    wallID_inj x (wallID_lt x)
  rw [show (vertices n r N).length = width n r N by simp [vertices]] at v
  have owner : put (fun _ => none) (bidder m.desk) (vertices n r N) = bidder m.desk := by
    funext y
    rw [put_eq,ite_eq_left ((UnitSearch.all _ _ _).2 y)]
  dsimp only [page,UnitSearch.shape]
  rw [eq,owner]
  exact v

end UMP.UnitCost.Bins
