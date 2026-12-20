import UMP.FrozenTrace

/-!
# Tip confinement in a laminar merger history

Each new complete block includes the new pair and is disjoint from or
contains every earlier complete block. The new positions are outside all
earlier blocks. These set conditions imply pre-update tip protection, and
also bound every surviving tip's contacts after partial elimination.
-/

namespace UMP.Frozen.Pivot

variable {V F : Type*} [Field F] {A B : V → V → F} {ps : List (Pivot V)}
  {H : Pivot V → Set V} {q r : Pivot V}

/-- Order of complete blocks, with r created earlier than q. -/
def Before (H : Pivot V → Set V) (r q : Pivot V) : Prop :=
  q.row ∉ H r ∧ q.col ∉ H r ∧ (H r ⊆ H q ∨ Disjoint (H r) (H q))

/-- The complete block includes the inserted pair itself. -/
def Confined (H : Pivot V → Set V) (A : V → V → F) (q : Pivot V) : Prop :=
  q.row ∈ H q ∧ q.col ∈ H q ∧
    if q.tipRow then ∀ j ∉ H q, A q.row j = 0 else ∀ i ∉ H q, A i q.col = 0

theorem Confined.row_off (h : Confined H A q) (t : q.tipRow = true)
    {y : V} (hy : y ∉ H q) : A q.row y = 0 := by
  have c := h.2.2
  rw [ite_eq_left t] at c
  exact c y hy

theorem Confined.col_off (h : Confined H A q) (t : q.tipRow = false)
    {x : V} (hx : x ∉ H q) : A x q.col = 0 := by
  have c := h.2.2
  simp only [t,Bool.false_eq_true,ite_false] at c
  exact c x hx

theorem Before.homogeneous (b : Before H r q) {x y : V} (hx : x ∈ H r) (hy : y ∈ H r) :
    x ∈ H q ↔ y ∈ H q := by
  rcases b.2.2 with sub | dis
  · exact iff_of_true (sub hx) (sub hy)
  · exact iff_of_false (Set.disjoint_left.mp dis hx) (Set.disjoint_left.mp dis hy)

theorem Confined.after (hr : Confined H A r) (hq : Confined H A q)
    (order : r = q ∨ Before H r q ∨ Before H q r) :
    Confined H (q.eliminate A) r := by
  refine ⟨hr.1,hr.2.1,?_⟩
  split
  · rename_i tr
    intro j hj
    rw [eliminate,hr.row_off tr hj]
    rcases order with eq | later | earlier
    · subst q
      simp [hr.row_off tr hj]
    · simp [hr.row_off tr later.2.1]
    · cases tq : q.tipRow
      · simp [hq.col_off tq earlier.1]
      · rcases earlier.2.2 with sub | dis
        · simp [hq.row_off tq (fun h => hj (sub h))]
        · simp [hr.row_off tr (Set.disjoint_left.mp dis hq.2.1)]
  · rename_i tr
    have tr' : r.tipRow = false := Bool.eq_false_iff.mpr tr
    intro i hi
    rw [eliminate,hr.col_off tr' hi]
    rcases order with eq | later | earlier
    · subst q
      simp [hr.col_off tr' hi]
    · simp [hr.col_off tr' later.1]
    · cases tq : q.tipRow
      · rcases earlier.2.2 with sub | dis
        · simp [hq.col_off tq (fun h => hi (sub h))]
        · simp [hr.col_off tr' (Set.disjoint_left.mp dis hq.1)]
      · simp [hq.row_off tq earlier.2.1]

variable [DecidableEq V] {R C : Set V} {p : Insertion V V}

/-- A merge is represented by the membership indicator of its complete
block, on both sides of the rectangular matrix. -/
structure Merge (H : Pivot V → Set V) (p : Insertion V V) (q : Pivot V) : Prop where
  side : p.tipRow = q.tipRow
  row : q.row ∈ H q
  col : q.col ∈ H q
  rows : ∀ i, p.inRow i = true ↔ i ∈ H q
  cols : ∀ j, p.inCol j = true ↔ j ∈ H q

omit [DecidableEq V] in
theorem Merge.protects (m : Merge H p q) (hr : Confined H A r) (b : Before H r q) :
    p.Protected A r := by
  unfold Insertion.Protected
  split
  · rename_i tr
    intro j neq
    refine hr.row_off tr (fun hj => neq ?_)
    exact Bool.eq_iff_iff.mpr ((m.rows _).trans ((b.homogeneous hr.1 hj).trans (m.cols _).symm))
  · rename_i tr
    intro i neq
    refine hr.col_off (Bool.eq_false_iff.mpr tr) (fun hi => neq ?_)
    exact Bool.eq_iff_iff.mpr ((m.rows _).trans ((b.homogeneous hi hr.2.1).trans (m.cols _).symm))

theorem Merge.confined (m : Merge H p q) (v : p.Valid A) :
    Confined H (p.update q A) q := by
  refine ⟨m.row,m.col,?_⟩
  split
  · rename_i tq
    intro j hj
    have ne : j ≠ q.col := fun he => hj (he.symm ▸ m.col)
    simp only [Insertion.update,ite_eq_right ne,ite_true]
    by_contra bad
    exact hj ((m.cols _).mp (((p.contact_row A v _).mp bad).1.trans (m.side.trans tq)))
  · rename_i tq
    intro i hi
    have ne : i ≠ q.row := fun he => hi (he.symm ▸ m.row)
    simp only [Insertion.update,ite_eq_right ne,ite_true]
    by_contra bad
    exact hi ((m.rows _).mp (((p.contact_col A v _).mp bad).1.trans
      (by simp [m.side,tq])))

theorem Merge.preserves (m : Merge H p q) (v : p.Valid A)
    (hr : Confined H A r) (b : Before H r q) : Confined H (p.update q A) r := by
  have quiet := m.protects hr b
  have ne : r.row ≠ q.row := fun he => b.1 (he ▸ hr.1)
  have ne' : r.col ≠ q.col := fun he => b.2.1 (he ▸ hr.2.1)
  refine ⟨hr.1,hr.2.1,?_⟩
  cases tr : r.tipRow <;> simp [tr,Insertion.Protected] at quiet ⊢
  · intro i hi
    obtain ⟨a,f⟩ := p.protected_col A v quiet
    by_cases he : i = q.row <;> simp [Insertion.update,ne',he,a,f,hr.col_off tr hi]
  · intro j hj
    obtain ⟨a,f⟩ := p.protected_row A v quiet
    by_cases he : j = q.col <;> simp [Insertion.update,ne,he,a,f,hr.row_off tr hj]

/-- No tip or zero pattern assumption is made on the successive matrices. -/
inductive History (R C : Set V) (A : V → V → F) (H : Pivot V → Set V) :
    (V → V → F) → List (Pivot V) → Prop
  | base : History R C A H A []
  | add {B : V → V → F} {ps : List (Pivot V)} (p : Insertion V V) (q : Pivot V)
      (prior : History R C A H B ps) (valid : p.Valid B) (merge : Merge H p q)
      (row : q.row ∉ R) (col : q.col ∉ C)
      (earlier : ∀ r ∈ ps, Before H r q) :
      History R C A H (p.update q B) (q :: ps)

theorem History.confined (t : History R C A H B ps) : ∀ r ∈ ps, Confined H B r := by
  induction t with
  | base => simp
  | add p q _ valid merge _ _ earlier ih =>
    intro r hr
    rcases List.mem_cons.mp hr with eq | old
    · subst r
      exact merge.confined valid
    · exact merge.preserves valid (ih r old) (earlier r old)

theorem History.built (t : History R C A H B ps) : Built R C A B ps := by
  induction t with
  | base => exact .base
  | add p q prior valid merge row col earlier ih =>
    refine .add p q ih valid merge.side row col ?_
      (fun r hr => merge.protects (prior.confined r hr) (earlier r hr))
    intro r hr
    have c := prior.confined r hr
    have b := earlier r hr
    exact ⟨fun he => b.1 (he ▸ c.1),fun he => b.2.1 (he ▸ c.2.1)⟩

theorem History.comparable (t : History R C A H B ps) :
    ∀ r ∈ ps, ∀ q ∈ ps, r = q ∨ Before H r q ∨ Before H q r := by
  induction t with
  | base => simp
  | add p x _ _ _ _ _ earlier ih =>
    intro r hr q hq
    rcases List.mem_cons.mp hr with eq | r'
    · subst r
      rcases List.mem_cons.mp hq with eq | q'
      · exact .inl eq.symm
      · exact .inr (.inr (earlier q q'))
    · rcases List.mem_cons.mp hq with eq | q'
      · subst q
        exact .inr (.inl (earlier r r'))
      · exact ih r r' q q'

/-- Every remaining tip stays in its birth block, including after the
elimination of earlier buds to which it was adjacent. -/
theorem History.normalized_confined (t : History R C A H B ps)
    (del : Pivot V → Bool) :
    ∀ r ∈ ps, Confined H (run B (ps.filter del)) r := by
  have step : ∀ (ds : List (Pivot V)), ds ⊆ ps →
      ∀ M : V → V → F, (∀ q ∈ ps, Confined H M q) →
        ∀ r ∈ ps, Confined H (run M ds) r := by
    intro ds
    induction ds with
    | nil => exact fun _ _ c => c
    | cons q ds ih =>
      intro sub M c
      have hq := sub List.mem_cons_self
      apply ih (fun _ hr => sub (List.mem_cons_of_mem _ hr)) (q.eliminate M)
      exact fun r hr => (c r hr).after (c _ hq) (t.comparable r hr _ hq)
  exact step _ (fun _ h => (List.mem_filter.mp h).1) B t.confined

end UMP.Frozen.Pivot
