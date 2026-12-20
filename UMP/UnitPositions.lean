import UMP.UnitDrive

/-! # Compact the active rows, and build the inverse positions, in one loop

The first part of the resulting state is the number of live rows.
No scans for individual positions are needed by the next phase.
The two arrays are distinct. An inactive row has inverse position equal
to the array size and never overwrites an entry of the direct map.
-/
namespace UMP.UnitCost.Positions

abbrev State := ℕ × Array ℕ × Array ℕ
abbrev Write := (ℕ × Bool) × (ℕ × ℕ) × (ℕ × ℕ)
abbrev Args := (Array Bool × ℕ) × State
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

def body : Code F Args Write :=
  let keep : Code F Args Bool := .pipe (.both .fst (.bit false)) .read
  let i : Code F Args ℕ := .pipe .fst .snd
  let m : Code F Args ℕ := .pipe (.pipe .fst .fst) .size
  let k : Code F Args ℕ := .pipe .snd .fst
  .branch keep
    (.both (.both (.pipe k .inc) (.bit false)) (.both (.both k i) (.both i k)))
    (.both (.both k (.bit false)) (.both (.both m .zero) (.both i m)))

def tables (F : Type) : Local F (Array ℕ × Array ℕ) ((ℕ × ℕ) × (ℕ × ℕ)) :=
  .bundle (.array .index) (.array .index)

def compact : Code F (Array Bool) State :=
  let empty : Code F (Array Bool) (Array ℕ) := .tab .size .zero
  .drive .index (tables F) .size .zero (.both empty empty) body

def blank (m : ℕ) : Array ℕ := Array.ofFn fun _ : Fin m => 0

def next (b : Array Bool) (i : ℕ) (s : State) : State :=
  if b[i]?.getD false then
    (s.1+1,s.2.1.setIfInBounds s.1 i,s.2.2.setIfInBounds i s.1)
  else (s.1,s.2.1,s.2.2.setIfInBounds i b.size)

variable (M : PairMatrix F r n) (b : Array Bool)

def step := (tables F).step (fun i s => body.run M ((b,i),s))

theorem step_spec (i : ℕ) (s : State) (size : s.2.1.size = b.size) :
    (step M b i s).1 = (next b i s,false) ∧ (step M b i s).2 ≤ 70 := by
  have skip : s.2.1.setIfInBounds b.size 0 = s.2.1 :=
    Array.setIfInBounds_eq_of_size_le size.le
  by_cases h : b[i]?.getD false = true <;>
    simp [step,tables,Local.step,Local.put,body,Code.run,next,h,skip]

theorem continue_step (i : ℕ) (s : State) : (step M b i s).1.2 = false := by
  by_cases h : b[i]?.getD false = true <;>
    simp [step,tables,Local.step,body,Code.run,h]

def result (m : ℕ) := stopping (step M b) (List.range m) (0,blank b.size,blank b.size)

def labels (b : Array Bool) (m : ℕ) :=
  (List.range m).filter fun i => b[i]?.getD false

structure Valid (b : Array Bool) (m : ℕ) (s : State) : Prop where
  direct : s.2.1.size = b.size
  inverse : s.2.2.size = b.size
  count : s.1 = (labels b m).length
  order : ∀ j < s.1, s.2.1[j]? = (labels b m)[j]?
  rank : ∀ i < m, s.2.2[i]? = some (if b[i]?.getD false then (labels b i).length else b.size)

theorem valid_next {m : ℕ} {s : State} (h : Valid b m s) (le : m < b.size) :
    Valid b (m+1) (next b m s) := by
  have hl : s.1 ≤ m := h.count.le.trans (by
    unfold labels
    exact (List.length_filter_le _ _).trans_eq List.length_range)
  have hr : s.1 < s.2.1.size := by rw [h.direct];omega
  have ht : m < s.2.2.size := by rw [h.inverse];exact le
  have eq : labels b (m+1) = labels b m ++ (if b[m]?.getD false then [m] else []) := by
    by_cases hm : b[m]?.getD false = true <;> simp [labels,List.range_succ,hm]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold next
    split <;> simp [h.direct]
  · unfold next
    split <;> simp [h.inverse]
  · unfold next
    split <;> simp_all only [↓reduceIte,List.length_append,List.length_cons,
      List.length_nil,h.count,Nat.add_zero,Bool.false_eq_true]
  · intro j hj
    rw [eq]
    by_cases hb : b[m]?.getD false = true
    · simp only [next,hb,↓reduceIte] at hj ⊢
      by_cases he : s.1 = j
      · subst j
        rw [Array.getElem?_setIfInBounds_self_of_lt hr,h.count,List.getElem?_concat_length]
      · have hj' : j < s.1 := by omega
        rw [Array.getElem?_setIfInBounds_ne he,h.order j hj',
          List.getElem?_append_left (hj'.trans_eq h.count)]
    · simp [next,hb] at hj ⊢
      exact h.order j hj
  · intro i hi
    by_cases hm : m = i
    · subst i
      by_cases hb : b[m]?.getD false = true <;>
        simp [next,hb,Array.getElem?_setIfInBounds_self_of_lt ht,h.count]
    · have old := h.rank i (by omega)
      by_cases hb : b[m]?.getD false = true <;> simp [next,hb,hm,old]

theorem result_spec (m : ℕ) (le : m ≤ b.size) :
    Valid b m (result M b m).1 ∧ (result M b m).2 ≤ 1 + 73*m := by
  induction m with
  | zero =>
    simp only [result,List.range_zero,stopping]
    exact ⟨⟨by simp [blank],by simp [blank],rfl,by simp,by simp⟩,by simp⟩
  | succ m ih =>
    obtain ⟨valid,cost⟩ := ih (by omega)
    have h := step_spec M b m _ valid.direct
    have e : result M b (m+1) = ((step M b m (result M b m).1).1.1,
        (result M b m).2 + ((step M b m (result M b m).1).2+3)) := by
      unfold result
      rw [List.range_succ,stopping_append _ (continue_step M b)]
    rw [e,h.1]
    exact ⟨valid_next b valid le,by dsimp; have := h.2; omega⟩

theorem compact_spec :
    let z := compact.run M b
    Valid b b.size z.1 ∧ z.2 ≤ 21 + 89*b.size := by
  obtain ⟨valid,cost⟩ := result_spec M b b.size le_rfl
  unfold compact
  simp only [drive_spec]
  simp only [Code.run,build,Finset.sum_const,Finset.card_range,
    smul_eq_mul,Local.copy,tables,Array.size_ofFn]
  refine ⟨valid,?_⟩
  unfold result blank step tables at cost
  omega

end UMP.UnitCost.Positions
