import UMP.DictionaryFrozen
import UMP.UnitMinor

/-!
# A direct frozen dictionary for length three

Once all length-one gains are blocked, the singleton rows of each unused
pair span at most a line. A determinant-one operation within that pair
makes one column vanish on all singleton rows. Give that column level 1
and its partner level 3. The old selected pairs have levels 2 and 2.
This chart has no cuts or auxiliary pairs. Its signed exchange minors
agree with the original ones, even on a cumulative support.
-/

namespace UMP.Dictionary.Three

open Augment Finset UnitPhase

variable {F ι : Type} [Field F] [DecidableEq ι] [Fintype ι]

def shear (M : Matrix ι ι F) (mate : ι → ι) (c : ι → F) (S : Finset ι) : Matrix ι ι F :=
  Matrix.of fun i j => if j ∈ S then M i j + c j * M i (mate j) else M i j

theorem shear_det (M : Matrix ι ι F) (mate : ι → ι) (c : ι → F) (S : Finset ι)
    (ok : ∀ j ∈ S, mate j ∉ S) : (shear M mate c S).det = M.det := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : shear M mate c ∅ = M := by ext; simp [shear]
    rw [eq]
  | @insert j S out ih =>
    have hm := ok j (mem_insert_self _ _)
    have ne : j ≠ mate j := fun he => hm (he ▸ mem_insert_self _ _)
    have hs : mate j ∉ S := fun h => hm (mem_insert_of_mem h)
    let N := shear M mate c S
    have eq : shear M mate c (insert j S) =
        N.updateCol j (fun i => N i j + c j • N i (mate j)) := by
      ext i k
      by_cases hk : k = j
      · subst k
        simp [N,shear,hs,out]
      · simp [N,shear,hk]
    rw [eq,Matrix.det_updateCol_add_smul_self _ ne]
    exact ih (fun x hx hx' => ok x (mem_insert_of_mem hx) (mem_insert_of_mem hx'))

variable {r n : ℕ} {A : PairMatrix F r n} {s t : Selection n} {Z W : Finset (Fin r)}

def Blocked (A : PairMatrix F r n) (s : Selection n) : Prop :=
  ∀ j ∉ s, ¬Independent A (insert j s)

/-- A pivot scan on the first residual column gives the changed side and
the multiple of the other column to add. -/
def choose [DecidableEq F] {X : Type} (xs : List X) (u v : X → F) : Bool × F :=
  match xs.find? (fun z => decide (u z ≠ 0)) with
  | none => (false,0)
  | some z => (true,-(v z / u z))

theorem choose_spec [DecidableEq F] {X : Type} (xs : List X) (hx : ∀ z, z ∈ xs)
    (a : Bool → X → F) (cross : ∀ x y, ¬ Root.Cross (a false) (a true) x y)
    (y : X) :
    let q := choose xs (a false) (a true)
    a q.1 y + q.2 * a (!q.1) y = 0 := by
  unfold choose
  split
  · rename_i hn
    have h := List.find?_eq_none.mp hn y (hx y)
    simp at h
    simp [h]
  · rename_i x h
    have hx' : a false x ≠ 0 := by simpa using List.find?_some h
    have he : a false x * a true y = a false y * a true x := not_not.mp (cross x y)
    simp only [Bool.not_true,neg_mul]
    apply mul_left_cancel₀ hx'
    rw [mul_zero,mul_add,mul_neg,← mul_assoc,mul_div_cancel₀ _ hx',he,mul_comm,add_neg_cancel]

noncomputable section

variable (h : Completed A s Z) (e : ↥(removed s t Z W) ≃ Fresh s t)

def pick [DecidableEq F] (j : Fin n) : Bool × F :=
  choose (Z.attach.sort (· ≤ ·)) (residual h j false) (residual h j true)

theorem pick_zero [DecidableEq F] (blocked : Blocked A s) {j : Fin n} (hj : j ∉ s) (z : ↥Z) :
    residual h j (pick h j).1 z + (pick h j).2 * residual h j (!(pick h j).1) z = 0 :=
  choose_spec _ (by intro; simp) (residual h j)
    (fun x y hit => blocked j hj ((unit_minor h hj).mpr ⟨x,y,hit⟩)) z

def side : Fin 0 → Bool := fun _ => false

variable (q : Fin n → Bool × F)

def table : Vertex n r 0 → Vertex n r 0 → F
  | x, .inl (j,b) =>
    if j ∈ s then 0
    else if b = (q j).1 then
      ordinary h x (.inl (j,b)) + (q j).2 * ordinary h x (.inl (j,!b))
    else ordinary h x (.inl (j,b))
  | _, _ => 0

def enumeration : (↥(removed s t Z W) ⊕ Fin 0) ≃ Fresh s t :=
  (Equiv.sumEmpty _ _).trans e

def partner (j : ↥(removed s t Z W) ⊕ Fin 0) : ↥(removed s t Z W) ⊕ Fin 0 :=
  (enumeration e).symm ((enumeration e j).1,!(enumeration e j).2)

def lows : Finset (↥(removed s t Z W) ⊕ Fin 0) :=
  univ.filter fun j => (enumeration e j).2 = (q (enumeration e j).1.val).1

omit [Field F] in
theorem mate_out (j) (hj : j ∈ lows e q) : partner e j ∉ lows e q := by
  have a := (mem_filter.mp hj).2
  simp only [lows,mem_filter,partner,Equiv.apply_symm_apply,a]
  simp

theorem new_column (j) :
    (view e side).col j = Sum.inl (name (enumeration e j)) := by
  cases j with
  | inl j => rfl
  | inr j => exact Fin.elim0 j

/-- Every square exchange test is preserved, regardless of its length. -/
theorem table_det :
    ((view e side).minor (table h q)).det = (minor h e).det := by
  let c := fun j => (q (enumeration e j).1.val).2
  have eq : (view e side).minor (table h q) =
      shear ((view e side).minor (ordinary h)) (partner e) c (lows e q) := by
    ext i j
    have hj : (enumeration e j).1.val ∉ s := (mem_sdiff.mp (enumeration e j).1.property).2
    simp [Frozen.Selection.minor,new_column,name,table,hj,shear,lows,c,partner]
  rw [eq,shear_det _ _ _ _ (mate_out e q)]
  unfold side
  rw [(ordinary_realizes h).det_factor e,
    Matrix.det_isEmpty,one_mul]

def chart (s : Selection n) (q : Fin n → Bool × F) : Frozen.Chart (Vertex n r 0) where
  d := 3
  level
    | .inl (j,b) => if j ∈ s then 2 else if b = (q j).1 then 1 else 3
    | .inr _ => 0
  cuts := ∅
  weight := fun _ => 0

omit [Field F] in
theorem admissible : (chart s q).Admissible (support e side) := by
  refine ⟨covers e side,by simp [chart],?_,by simp [chart],by simp [chart],by simp [chart],?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rfl
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    cases he : (q j).1 <;> by_cases hj : j ∈ s <;>
      simp [Frozen.Chart.slack,Frozen.Chart.deadline,realPair,chart,hj,he]
  · intro x hx
    obtain ⟨i,_,_⟩ := mem_image.mp hx
    exact Fin.elim0 i

variable [DecidableEq F]

theorem feasible (blocked : Blocked A s) :
    (chart s (pick h)).Feasible (table h (pick h)) := by
  rintro x (⟨j,b⟩|y) hn
  · have hj : j ∉ s := by
      intro hj
      exact hn (by simp [table,hj])
    rcases x with ⟨i,c⟩|z|⟨a,_⟩
    · have hi : i ∈ s := by
        by_contra hi
        exact hn (by simp [table,hj,ordinary,hi])
      by_cases he : b = (pick h j).1 <;>
        simp [Frozen.Chart.slack,Frozen.Chart.deadline,chart,hj,hi,he]
    · have he : b ≠ (pick h j).1 := by
        intro he
        subst b
        apply hn
        by_cases hz : z ∈ Z
        · simpa [table,hj,ordinary,hz,UnitPhase.residual] using pick_zero h blocked hj ⟨z,hz⟩
        · simp [table,hj,ordinary,hz]
      simp [Frozen.Chart.slack,Frozen.Chart.deadline,chart,hj,he]
    · exact Fin.elim0 a
  · exact (hn rfl).elim

def tight := (chart s (pick h)).keepTight (table h (pick h))

/-- The signed minor is unchanged after erasing all contacts from old
pairs to the high endpoints of unused pairs. -/
theorem tight_det (blocked : Blocked A s) {k : ℕ} (singles : (Z \ W).card = 2*k)
    (len : distance s t = 3*k) :
    ((view e side).minor (tight h)).det = (minor h e).det := by
  have hq := (single_count e side).trans singles
  have hd : ((support e side).real.card : ℤ) = k * (chart (r := r) s (pick h)).d := by
    rw [real_count,len]
    simp [chart,mul_comm]
  exact ((admissible e (pick h)).det_keepTight (feasible h blocked) rfl hq hd).trans
    (table_det h e (pick h))

theorem tight_exchange (blocked : Blocked A s) {k : ℕ} (hw : W ⊆ Z)
    (singles : (Z \ W).card = 2*k) (len : distance s t = 3*k) :
    ((view e side).minor (tight h)).det ≠ 0 ↔ Completed A t W := by
  rw [tight_det h e blocked singles len,minor_iff h e hw]

include h in
theorem cumulative_bound (blocked : Blocked A s) {k : ℕ} (hw : W ⊆ Z)
    (singles : (Z \ W).card = 2*k) (ht : Completed A t W) :
    3*k ≤ distance s t := by
  let f := Fintype.equivOfCardEq ((dimensions (t := t) h hw).mpr ht.2)
  have hn : ((view f side).minor (table h (pick h))).det ≠ 0 := by
    rw [table_det]
    exact (minor_iff h f hw).mpr ht
  have bound := (admissible f (pick h)).det_bound (feasible h blocked) rfl
    ((single_count f side).trans singles) hn
  rw [real_count] at bound
  change k * (3 : ℤ) ≤ (distance s t : ℤ) at bound
  omega

theorem after_unit [Fintype F] (A : PairMatrix F r n) : Blocked A (first A).2 := by
  intro i hi ht
  obtain ⟨g,len⟩ := accepted hi ht
  have := UnitPhase.blocked A g.1
  omega

omit [DecidableEq F] in
theorem gain_bound (blocked : Blocked A s) (g : Gain A s t) : 3 ≤ distance s t := by
  by_contra! lt
  have := g.length
  obtain ⟨i,hi,rfl⟩ := (unit_iff g).mp (by omega)
  exact blocked i hi g.1

theorem length_three_iff (blocked : Blocked A s) (len : distance s t = 3) :
    Gain A s t ↔ ∃ W ⊆ Z, (Z \ W).card = 2 ∧
      ∃ f : ↥(removed s t Z W) ≃ Fresh s t,
        ((view f side).minor (tight h)).det ≠ 0 := by
  constructor
  · intro g
    have st : Shortest A s t := ⟨g,fun _ gu => len.le.trans (gain_bound blocked gu)⟩
    obtain ⟨W,hw,hc,hs⟩ := shortest_completed h st
    let f := Fintype.equivOfCardEq ((dimensions (t := t) h hw).mpr hc.2)
    exact ⟨W,hw,hs,f,(tight_exchange h f blocked (k := 1) hw hs len).mpr hc⟩
  · rintro ⟨W,hw,hs,f,hn⟩
    rw [tight_det h f blocked (k := 1) hs len] at hn
    exact (sound h ⟨hw,f,hn⟩ hs).1

/-- The first sweep of the actual solver gives a chart satisfying all
length-three determinant tests at once, for all cumulative supports. -/
theorem after_unit_frozen [Fintype F] (A : PairMatrix F r n) :
    ∃ (Z : Finset (Fin r)) (h : Completed A (first A).2 Z),
      (chart (first A).2 (pick h)).Feasible (table h (pick h)) ∧
      ∀ (t : Selection n) (W : Finset (Fin r)) (k : ℕ),
        ∀ f : ↥(removed (first A).2 t Z W) ≃ Fresh (first A).2 t,
        W ⊆ Z → (Z \ W).card = 2*k →
        (Completed A t W → 3*k ≤ distance (first A).2 t) ∧
        (distance (first A).2 t = 3*k →
          (((view f side).minor (tight h)).det = (minor h f).det ∧
            (((view f side).minor (tight h)).det ≠ 0 ↔ Completed A t W))) := by
  have hi : Independent A (first A).2 :=
    (sweep_spec (List.finRange n) (independent_empty A)).feasible
  have empty : Submodule.span F (Set.range (columns A ∅)) ≤
      Submodule.span F (Set.range (columns A (first A).2)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,_⟩,_⟩
    exact (Finset.notMem_empty _ j.property).elim
  obtain ⟨Z,_,h⟩ := retain_singletons (initial A) hi empty
  have b := after_unit A
  refine ⟨Z,h,feasible h b,?_⟩
  intro t W k f hw hs
  exact ⟨cumulative_bound h b hw hs,
    fun len => ⟨tight_det h f b hs len,tight_exchange h f b hw hs len⟩⟩

end
end UMP.Dictionary.Three
