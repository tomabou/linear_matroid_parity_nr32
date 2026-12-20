import UMP.DictionaryThreeFour

/-!
# Deterministic length-three search on a supplied fundamental table

The two high columns are classified by their projective coordinates.
A root scan on the low rows then selects two different classes with
nonzero low minor. The numerical search takes only a table as input.
Its correctness theorem instantiates the table by the actual dictionary.
-/

namespace UMP.Dictionary.Three

open Finset Augment

variable {F X : Type} [Field F] [DecidableEq F]

def anchor (xs : List X) (v : X → F) : Option X :=
  xs.find? fun x => decide (v x ≠ 0)

def tag (xs : List X) (v : X → F) : X → F :=
  match anchor xs v with
  | none => 0
  | some a => fun x => v x / v a

theorem anchored {xs : List X} (covers : ∀ x, x ∈ xs) {v : X → F} (hv : v ≠ 0) :
    ∃ a, anchor xs v = some a ∧ v a ≠ 0 := by
  cases he : anchor xs v with
  | none =>
    apply (hv _).elim
    funext x
    simpa using List.find?_eq_none.mp he x (covers x)
  | some a => exact ⟨a,rfl,by simpa using List.find?_some he⟩

theorem color_iff {xs : List X} (covers : ∀ x, x ∈ xs) {u v : X → F}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    tag xs u ≠ tag xs v ↔ Root.Independent u v := by
  obtain ⟨a,ha,hua⟩ := anchored covers hu
  obtain ⟨b,hb,hvb⟩ := anchored covers hv
  rw [Root.independent_iff,ne_eq]
  apply not_congr
  constructor
  · intro eq
    have hh : ∀ z, u z * v b = v z * u a := by
      intro z
      apply (div_eq_div_iff hua hvb).mp
      simpa [tag,ha,hb] using congrFun eq z
    intro x y
    apply mul_right_cancel₀ hvb
    calc
      _ = (u x * v b) * v y := by ac_rfl
      _ = (u y * v b) * v x := by rw [hh,hh]; ac_rfl
      _ = _ := by ac_rfl
  · intro par
    have eq : anchor xs u = anchor xs v := by
      apply List.find?_congr
      intro x _
      have both : u x = 0 ↔ v x = 0 := by
        constructor
        · intro he
          exact (mul_eq_zero.mp (by rw [par a x,he,zero_mul] : u a * v x = 0)).resolve_left hua
        · intro he
          exact (mul_eq_zero.mp (by rw [par x b,he,mul_zero] : u x * v b = 0)).resolve_right hvb
      simp [both]
    have he : a = b := Option.some.inj (ha.symm.trans (eq.trans hb))
    subst b
    funext x
    simpa [tag,ha,hb,div_eq_div_iff hua hvb,mul_comm (v x)] using par x a

variable {r n : ℕ} {A : PairMatrix F r n} {s : Selection n} {Z : Finset (Fin r)}

abbrev Data (s : Selection n) (Z : Finset (Fin r)) (F : Type) :=
  Matrix (Index s Z) (Fin n × Bool) F

variable (M : Data s Z F)

def choice (j : Fin n) : Bool × F :=
  choose (Z.attach.sort (· ≤ ·)) (fun z => M (.inr z) (j,false)) (fun z => M (.inr z) (j,true))

def readHigh (j : Fin n) (z : ↥Z) : F := M (.inr z) (j,!(choice M j).1)

def readLow (i : ↥s) (a : Bool) (j : Fin n) : F :=
  if j ∈ s ∨ readHigh M j = 0 then 0 else
    M (.inl (i,a)) (j,(choice M j).1) + (choice M j).2 * M (.inl (i,a)) (j,!(choice M j).1)

def color (j : Fin n) := tag (Z.attach.sort (· ≤ ·)) (readHigh M j)

def probe (i : ↥s) : Option (Fin n × Fin n) :=
  Root.scan (List.finRange n) (readLow M i false) (readLow M i true) (color M)

def search : List ↥s → Option (Selection n)
  | [] => none
  | i :: is =>
    match probe M i with
    | none => search is
    | some (j,k) => some (replace i j k)

def run := search M (s.attach.sort (· ≤ ·))

theorem active {i : ↥s} {j : Fin n}
    (inc : Root.Incident (readLow M i false) (readLow M i true) j) :
    j ∉ s ∧ readHigh M j ≠ 0 := by
  by_contra! bad
  have off : j ∈ s ∨ readHigh M j = 0 := or_iff_not_imp_left.mpr bad
  simp [Root.Incident,readLow,off] at inc

variable (h : Completed A s Z)

theorem choice_eq (j : Fin n) : choice (fundamental h) j = pick h j := rfl

theorem high_eq {j : Fin n} (hj : j ∉ s) :
    readHigh (fundamental h) j = high h j := by
  funext z
  simp [readHigh,choice_eq,high,tight,Frozen.Chart.keepTight,Frozen.Chart.slack,
    Frozen.Chart.deadline,chart,hj,table,ordinary,z.property]

theorem low_eq (i : ↥s) (a : Bool) {j : Fin n} (hj : j ∉ s) (live : high h j ≠ 0) :
    readLow (fundamental h) i a j = low h i a j := by
  simp [readLow,choice_eq,high_eq h hj,live,low,tight,Frozen.Chart.keepTight,
    Frozen.Chart.slack,Frozen.Chart.deadline,chart,i.property,hj,table,ordinary]

theorem test_iff (i : ↥s) (j k : Fin n) :
    (Root.Cross (readLow (fundamental h) i false) (readLow (fundamental h) i true) j k ∧
      color (fundamental h) j ≠ color (fundamental h) k) ↔
    (j ∉ s ∧ k ∉ s ∧ Root.Cross (low h i false) (low h i true) j k ∧
      Root.Independent (high h j) (high h k)) := by
  constructor
  · rintro ⟨lo,col⟩
    obtain ⟨hj,vj⟩ := active _ lo.left
    obtain ⟨hk,vk⟩ := active _ lo.flip.left
    rw [high_eq h hj] at vj
    rw [high_eq h hk] at vk
    unfold color at col
    rw [high_eq h hj,high_eq h hk,color_iff (by intro; simp) vj vk] at col
    refine ⟨hj,hk,?_,col⟩
    simpa only [Root.Cross,low_eq h _ _ hj vj,low_eq h _ _ hk vk] using lo
  · rintro ⟨hj,hk,lo,hi⟩
    have vj : high h j ≠ 0 := by
      intro he
      obtain ⟨x,y,c⟩ := hi
      simp [he] at c
    have vk : high h k ≠ 0 := by
      intro he
      obtain ⟨x,y,c⟩ := hi
      simp [he] at c
    constructor
    · simpa only [Root.Cross,low_eq h _ _ hj vj,low_eq h _ _ hk vk] using lo
    · unfold color
      rw [high_eq h hj,high_eq h hk,color_iff (by intro; simp) vj vk]
      exact hi

theorem search_spec (b : Blocked A s) (xs : List ↥s) :
    match search (fundamental h) xs with
    | some t => Shortest A s t ∧ distance s t = 3
    | none => ∀ i ∈ xs, ∀ j k, j ∉ s → k ∉ s →
        Root.Cross (low h i false) (low h i true) j k →
        ¬ Root.Independent (high h j) (high h k) := by
  induction xs with
  | nil => simp [search]
  | cons i is ih =>
    have ha : Root.ScanSpec (readLow (fundamental h) i false)
        (readLow (fundamental h) i true) (color (fundamental h)) (probe (fundamental h) i) :=
      Root.scan_spec (List.finRange n) (by intro; simp) _ _ _
    rw [search]
    cases e : probe (fundamental h) i with
    | some p =>
      obtain ⟨j,k⟩ := p
      rw [e] at ha
      obtain ⟨hj,hk,lo,hi⟩ := (test_iff h i j k).mp ha
      exact from_cross h b i hj hk lo hi
    | none =>
      rw [e] at ha
      cases f : search (fundamental h) is with
      | some t => rw [f] at ih; exact ih
      | none =>
        rw [f] at ih
        intro i' hi j k hj hk lo highTest
        rcases List.mem_cons.mp hi with eq | tail
        · subst i'
          exact ha ⟨j,k,(test_iff h i j k).mpr ⟨hj,hk,lo,highTest⟩⟩
        · exact ih i' tail j k hj hk lo highTest

/-- A failed search raises the lower bound for every remaining gain.
The positive result names the new selection itself. -/
theorem run_spec (b : Blocked A s) :
    match run (fundamental h) with
    | some t => Shortest A s t ∧ distance s t = 3
    | none => ∀ t, Gain A s t → 5 ≤ distance s t := by
  have hx := search_spec h b (s.attach.sort (· ≤ ·))
  unfold run
  cases e : search (fundamental h) (s.attach.sort (· ≤ ·)) with
  | some t => rw [e] at hx; exact hx
  | none =>
    rw [e] at hx
    intro t g
    by_contra! small
    have lower := gain_bound b g
    have odd := g.length
    obtain ⟨i,j,k,hj,hk,_,lo,hi⟩ := to_cross h b g (by omega)
    exact hx i (by simp) j k hj hk lo hi

theorem run_after_unit [Fintype F] (A : PairMatrix F r n)
    (h : Completed A (UnitPhase.first A).2 Z) :
    match run (fundamental h) with
    | some t => Shortest A (UnitPhase.first A).2 t ∧ distance (UnitPhase.first A).2 t = 3
    | none => ∀ t, Gain A (UnitPhase.first A).2 t → 5 ≤ distance (UnitPhase.first A).2 t :=
  run_spec h (after_unit A)

end UMP.Dictionary.Three
