import UMP.WallFrontLevel
import UMP.WallExpandRestrict

/-! # Bidirectional transfer between the full front and its actual sublists -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H C : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {d : Plan n r N}
open Shell.Chain Shell.Chain.Probe
variable [Field F] [DecidableEq F]
variable {i k l : ℕ}
variable {ys : List (Records.Pair n r N F)}
  {z : Node n r N ⊕ Node n r N → F}

omit [DecidableEq F] in
theorem zero_independent (xs : List (Records.Pair n r N F)) (k : ℕ) :
    expandedTest s Z t j H ps xs k 0 = expandedTest s Z t j H ps xs 0 0 := by
  have both : Named.both (tightTable s Z t j ps) (stageMask s Z t j H k) 0 =
      Named.both (tightTable s Z t j ps) (stageMask s Z t j H 0) 0 := by
    ext x y
    cases x <;> cases y <;> simp [Named.both]
  simp only [expandedTest,numeric,raw,both]

omit [DecidableEq F] [Field F] in
theorem grade_off (x : Position xs.length) (nx : x ≠ test _) :
    recoveryGrade s Z t j H k xs x = recoveryGrade s Z t j H l xs x := by
  rcases x with u|u|(_|_)
  · rfl
  · rfl
  · rfl
  · exact (nx rfl).elim

omit [DecidableEq F] [Field F] in
theorem project_grade (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (k : ℕ) (q : Fin xs.length → Fin ys.length)
    (get : ∀ i, ys.get (q i) = xs.get i) :
    recoveryGrade s Z t j H k ys ∘ Shell.Chain.choose q id =
      recoveryGrade s Z t j H k xs := by
  funext u
  rcases u with i|i|(_|_) <;> simp only [Function.comp_apply,Shell.Chain.choose,Sum.map_inl,Sum.map_inr,id_eq,recoveryGrade,get]

omit [DecidableEq F] in
theorem project_vector (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (k : ℕ) (q : Fin xs.length → Fin ys.length)
    (get : ∀ i, ys.get (q i) = xs.get i) (x : Position xs.length) :
    recoveryVector s Z t j H k ys (Shell.Chain.choose q id x) =
      recoveryVector s Z t j H k xs x := by
  rcases x with i|i|(_|_) <;>
    simp only [recoveryVector,recoveryColumn,Shell.Chain.choose,Sum.map_inl,Sum.map_inr,id_eq,get]

omit [Field F] [DecidableEq F] in
theorem map_cover (ys : List (Records.Pair n r N F)) (w : List (Fin ys.length)) :
    ∃ q : Fin (w.map ys.get).length → Fin ys.length,
      (∀ i, ys.get (q i) = (w.map ys.get).get i) ∧ ∀ i ∈ w, ∃ j, q j = i := by
  let e : Fin (w.map ys.get).length ≃ Fin w.length := finCongr (List.length_map ..)
  refine ⟨w.get ∘ e,?_,?_⟩
  · intro i
    simp [e,finCongr]
  · intro i hi
    obtain ⟨a,eq⟩ := List.mem_iff_get.mp hi
    exact ⟨e.symm a,by rw [Function.comp_apply,Equiv.apply_symm_apply,eq]⟩

theorem project_low (low : beginAt s Z t j H + k ≤ t.tick H)
    (part : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (path : recovery s Z t j H ps xs k z) :
    let l := table s Z t j H prev
    ∃ u ∈ (rowAt s Z t j H ps prev k).now.map Prod.fst,
      recoveryGrade s Z t j H k l u = beginAt s Z t j H + k ∧
      recoveryVector s Z t j H k l u = z := by
  intro l
  rw [recovery,Recovered,ite_eq_left low] at path
  obtain ⟨x,r,gx,v⟩ := path
  have sub (i : Fin xs.length) : ∃ a, l.get a = xs.get i :=
    List.mem_iff_get.mp (part _ (xs.get_mem i))
  choose q get using sub
  have lift := Reach.project q (restrict_test s Z t j H ps k 0 q get)
    (project_grade s Z t j H k q get) r
  have grade : recoveryGrade s Z t j H k l (Shell.Chain.choose q id x) =
      beginAt s Z t j H+k :=
    (congrFun (project_grade s Z t j H k q get) x).trans gx
  refine ⟨_,?_,grade,(project_vector s Z t j H k q get x).trans v⟩
  unfold rowAt
  apply (forward_iff (indexed_mem _) _ _).mpr
  rw [zero_independent] at lift
  exact lift.move (fun y no => grade_off y no)
    (by change beginAt s Z t j H + k < 2*t.tick H+1-(beginAt s Z t j H+k); omega)

theorem restore_low (low : beginAt s Z t j H + k ≤ t.tick H)
    (u : Position (table s Z t j H prev).length)
    (m : u ∈ (rowAt s Z t j H ps prev k).now.map Prod.fst) :
    let ys := table s Z t j H prev
    let w := backtrack (rowAt s Z t j H ps prev k).history u
    let out := w.map ys.get
    (∀ p ∈ out, p ∈ ys) ∧ out.length = k ∧
      recoveryGrade s Z t j H k ys u = beginAt s Z t j H + k ∧
      recovery s Z t j H ps out k (recoveryVector s Z t j H k ys u) := by
  intro ys w out
  let a := recoveryGrade s Z t j H 0 ys
  let B := expandedTest s Z t j H ps ys 0 0
  let p := beginAt s Z t j H
  change u ∈ (forward B a (indexed a) p k).now.map Prod.fst at m
  have start : a (Probe.anchor _) = p := rfl
  have below : p+k < a (test _) := by
    change p+k < 2*t.tick H+1-(p+0)
    dsimp [p]
    omega
  have gu : a u = p+k := by
    have r := (forward_iff (indexed_mem a) k u).mp m
    generalize p+k = b at r ⊢
    cases r with
    | start => exact start
    | step _ _ goal _ => exact goal
  have nu : u ≠ Probe.test _ := by intro eq; exact below.ne (gu.symm.trans (congrArg a eq))
  have grade : recoveryGrade s Z t j H k ys u = p+k := (grade_off _ nu).trans gu
  refine ⟨?_,?_,grade,?_⟩
  · intro elt eltMem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp eltMem
    exact ys.get_mem i
  · exact (List.length_map ..).trans (backtrack_length (indexed_mem a) start below m)
  obtain ⟨q,get,cover⟩ := map_cover ys w
  obtain ⟨v,eq,pr⟩ := backtrack_in (indexed_mem a) k m q cover
  rw [recovery,Recovered,ite_eq_left low]
  refine ⟨v,?_,?_,?_⟩
  · dsimp only [a,B] at pr
    rw [restrict_test s Z t j H ps 0 0 q get,project_grade s Z t j H 0 q get] at pr
    rw [zero_independent]
    exact pr.move (fun y no => grade_off y no) below
  · rw [← project_grade s Z t j H k q get,Function.comp_apply,eq]
    exact grade
  · rw [← project_vector s Z t j H k q get,eq]

end UMP.HI.PhaseLink.Reduced.Static.Join
