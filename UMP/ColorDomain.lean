import UMP.ColorDomainDefs

/-!
# Positive equality clauses with unary restrictions

We test nonemptiness of each restricted domain before the Boolean
search. A satisfying bit assignment can always be extended at a
variable with no true bit by choosing an allowed value. The list of
variables only needs to cover those subject to a restriction. The
underlying variable type can be infinite.
-/

namespace UMP.ColorDomain
open ColorSat (Clause)
variable {V D : Type} {values : List D} {vars : List V} {C : List (Clause V D)}
  {ok : V → D → Bool} {f : V → D} {g : V × D → Bool}

theorem first_allowed [Inhabited D] {q : D → Bool} (h : values.any q = true) :
    q (ColorSat.first q values) = true := by
  induction values with
  | nil => contradiction
  | cons d ds ih =>
    rw [ColorSat.first]
    split
    · assumption
    · apply ih
      rw [List.any_cons,Bool.or_eq_true] at h
      exact h.resolve_left ‹_›

theorem Sat.inhabited (hv : ∀ d, d ∈ values) (vars : List V) (hs : Sat C ok f) :
    inhabited values vars ok = true := by
  exact List.all_eq_true.mpr fun x _ => List.any_eq_true.mpr ⟨f x,hv _,hs.2 x⟩

theorem paint_allowed [Inhabited D] (hx : ∀ x d, ok x d = false → x ∈ vars)
    (he : inhabited values vars ok = true) (g : V × D → Bool) (x : V) :
    ok x (paint values ok g x) = true := by
  dsimp only [paint]
  split
  · assumption
  · apply first_allowed
    exact List.all_eq_true.mp he x (hx _ _ (Bool.eq_false_iff.mpr ‹_›))

variable [DecidableEq D]

theorem encode_spec :
    TwoSat.Sat (encode values vars C ok) g ↔
      TwoSat.Sat (ColorSat.encode values C) g ∧
        ∀ x ∈ vars, ∀ d ∈ values, ok x d = false → g (x,d) = false := by
  constructor
  · intro h
    refine ⟨fun c hc => h c (List.mem_append_left _ hc),?_⟩
    intro x hx d hd ho
    have hm : (((x,d),false),((x,d),false)) ∈ forbid values ok x :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hd,by simp [ho]⟩)
    have hh := h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,hm⟩))
    exact hh.elim id id
  · rintro ⟨hs,ho⟩ c hc
    rcases List.mem_append.mp hc with h|h
    · exact hs _ h
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hd,hn⟩ := List.mem_filter.mp hd
    exact .inl (ho x hx d hd (by simpa using hn))

theorem Sat.bits (hs : Sat C ok f) (values : List D) (vars : List V) :
    TwoSat.Sat (encode values vars C ok) (ColorSat.bits f) := by
  refine encode_spec.mpr ⟨ColorSat.bits_sat values hs.1,?_⟩
  intro x _ d _ hn
  have he : f x ≠ d := by
    intro h
    rw [← h,hs.2] at hn
    contradiction
  simp [ColorSat.bits,he]

theorem encode_length (values : List D) (vars : List V)
    (C : List (Clause V D)) (ok : V → D → Bool) :
    (encode values vars C ok).length ≤
      (1+2*values.length)*C.length + values.length * vars.length := by
  rw [encode,List.length_append]
  refine Nat.add_le_add (ColorSat.encode_length values C) ?_
  induction vars with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    refine Nat.add_le_add ih ?_
    rw [forbid,List.length_map]
    exact List.length_filter_le _ _

variable [Inhabited D]

theorem paint_sat (hv : ∀ d, d ∈ values) (hx : ∀ x d, ok x d = false → x ∈ vars)
    (he : inhabited values vars ok = true) (hs : TwoSat.Sat (encode values vars C ok) g) :
    Sat C ok (paint values ok g) := by
  obtain ⟨hp,hn⟩ := encode_spec.mp hs
  have keep (p : V × D) (hb : TwoSat.Sat (ColorSat.ban values p) g)
      (ht : g p = true) : paint values ok g p.1 = p.2 := by
    have ha : ok p.1 p.2 = true := by
      cases h : ok p.1 p.2
      · have hh : g p = false := hn _ (hx _ _ h) _ (hv _) h
        rw [hh] at ht
        contradiction
      · rfl
    simp [paint,ColorSat.decode_eq hv hb ht,ha]
  refine ⟨?_,paint_allowed hx he g⟩
  intro c hc
  obtain ⟨h,hl,hr⟩ := ColorSat.emit_spec.mp (ColorSat.encode_spec.mp hp c hc)
  exact h.imp (keep _ hl) (keep _ hr)

variable [DecidableEq V]

theorem solve_spec (values : List D) (hv : ∀ d, d ∈ values)
    (vars : List V) (hx : ∀ x d, ok x d = false → x ∈ vars)
    (C : List (Clause V D)) :
    match solve values vars C ok with
    | some f => Sat C ok f
    | none => ∀ f, ¬ Sat C ok f := by
  unfold solve
  by_cases he : inhabited values vars ok = true
  · rw [ite_eq_left he]
    have hs := TwoSat.Parallel.solve_spec (encode values vars C ok)
    cases e : TwoSat.Parallel.solve (encode values vars C ok) with
    | none =>
      rw [e] at hs
      exact fun f h => hs _ (Sat.bits h values vars)
    | some g =>
      rw [e] at hs
      exact paint_sat hv hx he hs
  · rw [ite_eq_right he]
    exact fun _ h => he (Sat.inhabited hv vars h)

theorem sound (hv : ∀ d, d ∈ values) (hx : ∀ x d, ok x d = false → x ∈ vars)
    (h : solve values vars C ok = some f) : Sat C ok f := by
  have hs := solve_spec values hv vars hx C
  rw [h] at hs
  exact hs

theorem complete (hv : ∀ d, d ∈ values) (hx : ∀ x d, ok x d = false → x ∈ vars)
    (h : Sat C ok f) : ∃ g, solve values vars C ok = some g := by
  have hs := solve_spec values hv vars hx C
  cases he : solve values vars C ok with
  | some g => exact ⟨g,rfl⟩
  | none =>
    rw [he] at hs
    exact False.elim (hs f h)

omit [Inhabited D] in
theorem run_count (values : List D) (vars : List V)
    (C : List (Clause V D)) (ok : V → D → Bool) :
    2*(TwoSat.Parallel.run (encode values vars C ok)).2 ≤
      12*((1+2*values.length)*C.length + values.length * vars.length) :=
  (TwoSat.Parallel.run_count _).trans (Nat.mul_le_mul_left _ (encode_length values vars C ok))

end UMP.ColorDomain
