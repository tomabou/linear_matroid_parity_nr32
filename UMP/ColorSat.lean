import UMP.ColorSatDefs

/-!
# Reduction from positive equality clauses to Boolean binary clauses

Record the intended equality with one bit for each variable and value.
A true bit of a mentioned atom excludes every competing value. Therefore
choosing the first true value preserves every used positive atom. If a
variable has no true value, any default can be assigned without breaking
a clause. This avoids an unbounded disjunction to require a true bit.
-/

namespace UMP.ColorSat
variable {V D : Type} {values : List D} {C : List (Clause V D)}
    {c : Clause V D} {g : V × D → Bool} {f : V → D}

theorem first_eq [Inhabited D] {q : D → Bool} {d : D}
    (hd : d ∈ values) (ht : q d = true)
    (hu : ∀ e ∈ values, q e = true → e = d) : first q values = d := by
  induction values with
  | nil => contradiction
  | cons e es ih =>
    rw [first]
    split
    · exact hu e (List.mem_cons_self ..) ‹_›
    · refine ih ?_ (fun a ha => hu a (List.mem_cons_of_mem e ha))
      rcases List.mem_cons.mp hd with rfl|h
      · contradiction
      · exact h

variable [DecidableEq D]

theorem ban_spec {p : V × D} :
    TwoSat.Sat (ban values p) g ↔
      (g p = true → ∀ d ∈ values, g (p.1,d) = true → d = p.2) := by
  constructor
  · intro hs hp d hd h
    by_contra hn
    have he := hs _ (List.mem_map_of_mem (show d ∈ values.filter (fun e => e != p.2)
      from List.mem_filter.mpr ⟨hd,by simp [hn]⟩))
    simp [TwoSat.Holds,hp,h] at he
  · intro hs c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hd
    change g p = false ∨ g (p.1,d) = false
    cases hp : g p
    · exact .inl rfl
    · cases he : g (p.1,d)
      · exact .inr rfl
      · have := hs hp _ hm he
        simp [this] at hn

theorem emit_spec :
    TwoSat.Sat (emit values c) g ↔
      (g c.1 = true ∨ g c.2 = true) ∧
        TwoSat.Sat (ban values c.1) g ∧ TwoSat.Sat (ban values c.2) g := by
  constructor
  · intro hs
    exact ⟨hs _ (List.mem_cons_self ..),
      fun z hz => hs z (List.mem_cons_of_mem _ (List.mem_append_left _ hz)),
      fun z hz => hs z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))⟩
  · rintro ⟨h,hl,hr⟩ z hz
    rcases List.mem_cons.mp hz with rfl|hmem
    · exact h
    · exact (List.mem_append.mp hmem).elim (hl z) (hr z)

theorem encode_spec :
    TwoSat.Sat (encode values C) g ↔ ∀ c ∈ C, TwoSat.Sat (emit values c) g := by
  refine ⟨fun h c hc z hz => h z (List.mem_flatMap.mpr ⟨c,hc,hz⟩),?_⟩
  intro h z hz
  obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp hz
  exact h c hc z he

theorem bits_ban (values : List D) (f : V → D) (p : V × D) :
    TwoSat.Sat (ban values p) (bits f) := by
  apply ban_spec.mpr
  intro hp d _ hd
  simp only [bits,decide_eq_true_eq] at hp hd
  exact hd.symm.trans hp

theorem bits_sat (values : List D) (hs : Sat C f) :
    TwoSat.Sat (encode values C) (bits f) := by
  apply encode_spec.mpr
  intro c hc
  refine emit_spec.mpr ⟨?_,bits_ban _ _ _,bits_ban _ _ _⟩
  simpa [Holds,bits] using hs c hc

theorem encode_length (values : List D) (C : List (Clause V D)) :
    (encode values C).length ≤ (1+2*values.length)*C.length := by
  induction C with
  | nil => simp [encode]
  | cons c cs ih =>
    have bound (p : V × D) : (ban values p).length ≤ values.length := by
      rw [ban,List.length_map]
      exact List.length_filter_le _ _
    have := bound c.1
    have := bound c.2
    rw [show encode values (c::cs) = emit values c ++ encode values cs from rfl]
    rw [List.length_append,emit,List.length_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

variable [Inhabited D]

theorem decode_eq {p : V × D} (hv : ∀ d, d ∈ values)
    (hb : TwoSat.Sat (ban values p) g) (hp : g p = true) :
    decode values g p.1 = p.2 :=
  first_eq (hv p.2) hp (ban_spec.mp hb hp)

theorem decode_sat (hv : ∀ d, d ∈ values) (hs : TwoSat.Sat (encode values C) g) :
    Sat C (decode values g) := by
  intro c hc
  obtain ⟨h,hl,hr⟩ := emit_spec.mp (encode_spec.mp hs c hc)
  exact h.imp (decode_eq hv hl) (decode_eq hv hr)

variable [DecidableEq V]

theorem solve_spec (values : List D) (hv : ∀ d, d ∈ values) (C : List (Clause V D)) :
    match solve values C with
    | some f => Sat C f
    | none => ∀ f, ¬ Sat C f := by
  have hs := TwoSat.Parallel.solve_spec (encode values C)
  unfold solve
  cases e : TwoSat.Parallel.solve (encode values C) with
  | none =>
    rw [e] at hs
    exact fun f h => hs _ (bits_sat values h)
  | some g =>
    rw [e] at hs
    exact decode_sat hv hs

omit [Inhabited D] in
theorem run_count (values : List D) (C : List (Clause V D)) :
    2*(TwoSat.Parallel.run (encode values C)).2 ≤ 12*((1+2*values.length)*C.length) :=
  (TwoSat.Parallel.run_count _).trans (Nat.mul_le_mul_left _ (encode_length values C))

end UMP.ColorSat
