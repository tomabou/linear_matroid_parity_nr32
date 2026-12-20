import UMP.ShellRelaySpan

/-! # Nonzero emitted rows have distinct leading coordinates -/

namespace UMP.Shell.Relay

open UMP.Shell.Phase
variable {K X H E J : Type} [Field K] [AddCommGroup X] [Module K X]
    {x : H → X} {D : Submodule K X} {test : X → Bool} {scalars : List K}
    {slots : List H} {i j : H}

theorem inside (a : Reads D test scalars) (x : H → X) (l : List H) :
    Submodule.span K (Set.range (rows x test scalars l).get) ≤
      Submodule.span K (x '' {i | i ∈ l}) := by
  rw [get_span]
  induction l with
  | nil => simp [rows]
  | cons i l ih =>
    let M := Submodule.span K (x '' {j | j ∈ i :: l})
    have head : x i ∈ M := Submodule.subset_span ⟨i,List.mem_cons_self,rfl⟩
    apply Submodule.span_le.mpr
    intro v hv
    rcases List.mem_append.mp (show v ∈ probe x test scalars i l ++ rows x test scalars l from hv)
      with h|h
    · rcases probe_cases a x i l with e|⟨e,_⟩|⟨j,hj,c,e,_⟩ <;> simp [e] at h
      · exact h.symm ▸ head
      · rw [h]
        exact M.sub_mem head (M.smul_mem c
          (Submodule.subset_span ⟨j,List.mem_cons_of_mem _ hj,rfl⟩))
    · have sub : Submodule.span K (x '' {i | i ∈ l}) ≤ M :=
        Submodule.span_mono (Set.image_mono fun _ t => List.mem_cons_of_mem _ t)
      exact sub (ih (Submodule.subset_span h))

theorem cons_independent {l : List X} (v : X)
    (h : LinearIndependent K l.get) (free : v ∉ Submodule.span K (Set.range l.get)) :
    LinearIndependent K (v :: l).get := by
  have eq : (v::l).get = (Fin.cons v l.get : Fin (l.length + 1) → X) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [eq]
  exact h.finCons free

theorem independent (a : Reads D test scalars) (basis : LinearIndependent K x)
    (nd : slots.Nodup) : LinearIndependent K (rows x test scalars slots).get := by
  induction slots with
  | nil =>
    change LinearIndependent K (([] : List X).get : Fin 0 → X)
    exact linearIndependent_empty_type (ι := Fin 0)
  | cons i l ih =>
    obtain ⟨fresh,h⟩ := List.nodup_cons.mp nd
    have hi := ih h
    have f := basis.notMem_span_image (s := {j | j ∈ l}) (x := i) fresh
    rw [rows]
    rcases probe_cases a x i l with e|⟨e,_⟩|⟨j,hj,c,e,_⟩ <;> rw [e]
    · exact hi
    · exact cons_independent _ hi fun u => f (inside a x l u)
    · apply cons_independent _ hi
      intro hv
      let M := Submodule.span K (x '' {i | i ∈ l})
      have k : x j ∈ M := Submodule.subset_span ⟨j,hj,rfl⟩
      have sum := M.add_mem (inside a x l hv) (M.smul_mem c k)
      rw [sub_add_cancel] at sum
      exact f sum

theorem width (x : H → X) (test : X → Bool) (q : List K) (l : List H) :
    (rows x test q l).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have hx : (probe x test q i l).length ≤ 1 := by
      unfold probe
      split
      · exact le_rfl
      · split <;> simp
    rw [rows,List.length_append,List.length_cons]
    omega

end UMP.Shell.Relay
