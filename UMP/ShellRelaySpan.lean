import UMP.ShellRelayList

/-! # The emitted rows span every sparse exposure compatible with the tests -/

namespace UMP.Shell.Relay

open UMP.Shell.Phase
variable {K X H E J : Type} [Field K] [AddCommGroup X] [Module K X]
    {x : H → X} {D : Submodule K X} {test : X → Bool} {scalars : List K}
    {slots : List H} {i j : H}

theorem forced (a : Reads D test scalars) (m : i ∈ slots) (f : x i ∈ D) :
    x i ∈ space x test scalars slots := by
  induction slots with
  | nil => contradiction
  | cons j l ih =>
    rcases List.mem_cons.mp m with rfl|m
    · apply Submodule.subset_span
      exact show x i ∈ rows x test scalars (i :: l) by
        simp [rows,probe,(a.answer _).mpr f]
    · exact space_tail (ih m)

theorem free (a : Reads D test scalars) (m : i ∈ slots) (n : j ∈ slots)
    (live : x i ∉ D) (link : Linked x D i j) :
    Linked x (space x test scalars slots) i j := by
  induction slots generalizing i j with
  | nil => contradiction
  | cons b l ih =>
    have left {d} (mem : d ∈ l) (lb : x b ∉ D) (rel : Linked x D b d) :
        Linked x (space x test scalars (b::l)) b d := by
      obtain ⟨k,hk,c,nz,eq,row⟩ := probe_found a lb mem rel
      have h : Linked x D b k := ⟨c,nz,eq⟩
      have lnk : Linked x (space x test scalars (b::l)) b k :=
        ⟨c,nz,Submodule.subset_span (show _ ∈ rows x test scalars (b::l)
          from List.mem_append_left _ row)⟩
      exact lnk.trans ((ih hk mem (fun u => lb (h.forced u)) (h.symm.trans rel)).mono space_tail)
    rcases List.mem_cons.mp m with rfl|mi <;> rcases List.mem_cons.mp n with rfl|n
    · exact Linked.refl _ _ _
    · exact left n live link
    · exact (left mi (fun u => live (link.forced u)) link.symm).symm
    · exact (ih mi n live link).mono space_tail

theorem emitted [DecidableEq H] (a : Reads D test scalars) (cover : ∀ i, i ∈ slots) :
    Submodule.span K (published x D slots) ≤ space x test scalars slots := by
  apply Submodule.span_le.mpr
  rintro _ (⟨i,hi,v,rfl⟩|⟨k,i,j,c,hk,adj,_,val,rfl⟩)
  · exact forced a hi v
  obtain ⟨ip,jp⟩ := adj_mem adj
  have ki := (mem_chain.mp ip).2
  have kj := (mem_chain.mp jp).2
  obtain ⟨b,_,hb⟩ := free a (cover i) (cover j)
    (fun u => hk (ki.forced u)) (ki.symm.trans kj)
  rw [ratio_inherited (space_sub a x slots) (fun u => hk (kj.forced u)) val hb]
  exact hb

omit [AddCommGroup X] in
theorem get_span (v : List X) :
    Set.range v.get = {x | x ∈ v} := by
  ext x
  exact List.mem_iff_get.symm

variable [DecidableEq E] {P : Finset E} {s : Offer E X}

theorem exact_rows [DecidableEq H] (a : Reads (W K s.value s.base s.level (P ∩ s.inside)) test scalars)
    (cover : ∀ i, i ∈ slots) (sp : ∀ T, s.admits P T → TwoSparse K x (s.value T)) :
    Exact K s P (rows x test scalars slots).get := by
  apply exact_span
  rw [get_span]
  apply le_antisymm (space_sub a x slots)
  have h := span_published (P := P ∩ s.inside) (p := s.base) (f := s.level)
    (w := s.value) cover (fun T h e => sp T ⟨h,e⟩)
  exact h.ge.trans (emitted (x := x) a cover)

end UMP.Shell.Relay
