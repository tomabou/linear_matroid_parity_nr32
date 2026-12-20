import UMP.ShellTransition

/-!
# Assembling the occupied layer

A single nonzero extension is required to have a refinement into real
and child advances, with sizes read from the two actual supports.
No decomposition of the exposure space into the three types is assumed.
-/
namespace UMP.Shell.Fold

variable {F V E A J : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq E]
variable {D t m f p a l g : ℕ} {P Q inside : Finset E} {w : Finset E → V}

omit [AddCommGroup V] in
/-- Removing the new part of a child leaves exactly the required level,
even if the child already had a nonempty committed support. -/
theorem mem_moved (w : Finset E → V) (sub : P ⊆ Q) (level : p + Q.card = f)
    (ht : a + (P ∩ inside).card = t) (hl : a + (Q ∩ inside).card = l)
    (hg : g+l = t+f) : w Q ∈ moved w inside P p a g l := by
  let R := Q \ inside ∪ P
  have hr : R ∩ inside = P ∩ inside := by
    ext e
    simp only [R,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]
    tauto
  have he : R ∪ Q ∩ inside = Q := by
    rw [show R = Q \ inside ∪ P from rfl,Finset.union_right_comm,Finset.sdiff_union_inter,
      Finset.union_eq_left.mpr sub]
  have hs : P ∩ inside ⊆ Q ∩ inside := Finset.inter_subset_inter sub le_rfl
  obtain ⟨_,_,hc⟩ := Restore.merge_child hr hs Finset.inter_subset_right
  rw [he] at hc
  exact ⟨R,Q ∩ inside,⟨Finset.subset_union_right,by omega,hr,hs,
    Finset.inter_subset_right,hl⟩,congrArg w he⟩

/-- Annotation accompanying an extension. Real lines are labeled by their
low start (none for a line inside a child). A child step records its old
and new levels, computed by restriction of the actual subsets. -/
def Accounts (A : Type*) (D p m f : ℕ) (P Q : Finset E) (direct : E → Option ℕ)
    (inside : J → Finset E) (base : J → ℕ) : Prop :=
  ∃ s : List (Gate D A), Extends p m f s ∧ ∀ x ∈ s,
    (∃ e ∈ Q, e ∉ P ∧ direct e = some x.t ∧ x.u = x.t+1 ∧ 2*x.t < D) ∨
    (∃ i, base i + (P ∩ inside i).card = x.t ∧ base i + (Q ∩ inside i).card = x.u ∧
      (x.t+x.u < D ∨ x.t ≤ m))

/-- Exact occupied update, with one hypothesis per local cofactor law.
The three paired hypotheses are exactly the results of
`Occupied.real_space`, `Occupied.child_space`, and `inherited_space`.
The forward inclusion separates every genuine support by its unique
folded occurrence. The reverse inclusion realizes each enabled branch. -/
theorem Occupied.propagate (o : Occupied D t m f)
    (direct : E → Option ℕ) (inside : J → Finset E) (base : J → ℕ)
    (real : E → Submodule F V) (child : J → ℕ → Submodule F V)
    (inheritance : J → Submodule F V)
    (accounts : ∀ Q, P ⊆ Q → p + Q.card = f → w Q ≠ 0 →
      Accounts A D p m f P Q direct inside base)
    (hr : ∀ e, e ∉ P ∧ direct e = some t →
      Submodule.span F (inserted w P p f e) = real e ∧
      Submodule.span F (inserted w P p f e) ≤ W F w p f P)
    (hc : ∀ i l, base i + (P ∩ inside i).card = t ∧ t < l ∧ l < f ∧ m ≤ D-l →
      Submodule.span F (moved w (inside i) P p (base i) (D-l) l) = child i l ∧
      Submodule.span F (moved w (inside i) P p (base i) (D-l) l) ≤ W F w p f P)
    (hi : ∀ i, base i + (P ∩ inside i).card = m →
      Submodule.span F (moved w (inside i) P p (base i) m f) = inheritance i ∧
      Submodule.span F (moved w (inside i) P p (base i) m f) ≤ W F w p f P) :
    W F w p f P =
      (⨆ e, ⨆ (_ : e ∉ P ∧ direct e = some t), real e) ⊔
      (⨆ i, ⨆ l, ⨆ (_ : base i + (P ∩ inside i).card = t ∧ t < l ∧ l < f ∧ m ≤ D-l),
        child i l) ⊔
      (⨆ i, ⨆ (_ : base i + (P ∩ inside i).card = m), inheritance i) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨Q,sub,level,rfl⟩
    by_cases hz : w Q = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨s,he,hact⟩ := accounts Q sub level hz
    obtain ⟨x,b,c,hs,huse,_⟩ := o.unique he
    have hx : x ∈ s := by rw [hs]; simp
    rcases hact x hx with ⟨e,heq,hep,hd,ht⟩ | ⟨i,ht,hu,ha⟩
    · have ha : Admissible (fun _ => True) m x := ⟨fun _ => ht,fun h => (h trivial).elim⟩
      rcases o.classify he hx huse ha with ⟨_,ht',_⟩ | ⟨h,_⟩ | ⟨h,_⟩
      · rw [ht'] at hd
        have he' := Finset.card_erase_add_one heq
        refine Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem ⟨hep,hd⟩ ?_)))
        rw [← (hr e ⟨hep,hd⟩).1]
        exact Submodule.subset_span ⟨Q.erase e,Finset.subset_erase.mpr ⟨sub,hep⟩,by omega,
          Finset.notMem_erase _ _,congrArg w (Finset.insert_erase heq)⟩
      · exact (h trivial).elim
      · exact (h trivial).elim
    · have ha' : Admissible (fun _ => False) m x := ⟨False.elim,fun _ => ha⟩
      rcases o.classify he hx huse ha' with ⟨h,_⟩ | ⟨_,ht',hl,hf,hm⟩ | ⟨_,ht',hu',_⟩
      · exact h.elim
      · rw [ht'] at ht
        refine Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem x.u
            (Submodule.mem_iSup_of_mem ⟨ht,hl,hf,hm⟩ ?_))))
        rw [← (hc i x.u ⟨ht,hl,hf,hm⟩).1]
        have hcomp := o.comp
        exact Submodule.subset_span (mem_moved w sub level ht hu (by omega))
      · rw [ht'] at ht
        rw [hu'] at hu
        refine Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem ht ?_))
        rw [← (hi i ht).1]
        exact Submodule.subset_span (mem_moved w sub level ht hu rfl)
  · refine sup_le (sup_le (iSup_le fun e => iSup_le fun h => ?_)
      (iSup_le fun i => iSup_le fun l => iSup_le fun h => ?_))
      (iSup_le fun i => iSup_le fun h => ?_)
    · rw [← (hr e h).1]
      exact (hr e h).2
    · rw [← (hc i l h).1]
      exact (hc i l h).2
    · rw [← (hi i h).1]
      exact (hi i h).2

end UMP.Shell.Fold
