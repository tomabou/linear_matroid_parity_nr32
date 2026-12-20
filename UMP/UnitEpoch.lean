import UMP.UnitSearchFront

/-!
# Discrete lifetimes of the cuts

A cut has a nonzero final dual weight precisely when it was maximal
at the end of at least one completed round. A page per completed
round suffices, including when arbitrarily many nested registrations
have the same timestamp.
-/
namespace UMP.UnitSearch
open HI HI.Config Finset

variable {V F : Type} {s t : State V F} {k i : ℕ} {H : Finset V} {c : Config V}

def By (s : State V F) (k : ℕ) := ∀ H ∈ s.cuts, s.tick H ≤ k

def Active (s : State V F) (i : ℕ) (H : Finset V) :=
  H ∈ s.cuts ∧ s.tick H ≤ i ∧ ∀ J ∈ s.cuts, H ⊂ J → i < s.tick J

theorem By.step (h : By s k) (a : Change s t k) : By t k := by
  intro J hj
  by_cases p : J ∈ s.cuts
  · rw [(a.keep _ p).2]; exact h _ p
  · exact (a.fresh _ hj p).le

theorem Change.prior (a : Change s t k) (lt : i < k) :
    Active t i H ↔ Active s i H := by
  constructor
  · rintro ⟨p,b,u⟩
    have old : H ∈ s.cuts := by
      by_contra n
      rw [a.fresh _ p n] at b
      omega
    rw [(a.keep _ old).2] at b
    refine ⟨old,b,fun J hj sub => ?_⟩
    rw [← (a.keep _ hj).2]
    exact u J (a.keep _ hj).1 sub
  · rintro ⟨p,b,u⟩
    refine ⟨(a.keep _ p).1,(a.keep _ p).2.symm ▸ b,fun J hj sub => ?_⟩
    by_cases m : J ∈ s.cuts
    · rw [(a.keep _ m).2]; exact u J m sub
    · rw [a.fresh _ hj m]; exact lt

variable [DecidableEq V]

theorem active_time (c : Config V) (lt : i < k) :
    Active s i H ↔ H ∈ s.cuts ∧ s.tick H ≤ i ∧ i < (c.view s).nextTick k H := by
  have test : i < (c.view s).nextTick k H ↔
      ∀ J ∈ s.cuts, H ⊂ J → i < s.tick J := by
    constructor
    · intro b J m sub
      exact b.trans_le (Finset.min'_le _ (s.tick J)
        (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨m,sub⟩))))
    · intro b
      suffices a : ∀ j ∈ (c.view s).above k H, i < j from a _ (min'_mem _ _)
      intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · exact lt
      obtain ⟨J,m,rfl⟩ := mem_image.mp mem
      exact b J (mem_filter.mp m).1 (mem_filter.mp m).2
  rw [test,Active]

theorem active_first (c : Config V) (s : State V F) (H : Finset V) (k : ℕ) :
    s.tick H < k ∧ Active s (s.tick H) H ↔
      H ∈ s.cuts ∧ s.tick H < (c.view s).nextTick k H := by
  have le : (c.view s).nextTick k H ≤ k := min'_le _ _ (mem_insert_self _ _)
  constructor
  · rintro ⟨lt,p⟩
    have m := (active_time c lt).mp p
    exact ⟨m.1,m.2.2⟩
  · rintro ⟨h,lt⟩
    exact ⟨lt.trans_le le,(active_time c (lt.trans_le le)).mpr ⟨h,le_rfl,lt⟩⟩

variable [Fintype V] {born : V → Option ℕ}

theorem Front.active (h : Front born s) (lim : By s k) :
    Active s k H ↔ ∃ b i, s.block b = b ∧ born b = some i ∧ body s b = H := by
  constructor
  · rintro ⟨m,_,last⟩
    obtain ⟨b,i,e,p,sub⟩ := h.cover _ m
    refine ⟨b,i,e,p,Finset.Subset.antisymm ?_ sub⟩
    have mem := (h.sound b i e p).1
    by_contra n
    exact (last _ mem ⟨sub,n⟩).not_ge (lim _ mem)
  · rintro ⟨b,i,e,p,rfl⟩
    have m := (h.sound b i e p).1
    refine ⟨m,lim _ m,?_⟩
    intro J n sub
    obtain ⟨x,mx⟩ := h.nonempty _ m
    obtain ⟨a,_,_,_,cover⟩ := h.cover _ n
    have same := (in_body.mp (cover (sub.1 mx))).1.symm.trans (in_body.mp mx).1
    exact (sub.2 (same ▸ cover)).elim

end UMP.UnitSearch
