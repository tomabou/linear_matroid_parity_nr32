import UMP.HIRoundInvariant
import UMP.HIRoundRegister

/-!
# The generated laminar clock

A cut created in round j has timestamp 2j+1. Compute its weight by
finding the first strictly containing timestamp or using the root
if there is no parent. Equal timestamps give zero-weight cuts.
-/

namespace UMP.HI.Model.Frame
open Frozen Finset

variable {S V F : Type} {m : Model S V} {f g : Frame V F} {s : S}
  {k j : ℕ} {H K : Finset V}

/-- Monotone timestamps are proved from the order of the executed rounds. -/
structure Timed (f : Frame V F) (k : ℕ) : Prop where
  nest : f.Nested
  nonempty : ∀ H ∈ f.cuts, H.Nonempty
  bound : ∀ H ∈ f.cuts, f.tick H ≤ k
  mono : ∀ H ∈ f.cuts, ∀ K ∈ f.cuts, H ⊆ K → f.tick H ≤ f.tick K

theorem Timed.empty (h : f.cuts = ∅) : f.Timed 0 := by
  constructor <;> simp [Nested,h]

theorem Timed.later (t : f.Timed k) : f.Timed (k+1) :=
  ⟨t.nest,t.nonempty,fun H h => Nat.le_succ_of_le (t.bound H h),t.mono⟩

variable [DecidableEq V]

theorem Timed.enlarge (t : f.Timed k) (h : f.Enlarge H) (A : V → V → F) (o : Tree V) :
    (f.add k H A o).Timed k := by
  have old {J : Finset V} (j : J ∈ f.cuts) :
      (f.add k H A o).tick J = f.tick J := by
    have ne : J ≠ H := fun eq => h.fresh (eq ▸ j)
    simp [add,ne]
  have new : (f.add k H A o).tick H = k := by simp [add]
  refine ⟨h.nested t.nest,?_,?_,?_⟩
  · intro J hj
    rcases mem_insert.mp hj with eq | a
    · exact eq.symm ▸ h.inhabited
    · exact t.nonempty _ a
  · intro J hj
    rcases mem_insert.mp hj with eq | a
    · rw [eq,new]
    · rw [old a]; exact t.bound _ a
  · intro J hj K hk sub
    rcases mem_insert.mp hj with eq|a <;> rcases mem_insert.mp hk with ek|b
    · rw [eq,ek]
    · subst J
      obtain ⟨x,hx⟩ := h.inhabited
      have eq := sub.antisymm (h.whole _ b x (sub hx) hx)
      rw [eq]
    · rw [old a,ek,new]; exact t.bound _ a
    · rw [old a,old b]; exact t.mono _ a _ b sub

def above (f : Frame V F) (k : ℕ) (H : Finset V) :=
  insert k ((f.cuts.filter fun J => H ⊂ J).image f.tick)

def nextTick (f : Frame V F) (k : ℕ) (H : Finset V) :=
  (f.above k H).min' (insert_nonempty _ _)

def time (f : Frame V F) (H : Finset V) := 2*(f.tick H : ℤ)+1

def chart (f : Frame V F) (k : ℕ) (σ : V → Status) : Chart V :=
  ⟨2*(k:ℤ)+1,fun x => Status.price k (σ x),f.cuts,
    fun H => (f.nextTick k H : ℤ) - f.tick H⟩

theorem next_eq (a : j ∈ f.above k H) (lo : ∀ i ∈ f.above k H, j ≤ i) :
    f.nextTick k H = j :=
  le_antisymm (min'_le _ _ a) (lo _ (min'_mem _ _))

theorem Timed.clock (t : f.Timed k) (σ : V → Status) : (f.chart k σ).Clock f.time := by
  refine ⟨t.nest,t.nonempty,?_,?_⟩
  · intro H hh top
    have e : f.nextTick k H = k := by
      apply next_eq (mem_insert_self _ _)
      intro i hi
      rcases mem_insert.mp hi with rfl|u
      · exact le_rfl
      obtain ⟨J,hJ,_⟩ := mem_image.mp u
      obtain ⟨j,sub⟩ := mem_filter.mp hJ
      exact (sub.2 (top J j sub.1).symm.subset).elim
    have := t.bound H hh
    simp only [chart,time,e]
    omega
  · intro H hh J hj par
    have e : f.nextTick k H = f.tick J := by
      apply next_eq (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hj,par.1⟩)))
      intro i hi
      rcases mem_insert.mp hi with eq | u
      · rw [eq]; exact t.bound _ hj
      obtain ⟨L,hL,rfl⟩ := mem_image.mp u
      obtain ⟨l,sub⟩ := mem_filter.mp hL
      exact t.mono J hj L l (par.2 L l sub)
    have := t.mono _ hh _ hj par.1.1
    simp only [chart,time,e]
    omega

variable [Field F]

theorem Move.timed (step : Move m s f k g) (t : f.Timed k) : g.Timed k := by
  cases step with
  | grow => exact ⟨t.nest,t.nonempty,t.bound,t.mono⟩
  | reuse _ _ h | pivot _ _ h => exact t.enlarge h _ _

end UMP.HI.Model.Frame
