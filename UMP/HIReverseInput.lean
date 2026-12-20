import UMP.HIReverseSlice
import UMP.Candidates
import UMP.HIReverseRules

/-!
# Concrete padding of the fundamental dictionary

The input lists selected pairs first and uses index order within each class.
Reserved names never coincide with any original name. Reservation is
total via modular indexing. Actual freshness is supplied by the space
invariant and requires staying within the available capacity.
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Augment Model

variable {F : Type} {r n N : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}

def embed (n r N : ℕ) : Origin n r → Vertex n r N
  | .inl p => .inl p
  | .inr z => .inr (.inl z)

theorem embed_injective : Function.Injective (embed n r N) := by
  intro i j h
  cases i <;> cases j <;> simp_all [embed]

def setup (s : UMP.Selection n) (Z : Finset (Fin r)) (N : ℕ) :
    Config (Vertex n r (N+1)) where
  base := fun
    | .inl (i,_) => decide (i ∈ s)
    | .inr (.inl _) => true
    | .inr (.inr (_,b)) => b
  real := fun
    | .inl _ => true
    | .inr _ => false
  mate := fun
    | .inl (i,b) => .inl (i,!b)
    | .inr (.inl z) => .inr (.inl z)
    | .inr (.inr (i,b)) => .inr (.inr (i,!b))
  roots := ((List.finRange r).filter fun i => decide (i ∈ Z)).map fun i => .inr (.inl i)
  input := (Candidates.labels s ++ Candidates.labels sᶜ).flatMap fun i => [.inl (i,false),.inl (i,true)]
  reserve := fun i b => .inr (.inr (Fin.ofNat (N+1) i,b))

@[simp] theorem mem_input (i : Fin n) (b : Bool) :
    (.inl (i,b)) ∈ (setup s Z N).input := by
  refine List.mem_flatMap.mpr ⟨i,?_,?_⟩
  · simp only [List.mem_append,Candidates.mem_labels,Finset.mem_compl]
    exact em _
  · cases b <;> simp

theorem setup_layout : Layout (setup s Z N) (embed n r (N+1)) Z := by
  refine ⟨embed_injective,?_,?_,?_⟩
  · intro i hi
    simp [setup,embed,hi]
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    simp [setup,embed]
    exact em _
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    simp [setup,embed]

theorem setup_free (i : ℕ) (b : Bool) :
    (setup s Z N).reserve i b ∉ Set.range (embed n r (N+1)) := by
  rintro ⟨x,h⟩
  cases x <;> simp [embed,setup] at h

variable [Field F] {A : PairMatrix F r n}

noncomputable def padded (h : Completed A s Z) (N : ℕ) :
    Vertex n r N → Vertex n r N → F
  | .inl (i,b), .inl j =>
    if hi : i ∈ s then
      if j.1 ∈ s then 0 else fundamental h (.inl (⟨i,hi⟩,b)) j
    else 0
  | .inr (.inl z), .inl j =>
    if hz : z ∈ Z then
      if j.1 ∈ s then 0 else fundamental h (.inr ⟨z,hz⟩) j
    else 0
  | _,_ => 0

theorem starts_padded (h : Completed A s Z) : Starts h (embed n r N) (padded h N) := by
  rintro (⟨⟨i,hi⟩,b⟩|⟨j,hj⟩) p hp <;> simp [source,embed,padded, *]

theorem bipartite_padded (h : Completed A s Z) :
    Bipartite (setup s Z N).base (padded h (N+1)) := by
  rintro (⟨i,b⟩|z|x) (⟨j,a⟩|y) e <;> simp [padded,setup] at e ⊢
  · exact ⟨e.2.choose,e.1⟩
  · exact e.1

end UMP.HI.Reverse
