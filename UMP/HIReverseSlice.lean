import UMP.HIReverseRun
import UMP.HIStampMinor

/-!
# Exactly the dummies chosen by the stopped frame

Deletion depends only on the stopped timestamp table and cut family.
The surviving numerical names coincide with the retained endpoint set.
Together with the actual original columns and consumed singletons this
gives a slice for every exchange from the initial basis.
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Augment Model Finset

variable {V F : Type} [DecidableEq V] {n r k : ℕ} {E : Origin n r → V}
    {s t : UMP.Selection n} {Z W : Finset (Fin r)}
    {z : State V F} {c : Config V} {ps : List (Pivot V)}

def originals (E : Origin n r → V) : Finset (V × V) :=
  univ.image fun i => (E (.inl (i,false)),E (.inl (i,true)))

structure Layout (c : Config V) (E : Origin n r → V) (Z : Finset (Fin r)) : Prop where
  inj : Function.Injective E
  roots : ∀ i ∈ Z, E (.inr i) ∈ c.roots
  input : c.Originals (originals E)

def survivors (c : Config V) (z : State V F) (k : ℕ) (ps : List (Pivot V)) :=
  kept ps (c.dropPivot z k)

theorem retained (h : z.dummy = pairs ps) :
    pairs (survivors c z k ps) = (c.view z).retained k z.dummy := by
  ext e
  rw [mem_pairs]
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hdel := (List.mem_filter.mp hp).2
    simpa [Config.dropPivot] using hdel
  · intro he
    have hd : e ∈ z.dummy := (mem_filter.mp he).1
    rw [h,mem_pairs] at hd
    obtain ⟨p,hp,rfl⟩ := hd
    exact ⟨p,List.mem_filter.mpr ⟨hp,by simp [Config.dropPivot,he]⟩,rfl⟩

variable (a : ↥(removed s t Z W) ≃ Fresh s t)

theorem chosen_real : (chosen a E ps).real ⊆ originals E := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem Layout.chosen_single (l : Layout c E Z) :
    (chosen a E ps).singles ⊆ c.roots.toFinset := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact List.mem_toFinset.mpr (l.roots _ (mem_sdiff.mp hi).1)

variable [Field F] {M : V → V → F}

theorem Log.mem {O : Set V} (h : Log O M z ps) :
    ∀ p ∈ ps, Frame.Named p ∈ z.dummy := by
  intro p hp
  rw [h.stored,mem_pairs]
  exact ⟨p,hp,rfl⟩

theorem Log.slice (h : Log (Set.range E) M z ps) (l : Layout c E Z) (k : ℕ) :
    (c.view z).Slice k c.roots.toFinset (originals E) z.dummy
      (chosen a E (survivors c z k ps)) := by
  have hn := h.chain.names_injective l.inj (c.dropPivot z k)
  have he : (chosen a E (survivors c z k ps)).dummy = (c.view z).retained k z.dummy :=
    (dummy_eq a).trans (retained h.stored)
  refine ⟨push_covers hn (covers a _),l.chosen_single a,chosen_real a,?_,?_⟩
  · rw [he]
    exact filter_subset _ _
  · exact he.ge

end UMP.HI.Reverse
