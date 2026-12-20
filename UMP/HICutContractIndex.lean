import UMP.HICutContractSkew

/-! # Coordinates of the direct pair partition in the normalized chart -/

namespace UMP.HI.Face.Stair.Direct
open Finset Matrix Sum Dictionary Reverse
open scoped symmDiff

variable {n r : ℕ} {s t Q : Selection n} {Z D W : Finset (Fin r)}

theorem level_eq (Q : Selection n) (i : Fin n) :
    size id Q i = if i ∈ Q then 1 else 0 := by
  have e : part id Q i = if i ∈ Q then {i} else ∅ := by
    ext a
    by_cases h : i ∈ Q <;> simp [part,block,h] <;> grind
  rw [size,e]
  split <;> simp

def mark (z : Ends (size id Q) D) : Origin n r :=
  match z.val with
  | inl j => inl (j.1,false)
  | inr (inl j) => inl (j.1,true)
  | inr (inr i) => inr i.val

theorem slot_in (j : Slots (size id Q)) : j.1 ∈ Q := by
  have e := j.2.isLt
  by_contra h
  have z : size id Q j.1 = 0 := by simp [level_eq,h]
  omega

theorem slot_inj {a b : Slots (size id Q)} (h : a.1 = b.1) : a = b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i = j at h
  subst j
  have e := a.isLt
  have f := b.isLt
  have z : size id Q i ≤ 1 := by rw [level_eq]; split <;> omega
  congr 1
  exact Fin.ext (by omega)

theorem mark_inj : Function.Injective (mark (Q := Q) (D := D)) := by
  rintro ⟨a|a|a,_⟩ ⟨b|b|b,_⟩ m <;> simp [mark] at m ⊢
  · exact slot_inj m
  · exact slot_inj m
  · exact m

theorem mark_range (z : Origin n r) :
    z ∈ Set.range (mark (Q := Q) (D := D)) ↔
      Sum.elim (fun p => p.1 ∈ Q) (fun i => i ∈ D) z := by
  constructor
  · rintro ⟨⟨a|a|a,_⟩,rfl⟩
    · exact slot_in a
    · exact slot_in a
    · exact a.property
  · rcases z with ⟨i,b⟩|i
    · intro hi
      change i ∈ Q at hi
      have m : size id Q i = 1 := by simp [level_eq,hi]
      let j : Slots (size id Q) := ⟨i,⟨0,by omega⟩⟩
      cases b
      · exact ⟨⟨inl j,by simp [Shell.Chain.keep,level,j]⟩,rfl⟩
      · exact ⟨⟨inr (inl j),(last_iff _ _ _).mpr (by simp [j,m])⟩,rfl⟩
    · exact fun h => ⟨⟨inr (inr ⟨i,h⟩),rfl⟩,rfl⟩

abbrev Both (s t : Selection n) (Z W : Finset (Fin r)) :=
  ↥(removed s t Z W) ⊕ Fresh s t

def key : Both s t Z W → Origin n r
  | inl i => source i.val
  | inr j => inl (name j)

theorem key_inj : Function.Injective (key (s := s) (t := t) (Z := Z) (W := W)) := by
  rintro (⟨⟨⟨i,hi⟩,a⟩|i,_⟩|⟨⟨i,hi⟩,a⟩) (⟨⟨⟨j,hj⟩,b⟩|j,_⟩|⟨⟨j,hj⟩,b⟩) eq <;>
    simp [key,source,name] at eq ⊢ <;> grind

theorem key_range (z : Origin n r) :
    z ∈ Set.range (key (s := s) (t := t) (Z := Z) (W := W)) ↔
      Sum.elim (fun p => p.1 ∈ s ∆ t) (fun i => i ∈ Z \ W) z := by
  constructor
  · rintro ⟨(⟨⟨i,b⟩|i,hi⟩|⟨i,b⟩),rfl⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨i.property,(removed_real _).mp hi⟩)
    · exact mem_sdiff.mpr ⟨i.property,(removed_single _).mp hi⟩
    · exact mem_union_right _ i.property
  · rcases z with ⟨i,b⟩|i
    · intro m
      change i ∈ s ∆ t at m
      rw [Finset.symmDiff_def] at m
      rcases mem_union.mp m with h|h
      · obtain ⟨hi,hn⟩ := mem_sdiff.mp h
        exact ⟨inl ⟨inl (⟨i,hi⟩,b),(removed_real _).mpr hn⟩,rfl⟩
      · exact ⟨inr (⟨i,h⟩,b),rfl⟩
    · intro m
      obtain ⟨hi,hn⟩ := mem_sdiff.mp m
      exact ⟨inl ⟨inr ⟨i,hi⟩,(removed_single _).mpr hn⟩,rfl⟩

theorem align (s t : Selection n) (Z W : Finset (Fin r)) :
    ∃ e : Both s t Z W ≃ Ends (size id (s ∆ t)) (Z \ W), ∀ i, mark (e i) = key i := by
  have eq : Set.range (key (s := s) (t := t) (Z := Z) (W := W)) =
      Set.range (mark (Q := s ∆ t) (D := Z \ W)) := by
    ext z
    rw [key_range,mark_range]
  let a := Equiv.ofInjective _ (key_inj (s := s) (t := t) (Z := Z) (W := W))
  let b := Equiv.ofInjective _ (mark_inj (Q := s ∆ t) (D := Z \ W))
  let p := Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp eq x)
  refine ⟨(a.trans p).trans b.symm,fun i => ?_⟩
  exact congrArg Subtype.val (b.apply_symm_apply (p (a i)))

end UMP.HI.Face.Stair.Direct
