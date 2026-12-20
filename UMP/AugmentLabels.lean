import UMP.AugmentSwap

/-!
# Paired labels in the coordinate exchange

Old basis positions consist of both endpoints of each pair in s and a set
D of additional singleton positions. New columns are indexed using t. We
keep common pairs in the matrix, charging a block only for its genuinely
new pairs in t \ s.
-/

namespace UMP.Augment
open Equiv Finset Module
noncomputable section
open scoped Classical

variable {n : ℕ} {s t : Selection n} {D : Type}

abbrev Ends (s : Selection n) := ↥s × Bool
abbrev Rows (s : Selection n) (D : Type) := Ends s ⊕ D

def flip (p : Ends s) : Ends s := (p.1, !p.2)

theorem flip_inv : Function.Involutive (flip (s := s)) := by
  rintro ⟨i,b⟩
  cases b <;> rfl

theorem flip_free (p : Ends s) : flip p ≠ p := by
  rcases p with ⟨i,b⟩
  cases b <;> simp [flip]

def mate (s : Selection n) (D : Type) : Perm (Rows s D) := by
  let f : Rows s D → Rows s D := Sum.map flip id
  have hf : Function.Involutive f := by
    rintro (p | i)
    · exact congrArg Sum.inl (flip_inv p)
    · rfl
  exact ⟨f, f, hf, hf⟩

@[simp] theorem mate_left (p : Ends s) :
    mate s D (.inl p) = .inl (flip p) := rfl

@[simp] theorem mate_right (i : D) :
    mate s D (.inr i) = .inr i := rfl

theorem mate_inv (s : Selection n) (D : Type) :
    Function.Involutive (mate s D) :=
  (mate s D).left_inv

theorem mate_left_ne (p : Ends s) : mate s D (.inl p) ≠ .inl p :=
  fun h => flip_free p (Sum.inl.inj h)

theorem singles_card [Fintype D] [DecidableEq D] :
    (singles (mate s D)).card = Fintype.card D := by
  rw [← card_univ]
  symm
  refine card_bij (fun x _ => Sum.inr x) (fun x _ => ?_) ?_ ?_
  · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro x _ y _ he
    exact Sum.inr.inj he
  · rintro (p | i) hi
    · exact (mate_left_ne _ (mem_filter.mp hi).2).elim
    · exact ⟨i,mem_univ _,rfl⟩

variable {ι : Type}

def mateVia (e : ι ≃ Ends t) : Perm ι := by
  let f := fun i => e.symm (flip (e i))
  have hf : Function.Involutive f := by
    intro i
    simp only [f, apply_symm_apply, flip_inv _, symm_apply_apply]
  exact ⟨f,f,hf,hf⟩

theorem mateVia_inv (e : ι ≃ Ends t) :
    Function.Involutive (mateVia e) :=
  (mateVia e).left_inv

theorem mateVia_free (e : ι ≃ Ends t) (i : ι) : mateVia e i ≠ i := by
  intro h
  apply flip_free (e i)
  have h' := congrArg e h
  change e (e.symm (flip (e i))) = _ at h'
  rwa [apply_symm_apply] at h'

def incoming (e : ι ≃ Ends t) (σ : Perm ι) : Ends t ≃ ι :=
  e.symm.trans σ

theorem carry_incoming (e : ι ≃ Ends t) (σ : Perm ι) (p : Ends t) :
    carry σ (mateVia e) (incoming e σ p) = incoming e σ (flip p) := by
  change σ (e.symm (flip (e (σ⁻¹ (σ (e.symm p)))))) = σ (e.symm (flip p))
  rw [inv_app, apply_symm_apply]

variable [DecidableEq ι]

def takePairs (s : Selection n) (f : Ends s → ι) (U : Finset ι) : Selection n :=
  s.filter fun j => ∃ hj : j ∈ s, f (⟨j,hj⟩,false) ∈ U

theorem take_subset (s : Selection n) (f : Ends s → ι) (U : Finset ι) :
    takePairs s f U ⊆ s := filter_subset _ _

theorem mem_take {f : Ends s → ι} {U : Finset ι}
    (hf : ∀ p, f (flip p) ∈ U ↔ f p ∈ U) (p : Ends s) :
    p.1.val ∈ takePairs s f U ↔ f p ∈ U := by
  rcases p with ⟨i,b⟩
  have h : i.val ∈ takePairs s f U ↔ f (i,false) ∈ U := by
    rw [takePairs, mem_filter]
    exact ⟨fun ⟨_,_,hi⟩ => hi, fun hi => ⟨i.property,i.property,hi⟩⟩
  cases b
  · exact h
  · exact h.trans (hf (i,false)).symm

theorem card_take {f : Ends s → ι} {U T : Finset ι}
    (hi : Function.Injective f) (hf : ∀ p, f (flip p) ∈ U ↔ f p ∈ U)
    (hT : ∀ i, i ∈ T ↔ i ∈ U ∧ ∃ p, f p = i) :
    2 * (takePairs s f U).card = T.card := by
  let u := takePairs s f U
  let toS : Ends u → Ends s := fun x =>
    (⟨x.1.val, take_subset s f U x.1.property⟩,x.2)
  have hcard : 2 * u.card = (univ : Finset (Ends u)).card := by
    simp [Ends, Nat.mul_comm]
  rw [hcard]
  refine card_bij (fun x _ => f (toS x)) ?_ ?_ ?_
  · intro x _
    exact (hT _).mpr ⟨(mem_take hf (toS x)).mp x.1.property, _, rfl⟩
  · rintro ⟨⟨x,hx⟩,b⟩ _ ⟨⟨y,hy⟩,c⟩ _ h
    simpa [toS] using hi h
  · intro i h
    obtain ⟨hp,p,rfl⟩ := (hT i).mp h
    exact ⟨(⟨p.1.val,(mem_take hf p).mpr hp⟩,p.2), mem_univ _,rfl⟩

theorem take_disjoint (s : Selection n) (f : Ends s → ι) {U V : Finset ι}
    (h : Disjoint U V) : Disjoint (takePairs s f U) (takePairs s f V) := by
  rw [disjoint_left] at h ⊢
  intro i hi hj
  obtain ⟨_,h₁,hU⟩ := mem_filter.mp hi
  obtain ⟨_,_,hV⟩ := mem_filter.mp hj
  exact h hU hV

section
variable [DecidableEq D] {U : Finset (Rows s D)}

omit [DecidableEq D] in
theorem old_closed (h : Closed (mate s D) U) :
    ∀ p : Ends s, Sum.inl (flip p) ∈ U ↔ Sum.inl p ∈ U := fun p => h (.inl p)

omit [DecidableEq D] in
theorem new_closed {e : Rows s D ≃ Ends t} {σ : Perm (Rows s D)}
    (h : Closed (carry σ (mateVia e)) U) :
    ∀ p, incoming e σ (flip p) ∈ U ↔ incoming e σ p ∈ U := by
  intro p
  rw [← carry_incoming, h]

theorem old_card (h : Closed (mate s D) U)
    (hs : (U.filter fun i => mate s D i = i).card = 2) :
    2 * (takePairs s Sum.inl U).card + 2 = U.card := by
  have ht : ∀ i, i ∈ (U.filter fun i => ¬mate s D i = i) ↔
      i ∈ U ∧ ∃ p : Ends s, Sum.inl p = i := by
    rintro (p | z)
    · rw [mem_filter]
      exact ⟨fun h' => ⟨h'.1,p,rfl⟩, fun h' => ⟨h'.1, mate_left_ne p⟩⟩
    · simp
  rw [card_take Sum.inl_injective (old_closed h) ht, Nat.add_comm, ← hs]
  exact card_filter_add_card_filter_not _

theorem new_card {e : Rows s D ≃ Ends t} {σ : Perm (Rows s D)}
    (h : Closed (carry σ (mateVia e)) U) :
    2 * (takePairs t (incoming e σ) U).card = U.card := by
  exact card_take (incoming e σ).injective (new_closed h)
    (fun i => ⟨fun hi => ⟨hi, (incoming e σ).surjective i⟩, fun hi => hi.1⟩)

end
end
end UMP.Augment
