import UMP.Cover
import Mathlib.Tactic.LinearCombination
import UMP.Dictionary
import UMP.RootScan

/-!
# A numerical certificate test in an actual parity dictionary

The rows outside a choice of one guarded endpoint per selected pair
are precisely the other selected endpoints and the surviving singletons.
A pair hits the guard span exactly when its two columns have no crossing
on those outside rows. The implementation uses the root scan with all
row colors different.
-/

namespace UMP.Cover
open Augment Dictionary Module Finset

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
    {s : Selection n} {Z : Finset (Fin r)}

def outside (side : Fin n → Bool) : ↥s ⊕ ↥Z → Index s Z
  | .inl j => .inl (j,!(side j.val))
  | .inr z => .inr z

def off (M : Matrix (Index s Z) (Fin n × Bool) F) (side : Fin n → Bool)
    (j : Fin n) (b : Bool) : ↥s ⊕ ↥Z → F :=
  fun x => M (outside side x) (j,b)

theorem guard_mem_iff (h : Completed A s Z) (side : Fin n → Bool) (v : Fin r → F) :
    v ∈ guard A s side ↔ ∀ x : ↥s ⊕ ↥Z, h.basis.equivFun v (outside side x) = 0 := by
  constructor
  · intro hv x
    change v ∈ Submodule.span F _ at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j,rfl⟩ := hu
      change h.basis.equivFun
        (augmentedColumns A s Z (.inl (j,side j.val))) (outside side x) = 0
      rw [← h.basis_apply, Basis.equivFun_self]
      have hn : (Sum.inl (j,side j.val) : Index s Z) ≠ outside side x := by
        cases x with
        | inr z => simp [outside]
        | inl i =>
          intro e
          have he := Sum.inl.inj e
          obtain rfl := congrArg Prod.fst he
          have he' : side j.val = !(side j.val) := congrArg Prod.snd he
          cases hh : side j.val <;> simp [hh] at he'
      rw [ite_eq_right hn]
    | zero => simp
    | add u v _ _ hu hv => rw [map_add,Pi.add_apply,hu,hv,add_zero]
    | smul c v _ hv => rw [map_smul,Pi.smul_apply,hv,smul_zero]
  · intro hz
    have expansion := h.basis.sum_repr v
    rw [← expansion]
    apply Submodule.sum_mem
    intro i _
    by_cases ho : ∃ x : ↥s ⊕ ↥Z, outside side x = i
    · obtain ⟨x,rfl⟩ := ho
      have he := hz x
      rw [Basis.equivFun_apply] at he
      rw [he,zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      rw [h.basis_apply]
      rcases i with ⟨j,b⟩|z
      · have hb : b = side j.val := by
          by_contra hn
          have ht : (!(side j.val)) = b := by
            cases b <;> cases hh : side j.val <;> simp_all
          exact ho ⟨.inl j,by rw [outside,ht]⟩
        subst b
        exact Submodule.subset_span ⟨j,rfl⟩
      · exact (ho ⟨.inr z, rfl⟩).elim

theorem dependent_iff {ι : Type} (u v : ι → F) :
    (∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x, a*u x + b*v x = 0) ↔
      ∀ x y, ¬Root.Cross u v x y := by
  constructor
  · rintro ⟨a,b,hn,h⟩ x y hxy
    apply hxy
    rcases hn with ha|hb
    · apply mul_left_cancel₀ ha
      linear_combination v y * h x - v x * h y
    · apply mul_left_cancel₀ hb
      linear_combination u x * h y - u y * h x
  · intro h
    by_cases hn : ∃ x, u x ≠ 0
    · obtain ⟨x,hx⟩ := hn
      refine ⟨-v x,u x,Or.inr hx,fun y => ?_⟩
      have he : u x * v y = u y * v x := not_not.mp (h x y)
      rw [he]
      ring
    · push Not at hn
      exact ⟨1,0,Or.inl one_ne_zero,fun y => by simp [hn y]⟩

theorem hits_iff (h : Completed A s Z) (side : Fin n → Bool) (j : Fin n) :
    Hits A (guard A s side) j ↔ ∀ x y,
      ¬Root.Cross (off (fundamental h) side j false) (off (fundamental h) side j true) x y := by
  rw [← dependent_iff]
  simp only [Hits,guard_mem_iff h, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl

def order (s : Selection n) (Z : Finset (Fin r)) : List (↥s ⊕ ↥Z) :=
  ((s.attach.sort (· ≤ ·)).map Sum.inl) ++ ((Z.attach.sort (· ≤ ·)).map Sum.inr)

theorem order_full (x : ↥s ⊕ ↥Z) : x ∈ order s Z := by
  cases x <;> simp [order]

variable [DecidableEq F]

def test (M : Matrix (Index s Z) (Fin n × Bool) F) (side : Fin n → Bool)
    (j : Fin n) : Bool :=
  (Root.scan (order s Z) (off M side j false) (off M side j true) id).isNone

theorem test_iff (h : Completed A s Z) (side : Fin n → Bool) (j : Fin n) :
    test (fundamental h) side j = true ↔ Hits A (guard A s side) j := by
  rw [hits_iff h]
  let u := off (fundamental h) side j false
  let v := off (fundamental h) side j true
  have hs := Root.scan_spec (order s Z) order_full u v id
  change (Root.scan (order s Z) u v id).isNone = true ↔ ∀ x y, ¬Root.Cross u v x y
  cases e : Root.scan (order s Z) u v id with
  | none =>
    rw [e] at hs
    refine ⟨fun _ x y c => hs ⟨x,y,c,?_⟩,fun _ => rfl⟩
    intro eq
    change x = y at eq
    subst y
    exact c rfl
  | some p =>
    rcases p with ⟨x,y⟩
    rw [e] at hs
    exact ⟨fun h => by contradiction,fun he => (he x y hs.1).elim⟩

def check (M : Matrix (Index s Z) (Fin n × Bool) F) (side : Fin n → Bool) : Bool :=
  (List.finRange n).all (test M side)

theorem check_iff (h : Completed A s Z) (side : Fin n → Bool) :
    check (fundamental h) side = true ↔ ∀ j, Hits A (guard A s side) j := by
  simp [check,test_iff]

theorem check_optimal (h : Completed A s Z) (side : Fin n → Bool)
    (ok : check (fundamental h) side = true) : Optimal A s :=
  guard_optimal h.independent side (fun j _ => (check_iff h side).mp ok j)

end UMP.Cover
