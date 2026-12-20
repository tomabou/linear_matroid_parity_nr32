import UMP.UnitScratchCode

/-!
# Refinement by packed buffers with arbitrary past contents

Injectivity is required only of the physical key encoding. False hits
on old scratch are impossible, even if an old address points inside
the new prefix. Repeated writes to a key are permitted.
-/
namespace UMP.UnitCost.Sparse
open UnitSearch
variable {X K F : Type} [DecidableEq K] {s : Scratch K X} {b : Buffers X}
    {a : K → ℕ} {x : K} {u : X}

structure Packed (a : K → ℕ) (s : Scratch K X) (b : Buffers X) : Prop where
  address : ∀ x, b.1[a x]? = some (s.addr x)
  log : ∀ i < s.size, ∃ y v, s.data i = some (y,v) ∧ b.2[i]? = some (a y,v)
  limit : s.size ≤ b.2.size

def beginAt (a : K → ℕ) (b : Buffers X) : Scratch K X :=
  .empty (fun x => b.1[a x]?.getD 0) (fun _ => none)

omit [DecidableEq K] in
theorem begin_packed (h : ∀ x, a x < b.1.size) : Packed a (beginAt a b) b := by
  refine ⟨?_,fun i hi => absurd hi (Nat.not_lt_zero _),Nat.zero_le _⟩
  intro x
  simp [beginAt,Scratch.empty,Array.getElem?_eq_getElem (h x)]

theorem begin_read (a : K → ℕ) (b : Buffers X) (fallback : K → X) :
    (beginAt a b).get fallback = fallback :=
  Scratch.empty_get _ _ _

theorem Packed.value_eq (h : Packed a s b) (inj : Function.Injective a)
    (x : K) (fallback : K → X) :
    value b (a x) s.size (fallback x) = s.get fallback x := by
  simp only [value,h.address,Option.getD_some,Scratch.get]
  by_cases e : s.addr x < s.size
  · obtain ⟨y,v,atSlot,atRow⟩ := h.log _ e
    simp [e,atSlot,atRow,inj.eq_iff]
  · simp [e]

theorem Packed.put (h : Packed a s b) (inj : Function.Injective a) (space : s.size < b.2.size)
    (x : K) (u : X) : Packed a (s.write x u) (put b (a x) s.size u) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    have lt := Array.getElem?_eq_some_iff.mp (h.address x)
    by_cases eq : x = y
    · subst y
      simp [Sparse.put,Scratch.write,Array.getElem?_setIfInBounds_self_of_lt lt.choose]
    · simp only [Sparse.put,Scratch.write,Array.getElem?_setIfInBounds_ne (inj.ne eq),
        Function.update_of_ne (Ne.symm eq),h.address]
  · intro i hi
    change i < s.size+1 at hi
    by_cases e : s.size = i
    · subst i
      exact ⟨x,u,by simp [Scratch.write],Array.getElem?_setIfInBounds_self_of_lt space⟩
    · obtain ⟨y,v,u1,u2⟩ := h.log i (by omega)
      exact ⟨y,v,by simp [Scratch.write,Ne.symm e,u1],
        by simp only [Sparse.put,Array.getElem?_setIfInBounds_ne e,u2]⟩
  · simpa [Sparse.put,Scratch.write] using Nat.succ_le_of_lt space

variable [Field F] [DecidableEq F] {r n : ℕ} (A : PairMatrix F r n)

theorem Packed.load (h : Packed a s b) (inj : Function.Injective a) (x : K) (fallback : K → X) :
    let z := read.run A (((a x,fallback x),s.size),b)
    z.1 = s.get fallback x ∧ z.2 ≤ 80 :=
  ⟨(read_run A b _ _ _).1.trans (h.value_eq inj x fallback),(read_run A b _ _ _).2⟩

theorem Packed.store (h : Packed a s b) (inj : Function.Injective a) (space : s.size < b.2.size)
    (p : Plain F X) (x : K) (u : X) (step : ℕ) :
    let z := (cells p).step (fun j w => body.run A (((),j),w)) step (((a x,u),s.size),b)
    Packed a (s.write x u) z.1.1.2 ∧ z.1.1.1.2 = (s.write x u).size ∧ z.2 ≤ 80 := by
  obtain ⟨eq,cost⟩ := put_run A p b (a x) s.size step u
  dsimp only
  rw [eq]
  exact ⟨h.put inj space x u,rfl,cost⟩

end UMP.UnitCost.Sparse
