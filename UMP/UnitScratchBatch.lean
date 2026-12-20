import UMP.UnitScratchPacked

/-!
# A sequence of isolated edits and the address space for HI

The proof carries the prefix invariant across every write. No clearing
pass occurs, including at entry to a fresh batch on an old region.
Only keys are mapped to addresses. A field element is stored separately.
-/
namespace UMP.UnitCost.Sparse
open UnitSearch HI.PhaseLink HI.PhaseLink.Reduced
variable {X K F : Type} {s : Scratch K X} {b : Buffers X} {a : K → ℕ}
    [Field F] [DecidableEq F] {r n N : ℕ} (A : PairMatrix F r n) (p : Plain F X)

/-- Include the final guard and a key conversion, two scalar reads,
control flow and the recursive binding on every step. -/
def issue (a : K → ℕ) : List (K × X) → ℕ → Buffers X → (ℕ × Buffers X) × ℕ
  | [],i,b => ((i,b),1)
  | (x,u)::xs,i,b =>
    let z := (cells p).step (fun j w => body.run A (((),j),w)) i (((a x,u),i),b)
    let w := issue a xs z.1.1.1.2 z.1.1.2
    (w.1,z.2+32+w.2)

variable [DecidableEq K]

theorem issued (h : Packed a s b) (inj : Function.Injective a)
    (xs : List (K × X)) (space : s.size+xs.length ≤ b.2.size) :
    let v := issue A p a xs s.size b
    let u := s.batch xs
    v.1.1 = u.1.size ∧ Packed a u.1 v.1.2 ∧ v.2 ≤ 80 * u.2 := by
  induction xs generalizing s b with
  | nil => simp [issue,Scratch.batch,h]
  | cons z xs ih =>
    obtain ⟨x,y⟩ := z
    have room : s.size < b.2.size := by simp only [List.length_cons] at space; omega
    have step := h.put inj room x y
    have next : (s.write x y).size + xs.length ≤ (put b (a x) s.size y).2.size := by
      simp only [put,Scratch.write,Array.size_setIfInBounds]
      simp only [List.length_cons] at space
      omega
    obtain ⟨i,ok,fee⟩ := ih step next
    obtain ⟨eq,work⟩ := put_run A p b (a x) s.size s.size y
    simp only [issue,Scratch.batch,eq]
    refine ⟨i,ok,?_⟩
    rw [show (s.write x y).size = s.size+1 by rfl] at fee
    omega

theorem from_dirty (ok : ∀ x, a x < b.1.size) (inj : Function.Injective a)
    (xs : List (K × X)) (space : xs.length ≤ b.2.size)
    (addr : K → ℕ) (log : ℕ → Option (K × X)) (x : K) (fallback : K → X) :
    let t := issue A p a xs 0 b
    let v := read.run A (((a x,fallback x),t.1.1),t.1.2)
    let u := (Scratch.empty addr log).batch xs
    v.1 = u.1.get fallback x ∧ t.2 + v.2 ≤ 80 * (u.2+1) := by
  obtain ⟨eq,h,fee⟩ := issued A p (begin_packed ok) inj xs
    (by simpa [beginAt,Scratch.empty] using space)
  have same : ((beginAt a b).batch xs).1.get fallback =
      ((Scratch.empty addr log).batch xs).1.get fallback := by
    rw [(Scratch.batch_get _ _ _).1,(Scratch.batch_get _ _ _).1,begin_read,Scratch.empty_get]
  have costs : ((beginAt a b).batch xs).2 = ((Scratch.empty addr log).batch xs).2 := by
    rw [(Scratch.batch_get _ fallback _).2,(Scratch.batch_get _ fallback _).2]
  dsimp only
  obtain ⟨out,bound⟩ := h.load A inj x fallback
  rw [← eq] at out bound
  rw [costs] at fee
  refine ⟨out.trans (congrFun same x),?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add fee bound

/-- Consecutive physical locations for ordered pairs of vertices. -/
def address (xy : Node n r N × Node n r N) :=
  wallID xy.2 + width n r N * wallID xy.1

theorem address_inj : Function.Injective (address (n:=n) (r:=r) (N:=N)) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ e
  change wallID b + width n r N * wallID a = wallID y + width n r N * wallID x at e
  have hb : wallID b < width n r N := wallID_lt b
  have hy : wallID y < width n r N := wallID_lt y
  have by' : wallID b = wallID y := by
    have h := congrArg (fun i => i % width n r N) e
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hy] using h
  rw [by'] at e
  have h := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hb) (Nat.add_left_cancel e)
  exact Prod.ext (wallID_inj h) (wallID_inj by')

theorem address_lt (xy : Node n r N × Node n r N) :
    address xy < width n r N * width n r N := by
  unfold address
  calc
    _ < width n r N + width n r N * wallID xy.1 :=
      Nat.add_lt_add_right (wallID_lt _) _
    _ = width n r N * (wallID xy.1+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (wallID_lt _)

end UMP.UnitCost.Sparse
