import UMP.UnitTriScalar
import UMP.CostCursorBuffered
import UMP.CostCursorSweep
import UMP.RootSweepMasks
import UMP.ThreePanelDense

/-!
# Indexed activity in the length-three sweep

A column owns one cursor in an array addressed by a physical ID. A cursor
is a reference to a suffix, whose first row is retested after an update.
The proof potential counts lengths. The algorithm never computes them.
Both the row and the masked scalar read the same numerical snapshot.
-/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack Root.Cursor

variable {F R J : Type} [Field F] [DecidableEq F] {m : ℕ}

/-- Probe the actual buffer. Test, advance, row and live-bit reads,
mask selection, zero test, and branch in addition to the scalar loop. -/
def probe (B : Buffer R J F) (live : R → Bool) (v : J) :
    List R → List R × ℕ
  | [] => ([],1)
  | i::is =>
    let a := Buffer.Gather.probe B v i
    let w := if live i then a.1 else 0
    let n := 1+1+1+a.2+1+1+1
    if w ≠ 0 then (i::is,n)
    else
      let t := probe B live v is
      (t.1,n+1+t.2)

theorem probe_spec (B : Buffer R J F) (live : R → Bool) (v : J) (xs : List R)
    {c : ℕ} (fee : 40+24*B.tail.length ≤ c) :
    let u := probe B live v xs
    u.1 = (seek (nz (masked live (B.read v))) xs).rest ∧
      u.2 + c*u.1.length ≤ c*(xs.length+1) := by
  induction xs with
  | nil => simp only [probe,seek,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
      Nat.mul_one,true_and]; omega
  | cons i xs ih =>
    dsimp only at ih
    rw [probe,seek]
    cases e : nz (masked live (B.read v)) i with
    | true =>
      have nz' : (if live i then B.read v i else 0) ≠ 0 := of_decide_eq_true e
      simp only [Buffer.Gather.probe_spec,↓reduceIte,
        List.length_cons,mul_add,mul_one]
      rw [ite_eq_left nz']
      simp only [true_and,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    | false =>
      have nz' : ¬(if live i then B.read v i else 0) ≠ 0 := of_decide_eq_false e
      simp only [Buffer.Gather.probe_spec,nz',Bool.false_eq_true,↓reduceIte]
      rw [Nat.mul_add,Nat.mul_one] at ih
      refine ⟨ih.1,?_⟩
      simp only [List.length_cons,mul_add,mul_one]
      omega

def load (key : J → Fin m) (a : Vector (List R) m) (v : J) := a[(key v).val]

def potential (key : J → Fin m) (a : Vector (List R) m) (ys : List J) :=
  (ys.map fun v => (load key a v).length).sum

theorem potential_init (key : J → Fin m) (xs : List R) (ys : List J) :
    potential key (Vector.replicate m xs) ys = ys.length * xs.length := by
  simp [potential,load]

/-- A full pass overwrites every active cursor slot once. The old array
is read only. Writing in reverse traversal order does not affect a
column's independent scan. The cost includes the final guard. -/
def renew (key : J → Fin m) (B : Buffer R J F) (live : R → Bool)
    (old : Vector (List R) m) : List J → Vector (List R) m × ℕ
  | [] => (old,1)
  | v::ys =>
    let a := renew key B live old ys
    let z := probe B live v (load key old v)
    (a.1.set (key v).val z.1,1+1+1+1+z.2+1+1+1+a.2)

theorem renew_slot (key : J → Fin m) (inj : Function.Injective key)
    (B : Buffer R J F) (live : R → Bool) (old : Vector (List R) m)
    (ys : List J) (v : J) (mem : v ∈ ys) :
    load key (renew key B live old ys).1 v =
    (probe B live v (load key old v)).1 := by
  induction ys with
  | nil => contradiction
  | cons w ys ih =>
    by_cases e : w = v
    · subst w
      simp [renew,load]
    · have ne : (key w).val ≠ (key v).val := fun h => e (inj (Fin.ext h))
      simpa [renew,load,ne,Ne.symm ne] using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))

theorem renew_eq (key : J → Fin m) (inj : Function.Injective key)
    (B : Buffer R J F) (live : R → Bool) (old : Vector (List R) m)
    (ys : List J) (covers : ∀ v, v ∈ ys) :
    load key (renew key B live old ys).1 =
      fun v => (seek (nz (masked live (B.read v))) (load key old v)).rest := by
  funext v
  rw [renew_slot key inj _ _ _ _ v (covers v)]
  exact (probe_spec _ _ _ _ le_rfl).1

theorem renew_cost (key : J → Fin m) (inj : Function.Injective key)
    (B : Buffer R J F) (live : R → Bool) (old : Vector (List R) m)
    (ys : List J) {c : ℕ} (fee : 40+24*B.tail.length ≤ c) :
    let t := renew key B live old ys
    t.2 + c*potential key t.1 ys ≤
      c*potential key old ys + (c+7)*ys.length + 1 := by
  dsimp only
  let w (v : J) := (probe B live v (load key old v)).1.length
  have pot (zs : List J) : potential key (renew key B live old zs).1 zs = (zs.map w).sum := by
    unfold potential
    rw [List.map_congr_left (g := w) (fun v hv => congrArg List.length
      (renew_slot key inj B live old zs v hv))]
  rw [pot]
  induction ys with
  | nil => simp [renew,potential]
  | cons v ys ih =>
    have h := (probe_spec B live v (load key old v) fee).2
    rw [Nat.mul_add,Nat.mul_one] at h
    simp only [renew,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      potential,w] at ih ⊢
    omega

end UMP.Dictionary.Three.Batch.Indexed
