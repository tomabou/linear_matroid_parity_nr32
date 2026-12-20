import UMP.UnitThreeBase

/-!
# Realizing the comparison tables on bounded physical keys

The single-slot updates in the reference comparators are array writes on
a live domain. Each table has a separate allocation, including the three
identity tables used to start this phase. The old value need not survive
a write. Repeated reads do not walk the list of past updates.
-/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack
variable {R V : Type} {m : ℕ}

def atKey (k : R → Fin m) (v : Vector V m) (x : R) := v[(k x).val]

theorem write_atKey [DecidableEq R] (k : R → Fin m) (inj : Function.Injective k)
    (v : Vector V m) (i : R) (x : V) :
    atKey k (v.set (k i).val x) = Function.update (atKey k v) i x := by
  funext j
  by_cases h : j = i
  · subst j; simp [atKey]
  · have ne : (k i).val ≠ (k j).val := fun e => h (inj (Fin.ext e.symm))
    simp [h,ne,atKey]

def identityRows (k : R → Fin m) : List R → Vector (Option R) m × ℕ
  | [] => (Vector.replicate m none,2+3*m)
  | i::xs =>
    let z := identityRows k xs
    (z.1.set (k i).val (some i),1+1+2+1+1+z.2)

def names (k : R → Fin m) (xs : List R) : (R → R) × ℕ :=
  let z := identityRows k xs
  (fun i => (atKey k z.1 i).getD i,z.2)

theorem names_spec (k : R → Fin m) (inj : Function.Injective k) (xs : List R) :
    names k xs = (id,2+3*m+6*xs.length) := by
  induction xs with
  | nil => simp [names,identityRows,atKey]; rfl
  | cons i xs ih =>
    obtain ⟨eq,fee⟩ := Prod.mk.inj ih
    refine Prod.ext ?_ ?_
    · funext j
      by_cases h : i = j
      · subst j; simp [names,identityRows,atKey]
      · have ne : (k i).val ≠ (k j).val := fun e => h (inj (Fin.ext e))
        simpa [names,identityRows,atKey,ne] using congrFun eq j
    · simp only [names,identityRows,List.length_cons] at fee ⊢
      omega

variable {n r : ℕ} {s : Selection n} {Z : Finset (Fin r)}

def initClasses (o : Orders s Z) : Registry (Old s) (State s Z) × ℕ :=
  let x := names (key s) o.old
  let y := names (fun i : New s => i.val) o.fresh
  let z := names (fun i : ↥Z => i.val) o.single
  ((x.1,y.1,z.1,()),x.2+y.2+z.2)

theorem initClasses_spec (o : Orders s Z) :
    initClasses o = ((id,id,id,()),2+3*(2*n)+6*o.old.length + (2+3*n+6*o.fresh.length) +
      (2+3*r+6*o.single.length)) := by
  simp only [initClasses,names_spec (key s) (key_inj s),
    names_spec (fun i : New s => i.val) Subtype.val_injective,
    names_spec (fun i : ↥Z => i.val) Subtype.val_injective]

end UMP.Dictionary.Three.Batch.Indexed
