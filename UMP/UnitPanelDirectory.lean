import UMP.UnitPanelRoom

/-! # Preparing one numerical table and resolving every position by address -/
namespace UMP.UnitCost.Panel
open UnitSearch UnitWall Sparse HI.PhaseLink Shell.Chain Shell.Chain.Probe DirectIndex
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {r n N m : ℕ} (A : PairMatrix F r n)
    (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)

variable (es : List (Arc n r N)) (b : Buffers ℕ)
abbrev Store (n r N : ℕ) (F : Type) := DirectIndex.Page (UnitWall.Cell n r N F)

def materialize :=
  let c := collect A B D p es
  let z := DirectIndex.prepare A (layout n r N) Prod.fst b c.1
  (z.1,c.2+z.2+8)

def probe (f : Fin m → Ticket n r N) (t : Store n r N F) (x y : Position m) :=
  if x = Probe.test _ ∨ y = Probe.test _ then ((0 : F),18) else
    let z := ask A (layout n r N) t (name f x,name f y)
    ((z.1.2.map Prod.snd).getD 0,z.2+100)

theorem probe_le (f : Fin m → Ticket n r N) (t : Store n r N F) (x y : Position m) :
    (probe A f t x y).2 ≤ 686 := by
  have h := (ask_le A (layout n r N) t (name f x,name f y)).trans
    (Nat.add_le_add_right (layout_fee n r N) _)
  simp only [probe]
  split <;> dsimp only <;> omega

theorem materialize_spec (h : Room es b) :
    let t := materialize A B D p es b
    t.2 ≤ 18+4900*es.length ∧
    ∀ (m : ℕ) (f : Fin m → Ticket n r N) (x y : Position m),
      (probe A f t.1 x y).1 = matrix B D p f es x y := by
  obtain ⟨e,c,len⟩ := collect_spec A B D p es
  obtain ⟨_,fee,get⟩ := directory A (layout n r N) Prod.fst b
    (room A B D p h) (layout_fee n r N)
  dsimp only [materialize]
  rw [e]
  refine ⟨by omega,?_⟩
  intro m f x y
  simp only [probe,UnitWall.matrix,Matrix.of_apply]
  split
  · rfl
  rw [(get (name f x,name f y)).1]

end UMP.UnitCost.Panel
