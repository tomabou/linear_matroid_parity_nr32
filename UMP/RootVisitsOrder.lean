import UMP.RootLayout

/-! # Concrete deterministic row orders for the physical stack

Sort by group, offset and in-list index. At the middle level enumerate
records once and pair the two ends in the prescribed order. The sort is
not included in the visit metric.
-/

namespace UMP.HI.Face.Stair.Layout
open Finset

variable {I X Y : Type} {n r a j : ℕ} {L start tip : I → ℕ} {m : Menu I n}

private def byKey [Fintype X] [LinearOrder Y] (key : X → Y)
    (inj : Function.Injective key) : List X :=
  letI := LinearOrder.lift' key inj
  univ.sort (· ≤ ·)

private theorem byKey_spec [Fintype X] [LinearOrder Y] (key : X → Y)
    (inj : Function.Injective key) :
    (byKey key inj).Nodup ∧ ∀ x, x ∈ byKey key inj := by
  unfold byKey
  exact ⟨sort_nodup _ _,fun x => (mem_sort _).mpr (mem_univ x)⟩

def tierKey (u : Tier L m start tip a j) : I ×ₗ ℕ ×ₗ ℕ :=
  toLex (u.val.1,toLex (u.val.2.1.val,u.val.2.2.val))

theorem tierKey_injective : Function.Injective (@tierKey I n a j L start tip m) := by
  rintro ⟨⟨i,d,b⟩,_⟩ ⟨⟨i',d',b'⟩,_⟩ he
  simp only [tierKey,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at he
  obtain ⟨rfl,ed,eb⟩ := he
  cases Fin.ext ed
  cases Fin.ext eb
  rfl

private def upperKey {Z : Finset (Fin r)} (u : Band L m start tip a Z (j+1)) :
    (I ×ₗ ℕ ×ₗ ℕ) ×ₗ Bool := toLex (tierKey u.1,u.2.val)

private theorem upperKey_injective {Z : Finset (Fin r)} :
    Function.Injective (@upperKey I n r a j L start tip m Z) := by
  intro p q he
  obtain ⟨h,k⟩ := Prod.mk.inj (toLex.injective he)
  exact Prod.ext (tierKey_injective h) (Subtype.ext k)

variable [Fintype I] [LinearOrder I]

def bandOrder (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (Z : Finset (Fin r)) : (j : ℕ) → List (Band L m start tip a Z j)
  | 0 => Z.attach.sort (· ≤ ·)
  | _+1 => byKey upperKey upperKey_injective

theorem bandOrder_spec (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (Z : Finset (Fin r)) (j : ℕ) :
    (bandOrder L m start tip a Z j).Nodup ∧ ∀ u, u ∈ bandOrder L m start tip a Z j := by
  cases j with
  | zero => exact ⟨Z.attach.sort_nodup (· ≤ ·),
      fun z => (mem_sort (s := Z.attach) (· ≤ ·)).mpr (mem_attach _ _)⟩
  | succ j => exact byKey_spec _ _

def centralPairs (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (Z : Finset (Fin r)) :=
  (byKey (@tierKey I n a (a+1) L start tip m) tierKey_injective).map (centerPair Z)

theorem centralPairs_spec (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ)
    (a : ℕ) (Z : Finset (Fin r)) :
    (centralPairs L m start tip a Z).Nodup ∧
    ∀ t, t ∈ centralPairs L m start tip a Z ↔ ∃ p, t = centerPair Z p := by
  obtain ⟨nd,all⟩ := byKey_spec (@tierKey I n a (a+1) L start tip m) tierKey_injective
  constructor
  · refine nd.map ?_
    intro u v huv
    exact congrArg (fun z => z.1.1) huv
  · intro t
    rw [centralPairs,List.mem_map]
    exact ⟨fun ⟨p,_,eq⟩ => ⟨p,eq.symm⟩, fun ⟨p,eq⟩ => ⟨p,all p,eq.symm⟩⟩

end UMP.HI.Face.Stair.Layout
