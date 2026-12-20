import UMP.UnitColumnBound
import UMP.UnitColumnVolume
import UMP.UnitIndexForest

/-! # A packed implementation of each row from its actual store stream -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open UnitWall HI HI.PhaseLink HI.PhaseLink.Reduced HI.PhaseLink.Reduced.Static
open Shell.TreeBasis Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096
variable {N m l i : ℕ} {B : Catalog n r N F} {p : ID n r N} {D : Bank n r N F}
    {g : Graph n r N F}

open Bands DirectIndex
variable {a : Atlas (Node n r N)}

def process (D : Bank n r N F) (l h : ℕ) (g : Graph n r N F)
    (xs : List (Store g.size F)) (b : Vector (Space F) g.size) (u : Buffers ℕ) :=
  let t := pack A h b xs
  let z := Traces.forest A D l g h t.1 u
  (z.1,t.2+z.2)

/-- The stream and the charge do not depend on the old contents of
the column buffers and the shared path buffers. Include writing the repeated entries and the fee of
the two forest passes. -/
def Paid (a : Atlas (Node n r N)) (D : Bank n r N F) (l h : ℕ) (g : Graph n r N F) (fee : ℕ) : Prop :=
  ∃ xs : List (Store g.size F), g.col = Store.pack xs ∧
    ∀ b : Vector (Space F) g.size, Room h b xs →
    ∀ u : Buffers ℕ, Traces.Space a l u →
    let z := process A D l h g xs b u
    z.1.1 = (g.solve D l).1 ∧ Traces.Space a l z.1.2 ∧ z.2 ≤ fee

theorem paid {e : ℕ} (z : Generated g.col h e) (valid : Bounded D l g ∧ Traces.Allowed a D g) :
    Paid A a D l h g ((g.solve D l).2+100*e) := by
  obtain ⟨xs,eq,size,dom⟩ := z
  refine ⟨xs,eq,?_⟩
  intro b room u buf
  obtain ⟨ok,budget⟩ := packed A room dom
  rw [← eq] at ok
  obtain ⟨ans,reuse,cost⟩ := Traces.forest_spec A ok valid.2 valid.1 buf
  exact ⟨ans,reuse,by dsimp only [process]; omega⟩

theorem invoice {xs : List ℕ} {f : ℕ → Graph n r N F} {q : ℕ → ℕ}
    (gen : ∀ i ∈ xs, Generated (f i).col h (q i))
    (valid : ∀ g ∈ xs.map f, Bounded D l g ∧ Traces.Allowed a D g) :
    ∃ fees : List ℕ, List.Forall₂ (Paid A a D l h) (xs.map f) fees ∧
      fees.sum ≤ ((xs.map f).map (fun g => (g.solve D l).2)).sum + 100*(xs.map q).sum := by
  induction xs with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons,List.forall_mem_cons] at gen valid ⊢
    obtain ⟨fees,ok,b⟩ := ih gen.2 valid.2
    refine ⟨_::fees,.cons (paid A gen.1 valid.1) ok,?_⟩
    rw [List.sum_cons,List.sum_cons,List.sum_cons]
    omega

end UMP.UnitCost.Columns
