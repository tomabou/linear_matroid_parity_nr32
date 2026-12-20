import UMP.WallBandsChoose
import UMP.WallPacketRun

/-! # Scatter once, then advance through the bands once

At zero-based slot i the grade is p+i+1. Each step sees its own arrays
and the previous stage. The packet supplied to a positive-length call is
an indexed read of the resulting array.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
open Dictionary Config Cover Finset Augment Peel Reverse
open Face.Stair Face.Stair.Layout
set_option synthInstance.maxSize 4096

variable {n r N : ℕ} {F : Type} [Field F] [DecidableEq F]
    {s : Selection n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F}

abbrev Schedule (prev : Cache n r N F) := ℕ →
    (b : Band n r N F) → List (End n r N F) → (old : Stage n r N F) → ChoiceAt prev b old

abbrev Plan (n r N : ℕ) (F : Type) :=
  Wall n r N → (prev : Cache n r N F) → Index n r N F → Schedule prev

abbrev Tape (n r N : ℕ) (F : Type) := Array (Stage n r N F)

def atSlot (a : Tape n r N F) (i : ℕ) := a[i]?.getD (start n r N F)

def lastSlot (a : Tape n r N F) := a.back?.getD (start n r N F)

section
variable (s Z t j H prev) (u : Schedule prev) (z : Index n r N F)

def push (a : Tape n r N F) (i : ℕ) :=
  a.push (advance s Z t j H (u i (z.get i) (z.get (i+1)).positions (lastSlot a)))

def pass : ℕ → Tape n r N F
  | 0 => #[]
  | i+1 => push s Z t j H prev u z (pass i) i

theorem pass_size (l : ℕ) : (pass s Z t j H prev u z l).size = l := by
  induction l <;> simp_all [pass,push]

theorem pass_at {i l : ℕ} (hi : i < l) :
    atSlot (pass s Z t j H prev u z l) i =
      advance s Z t j H (u i (z.get i) (z.get (i+1)).positions (lastSlot (pass s Z t j H prev u z i))) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [pass,push,atSlot,Array.getElem?_push,pass_size]
    split
    · next eq => subst i; rfl
    · exact ih (by omega)

theorem tally (l : ℕ) :
    let a := pass s Z t j H prev u z l
    (∑ i ∈ range l, (atSlot a i).charge s Z t j H) + (lastSlot a).credit ≤
      ∑ i ∈ range l, (71*(z.get i).positions.length + 170*(z.get i).entries.length + 116) := by
  induction l with
  | zero => simp [pass,lastSlot,zero_credit]
  | succ l ih =>
    let a := pass s Z t j H prev u z l
    let b := pass s Z t j H prev u z (l+1)
    let d := u l (z.get l) (z.get (l+1)).positions (lastSlot a)
    have ending : lastSlot b = advance s Z t j H d := by
      simp only [b,pass,push,lastSlot,Array.back?_push]
      rfl
    have same : (∑ i ∈ range l, (atSlot b i).charge s Z t j H) =
        ∑ i ∈ range l, (atSlot a i).charge s Z t j H := by
      apply sum_congr rfl
      intro i mi
      have less := mem_range.mp mi
      rw [show atSlot b i = atSlot a i from
        (pass_at s Z t j H prev u z (Nat.lt_succ_of_lt less)).trans
          (pass_at s Z t j H prev u z less).symm]
    have top : atSlot b l = advance s Z t j H d :=
      pass_at s Z t j H prev u z (Nat.lt_succ_self l)
    dsimp only at ih ⊢
    rw [sum_range_succ,sum_range_succ,same,top,ending]
    have paid := advance_bound s Z t j H d
    dsimp only [a] at *
    omega

end

section
variable (s Z t j H prev) (u : Plan n r N F)

def stages (f : Frame n r N F) :=
  let l := limit s Z t j H
  let z := prepare f l
  let schedule := u H prev z
  pass s Z t j H prev schedule z l

def make : Packet.Make n r N F := fun J cache f =>
  let a := stages s Z t j J cache u f
  fun k => (atSlot a (k-1)).packet

theorem stage_cost (f : Frame n r N F) :
    (∑ i ∈ range (limit s Z t j H),
      (atSlot (stages s Z t j H prev u f) i).charge s Z t j H) ≤
      142*f.records.length + 340*(f.pairs.length+f.spokes.length+f.links.length) +
      116*limit s Z t j H := by
  let l := limit s Z t j H
  have total := tally s Z t j H prev (u H prev (prepare f l)) (prepare f l) l
  obtain ⟨one,two⟩ := volume f l
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_range,smul_eq_mul] at total
  apply le_trans (Nat.le_add_right _ _) (total.trans _)
  omega

end

end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
