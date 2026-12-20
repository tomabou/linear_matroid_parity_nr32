import UMP.UnitRootTips
import UMP.UnitRootTransfer

/-! # List of entrance addresses read from the actual stack paths -/
namespace UMP.UnitRoot
open UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}
open Stream.Bands
variable {z : Token n r N}
open Root.UnitStep Root.UnitStep.Stack
open scoped symmDiff
variable [DecidableEq F] {U : Book n r N}

def positions (j : ℕ) :=
  (List.finRange 2).flatMap fun u => (List.finRange (2*j+1+1)).map fun i => (u,i)

def entrancesAt (j : ℕ) (f : Points j (Site n r N)) :=
  (positions j).filterMap fun z => match f z with
    | .inl p => some p
    | .inr _ => none

def readPaths (B : Catalog n r N F) (U : Book n r N) (j : ℕ)
    (l : List (Path (Number U (j+1)) (stack B U j).T)) :=
  l.flatMap fun p => entrancesAt j ((stack B U j).grid.points j p.1.1 p.1.2 p.2)

theorem path_size (B : Catalog n r N F) (U : Book n r N) (j : ℕ)
    (l : List (Path (Number U (j+1)) (stack B U j).T)) :
    (readPaths B U j l).length ≤ (2*(2*j+1+1))*l.length := by
  refine flat_bound _ _ _ ?_
  intro p _
  refine (List.length_filterMap_le _ _).trans ?_
  rw [positions]
  exact (flat_bound _ _ (2*j+1+1) (by simp)).trans (by simp [Nat.mul_comm])

omit [Field F] [DecidableEq F] in
theorem entrancesAt_mem (j : ℕ) (f : Points j (Site n r N)) (z : Token n r N) :
    z ∈ entrancesAt j f ↔ ∃ i, f i = .inl z := by
  rw [entrancesAt,List.mem_filterMap]
  apply exists_congr
  rintro ⟨u,i⟩
  have m : (u,i) ∈ positions j :=
    List.mem_flatMap.mpr ⟨u,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
  rw [and_iff_right m]
  cases f (u,i) <;> simp

namespace Linked
variable (v : Linked h t j ps B D o)
include v

theorem read_single (p : Path (Number (book B D j Z) (j+1)) (stack B (book B D j Z) j).T) :
    let q := UnitBand.path (v.equiv (j+1)) v.transfer.steps p
    v.Related (entrancesAt j ((stack B (book B D j Z) j).grid.points j p.1.1 p.1.2 p.2))
      (entrances ((specification o).grid.points j q.1.1 q.1.2 q.2)) := by
  intro q z
  rw [entrancesAt_mem]
  constructor
  · rintro ⟨i,e⟩
    have h : v.castSite ((specification o).grid.points j q.1.1 q.1.2 q.2 i) = .inl z :=
      (v.transfer.points j p i).symm.trans e
    cases eq : (specification o).grid.points j q.1.1 q.1.2 q.2 i with
    | inl u =>
      rw [eq] at h
      exact ⟨u,(entrances_mem _ _).mpr ⟨i,eq⟩,Sum.inl.inj h⟩
    | inr u => rw [eq] at h; contradiction
  rintro ⟨p',m,rfl⟩
  obtain ⟨i,e⟩ := (entrances_mem _ _).mp m
  exact ⟨i,(v.transfer.points j p i).trans (congrArg v.castSite e)⟩

theorem read_all (l : List (Path (Number (book B D j Z) (j+1))
    (stack B (book B D j Z) j).T)) :
    v.Related (readPaths B (book B D j Z) j l)
      (gather j (specification o) (l.map (UnitBand.path (v.equiv (j+1)) v.transfer.steps))) := by
  induction l with
  | nil => intro z; simp [readPaths,gather]
  | cons p l ih =>
    intro z
    rw [readPaths,List.flatMap_cons,List.mem_append,v.read_single p]
    unfold readPaths at ih
    rw [ih]
    simp only [List.map_cons,gather,List.foldr_cons,mem_union,or_and_right,exists_or]

end Linked
end UMP.UnitRoot
