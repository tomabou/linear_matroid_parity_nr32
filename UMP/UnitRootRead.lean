import UMP.UnitRootGather

/-! # Reading the surviving source mask and the support of a sweep -/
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

abbrev Output (B : Catalog n r N F) (U : Book n r N) (j : ℕ) :=
  Stack.Run (Number U (j+1)) (stack B U j).S (stack B U j).T (stack B U j).M

def sourceAt (U : Book n r N) (i : Number U 0) : Fin r := fetch U 0 i

def remaining (B : Catalog n r N F) (U : Book n r N) (j : ℕ) (m : (stack B U j).M) :=
  let q := (stack B U j).mask m
  let active := ((enumerate U 0).filter q).map (sourceAt U)
  emitSet (bitmap active)

/-- At most four grid positions per layer on each pivot. Each position
and each source mask read can descend the entire stack. The bitmap for
a possible successor uses a page, a representative and a stage, or one
stray name and a stage. Its initialization is included even if the pivot
list is empty. Read the chosen supports once and scatter to two outputs. -/
def readout (s : UMP.Selection n) (B : Catalog n r N F) (D : Bank n r N F)
    (U : Book n r N) (j : ℕ) (out : Output B U j) : Logged.Outcome n r × ℕ :=
  let xs := readPaths B U j out.pivots
  let ys := collect B D xs
  let count := out.pivots.length
  let z := remaining B U j out.table
  (⟨toggle s ys,z,count,out.visits⟩,
    10000*(1+n+r+(j+1)*(j+1)*(width n r N+1+count)+ys.length))

namespace Linked
variable (v : Linked h t j ps B D o)
include v

theorem remaining_eq (m : (stack B (book B D j Z) j).M) :
    remaining B (book B D j Z) j m =
      (Z.attach.filter fun p => (specification o).mask (v.transfer.cells m) p).image Subtype.val := by
  ext z
  rw [remaining,emit_mem,bitmap_eq,UnitSearch.mark_eq,decide_eq_true_eq,List.mem_map]
  simp only [List.mem_filter,
    mem_image,mem_filter,mem_attach,true_and]
  have fe (i : Number (book B D j Z) 0) :
      sourceAt (book B D j Z) i = (v.equiv 0 i).val := v.index_eq 0 i
  constructor
  · rintro ⟨i,⟨_,on⟩,e⟩
    exact ⟨v.equiv 0 i,(v.transfer.mask m i).trans on,(fe _).symm.trans e⟩
  rintro ⟨q,on,e⟩
  obtain ⟨i,rfl⟩ := (v.equiv 0).surjective q
  exact ⟨i,⟨List.mem_finRange _,(v.transfer.mask m i).symm.trans on⟩,(fe _).trans e⟩

theorem read_eq :
    (readout s B D (book B D j Z) j (comparison B D (book B D j Z) j)).1 = result o ps := by
  unfold result
  rw [v.phase_eq]
  simp only [readout,UnitBand.move,v.toggle_eq (v.read_all _),v.remaining_eq,
    readStack,List.length_map]
  rfl

theorem read_bill (ad : Admissible A) (size : N = 2*n+r)
    (lo : 2 ≤ j) (hi : j < longLayer r)
    (out : Output B (book B D j Z) j) (num : 2*out.pivots.length ≤ r) :
    (readout s B D (book B D j Z) j out).2 ≤ 500000*(n*r) := by
  have layer : 2*j+1 ≤ (r-1).sqrt := by unfold longLayer at hi; omega
  have sq : (j+1)*(j+1) ≤ r :=
    (Nat.le_sqrt.mp (show j+1 ≤ (r-1).sqrt by omega)).trans (Nat.sub_le _ _)
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have hr := ad.1
  have w := width_bound hr dim size.le
  rw [width_eq] at w
  have hn : 0 < n := by omega
  have cover : (j+1)*(j+1)*(width n r N+1+out.pivots.length) ≤ 17*(n*r) := by
    calc
      _ ≤ r*(17*n) := Nat.mul_le_mul sq (by omega)
      _ = _ := by ring
  have copied := v.collect_bound (v.read_all out.pivots)
  have len := path_size B (book B D j Z) j out.pivots
  have steps : (2*j+1) * (2*(2*j+1+1)*out.pivots.length) ≤ 8*(n*r) := by
    calc
      _ ≤ (2*j+2)*(2*(2*j+1+1)*n) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ = 8*(n*((j+1)*(j+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
  have := copied.trans ((Nat.mul_le_mul_left _ len).trans steps)
  have nr := Nat.le_mul_of_pos_left r hn
  have nn := Nat.le_mul_of_pos_right n hr
  dsimp only [readout]
  omega

end Linked
end UMP.UnitRoot
