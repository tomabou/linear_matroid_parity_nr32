import UMP.HIWallSites
import UMP.HIScaledDense

/-! # From the physical hit to the start positions, group order and cutoffs

These readers operate on the state itself, even if it does not come from
a legal hit. On a hit no default bud is used. Their cost is not unit cost.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : ↥(maxima s Z t j)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

open Face.Stair Face.Stair.Layout

/-- Physical IDs below 2n + r + 2(N+1), including reserve slots. -/
def wallID : Node n r N → ℕ
  | .inl (i,b) => 2*i.val + b.toNat
  | .inr (.inl z) => 2*n + z.val
  | .inr (.inr (a,b)) => 2*n + r + 2*a.val + b.toNat

theorem wallID_inj : Function.Injective (wallID (n := n) (r := r) (N := N)) := by
  rintro (⟨i,b⟩|z|⟨a,b⟩) (⟨l,f⟩|w|⟨g,f⟩) eq <;>
    (try cases b) <;> (try cases f) <;> simp [wallID,Fin.ext_iff] at * <;> omega

theorem wallID_lt (x : Node n r N) : wallID x < 2*n+r+2*(N+1) := by
  rcases x with ⟨i,b⟩|z|⟨i,b⟩ <;> (try cases b) <;> simp [wallID] <;> omega

def wallKey (H : Finset (Node n r N)) : List ℕ := (H.image wallID).sort (· ≤ ·)

theorem wallKey_inj : Function.Injective (wallKey (n := n) (r := r) (N := N)) := by
  intro H K eq
  have e := congrArg List.toFinset eq
  simp only [wallKey,Finset.sort_toFinset] at e
  exact image_injective wallID_inj e

def groupKey : ShellGroup s Z t j → List ℕ
  | .inl H => 0 :: wallKey H.val
  | .inr e => [1,e.val.val]

omit [Field F] in
theorem groupKey_inj : Function.Injective (groupKey (s := s) (Z := Z) (t := t) (j := j)) := by
  rintro (H|e) (K|f) eq <;> simp [groupKey] at *
  · exact Subtype.ext (wallKey_inj eq)
  · exact Subtype.ext (Fin.ext eq)

@[instance_reducible] def groupOrder (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) : LinearOrder (ShellGroup s Z t j) :=
  LinearOrder.lift' groupKey groupKey_inj

def lookupBud (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) : ShellGroup s Z t j → Node n r N
  | .inl H =>
    let E := (keptPairs s Z t j).filter fun q => q.1 ∈ H.val ∧ q.2 ∉ H.val
    let B := E.image Prod.snd
    let := LinearOrder.lift' wallID (wallID_inj (n := n) (r := r) (N := N))
    if m : B.Nonempty then B.min' m else .inr (.inr (0,false))
  | .inr e => .inl (e.val,false)

theorem lookupBud_eq (c : Contacts h t j ps) : lookupBud s Z t j = bud c := by
  funext i
  rcases i with H|e
  · obtain ⟨q,m,l,out,_⟩ := bud_spec c H
    let E := (keptPairs s Z t j).filter fun q => q.1 ∈ H.val ∧ q.2 ∉ H.val
    let B := E.image Prod.snd
    have non : B.Nonempty := ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨m,l,out⟩)⟩
    let := LinearOrder.lift' wallID (wallID_inj (n := n) (r := r) (N := N))
    rw [lookupBud,dite_eq_left non]
    apply (c.reduced_external_buds.unique_boundary (mem_filter.mp H.property).1).unique _
      (bud_spec c H)
    obtain ⟨a,ha,ea⟩ := mem_image.mp (Finset.min'_mem _ non)
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,ea.symm⟩
  · rfl

def readPorts (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) :
    Ports (ShellGroup s Z t j) (Node n r N ⊕ Node n r N) F r (2*j+1) where
  start i := 2*j+1 - (((setup s Z N).frozen t j).positivePart.level (lookupBud s Z t j i)).toNat
  tip := tipBit s Z t j
  bud i := Pi.single (tagged s Z (lookupBud s Z t j i)) 1
  src z := Pi.single (Sum.inl (unitRow n N z)) 1
  level := slotLevel s Z t j
  side := slotSide

theorem readPorts_eq (c : Contacts h t j ps) : readPorts s Z t j = ports c := by
  unfold readPorts ports
  rw [lookupBud_eq c]

def readBlock (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) : ShellGroup s Z t j → UMP.Selection n
  | .inl H => localSupport univ H.val
  | .inr e => {e.val}

theorem readBlock_eq (src : Source h t j ps) :
    readBlock s Z t j = block (groupOf s Z t j) := by
  funext i
  rcases i with H|e
  · have w := src.group_part univ H
    rw [Face.Stair.part,univ_inter] at w
    exact w.symm
  · exact (group_singleton e).symm

def readCutoff (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (i : ShellGroup s Z t j) :=
  min (readBlock s Z t j i).card (2*j+1 - (readPorts s Z t j).start i)

theorem readCutoff_eq (c : Contacts h t j ps) : readCutoff s Z t j = cutoff c := by
  unfold readCutoff cutoff
  rw [readPorts_eq c,readBlock_eq c.src]

end UMP.HI.PhaseLink.Reduced
