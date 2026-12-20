import UMP.HIWallRead
import UMP.HIWallPanel

/-!
# From local test records at positive lengths to a root device

The functional program below does not take any proof or an ordering as
input. The only supplied computation is a local panel for each maximal
positive wall and requested length. No case for global proposals or
unsuccessful encounters has to be implemented by the supplier.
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

abbrev WallOutput (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) := ↥(maxima s Z t j) → ℕ → WallPanel (Node n r N ⊕ Node n r N) F n

namespace WallOutput

variable (a : WallOutput s Z t j)

/-- All lengths passed to the generator are one-based. -/
def lists (L : ShellGroup s Z t j → ℕ) : ∀ i, Fin (L i) → List (UMP.Selection n)
  | .inl H,k => (a H (k.val+1)).ids
  | .inr e,_ => [{e.val}]

def vector : ShellGroup s Z t j → UMP.Selection n → Node n r N ⊕ Node n r N → F
  | .inl H,R => (a H R.card).read R
  | .inr e,_ => Pi.single (strayAxis e true) 1

def Local (ps : List (Frozen.Pivot (Node n r N))) : Prop :=
  ∀ H k, 0 < k → k ≤ readCutoff s Z t j (.inl H) →
    (a H k).Valid (localSupport univ H.val) k (Named.LocalTest s Z t j ps H.val)

variable {a}

theorem Local.bases (c : Contacts h t j ps) (levels : GoodLevels s Z t j) (v : a.Local ps) :
    StagedBases (a.lists (cutoff c)) (groupOf s Z t j) (groupColumn s Z t j ps) := by
  rintro (H|e) k
  · have bound : k.val+1 ≤ readCutoff s Z t j (.inl H) := by rw [readCutoff_eq c]; exact k.isLt
    have w := (v H _ (by omega) bound).basis (Named.localTest_iff s Z t j ps H.val)
    rw [← readBlock_eq c.src]
    exact w
  · have lim := stray_cutoff c levels e
    rw [show k.val+1 = 1 by omega]
    exact (stray_sound ps e ()).stageBasis

theorem Local.rays (c : Contacts h t j ps) (v : a.Local ps) :
    MatchesMenu (staged (a.lists (cutoff c))) (groupColumn s Z t j ps) a.vector := by
  rintro (H|e) k R m
  · have b := staged_bounds _ m
    have hi := b.2.trans (ceiling_le _ _)
    have top := hi
    rw [← readCutoff_eq c] at top
    have mem : R ∈ (a H k).ids := by
      rw [staged,dite_eq_left ⟨b.1,hi⟩,lists,Nat.sub_add_cancel b.1] at m
      exact m
    have valid := v H _ b.1 top
    rw [vector,(valid.actual R mem).2]
    exact valid.ray (Named.localTest_iff s Z t j ps H.val) mem
  · exact ⟨1,by rw [Units.val_one,one_smul]; rfl⟩

variable [DecidableEq F]

def pass (a : WallOutput s Z t j) (ps : List (Frozen.Pivot (Node n r N))) : Logged.Pass n r :=
  letI := imposed (groupOrder s Z t j)
  let p := readPorts s Z t j
  let m := a.lists (readCutoff s Z t j)
  bandPass (p.matrix (gradedForm s Z t j ps)) a.vector
    (ceiling m) (staged m) p.start (tipBit s Z t j) j s Z

theorem pass_eq (a : WallOutput s Z t j) (c : Contacts h t j ps) :
    a.pass ps = c.scaledStagePass (groupOrder s Z t j) (a.lists (cutoff c)) a.vector := by
  unfold pass Contacts.scaledStagePass
  rw [readPorts_eq c,readCutoff_eq c]

variable {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

theorem Local.certified (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (ad : Admissible A) (v : a.Local (ds.map Step2.pivot)) :
    Logged.Certified h j (a.pass (ds.map Step2.pivot)).run := by
  have c := scheduleLog_contacts h good bound hit
  have levels := schedule_levels h good bound (scheduleLog_hit hit).1
  rw [pass_eq a c]
  exact c.scaledStagePass_certified levels ad _ (v.bases c levels)
    (bud_sites_general h good bound hit _) (v.rays c)

end WallOutput
end UMP.HI.PhaseLink.Reduced
