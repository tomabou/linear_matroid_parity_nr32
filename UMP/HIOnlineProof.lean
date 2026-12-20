import UMP.HIOnlineStep
import UMP.HIOnlineLanes

/-! # Online row and column scans using only previously allocated buds

The full head transcript E is a proof index. No callback takes E
as input. Its only use is to establish legality of the step currently
about to be taken and the size of the one list it needs.
-/
namespace UMP.HI.Reverse.Heads.Online
open Config Recorder Model Meter.Augmented Dictionary Augment Cover
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]
    {n r m N k : ℕ} {c : Config V} {M : V → V → F} {E : List (Step2 V × V)}
    {z o : Input V F × Work V} {t : Input V F}

def PrefixOfLog (E : List (Step2 V × V)) (s : Input V F) : Prop :=
  ∃ l, E = l ++ s.2

def FitsLog (c : Config V) (M : V → V → F) (n r : ℕ) (E : List (Step2 V × V)) : Prop :=
  ∀ l d b prev, E = l ++ (d,b) :: prev →
    let ds := prev.map Prod.fst
    let a := lanes c ds
    let lane := if d.tipRow then a.1 else a.2
    let B := replaySteps M ds
    d.Valid c.base B ∧ d.Two B d.g b ∧
      lane.length ≤ (if d.tipRow then 2*r else 4*n) ∧
      ∀ x, d.Outside B x → x ∈ lane

def budget (n r : ℕ) (ds : List (Step2 V)) :=
  2*r*sideCount false (ds.map Step2.pivot) + 4*n*sideCount true (ds.map Step2.pivot)

omit [DecidableEq V] in
theorem budget_cons (d : Step2 V) (ds : List (Step2 V)) :
    budget n r (d :: ds) = budget n r ds + (if d.tipRow then 2*r else 4*n) := by
  cases h : d.tipRow <;> simp [budget,sideCount,Step2.pivot,h,Nat.mul_add] <;> omega

def Maintains (c : Config V) (M : V → V → F) (n r : ℕ) (z : Input V F × Work V) : Prop :=
  let ds := z.1.1.2
  z.1.2.map Prod.fst = ds ∧ replaySteps M ds = z.1.1.1.A ∧
    z.2.1 = lanes c ds ∧ z.2.2.1 ≤ budget n r ds ∧ z.2.2.2 ≤ 3*(ds.length+z.2.2.1)

theorem Cases.before (step : Cases z t o) (post : PrefixOfLog E t) :
    PrefixOfLog E z.1 := by
  obtain ⟨l,p⟩ := post
  rcases step with ⟨_,eq,_⟩|⟨d,b,u,rfl,_⟩
  · exact ⟨l,p.trans (congrArg (List.append l) eq)⟩
  · exact ⟨l++[(d,b)],by rw [p,List.append_assoc];rfl⟩

theorem Cases.apply (step : Cases z t o) (fit : FitsLog c M n r E)
    (inv : Maintains c M n r z) (post : PrefixOfLog E t) :
    o.1 = t ∧ Maintains c M n r o := by
  obtain ⟨ids,num,axes,scan,bill⟩ := inv
  rcases step with ⟨rfl,he,hd,hA⟩|⟨d,b,u,rfl,hA,rfl⟩
  · refine ⟨rfl,?_⟩
    dsimp only [Maintains]
    rw [he,hd,hA]
    exact ⟨ids,num,axes,scan,bill⟩
  obtain ⟨l,hist⟩ := post
  obtain ⟨valid,two,length,cover⟩ := fit l d b z.1.2 hist
  rw [ids,num] at valid two
  rw [ids,← axes] at length
  rw [ids,num,← axes] at cover
  let lane := if d.tipRow then z.2.1.1 else z.2.1.2
  let edits := d.liveEdits z.1.1.1.A b lane
  have update : Step2.commit z.1.1.1.A edits = u.A := by
    refine (two.commit valid ?_).trans hA.symm
    intro x out
    exact List.mem_filter.mpr ⟨cover x out,by simp [out.1,edge_iff,out.2]⟩
  have size : edits.length ≤ 3*(lane.length+1) := by
    unfold edits Step2.liveEdits
    rw [Step2.edits_length]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (List.length_filter_le _ _))
  have head : (advance z u d b).1 = ((u,d :: z.1.1.2),(d,b) :: z.1.2) := by
    change (({u with A := Step2.commit z.1.1.1.A edits},_),_) = _
    rw [update]
  refine ⟨head,?_⟩
  unfold Maintains
  rw [head]
  change ((d,b) :: z.1.2).map Prod.fst = d :: z.1.1.2 ∧
    replaySteps M (d :: z.1.1.2) = u.A ∧
    Lanes.add z.2.1 d = lanes c (d :: z.1.1.2) ∧
    z.2.2.1 + lane.length ≤ budget n r (d :: z.1.1.2) ∧
    z.2.2.2 + edits.length ≤ 3*((d :: z.1.1.2).length + (z.2.2.1+lane.length))
  refine ⟨by rw [List.map_cons,ids],?_,by rw [axes];rfl,?_,?_⟩
  · change d.after (replaySteps M z.1.1.2) = u.A
    rw [num,hA]
  · rw [budget_cons]
    exact Nat.add_le_add scan length
  · rw [List.length_cons]; omega

end UMP.HI.Reverse.Heads.Online
