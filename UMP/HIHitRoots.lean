import UMP.HIHitChoice

/-! # Recovery of the active singleton set without rebuilding the chart -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

theorem labeled_step (a : c.model.Mutation P s k t) (l : s.labeled x = true) :
    t.labeled x = true := by
  cases a with
  | grow =>
    simp [Config.model,Config.interface,Config.discover]
    split <;> simp [instant,State.join,Config.lower,State.pivot,prepare,l]
  | blossom =>
    simp [Config.model,Config.interface,Config.merge]
    split
    · exact l
    split <;> try split
    all_goals simp [insertArm,reuse,State.join,State.install,State.pivot,l]

theorem root_labeled (tr : c.Changes P (c.start A) m s) (hx : x ∈ c.roots) :
    s.labeled x = true := by
  induction tr with
  | refl => simpa [Config.start] using hx
  | next _ step ih => exact labeled_step step ih

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

def liveRoots (t : State (Vertex n r (N+1)) F) :=
  univ.filter fun i => t.labeled (unitRow n N i) = true

theorem hit_roots (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    liveRoots t = Blocks.active A s := by
  obtain ⟨_,log⟩ := hit_log hs bound hit
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  have c := (setup_bank bound).census tr
  ext i
  simp only [liveRoots,mem_filter,mem_univ,true_and]
  constructor
  · intro l
    have out : t.known (unitRow n N i) = false := by
      cases e : t.known (unitRow n N i) with
      | false => rfl
      | true =>
        exact (log.not_original (.inr i) ((c.2 _ e).resolve_left (by simp [unitRow,setup]))).elim
    simpa [setup,unitRow] using c.1 _ l out
  · intro hi
    exact root_labeled tr (by simp [setup,unitRow,hi])

end UMP.HI.Reverse
