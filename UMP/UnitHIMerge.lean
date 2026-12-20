import UMP.UnitHIScan
import UMP.UnitHIRead
import UMP.HIOnlineRun

/-! # Substituting the computed exits into both the state and the journal

The suffix operation describes the two arms following the computed
exit labels. Only the scalar exit computation is charged in this file.
-/
namespace UMP.UnitCost.HIFork
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Reverse.Heads.Online
open HI.Model HI.Meter HI.Meter.Augmented Finset

variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V] [Fintype V]
    {n r m k : ℕ} {s : State V F} {c : Config V} {f : Fork V} {x y : V}
    (A : PairMatrix F r n) (e : V ≃ Fin m)

abbrev Journal (V F : Type) := Online.Input V F
abbrev Counted (V F : Type) := Journal V F × ℕ

def readID (fallback : V) (i : ℕ) : V :=
  if hi : i < m then e.symm ⟨i,hi⟩ else fallback

def find (c : Config V) (s : State V F) (x y : V) : Fork V × ℕ :=
  let z := direct A e c s x y
  let u := readID e x z.1.1
  let v := readID e y z.1.2
  (⟨u,v,suffix (s.path x) u,suffix (s.path y) v⟩,z.2)

theorem find_spec (bank : c.Bank) (h : c.MergeScan s k x y) :
    let z := find A e c s x y
    s.fork x y = some z.1 ∧ z.2 + 816*(labels s).card ≤
      816*(labels (c.merge s k x y)).card := by
  have guard := h
  obtain ⟨_,_,_,g,kh,hh,hi,hj,hu,hv,edge,sep,same⟩ := guard
  obtain ⟨f,found,_⟩ := (bank.beforeChart.shape g kh hh hi hj hu hv edge sep same).found
  obtain ⟨ans,bill⟩ := exits_spec A e bank h found
  obtain ⟨_,_,_,high,low⟩ := s.fork_spec found
  have credit := arrival_credit bank h found
  dsimp only [find]
  rw [direct_eq]
  constructor
  · simp only [ans,ids,found,Option.some.injEq]
    simp [readID,(e f.left).isLt,(e f.right).isLt,←high,←low]
  · omega

def commit (c : Config V) (z : Journal V F) (k : ℕ) (x y : V) (f : Fork V) :
    Journal V F :=
  let s := z.1.1
  if f.left = f.right then
    match f.high.head? with
    | none => z
    | some g =>
      let d := c.make s f.left g (f.inside s)
      ((c.insertArm s k x y f d,d::z.1.2),(d,f.low.head?.getD g)::z.2)
  else ((c.reuse s k x y f,z.1.2),z.2)

theorem commit_eq (c : Config V) (z : Journal V F) (k : ℕ)
    (found : z.1.1.fork x y = some f) :
    commit c z k x y f = (hooks c).attach.merge z k x y := by
  simp only [commit,EventLog.attach,hooks,Recorder.actions,screen,model,interface,
    Config.merge,found]
  by_cases eq : f.left = f.right
  · simp only [ite_eq_left eq]
    cases f.high.head? <;> rfl
  · simp only [ite_eq_right eq]

def compute (c : Config V) : Stripe.Replacement (hooks (F := F) c).attach ℕ where
  grow z k x y flag := ((hooks c).attach.discover z.1 k x y flag,z.2)
  join z k x y :=
    let a := find A e c z.1.1.1 x y
    (commit c z.1 k x y a.1,z.2+a.2)

def Budget (z : Counted V F) := z.2 ≤ 816*(labels z.1.1.1).card

omit [DecidableEq F] in
theorem growth (c : Config V) (s : State V F) (k : ℕ) (x y : V) (flag : Bool) :
    labels s ⊆ labels (c.discover s k x y flag) := by
  intro z hz
  have lab := (mem_filter.mp hz).2
  cases flag <;> simp [labels,Config.discover,instant,Config.lower,prepare,State.join,State.pivot,lab]

theorem grow_budget (c : Config V) (z : Counted V F) (k : ℕ) (x y : V) (flag : Bool)
    (b : Budget z) : Budget ((compute A e c).grow z k x y flag) :=
  b.trans (Nat.mul_le_mul_left _ (card_le_card (growth c z.1.1.1 k x y flag)))

theorem join_budget (z : Counted V F) (bank : c.Bank) (b : Budget z)
    (h : c.MergeScan z.1.1.1 k x y) :
    let a := (compute A e c).join z k x y
    a.1 = (hooks c).attach.merge z.1 k x y ∧ Budget a := by
  obtain ⟨eq,cost⟩ := find_spec A e bank h
  have matchState := commit_eq c z.1 k eq
  refine ⟨matchState,?_⟩
  dsimp only [Budget,compute]
  rw [matchState]
  change z.2 + _ ≤ 816 * (labels (c.merge z.1.1.1 k x y)).card
  unfold Budget at b
  omega

end UMP.UnitCost.HIFork
