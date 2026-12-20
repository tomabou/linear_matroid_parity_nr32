import UMP.UnitHIRounds
import UMP.UnitHIOnline

/-! # Exit search at the actual packed HI input

The two simulations use the same screen, updating bucket limits, test
order, and numerical event log. Only the representation proof uses the
older implementation. -/
namespace UMP.UnitCost.HIFork
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Reverse.Heads.Online
open HI.Model HI.Meter HI.Meter.Augmented Dictionary Augment Cover

set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r k N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}

def pairIndex (n : ℕ) : Fin n × Bool ≃ Fin (n*2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

def numbering (n r N : ℕ) :
    Vertex n r (N+1) ≃ Fin (n*2+(r+(N+1)*2)) :=
  (Equiv.sumCongr (pairIndex n)
    ((Equiv.sumCongr (Equiv.refl _) (pairIndex (N+1))).trans finSumFinEquiv)).trans finSumFinEquiv

/-- The fork code reads only its row array. Its ambient matrix is unused. -/
def meter (T : Stored.Packed F s Z) (N k : ℕ) :=
  counted (0 : PairMatrix F r n) (numbering n r N) (sorted (s := s) (Z := Z) (N := N))
    (fill (Stored.unpack T) (N+1)) k

theorem meter_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) : Good Budget (meter T N k) (Heads.run T N k) := by
  let M := fill (Stored.unpack T) (N+1)
  let c := setup s Z N
  have sd : c.Seed M := seed _
  have bk : c.Bank := setup_bank bound
  have rank := sd.rankRules bk (by
    unfold M
    rw [good,fill_eq]
    exact support_padded h)
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have iv := (rank.search bk ne setup_lines.inv).invariant bk ne
  have supply : c.Supply (c.start M) := by
    apply Supply.start
    · intro i b
      simp [c,setup]
    · rintro i b (⟨j,a⟩|z|d) <;> simp [Adj,c,M,fill,setup]
  have init : c.Context (c.History M) (c.start M) :=
    ⟨sd.history,supply,.start _ _,.start _ _⟩
  exact counted_spec _ _ bk iv init sorted k

def search (T : Stored.Packed F s Z) (N k : ℕ) :=
  let c := setup s Z N
  let M := fill (Stored.unpack T) (N+1)
  let e := numbering n r N
  let d := compute (0 : PairMatrix F r n) e c
  let a := live (0 : PairMatrix F r n) e c
  let p := (Config.layout (F := F) (sorted (s := s) (Z := Z) (N := N))).prefixPlan
  (a.window (d.window (window c))).countRounds (a.plan (d.plan (plan p))) k
    ((((c.start M,[]),[]),0),startLanes c,0,0)

theorem search_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    Good (fun z => Exact (setup s Z N) (fill (Stored.unpack T) (N+1)) n r (flat z))
      (search T N k) (meter T N k) := by
  let c := setup s Z N
  let M := fill (Stored.unpack T) (N+1)
  let e := numbering n r N
  let d := compute (0 : PairMatrix F r n) e c
  let p := (Config.layout (F := F) (sorted (s := s) (Z := Z) (N := N))).prefixPlan
  let z : Live _ F := ((((c.start M,[]),[]),0),startLanes c,0,0)
  have prev : PrefixOfLog (Heads.run T N k).1.state.2 (meter T N k).1.state.1 := by
    rw [← (meter_spec h good bound k).1,erasure,forget_state]
    exact ⟨[],rfl⟩
  exact (liveBackward (0 : PairMatrix F r n) e (Online.fits h good bound k)).rounds
    (d.window (window c)) (d.plan (plan p)) k z ⟨⟨rfl,rfl,rfl,le_rfl,le_rfl⟩,rfl⟩ prev

theorem original_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    Good (Exact (setup s Z N) (fill (Stored.unpack T) (N+1)) n r)
      (Online.search T N k) (Heads.run T N k) := by
  let c := setup s Z N
  let M := fill (Stored.unpack T) (N+1)
  let p := (Config.layout (F := F) (sorted (s := s) (Z := Z) (N := N))).prefixPlan
  let z : Journal _ F × Work _ := (((c.start M,[]),[]),startLanes c,0,0)
  exact (oldBackward (Online.fits h good bound k)).rounds
    (window c) (plan p) k z ⟨⟨rfl,rfl,rfl,le_rfl,le_rfl⟩,rfl⟩ ⟨[],rfl⟩

theorem search_eq (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    let z := search T N k
    let w := Online.search T N k
    erasure (erasure z) = erasure w ∧ flat z.1.state = w.1.state ∧
      z.1.state.1.2 ≤ 816*(n*2+(r+(N+1)*2)) := by
  obtain ⟨erase,b⟩ := meter_spec h good bound k
  obtain ⟨sim,_,bills⟩ := search_spec h good bound k
  obtain ⟨old,_,paid⟩ := original_spec h good bound k
  have eq := (congrArg erasure sim).trans (erase.trans old.symm)
  have same := congrArg (fun p => p.1.state) eq
  simp only [erasure,forget_state] at same
  rw [← sim,erasure,forget_state] at b
  refine ⟨eq,Prod.ext same ?_,b.trans (Nat.mul_le_mul_left _ ?_)⟩
  · rw [bills,paid]
    unfold flat
    rw [same]
  · exact (Finset.card_le_univ _).trans_eq
      ((Fintype.card_congr (numbering n r N)).trans (Fintype.card_fin _))

end UMP.UnitCost.HIFork
