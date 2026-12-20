import UMP.HIOnlineProof
import UMP.HIBackSim

/-! # Executing the numerical assignments inside the guarded HI scan

The reference log is used only by the proof of simulation. The executable
search discovers the next head from its current state and applies the
edits to the same matrix that is used for the next test. -/
namespace UMP.HI.Reverse.Heads.Online
open Config Recorder Model Meter.Augmented Dictionary Augment Cover
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]
    {n r m N k : ℕ} {c : Config V} {M : V → V → F} {E : List (Step2 V × V)}
    {z o : Input V F × Work V} {t : Input V F}


theorem FitsLog.backward [Fintype V] (h : FitsLog c M n r E) :
    (callbacks c).Backward (Maintains c M n r) (PrefixOfLog E) where
  growPrev s k x y flag :=
    (grow_cases c (s,([],[]),0,0) k x y flag).before
  joinPrev s k x y :=
    (join_cases c (s,([],[]),0,0) k x y).before
  grow u inv k x y flag := (grow_cases c u k x y flag).apply h inv
  join u inv k x y := (join_cases c u k x y).apply h inv

variable {s : UMP.Selection n} {A : PairMatrix F r n} {Z : Finset (Fin r)}
    {T : Stored.Packed F s Z}

theorem fits (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    FitsLog (setup s Z N) (fill (Stored.unpack T) (N+1)) n r (run T N k).1.state.2 := by
  intro l d b prev e
  obtain ⟨ok,two⟩ := correct h good bound k l d b prev e
  have record : (scheduleLog T N k).1.state.2 =
      l.map Prod.fst ++ d :: prev.map Prod.fst := by
    rw [← project,e,List.map_append,List.map_cons]
  exact ⟨ok,two,scheduleLog_lane_cover h good bound record⟩

@[noinline] def search (T : Stored.Packed F s Z) (N k : ℕ) :=
  let c := setup s Z N
  let M := fill (Stored.unpack T) (N+1)
  let a := actions (F := F) c
  let e := hooks (F := F) c
  let d := callbacks (F := F) c
  let b := e.window (a.window c.span)
  let p := e.plan (a.plan (Config.layout (sorted (s := s) (Z := Z) (N := N))).prefixPlan)
  (d.window b).countRounds (d.plan p) k (((c.start M,[]),[]),startLanes c,0,0)

theorem search_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    Good (Maintains (setup s Z N) (fill (Stored.unpack T) (N+1)) n r)
      (search T N k) (run T N k) := by
  let c := setup s Z N
  let M := fill (Stored.unpack T) (N+1)
  let a := actions (F := F) c
  let e := hooks (F := F) c
  let z : Input _ F × Work _ := (((c.start M,[]),[]),startLanes c,0,0)
  refine (fits h good bound k).backward.rounds (e.window (a.window c.span))
    (e.plan (a.plan (Config.layout (sorted (s := s) (Z := Z) (N := N))).prefixPlan))
    k z ⟨rfl,rfl,rfl,le_rfl,le_rfl⟩ ⟨[],rfl⟩

def schedule (T : Stored.Packed F s Z) (N k : ℕ) :=
  let z := search T N k
  (erasure (erasure z),z.1.state.2.2)

theorem schedule_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (hr : 0 < r) (bound : 2*n ≤ N) (k : ℕ) :
    let z := schedule T N k
    z.1 = scheduleLog T N k ∧ z.2.1 ≤ 8*(n*r) ∧ z.2.2 ≤ 30*(n*r) := by
  have sim := search_spec h good bound k
  have eq : (schedule T N k).1 = scheduleLog T N k :=
    (congrArg erasure sim.1).trans (simulation T N k).1
  have trace : (scheduleLog T N k).1.state = (search T N k).1.state.1.1 := by
    rw [← eq,schedule]
    simp only [erasure,forget_state]
  obtain ⟨_,len,_,_⟩ := scheduleLog_terminal h good bound trace
  obtain ⟨row,col⟩ := scheduleLog_sides h good bound trace
  obtain ⟨_,_,_,sc,wr⟩ := sim.2
  have v : (search T N k).1.state.2.2.1 ≤ 8*(n*r) := by
    apply sc.trans
    exact (Nat.add_le_add (Nat.mul_le_mul_left (2*r) col) (Nat.mul_le_mul_left (4*n) row)).trans_eq
      (by ring)
  refine ⟨eq,v,wr.trans ?_⟩
  refine (Nat.mul_le_mul_left 3 (Nat.add_le_add len v)).trans ?_
  have := Nat.le_mul_of_pos_right n hr
  omega

end UMP.HI.Reverse.Heads.Online
