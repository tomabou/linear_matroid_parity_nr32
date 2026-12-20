import UMP.HITwoActiveWrites
import UMP.HITwoGrowBudget
import UMP.HITwoMergeRun
import UMP.HIPivotScatter

/-! # Static scan domains for the actual HI pivot log

Every exterior contact is either an input slot or the bud of an
earlier instruction. Adding back retired names and including later
buds preserves coverage while retaining the two axis bounds.
-/
namespace UMP.HI.Config
open Finset
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
    {c : Config V} {s t : State V F} {m : ℕ}

theorem Changes.pool_buds (tr : c.Changes c.ChartSource s m t) :
    ∀ z ∈ t.pool, z ∈ s.pool ∨ ∃ x, (x,z) ∈ t.dummy := by
  induction tr with
  | refl => exact fun _ hz => .inl hz
  | @next i u k v _ step ih =>
    have push (d : Step2 V) : ∀ z ∈ d.swap u.pool,
        z ∈ s.pool ∨ ∃ x, (x,z) ∈ insert (d.tip,d.bud) u.dummy := by
      intro z hz
      rcases mem_insert.mp hz with rfl|old
      · exact .inr ⟨_,mem_insert_self _ _⟩
      rcases ih z (mem_erase.mp old).2 with h|⟨x,h⟩
      · exact .inl h
      · exact .inr ⟨x,mem_insert_of_mem h⟩
    cases step with
    | @grow i j x y _ _ _ slot inp un edge =>
      generalize hs : c.model.discover u k x y (c.model.edge u x ((c.model (F := F)).mate y)) = v
      change c.discover u k x y (c.model.edge u x (c.mate y)) = v at hs
      subst v
      cases c.model.edge u x (c.mate y)
      · exact ih
      · exact push (c.make u x y (c.pair y))
    | @blossom level i j x y scan kh hh hi hj high low edge sep same =>
      generalize hs : c.model.merge u k x y = v
      change c.merge u k x y = v at hs
      subst v
      simp only [merge]
      split
      · exact ih
      · rename_i f _
        split
        · split
          · exact ih
          · rename_i g _
            exact push (c.make u f.left g (f.inside u))
        · exact ih

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Augment Cover Config Recorder Finset

variable {V : Type} [DecidableEq V]

theorem mem_retain (u : Finset V) (ds : List (Step2 V)) (z : V) :
    z ∈ retain u ds ↔ z ∈ u ∨ ∃ d ∈ ds, d.bud = z := by
  induction ds with
  | nil => simp [retain]
  | cons d ds ih =>
    simp only [retain,mem_insert,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [eq_comm (a := z) (b := d.bud)]
    tauto

variable {F : Type} [Field F] [DecidableEq F] {n r N k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Vertex n r (N+1)) F}
    {T : Stored.Packed F s Z} {ds l prev : List (Step2 (Vertex n r (N+1)))}
    {d : Step2 (Vertex n r (N+1))}

theorem scheduleLog_parts (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (stop : (scheduleLog T N k).1.state = (t,ds)) :
    let c := setup s Z N
    let u := (c.start (fill (Stored.unpack T) (N+1))).pool
    (part c.base 0 (retain u ds)).card ≤ 2*r ∧ (part c.base 1 (retain u ds)).card ≤ 4*n := by
  rw [good,fill_eq]
  obtain ⟨_,_,sp,_,_⟩ := scheduleLog_terminal h good bound stop
  obtain ⟨rows,cols⟩ := scheduleLog_sides h good bound stop
  let c := setup s Z N
  let u := (c.start (padded h (N+1))).pool
  have init := initial_parts (s := s) (Z := Z) (padded h (N+1))
  dsimp only at init
  rw [input_size,h.2] at init
  have cr := retain_parts c u ds (fun _ _ => rfl) sp.order 0
  have cc := retain_parts c u ds (fun _ _ => rfl) sp.order 1
  exact ⟨cr.trans ((Nat.add_le_add init.1 rows).trans_eq (by ring)),
    cc.trans ((Nat.add_le_add init.2 cols).trans_eq (by ring))⟩


theorem scheduleLog_retain (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (record : (scheduleLog T N k).1.state.2 = l ++ d :: prev) :
    let M := replaySteps (fill (Stored.unpack T) (N+1)) prev
    let c := setup s Z N
    let u := (c.start (fill (Stored.unpack T) (N+1))).pool
    ∀ z, d.Outside M z → z ∈ retain u (scheduleLog T N k).1.state.2 := by
  obtain ⟨t,_,_,eq,sp,_,tr,whole,valid,_⟩ := scheduleLog_guarded_full h good bound k l d prev record
  let M := fill (Stored.unpack T) (N+1)
  let c := setup s Z N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have sd : c.Seed M := seed _
  have init := sd.stage (by
    unfold M
    rw [good,fill_eq]
    exact support_padded h)
  have outside := (tr.outside_pool init (setup_bank bound) off_input ne whole valid).2.2
  rw [eq,record]
  dsimp only
  intro z out
  apply (mem_retain _ _ _).mpr
  rcases tr.pool_buds z (outside z out.1 out.2.symm) with old|⟨x,hx⟩
  · exact .inl old
  have back : Recorder.names prev = t.dummy := sp.pairs
  rw [←back,Recorder.names,List.mem_toFinset,List.mem_map] at hx
  obtain ⟨e,he,ex⟩ := hx
  exact .inr ⟨e,List.mem_append_right _ (List.mem_cons_of_mem _ he),(Prod.mk.inj ex).2⟩

end UMP.HI.Reverse
