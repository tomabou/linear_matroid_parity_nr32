import UMP.HITwoHeads
import UMP.HIReducedTipWalls

/-!
# Stored tip contacts at the terminal numerical matrix

An old tip is sealed in a block, and the next mask is constant on
that block. Its entire row and column keep their values, including
zeros at later allocations. The two recorded heads therefore suffice
at the terminal matrix as well as at the time of the insertion.
-/

namespace UMP.HI.Reverse.Heads
open Config Recorder Meter.Augmented Dictionary Augment Cover

variable {F : Type} [Field F] [DecidableEq F] {n r N k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}

/-- The suffix of the numerical log is a prefix in time. An insertion
in this suffix has exactly the same tip values in the final table. -/
theorem tip_values (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) {l prev : List (Step2 (Vertex n r (N+1)))}
    (eq : (scheduleLog T N k).1.state.2 = l ++ prev)
    {d : Step2 (Vertex n r (N+1))} (hd : d ∈ prev) (y : Vertex n r (N+1)) :
    let t := (run T N k).1.state.1.1
    let B := replaySteps (fill (Stored.unpack T) (N+1)) prev
    t.A d.tip y = B d.tip y ∧ t.A y d.tip = B y d.tip := by
  induction l using List.reverseRecOn generalizing prev with
  | nil =>
    have state : (run T N k).1.state.1 = (scheduleLog T N k).1.state := by
      rw [← (simulation T N k).1,erasure,forget_state]
    have num : replaySteps (fill (Stored.unpack T) (N+1)) (scheduleLog T N k).1.state.2 =
        (scheduleLog T N k).1.state.1.A := (scheduleLog_spec T N k).2.numeric
    rw [eq,List.nil_append] at num
    rw [state,num]
    exact ⟨rfl,rfl⟩
  | append_singleton l p ih =>
    rw [List.append_assoc,List.singleton_append] at eq
    obtain ⟨a,b⟩ := ih eq (List.mem_cons_of_mem p hd)
    obtain ⟨u,_,_,num,sp,_,tr,whole,valid,_⟩ := scheduleLog_guarded_full h good bound k l p prev eq
    have mem : (d.tip,d.bud) ∈ u.dummy := by
      have namesEq : Recorder.names prev = u.dummy := sp.pairs
      rw [← namesEq,Recorder.names,List.mem_toFinset]
      exact List.mem_map.mpr ⟨d,hd,rfl⟩
    have old := valid.old_of_adj ((TipWalls.trace (setup_bank bound) tr).own _ mem)
    have sealed := (TipPaths.trace (setup_bank bound) tr _ mem).2.1
    have stable := valid.protect old (fun z e => whole _ _ (sealed z e)) y
    let B := replaySteps (fill (Stored.unpack T) (N+1)) prev
    have step : p.after B d.tip y = B d.tip y ∧ p.after B y d.tip = B y d.tip := by
      unfold B
      rw [num]
      exact stable
    exact ⟨a.trans step.1,b.trans step.2⟩

theorem terminal_tips (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    let t := (run T N k).1.state.1.1
    ∀ e ∈ (run T N k).1.state.2, ∀ y,
      Adj t.A e.1.tip y → y = e.1.bud ∨ y = e.1.g ∨ y = e.2 := by
  rintro t ⟨d,b⟩ mem y adj
  obtain ⟨l,prev,eq⟩ := List.append_of_mem mem
  obtain ⟨valid,two⟩ := correct h good bound k l d b prev eq
  have record := (project T N k).symm.trans (congrArg (List.map Prod.fst) eq)
  rw [List.map_append] at record
  obtain ⟨row,col⟩ := tip_values h good bound record
    (show d ∈ ((d,b)::prev).map Prod.fst by simp) y
  let B := replaySteps (fill (Stored.unpack T) (N+1)) (prev.map Prod.fst)
  have atBirth : Adj (d.after B) d.tip y := by
    change Adj t.A d.tip y at adj
    rw [Adj,row,col] at adj
    exact adj
  by_cases bud : y = d.bud
  · exact .inl bud
  have old : d.old y := ⟨bud,fun e => valid.preserved.flip atBirth (congrArg _ e.symm)⟩
  obtain ⟨inside,arc⟩ := (valid.tip old).mp atBirth
  exact .inr (two y old inside arc.symm)

end UMP.HI.Reverse.Heads
