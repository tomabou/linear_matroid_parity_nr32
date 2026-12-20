import UMP.ThreePanelSweep
import UMP.ThreePanelValid

/-! # Correctness and visit bound for the executable two-panel phase -/
namespace UMP.Dictionary.Three.Batch
open Matrix Finset Sum Augment Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
  {s t : Selection n} {Z W : Finset (Fin r)} {A : PairMatrix F r n}
  {m m' : Bank s Z F} {ps : List (Hit s Z)} {h : Completed A s Z}

/-- The list of selections exists only in this theorem. Both stopping and
the sequence of successes refer to the same final numerical snapshot. -/
theorem Inv.sequence (u : Inv h t W m) (b : Blocked A s)
    (steps : Steps (machine s Z F) (legal s Z) m ps m')
    (listed : ∀ p ∈ ps, p.1 ∈ centers s)
    (no : ¬ ∃ p, Candidate (legal s Z m') (centers s) p) :
    let w := ps.foldl applyHit (t,W)
    Inv h w.1 w.2 m' ∧ ∃ l, Layers.Segment A t 2 (l,w.1) ∧ l.length = ps.length ∧
      (t :: l).getLast? = some w.1 := by
  induction steps generalizing t W with
  | done m =>
    exact ⟨u,[],⟨⟨u.done.independent,u.close b no⟩,rfl,fun e => e⟩,rfl,rfl⟩
  | @more m m' e f p ps yes _ ih =>
    obtain ⟨i,rfl,rfl⟩ := (centers_mem s).mp (listed _ List.mem_cons_self)
    rcases p with ⟨⟨j,k⟩,⟨x,y⟩,⟨⟩⟩
    obtain ⟨sh,_,next⟩ := u.hit (i := i) (j := j) (k := k) (x := x) (y := y) b yes
    obtain ⟨last,l,seg,len,term⟩ := ih next (fun q hq => listed q (List.mem_cons_of_mem _ hq)) no
    refine ⟨last,change t i j k :: l,⟨seg.ready,?_,?_⟩,by simp [len],?_⟩
    · exact seg.count.trans (by rw [sh.1.2,List.length_cons,add_assoc,add_comm 1])
    · intro tail v rest
      exact Route.advance u.done.independent sh (seg.join rest)
    · rw [List.getLast?_cons_cons]
      exact term

theorem finish_spec (h : Completed A s Z) (b : Blocked A s) :
    Result A s Z (finish (fundamental h)) := by
  let B := startBank (fundamental h)
  let z := run s Z B
  let w := z.pivots.foldl applyHit (s,Z)
  obtain ⟨steps,no,cost⟩ := run_spec s Z B
  have listed : ∀ p ∈ z.pivots, p.1 ∈ centers s :=
    fun _ mem => stack_pivots_mem (machine s Z F) (centers s) B mem
  obtain ⟨last,l,seg,len,term⟩ := (begin_inv h b).sequence b steps listed no
  change Inv h w.1 w.2 z.table at last
  change Layers.Segment A s 2 (l,w.1) at seg
  change l.length = z.pivots.length at len
  obtain ⟨a,num,dist⟩ := last.count
  have size : w.1.card = s.card + l.length := seg.count
  have eq : a = z.pivots.length := by
    rw [card_sdiff_of_subset last.sub] at num
    have := h.2
    have := last.done.2
    omega
  rw [eq] at num dist
  refine ⟨⟨l,seg,len,term⟩,⟨last.done,?_⟩,last.sub,num,dist,cost.trans (budget_bound s Z h.2)⟩
  exact (Stored.unpack_pack _).trans ((Stored.restore_eq _ _ _ _ _).trans
    (Panels.Exec.restoreOrdered_spec h last.done last.sub))

theorem from_packed (b : Blocked A s) (M : Stored.Packed F s Z)
    (ok : ∃ h : Completed A s Z, Stored.unpack M = fundamental h) :
    Result A s Z (finish (Stored.unpack M)) := by
  obtain ⟨h,e⟩ := ok
  rw [e]
  exact finish_spec h b

end UMP.Dictionary.Three.Batch
