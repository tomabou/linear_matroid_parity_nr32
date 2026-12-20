import UMP.HITwoActive

/-! # Bounding the full pivot rectangles in the recorded run

Keep the original names and every bud, even the ones that will retire
or have not yet appeared. Allow an extra slot for the current tip. This
upper bound on the work set does not need the two-entrance property.
-/
namespace UMP.HI.Reverse
open Dictionary Augment Cover Config Meter.Augmented Recorder Finset

variable {V : Type} [DecidableEq V]

def retain (u : Finset V) : List (Step2 V) → Finset V
  | [] => u
  | d :: ds => insert d.bud (retain u ds)

theorem retain_parts (c : Config V) (u : Finset V) (ds : List (Step2 V))
    (side : ∀ i b, c.base (c.reserve i b) = b) (order : Recorder.Allocated c ds) (e : ℕ) :
    (part c.base e (retain u ds)).card ≤
      (part c.base e u).card + sideCount (decide (e = 0)) (ds.map Step2.pivot) := by
  induction ds with
  | nil => simp [retain, sideCount]
  | cons d ds ih =>
    rw [Recorder.Allocated] at order
    have eq : c.base d.bud = !d.tipRow := by rw [order.1, side]
    have ins : (part c.base e (insert d.bud (retain u ds))).card ≤
        (part c.base e (retain u ds)).card + (if (!d.tipRow) = decide (e = 0) then 1 else 0) := by
      unfold part
      rw [filter_insert]
      by_cases h0 : e = 0 <;> cases ht : d.tipRow <;> simp [h0,eq,ht]
      all_goals exact card_insert_le _ _
    specialize ih order.2.2.2
    rw [retain,List.map_cons,sideCount,show d.pivot.tipRow = d.tipRow from rfl]
    omega

theorem writes_sum (base : V → Bool) (w : Finset V) (a b : Step2 V → V)
    (ds : List (Step2 V)) :
    (ds.map (fun d => (d.writes base (insert d.tip w) (a d) (b d)).card)).sum ≤
      3*((part base 0 w).card * sideCount false (ds.map Step2.pivot) +
        (part base 1 w).card * sideCount true (ds.map Step2.pivot) + ds.length) := by
  induction ds with
  | nil => simp [sideCount]
  | cons d ds ih =>
    have extra (e) : (part base e (insert d.tip w)).card ≤ (part base e w).card + 1 := by
      unfold part
      rw [filter_insert]
      split
      · exact card_insert_le _ _
      · omega
    have one := d.writes_card base (insert d.tip w) (a d) (b d)
    have r := extra 0
    have c := extra 1
    cases h : d.tipRow <;>
      simp [sideCount,show d.pivot.tipRow = d.tipRow from rfl,h,Nat.mul_add] at one ⊢ <;>
      omega

variable {F : Type} [Field F] [DecidableEq F] {n r N k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Vertex n r (N+1)) F}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Vertex n r (N+1)))}

theorem scheduleLog_writes (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (stop : (scheduleLog T N k).1.state = (t,ds))
    (a b : Step2 (Vertex n r (N+1)) → Vertex n r (N+1)) :
    let c := setup s Z N
    let w := retain (c.start (padded h (N+1))).pool ds
    (ds.map (fun d => (d.writes c.base (insert d.tip w) (a d) (b d)).card)).sum ≤
      24*(n*r) + 6*n := by
  obtain ⟨_,len,sp,_,_⟩ := scheduleLog_terminal h good bound stop
  obtain ⟨rows,cols⟩ := scheduleLog_sides h good bound stop
  let c := setup s Z N
  let u := (c.start (padded h (N+1))).pool
  have init := initial_parts (s := s) (Z := Z) (padded h (N+1))
  dsimp only at init
  rw [input_size,h.2] at init
  have cr := retain_parts c u ds (fun _ _ => rfl) sp.order 0
  have cc := retain_parts c u ds (fun _ _ => rfl) sp.order 1
  have br : (part c.base 0 (retain u ds)).card ≤ 2*r :=
    cr.trans ((Nat.add_le_add init.1 rows).trans_eq (by ring))
  have bc : (part c.base 1 (retain u ds)).card ≤ 4*n :=
    cc.trans ((Nat.add_le_add init.2 cols).trans_eq (by ring))
  exact (writes_sum c.base (retain u ds) a b ds).trans
    ((Nat.mul_le_mul_left 3 (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul br cols) (Nat.mul_le_mul bc rows)) len)).trans_eq (by ring))

end UMP.HI.Reverse
