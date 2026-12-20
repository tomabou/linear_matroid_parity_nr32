import UMP.HITwoRetain

/-! # Online lists of numerical pivot candidates

The scan for the current pivot uses only the preceding instructions.
The selected side is known directly from the instruction, including
when the new bud will be placed on the opposite side.
-/

namespace UMP.HI.Reverse.Heads
open Dictionary Augment Cover Config Recorder Finset
variable {V : Type}

abbrev Lanes (V : Type) := List V × List V

def startLanes (c : Config V) : Lanes V :=
  let u := c.roots ++ c.input
  (u.filter c.base, u.filter (fun x => !c.base x))

def Lanes.add (a : Lanes V) (d : Step2 V) : Lanes V :=
  if d.tipRow then (a.1,d.bud :: a.2) else (d.bud :: a.1,a.2)

def lanes (c : Config V) (ds : List (Step2 V)) : Lanes V :=
  ds.foldr (fun d a => Lanes.add a d) (startLanes c)

theorem lanes_cons (c : Config V) (d : Step2 V) (ds : List (Step2 V)) :
    lanes c (d :: ds) = Lanes.add (lanes c ds) d := rfl

theorem lanes_length (c : Config V) (ds : List (Step2 V)) (b : Bool) :
    (if b then (lanes c ds).1 else (lanes c ds).2).length =
    (if b then (startLanes c).1 else (startLanes c).2).length +
      sideCount b (ds.map Step2.pivot) := by
  induction ds with
  | nil => simp [sideCount,lanes]
  | cons d ds ih =>
    rw [lanes_cons]
    cases b <;> cases e : d.tipRow <;>
      simp [Lanes.add,sideCount,show d.pivot.tipRow = d.tipRow from rfl,e] at ih ⊢ <;>
      omega

private theorem sideCount_suffix (b : Bool) (l ds : List (Step2 V)) :
    sideCount b (ds.map Step2.pivot) ≤ sideCount b ((l ++ ds).map Step2.pivot) := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [List.cons_append,List.map_cons,sideCount]
    exact ih.trans (Nat.le_add_left _ _)

variable {F : Type} [Field F] [DecidableEq F] {n r N k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)}
    {T : Stored.Packed F s Z} {l prev : List (Step2 (Vertex n r (N+1)))}
    {d : Step2 (Vertex n r (N+1))}

omit [DecidableEq F] in
theorem startLanes_length (h : Completed A s Z) :
    let a := startLanes (setup s Z N)
    a.1.length ≤ r ∧ a.2.length ≤ 2*n := by
  let c := setup s Z N
  have left : (sides n r N sᶜ).filter c.base = [] := by
    exact List.filter_eq_nil_iff.mpr fun _ m => by simp [c,second_side (Z := Z) m]
  have right : c.roots.filter (fun x => !c.base x) = [] := by
    exact List.filter_eq_nil_iff.mpr fun _ m => by simp [(root_side m).1,c]
  change ((c.roots ++ c.input).filter c.base).length ≤ r ∧
    ((c.roots ++ c.input).filter (fun x => !c.base x)).length ≤ 2*n
  constructor
  · have input : c.input = sides n r N s ++ sides n r N sᶜ := input_eq
    rw [input, List.filter_append, List.filter_append,left,List.append_nil,List.length_append]
    exact (Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)).trans_eq
      (by rw [sides_size,show c.roots.length = Z.card from root_size,Nat.add_comm,h.2])
  · rw [List.filter_append,right,List.nil_append]
    exact (List.length_filter_le _ _).trans_eq input_size

theorem mem_lanes [DecidableEq V] (c : Config V) (ds : List (Step2 V))
    (side : ∀ i b, c.base (c.reserve i b) = b) (order : Recorder.Allocated c ds)
    (z : V) (b : Bool) (eq : c.base z = b)
    (hz : z ∈ retain (c.roots ++ c.input).toFinset ds) :
    z ∈ (if b then (lanes c ds).1 else (lanes c ds).2) := by
  induction ds with
  | nil =>
    rw [retain,List.mem_toFinset] at hz
    cases b <;> simp only [lanes, List.foldr_nil,startLanes, Bool.false_eq_true,ite_false,
      ite_true,List.mem_filter,hz,eq,Bool.not_false,and_self]
  | cons d ds ih =>
    rw [lanes_cons]
    rw [Recorder.Allocated] at order
    rw [retain,mem_insert] at hz
    rcases hz with h|h
    · have he : b = !d.tipRow := by rw [←eq,h,order.1,side]
      cases ht : d.tipRow <;> simp [Lanes.add,he,ht,h]
    · specialize ih order.2.2.2 h
      cases b <;> cases ht : d.tipRow <;> simp [Lanes.add,ht] at ih ⊢ <;> simp [ih]

theorem scheduleLog_lane_cover (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (record : (scheduleLog T N k).1.state.2 = l ++ d :: prev) :
    let M := replaySteps (fill (Stored.unpack T) (N+1)) prev
    let c := setup s Z N
    let a := lanes c prev
    (if d.tipRow then a.1 else a.2).length ≤ (if d.tipRow then 2*r else 4*n) ∧
      ∀ z, d.Outside M z → z ∈ (if d.tipRow then a.1 else a.2) := by
  let M := fill (Stored.unpack T) (N+1)
  let c := setup s Z N
  obtain ⟨t,_,_,eq,sp,_,tr,whole,valid,_⟩ := scheduleLog_guarded_full h good bound k l d prev record
  constructor
  · have sides := scheduleLog_sides h good bound (k := k)
      (t := (scheduleLog T N k).1.state.1) (ds := (scheduleLog T N k).1.state.2) rfl
    rw [record,← List.singleton_append,← List.append_assoc] at sides
    have rows := (sideCount_suffix true (l ++ [d]) prev).trans sides.1
    have cols := (sideCount_suffix false (l ++ [d]) prev).trans sides.2
    have size := startLanes_length (N := N) h
    rw [lanes_length]
    cases d.tipRow
    · exact (Nat.add_le_add size.2 cols).trans_eq (by simp only [Bool.false_eq_true, ite_false]; ring)
    · exact (Nat.add_le_add size.1 rows).trans_eq (by simp only [ite_true]; ring)
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have sd : c.Seed M := seed _
  have init := sd.stage (by
    unfold M
    rw [good,fill_eq]
    exact support_padded h)
  have outside := (tr.outside_pool init (setup_bank bound) off_input ne whole valid).2.2
  rw [eq]
  intro z out
  have orient : c.base z = d.tipRow := by
    have e := valid.bip.flip out.2
    rw [valid.sideG] at e
    change (!d.tipRow) ≠ c.base z at e
    cases hx : c.base z <;> cases hy : d.tipRow <;> simp [hx,hy] at e ⊢
  apply mem_lanes c prev (fun _ _ => rfl) sp.order z _ orient
  apply (mem_retain _ _ _).mpr
  rcases tr.pool_buds z (outside z out.1 out.2.symm) with old|⟨x,hx⟩
  · exact .inl old
  have back : Recorder.names prev = t.dummy := sp.pairs
  rw [←back,Recorder.names,List.mem_toFinset,List.mem_map] at hx
  obtain ⟨e,he,ex⟩ := hx
  exact .inr ⟨e,he,(Prod.mk.inj ex).2⟩

end UMP.HI.Reverse.Heads
