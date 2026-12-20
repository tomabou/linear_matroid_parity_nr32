import UMP.WallSkipVolume
import UMP.HIWallDense

/-! # The trimmed cache inside the monitored short-phase execution

The calculation below uses compact rows in the actual sweep. An
auxiliary execution with padding is used only for transferring proofs.
Both computations visit the same phases and return the same dictionaries.
-/

namespace UMP.HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ} {rule : Rule F n r}

def Required (A : PairMatrix F r n) (rule : Rule F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Name n r) F} {ds : List (Step2 (Name n r))} {x y : Name n r},
    2 ≤ a → a < longLayer r →
    ∀ h : Completed A s Z, Stored.unpack T = fundamental h → Ready A a s →
      (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y →
      Static.WithinLimit s Z t a (ds.map Step2.pivot) (rule s Z a t (ds.map Step2.pivot))

def guard (rule : Rule F n r) : Rule F n r := fun s Z j t ps =>
  Static.clamped s Z t j (rule s Z j t ps)

theorem Required.onWalls (req : Required A rule) : OnWalls A (guard rule) := by
  intro s Z T a t ds x y lo hi h good rd hit
  have bound := Nat.le_add_right (2*n) r
  exact (req lo hi h good rd hit).correct (scheduleLog_contacts h good bound hit) good bound hit

variable (seed : Rect.Seed F u v) (hu : 2 ≤ u)

/-- The actual row sizes, without padded lengths. -/
def observe (rule : Rule F n r) (T : Stored.Packed F s Z) (a : ℕ) :
    End F n r × Charge :=
  let z := scheduleLog T (2*n+r) (a+1)
  match z.1 with
  | .done (_,ds) => (⟨⟨s,Z,0,0⟩,T,z.2,ds.length⟩,⟨a,0,0,0,0,0⟩)
  | .hit (t,ds) j _ _ =>
    let ps := ds.map Step2.pivot
    let out := Static.compactOutput s Z t j (rule s Z j t ps)
    let p := (out.1.tiled seed hu ps).run
    let prices := out.1.charges seed hu ps
    let a := Stored.tiledExchange seed hu p.last p.active T
    (⟨p,a.1,z.2,ds.length⟩,
      ⟨j,out.2,prices.1,prices.2,p.gains,a.2.1+a.2.2⟩)

def Smaller (p q : Charge) : Prop :=
  p.slots ≤ q.slots ∧ p = {q with slots := p.slots}

theorem observe_eq :
    let z := observe seed hu rule T a
    let y := Logged.observe seed hu (guard rule) T a
    z.1 = y.1 ∧ Smaller z.2 y.2 := by
  simp only [observe,Logged.observe]
  cases (scheduleLog T (2*n+r) (a+1)).1 with
  | done z => exact ⟨rfl,le_rfl,rfl⟩
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    obtain ⟨eq,le⟩ := Static.compactOutput_eq (s := s) (Z := Z) (t := t) (j := j)
      (rule s Z j t (ds.map Step2.pivot))
    simp only [eq,guard]
    rw [eq]
    exact ⟨rfl,le,rfl⟩

def slotBound (n r a : ℕ) := min (n*a) (r*a + 2 * (2*n + r + 2*(2*n+r+1)))

theorem observe_count (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) : (observe seed hu rule T a).2.slots ≤ slotBound n r a := by
  simp only [observe]
  cases hit : (scheduleLog T (2*n+r) (a+1)).1 with
  | done z => exact Nat.zero_le _
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    have bound := Nat.le_add_right (2*n) r
    obtain ⟨eq,_,_,_⟩ := scheduleLog_open h good rd bound hit
    subst j
    exact Static.compactOutput_bound h good bound hit _

def monitored (rule : Rule F n r) :
    ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
      Summary F n r × List Charge
  | 0,_,s,Z,T => (⟨Carry.drive (r/2+1) s Z T,0,0,0,0⟩,[])
  | f+1,a,_,_,T =>
    let first := observe seed hu rule T a
    let rest := monitored rule f (a+1) first.1.data
    (rest.1.add first.1,first.2 :: rest.2)

theorem monitored_eq :
    let z := monitored seed hu rule f a T
    let y := Logged.monitored seed hu (guard rule) f a T
    z.1 = y.1 ∧ List.Forall₂ Smaller z.2 y.2 := by
  induction f generalizing a s Z with
  | zero => exact ⟨rfl,.nil⟩
  | succ f ih =>
    have e := observe_eq (rule := rule) (T := T) (a := a) seed hu
    dsimp only at e ⊢
    rw [monitored,Logged.monitored]
    dsimp only
    rw [e.1]
    exact ⟨congrArg (fun z : Summary F n r => z.add _) ih.1, .cons e.2 ih.2⟩


section
variable {ps qs : List Charge}

private theorem transfer (rel : List.Forall₂ Smaller ps qs) :
    ps.map Charge.layer = qs.map Charge.layer ∧
    (ps.map Charge.amount).sum ≤ (qs.map Charge.amount).sum ∧
    ps.map Charge.repair = qs.map Charge.repair ∧
    ∀ p ∈ ps, ∃ q ∈ qs, Smaller p q := by
  induction rel with
  | nil => simp
  | @cons p q l m e _ ih =>
    obtain ⟨layers,paid,restore,both⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · simp only [List.map_cons,layers]
      rw [e.2]
    · simp only [List.map_cons,List.sum_cons]
      refine Nat.add_le_add ?_ paid
      have le := e.1
      rw [e.2]
      exact Nat.add_le_add_right (Nat.add_le_add_right le _) _
    · simp only [List.map_cons,restore]
      rw [e.2]
    · intro p' m'
      rcases List.mem_cons.mp m' with rfl|mem
      · exact ⟨_,List.mem_cons_self,e⟩
      obtain ⟨q,mq,w⟩ := both _ mem
      exact ⟨_,List.mem_cons_of_mem _ mq,w⟩

omit [DecidableEq F] in
private theorem smaller_measured {z : Combined F r n} (rel : List.Forall₂ Smaller ps qs)
    (ok : Measured A B δ (z,qs)) : Measured A B δ (z,ps) := by
  obtain ⟨layers,cost,repair,both⟩ := transfer rel
  obtain ⟨l,run,account,tests,aligned⟩ := ok.one_route
  refine ⟨ok.optimal,ok.valid,⟨l,run,account,tests,layers.trans aligned.layers,?_,?_⟩,
    le_trans (Nat.cast_le.mpr cost) ok.sweep,?_,ok.three⟩
  · intro p mp
    obtain ⟨q,mq,e⟩ := both p mp
    obtain ⟨s,k,b⟩ := aligned.bills q mq
    rw [e.2]
    exact ⟨s,e.1.trans k,b⟩
  · intro p mp
    obtain ⟨q,mq,e⟩ := both p mp
    rw [e.2]
    exact aligned.same q mq
  · dsimp only
    rw [repair]
    exact ok.repair
end


/-- Each hit uses the shorter rows. The second inequality controls
their total without multiplying the wall-count term by the deadline. -/
theorem monitored_count (req : Required A rule) (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (size : a + f = longLayer r) :
    let z := monitored seed hu rule f a T
    (∀ p ∈ z.2, p.slots ≤ slotBound n r p.layer) ∧
    (z.2.map Charge.slots).sum ≤ f * slotBound n r (longLayer r) := by
  induction f generalizing a s Z with
  | zero => simp [monitored]
  | succ f ih =>
    have hi : a < longLayer r := by omega
    have one := compressedPhase_spec (OnWalls.provides seed hu req.onWalls ad) h good rd lo hi
    rw [← Logged.observe_fst,← (observe_eq seed hu (rule := rule)).1] at one
    obtain ⟨_,_,closed,g,update⟩ := one
    obtain ⟨_,_,_,_,_,_,seg,_⟩ := closed
    obtain ⟨next,total⟩ := ih g update seg.ready (by omega) (by omega)
    have first := observe_count (rule := rule) seed hu h good rd
    have layer : (observe seed hu rule T a).2.layer = a := by
      simp only [observe]
      cases hit : (scheduleLog T (2*n+r) (a+1)).1 with
      | done z => rfl
      | hit z j x y =>
        obtain ⟨t,ds⟩ := z
        exact (scheduleLog_open h good rd (Nat.le_add_right _ _) hit).1
    simp only [monitored,List.map_cons,List.sum_cons]
    constructor
    · intro p mp
      rcases List.mem_cons.mp mp with rfl|mem
      · exact layer.symm ▸ first
      exact next p mem
    · rw [Nat.succ_mul,add_comm _ (slotBound _ _ _)]
      apply Nat.add_le_add (first.trans _) total
      exact min_le_min (Nat.mul_le_mul_left _ hi.le)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)

open Virtual
variable {b q k : ℕ} (p : Virtual.Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

def priced (rule : Rule F n r) (A : PairMatrix F r n) : Combined F r n × List Charge :=
  let first := UnitBatch.Dense.finish p R hq A
  let three := Three.Batch.Dense.finish (Stored.unpack first.table)
  let z := monitored seed hu rule (longLayer r - 2) 2 three.table
  (⟨first,three,z.1⟩,z.2)


theorem priced_eq :
    let z := priced seed hu p R hq rule A
    let y := Logged.priced p R hq seed hu (guard rule) A
    z.1 = y.1 ∧ List.Forall₂ Smaller z.2 y.2 := by
  let first := UnitBatch.Dense.finish p R hq A
  let three := Three.Batch.Dense.finish (Stored.unpack first.table)
  obtain ⟨e,w⟩ := monitored_eq (rule := rule) (f := longLayer r-2)
    (a := 2) (T := three.table) seed hu
  exact ⟨congrArg (fun m => (⟨first,three,m⟩ : Combined F r n)) e,w⟩

theorem priced_spec [Fintype F] (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (req : Required A rule) (hb : 0 < b) :
    Measured A B δ (priced seed hu p R hq rule A) ∧
    (∀ x ∈ (priced seed hu p R hq rule A).2, x.slots ≤ slotBound n r x.layer) ∧
    ((priced seed hu p R hq rule A).2.map Charge.slots).sum ≤
      (longLayer r - 2) * slotBound n r (longLayer r) := by
  constructor
  · obtain ⟨eq,w⟩ := priced_eq (rule := rule) (A := A) seed hu p R hq
    have ok := Logged.priced_spec p R hq seed hu rate pos ad req.onWalls hb
    exact smaller_measured w (z := (priced seed hu p R hq rule A).1)
      (by rw [eq]; exact ok)
  · simp only [priced]
    have h := Three.Batch.openBoth_spec p R hq A hb
    let first := UnitBatch.Dense.finish p R hq A
    let three := Three.Batch.Dense.finish (Stored.unpack first.table)
    have agree : three = Three.Batch.openBoth p R hq A := by
      unfold three first
      rw [UnitBatch.Dense.finish_eq]
      simp only [Three.Batch.Dense.finish_eq]
      rfl
    dsimp only at h
    rw [← agree] at h
    obtain ⟨_,rd,⟨hh,good⟩,_⟩ := h
    exact (monitored_count (f := longLayer r-2) seed hu req ad hh good rd le_rfl
      (by unfold longLayer; omega))

end UMP.HI.Face.Stair.Logged.Compact
