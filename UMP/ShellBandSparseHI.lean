import UMP.ShellBandSparse
import UMP.HIWallHeight
import UMP.HIWallCounts

/-!
# Private entrance bound for the actual frozen walls

The gap of two and the ceiling on a child exit are derived from the
logged hit and a nonzero local coordinate. The child induction hypothesis
is required only for the particular representatives fed to the parent.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse Shell Shell.Chain
open scoped symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s R : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {H C : Finset (Node n r N)} {e : Node n r N × Node n r N}

/-- A local candidate with a nonzero coordinate has room for the
reflected private entrance. We count only real support inside C. -/
theorem child_exit_room (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (mc : C ∈ cuts s Z t j)
    (parent : ((setup s Z N).frozen t j).positivePart.Parent C H)
    (me : e ∈ keptPairs s Z t j) (l : e.1 ∈ C) (r : e.2 ∉ C)
    (nz : wallColumn s Z t j (ds.map Step2.pivot) C R ≠ 0) :
    let D := ((setup s Z N).frozen t j).positivePart
    (D.level e.1).toNat + (localSupport R C).card + (D.level e.1).toNat + 2 ≤
      (D.nodeTime H).toNat := by
  intro D
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨w,hitw⟩ : ∃ w, wallColumn s Z t j (ds.map Step2.pivot) C R w ≠ 0 := by
    by_contra! all
    exact nz (funext all)
  obtain ⟨z,inside,_,pass,_⟩ := Named.read_support _ _ _ _ _ _ hitw
  have mz : z ∈ C := (mem_inter.mp (mem_filter.mp inside).1).2
  have ok := (pass _ (local_gate_self c.src mc (s ∆ R)) mz).2
  have eq := c.eligible_level mc me l r ok
  obtain ⟨nn,_,_,ceil⟩ := local_height_range h good bound hit mc me l r mz
  have pos : 0 < D.weight C := (mem_filter.mp mc).2
  have gap : D.nodeTime C = D.nodeTime H - 2 * D.weight C := parent.time mc
  dsimp only [D] at *
  omega

/-- At a direct or suppressed exit, one coordinate suffices. Otherwise
there is a specific child support. The one-way support implication
allows both multiplication by a unit and deletion of coordinates by
ancestor masks. -/
def ChildRecord (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Frozen.Pivot (Node n r N)))
    (H : Finset (Node n r N)) (start step : ℕ) (v : Node n r N ⊕ Node n r N → F) : Prop :=
  let D := ((setup s Z N).frozen t j).positivePart
  Band.Axis v ∨ ∃ C ∈ cuts s Z t j, D.Parent C H ∧
    ∃ e ∈ keptPairs s Z t j, e.1 ∈ C ∧ e.2 ∉ C ∧ start = (D.level e.1).toNat ∧
    ∃ R, (localSupport R C).card = step + 1 ∧
      Band.Two (wallColumn s Z t j ps C R) ∧
      ∀ z, v z ≠ 0 → wallColumn s Z t j ps C R z ≠ 0

omit [DecidableEq F] in
theorem ChildRecord.two {a b v} (rec : ChildRecord s Z t j (ds.map Step2.pivot) H a b v) :
    Band.Two v := by
  rcases rec with axis|⟨_,_,_,_,_,_,_,_,_,_,⟨i,k,h⟩,keep⟩
  · exact axis.two
  · exact ⟨i,k,fun z m => h z (keep z m)⟩

theorem ChildRecord.room (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    {a b v} (rec : ChildRecord s Z t j (ds.map Step2.pivot) H a b v)
    (wide : ¬Band.Axis v) :
    a + b + 1 + a + 2 ≤ (((setup s Z N).frozen t j).positivePart.nodeTime H).toNat := by
  rcases rec with axis|⟨C,mc,parent,e,me,l,r,eq,R,size,_,keep⟩
  · exact (wide axis).elim
  have nz : wallColumn s Z t j (ds.map Step2.pivot) C R ≠ 0 := by
    intro zero
    apply wide
    refine ⟨Sum.inl e.1,fun z m => (keep _ m (congrFun zero _)).elim⟩
  have gap := child_exit_room h good bound hit mc parent me l r nz
  dsimp only at gap
  omega

theorem logged_nodeTime (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) :
    ((setup s Z N).frozen t j).positivePart.nodeTime H = 2*(t.tick H : ℤ)+1 := by
  have normal := (scheduleLog_hit hit).1
  rw [schedule_normal h good] at normal
  have hs := (Coord.independent h s).mpr h.independent
  have clk := (hit_frozen_input hs bound normal).1
  rw [Coord.active h] at clk
  exact (Frozen.Chart.positivePart_nodeTime clk.nonnegative _).trans
    (clk.node _ (mem_filter.mp mh).1)

variable {P K X : Type} [Fintype P] [DecidableEq P] [DecidableEq K]
    {owner : P → K} {step : P → ℕ} {start : K → ℕ} {outside : Bool → ℕ}
    {B : Matrix (K ⊕ P ⊕ Bool) (K ⊕ P ⊕ Bool) F}
    {bud : K → Node n r N ⊕ Node n r N → F} {exit : P → Node n r N ⊕ Node n r N → F}

/-- At an actual wall neither the parent range nor the room for a
private entrance is an extra hypothesis. A nonzero expanded test is
still needed. A visible physical coordinate at grade f fixes its stage. -/
theorem logged_ray_two (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (me : e ∈ keptPairs s Z t j)
    (l : e.1 ∈ H) (out : e.2 ∉ H)
    {f : ℕ} {z : Node n r N} (mz : z ∈ H)
    (atF : (((setup s Z N).frozen t j).positivePart.level z).toNat = f)
    (high : t.tick H < f)
    (first : ∀ i, Band.Axis (bud i))
    (supplied : ∀ q, ChildRecord s Z t j (ds.map Step2.pivot) H
      (start (owner q)) (step q) (exit q))
    (lengths : ∀ q, start (owner q) + step q ≤ 2*t.tick H+1)
    (tight : Complementary (2*t.tick H+1)
      (staticAge owner step start outside (2*t.tick H+1)) B)
    (ps : outside false = (((setup s Z N).frozen t j).positivePart.level e.1).toNat)
    (qs : outside true = 2*t.tick H+1-f)
    (nz : (expanded owner step B).det ≠ 0)
    (a : P ⊕ P → X → F) (pick : TreeBasis.Pick (P ⊕ P) X)
    (src : Band.grade owner step start (2*t.tick H+1) pick.src = f)
    (dst : Band.grade owner step start (2*t.tick H+1) pick.dst = f) :
    Band.Two (TreeBasis.ray a (Band.visible owner step bud exit) pick) := by
  have time := logged_nodeTime h good bound hit mh
  obtain ⟨nn,tip,low,ceil⟩ := local_height_range h good bound hit mh me l out mz
  refine Band.ray_two lengths tight ps qs (by omega) (by omega) nz high first
    ?_ (fun q => (supplied q).two) a pick src dst
  intro q wide ef
  have room := ChildRecord.room h good bound hit (supplied q) wide
  simp only [Band.grade] at ef
  omega

end UMP.HI.PhaseLink.Reduced
