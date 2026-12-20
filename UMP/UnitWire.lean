import UMP.UnitMachine

/-!
# Coupling the numerical write stream to the column updates

Only the proof uses the extended reference state and the suffix
condition on the journal. The executed log contains the erased
instructions. An actual invocation of the scalar numerical kernel
has enough credit from the orientation of the new pivot.
-/

namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter

abbrev Ref (V F : Type) := Online.Input V F

variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]

/-- All fields of this structure are proof indices. The only data
passed to the search are `layout`, the initial table and the limit. -/
structure Scope (V F : Type) where
  c : Config V
  L : List V
  M : V → V → F
  n : ℕ
  r : ℕ
  a : ℕ
  basis : ℕ
  E : List (Step2 V × V)
  sizes : ℕ → ℕ

namespace Scope
variable (D : Scope V F)

def layout : Input V :=
  ⟨D.c,D.L,Fintype.card V,D.basis,D.c.input.toArray⟩

def P := D.c.Context (D.c.History D.M)

def before (z : Ref V F) := Online.PrefixOfLog D.E z ∧ z.1.1.vl.size ≤ D.sizes

def funds (m : Memory V F) (z : Ref V F) :=
  credit m.desk z.1.1 D.r D.a + 10000*(z.1.2.length + Online.budget D.n D.r z.1.2)

structure Match (k : ℕ) (m : Memory V F) (z : Ref V F) : Prop where
  fit : Fits m.desk D.c z.1.1
  book : Diary D.L m.book z.1.1 k
  quiet : z.1.1.Quiet
  actual : m.table = z.1.1.A
  replay : replaySteps D.M z.1.2 = z.1.1.A
  lanes : m.lanes = Heads.lanes D.c z.1.2
  log : m.log = z.2.map thin
  ids : z.2.map Prod.fst = z.1.2

def rules : Rules (Memory V F) (Ref V F) V :=
  ⟨D.before,fun m z k x y => D.Match k m z ∧ D.P z.1.1 ∧ z.1.1.labeled x = true ∧
    z.1.1.labeled y = true,D.funds⟩

def At (k : ℕ) (I : State V F → Prop) (m : Memory V F) (z : Ref V F) :=
  D.Match k m z ∧ I z.1.1

structure Valid : Prop where
  all : All D.L
  seed : D.c.Seed D.M
  bank : D.c.Bank
  cap : Fintype.card V ≤ 2^D.a
  inv : D.c.Invariant D.P
  init : D.P (D.c.start D.M)
  sorted : D.c.Sorted D.basis
  ne : ∀ y ∈ D.c.input, D.c.mate y ≠ y
  fits : Online.FitsLog D.c D.M D.n D.r D.E

def window : Model.Span (hooks (F := F) D.c).attach :=
  (hooks D.c).window ((Recorder.actions D.c).window D.c.span)

variable {D} {z z' : Ref V F} {m : Memory V F} {k : ℕ} {t : State V F}

theorem Valid.start (h : D.Valid) :
    D.Match 0 (Memory.start D.c D.M) ((D.c.start D.M,[]),[]) :=
  ⟨.start _ h.seed.nd h.seed.singleton,.start _ _ _,quiet_start _ _,rfl,rfl,rfl,rfl,rfl⟩

theorem chart (ctx : D.P t) : D.c.ChartSource t :=
  ⟨⟨ctx.1.1,ctx.1.2.1,ctx.1.2.2.1⟩,ctx.2⟩

def add (z : Ref V F) (t : State V F) (op : Option (Step2 V × V)) : Ref V F :=
  match op with
  | none => ((t,z.1.2),z.2)
  | some (d,b) => ((t,d::z.1.2),(d,b)::z.2)

def matrix (A : V → V → F) (op : Option (Step2 V × V)) :=
  match op with
  | none => A
  | some (d,_) => d.after A

omit [DecidableEq V] [Fintype V] [Field F] [DecidableEq F] in
theorem prior (op : Option (Step2 V × V)) (mono : z.1.1.vl.size ≤ t.vl.size)
    (after : D.before (add z t op)) : D.before z := by
  refine ⟨?_,?_⟩
  · obtain ⟨l,e⟩ := after.1
    cases op with
    | none => exact ⟨l,e⟩
    | some db => exact ⟨l++[db],by rw [e,List.append_assoc]; cases db; rfl⟩
  · cases op with
    | none => exact mono.trans after.2
    | some db => cases db; exact mono.trans after.2

theorem Match.apply (a : D.Match k m z) (h : D.Valid) (w : Act V)
    (num : t.A = matrix z.1.1.A w.pivot) (quiet : t.Quiet)
    (proper : Correct m.desk D.c z.1.1 t k D.r D.a w)
    (after : D.before (add z t w.pivot)) :
    ∃ m', applyAct m w = (.done m',(applyAct m w).2) ∧
      D.Match k m' (add z t w.pivot) ∧
      (applyAct m w).2 + D.funds m z ≤ D.funds m' (add z t w.pivot) + 400 := by
  have book := a.book.next proper.change
  have paid := proper.pay
  cases e : w.pivot with
  | none =>
    rw [e] at num
    change t.A = z.1.1.A at num
    rw [applyAct,e]
    refine ⟨_,rfl,⟨proper.fit,book,quiet,a.actual.trans num.symm,
      a.replay.trans num.symm,a.lanes,a.log,a.ids⟩,?_⟩
    dsimp only [funds,add]
    omega
  | some db =>
    obtain ⟨d,b⟩ := db
    rw [e] at num after
    change t.A = d.after z.1.1.A at num
    obtain ⟨l,prev⟩ := after.1
    obtain ⟨valid,two,length,cover⟩ := h.fits l d b z.2 prev
    rw [a.ids,a.replay,← a.actual] at valid two
    rw [a.ids,← a.lanes] at length
    rw [a.ids,a.replay,← a.actual,← a.lanes] at cover
    let lane := if d.tipRow then m.lanes.1 else m.lanes.2
    let out := Cells.applyForward m.table d b lane
    obtain ⟨project,works⟩ := m.grid.forward_eq d b lane
    obtain ⟨eq,fee⟩ := Cells.applyForward_spec m.table d b lane
    have correct : out.1 = t.A := by
      rw [num,← a.actual]
      refine eq.trans (two.commit valid ?_)
      intro x hx
      exact List.mem_filter.mpr ⟨cover x hx,by simp [hx.1,edge_iff,hx.2]⟩
    have small : (d.liveEdits m.table b lane).length ≤ 3*(lane.length+1) := by
      rw [Step2.liveEdits,Step2.edits_length]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (List.length_filter_le _ _))
    have step : replaySteps D.M (d::z.1.2) = t.A := by
      change d.after (replaySteps D.M z.1.2) = _
      rw [a.replay,num]
    rw [applyAct,e]
    refine ⟨_,rfl,⟨proper.fit,book,quiet,project.trans correct,step,?_,?_,?_⟩,?_⟩
    · change Lanes.add m.lanes d = _
      rw [a.lanes]; rfl
    · change thin (d,b) :: m.log = _
      rw [a.log]; rfl
    · change ((d,b) :: z.2).map Prod.fst = d :: z.1.2
      rw [List.map_cons,a.ids]
    · dsimp only [funds,add]
      rw [Online.budget_cons,List.length_cons]
      change lane.length ≤ _ at length
      unfold lane at fee small length works
      rw [works]
      unfold Memory.table at fee small
      omega

end Scope
end UMP.UnitSearch
