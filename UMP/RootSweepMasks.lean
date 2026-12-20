import UMP.RootSweepFailures

/-!
# Executable persistent mask refresh for the tiled device

The saved suffix includes the first nonzero entry. Refresh starts at
that same entry after a commit and nowhere else. The whole engine,
including the child calls used by compare, agrees on audited runs.
-/

namespace UMP.Root.UnitStep.Stack
open Cursor

variable {R S T M J F : Type} [Field F]
    {d : Device R S T M} {event : M → R → R → T → S → Prop}

structure Masks (d : Device R S T M) (event : M → R → R → T → S → Prop) where
  H : Type
  empty : H
  refresh : M → H → H
  engine : M → H → Engine R S T
  valid : M → H → Prop
  fresh : ∀ m, valid m (refresh m empty)
  next : ∀ m h i j p s, valid m h → event m i j p s →
    let n := d.commit m i j p
    valid n (refresh n h)
  exactEngine : ∀ m h, valid m h → engine m h = d.snap m

namespace Masks

def source (d : Device R S T M) (event : M → R → R → T → S → Prop) : Masks d event where
  H := Unit
  empty := ()
  refresh _ _ := ()
  engine m _ := d.snap m
  valid _ _ := True
  fresh _ := trivial
  next _ _ _ _ _ _ _ _ := trivial
  exactEngine _ _ _ := rfl

section
variable [DecidableEq F] [DecidableEq R] [Fintype R] [DecidableEq J]
    (c : Masks d event) (xs : List R) (ys : List J)

def reseek (m : Panel J R F M) (h : (J → List R) × c.H) :=
  let low := c.refresh m.2 h.2
  let live := (c.engine m.2 low).active
  (cache ys (fun v => (seek (nz (masked live (m.1 v))) (h.1 v)).rest),low)

def validAt (m : Panel J R F M) (h : (J → List R) × c.H) : Prop :=
  c.valid m.2 h.2 ∧ ∀ v,
    let col := masked (d.snap m.2).active (m.1 v)
    Gap xs (h.1 v) col ∧ (h.1 v).head? = xs.find? (nz col)

omit [Fintype R] [DecidableEq R] in
theorem valid_reseek (m : Panel J R F M) (h : (J → List R) × c.H)
    (low : c.valid m.2 (c.refresh m.2 h.2))
    (gap : ∀ v, Gap xs (h.1 v) (masked (d.snap m.2).active (m.1 v))) :
    c.validAt xs m (c.reseek ys m h) := by
  refine ⟨low,fun v => ?_⟩
  simp only [reseek,cache_eq,c.exactEngine _ _ low]
  exact ⟨(gap v).advance,(gap v).hit⟩

def withMask (m : Panel J R F M) (h : (J → List R) × c.H) :
    Engine J (Registry R S) (Path R T) :=
  let q := c.engine m.2 h.2
  { active := cache ys fun v => (h.1 v).head?.isSome
    ask := fun i j => compare q xs (m.1 i) (m.1 j)
    cap := 4*xs.length + Fintype.card R + 1
    toll := q.cap + q.toll
    bank := fun s => q.bank s.2 + numClasses s.1 * q.cap }

def add : Masks (d.rise (J := J) (F := F) xs)
    (fun m i j p s => CursorSafe d xs m i j p ∧
      Trace (xs.filter (d.snap m.2).active) m.1 (event m.2) i j p s) where
  H := (J → List R) × c.H
  empty := (fun _ => xs,c.empty)
  refresh := c.reseek ys
  engine := c.withMask xs ys
  valid := c.validAt xs
  fresh m := c.valid_reseek xs ys m _ (c.fresh m.2) (fun _ => ⟨[],rfl,by simp⟩)
  next m h i j p s good saved :=
    c.valid_reseek xs ys _ h
      (c.next _ _ p.1.1 p.1.2 p.2 s.2 good.1 saved.2.2)
      (fun v => saved.1 v _ (good.2 v).1)
  exactEngine m h good := by
    have head := fun v => (good.2 v).2
    simp only [withMask,Device.rise,Engine.step,c.exactEngine _ _ good.1,cache_eq,head]

end

variable (c : Masks d event) (g : Stage d)

def device (put : g.Store → R → R → T → g.Store) : Device R S T (g.Store × c.H) where
  snap m := c.engine (g.get m.1) m.2
  commit m i j p :=
    let n := put m.1 i j p
    (n,c.refresh (g.get n) m.2)
  init := d.init

def project (z : Run R S T (g.Store × c.H)) : Run R S T M :=
  ⟨g.get z.table.1,z.state,z.pivots,z.visits⟩

variable [DecidableEq R] {qs : List (R × R)} {m : M} {s : Registry R S} {z : Run R S T M}

theorem project_sweep (run : Audit d event qs m s z) (u : g.Store)
    (eq : g.get u = m) (h : c.H) (valid : c.valid m h) :
    let v := c.device g g.put
    c.project g (sweep v qs (u,h) (v.snap (u,h)) s) = z := by
  induction run generalizing u h with
  | done =>
    simp only [project,sweep,eq]
  | @miss i j qs m s z b opened failed _ ih =>
    have old : (c.device g g.put).snap (u,h) = d.snap m :=
      by simp only [device,eq,c.exactEngine _ _ valid]
    have next := ih u eq h valid
    dsimp only at next ⊢
    rw [sweep,old,opened]
    dsimp only
    rw [failed,← old,← next]
    rfl
  | @hit i j p qs m s z b opened passed _ saved _ ih =>
    have old : (c.device g g.put).snap (u,h) = d.snap m :=
      by simp only [device,eq,c.exactEngine _ _ valid]
    have after : g.get (g.put u i j p) = d.commit m i j p := by rw [g.update,eq]
    have next := ih _ after _ (c.next m h i j p _ valid saved)
    dsimp only at next ⊢
    rw [sweep,old,opened]
    dsimp only
    rw [passed,← next]
    dsimp only [device,project]
    rw [after]

end Masks
end UMP.Root.UnitStep.Stack

namespace UMP.Root.UnitStep.Stack.Tower

variable {F : Type} [Field F] [DecidableEq F] {U : Type} (B : ℕ → Type)
    [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

variable (F) in
def cursors : (k : ℕ) → Masks (build F B x y order k).d (Observed F B x y order k)
  | 0 => Masks.source _ _
  | k+1 => (cursors k).add (order k) (order (k+1))

variable {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q)

theorem cursor_run (k : ℕ) (covers : ∀ j, j ≤ k → ∀ u, u ∈ order j)
    (qs : List (B k × B k)) (m : (build F B x y order k).M) :
    let b := build F B x y order k
    let c := cursors F B x y order k
    let g := staged F B x y order k
    let d := c.device g (fastPut seed hq B x y order k)
    c.project g (phase d qs (g.pack m,c.refresh m c.empty)) = phase b.d qs m := by
  intro b c g d
  have run := observed_phase F B x y order k (fun j hj => covers j hj.le) qs m
  unfold d
  rw [fastPut_eq _ _ _ _ _ _ _ covers]
  exact c.project_sweep g run _ (g.unpack m) _ (c.fresh m)

end UMP.Root.UnitStep.Stack.Tower

namespace UMP.HI.Face.Stair.Layout

open Root.UnitStep.Stack Shell.Chain Finset Real

variable {I W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a q h : ℕ} {L start tip : I → ℕ} {m : Menu I n} {g : Fin n → I}
    {x : I → Selection n → W → F} {B : Table I (W → F) F r}
    {A : PairMatrix F r n} {s : Selection n} {δ C : ℝ}
    (seed : Rect.Seed F q h) (hq : 2 ≤ q)

/-- Use the tiled product program and online mask refresh in the same pass. -/
def cursorPass (B : Table I (W → F) F r) (x : I → Selection n → W → F)
    (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (s : Selection n) (Z : Finset (Fin r)) : Logged.Pass n r :=
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let o := bandOrder L m start tip a Z
  let w := Tower.staged F R low high o (a+1)
  let c := Tower.cursors F R low high o (a+1)
  let t := b.load (table B x L m) fun _ => true
  ⟨_,_,_,_,inferInstance,c.device w (Tower.fastPut seed hq R low high o (a+1)),
    centralPairs L m start tip a Z,(w.pack t,c.refresh t c.empty),
    fun ps z => readStack s a b ps (w.get z.1)⟩

private theorem decoded_cursor {R S T M : Type} [DecidableEq R] {d : Device R S T M}
    {event : M → R → R → T → S → Prop} (w : Stage d) (c : Masks d event)
    (engine : Device R S T (w.Store × c.H))
    (qs : List (R × R)) (m : M) (read : List (Path R T) → M → Selection n × Finset (Fin r))
    (eq : c.project w (phase engine qs (w.pack m,c.refresh m c.empty)) = phase d qs m) :
    (Logged.Pass.mk R S T (w.Store × c.H) inferInstance engine qs (w.pack m,c.refresh m c.empty)
      (fun ps z => read ps (w.get z.1))).run =
    (Logged.Pass.mk R S T M inferInstance d qs m read).run := by
  let finish (z : Run R S T M) : Logged.Outcome n r :=
    let u := read z.pivots z.table
    ⟨u.1,u.2,z.pivots.length,z.visits⟩
  exact congrArg finish eq

theorem cursorPass_run (B : Table I (W → F) F r) (x : I → Selection n → W → F)
    (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (s : Selection n) (Z : Finset (Fin r)) :
    (cursorPass seed hq B x L m start tip a s Z).run =
      (bandPass B x L m start tip a s Z).run := by
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let o := bandOrder L m start tip a Z
  let w := Tower.staged F R low high o (a+1)
  let c := Tower.cursors F R low high o (a+1)
  let e := c.device w (Tower.fastPut seed hq R low high o (a+1))
  exact decoded_cursor w c e (centralPairs L m start tip a Z)
    (b.load (table B x L m) fun _ => true) (readStack s a b)
    (Tower.cursor_run R low high o seed hq (a+1) (fun j _ => (bandOrder_spec _ _ _ _ _ _ j).2)
      _ _)

theorem cursorPass_charge (rate : Rate seed hq C δ) (pos : 0 < C)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (ha : Admissible A)
    (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (skew : ∀ u v, B u v = -B v u) (Z : Finset (Fin r)) :
    let R := Band L m start tip a Z
    let D := table B x L m
    let z := (cursorPass seed hq B x L m start tip a s Z).run
    Tower.fits R (a+1) z.gains ∧
      (readCharge seed hq start tip a Z D : ℝ) ≤ 3625*(2*n)*r*√(1+(z.gains:ℝ)) ∧
      (tensorCharge seed hq start tip a Z D : ℝ) ≤
        540*C*(4*(r:ℝ))^δ*(2*n)*r*√(1+(z.gains:ℝ)) := by
  rw [cursorPass_run,← tiledPass_run seed hq]
  exact tiledPass_charge seed hq rate pos cap ha ind P Q grade skew Z

end UMP.HI.Face.Stair.Layout
