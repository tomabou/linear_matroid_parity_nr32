import UMP.UnitArrivals

/-!
# Projected HI paths

A stored label owns the head of the path, a list of the original
endpoints, and its cached level. The zero-mass splices need no changes
to old records. In a turn the mass of the prefix up to the waiting
vertex is obtained by one parent lookup.
-/

namespace UMP.UnitSearch
open HI HI.Config

structure Trail (V : Type) where
  root : Option V
  line : List V
  level : ℕ

variable {V F : Type} {c : Config V} {s w : State V F} {u v x y z : V}
    {p q a b : List V} {d : Step2 V} {f : Fork V} {j : ℕ}

def trail (c : Config V) (p : List V) : Trail V :=
  ⟨p.head?,p.filter c.real,Path.level c.real p⟩

def root (x : V) : Trail V := ⟨some x,[],0⟩

def Trail.extend (t : Trail V) (x y : V) : Trail V :=
  ⟨t.root,t.line ++ [x,y],t.level+1⟩

def Trail.back (other arm : Trail V) (real : V → Bool) (z : V) (j : ℕ) : Trail V :=
  let skip := 2*j + (if real z then 1 else 0)
  let tail := (arm.line.drop skip).reverse
  let l := other.line ++ tail ++ (if real z then [z] else [])
  ⟨other.root,l,l.length/2⟩

theorem trail_eq (h : p.head? = q.head?) (e : p.filter c.real = q.filter c.real) :
    trail c p = trail c q := by
  simp only [trail,Path.level,Path.mass,h,e]

theorem head_append (h : p ≠ []) (l : List V) : (p ++ l).head? = p.head? := by
  cases p <;> simp_all

theorem trail_skip (h : p ≠ []) (a : c.real x = false) (b : c.real y = false) :
    trail c (p ++ [x,y]) = trail c p := by
  exact trail_eq (head_append h _) (by simp [a,b])

theorem trail_extend (h : p ≠ []) (a : c.real x = true) (b : c.real y = true)
    (m : Path.At c.real p j) :
    (trail c p).extend x y = trail c (p ++ [x,y]) := by
  simp [trail,Trail.extend,head_append h,m.level,(m.lower a b).level,a,b]

theorem Walks.nonempty (h : Config.Walks s) (l : s.labeled x = true) : s.path x ≠ [] := by
  obtain ⟨a,e⟩ := h.ends _ l
  simp [e]

variable [DecidableEq V]

theorem trail_back (hp : p ≠ []) (mass : Path.At c.real a j) (hz : z ∉ a) :
    (trail c p).back (trail c (a ++ z :: b)) c.real z j =
      trail c (Path.upper p (a ++ z :: b) z) := by
  have e : ((a ++ z :: b).filter c.real).drop (2*j + if c.real z then 1 else 0) =
      b.filter c.real := by
    change (a.filter c.real).length = 2*j at mass
    rw [List.filter_append,← mass]
    cases hz : c.real z <;> simp [hz,← List.drop_drop]
  rw [Path.upper_eq hz]
  unfold Trail.back
  dsimp only [trail]
  rw [e]
  have hd : (Path.turn p b z).head? = p.head? := by
    rw [Path.turn,List.append_assoc,head_append hp]
  have eq : (Path.turn p b z).filter c.real =
      p.filter c.real ++ (b.filter c.real).reverse ++ (if c.real z then [z] else []) := by
    simp [Path.turn,List.filter_reverse,List.filter_cons]
  simp only [hd,Path.level,Path.mass,eq]

variable [Field F]

theorem trail_stable (h : c.Splice s d) (walk : Config.Walks s)
    (l : s.labeled x = true) : trail c ((s.pivot d).path x) = trail c (s.path x) := by
  simp only [State.pivot,State.liftPath,ite_eq_right (h.fresh _ l).2]
  split
  · next hit =>
    have ne := Walks.nonempty walk h.anchor
    have eq := h.meet _ l hit
    apply trail_eq
    · have hd := congrArg List.head? eq
      rw [head_append ne] at hd
      rw [Path.splice,List.append_assoc,head_append ne,hd]
    · have e := congrArg (List.filter c.real) eq
      simpa [Path.splice,h.bud,h.tip] using e.symm
  · rfl

/-- The only observations of the intermediate paths needed for a
turn. Splits and reference paths occur exclusively in the proof. -/
structure Bends (c : Config V) (s w : State V F) (x y : V) (f : Fork V) : Prop where
  old : ∀ z, s.labeled z = true → trail c (w.path z) = trail c (s.path z)
  part : ∀ z, arrivals s f z →
    Config.split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z))

variable [Fintype V] [DecidableEq F]
omit [Fintype V] [DecidableEq F] in
theorem Bends.same (r : c.Route s x y f) : Bends c s s x y f :=
  ⟨fun _ _ => rfl,fun _ h => r.before h⟩

theorem Bends.pivot (ok : c.ChartSource s) (bank : c.Bank) (r : c.Route s x y f)
    (m : c.NewArm s f u) (lx : s.labeled x = true) (ly : s.labeled y = true) :
    Bends c s (s.pivot (c.step s f u)) x y f := by
  refine ⟨fun _ h => trail_stable m.splice ok.2.2.1.walks h,?_⟩
  intro z hz
  exact r.after m.splice m.same rfl hz
    ((bank.beforeChart.space _ ok).old (.inr (r.known _ (f.contains _ hz.1))))
    (by unfold chosen; split <;> assumption)

def turn (g : Guide V) (real : V → Bool) (hi : V → Bool) (l r : Trail V) (z : V) :=
  let j := g.level (g.parent z)
  if hi z then r.back l real z j else l.back r real z j

variable {g : Guide V}

theorem Bends.turn (h : Bends c s w x y f) (core : c.Core s) (walk : Config.Walks s)
    (r : c.Route s x y f) (rd : Reading g c s) (lx : s.labeled x = true)
    (ly : s.labeled y = true) (az : arrivals s f z) :
    turn g c.real (mark (waiting s f.high)) (trail c (s.path x)) (trail c (s.path y)) z =
      trail c (w.armsPath f x y z) := by
  have level : g.level (s.parent z) = c.height s (s.parent z) := rd.height _ (core.ord.pred _ (r.known _ (f.contains _ az.1)))
  have ne (v) (l : s.labeled v = true) : w.path v ≠ [] := by
    intro e
    have root := congrArg Trail.root (h.old _ l)
    change (w.path v).head? = (s.path v).head? at root
    rw [e,List.head?_nil] at root
    exact Walks.nonempty walk l (List.head?_eq_none_iff.mp root.symm)
  obtain ⟨a,b,eq,fresh,mass⟩ := h.part z az
  simp only [UnitSearch.turn,mark_eq,mem_waiting,az.2,and_true,decide_eq_true_eq,
    rd.parent z (.inr az.2),level,← h.old _ lx,← h.old _ ly,State.armsPath]
  by_cases high : z ∈ f.high
  · simp only [chosen,high,ite_true] at eq ⊢
    rw [eq]
    exact trail_back (ne _ ly) mass fresh
  · simp only [chosen,ite_eq_right high] at eq ⊢
    rw [eq]
    exact trail_back (ne _ lx) mass fresh

end UMP.UnitSearch
