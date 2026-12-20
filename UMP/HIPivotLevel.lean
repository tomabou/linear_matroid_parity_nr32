import UMP.HIPivotLaw

/-!
# Search-path lengths and the two labeling rules

An original endpoint has mass one. Roots and dummy vertices have
mass zero. This makes a count of *pairs* insensitive to adding a
dummy, reversal of a suffix, or movement of a label inside its path.
The identities below establish HI Lemma 4.16 by evaluating the paths
of Step 4, in either orientation.
-/

namespace UMP.HI.Path

variable {V : Type} {real : V → Bool} {p q a b : List V} {x y : V} {k h l r : ℕ}

def mass (real : V → Bool) (p : List V) := (p.filter real).length

def level (real : V → Bool) (p : List V) := mass real p / 2

/-- The factor two records that no real line is left half counted. -/
def At (real : V → Bool) (p : List V) (k : ℕ) := mass real p = 2*k

theorem At.level (h : At real p k) : Path.level real p = k := by
  unfold Path.level
  rw [h]
  omega

/-- A line-by-line construction witnesses the interpretation of mass.
The real/dummy flag agrees on the two members of a line. -/
inductive Lines (real : V → Bool) (mate : V → V) : List V → ℕ → Prop
  | root (z : V) (hz : real z = false) : Lines real mate [z] 0
  | pair {p : List V} {k : ℕ} (prior : Lines real mate p k) (x : V)
      (same : real (mate x) = real x) :
      Lines real mate (p ++ [x,mate x]) (if real x then k+1 else k)

theorem Lines.at_level {mate : V → V} (h : Lines real mate p k) : At real p k := by
  induction h with
  | root z hz => simp [At,mass,hz]
  | pair prior x same ih =>
    cases hx : real x <;> simp [At,mass,same,hx] at ih ⊢ <;> omega

@[simp] theorem mass_append : mass real (p ++ q) = mass real p + mass real q := by
  simp [mass]

@[simp] theorem mass_reverse : mass real p.reverse = mass real p := by
  simp [mass]

theorem mass_cons : mass real (x :: p) = mass real [x] + mass real p := by
  exact mass_append (p := [x])

/-- Step 3 is an actual insertion at the split, with no effect on level. -/
def splice (a : List V) (b t : V) (q : List V) := a ++ [b,t] ++ q

theorem At.splice (h : At real (a ++ p) k) (x0 : real x = false) (y0 : real y = false) :
    At real (Path.splice a x y p) k := by
  have z : mass real [x,y] = 0 := by simp [mass,x0,y0]
  simpa only [Path.splice,At,mass_append,z,Nat.add_zero] using h

theorem At.tip (h : At real p k) (x0 : real x = false) (y0 : real y = false) :
    At real (p ++ [x,y]) k := by
  have z : mass real [x,y] = 0 := by simp [mass,x0,y0]
  simpa [At,z] using h

theorem At.lower (h : At real p k) (x1 : real x = true) (y1 : real y = true) :
    At real (p ++ [x,y]) (k+1) := by
  have two : mass real [x,y] = 2 := by simp [mass,x1,y1]
  rw [At,mass_append,two,h]
  omega

/-- Both lower endpoints, when the immediate blossom also labels
the retiring upper endpoint, have the same numerical level. -/
theorem At.immediate {bud tip : V} (h : At real p k)
    (b0 : real bud = false) (t0 : real tip = false)
    (x1 : real x = true) (y1 : real y = true) :
    At real ((p ++ [bud,tip]) ++ [x,y]) (k+1) ∧
    At real ((p ++ [bud,tip]) ++ [y,x]) (k+1) :=
  ⟨(h.tip b0 t0).lower x1 y1,(h.tip b0 t0).lower y1 x1⟩

/-- The other arm, followed by the reversed tail and the new endpoint. -/
def turn (other tail : List V) (x : V) := other ++ tail.reverse ++ [x]

theorem turn_mass : mass real (turn q b x) + mass real a =
    mass real (a ++ x :: b) + mass real q := by
  simp only [turn,mass_append,mass_reverse]
  rw [mass_cons (p := b)]
  omega

/-- Arm and prefix data, before looking at the level of the output.
The input paths can already include the zero-mass Step 3 insertions. -/
structure Turn (real : V → Bool) (x : V) (out : List V) (h l r : ℕ) : Prop where
  split : ∃ a b q, At real a r ∧ At real (a ++ x :: b) h ∧ At real q l ∧ out = turn q b x

theorem Turn.upper (t : Turn real x p h l r) :
    At real p (level real p) ∧ level real p + r = h+l := by
  obtain ⟨a,b,q,pre,arm,other,rfl⟩ := t.split
  have eq := turn_mass (x := x) (a := a) (b := b) (q := q) (real := real)
  rw [pre,arm,other] at eq
  unfold At level
  omega

theorem complement (t : Turn real x p h l r ∨ Turn real x p l h r)
    (sum : h+l = 2*k+1) : level real p + r = 2*k+1 := by
  rcases t with t | t
  · exact t.upper.2.trans sum
  · exact t.upper.2.trans ((Nat.add_comm _ _).trans sum)

/-- Compute the new path by looking up the suffix after x.
Its specification only needs freshness before the split. -/
def upper [DecidableEq V] (other arm : List V) (x : V) :=
  turn other ((arm.dropWhile (fun y => y != x)).drop 1) x

theorem upper_eq [DecidableEq V] (fresh : x ∉ a) :
    upper q (a ++ x :: b) x = turn q b x := by
  induction a with
  | nil => simp [upper]
  | cons y a ih =>
    simp at fresh
    have ne : y ≠ x := Ne.symm fresh.1
    simpa [upper,ne] using ih fresh.2

theorem Turn.of_split [DecidableEq V] (fresh : x ∉ a)
    (pre : At real a r) (arm : At real (a ++ x :: b) h) (other : At real q l) :
    Turn real x (Path.upper q (a ++ x :: b) x) h l r :=
  ⟨a,b,q,pre,arm,other,upper_eq fresh⟩

end UMP.HI.Path
