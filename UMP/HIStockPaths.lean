import UMP.HIStockMeter
import UMP.HIStampExit

/-!
# Paths which leave a block through a label

Validity is closed under concatenation and taking tails. A reversal
is used only on a part of an arm whose vertices have all been labeled.
-/

namespace UMP.HI.Config

variable {V F : Type} {s t w : State V F} {x y z : V} {a b : List V}

def Leaves (s : State V F) : List V → Prop
  | [] => True
  | x :: xs => (s.labeled x = false → ∃ y ∈ xs, s.block y = s.block x) ∧ Leaves s xs

theorem Leaves.of_exit (h : ∀ a x b, zpath = a ++ x :: b → s.labeled x = false →
    ∃ y ∈ b, s.block y = s.block x) : Leaves s zpath := by
  induction zpath with
  | nil => trivial
  | cons z p ih =>
    exact ⟨h [] z p rfl,ih fun a x b e => h (z::a) x b (congrArg (z :: ·) e)⟩

theorem Leaves.exit (h : Leaves s (a ++ x :: b)) (un : s.labeled x = false) :
    ∃ y ∈ b, s.block y = s.block x := by
  induction a with
  | nil => exact (show Leaves s (x::b) from h).1 un
  | cons y a ih => exact ih (show Leaves s (y :: (a ++ x :: b)) from h).2

theorem Leaves.closed (all : ∀ x ∈ a, s.labeled x = true) : Leaves s a := by
  induction a with
  | nil => trivial
  | cons x a ih =>
    exact ⟨fun l => (Bool.noConfusion (l.symm.trans (all x List.mem_cons_self))),
      ih (fun y hy => all y (List.mem_cons_of_mem _ hy))⟩

theorem Leaves.add (p : Leaves s a) (q : Leaves s b) : Leaves s (a ++ b) := by
  induction a with
  | nil => exact q
  | cons x a ih =>
    rw [Leaves] at p
    refine ⟨?_,ih p.2⟩
    intro un
    obtain ⟨z,hz,e⟩ := p.1 un
    exact ⟨z,List.mem_append_left _ hz,e⟩

theorem Leaves.line (eq : s.block x = s.block y) (ly : s.labeled y = true) :
    Leaves s [x,y] :=
  ⟨fun _ => ⟨y,List.mem_cons_self,eq.symm⟩,fun h => Bool.noConfusion (h.symm.trans ly),trivial⟩

theorem Exits.of_leaves (h : ∀ z, Leaves s (s.path z)) : Exits s := by
  intro z a x b e un
  exact (show Leaves s (a ++ x :: b) from e ▸ h z).exit un

theorem Exits.keep (h : Exits s) (lab : ∀ z, s.labeled z = true → t.labeled z = true)
    (block : ∀ x y, s.block x = s.block y → t.block x = t.block y)
    (z : V) : Leaves t (s.path z) := by
  apply Leaves.of_exit
  intro a x b e un
  have old := Bool.eq_false_iff.mpr fun l => Bool.noConfusion (un.symm.trans (lab _ l))
  obtain ⟨y,hy,eq⟩ := h z a x b e old
  exact ⟨y,hy,block _ _ eq⟩

variable [DecidableEq V] {c : Config V} {d : Step2 V} {f : Fork V}

theorem Leaves.tail (h : Leaves s a) (x : V) : Leaves s (suffix a x) := by
  induction a with
  | nil => simp [suffix,Leaves]
  | cons z a ih =>
    rw [Leaves] at h
    by_cases e : z = x
    · simpa [suffix,e] using h.2
    · simpa [suffix,e] using ih h.2

theorem Leaves.lift (p : ∀ z, Leaves t (s.path z))
    (pair : Leaves t [d.bud,d.tip]) (z : V) : Leaves t (s.liftPath d z) := by
  unfold State.liftPath
  split
  · exact (p _).add pair
  split
  · exact ((p _).add pair).add ((p _).tail d.c)
  · exact p _

theorem tail_sub {p : List V} : suffix p x ⊆ p := by
  induction p with
  | nil => simp [suffix]
  | cons y p ih =>
    intro x' h
    apply List.mem_cons_of_mem
    by_cases eq : y = x
    · simpa [suffix,eq] using h
    · exact ih (by simpa [suffix,eq] using h)

/-- Suffix of a suffix on a simple arm. -/
theorem after_sub {p : List V} (nd : p.Nodup) (hz : z ∈ suffix p x) :
    suffix p z ⊆ suffix p x := by
  induction p with
  | nil => simp [suffix] at hz
  | cons y p ih =>
    have ne : y ≠ z := by
      intro e
      subst z
      apply (List.nodup_cons.mp nd).1
      by_cases h : y = x
      · simpa [suffix,h] using hz
      · have mem : y ∈ ((p.dropWhile (fun w => w != x)).drop 1) := by
          simpa [suffix,h] using hz
        exact tail_sub (p := p) (x := x) mem
    by_cases e : y = x
    · have eq : suffix (y::p) x = p := by simp [suffix,e]
      rw [eq]
      simpa [suffix,ne] using (tail_sub (p := p) (x := z))
    · have old : z ∈ suffix p x := by simpa [suffix,e] using hz
      simpa [suffix,ne,e] using ih (List.nodup_cons.mp nd).2 old

theorem Leaves.upper (p : Leaves t a) (h : ∀ u ∈ suffix b x, t.labeled u = true)
    (hx : t.labeled x = true) : Leaves t (Path.upper a b x) := by
  apply Leaves.add
  · exact p.add (Leaves.closed (fun z hz => h _ (List.mem_reverse.mp hz)))
  · exact Leaves.closed (by simpa using hx)

/-- At the end of installation every vertex on either arm is labeled,
including the retiring endpoint omitted by VL.live. -/
theorem installed {k : ℕ} {paths : V → List V} {ret : Option (V × V)} {mask : V → Bool}
    {bud tip : V} [Fintype V]
    (hz : z ∈ f.arms) :
    ((s.install c (s.batch c f) paths ret).join k mask bud tip).labeled z = true := by
  by_cases h : s.labeled z = true
  · simp [State.join,State.install,h]
  · simp [State.join,State.install,State.batch_mem,h,hz]

end UMP.HI.Config
