import UMP.HIConstruct

/-!
# HI Blossom Steps 1 and 5

Find the last shared block, split both arms, then close the suffixes
under the previous block equivalence. Register a block by assigning
its bud as the new common block representative. The cut omits that
one bud. All the operations act on finite lists or finite sets.
-/

namespace UMP.HI

variable {V F : Type} [DecidableEq V]

def suffix (p : List V) (x : V) := (p.dropWhile (fun y => y != x)).drop 1

theorem suffix_split {a b : List V} {x : V} (h : x ∉ a) :
    suffix (a ++ x :: b) x = b := by
  induction a with
  | nil => simp [suffix]
  | cons y a ih =>
    simp at h
    have ne : y ≠ x := Ne.symm h.1
    simpa [suffix,ne] using ih h.2

def lastHit (p : List V) (f : V → Bool) := p.reverse.find? f

omit [DecidableEq V] in
theorem lastHit_spec {x : V} {f : V → Bool} {p : List V} (h : lastHit p f = some x) :
    f x = true ∧ ∃ a b, p = a ++ x :: b ∧ ∀ y ∈ b, f y = false := by
  obtain ⟨fx,a,b,eq,miss⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨fx,b.reverse,a.reverse,?_,?_⟩
  · simpa [List.append_assoc] using congrArg List.reverse eq
  · intro y hy
    simpa using (miss y (List.mem_reverse.mp hy))

structure Fork (V : Type) where
  left : V
  right : V
  high : List V
  low : List V

namespace State

variable (s : State V F)

def meets (x y : V) := (s.path y).any fun z => s.block x == s.block z

def fork (x y : V) : Option (Fork V) := do
  let u ← lastHit (s.path x) (fun z => s.meets z y)
  let v ← lastHit (s.path y) (fun z => s.block z == s.block u)
  return ⟨u,v,suffix (s.path x) u,suffix (s.path y) v⟩

/-- The selected vertices are in the same block. All vertices after
the selected vertex on the high arm miss the entire other arm. -/
theorem fork_spec {x y : V} {r : Fork V} (h : s.fork x y = some r) :
    s.block r.left = s.block r.right ∧
    (∃ a b, s.path x = a ++ r.left :: b ∧ ∀ z ∈ b, s.meets z y = false) ∧
    (∃ a b, s.path y = a ++ r.right :: b ∧ ∀ z ∈ b, (s.block z == s.block r.left) = false) ∧
    r.high = suffix (s.path x) r.left ∧ r.low = suffix (s.path y) r.right := by
  unfold fork at h
  cases l : lastHit (s.path x) (fun z => s.meets z y) with
  | none => simp [l] at h
  | some u =>
    cases t : lastHit (s.path y) (fun z => s.block z == s.block u) with
    | none => simp [l,t] at h
    | some v =>
      simp [l,t] at h
      subst r
      exact ⟨(beq_iff_eq.mp (lastHit_spec t).1).symm,(lastHit_spec l).2,(lastHit_spec t).2,rfl,rfl⟩

end State

namespace Fork

variable (f : Fork V) (s : State V F)

def arms := f.high ++ f.low

def seeds := if f.left = f.right then f.arms else f.left :: f.arms

def inside (x : V) := f.seeds.any fun y => s.block x == s.block y

theorem whole {x y : V} (e : s.block x = s.block y) : f.inside s x = f.inside s y := by
  simp only [inside,e]

theorem contains {x : V} (hx : x ∈ f.arms) : f.inside s x = true := by
  refine List.any_eq_true.mpr ⟨x,?_,by simp⟩
  unfold seeds
  split <;> simp [hx]

end Fork

def cut [Fintype V] (mask : V → Bool) (bud : V) :=
  Finset.univ.filter (fun x => mask x = true ∧ x ≠ bud)

namespace State

variable [Fintype V] (s : State V F) (k : ℕ) (mask : V → Bool) (bud tip : V)

def join : State V F :=
  let H := cut mask bud
  {s with
    block := fun x => if mask x then bud else s.block x
    bud := fun x => if mask x then bud else s.bud x
    tip := fun x => if mask x then tip else s.tip x
    cuts := insert H s.cuts
    tick := fun K => if K = H then k else s.tick K}

theorem joined {x y : V} (hx : mask x = true) (hy : mask y = true) :
    (s.join k mask bud tip).block x = (s.join k mask bud tip).block y := by
  simp [join,hx,hy]

theorem preserved {x y : V} (e : s.block x = s.block y) (same : mask x = mask y) :
    (s.join k mask bud tip).block x = (s.join k mask bud tip).block y := by
  simp only [join,e,same]

end State
end UMP.HI
