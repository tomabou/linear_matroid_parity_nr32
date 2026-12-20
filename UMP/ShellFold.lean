import UMP.ShellPublish
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Fold identities and two-slot terminal sparsity (§3)

A local matching is encoded by a permutation of its level list. This is
strictly weaker information than the matrix entries. No field order and
no division by two is used. Real lines and moved children are both advances
from t to u: their physical endpoints have levels D-t and u. Dormant
separate wires have already been suppressed.
-/
namespace UMP.Shell
namespace Fold

variable {A : Type*} {D p f j : ℕ}

/-- `high` is the raw bud (or high direct endpoint), `low` the exit.
The two lists carry the signed coordinate contributions when exposed. -/
structure Gate (D : ℕ) (A : Type*) where
  t : ℕ
  u : ℕ
  step : t < u
  bound : u ≤ D
  high : List A
  low : List A

namespace Gate

def ends (g : Gate D A) : List ℕ := [D-g.t,g.u]
def gain (a : ℕ → ℕ) (g : Gate D A) : ℕ := a g.u - a g.t

/-- For the local unquotiented list, a child has a strict exit ceiling;
a direct line has just one exit coordinate, including in the middle. -/
def Local (g : Gate D A) : Prop :=
  g.t + g.u ≤ D ∧ g.high.length ≤ 1 ∧ g.low.length ≤ 2 ∧
  (g.t + g.u = D → g.low.length ≤ 1)

def terminals (f : ℕ) (g : Gate D A) : List A :=
  (if g.u = f then g.low else []) ++ (if D-g.t = f then g.high else [])

end Gate

def links (D : ℕ) (m : List (Fin (D+1))) : List ℕ :=
  m.flatMap (fun n => [n.val,D-n.val])

/-- Physical pairing, witnessed by a permutation onto complementary edges. -/
def Matched (before after : List ℕ) (s : List (Gate D A)) : Prop :=
  ∃ m : List (Fin (D+1)), (before ++ s.flatMap Gate.ends).Perm (after ++ links D m)

private theorem int_sum (a : ℕ → ℕ) (k : ℕ)
    (ha : ∀ i ≤ D, a i + a (D-i) = k) (m : List (Fin (D+1))) :
    ((links D m).map a).sum = m.length * k := by
  unfold links
  induction m with
  | nil => simp
  | cons i m ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, Nat.add_zero]
    rw [ha _ (by omega),Nat.succ_mul,Nat.add_comm k]

private theorem ext_sum (a : ℕ → ℕ) (k : ℕ)
    (ha : ∀ i ≤ D, a i + a (D-i) = k) (mono : Monotone a) (s : List (Gate D A)) :
    ((s.flatMap Gate.ends).map a).sum = s.length*k + (s.map (Gate.gain a)).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons]
    simp only [Gate.ends, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero, Gate.gain, Nat.succ_mul]
    have hc := ha i.t (le_trans i.step.le i.bound)
    have hm := mono i.step.le
    omega

private theorem vertex_count {before after : List ℕ} {s : List (Gate D A)}
    {m : List (Fin (D+1))}
    (h : (before ++ s.flatMap Gate.ends).Perm (after ++ links D m)) :
    before.length + 2*s.length = after.length + 2*m.length := by
  have hc := h.length_eq
  simp only [List.length_append,links,List.length_flatMap,Gate.ends,List.length_cons,
    List.length_nil,List.map_const', List.sum_replicate, smul_eq_mul] at hc
  omega

/-- Every complementary statistic produces the same conservation law.
Specializing to a(i)=i gives the total gain. Threshold statistics below give
the separate multiplicity of every folded layer. -/
theorem local_stat {s : List (Gate D A)} (h : Matched [p] [f] s)
    (a : ℕ → ℕ) (k : ℕ) (ha : ∀ i ≤ D, a i + a (D-i) = k) (mono : Monotone a) :
    a p + (s.map (Gate.gain a)).sum = a f := by
  obtain ⟨m,h⟩ := h
  have hc := vertex_count h
  simp only [List.length_cons,List.length_nil] at hc
  have hs := (h.map a).sum_eq
  rw [List.map_append,List.sum_append,List.map_append,List.sum_append,
    int_sum a k ha m, ext_sum a k ha mono s, show s.length = m.length by omega] at hs
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hs
  omega

theorem root_stat_all {s : List (Gate D A)} (h : Matched [0,0] [] s)
    (a : ℕ → ℕ) (k : ℕ) (ha : ∀ i ≤ D, a i + a (D-i) = k)
    (mono : Monotone a) :
    2 * a 0 + (s.map (Gate.gain a)).sum = k := by
  obtain ⟨m,h⟩ := h
  have hc := vertex_count h
  simp only [List.length_cons,List.length_nil] at hc
  have hs := (h.map a).sum_eq
  rw [List.map_append,List.sum_append,List.map_append,List.sum_append,
    int_sum a k ha m,ext_sum a k ha mono s, show m.length = s.length+1 by omega,
    Nat.succ_mul] at hs
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hs
  omega

theorem root_stat {s : List (Gate D A)} (h : Matched [0,0] [] s)
    (a : ℕ → ℕ) (k : ℕ) (ha : ∀ i ≤ D, a i + a (D-i) = k)
    (mono : Monotone a) (hzero : a 0 = 0) :
    (s.map (Gate.gain a)).sum = k := by
  simpa only [hzero, Nat.mul_zero, Nat.zero_add] using root_stat_all h a k ha mono

theorem exposure {s : List (Gate D A)} (h : Matched [p] [f] s) :
    p + (s.map (fun g => g.u-g.t)).sum = f :=
  local_stat h id D (fun i hi => by simp only [id_eq]; omega) monotone_id

theorem root_gain {s : List (Gate D A)} (h : Matched [0,0] [] s) :
    (s.map (fun g => g.u-g.t)).sum = D :=
  root_stat h id D (fun i hi => by simp only [id_eq]; omega) monotone_id rfl

/-- Counts the thresholds j and D+1-j crossed up to level i. In the middle
the one crossing is counted twice, avoiding fractions in the coefficient field. -/
def mark (D j i : ℕ) : ℕ :=
  (if j ≤ i then 1 else 0) + (if D < j+i then 1 else 0)

theorem complementary (D j : ℕ) (i : ℕ) (hi : i ≤ D) :
    mark D j i + mark D j (D-i) = 2 := by
  unfold mark
  split_ifs <;> omega

theorem monotone_mark (D j : ℕ) : Monotone (mark D j) := by
  intro a b h
  unfold mark
  split_ifs <;> omega

theorem folded {s : List (Gate D A)} (h : Matched [p] [f] s) (j : ℕ) :
    mark D j p + (s.map (Gate.gain (mark D j))).sum = mark D j f :=
  local_stat h _ 2 (complementary D j) (monotone_mark D j)

theorem root_folded {s : List (Gate D A)} (h : Matched [0,0] [] s)
    (hj : 0 < j) (hD : j ≤ D) :
    (s.map (Gate.gain (mark D j))).sum = 2 := by
  exact root_stat h _ 2 (complementary D j) (monotone_mark D j)
    (by unfold mark; split_ifs <;> omega)

theorem fold_budget {s : List (Gate D A)} (h : Matched [p] [f] s) (j : ℕ) :
    (s.map (Gate.gain (mark D j))).sum ≤ 2 := by
  have hs := folded h j
  have hb : mark D j f ≤ 2 := by unfold mark; split_ifs <;> omega
  omega

private theorem term_low (g : Gate D A) (hg : g.Local) (hl : f+f ≤ D) :
    (g.terminals f).length ≤ g.gain (mark D f) + g.gain (mark D f) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hg
  have ht := g.step
  have hd := g.bound
  have hn : ([] : List A).length = 0 := rfl
  simp only [Gate.terminals,List.length_append,Gate.gain,mark]
  split_ifs <;> omega

private theorem term_high (g : Gate D A) (hg : g.Local) (hl : D < f+f) :
    (g.terminals f).length ≤ g.gain (mark D f) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hg
  have ht := g.step
  have hd := g.bound
  have hn : ([] : List A).length = 0 := rfl
  simp only [Gate.terminals,List.length_append,Gate.gain,mark]
  split_ifs <;> omega

/-- §3.3. This bounds the number of potential contributions before any
cancellation. A low endpoint can itself be a two-coordinate child direction.
The budget takes the strict ceiling of such a child into account. -/
theorem terminal_bound {s : List (Gate D A)} (h : Matched [p] [f] s)
    (loc : ∀ g ∈ s, g.Local) : (s.flatMap (Gate.terminals f)).length ≤ 2 := by
  rw [List.length_flatMap]
  by_cases hl : f+f ≤ D
  · have h₁ := List.sum_le_sum (l := s) (f := fun g => (g.terminals f).length)
        (g := fun g => g.gain (mark D f) + g.gain (mark D f))
        (fun g hg => term_low g (loc g hg) hl)
    rw [List.sum_map_add] at h₁
    have hs := folded h f
    have ha : mark D f f = 1 := by unfold mark; split_ifs <;> omega
    omega
  · exact le_trans (List.sum_le_sum (fun g hg => term_high g (loc g hg) (by omega)))
      (fold_budget h f)

/-- Entries that can be appended/withdrawn at link (j,D-j).
This is the multiplicity of the two endpoints, not just a Boolean. -/
def touches (j : ℕ) (g : Gate D A) : ℕ :=
  ((if g.u = j then 1 else 0) + (if g.t = D-j then 1 else 0)) +
  ((if g.t = j then 1 else 0) + (if g.u = D-j then 1 else 0))

private theorem touched_first (g : Gate D A) (hj : j ≤ D) :
    (if g.u = j then 1 else 0) + (if g.t = D-j then 1 else 0) ≤
      g.gain (mark D j) := by
  have hs := g.step
  have hb := g.bound
  unfold Gate.gain mark
  split_ifs <;> omega

private theorem touched_second (g : Gate D A) (hj : j ≤ D) :
    (if g.t = j then 1 else 0) + (if g.u = D-j then 1 else 0) ≤
      g.gain (mark D (j+1)) := by
  have hs := g.step
  have hb := g.bound
  unfold Gate.gain mark
  split_ifs <;> omega

theorem touches_fold {s : List (Gate D A)} (hj : j ≤ D) :
    (s.map (touches j)).sum ≤
      (s.map (Gate.gain (mark D j))).sum + (s.map (Gate.gain (mark D (j+1)))).sum := by
  rw [← List.sum_map_add]
  apply List.sum_le_sum
  intro g _
  exact Nat.add_le_add (touched_first g hj) (touched_second g hj)

/-- The coalesced list of advances, before subdividing at commitment times. -/
theorem local_width {s : List (Gate D A)} (h : Matched [p] [f] s) (hj : j ≤ D) :
    (s.map (touches j)).sum ≤ 4 :=
  le_trans (touches_fold hj) (Nat.add_le_add (fold_budget h _) (fold_budget h _))

/-- A genuine gain has at most four gate endpoints at one link. The two
consumed singletons may be appended in addition to these at j=0. -/
theorem root_width {s : List (Gate D A)} (h : Matched [0,0] [] s) (hj : j ≤ D) :
    (s.map (touches j)).sum ≤ 4 := by
  have h₁ := root_stat_all h _ 2 (complementary D j) (monotone_mark D j)
  have h₂ := root_stat_all h _ 2 (complementary D (j+1)) (monotone_mark D (j+1))
  have h₃ := touches_fold (s := s) hj
  omega

/-- Subdivide an advance at an intermediate occupied slot. Therefore the cost
of removing and reinserting a child in *every* snapshot can be charged to
its final advance, even though the two endpoint counts need not be equal. -/
inductive Refine : List (Gate D A) → List (Gate D A) → Prop where
  | reorder {s t : List (Gate D A)} (h : s.Perm t) : Refine s t
  | split {a b c : Gate D A} (h₁ : a.t = b.t) (h₂ : b.u = c.t)
      (h₃ : c.u = a.u) : Refine [a] [b,c]
  | append {s₁ s₂ t₁ t₂ : List (Gate D A)} :
      Refine s₁ t₁ → Refine s₂ t₂ → Refine (s₁ ++ s₂) (t₁ ++ t₂)
  | combine {s t u : List (Gate D A)} : Refine s t → Refine t u → Refine s u

theorem Refine.telescopes {s t : List (Gate D A)} (r : Refine s t) {a : ℕ → ℕ}
    (ha : Monotone a) : (s.map (Gate.gain a)).sum = (t.map (Gate.gain a)).sum := by
  induction r with
  | reorder p => exact (p.map _).sum_eq
  | @split g b c h₁ h₂ h₃ =>
    have hb := ha b.step.le
    have hc := ha c.step.le
    rw [h₂] at hb
    rw [h₃] at hc
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, Gate.gain, h₁,h₂,h₃]
    omega
  | append _ _ ih₁ ih₂ => rw [List.map_append, List.map_append, List.sum_append,
      List.sum_append, ih₁, ih₂]
  | combine _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem history_width {s t : List (Gate D A)} (h : Matched [p] [f] s)
    (r : Refine s t) (hj : j ≤ D) : (t.map (touches j)).sum ≤ 4 := by
  apply le_trans (touches_fold hj)
  rw [← r.telescopes (monotone_mark D j), ← r.telescopes (monotone_mark D (j+1))]
  exact Nat.add_le_add (fold_budget h _) (fold_budget h _)

end Fold
end UMP.Shell
