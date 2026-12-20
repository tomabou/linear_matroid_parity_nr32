import UMP.ShellFold
import UMP.RestoreOccupied

/-!
# Occupied layer: classifying the actual change (§4.4)

The new matching is allowed to reroute every old edge. The relation between
the two snapshots refers only to the real steps and the old/new endpoints of
child advances. It does not assume preservation of a matched prefix.
-/
namespace UMP.Shell.Fold
variable {A : Type*} {D p m j t f l : ℕ} {s : List (Gate D A)} {g : Gate D A}

/-- Decompose advances at the old commitment, ignoring their chronological
order. There is no constraint relating the old and new complementary edges. -/
def Extends (p m f : ℕ) (s : List (Gate D A)) : Prop :=
  ∃ old new : List (Gate D A), Matched [p] [m] old ∧ Matched [p] [f] new ∧
    Refine new (old ++ s)

theorem Extends.stat (h : Extends p m f s) (a : ℕ → ℕ) (k : ℕ)
    (ha : ∀ i ≤ D, a i + a (D-i) = k) (mono : Monotone a) :
    a m + (s.map (Gate.gain a)).sum = a f := by
  obtain ⟨old,new,ho,hn,hr⟩ := h
  have h₁ := local_stat ho a k ha mono
  have h₂ := local_stat hn a k ha mono
  rw [hr.telescopes mono,List.map_append,List.sum_append] at h₂
  omega

theorem Extends.length (h : Extends p m f s) :
    m + (s.map (Gate.gain id)).sum = f :=
  h.stat id D (fun i hi => by simp only [id_eq]; omega) monotone_id

theorem Extends.layer (h : Extends p m f s) (j : ℕ) :
    mark D j m + (s.map (Gate.gain (mark D j))).sum = mark D j f :=
  h.stat _ 2 (complementary D j) (monotone_mark D j)

/-- A child with any real selection has level at most its parent's. -/
theorem child_ceiling (h : Matched [p] [f] s) (hg : g ∈ s) (hc : g.t+g.u ≤ D) :
    g.u ≤ f := by
  have ha := folded h g.u
  have ht := g.step
  have hle := List.le_sum_of_mem
    (List.mem_map_of_mem (f := Gate.gain (mark D g.u)) hg)
  have h₁ : mark D g.u g.t = 0 := by unfold mark; split_ifs <;> omega
  have h₂ : mark D g.u g.u ≤ mark D g.u f := by
    conv at hle => lhs; unfold Gate.gain
    rw [h₁,Nat.sub_zero] at hle
    omega
  by_contra! hn
  unfold mark at h₂
  split_ifs at h₂ <;> omega

private theorem one_use {B : Type*} {l : List B} {a : B → ℕ}
    (h : (l.map a).sum = 1) :
    ∃ b s t, l = s ++ b :: t ∧ a b = 1 ∧ ∀ z ∈ s ++ t, a z = 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons] at h
    by_cases hb : a b = 0
    · obtain ⟨z,s,t,hl,hz,ht⟩ := ih (by omega)
      refine ⟨z,b::s,t,by rw [hl]; rfl,hz,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | h'
      · exact hb
      · exact ht w h'
    · refine ⟨b,[],l,rfl,by omega,?_⟩
      intro z hz
      have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := a) (l := l) hz)
      omega

theorem Extends.only (h : Extends p m f s) (hg : g ∈ s)
    (ht : g.t = m) (hu : g.u = f) : s = [g] := by
  classical
  have hc := h.length
  have hp := List.perm_cons_erase hg
  rw [(hp.map _).sum_eq,List.map_cons,List.sum_cons] at hc
  have hs := g.step
  have hz : (s.erase g) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Gate.gain id) hx)
    have ht' := x.step
    simp only [Gate.gain,id_eq] at hc hle
    omega
  rw [hz] at hp
  exact hp.eq_singleton

/-- t is the low position complementary to the requested f. -/
structure Occupied (D t m f : ℕ) : Prop where
  comp : t+f = D
  old : t < m
  advance : m < f
  high : 2*(t+1) < D

theorem Occupied.no_lower (o : Occupied D t m f) (h : Extends p m f s)
    (hg : g ∈ s) : g.gain (mark D t) = 0 := by
  obtain ⟨hc,ho,ha,_⟩ := o
  have hs := h.layer t
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Gate.gain (mark D t)) hg)
  have hm : mark D t m = 1 := by unfold mark; split_ifs <;> omega
  have hf : mark D t f = 1 := by unfold mark; split_ifs <;> omega
  omega

/-- A smaller requested exposure cannot have moved the child occupying t. -/
theorem Occupied.prefix_fixed (o : Occupied D t m f) (h : Extends p m l s)
    (hl : l < f) (hg : g ∈ s) : g.t ≠ t := by
  obtain ⟨hc,ho,ha,_⟩ := o
  have hs := h.layer (t+1)
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Gate.gain (mark D (t+1))) hg)
  have hm : mark D (t+1) m = 1 := by unfold mark; split_ifs <;> omega
  have hf : mark D (t+1) l ≤ 1 := by unfold mark; split_ifs <;> omega
  have hz : g.gain (mark D (t+1)) = 0 := by omega
  intro he
  have hu := g.step
  unfold Gate.gain mark at hz
  split_ifs at hz <;> omega

/-- The only new incidence of fold t+1 is described by a single gate.
The list decomposition also excludes a duplicate occurrence of that gate. -/
theorem Occupied.unique (o : Occupied D t m f) (h : Extends p m f s) :
    ∃ g a b, s = a ++ g :: b ∧ g.gain (mark D (t+1)) = 1 ∧
      ∀ e ∈ a ++ b, e.gain (mark D (t+1)) = 0 := by
  obtain ⟨hc,ho,ha,_⟩ := o
  have hs := h.layer (t+1)
  have hm : mark D (t+1) m = 1 := by unfold mark; split_ifs <;> omega
  have hf : mark D (t+1) f = 2 := by unfold mark; split_ifs <;> omega
  apply one_use
  omega

/-- A direct real step advances by one to at most the middle. An unused
child has strict ceiling. An already touched child starts at most at m. -/
def Admissible (real : Gate D A → Prop) (m : ℕ) (g : Gate D A) : Prop :=
  (real g → g.u = g.t+1 ∧ 2*g.t < D) ∧
  (¬real g → g.t + g.u < D ∨ g.t ≤ m)

/-- The three cases of (4.5), (4.6)–(4.7) and child inheritance. The last
case consumes the entire increase and not just the last layer. -/
theorem Occupied.classify (o : Occupied D t m f) (h : Extends p m f s)
    (hg : g ∈ s) (use : g.gain (mark D (t+1)) = 1)
    {real : Gate D A → Prop} (ok : Admissible real m g) :
    (real g ∧ g.t = t ∧ g.u = t+1) ∨
    (¬real g ∧ g.t = t ∧ t < g.u ∧ g.u < f ∧ m ≤ D-g.u) ∨
    (¬real g ∧ g.t = m ∧ g.u = f ∧ s = [g]) := by
  have low := o.no_lower h hg
  obtain ⟨hc,ho,ha,hh⟩ := o
  have hcost := h.length
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Gate.gain id) hg)
  have hstep := g.step
  simp only [Gate.gain,id_eq] at hle
  have ht : g.t = t ∨ (g.t > t ∧ g.u ≥ f) := by
    by_cases he : g.t = t
    · exact Or.inl he
    right
    have hnot : ¬(g.t < t ∧ t ≤ g.u) := by
      intro _
      unfold Gate.gain mark at low
      split_ifs at low <;> omega
    unfold Gate.gain mark at use
    split_ifs at use <;> omega
  by_cases hr : real g
  · have hx := ok.1 hr
    exact Or.inl ⟨hr,by omega,by omega⟩
  · right
    rcases ht with he | he
    · exact Or.inl ⟨hr,he,by omega,by omega,by omega⟩
    · have ha' := ok.2 hr
      have h₁ : g.t = m := by omega
      have h₂ : g.u = f := by omega
      exact Or.inr ⟨hr,h₁,h₂,h.only hg h₁ h₂⟩

/-- From prefix rigidity to the actual subset substitution. A progress record
is required only when the old intersection with this child has changed. -/
theorem Occupied.replace {E : Type*} [DecidableEq E] {inside old pref next : Finset E}
    (o : Occupied D t m f) (h : Extends p m l s) (hl : l < f)
    (records : pref ∩ inside ≠ old → ∃ g ∈ s, g.t = t)
    (hnew : old ⊆ next) (hin : next ⊆ inside) :
    (pref ∪ next) ∩ inside = next ∧ Disjoint pref (next \ old) ∧
    (pref ∪ next).card + old.card = pref.card + next.card := by
  apply Restore.merge_child _ hnew hin
  by_contra he
  obtain ⟨x,hx,ht⟩ := records he
  exact o.prefix_fixed h hl hx ht

end UMP.Shell.Fold
