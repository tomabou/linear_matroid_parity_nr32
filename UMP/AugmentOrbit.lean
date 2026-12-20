import UMP.AugmentCuts

/-!
# Alternating path components

After identifying columns with their matching rows, let a be the row mate
involution, c the transported column mate involution. The latter is free.
Starting at a singleton x, the orbit of g = c * a is closed under both
involutions and contains exactly two fixed points of a. We use the reflection
identity on a finite cyclic orbit, without imposing restrictions on the field.
-/

namespace UMP.Augment
open Equiv Finset
noncomputable section
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The cycle of g containing x, as a finite set. -/
def orbit (g : Perm α) (x : α) : Finset α :=
  univ.filter (g.SameCycle x)

@[simp] theorem mem_orbit {g : Perm α} {x y : α} :
    y ∈ orbit g x ↔ g.SameCycle x y := by
  simp only [orbit, mem_filter, mem_univ, true_and]

theorem mem_own_orbit (g : Perm α) (x : α) : x ∈ orbit g x :=
  mem_orbit.mpr .rfl

theorem orbit_eq_of_mem {g : Perm α} {x y : α} (h : y ∈ orbit g x) :
    orbit g y = orbit g x := by
  have hxy := mem_orbit.mp h
  ext z
  rw [mem_orbit, mem_orbit]
  exact ⟨hxy.trans, hxy.symm.trans⟩

theorem orbit_disjoint {g : Perm α} {x y : α} (h : orbit g x ≠ orbit g y) :
    Disjoint (orbit g x) (orbit g y) := by
  refine disjoint_left.mpr fun _ hz hw => h ?_
  exact (orbit_eq_of_mem hz).symm.trans (orbit_eq_of_mem hw)

variable {a c : Perm α}

omit [Fintype α] [DecidableEq α] in
theorem reflect_pow (ha : Function.Involutive a) (hc : Function.Involutive c)
    (x : α) (n : ℕ) :
    ((c * a) ^ n) (a (((c * a) ^ n) x)) = a x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let g := c * a
    have hg : ∀ z, g (a (g z)) = a z := fun z => by
      simp only [g, Perm.mul_apply, ha _, hc _]
    change (g ^ (n + 1)) (a ((g ^ (n + 1)) x)) = a x
    rw [pow_succ, Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply g (g ^ n), hg]
    exact ih

theorem closed_orbit_left (ha : Function.Involutive a) (hc : Function.Involutive c)
    {x : α} (hx : a x = x) : Closed a (orbit (c * a) x) := by
  suffices h : ∀ y ∈ orbit (c * a) x, a y ∈ orbit (c * a) x by
    exact fun y => ⟨fun hy => ha y ▸ h (a y) hy, h y⟩
  intro y hy
  obtain ⟨n,rfl⟩ := (mem_orbit.mp hy).exists_nat_pow_eq
  apply mem_orbit.mpr
  exact (Perm.SameCycle.of_pow_right
    (show (c * a).SameCycle x (((c * a) ^ n) (a (((c * a) ^ n) x))) by
      rw [reflect_pow ha hc, hx]))

theorem closed_orbit_right (ha : Function.Involutive a) (hc : Function.Involutive c)
    {x : α} (hx : a x = x) : Closed c (orbit (c * a) x) := by
  intro i
  calc
    c i ∈ orbit (c * a) x ↔ (c * a) (a i) ∈ orbit (c * a) x := by
      rw [Perm.mul_apply, ha i]
    _ ↔ a i ∈ orbit (c * a) x := by rw [mem_orbit, mem_orbit, Perm.sameCycle_apply_right]
    _ ↔ i ∈ orbit (c * a) x := closed_orbit_left ha hc hx i

omit [DecidableEq α] in
theorem first_period (g : Perm α) (x : α) :
    ∃ p : ℕ, 0 < p ∧ (g ^ p) x = x ∧ ∀ m : ℕ, 0 < m → (g ^ m) x = x → p ≤ m := by
  have hex : ∃ n : ℕ, 0 < n ∧ (g ^ n) x = x := by
    obtain ⟨i,hi,_,he⟩ := (Perm.SameCycle.refl g x).exists_pow_eq''
    exact ⟨i,hi,he⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun _ hm he => Nat.find_min' hex ⟨hm,he⟩⟩

omit [DecidableEq α] in
theorem small_power {g : Perm α} {p : ℕ} {x y : α}
    (hp : 0 < p) (hper : (g ^ p) x = x) (hy : g.SameCycle x y) :
    ∃ n : ℕ, n < p ∧ (g ^ n) x = y := by
  have hex := hy.exists_nat_pow_eq
  let n := Nat.find hex
  have hn : (g ^ n) x = y := Nat.find_spec hex
  refine ⟨n, ?_, hn⟩
  by_contra! h
  have hm : (g ^ (n - p)) x = y := by
    calc
      (g ^ (n - p)) x = (g ^ (n - p)) ((g ^ p) x) := by rw [hper]
      _ = y := by rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h, hn]
  exact (Nat.not_le.mpr (show n - p < n by omega)) (Nat.find_min' hex hm)

/-- A singleton component has precisely two singleton endpoints. -/
theorem two_ends (ha : Function.Involutive a) (hc : Function.Involutive c)
    (hfree : ∀ z, c z ≠ z) {x : α} (hx : a x = x) :
    ((orbit (c * a) x).filter fun i => a i = i).card = 2 := by
  let g := c * a
  obtain ⟨p,hp,hper,hmin⟩ := first_period g x
  have href : ∀ n : ℕ, (g ^ n) (a ((g ^ n) x)) = x :=
    fun n => (reflect_pow ha hc x n).trans hx
  let m := p / 2
  have heven : p = m + m := by
    by_contra h
    have hodd : p = (m + 1) + m := by omega
    have hmid : a ((g ^ (m + 1)) x) = (g ^ m) x := by
      apply (g ^ (m + 1)).injective
      rw [href, ← Perm.mul_apply, ← pow_add, ← hodd, hper]
    apply hfree ((g ^ (m + 1)) x)
    calc
      c ((g ^ (m + 1)) x) = g (a ((g ^ (m + 1)) x)) := by rw [show g = c * a from rfl, Perm.mul_apply, ha _]
      _ = (g ^ (m + 1)) x := by rw [hmid, pow_succ', Perm.mul_apply g (g ^ m)]
  have hmid : a ((g ^ m) x) = (g ^ m) x := by
    apply (g ^ m).injective
    rw [href, ← Perm.mul_apply, ← pow_add, ← heven, hper]
  have hne : x ≠ (g ^ m) x := fun h =>
    (Nat.not_le.mpr (show m < p by omega)) (hmin m (by omega) h.symm)
  have he : (orbit g x).filter (fun i => a i = i) = {x, (g ^ m) x} := by
    ext y
    rw [mem_filter, mem_orbit, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hy,hay⟩
      obtain ⟨n,hn,rfl⟩ := small_power hp hper hy
      by_cases hz : n = 0
      · left
        subst n
        rfl
      right
      have h2 : (g ^ (n+n)) x = x := by
        rw [pow_add, Perm.mul_apply, ← hay]
        exact href n
      have hlo := hmin (n+n) (by omega) h2
      have heq : n + n = p := by
        by_contra hn2
        have hlt : n+n-p < p := by omega
        apply (Nat.not_le.mpr hlt) (hmin _ (by omega) ?_)
        calc
          (g ^ (n+n-p)) x = (g ^ (n+n-p)) ((g ^ p) x) := by rw [hper]
          _ = x := by rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlo, h2]
      rw [show n = m by omega]
    · rintro (rfl | rfl)
      · exact ⟨.rfl, hx⟩
      · exact ⟨Perm.SameCycle.rfl.pow_right, hmid⟩
  change ((orbit g x).filter fun i => a i = i).card = 2
  rw [he, card_pair hne]

end
end UMP.Augment
