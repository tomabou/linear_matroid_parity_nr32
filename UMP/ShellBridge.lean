import UMP.RestoreBridge
import UMP.ShellPublish

/-!
# Transfer of the exact bridge summary (§4.3)

The true projected edges are defined by nonzero minors on *actual* successor
edges. The compressed active graph only preserves cuts, not individual
edges. The second observable is the exact inactive-to-active flag. Both
are proved equivalent on the union of all successor components.
-/
namespace UMP.Shell.Bridge

open UMP.Restore

variable {K I J R C B : Type*} [Field K]

/-- C is one active component. Rows can have repeated entrance identities. -/
def Safe (E : C → C → Prop) (M : R → C → K) (b : R → B) : Prop :=
  ∀ a d i j, E i j → minor (M a) (M d) i j ≠ 0 → b a = b d

/-- The rank-at-least-two hub connects all supported entrances. -/
def HubSafe (M : R → C → K) (b : R → B) : Prop :=
  TwoRows M → ∀ a d i j, M a i ≠ 0 → M d j ≠ 0 → b a = b d

def Hit (E : C → C → Prop) (M : R → C → K) (u : C → K) : Prop :=
  ∃ a i j, E i j ∧ minor u (M a) i j ≠ 0

theorem safe_iff {E : C → C → Prop} {M : R → C → K} {r : C → R}
    (hc : CutConnected E) (hr : Leaders M r) (b : R → B) :
    Safe E M b ↔ HubSafe M b := by
  constructor
  · intro h htwo a d i j hi hj
    by_contra hd
    obtain ⟨v,w,he,g,k,hgk,hm⟩ :=
      (active_hub b hr htwo ⟨a,d,i,j,hi,hj,hd⟩).edge hc
    exact hgk (h g k v w he hm)
  · intro h a d i j _ hm
    have ht : TwoRows M := ⟨a,d,i,j,hm⟩
    by_cases h₁ : M a i = 0
    · have h₂ : M a j ≠ 0 := by intro he; exact hm (by simp [minor,h₁,he])
      have h₃ : M d i ≠ 0 := by intro he; exact hm (by simp [minor,h₁,he])
      exact h ht a d j i h₂ h₃
    · by_cases h₂ : M d j = 0
      · have h₃ : M d i ≠ 0 := by intro he; exact hm (by simp [minor,h₂,he])
        exact h ht a d i i h₁ h₃
      · exact h ht a d i j h₁ h₂

theorem hit_two {E : C → C → Prop} {M : R → C → K} {r : C → R}
    (hc : CutConnected E) (hr : Leaders M r) (ht : TwoRows M) (u : C → K) :
    Hit E M u ↔ ∃ i, u i ≠ 0 := by
  constructor
  · rintro ⟨a,i,j,_,hm⟩
    by_cases h : u i = 0
    · exact ⟨j,fun hj => hm (by simp [minor,h,hj])⟩
    · exact ⟨i,h⟩
  · intro h
    obtain ⟨i,j,he,a,hm⟩ := (inactive_hub hr ht h).edge hc
    exact ⟨a,i,j,he,hm⟩

/-- When the active rank is at most one, every nonzero active row has
nonzero restriction to *each* column of the component. -/
theorem full_support {M : R → C → K} {r : C → R}
    (hr : Leaders M r) (ht : ¬TwoRows M) {a : R} {i : C} (hi : M a i ≠ 0) :
    ∀ j, M a j ≠ 0 := by
  intro j hz
  apply ht
  refine ⟨a,r j,i,j,?_⟩
  simpa only [minor,hz,zero_mul,sub_zero] using mul_ne_zero hi (hr.hit j)

/-- In rank one an earlier reference row can be used even after retirement,
provided its minors against all current rows vanish and its surviving
coordinates are nonzero. The returned witness uses a current row. -/
theorem hit_one {E : C → C → Prop} {M : R → C → K} {r : C → R}
    (hc : CutConnected E) (hr : Leaders M r) {x : C → K} (hx : ∀ i, x i ≠ 0)
    (hp : ∀ a i j, minor x (M a) i j = 0) (u : C → K) :
    Hit E M u ↔ ∃ i j, minor u x i j ≠ 0 := by
  constructor
  · rintro ⟨a,i,j,_,hm⟩
    rcases one_partner hm (u := x) (Or.inl (hx i)) with h | h
    · exact ⟨i,j,by rw [minor_swap]; exact neg_ne_zero.mpr h⟩
    · exact (h (hp a i j)).elim
  · intro h
    obtain ⟨i,j,he,hij⟩ := (inactive_mismatch hx h).edge hc
    refine ⟨r i,i,j,he,?_⟩
    rcases one_partner hij (u := M (r i)) (Or.inl (hr.hit i)) with h₁ | h₂
    · rw [minor_swap]; exact neg_ne_zero.mpr h₁
    · rw [minor_swap, hp, neg_zero] at h₂
      exact (h₂ rfl).elim

/-- A fixed rank-one reference remains valid on the span of the old rows. -/
theorem reference_on_span (M : R → C → K) (x : C → K)
    (hp : ∀ a i j, minor x (M a) i j = 0)
    {u : C → K} (hu : u ∈ Submodule.span K (Set.range M)) :
    ∀ i j, minor x u i j = 0 := by
  induction hu using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,rfl⟩ := h
    exact hp a
  | zero => simp [minor]
  | add a b _ _ ha hb =>
    intro i j
    rw [show minor x (a+b) i j = minor x a i j + minor x b i j by
      simp only [minor,Pi.add_apply]; ring,ha i j,hb i j,add_zero]
  | smul c a _ ha =>
    intro i j
    rw [show minor x (c • a) i j = c * minor x a i j by
      simp only [minor,Pi.smul_apply,smul_eq_mul]; ring,ha i j,mul_zero]

/-- The low arrival criterion is the same on a basis and on actual lower
supports. This is precisely what rules out a mathematical column labelled
inactive which still has an active predecessor. -/
theorem arrival_iff {V : Type*} [AddCommGroup V] [Module K V]
    {w : Finset I → V} {p f : ℕ} {P : Finset I}
    (A : V →ₗ[K] K) (dir : R → V) (sp : Submodule.span K (Set.range dir) = W K w p f P) :
    (∃ Q, P ⊆ Q ∧ p + Q.card = f ∧ A (w Q) ≠ 0) ↔ ∃ r, A (dir r) ≠ 0 := by
  constructor
  · rintro ⟨Q,hQ,hf,h⟩
    by_contra hn
    have hz : Submodule.span K (Set.range dir) ≤ LinearMap.ker A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact LinearMap.mem_ker.mpr (by by_contra he; exact hn ⟨r,he⟩)
    rw [sp] at hz
    exact h (LinearMap.mem_ker.mp (hz (Submodule.subset_span
      (s := Raw w p f P) ⟨Q,hQ,hf,rfl⟩)))
  · rintro ⟨r,hr⟩
    apply realize A _ hr
    rw [← sp]
    exact Submodule.subset_span (Set.mem_range_self r)

section Components

/-- Arbitrary representation of successor components. The represented IDs
must cover all active edges. The isolated columns may be omitted. -/
structure Components (E : C → C → Prop) (M : R → C → K) (J : Type*) where
  part : J → Set C
  hit : ∀ b, ∀ i ∈ part b, ∃ a, M a i ≠ 0
  conn : ∀ b, CutConnected (fun i j : part b => E i j)
  cover : ∀ i j, E i j → (∃ a, M a i ≠ 0) → (∃ a, M a j ≠ 0) →
    ∃ b, i ∈ part b ∧ j ∈ part b

variable {E : C → C → Prop} {M : R → C → K}
variable (P : Components E M J)

def Components.block (b : J) (a : R) (i : P.part b) : K := M a i

def Dead (M : R → C → K) (i : C) : Prop := ∀ a, M a i = 0

def Cold (E : C → C → Prop) (M : R → C → K) (u : C → K) : Prop :=
  ∃ i j, Dead M i ∧ E i j ∧ (∃ a, M a j ≠ 0) ∧ u i ≠ 0

theorem cold_hit {u : C → K} (hc : Cold E M u) : Hit E M u := by
  obtain ⟨i,j,hz,he,⟨a,ha⟩,hi⟩ := hc
  exact ⟨a,i,j,he,triangular_minor hi ha (hz a)⟩

variable [Fintype R] [LinearOrder R]

/-- The active graph may be replaced by hubs, simultaneously for every cut
on entrance labels, including repeated labels assigned to multiple rows. -/
theorem active_exact (b : R → B) :
    Safe E M b ↔ ∀ c, HubSafe (P.block c) b := by
  classical
  constructor
  · intro hs c
    have h : ∀ i, ∃ a, P.block c a i ≠ 0 := fun i => P.hit c i i.property
    apply (safe_iff (P.conn c) (firstRow_leaders _ h) b).mp
    intro a d i j he hm
    exact hs a d i j he hm
  · intro h a d i j he hm
    have h₁ : ∃ r, M r i ≠ 0 := by
      by_contra! hx
      exact hm (by simp [minor,hx])
    have h₂ : ∃ r, M r j ≠ 0 := by
      by_contra! hx
      exact hm (by simp [minor,hx])
    obtain ⟨c,hi,hj⟩ := P.cover i j he h₁ h₂
    have hcol : ∀ t, ∃ r, P.block c r t ≠ 0 := fun t => P.hit c t t.property
    exact (safe_iff (P.conn c) (firstRow_leaders _ hcol) b).mpr
      (h c) a d ⟨i,hi⟩ ⟨j,hj⟩ he hm

/-- No genuine edge is needed to test the compressed inactive flag. -/
def Components.flag (u : C → K) : Prop :=
  Cold E M u ∨ ∃ c, ∃ a, ∃ i j : P.part c, minor (fun t : P.part c => u t) (P.block c a) i j ≠ 0

theorem inactive_exact (sym : ∀ i j, E i j → E j i) (u : C → K) :
    Hit E M u ↔ P.flag u := by
  classical
  constructor
  · rintro ⟨a,i,j,he,hm⟩
    by_cases hi : ∃ r, M r i ≠ 0
    · by_cases hj : ∃ r, M r j ≠ 0
      · obtain ⟨c,hci,hcj⟩ := P.cover i j he hi hj
        exact Or.inr ⟨c,a,⟨i,hci⟩,⟨j,hcj⟩,hm⟩
      · push Not at hj
        have hn : u j ≠ 0 := fun hz => hm (by simp [minor,hj,hz])
        exact Or.inl ⟨j,i,hj,sym i j he,hi,hn⟩
    · push Not at hi
      have hn : u i ≠ 0 := fun hz => hm (by simp [minor,hi,hz])
      have hj : M a j ≠ 0 := fun hz => hm (by simp [minor,hi,hz])
      exact Or.inl ⟨i,j,hi,he,⟨a,hj⟩,hn⟩
  · rintro (h | ⟨c,a,i,j,hm⟩)
    · exact cold_hit h
    let v := fun t : P.part c => u t
    have hl : ∀ t, ∃ r, P.block c r t ≠ 0 := fun t => P.hit c t t.property
    have hr := firstRow_leaders _ hl
    have ht : Hit (fun i j : P.part c => E i j) (P.block c) v := by
      by_cases rank : TwoRows (P.block c)
      · apply (hit_two (P.conn c) hr rank v).mpr
        by_contra! hz
        exact hm (by change minor v _ _ _ = 0; simp [minor,hz])
      · have ha : ∀ t, P.block c a t ≠ 0 := by
          by_cases hai : P.block c a i = 0
          · have haj : P.block c a j ≠ 0 := fun hj => hm (by simp [minor,hai,hj])
            exact full_support hr rank haj
          · exact full_support hr rank hai
        exact (hit_one (P.conn c) hr ha
          (fun b s t => by by_contra h; exact rank ⟨a,b,s,t,h⟩) v).mpr ⟨i,j,hm⟩
    obtain ⟨b,s,t,hE,hn⟩ := ht
    exact ⟨b,s,t,hE,hn⟩

end Components
end UMP.Shell.Bridge
