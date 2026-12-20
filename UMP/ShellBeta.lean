import UMP.ShellBridge

/-!
# The signed terminal equations under the actual minor-based transition

Theorem `propagate` characterizes every solution of the signed equations
on a graph obtained by adding all transfer minors to the direct bridges.
Its right-hand side uses only the successor summary. In particular it does
not replace a nonzero minor by a nonzero term of its determinant.
-/
namespace UMP.Shell.Beta

open UMP.Restore UMP.Shell.Bridge

variable {K I X R C J : Type*} [Field K]

/-- Coefficients are indexed by the actual lower prefixes. Coefficients
for unavailable prefixes may be padded by zero. -/
def Live (a : I → X → K) (i : I) : Prop := ∃ x, a i x ≠ 0

def Balanced (a : I → X → K) (z : I → K) (i j : I) : Prop :=
  ∀ x, a i x * z j = a j x * z i

def Vanishes (G : I → I → Prop) (a : I → X → K) (z : I → K) : Prop :=
  ∀ i j, G i j → Balanced a z i j

def Keeps (G : I → I → Prop) (a : I → X → K) (b : I → Prop) : Prop :=
  ∀ i j, G i j → Live a i → Live a j → b i = b j

def Flag (G : I → I → Prop) (a : I → X → K) (i : I) : Prop :=
  ∃ j, G i j ∧ Live a j

def Summary (a : I → X → K) (z : I → K) (color : (I → Prop) → Prop)
    (flag : I → Prop) : Prop :=
  (∀ i, ¬Live a i → flag i → z i = 0) ∧
  ∀ i j, Live a i → Live a j →
    (∀ b : I → Prop, color b → b i = b j) → Balanced a z i j

variable {a : I → X → K} {z : I → K} {i j k : I}

theorem Balanced.symm (h : Balanced a z i j) : Balanced a z j i :=
  fun x => (h x).symm

theorem Balanced.zero (h : Balanced a z i j) (hj : Live a j) (hz : z j = 0) :
    z i = 0 := by
  obtain ⟨x,hx⟩ := hj
  have he := (h x).symm
  rw [hz,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hx

theorem Balanced.trans (h : Balanced a z i j) (h' : Balanced a z j k)
    (hj : Live a j) : Balanced a z i k := by
  intro x
  by_cases hz : z j = 0
  · rw [h.zero hj hz,h'.symm.zero hj hz,mul_zero,mul_zero]
  · apply mul_left_cancel₀ hz
    calc
      z j * (a i x * z k) = (a i x * z j) * z k := by ring
      _ = (a j x * z i) * z k := by rw [h x]
      _ = (a j x * z k) * z i := by ring
      _ = (a k x * z j) * z i := by rw [h' x]
      _ = z j * (a k x * z i) := by ring

/-- Exactly the data needed about the graph in (4.4). -/
theorem summarize {G : I → I → Prop} (sym : ∀ i j, G i j → G j i) :
    Vanishes G a z ↔ Summary a z (Keeps G a) (Flag G a) := by
  constructor
  · intro h
    constructor
    · rintro i hi ⟨j,he,x,hx⟩
      have hh := (h i j he x).symm
      rw [show a i x = 0 by by_contra hn; exact hi ⟨x,hn⟩,zero_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hx
    · intro i j _ _ same
      have hc : Keeps G a (Balanced a z i) := by
        intro r s hrs hr hs
        exact propext ⟨fun hir => hir.trans (h r s hrs) hr,
          fun his => his.trans (h r s hrs).symm hs⟩
      exact (same _ hc).mp (fun _ => rfl)
  · rintro ⟨hz,hb⟩ i j he
    by_cases hi : Live a i
    · by_cases hj : Live a j
      · exact hb i j hi hj (fun _ h => h i j he hi hj)
      · intro x
        rw [hz j hj ⟨i,sym i j he,hi⟩,show a j x = 0 by
          by_contra hn; exact hj ⟨x,hn⟩,mul_zero,zero_mul]
    · intro x
      rw [show a i x = 0 by by_contra hn; exact hi ⟨x,hn⟩,zero_mul]
      by_cases hj : Live a j
      · rw [hz i hi ⟨j,he,hj⟩,mul_zero]
      · rw [show a j x = 0 by by_contra hn; exact hj ⟨x,hn⟩,zero_mul]

/-- The real transfer, including all identity and ordinary numerical rows.
Several different r may map to the same owner. Diagonal loops are harmless. -/
def Lift (E : C → C → Prop) (M : R → C → K) (owner : R → I) (i j : I) : Prop :=
  ∃ r s v w, owner r = i ∧ owner s = j ∧ E v w ∧ minor (M r) (M s) v w ≠ 0

def Plus (G : I → I → Prop) (E : C → C → Prop) (M : R → C → K) (owner : R → I)
    (i j : I) : Prop := G i j ∨ Lift E M owner i j

def restrict (M : R → C → K) (owner : R → I) (a : I → X → K) :
    {r // Live a (owner r)} → C → K := fun r => M r.val

variable {G : I → I → Prop} {E : C → C → Prop} {M : R → C → K} {owner : R → I}

theorem plus_symm (sym : ∀ i j, G i j → G j i) :
    ∀ i j, Plus G E M owner i j → Plus G E M owner j i := by
  rintro i j (h | ⟨r,s,v,w,hi,hj,he,hm⟩)
  · exact Or.inl (sym i j h)
  · exact Or.inr ⟨s,r,v,w,hj,hi,he,by rw [minor_swap]; exact neg_ne_zero.mpr hm⟩

theorem plus_keeps (b : I → Prop) : Keeps (Plus G E M owner) a b ↔
    Keeps G a b ∧ Safe E (restrict M owner a) (fun r => b (owner r.val)) := by
  constructor
  · intro h
    refine ⟨fun i j he => h i j (Or.inl he), ?_⟩
    intro r s v w he hm
    exact h _ _ (Or.inr ⟨r.val,s.val,v,w,rfl,rfl,he,hm⟩) r.property s.property
  · rintro ⟨hd,hp⟩ i j (he | ⟨r,s,v,w,rfl,rfl,he,hm⟩) hi hj
    · exact hd i j he hi hj
    · exact hp ⟨r,hi⟩ ⟨s,hj⟩ v w he hm

theorem plus_flag : Flag (Plus G E M owner) a i ↔
    Flag G a i ∨ ∃ r, owner r = i ∧ Hit E (restrict M owner a) (M r) := by
  constructor
  · rintro ⟨j,(he | ⟨r,s,v,w,hi,rfl,he,hm⟩),hj⟩
    · exact Or.inl ⟨j,he,hj⟩
    · exact Or.inr ⟨r,hi,⟨s,hj⟩,v,w,he,hm⟩
  · rintro (⟨j,he,hj⟩ | ⟨r,hi,s,v,w,he,hm⟩)
    · exact ⟨j,Or.inl he,hj⟩
    · exact ⟨owner s.val,Or.inr ⟨r,s.val,v,w,hi,rfl,he,hm⟩,s.property⟩

/-- Equivalence under one step of the actual two-by-two minor transition.
Only hub supports/ranks and inactive-to-active flags are used on the right. -/
theorem propagate [Fintype R] [LinearOrder R]
    (sym : ∀ i j, G i j → G j i) (se : ∀ i j, E i j → E j i)
    (P : Components E (restrict M owner a) J) (z : I → K) :
    Vanishes (Plus G E M owner) a z ↔
      Summary a z (fun b => Keeps G a b ∧
        ∀ c, HubSafe (P.block c) (fun r => b (owner r.val)))
        (fun i => Flag G a i ∨ ∃ r, owner r = i ∧ P.flag (M r)) := by
  classical
  rw [summarize (plus_symm sym)]
  have he : Keeps (Plus G E M owner) a = (fun b => Keeps G a b ∧
      ∀ c, HubSafe (P.block c) (fun r => b (owner r.val))) := by
    funext b
    exact propext ((plus_keeps b).trans (and_congr_right' (active_exact P _)))
  have hf : Flag (Plus G E M owner) a = (fun i => Flag G a i ∨
      ∃ r, owner r = i ∧ P.flag (M r)) := by
    funext i
    apply propext
    rw [plus_flag]
    exact or_congr Iff.rfl (exists_congr (fun r =>
      and_congr_right' (inactive_exact P se (M r))))
  rw [he,hf]

section Actual

variable {V T : Type*} [AddCommGroup V] [Module K V]

/-- Equality for all true prefixes iff equality on their published basis.
This includes the case of cancellation between the two assignments. -/
theorem actual_ratio {w : Finset T → V} {p f : ℕ} {P : Finset T}
    (A B : V →ₗ[K] K) (a b : K) (dir : R → V)
    (sp : Submodule.span K (Set.range dir) = W K w p f P) :
    (∀ Q, P ⊆ Q → p + Q.card = f → A (w Q) * b = B (w Q) * a) ↔
      ∀ r, A (dir r) * b = B (dir r) * a := by
  let z := b • A - a • B
  have he (v : V) : z v = 0 ↔ A v * b = B v * a := by
    simp only [z,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_zero,
      mul_comm b,mul_comm a]
  have hh := arrival_iff z dir sp
  constructor
  · intro h r
    apply (he _).mp
    by_contra hn
    obtain ⟨Q,hQ,hf,hv⟩ := hh.mpr ⟨r,hn⟩
    exact hv ((he _).mpr (h Q hQ hf))
  · intro h Q hQ hf
    apply (he _).mp
    by_contra hn
    obtain ⟨r,hr⟩ := hh.mp ⟨Q,hQ,hf,hn⟩
    exact hr ((he _).mpr (h r))

end Actual
end UMP.Shell.Beta
