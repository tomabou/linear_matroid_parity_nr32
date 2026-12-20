import UMP.ShellLinkRankOne

/-! # Charging the initial installation and all losses in a shrinking contact graph -/

namespace UMP.Connect.Tower

variable {V W : Type}

def Fades (p q : Mask V W) :=
  (∀ e, q.direct e → p.direct e) ∧ (∀ w v, q.star w v → p.star w v)

def mass (G : Graph V W) (order : List W) (p : Mask V W) :=
  (G.direct.filter p.direct).length +
    (order.map fun w => ((G.star w).filter (p.star w)).length).sum

theorem flips_filter {X : Type} (xs : List X) (p q : X → Bool)
    (sub : ∀ x, q x → p x) :
    flips xs p q + (xs.filter q).length = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    unfold flips at *
    have h := sub a
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at h ⊢ <;> omega

theorem changed_mass (G : Graph V W) (order : List W) {p q : Mask V W}
    (h : Fades p q) :
    changed G p q order + mass G order q = mass G order p := by
  have aux :
      (order.map fun w => flips (G.star w) (p.star w) (q.star w)).sum +
      (order.map fun w => ((G.star w).filter (q.star w)).length).sum =
      (order.map fun w => ((G.star w).filter (p.star w)).length).sum := by
    induction order with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons,List.sum_cons]
      have := flips_filter (G.star w) _ _ (h.2 w)
      omega
  unfold changed mass
  have := flips_filter G.direct _ _ h.1
  omega

theorem first_mass (G : Graph V W) (order : List W) (p : Mask V W) :
    changed G (off V W) p order = mass G order p := by
  simp [changed,off,flips,mass]

theorem changes_mass (G : Graph V W) (order : List W)
    {p : Mask V W} {ps : List (Mask V W)} (dec : (p :: ps).Pairwise Fades) :
    changes G order p ps + mass G order (lastMask p ps) = mass G order p := by
  induction ps generalizing p with
  | nil => simp [changes,lastMask]
  | cons q qs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp dec
    rw [changes,lastMask,add_assoc,ih b]
    exact changed_mass G order (a q List.mem_cons_self)

theorem changes_exact (G : Graph V W) (order : List W)
    {p : Mask V W} {ps : List (Mask V W)} (dec : (p :: ps).Pairwise Fades) :
    changes G order (off V W) (p :: ps) + mass G order (lastMask p ps) =
      2*mass G order p := by
  rw [changes,first_mass,add_assoc,changes_mass G order dec,two_mul]

def tickets (G : Graph V W) (order : List W) :=
  G.direct.length + (order.map fun w => (G.star w).length).sum

theorem width_bound (G : Graph V W) (order : List W) (p : Mask V W) :
    mass G order p ≤ tickets G order := by
  unfold mass tickets
  refine Nat.add_le_add (List.length_filter_le _ _) ?_
  induction order with
  | nil => exact le_rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

theorem changes_bound (G : Graph V W) (order : List W) {ps : List (Mask V W)}
    (dec : ps.Pairwise Fades) : changes G order (off V W) ps ≤ 2*tickets G order := by
  cases ps with
  | nil => exact Nat.zero_le _
  | cons p ps =>
    have h := changes_exact G order dec
    have h' := width_bound G order p
    omega

end UMP.Connect.Tower
