import UMP.HICutContractMask
import UMP.ShellBorderFamily

/-!
# A partition of a masked minor into two sets of slots

A list of walls can contain nested walls. Only a pairwise disjoint family
needs physical slots. For each wall, order the surplus side using one
distinguished slot and a copy of the deficient side. Exteriors are
precisely those original slots that do not belong to any selected wall.
-/

namespace UMP.Shell.Border.Cuts
open UMP.Shell.Contact Matrix Finset Sum

variable {V I T : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] (G : I → Gate V) (u v : T → V)

abbrev Small (i : I) := ↥((G i).row v u)
abbrev Large (i : I) := ↥((G i).row u v)
abbrev Ext := {x : T ⊕ T // ∀ i, Sum.elim u v x ∉ (G i).H}

def big (i : I) (x : Large G u v i) : T ⊕ T :=
  if (G i).b then inl x.val else inr x.val

def small (i : I) (x : Small G u v i) : T ⊕ T :=
  if (G i).b then inr x.val else inl x.val

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem big_in (i : I) (x : Large G u v i) :
    Sum.elim u v (big G u v i x) ∈ (G i).H := by
  have h := (mem_filter.mp x.property).2
  unfold big
  split <;> rename_i e <;> simpa [axis,e] using h

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem small_in (i : I) (x : Small G u v i) :
    Sum.elim u v (small G u v i x) ∈ (G i).H := by
  have h := (mem_filter.mp x.property).2
  unfold small
  split <;> rename_i e <;> simpa [axis,e] using h

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem split_cover (i : I) (x : T ⊕ T) (m : Sum.elim u v x ∈ (G i).H) :
    (∃ k, big G u v i k = x) ∨ (∃ k, small G u v i k = x) := by
  cases x with
  | inl k =>
    cases b : (G i).b
    · right
      exact ⟨⟨k, by simpa [Gate.row,slots,axis,b] using m⟩,by simp [small,b]⟩
    · left
      exact ⟨⟨k, by simpa [Gate.row,slots,axis,b] using m⟩,by simp [big,b]⟩
  | inr k =>
    cases b : (G i).b
    · left
      exact ⟨⟨k, by simpa [Gate.row,slots,axis,b] using m⟩,by simp [big,b]⟩
    · right
      exact ⟨⟨k, by simpa [Gate.row,slots,axis,b] using m⟩,by simp [small,b]⟩

variable {G u v}
noncomputable def expand (h : ∀ i, (G i).Balanced u v) (i : I) :
    Option (Small G u v i) ≃ Large G u v i :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe]
    exact (h i).symm)

noncomputable def left (h : ∀ i, (G i).Balanced u v) :
    Rows (Small G u v) (Ext G u v) → T ⊕ T :=
  Sum.elim (fun ij => big G u v ij.1 (expand h ij.1 ij.2)) Subtype.val

def right : Sigma (Small G u v) → T ⊕ T := fun ij => small G u v ij.1 ij.2

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem split_bijective (h : ∀ i, (G i).Balanced u v)
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H) :
    Function.Bijective (Sum.elim (left h) (right (G := G) (u := u) (v := v))) := by
  have one (i j : I) {x y : T ⊕ T}
      (hx : Sum.elim u v x ∈ (G i).H) (hy : Sum.elim u v y ∈ (G j).H)
      (e : x = y) : i = j := by
    subst y
    exact of_not_not fun ne => disjoint_left.mp (sep i j ne) hx hy
  have inj {p q : Rows (Small G u v) (Ext G u v) ⊕ Sigma (Small G u v)}
      (eq : Sum.elim (left h) right p = Sum.elim (left h) right q) : p = q := by
    rcases p with (⟨i,x⟩|e)|⟨i,x⟩ <;> rcases q with (⟨j,y⟩|f)|⟨j,y⟩ <;>
      simp only [left,right,Sum.elim_inl,Sum.elim_inr] at eq
    · obtain rfl := one i j (big_in _ _ _ _ _) (big_in _ _ _ _ _) eq
      have step : expand h i x = expand h i y := by
        apply Subtype.ext
        unfold big at eq
        split at eq <;> simpa using eq
      rw [(expand h i).injective step]
    · exact (f.property i (eq ▸ big_in G u v i (expand h i x))).elim
    · obtain rfl := one i j (big_in _ _ _ _ _) (small_in _ _ _ _ _) eq
      cases b : (G i).b <;> simp [big,small,b] at eq
    · exact (e.property j (eq.symm ▸ big_in G u v j (expand h j y))).elim
    · rw [Subtype.ext eq]
    · exact (e.property j (eq.symm ▸ small_in G u v j y)).elim
    · obtain rfl := one i j (small_in _ _ _ _ _) (big_in _ _ _ _ _) eq
      cases b : (G i).b <;> simp [big,small,b] at eq
    · exact (f.property i (eq ▸ small_in G u v i x)).elim
    · obtain rfl := one i j (small_in _ _ _ _ _) (small_in _ _ _ _ _) eq
      have step : x = y := by
        apply Subtype.ext
        unfold small at eq
        split at eq <;> simpa using eq
      rw [step]
  refine ⟨fun _ _ e => inj e,?_⟩
  intro z
  by_cases hz : ∀ i, Sum.elim u v z ∉ (G i).H
  · exact ⟨inl (inr ⟨z,hz⟩),rfl⟩
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  rcases split_cover G u v i z hi with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact ⟨inl (inl ⟨i,(expand h i).symm k⟩),congrArg (big G u v i) ((expand h i).apply_symm_apply k)⟩
  · exact ⟨inr ⟨i,k⟩,rfl⟩

end UMP.Shell.Border.Cuts
