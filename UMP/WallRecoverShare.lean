import UMP.WallHighGraph

/-! # The probe grade can be moved without changing physical predecessors

At zero test the probe has an identically zero row and column. The
forward pass never retains it. For every upper terminal the probe has
grade at most the middle, hence cannot occur in the backward pass. These
are ordered list equalities, including the chosen predecessor, not just
reachability equivalences. -/
namespace UMP.Shell.Chain.Probe

variable {m h : ℕ} {F : Type} [Field F] [DecidableEq F]
    {M : Matrix (Position m) (Position m) F}
    {a g : Position m → ℕ}

theorem same_forward (agree : ∀ x, x ≠ test _ → a x = g x)
    (row : ∀ x, M (test _) x = 0) (col : ∀ x, M x (test _) = 0)
    (p n : ℕ) :
    forward M a (indexed a) p n = forward M g (indexed g) p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forward,forward,ih]
    let old := (forward M g (indexed g) p n).now.map Prod.fst
    let ok := fun (x u : Position m) => decide (g u = p+n ∧ M u (swap x) ≠ 0)
    have e : (fun x u => decide (a u = p+n ∧ M u (swap x) ≠ 0)) = ok := by
      funext x u
      dsimp [ok]
      by_cases hu : u = test _
      · simp [hu,row]
      · rw [agree u hu]
    have eq (xs : List (Position m)) :
        links (xs.filter fun x => a x == p+n+1) old ok =
        links (xs.filter fun x => g x == p+n+1) old ok := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        unfold links at ih ⊢
        by_cases hx : x = test _
        · have no : old.find? (ok x) = none := by
            apply List.find?_eq_none.mpr
            intro u _
            simp [ok,hx,show swap (test (Fin m)) = test _ from rfl,col]
          simp only [List.filter_cons]
          split <;> split <;> simp only [List.filterMap_cons,no,Option.map_none,ih]
        · simp only [List.filter_cons,agree x hx]
          split <;> simp only [List.filterMap_cons,ih]
    rw [e]
    exact congrArg (fun rows => Tape.mk rows ((forward M g (indexed g) p n).history))
      (eq (positions m))

omit [DecidableEq F] [Field F] in
theorem same_indexed_high (agree : ∀ x, x ≠ test _ → a x = g x)
    (al : a (test _) ≤ h) (gl : g (test _) ≤ h) {b : ℕ} (hb : h < b) :
    indexed a b = indexed g b := by
  have eq : (fun x => a x == b) = (fun x => g x == b) := by
    funext x
    by_cases ht : x = test _
    · simp [ht,show a (test _) ≠ b by omega,show g (test _) ≠ b by omega]
    · rw [agree x ht]
  rw [indexed,indexed,eq]

theorem same_backward (agree : ∀ x, x ≠ test _ → a x = g x)
    (al : a (test _) ≤ h) (gl : g (test _) ≤ h)
    (row : ∀ x, M (test _) x = 0) (n : ℕ) :
    backward M a (indexed a) h n = backward M g (indexed g) h n := by
  induction n with
  | zero =>
    rw [backward,backward,rear,rear,same_indexed_high agree al gl (by omega)]
  | succ n ih =>
    let b := h-(n+1)
    have e : (fun (e d : Joint (Fin m)) =>
        decide (a (swap e.1) = b+1 ∧ a (swap e.2) = b+1 ∧
          minor M (swap e.1) (swap e.2) d.1 d.2 ≠ 0)) =
        fun e d => decide (g (swap e.1) = b+1 ∧ g (swap e.2) = b+1 ∧
          minor M (swap e.1) (swap e.2) d.1 d.2 ≠ 0) := by
      funext x d
      by_cases e1 : swap x.1 = test _
      · simp [e1,minor,row]
      by_cases e2 : swap x.2 = test _
      · simp [e2,minor,row]
      rw [agree _ e1,agree _ e2]
    have idx := same_indexed_high agree al gl (b := 2*h+1-b) (by dsimp [b]; omega)
    dsimp only [b] at e idx
    simp only [backward,ih,e,idx]

end UMP.Shell.Chain.Probe
