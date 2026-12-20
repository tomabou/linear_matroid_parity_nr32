import UMP.ShellLiveSkeleton
import UMP.RootScan

/-! # Running the numerical root scan only on the uncompressed forest witnesses -/

namespace UMP.Connect.Tower

open UMP.Shell.Bridge UMP.Restore
variable {V W R K B : Type} [Field K] [DecidableEq K] [Fintype R] [Fintype W]
    [DecidableEq V] {G : Graph V W} {M : R → V ⊕ W → K} {s : Index V}
    {order : List W}

theorem skeleton_safe (h : Maintains (G.restrict (selected M)) s)
    (all : ∀ w, w ∈ order) (color : R → B) :
    Safe G.Adj M color ↔ Safe (listed s (G.restrict (selected M)) order) M color := by
  let := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  let t := G.restrict (selected M)
  have eq : active (listed s t order) M = listed s t order := by
    funext x y
    apply propext
    refine ⟨And.left,fun hx => ?_⟩
    have live := (Graph.restrict_adj G (selected M) x y).mp (real_edge hx)
    simp only [selected,decide_eq_true_iff] at live
    exact ⟨hx,live.2⟩
  have thin : Names (active (listed s t order) M) (s.name t) := by
    rw [eq]
    exact skeleton_names h all
  exact (Connect.active_exact h color).trans (UMP.Shell.Bridge.active_exact thin.parts color).symm

variable [DecidableEq B]

def pick (M : R → V ⊕ W → K) (rows : List R) (color : R → B) :
    List (Contact V W) → Option (Contact V W × R × R)
  | [] => none
  | e :: t =>
    match Root.scan rows (fun i => M i e.1) (fun i => M i e.2) color with
    | some a => some (e,a)
    | none => pick M rows color t

def PickSpec (E : V ⊕ W → V ⊕ W → Prop) (M : R → V ⊕ W → K) (color : R → B) :
    Option (Contact V W × R × R) → Prop
  | none => Safe E M color
  | some (e,i,j) => E e.1 e.2 ∧ minor (M i) (M j) e.1 e.2 ≠ 0 ∧ color i ≠ color j

omit [Fintype R] [Fintype W] [DecidableEq V] in
theorem pick_spec (rows : List R) (cover : ∀ r, r ∈ rows) (color : R → B)
    (es : List (Contact V W)) :
    PickSpec (fun a b => (a,b) ∈ es) M color (pick M rows color es) := by
  have eq (x y : V ⊕ W) (i j : R) :
      Root.Cross (fun r => M r x) (fun r => M r y) i j ↔
        minor (M i) (M j) x y ≠ 0 := by
    rw [Root.Cross,minor,mul_comm (M i y),sub_ne_zero]
  induction es with
  | nil =>
    intro i j a b m
    contradiction
  | cons e es ih =>
    have hs := Root.scan_spec rows cover (fun r => M r e.1) (fun r => M r e.2) color
    rw [pick]
    split
    · next a hp =>
      rw [hp] at hs
      rcases a with ⟨i,j⟩
      exact ⟨List.mem_cons_self,(eq _ _ _ _).mp hs.1,hs.2⟩
    · next hp =>
      rw [hp] at hs
      cases h : pick M rows color es with
      | none =>
        rw [h] at ih
        intro i j x y m ne
        rcases List.mem_cons.mp m with HE|t
        · cases HE
          by_contra bad
          exact hs ⟨i,j,(eq _ _ _ _).mpr ne,bad⟩
        · exact ih i j x y t ne
      | some p =>
        rw [h] at ih
        rcases p with ⟨e,i,j⟩
        exact ⟨List.mem_cons_of_mem _ ih.1,ih.2⟩

def findMinor (s : Index V) (G : Graph V W) (order : List W) (M : R → V ⊕ W → K)
    (rows : List R) (color : R → B) :=
  pick M rows color (skeleton s (G.restrict (selected M)) order)

theorem find_spec (h : Maintains (G.restrict (selected M)) s)
    (all : ∀ w, w ∈ order) (rows : List R) (cover : ∀ r, r ∈ rows) (color : R → B) :
    PickSpec G.Adj M color (findMinor s G order M rows color) := by
  have p := pick_spec (M := M) rows cover color (skeleton s (G.restrict (selected M)) order)
  unfold findMinor
  cases e : pick M rows color (skeleton s (G.restrict (selected M)) order) with
  | none =>
    rw [e] at p
    exact (skeleton_safe h all color).mpr p
  | some r =>
    rw [e] at p
    rcases r with ⟨a,i,j⟩
    exact ⟨((Graph.restrict_adj G _ _ _).mp (real_edge p.1)).1,p.2⟩

end UMP.Connect.Tower
