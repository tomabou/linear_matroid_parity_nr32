import UMP.WallBandsLive

/-! # A thinning sweep over physical grades

This reference version computes the support lists from a dense panel.
At no point does the edge transition construct all pairs or consult the
unthinned tail graph. The latter appears only in the comparison theorem.
-/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a : Position m → ℕ} {h p f top : ℕ}

local instance : Hashable (Position m) where
  hash
    | .inl i => hash (2*i.val)
    | .inr (.inl i) => hash (2*i.val+1)
    | .inr (.inr false) => hash (2*m)
    | .inr (.inr true) => hash (2*m+1)

theorem allPositions (x : Position m) : x ∈ positions m := by
  rcases x with i|i|(_|_) <;> simp [positions,anchor,test]

theorem distinct (m : ℕ) : (positions m).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange m).map Sum.inl_injective,?_,?_⟩
  · refine List.nodup_append.mpr ⟨(List.nodup_finRange m).map
      (fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)),by simp [anchor,test],?_⟩
    simp [anchor,test]
  · simp [anchor,test]

def singles (m : ℕ) : Groups (Position m) (Position m) := ⟨id,id,fun _ => rfl⟩

section
variable (M a h p f)

def keep (y : Position m) : Option (ActiveRows (marks M a h p (f+1)) id) :=
  if q : active M a h p (f+1) y then some ⟨y,(active_iff _).mp q⟩ else none

theorem keep_iff (y : Position m) (u : ActiveRows (marks M a h p (f+1)) id) :
    keep M a h p f y = some u ↔ y = u.val := by
  have yes := (active_iff _).mpr (show Live (marks M a h p (f+1)) u.val from u.property)
  by_cases eq : y = u.val
  · subst y; simp [keep,yes]
  · simp [keep,eq,Subtype.ext_iff]

def columns (x : Position m) :=
  ((positions m).filter (fun y => decide (panel M a h f y x ≠ 0))).filterMap (keep M a h p f)

def rows (y : Position m) :=
  (positions m).filter fun x => decide (panel M a h f y x ≠ 0)

theorem supports :
    Supports (Beta.restrict (panel M a h f) id (marks M a h p (f+1))) (columns M a h p f) := by
  constructor
  · intro x
    apply List.Nodup.filterMap _ ((distinct m).filter _)
    intro i j u hi hj
    exact ((keep_iff M a h p f i u).mp hi).trans ((keep_iff M a h p f j u).mp hj).symm
  · intro x y
    change y ∈ columns M a h p f x ↔ panel M a h f y.val x ≠ 0
    simp only [columns,List.mem_filterMap,List.mem_filter,allPositions,true_and,
      decide_eq_true_eq,keep_iff,exists_eq_right]

def advance (l : List (Position m × Position m)) :=
  let D := columns M a h p f
  let b := marks M a h p (f+1)
  let s := Planner.thin D l
  let e := s.state.es.map Prod.swap
  let o := Twins.run (singles m) (active M a h p (f+1)) [] (panel M a h f) b D e
    (rows M a h f) (positions m)
  (s.pinnedPops+s.freePops,o.1,o.2)

def pass : ℕ → List (Position m × Position m)
  | 0 => center a h
  | i+1 => Twins.pairs (advance M a h p (h+1+i) (pass i)).2.2

def solve := pass M a h p (f-(h+1))

end

theorem advance_spec (L : Layout a swap (anchor _) (test _) h p top)
    (tight : Complementary (2*h+1) a M) (high : h < f) (cap : f+1 ≤ top)
    (l : List (Position m × Position m))
    (prior : Preserves (marks M a h p f) (tree l) (tails M a h f)) :
    let o := advance M a h p f l
    Preserves (marks M a h p (f+1)) (tree (Twins.pairs o.2.2)) (tails M a h (f+1)) ∧
    o.1 ≤ 2*l.length ∧
    o.2.1 ≤ 3*(positions m).length + 5*nnz (positions m) (columns M a h p f) +
      6*nnz (positions m) (rows M a h f) ∧
    o.2.2.length ≤ o.2.1 + (positions m).length ∧
    ∀ z ∈ oriented o.2.2, tree l z.x z.y ∧ minor M (swap z.i) (swap z.j) z.x z.y ≠ 0 := by
  let D := columns M a h p f
  let t := Planner.thin D l
  let e := t.state.es.map Prod.swap
  let b := marks M a h p (f+1)
  obtain ⟨cover,nd,sub,cost⟩ := thin_cover (supports M a h p f)
    (aligned L tight high cap) prior (fun _ _ q => tails_symm q)
  have unique : ∀ i, (rows M a h f i).Nodup := fun i => (distinct m).filter _
  have hit : ∀ i x, x ∈ rows M a h f i ↔ panel M a h f i x ≠ 0 := by
    simp [rows,allPositions]
  obtain ⟨kept,_,valid,c,size⟩ := Twins.run_spec (M := panel M a h f)
    (g := singles m) (owner := id) (a := b) (extra := [])
    (fun _ => rfl) (fun u ne => (ne rfl).elim) active_iff
    (fun _ => Iff.rfl) (supports M a h p f) cover nd unique hit
    (fun i _ => allPositions i) (fun i => allPositions i) []
  have len : e.length ≤ (positions m).length := size_of_nodup allPositions nd
  rw [advance_iff tight high (cap.trans (L.cap.trans (Nat.sub_le _ _)))]
  refine ⟨kept,cost,c.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ len) le_rfl) le_rfl),size,?_⟩
  intro z mz
  obtain ⟨edge,nz⟩ := oriented_valid valid z mz
  refine ⟨sub _ _ edge,?_⟩
  rw [panel,panel] at nz
  split_ifs at nz
  · exact nz
  all_goals simp [UMP.Restore.minor] at nz

theorem pass_spec (L : Layout a swap (anchor _) (test _) h p top)
    (tight : Complementary (2*h+1) a M) (i : ℕ) (cap : h+1+i ≤ top) :
    Preserves (marks M a h p (h+1+i)) (tree (pass M a h p i)) (tails M a h (h+1+i)) := by
  induction i with
  | zero =>
    rw [pass,Nat.add_zero,show tree (center a h) = tails M a h (h+1) by
      funext x y; exact propext center_iff]
    exact ⟨fun _ _ e => e,fun _ k => k,fun _ _ e => e⟩
  | succ i ih =>
    rw [pass,← Nat.add_assoc]
    exact (advance_spec (f := h+1+i) L tight (by omega) cap _ (ih (by omega))).1

theorem solve_spec (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f) :
    Preserves (marks M a h p f) (tree (solve M a h p f)) (tree (linksAt M a h f)) := by
  rw [edges_eq tight high (L.cap.trans (Nat.sub_le _ _))]
  have eq : h+1+(f-(h+1)) = f := by omega
  have ok := pass_spec L tight (f-(h+1)) eq.le
  rwa [eq] at ok

end UMP.Shell.Chain.Probe.Sweep
