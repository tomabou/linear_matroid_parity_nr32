import UMP.HIShellIndexRect
import UMP.HIShellIndexRun
import UMP.ShellChainActive

/-! # Eliminate the inactive parity on the actual finite Schur table -/
namespace UMP.HI.Face.Stair.Layout
open Matrix Shell.Chain Sum
variable {I E F : Type} {n r d : ℕ} {L start tip : I → ℕ} {m : Menu I n}
    [DecidableEq I] [Zero E] [Field F] {B : Table I E F r}

def stage (start : I → ℕ) (d : ℕ) : Coord I E r → ℕ :=
  staticAge Prod.fst (fun p => p.2.1) start (fun _ => 0) d

def height (start : I → ℕ) (d : ℕ) : Cell L m r → ℕ :=
  age Sigma.fst offset start (fun _ => 0) d

def bit (tip : I → ℕ) : Cell L m r → ℕ
  | inl p | inr (inl p) => if offset p % 2 = tip p.1 then 1 else 0
  | inr (inr _) => 1

def Live (start tip : I → ℕ) (d : ℕ) (p : Index L m) : Prop :=
  (d - (start p.1 + offset p) + (if offset p % 2 = tip p.1 then 1 else 0)) % 2 = 1

variable (x : I → Selection n → E)

omit [DecidableEq I] in
theorem eq_height (u : Cell L m r) :
    height start d u =
      age Prod.fst (fun p => p.2.1) start (fun _ => 0) d (locate x u) := by
  rcases u with p|(p|z) <;> rfl

private theorem located_forced (cap : ∀ i, start i + L i ≤ d) (u v : Cell L m r)
    (e : forced Prod.fst (fun p => p.2.1) (locate x u) (locate x v) = true) :
    height start d u + height start d v = d := by
  rcases u with p|(p|z) <;> rcases v with q|(q|w) <;> try contradiction
  obtain ⟨h,k⟩ := of_decide_eq_true e
  change q.1 = p.1 at h
  change offset q + 1 = offset p at k
  have := grades cap p
  change d - (start p.1 + offset p) + (start q.1 + offset q + 1) = d
  rw [h]
  omega

theorem physical_grade (cap : ∀ i, start i + L i ≤ d)
    (grade : Complementary d (stage start d) B) :
    Complementary d (height start d) (table B x L m) := by
  intro u v ne
  simp only [table,full,expanded,submatrix_apply,of_apply] at ne
  split at ne
  · split at ne
    · exact located_forced x cap u v (by assumption)
    · contradiction
  · split at ne
    · split at ne
      · rw [add_comm]
        exact located_forced x cap v u (by assumption)
      · contradiction
    · rw [eq_height x u,eq_height x v,age_keep _ (by assumption),age_keep _ (by assumption)]
      exact grade _ _ ne

theorem physical_bit (bits : ∀ i, tip i ≤ 1)
    (bi : Complementary 1 (exterior tip) B) :
    Complementary 1 (bit tip) (table B x L m) := by
  have eq (u : Cell L m r) : bit tip u = color tip (locate x u) := by
    rcases u with p|(p|z) <;> rfl
  intro u v ne
  rw [eq,eq]
  exact full_bipartite bits bi _ _ ne

variable {J K O : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype O] [DecidableEq O]

/-- Mask the physical scan only. The old minor is arbitrary and the
new part need not be a prefix on its own. -/
theorem live_after (cap : ∀ i, start i + L i ≤ d)
    (bits : ∀ i, tip i ≤ 1) (odd : d % 2 = 1)
    (grade : Complementary d (stage start d) B)
    (bi : Complementary 1 (exterior tip) B)
    (old : O → Cell L m r)
    (before : ((table B x L m).submatrix old old).det ≠ 0)
    (q : J → Index L m) (s : K → Fin r)
    (test : ((residual (table B x L m) old).submatrix (choose q s) (choose q s)).det ≠ 0) :
    ∀ j, Live start tip d (q j) := by
  have hg := (physical_grade x cap grade).after old before
  have hb := (physical_bit x bits bi).after old before
  let enter (j : J) : Cell L m r := inl (q j)
  let leave (j : J) : Cell L m r := inr (inl (q j))
  let src (k : K) : Cell L m r := inr (inr (s k))
  have e : choose q s = Sum.elim enter (Sum.elim leave src) := by
    funext z
    rcases z with j|(j|k) <;> rfl
  rw [e] at test
  have eq (j : J) : height start d (enter j) + height start d (leave j) = d+1 :=
    (grades cap (q j)).2.2.2.2
  refine hg.active_only hb odd enter leave src (fun j => by rw [eq]; omega)
    (fun j => ?_) (fun _ => rfl) test
  have := eq j
  rw [show bit tip (leave j) = bit tip (enter j) from rfl]
  omega

open scoped symmDiff
open Finset

/-- Discarding inactive entries during the scan preserves *all* trial
tests, with the tape and the chosen physical addresses left unchanged. -/
theorem live_trial [Fintype I] {a : ℕ} {g : Fin n → I} {w v : Tape I n}
    {Z W Y : Finset (Fin r)} {s t u : Selection n}
    (cap : ∀ i, start i + L i ≤ 2*a+1)
    (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (bi : Complementary 1 (exterior tip) B)
    (ok : Genuine g L m) (fit : Fits g m w (s ∆ t)) (next : Fits g m v (s ∆ u))
    (old : W ⊆ Z) (sub : Y ⊆ W) (two : (W \ Y).card = 2)
    (keep : Keeps g w v (s ∆ t)) (inc : ∀ i, size g (s ∆ t) i ≤ size g (s ∆ u) i)
    (cost : added g (s ∆ t) (s ∆ u) = 2*a+1)
    (nz : (boundary B x g (size g (s ∆ t)) (Z \ W) (s ∆ t)).det ≠ 0) :
    let M := table B x L m
    let p := used ok fit (Z \ W)
    let q := append ok next (size g (s ∆ t)) (W \ Y)
    Trial B g m x w Z a s t W u Y v ↔
      (∀ j, Live start tip (2*a+1) (advanceIndex ok next (size g (s ∆ t)) j)) ∧
      ((residual M p).submatrix q q).det ≠ 0 := by
  intro M p q
  have e := finite_trial B x ok fit next old sub two keep inc cost nz
  have before : (M.submatrix p p).det ≠ 0 := by
    rw [physical_det]
    exact nz
  exact ⟨fun ht => ⟨live_after x cap bits (by omega) grade bi p before
    (advanceIndex ok next _) (Subtype.val : ↥(W \ Y) → Fin r) (e.mpr ht),e.mpr ht⟩,
    fun h => e.mp h.2⟩

end UMP.HI.Face.Stair.Layout
