import UMP.CoverBlocks
import UMP.StoredFast
import UMP.RankTest

/-!
# Verify a mixed certificate from the input matrix

The candidate need not be a prefix of the solver trace. Its rows are
named by the selected endpoints and the surviving singleton labels
found by a sweep over that candidate in increasing label order.
-/
namespace UMP.Cover.Blocks
open Augment Dictionary Finset

variable {F ι : Type} [Field F] [DecidableEq F] {r n : ℕ}
    (A : PairMatrix F r n) (s : Selection n)

def sweep := Stored.sweep (s.sort (· ≤ ·)) ∅ univ (Stored.build A)

def active := (sweep A s).active

def table :=
  Stored.unpack (Stored.exchange s (active A s) (Stored.pack (Three.input A)))

theorem complete (ok : (sweep A s).chosen = s) : Completed A s (active A s) := by
  have h := UnitPhase.pivots_prefix (s.sort (· ≤ ·)) (UnitPhase.start_valid A)
    (empty_subset s) (by simp)
  obtain ⟨g,_⟩ := h.2.2
  unfold sweep at ok
  rw [Stored.sweep_eq, Stored.read_build] at ok
  unfold active sweep
  rw [Stored.sweep_eq,Stored.read_build]
  rwa [ok] at g

theorem table_eq (h : Completed A s (active A s)) : table A s = fundamental h := by
  rw [table,Stored.exchange_eq,Stored.unpack_pack,Three.input_eq]
  exact Panels.Exec.restoreOrdered_spec (initial A) h (subset_univ _)

def verify (R : Rows s (active A s)) (B : ι → Rows s (active A s)) (I : Finset ι) :=
  decide ((sweep A s).chosen = s) && check (table A s) R B I

theorem verify_optimal (R : Rows s (active A s)) (B : ι → Rows s (active A s))
    (I : Finset ι) (hv : verify A s R B I) : Optimal A s := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨eq,hc⟩ := hv
  have h := complete A s eq
  rw [table_eq A s h] at hc
  exact optimal h R B I hc

end UMP.Cover.Blocks
