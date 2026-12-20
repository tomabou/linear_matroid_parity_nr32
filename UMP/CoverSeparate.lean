import UMP.CoverSeparateCore
import UMP.CoverVerify

/-!
# Discover row blocks and certify optimality

Delete the guarded rows. A pair whose remaining columns are dependent
is already covered. Every other pair joins all rows in the union of the
two remaining supports. The row components give an upper bound by the
mixed block certificate. The Boolean test computes just the sizes of the
components, with one division by two per block.
-/

namespace UMP.Cover.Separate

open Augment Dictionary Blocks Module Finset

def capacity {X : Type} (P : List (List X)) : ℕ :=
  (P.map fun B => B.length / 2).sum

theorem capacity_bound {X : Type} [DecidableEq X] (P : List (List X)) :
    (∑ i : Fin P.length, (P.get i).toFinset.card / 2) ≤ capacity P := by
  refine le_trans (b := ∑ i : Fin P.length, (P.get i).length / 2)
    (Finset.sum_le_sum (fun i _ => Nat.div_le_div_right (List.toFinset_card_le _))) ?_
  let k := fun B : List X => B.length / 2
  change ∑ i : Fin P.length, (k ∘ P.get) i ≤ (P.map k).sum
  rw [← List.sum_ofFn,← List.map_ofFn,List.ofFn_get]

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {A : PairMatrix F r n}
    {s : Selection n} {Z : Finset (Fin r)}
    (M : Matrix (Index s Z) (Fin n × Bool) F) (R : Blocks.Rows s Z)

def support (j : Fin n) (x : Index s Z) : Bool :=
  decide (x ∉ R ∧ (M x (j,false) ≠ 0 ∨ M x (j,true) ≠ 0))

def remaining : List (Fin n) :=
  (List.finRange n).filter fun j => !(hit M R j)

def generate : List (List (Index s Z)) :=
  components (support M R) (Blocks.order s Z) (remaining M R)

theorem generate_perm : (generate M R).flatten.Perm (Blocks.order s Z) :=
  components_perm _ _ _

theorem generate_refines {Y : Type} (c : Index s Z → Y)
    (hc : ∀ j, hit M R j = false → ∀ x, support M R j x = true →
      ∀ y, support M R j y = true → c x = c y) :
    Uniform c (generate M R) := by
  refine components_refine _ _ _ _ ?_
  intro j hj
  apply hc
  simpa [remaining] using hj

theorem generate_covers (h : Completed A s Z) (R : Blocks.Rows s Z) (j : Fin n) :
    Hits A (spanRows h R) j ∨ ∃ B ∈ generate (fundamental h) R, ∀ b : Bool,
      (fun x => A x (j,b)) ∈ spanRows h B.toFinset ⊔ spanRows h R := by
  by_cases hj : hit (fundamental h) R j
  · exact Or.inl (hit_sound h R j hj)
  have hm : j ∈ remaining (fundamental h) R := by simp [remaining,hj]
  obtain ⟨B,hB,hp⟩ := components_cover (support (fundamental h) R)
    (Blocks.order s Z) Blocks.order_full _ j hm
  refine Or.inr ⟨B,hB,fun b => mem_block h R _ (j,b) ?_⟩
  intro x hx hxb
  by_contra hn
  apply hxb
  apply List.mem_toFinset.mpr
  apply hp
  cases b <;> simp [support,hx,hn]

theorem upper (h : Completed A s Z) (R : Blocks.Rows s Z) {t : Selection n}
    (ht : Independent A t) : t.card ≤ R.card + capacity (generate (fundamental h) R) := by
  let P := generate (fundamental h) R
  let V := fun i => spanRows h (P.get i).toFinset
  have hc (j : Fin n) : Hits A (spanRows h R) j ∨ ∃ i ∈ univ, ∀ b : Bool,
      (fun x => A x (j,b)) ∈ V i ⊔ spanRows h R := by
    rcases generate_covers h R j with hj|⟨B,hB,hb⟩
    · exact Or.inl hj
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hB
    exact Or.inr ⟨i,mem_univ i,hb⟩
  have hb := blocks_bound (spanRows h R) V univ hc ht
  simp only [V,rank_rows] at hb
  exact hb.trans (Nat.add_le_add_left (capacity_bound P) _)

def test : Bool := decide (R.card + capacity (generate M R) ≤ s.card)

theorem optimal (h : Completed A s Z) (R : Blocks.Rows s Z) (ok : test (fundamental h) R) :
    Optimal A s :=
  ⟨h.independent,fun _ ht => (upper h R ht).trans (of_decide_eq_true ok)⟩

def certify (A : PairMatrix F r n) (s : Selection n) : Bool :=
  decide ((sweep A s).chosen = s) && test (table A s) ∅

theorem certify_optimal (A : PairMatrix F r n) (s : Selection n) (ok : certify A s) :
    Optimal A s := by
  rw [certify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨eq,hc⟩ := ok
  have h := complete A s eq
  rw [table_eq A s h] at hc
  exact optimal h ∅ hc

end UMP.Cover.Separate
