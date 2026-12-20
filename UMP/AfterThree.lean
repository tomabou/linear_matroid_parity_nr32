import UMP.Main

/-!
# Consequences of having exhausted changes of length one and three

The remaining number of gains is at most the minimum of three integral
bounds. In particular the length-one and length-three searches alone
suffice when there are at most five rows, or at most four pairs.
-/

namespace UMP.AfterThree

open Dictionary Finset
open scoped symmDiff
variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
  {s t : Selection n} {k : ℕ}

def allowance (r : ℕ) (s : Selection n) := min (r/6) (min (n/5) (s.card / 2))

def Exhausted (A : PairMatrix F r n) (s : Selection n) :=
  Independent A s ∧ ∀ t, Gain A s t → 5 ≤ distance s t

theorem limit (hs : Exhausted A s) (ht : Independent A t) :
    t.card ≤ s.card + allowance r s := by
  by_cases lt : s.card < t.card
  · have h : ¬Optimal A s := fun ho => lt.not_ge (ho.2 _ ht)
    obtain ⟨u,hu⟩ := not_not.mp (mt (optimal_iff_no_gain hs.1).mpr h)
    obtain ⟨v,hv,_⟩ := nearest hu
    have hn : distance s t ≤ n := by
      rw [distance_card]
      simpa using card_le_univ (s ∆ t)
    have hd := (Nat.mul_le_mul_left (t.card-s.card) (hs.2 v hv.1)).trans
      (comparison A hs.1 hv ht lt.le)
    have hr := (Nat.mul_le_mul_left (t.card-s.card) (show 6 ≤ distance s v + 1 from
      Nat.succ_le_succ (hs.2 v hv.1))).trans ((comparison A).deficit hs.1 hv ht lt.le)
    have := distance_overlap s t
    unfold allowance
    omega
  · omega

theorem ratio (hs : Exhausted A s) (ht : Independent A t) : 2*t.card ≤ 3*s.card := by
  have := limit hs ht
  unfold allowance at this
  omega

theorem done (hs : Exhausted A s)
    (small : r ≤ 5 ∨ n ≤ 4 ∨ s.card ≤ 1 ∨ r < 2*(s.card+1)) : Optimal A s := by
  refine ⟨hs.1,fun u hu => ?_⟩
  have h := limit hs hu
  have := hu.bound
  unfold allowance at h
  omega

theorem limited_route {next : Selection n → Option (Selection n)}
    (spec : ∀ u, Independent A u → NextSpec A u (next u))
    (hi : Independent A s) (hk : ∀ u, Independent A u → u.card ≤ s.card + k) :
    Route A s (drive next k s).1 (drive next k s).2 := by
  induction k generalizing s with
  | zero =>
    refine Route.halt hi ?_
    rintro ⟨t,hg⟩
    have := hk _ hg.1
    have := hg.2
    omega
  | succ k ih =>
    have h := spec s hi
    rw [drive]
    cases e : next s with
    | none => rw [e] at h; exact Route.halt hi h
    | some t =>
      rw [e] at h
      change Shortest A s t at h
      exact Route.advance hi h (ih h.1.1 (fun u hu => by
        have := hk u hu
        have := h.1.2
        omega))

variable [DecidableEq F] [Fintype F]

/-- The fallback is skipped if the bounds or saturation alone certify
optimality. Exhaustive enumeration is confined to this fallback. -/
def tail (A : PairMatrix F r n) (s : Selection n) :=
  if r < 2*(s.card+1) then ([],s)
  else drive (Reference.next A) (allowance r s) s

theorem tail_route (hs : Exhausted A s) :
    Route A s (tail A s).1 (tail A s).2 := by
  unfold tail
  split
  · next h => exact Route.halt hs.1 ((optimal_iff_no_gain hs.1).mp (hs.1.saturated h))
  · exact limited_route (fun u _ => Reference.next_spec A u) hs.1 (fun _ hu => limit hs hu)

theorem tail_empty (A : PairMatrix F r n) (s : Selection n)
    (small : r ≤ 5 ∨ n ≤ 4 ∨ s.card ≤ 1 ∨ r < 2*(s.card+1)) : tail A s = ([],s) := by
  unfold tail
  split
  · rfl
  · rw [show allowance r s = 0 by unfold allowance; omega]
    rfl

end UMP.AfterThree
