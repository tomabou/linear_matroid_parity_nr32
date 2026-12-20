import UMP.AfterThree

/-!
# Execute the odd distance layers in order

The initial call in a layer need not know whether the layer is nonempty.
A failure at its start rules out that distance. After the first success
the same scan can omit every label changed in that layer. The statements
also give certified truncated runs, stopping at any requested layer.
-/

namespace UMP.Layers
open Batch Dictionary Finset
open scoped symmDiff

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n} {s t : Selection n}
    {a f : ℕ} {find : Search n}

/-- The lower bound is meaningful also at an optimum. -/
def Ready (A : PairMatrix F r n) (a : ℕ) (s : Selection n) : Prop :=
  Independent A s ∧ ∀ t, Gain A s t → 2*a+1 ≤ distance s t

/-- This also covers the very first test, before a shortest gain is known. -/
def Exact (A : PairMatrix F r n) (find : Search n) : Prop :=
  ∀ s t d, match find s t d with
    | none => ∀ u, ¬ Eligible A s t d u
    | some u => Eligible A s t d u

theorem Exact.complete (h : Exact A find) : Complete A find :=
  fun {s t _ d} _ => h s t d

def pass (r : ℕ) (find : Search n) (a : ℕ) (s : Selection n) :=
  loop find s (2*a+1) (r/2+1) s

structure Segment (A : PairMatrix F r n) (s : Selection n) (a : ℕ)
    (z : List (Selection n) × Selection n) : Prop where
  ready : Ready A a z.2
  count : z.2.card = s.card + z.1.length
  join : ∀ {l u}, Route A z.2 l u → Route A s (z.1 ++ l) u

theorem pass_spec (hf : Exact A find) (hs : Ready A a s) :
    Segment A s (a+1) (pass r find a s) ∧
    distance s (pass r find a s).2 = (pass r find a s).1.length * (2*a+1) := by
  by_cases hex : ∃ t, Gain A s t ∧ distance s t = 2*a+1
  · obtain ⟨t,gt,len⟩ := hex
    have hg : Shortest A s t := ⟨gt, fun u gu => len.le.trans (hs.2 _ gu)⟩
    have hp := Phase.openAt hs.1 hg
    rw [len] at hp
    have h := loop_spec hf.complete hp (fuel := r/2+1) (by omega)
    refine ⟨⟨⟨h.phase.current,?_⟩,h.card,h.join⟩,?_⟩
    · intro u gu
      have hd : 2*a+1 < distance (pass r find a s).2 u := h.blocked _ gu
      have := gu.length
      omega
    · simpa only [pass,zero_add] using h.phase.exactDist
  · have hn : find s s (2*a+1) = none := by
      have h := hf s s (2*a+1)
      cases e : find s s (2*a+1) with
      | none => rfl
      | some u =>
        rw [e] at h
        exact (hex ⟨u,h.2.2,h.1⟩).elim
    rw [pass,loop,hn]
    refine ⟨⟨⟨hs.1,?_⟩,rfl,fun g => g⟩, by simp [distance]⟩
    intro u gu
    change Gain A s u at gu
    have := hs.2 _ gu
    have hne : distance s u ≠ 2*a+1 := fun h => hex ⟨u,gu,h⟩
    have ho := gu.length
    change 2*(a+1)+1 ≤ distance s u
    omega

def skip (r a : ℕ) (s : Selection n) : Bool :=
  decide (r < 2*(s.card+1) ∨ a > s.card ∨ 2*a+1 > n ∨ 2*a+2 > r)

theorem Ready.optimal (hs : Ready A a s) (h : skip r a s) : Optimal A s := by
  refine (optimal_iff_no_gain hs.1).mpr ?_
  rintro ⟨t,g⟩
  simp only [skip,decide_eq_true_eq] at h
  have ha := g.le_rank hs.1
  have hb := hs.2 _ g
  have hc : distance s t ≤ n := by rw [distance_card]; simpa using card_le_univ (s ∆ t)
  have hd := g.length
  have he := g.1.bound
  have hi := g.2
  have hj := card_le_card (sdiff_subset : s \ t ⊆ s)
  omega

def walk (r : ℕ) (find : Search n) :
    ℕ → ℕ → Selection n → List (Selection n) × Selection n
  | 0, _, s => ([],s)
  | f+1, a, s =>
    if skip r a s then ([],s)
    else
      let z := pass r find a s
      let y := walk r find f (a+1) z.2
      (z.1 ++ y.1, y.2)

theorem walk_spec (hf : Exact A find) (hs : Ready A a s) (f : ℕ) :
    Segment A s (a+f) (walk r find f a s) := by
  induction f generalizing a s with
  | zero => exact ⟨hs,rfl,fun g => g⟩
  | succ f ih =>
    rw [walk]
    split
    · next h =>
      refine ⟨⟨hs.1,fun t gt => ?_⟩,rfl,fun g => g⟩
      exact ((optimal_iff_no_gain hs.1).mp (hs.optimal h) ⟨t,gt⟩).elim
    · have hz := (pass_spec hf hs).1
      have hy := ih hz.ready
      rw [show a+f.succ = a+1+f by omega]
      refine ⟨hy.ready,?_,?_⟩
      · dsimp only
        rw [hy.count, hz.count, List.length_append, add_assoc]
      · intro l u h
        dsimp only
        rw [List.append_assoc]
        exact hz.join (hy.join h)

theorem Ready.approx (hs : Ready A a s) (ht : Independent A t) :
    a*t.card + (s ∩ t).card ≤ (a+1)*s.card := by
  by_cases lt : s.card < t.card
  · have h : ¬Optimal A s := fun ho => lt.not_ge (ho.2 _ ht)
    obtain ⟨u,hu⟩ := not_not.mp (mt (optimal_iff_no_gain hs.1).mpr h)
    obtain ⟨v,hv,_⟩ := nearest hu
    have hd := (Nat.mul_le_mul_left (t.card-s.card) (hs.2 v hv.1)).trans
      (comparison A hs.1 hv ht lt.le)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ (2*a), Nat.mul_assoc,
      Nat.mul_sub] at hd
    have h0 := distance_overlap s t
    have hm := Nat.mul_le_mul_left a lt.le
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hi := card_le_card (show s ∩ t ⊆ s from inter_subset_left)
    have hle := Nat.mul_le_mul_left a (le_of_not_gt lt)
    rw [Nat.add_mul, one_mul]
    omega

theorem route (hf : Exact A find) (hs : Ready A a s) (hr : r < 2*(a+f)+2) :
    Route A s (walk r find f a s).1 (walk r find f a s).2 := by
  have h := walk_spec hf hs f
  have ho := h.ready.optimal (by simp only [skip,decide_eq_true_eq]; omega)
  have hj := h.join (Route.halt h.ready.1 ((optimal_iff_no_gain h.ready.1).mp ho))
  simpa only [List.append_nil] using hj

end UMP.Layers
