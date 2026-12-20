import UMP.ReserveHead
import UMP.ReservePersistent

/-!
# One forward scan at a fixed odd distance

Test only deletions containing the current head and otherwise using the
suffix of the initial list. Both failure and success retire the head.
The number of calls to the numerical independence test is returned by
the same recursion that performs the search.
-/

namespace UMP.Reserve
open Layers Candidates Dictionary Finset
variable {F : Type} [Field F] [DecidableEq F] {r n a : ℕ} {s t : Selection n}
    {A : PairMatrix F r n}

def probe (A : PairMatrix F r n) : List (Selection n) → Option (Selection n) × ℕ
  | [] => (none,0)
  | t :: ts =>
    if rankTest A t then (some t,1)
    else let v := probe A ts; (v.1,v.2+1)

theorem probe_eq (A : PairMatrix F r n) (ts : List (Selection n)) :
    (probe A ts).1 = ts.find? (rankTest A) ∧ (probe A ts).2 = tests A ts := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [probe,List.find?_cons,tests]
    cases rankTest A t <;> simp [ih.1,ih.2]

structure Round (n : ℕ) where
  answer : List (Selection n) × Selection n
  calls : ℕ

def scan (A : PairMatrix F r n) (a : ℕ) : List (Fin n) → Selection n → Round n
  | [],s => ⟨([],s),0⟩
  | j :: js,s =>
    let v := probe A (atHead A s js.toFinset j a)
    match v.1 with
    | none =>
      let rest := scan A a js s
      ⟨rest.answer,v.2 + rest.calls⟩
    | some t =>
      let rest := scan A a js t
      ⟨(t :: rest.answer.1,rest.answer.2),v.2 + rest.calls⟩

def CoversDrops (A : PairMatrix F r n) (a : ℕ) (s xs : Selection n) :=
  ∀ t, Gain A s t → distance s t = 2*(a+1)+1 → s \ t ⊆ xs

omit [DecidableEq F] in
theorem retire {j : Fin n} {xs : Selection n} (hs : Ready A (a+1) s)
    (hc : CoversDrops A a s (insert j xs)) (g : Gain A s t)
    (hd : distance s t = 2*(a+1)+1) (hj : j ∈ s \ t) : CoversDrops A a t xs := by
  intro u hu he i hi
  obtain ⟨v,hv,hv',hiv⟩ := persistent hs g hd hu he hi
  refine (mem_insert.mp (hc v hv hv' hiv)).resolve_left ?_
  rintro rfl
  exact (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1

theorem scan_spec (xs : List (Fin n)) (hs : Ready A (a+1) s)
    (hc : CoversDrops A a s xs.toFinset) :
    Segment A s (a+1+1) (scan A a xs s).answer := by
  induction xs generalizing s with
  | nil =>
    rw [scan]
    dsimp only
    refine ⟨⟨hs.1,fun t g => ?_⟩,rfl,fun h => h⟩
    change Gain A s t at g
    change 2*(a+1+1)+1 ≤ distance s t
    have him := hs.2 _ g
    have hl := g.length
    by_contra! h
    have hd := hc t g (by omega)
    have hcard := card_le_card hd
    simp only [List.toFinset_nil,card_empty] at hcard
    omega
  | cons j js ih =>
    rw [List.toFinset_cons] at hc
    rw [scan]
    dsimp only
    rw [(probe_eq _ _).1]
    cases e : (atHead A s js.toFinset j a).find? (rankTest A) with
    | none =>
      apply ih hs
      intro t ht he i hi
      refine (mem_insert.mp (hc t ht he hi)).resolve_left ?_
      rintro rfl
      obtain ⟨v,hv,hvi⟩ := head_complete hs ht he hi (hc t ht he)
      exact List.find?_eq_none.mp e v hv (rankTest_iff.mpr hvi)
    | some t =>
      obtain ⟨g,hd,hj⟩ := head_sound (List.mem_of_find?_eq_some e)
        (rankTest_iff.mp (List.find?_some e))
      have h := ih (next_ready hs g hd) (retire hs hc g hd hj)
      refine ⟨h.ready,?_,?_⟩
      · dsimp only
        rw [h.count,g.2,List.length_cons]
        omega
      · intro l u hr
        exact Route.advance hs.1 ⟨g,fun _ hu => hd.le.trans (hs.2 _ hu)⟩ (h.join hr)

def once (A : PairMatrix F r n) (a : ℕ) (s : Selection n) :=
  scan A (a-1) (labels s) s

theorem once_spec (ha : 1 ≤ a) (hs : Ready A a s) :
    Segment A s (a+1) (once A a s).answer := by
  cases a with
  | zero => omega
  | succ a =>
    exact scan_spec (labels s) hs
      (fun _ _ _ _ hi => List.mem_toFinset.mpr (mem_labels.mpr (mem_sdiff.mp hi).1))

end UMP.Reserve
