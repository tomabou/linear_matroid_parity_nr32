import UMP.TwoSatGraph

/-! # One propagation step with an explicit stack of adjacency lists -/

namespace UMP.TwoSat.Parallel
open Finset

abbrev Stack (V : Type) := List (List (Lit V))

variable {V : Type}

def weight : Stack V → ℕ
  | [] => 0
  | xs :: ws => xs.length + 1 + weight ws

/-- Push the head pointer of a nonempty list, without copying its entries. -/
def push (xs : List (Lit V)) (ws : Stack V) :=
  if xs.isEmpty then ws else xs :: ws

theorem push_mem {x : Lit V} {xs : List (Lit V)} {ws : Stack V} :
    x ∈ (push xs ws).flatten ↔ x ∈ xs ∨ x ∈ ws.flatten := by
  cases xs <;> simp [push,or_assoc]

theorem push_weight (xs : List (Lit V)) (ws : Stack V) :
    weight (push xs ws) ≤ 2*xs.length + weight ws := by
  cases xs <;> simp [push,weight]; omega

structure Node (V : Type) where
  seen : Finset (Lit V)
  todo : Stack V

def Present (z : Node V) (x : Lit V) := x ∈ z.seen ∨ x ∈ z.todo.flatten

/-- Stored implications and consistency at a completed search. -/
structure Settled (g : Graph V) (s : Finset (Lit V)) : Prop where
  clean : Clean s
  closed : g.Forward s

def start (s : Finset (Lit V)) (x : Lit V) : Option (Node V) := some ⟨s, [[x]]⟩

def finish : Option (Node V) → Option (Finset (Lit V))
  | some ⟨s,[]⟩ => some s
  | _ => none

variable [DecidableEq V] {g : Graph V} {s : Finset (Lit V)} {x : Lit V}
    {o : Option (Node V)} {i : ℕ} {f : V → Bool}

def step (g : Graph V) : Option (Node V) → Option (Node V)
  | none => none
  | some ⟨s,[]⟩ => some ⟨s,[]⟩
  | some ⟨s,[] :: ws⟩ => some ⟨s,ws⟩
  | some ⟨s,(y :: ys) :: ws⟩ =>
    if y ∈ s then some ⟨s,ys :: ws⟩
    else if flip y ∈ s then none
    else some ⟨insert y s,push (g.out y) (ys :: ws)⟩

structure Valid (g : Graph V) (s : Finset (Lit V)) (x : Lit V) (i : ℕ)
    (z : Node V) : Prop where
  sub : s ⊆ z.seen
  clean : Clean z.seen
  seed : Present z x
  frontier : ∀ a ∈ z.seen, ∀ b ∈ g.out a, Present z b
  paid : i + g.charge s + weight z.todo ≤ g.charge z.seen + 2

def OK (g : Graph V) (s : Finset (Lit V)) (x : Lit V) (i : ℕ) : Option (Node V) → Prop
  | none => True
  | some z => Valid g s x i z

omit [DecidableEq V] in
theorem init_OK (hs : Settled g s) (x : Lit V) : OK g s x 0 (start s x) := by
  exact ⟨Subset.rfl,hs.clean,.inr (by simp), fun a ha b hb => .inl (hs.closed a ha b hb),
    by simp [weight]⟩

theorem clean_insert {a : Lit V} {u : Finset (Lit V)} (hu : Clean u)
    (ha : flip a ∉ u) : Clean (insert a u) := by
  have flip2 (t : Lit V) : flip (flip t) = t := by simp [flip]
  intro b hb h
  rcases mem_insert.mp hb with eq|h1
  · subst b
    rcases mem_insert.mp h with eq|h2
    · have hn := congrArg Prod.snd eq
      change (!a.2) = a.2 at hn
      cases e : a.2 <;> simp [e] at hn
    · exact ha h2
  · rcases mem_insert.mp h with eq|h2
    · rw [← eq, flip2] at ha
      exact ha h1
    · exact hu b h1 h2

theorem progress (hv : OK g s x i o) (h : finish o = none) :
    OK g s x (i+1) (step g o) := by
  rcases o with _|⟨u,w⟩
  · trivial
  change Valid _ _ _ _ _ at hv
  obtain ⟨hsub,hclean,hseed,hfront,hpaid⟩ := hv
  cases w with
  | nil => contradiction
  | cons ys ws =>
    cases ys with
    | nil =>
      rw [step]
      simp only [Present, List.flatten_cons, List.nil_append] at hseed hfront
      simp only [weight,List.length_nil] at hpaid
      exact ⟨hsub,hclean,hseed,hfront,by dsimp only; omega⟩
    | cons y ys =>
      rw [step]
      simp only [weight,List.length_cons] at hpaid
      by_cases hy : y ∈ u
      · rw [ite_eq_left hy]
        have keep {a} (ha : Present ⟨u,(y::ys)::ws⟩ a) : Present ⟨u,ys::ws⟩ a := by
          simp only [Present,List.flatten_cons,List.mem_append,List.mem_cons] at ha ⊢
          rcases ha with (h1 | (rfl|h2) | h3)
          · exact .inl h1
          · exact .inl hy
          · exact .inr (.inl h2)
          · exact .inr (.inr h3)
        exact ⟨hsub,hclean,keep hseed,fun a ha b hb => keep (hfront a ha b hb),
          by dsimp only [weight]; omega⟩
      rw [ite_eq_right hy]
      by_cases hn : flip y ∈ u
      · rw [ite_eq_left hn]
        trivial
      rw [ite_eq_right hn]
      let z : Node V := ⟨insert y u,push (g.out y) (ys::ws)⟩
      have keep {a} (ha : Present ⟨u,(y::ys)::ws⟩ a) : Present z a := by
        simp only [z,Present,push_mem,mem_insert,List.flatten_cons,List.mem_append,List.mem_cons] at ha ⊢
        rcases ha with (h1 | (h2|h3) | h4)
        · exact .inl (.inr h1)
        · exact .inl (.inl h2)
        · exact .inr (.inr (.inl h3))
        · exact .inr (.inr (.inr h4))
      refine ⟨hsub.trans (subset_insert _ _),clean_insert hclean hn,keep hseed,?_,?_⟩
      · intro a ha b hb
        rcases mem_insert.mp ha with rfl|hh
        · exact .inr (push_mem.mpr (.inl hb))
        · exact keep (hfront a hh b hb)
      · have hchg : g.charge (insert y u) = 2*(g.out y).length + g.charge u :=
          sum_insert hy
        have hp := push_weight (g.out y) (ys::ws)
        simp only [weight] at hp
        dsimp only
        rw [hchg]
        omega

/-- If a given model makes a branch true, it can never fail. -/
def Tracks (f : V → Bool) : Option (Node V) → Prop
  | none => False
  | some z => ∀ y, Present z y → f y.1 = y.2

omit [DecidableEq V] in
theorem init_tracks (ha : Agrees f s) (hx : f x.1 = x.2) : Tracks f (start s x) := by
  intro y hy
  rcases hy with h | h
  · exact ha _ h
  · have eq : y = x := by simpa using h
    exact eq.symm ▸ hx

theorem tracks_step (hf : g.Respects f) (ht : Tracks f o) : Tracks f (step g o) := by
  rcases o with _|⟨u,w⟩
  · contradiction
  simp only [Tracks,Present] at ht
  rcases w with _|⟨ys,ws⟩
  · exact ht
  rcases ys with _|⟨y,ys⟩
  · simpa only [step, Tracks, Present, List.flatten_cons,List.nil_append] using ht
  rw [step]
  have hy : f y.1 = y.2 := ht y (.inr (by simp))
  have hn : flip y ∉ u := by
    intro hn
    have he : f y.1 = !y.2 := ht (flip y) (.inl hn)
    rw [hy] at he
    cases e : y.2 <;> simp [e] at he
  simp only [List.flatten_cons,List.mem_append,List.mem_cons] at ht
  split
  · intro a ha
    simp only [Present,List.flatten_cons,List.mem_append] at ha
    exact ht a (ha.imp_right (Or.imp_left Or.inr))
  intro a ha
  simp only [Present,mem_insert,push_mem,List.flatten_cons,List.mem_append] at ha
  rcases ha with (rfl|h1) | h2 | h3 | h4
  · exact hy
  · exact ht a (.inl h1)
  · exact hf _ hy _ h2
  · exact ht a (.inr (.inl (.inr h3)))
  · exact ht a (.inr (.inr h4))

end UMP.TwoSat.Parallel
