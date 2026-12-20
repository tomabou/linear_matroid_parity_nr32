import UMP.TwoSatRace

/-!
# A deterministic binary clause solver with linear propagation work

The variables are processed in input order, with repetitions. Marking
the first variable of each clause suffices. Whenever its literal is
false, closure of the marked literals forces the second literal.

The bound counts propagation steps, including work on abandoned branches.
It assumes adjacency list access, marking and rollback are accounted for
separately. In particular, it is independent of how finite sets are stored.
-/

namespace UMP.TwoSat.Parallel
variable {V : Type} [DecidableEq V] {s : Finset (Lit V)}
  {C : List (Clause V)} {k : ℕ}

def drive (g : Graph V) : List V → Finset (Lit V) → ℕ → Option (Finset (Lit V)) × ℕ
  | [],s,_ => (some s,0)
  | v::vs,s,k =>
    let p := decideOne g k v s
    match p.1 with
    | none => (none,p.2)
    | some t =>
      let r := drive g vs t (k+2-p.2)
      (r.1,p.2+r.2)

def Final (C : List (Clause V)) (s : Finset (Lit V)) (vs : List V) :
    Option (Finset (Lit V)) → Prop
  | none => ¬ ∃ f, Sat C f
  | some t => Settled (Graph.build C) t ∧ s ⊆ t ∧ ∀ v ∈ vs, ∃ b, (v,b) ∈ t

theorem drive_spec (vs : List V) (hs : Settled (Graph.build C) s)
    (hb : ∀ u, (Graph.build C).charge u ≤ k + (Graph.build C).charge s) :
    let y := drive (Graph.build C) vs s k
    y.2 ≤ k+2*vs.length ∧ Final C s vs y.1 := by
  induction vs generalizing s k with
  | nil =>
    exact ⟨Nat.zero_le _,hs,Finset.Subset.refl _,fun _ h => by contradiction⟩
  | cons v vs ih =>
    obtain ⟨hc,ho⟩ := decideOne_spec hs v hb
    dsimp only [drive]
    cases e : (decideOne (Graph.build C) k v s).1 with
    | none =>
      rw [e] at ho
      dsimp only
      refine ⟨by rw [List.length_cons]; omega,?_⟩
      rintro ⟨f,hf⟩
      have hg := overwrite_sat (Graph.closed_of_forward hs.closed) hs.clean hf
      exact ho ⟨overwrite s f,Graph.respects hg,overwrite_agrees hs.clean f⟩
    | some t =>
      rw [e] at ho
      obtain ⟨ht,hst,⟨b,hb'⟩,hp⟩ := ho
      obtain ⟨hr,hf⟩ := ih (k := k+2-(decideOne (Graph.build C) k v s).2) ht
        (fun u => by have := hb u; omega)
      dsimp only
      refine ⟨by rw [List.length_cons]; omega,?_⟩
      cases r : (drive (Graph.build C) vs t (k+2-(decideOne (Graph.build C) k v s).2)).1 with
      | none => rw [r] at hf; exact hf
      | some w =>
        rw [r] at hf
        obtain ⟨hw,htw,hv⟩ := hf
        refine ⟨hw,Finset.Subset.trans hst htw,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hh
        · exact ⟨b,htw hb'⟩
        · exact hv _ hh

def run (C : List (Clause V)) :=
  drive (Graph.build C) (C.map fun c => c.1.1) ∅ (4*C.length)

theorem run_spec (C : List (Clause V)) :
    (run C).2 ≤ 6*C.length ∧ Final C ∅ (C.map fun c => c.1.1) (run C).1 := by
  have hs : Settled (Graph.build C) ∅ :=
    ⟨by intro _ h; simp at h,by intro _ h; simp at h⟩
  obtain ⟨hc,hf⟩ := drive_spec (C.map fun c => c.1.1) hs (k := 4*C.length)
    (fun u => le_trans (Graph.charge_bound C u) (Nat.le_add_right _ _))
  rw [List.length_map] at hc
  exact ⟨hc.trans (by omega),hf⟩

/-- Both branches together process at most twelve steps per input clause on average. -/
theorem run_count (C : List (Clause V)) : 2*(run C).2 ≤ 12*C.length := by
  have := (run_spec C).1
  omega

def solve (C : List (Clause V)) :=
  (run C).1.map fun t => overwrite t (fun _ => false)

theorem solve_spec (C : List (Clause V)) :
    match solve C with
    | some f => Sat C f
    | none => ∀ f, ¬ Sat C f := by
  have hf := (run_spec C).2
  unfold solve
  cases e : (run C).1 with
  | none =>
    rw [e] at hf
    exact fun f h => hf ⟨f,h⟩
  | some t =>
    rw [e] at hf
    obtain ⟨ht,_,hm⟩ := hf
    have ha := overwrite_agrees ht.clean (fun _ => false)
    have hc := Graph.closed_of_forward ht.closed
    rintro ⟨⟨x,p⟩,y⟩ h
    obtain ⟨d,hd⟩ := hm x (List.mem_map_of_mem h)
    by_cases eq : d = p
    · exact .inl ((ha _ hd).trans eq)
    · have he : d = !p := by cases d <;> cases p <;> simp_all only [Bool.not_false,
        Bool.not_true,not_true_eq_false]
      rw [he] at hd
      exact .inr (ha y ((hc _ h).1 hd))

end UMP.TwoSat.Parallel
