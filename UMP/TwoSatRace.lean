import UMP.TwoSatWalk

/-!
# Lockstep propagation on the two signs of one variable

We try both literals. A branch stops when its stack empties, or fails
when a complement is found. Work on the losing branch is charged to
the completed branch. If both branches fail, no extension is possible.
-/

namespace UMP.TwoSat.Parallel

open Finset
variable {V : Type} [DecidableEq V]
    {g : Graph V} {s t : Finset (Lit V)} {x : Lit V}
    {i k : ℕ} {a b : Option (Node V)}

def winner (a b : Option (Node V)) := (finish a).or (finish b)

def race (g : Graph V) :
    ℕ → Option (Node V) → Option (Node V) → Option (Finset (Lit V)) × ℕ
  | 0, a,b => (winner a b,0)
  | k+1,a,b =>
    match winner a b with
    | some t => (some t,0)
    | none =>
      let u := race g k (step g a) (step g b)
      (u.1,u.2+1)

def Feasible (g : Graph V) (s : Finset (Lit V)) :=
  ∃ f, g.Respects f ∧ Agrees f s

def Alive (g : Graph V) (s : Finset (Lit V)) (a b : Option (Node V)) : Prop :=
  Feasible g s → ∃ f, g.Respects f ∧ (Tracks f a ∨ Tracks f b)

def Outcome (g : Graph V) (s : Finset (Lit V)) (v : V) (spent : ℕ) :
    Option (Finset (Lit V)) → Prop
  | none => ¬ Feasible g s
  | some t => Settled g t ∧ s ⊆ t ∧ (∃ d, (v,d) ∈ t) ∧
    spent + g.charge s ≤ g.charge t + 2

omit [DecidableEq V] in
theorem unfinished (h : winner a b = none) : finish a = none ∧ finish b = none := by
  unfold winner at h
  cases ha : finish a <;> cases hb : finish b <;> simp [ha,hb] at h ⊢

omit [DecidableEq V] in
theorem completed (ho : OK g s x i a) (h : finish a = some t) :
    Outcome g s x.1 i (some t) := by
  rcases a with _|⟨u,w⟩
  · contradiction
  cases w with
  | cons => contradiction
  | nil =>
    have e : u = t := Option.some.inj h
    subst u
    change Valid _ _ _ _ _ at ho
    obtain ⟨hs,hc,hx,hf,hp⟩ := ho
    simp only [Present, List.flatten_nil,List.not_mem_nil,or_false,weight,Nat.add_zero] at hx hf hp
    exact ⟨⟨hc,hf⟩,hs,⟨x.2,hx⟩,hp⟩

omit [DecidableEq V] in
theorem winner_sound (ha : OK g s x i a) (hb : OK g s (flip x) i b)
    (h : winner a b = some t) : Outcome g s x.1 i (some t) := by
  unfold winner at h
  cases e : finish a with
  | some u =>
    rw [e] at h
    have eq : u = t := Option.some.inj h
    exact completed ha (by rw [e,eq])
  | none =>
    rw [e] at h
    exact completed (x := flip x) hb h

omit [DecidableEq V] in
theorem no_more (ha : OK g s x i a) (hbudget : ∀ u, g.charge u + 2 ≤ i + g.charge s)
    (hn : finish a = none) : a = none := by
  rcases a with _|⟨u,w⟩
  · rfl
  change Valid _ _ _ _ _ at ha
  have h := ha.paid
  cases w with
  | nil => contradiction
  | cons xs ws =>
    have := hbudget u
    simp only [weight] at h
    omega

theorem race_spec (ha : OK g s x i a) (hb : OK g s (flip x) i b) (hl : Alive g s a b)
    (hbudget : ∀ u, g.charge u + 2 ≤ k + i + g.charge s) :
    let y := race g k a b
    y.2 ≤ k ∧ Outcome g s x.1 (i+y.2) y.1 := by
  induction k generalizing a b i with
  | zero =>
    dsimp only [race,Nat.add_zero]
    refine ⟨le_rfl,?_⟩
    cases h : winner a b with
    | some t => exact winner_sound ha hb h
    | none =>
      simp only [Nat.zero_add] at hbudget
      obtain ⟨hna,hnb⟩ := unfinished h
      have ea := no_more ha hbudget hna
      have eb := no_more hb hbudget hnb
      intro he
      obtain ⟨_,_,ht⟩ := hl he
      simp [ea,eb,Tracks] at ht
  | succ k ih =>
    dsimp only [race]
    cases h : winner a b with
    | some t => exact ⟨Nat.zero_le _,winner_sound ha hb h⟩
    | none =>
      obtain ⟨hna,hnb⟩ := unfinished h
      have hn : Alive g s (step g a) (step g b) := by
        intro he
        obtain ⟨f,hf,ht⟩ := hl he
        exact ⟨f,hf,ht.imp (tracks_step hf) (tracks_step hf)⟩
      obtain ⟨hcnt,hout⟩ := ih (progress ha hna) (progress hb hnb) hn
        (fun u => by have := hbudget u; omega)
      dsimp only
      rw [show ∀ n : ℕ, i+(n+1) = i+1+n by intro n; omega]
      exact ⟨Nat.succ_le_succ hcnt,hout⟩

def decideOne (g : Graph V) (fuel : ℕ) (v : V) (s : Finset (Lit V)) :=
  race g (fuel+2) (start s (v,true)) (start s (v,false))

theorem decideOne_spec (hs : Settled g s) (v : V) (hbudget : ∀ u, g.charge u ≤ k + g.charge s) :
    let y := decideOne g k v s
    y.2 ≤ k+2 ∧ Outcome g s v y.2 y.1 := by
  have h : Alive g s (start s (v,true)) (start s (v,false)) := by
    rintro ⟨f,hf,ha⟩
    refine ⟨f,hf,?_⟩
    cases h : f v with
    | false => exact .inr (init_tracks ha h)
    | true => exact .inl (init_tracks ha h)
  simpa only [Nat.zero_add,decideOne,flip,Bool.not_true] using
    (race_spec (x := (v,true)) (k := k+2) (init_OK hs _) (init_OK hs _) h
      (fun u => by have := hbudget u; omega))

end UMP.TwoSat.Parallel
