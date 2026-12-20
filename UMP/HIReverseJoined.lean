import UMP.HIReverseBridge
import UMP.HIStampStop

/-!
# Exact normalized exchange tests at the executable stop

The prior matrix, initial naming, support and reserved positions are
fixed by padding. The only dynamic hypotheses at this interface are
the tree and naming invariants and successful execution of the scan.
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Augment Model Finset

variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
    {n r k : ℕ} {E : Origin n r → V} {M : V → V → F} {A : PairMatrix F r n}
    {s t : UMP.Selection n} {Z W : Finset (Fin r)} {h : Completed A s Z}
    {c : Config V} {z : State V F} {ps : List (Pivot V)} {P : State V F → Prop}

omit [DecidableEq F] in
def Result (h : Completed A s Z) (E : Origin n r → V) (c : Config V)
    (z : State V F) (k : ℕ) : Prop :=
    ∃ ps : List (Pivot V), z.used = ps.length ∧ z.dummy = pairs ps ∧ Pivot.Reverse z.A ps ∧
      let qs := survivors c z k ps
      let B := reduced c z k ps
      pairs qs = (c.view z).retained k z.dummy ∧
      Pivot.Reverse B qs ∧ Realizes h (side qs) (chart E qs B) ∧
      ∃ he : Function.Injective (names E qs),
        ∀ t W, W ⊆ Z → ∀ a : ↥(removed s t Z W) ≃ Fresh s t,
          Exact A s t Z W (c.frozen z k).positivePart B
            (place he (Dictionary.view a (side qs)))

theorem joined (layout : Layout c E Z) (init : Starts h E M)
    (free : ∀ i b, c.reserve i b ∉ Set.range E)
    (tree : c.SearchTree P) (ids : c.Names P (originals E))
    (ok : P (c.start M)) (supp : ∀ x y, Adj M x y → x ∈ c.roots ∨ x ∈ c.input)
    (stop : c.before M k = .done z) : Result h E c z k := by
  have rules := rules_of_invariant tree.inv free
  obtain ⟨ps,log⟩ := rules.stopped tree.inv.paths.updates.law ok (tree.fit ok) (.inl stop)
  have hr := log.realizes init c k
  have he := log.chain.names_injective layout.inj (c.dropPivot z k)
  refine ⟨ps,log.used,log.stored,log.built.reverse,retained log.stored,
    log.built.reverse.remaining _,hr,he,?_⟩
  intro t W hw a
  obtain ⟨ha,hf⟩ := tree.admissible ids ok supp stop (log.slice a layout k) log.mem
  exact exact_of_labels _ hw he hr ha hf


theorem joined_padded {N : ℕ} (h : Completed A s Z)
    {Q : State (Vertex n r (N+1)) F → Prop} {w : State (Vertex n r (N+1)) F}
    (tree : (setup s Z N).SearchTree Q)
    (ids : (setup s Z N).Names Q (originals (embed n r (N+1))))
    (ok : Q ((setup s Z N).start (padded h (N+1))))
    (stop : (setup s Z N).before (padded h (N+1)) k = .done w) :
    Result h (embed n r (N+1)) (setup s Z N) w k :=
  joined setup_layout (starts_padded h) setup_free tree ids ok (support_padded h) stop


omit [DecidableEq F] [Fintype V] in
theorem Result.bound (a : Result h E c z k) (hw : W ⊆ Z) (done : Completed A t W)
    {q : ℕ} (size : (Z \ W).card = 2*q) : q * (2*k+1) ≤ distance s t := by
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := a
  let f := Fintype.equivOfCardEq ((dimensions (t := t) h hw).mpr done.2)
  have len := ((all t W hw f).2 q size).1 done
  change (q : ℤ) * (2*(k:ℤ)+1) ≤ (distance s t : ℤ) at len
  exact_mod_cast len

omit [DecidableEq F] [Fintype V] in
theorem Result.shortest (a : Result h E c z k) (g : Shortest A s t) :
    2*k+1 ≤ distance s t := by
  obtain ⟨W,hw,done,size⟩ := shortest_completed h g
  simpa using a.bound hw done (q := 1) size

theorem setup_lines {N : ℕ} :
    (setup s Z N).Lines (originals (embed n r (N+1))) := by
  refine ⟨setup_layout.input,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨rfl,rfl⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨rfl,rfl⟩
  · intro y hy
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
    rcases List.mem_cons.mp hi with rfl|tail
    · simp [setup]
    · rw [List.mem_singleton.mp tail]
      simp [setup]
  · intro y hy
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
    rcases List.mem_cons.mp hi with rfl|tail
    · rfl
    · rw [List.mem_singleton.mp tail]
      rfl

end UMP.HI.Reverse
