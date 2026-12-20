import UMP.HIHitWork

/-! # A single rectangular pass over the live pool at a hit -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Augment Peel
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


theorem pool_at_hit (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    t.vl.Cover t.pool ∧ Pool c.base (c.start (chartAt A s N)).pool t.pool := by
  intro c
  let P := c.History (chartAt A s N)
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have inv : c.Invariant (c.Context P) :=
    ((input_rankRules hs bound).search (setup_bank bound) ne setup_lines.inv).invariant
      (setup_bank bound) ne
  have ok : c.Context P (c.start (chartAt A s N)) :=
    ⟨(seed (N := N) (Blocks.table A s)).history,setup_supply _ _ _,.start _ _,.start _ _⟩
  have ent : c.Entries (c.Context P) := by
    intro w a b f m found _ _
    have h := m.2.2.1
    exact h.walks.entry h.simple h.tracked.dormant h.tracked.names found
  have tree := (inv.fromEntries (fun _ h => h.2.2.1.simple) ent).stocked
  have endRun := tree.inv.allocated
    ⟨⟨⟨ok,.start _ _⟩,quiet_start _ _⟩,.start _ _⟩ k
    (fun z h => h.2.stock (tree.inv.space z h) off_input) (fun _ h => h.2.pool) ne
  have eq : c.model.rounds k (c.start (chartAt A s N)) = .hit t j x y :=
    (metered_input hs bound k).1.symm.trans hit
  dsimp only at endRun
  rw [eq] at endRun
  exact ⟨endRun.1,endRun.2.1⟩

def axis (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F) (b : ℕ) :=
  ordered serial serial_inj (part (setup s ∅ N).base b t.pool)

def grid (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F) :=
  (axis s t 0) ×ˢ (axis s t 1)

theorem axis_bound (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (axis s t 0).length ≤ r ∧ (axis s t 1).length ≤ 2*n := by
  let c := setup s (Blocks.active A s) N
  have pool := (pool_at_hit hs bound hit).2
  have init := initial_parts (s := s) (Z := Blocks.active A s) (chartAt A s N)
  dsimp only at init
  rw [input_size,(Certified.table_spec hs).1.2] at init
  rw [axis,axis,ordered_size,ordered_size]
  change (part c.base 0 t.pool).card ≤ r ∧ (part c.base 1 t.pool).card ≤ 2*n
  have eq (e : ℕ) : (part c.base e t.pool).card = (part c.base e (c.start (chartAt A s N)).pool).card := pool.size e
  rw [eq 0,eq 1]
  exact init

theorem grid_bound (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (grid s t).length ≤ (2*n)*r := by
  rw [grid,List.length_product,mul_comm (2*n)]
  have h := axis_bound hs bound hit
  exact Nat.mul_le_mul h.1 h.2

omit [Field F] [DecidableEq F] in
theorem grid_exact {a b : Vertex n r (N+1)} :
    (a,b) ∈ grid s t ↔ a ∈ t.pool ∧ (setup s ∅ N).base a = true ∧
      b ∈ t.pool ∧ (setup s ∅ N).base b = false := by
  rw [grid,List.mem_product,axis,axis,← List.mem_toFinset,ordered_set,← List.mem_toFinset (a := b),ordered_set]
  simp [part,and_assoc]

theorem grid_covers (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    {a b : Vertex n r (N+1)} {p q : ℕ}
    (ha : a ∈ t.vl.bucket p) (hb : b ∈ t.vl.bucket q) (edge : Adj t.A a b) :
    (a,b) ∈ grid s t ∨ (b,a) ∈ grid s t := by
  have cover := (pool_at_hit hs bound hit).1
  have bi := (history_core _ (hit_data hs bound hit).1).bi
  rcases edge with ab|ba
  · exact .inl (grid_exact.mpr ⟨cover _ _ ha,(bi _ _ ab).1,cover _ _ hb,(bi _ _ ab).2⟩)
  · exact .inr (grid_exact.mpr ⟨cover _ _ hb,(bi _ _ ba).1,cover _ _ ha,(bi _ _ ba).2⟩)

end UMP.HI.Reverse
