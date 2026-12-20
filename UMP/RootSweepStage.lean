import UMP.RootSweepBuffer

/-!
# A buffered implementation of the actual recursive comparator

Only a successful stack changes the buffers. Failures still pass on
the registry returned by openPair. The projected run agrees in every
field, including the exact list of paths and the visit counter.
-/

namespace UMP.Root.UnitStep.Stack

variable {R S T M J F : Type}

structure Stage (d : Device R S T M) where
  Store : Type
  pack : M → Store
  get : Store → M
  put : Store → R → R → T → Store
  sync : Store → ℕ → Prop
  init : ∀ m, sync (pack m) 0
  tick : ∀ s t, sync s t → ∀ i j p, sync (put s i j p) (t+1)
  unpack : ∀ m, get (pack m) = m
  update : ∀ s i j p, get (put s i j p) = d.commit (get s) i j p

namespace Stage
variable {d : Device R S T M}

def device (g : Stage d) : Device R S T g.Store where
  snap := d.snap ∘ g.get
  commit := g.put
  init := d.init

def project (g : Stage d) (z : Run R S T g.Store) : Run R S T M :=
  ⟨g.get z.table,z.state,z.pivots,z.visits⟩

def source (d : Device R S T M) : Stage d where
  Store := M
  pack := id
  get := id
  put := d.commit
  sync _ _ := True
  init _ := trivial
  tick _ _ _ _ _ _ := trivial
  unpack _ := rfl
  update _ _ _ _ := rfl

section
variable [DecidableEq R] [Fintype R] [DecidableEq J] [Field F] [DecidableEq F]

def add (g : Stage d) (xs : List R) (ys : List J) :
    Stage (d.rise (F := F) (J := J) xs) where
  Store := Buffer R J F × g.Store
  pack m := (Buffer.start m.1,g.pack m.2)
  get m := (m.1.read,g.get m.2)
  put m i j p :=
    (Buffer.commit xs ys m.1 i j p.1.1 p.1.2,g.put m.2 p.1.1 p.1.2 p.2)
  sync m t := m.1.Sync t ∧ g.sync m.2 t
  init m := ⟨Buffer.start_sync m.1,g.init m.2⟩
  tick m t h i j p :=
    ⟨h.1.next xs ys i j p.1.1 p.1.2,g.tick m.2 t h.2 p.1.1 p.1.2 p.2⟩
  unpack m := by simp only [Buffer.start_read,g.unpack]
  update m i j p := by simp only [Device.rise,Buffer.commit_read,g.update]

end

variable [DecidableEq R]

theorem sweep_spec (g : Stage d) (qs : List (R × R)) (m : g.Store) (s : Registry R S)
    (t : ℕ) (h : g.sync m t) :
    let z := sweep g.device qs m (g.device.snap m) s
    g.project z = sweep d qs (g.get m) (d.snap (g.get m)) s ∧
      g.sync z.table (t+z.pivots.length) := by
  induction qs generalizing m s t with
  | nil =>
    simp only [sweep,List.length_nil,Nat.add_zero]
    exact ⟨rfl,h⟩
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    rw [sweep,sweep]
    dsimp only [device,Function.comp_apply]
    cases eq : (openPair (d.snap (g.get m)) i j s).out with
    | none =>
      obtain ⟨same,next⟩ := ih m (openPair (d.snap (g.get m)) i j s).state t h
      rw [← same]
      exact ⟨rfl,next⟩
    | some p =>
      obtain ⟨same,next⟩ := ih _ (openPair (d.snap (g.get m)) i j s).state _
        (g.tick m t h i j p)
      dsimp only
      rw [← g.update,← same]
      refine ⟨rfl,?_⟩
      simp only [List.length_cons,Nat.add_right_comm t 1,Nat.add_assoc] at next ⊢
      exact next

theorem phase_spec (g : Stage d) (qs : List (R × R)) (m : M) :
    let z := phase g.device qs (g.pack m)
    g.project z = phase d qs m ∧ g.sync z.table z.pivots.length := by
  simpa only [phase,g.unpack,Nat.zero_add,device] using
    g.sweep_spec qs (g.pack m) (id,d.init) 0 (g.init m)

end Stage

namespace Tower
variable (F : Type) [Field F] [DecidableEq F] {U : Type} (B : ℕ → Type)
    [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

def staged : (k : ℕ) → Stage (build F B x y order k).d
  | 0 => Stage.source _
  | k+1 => (staged k).add (order k) (order (k+1))

end Tower
end UMP.Root.UnitStep.Stack
