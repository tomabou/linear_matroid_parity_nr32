import UMP.HIInputOrder
import UMP.HIReverseJoined
import UMP.CertifiedWalk

/-!
# Execute the partial HI search from an ordinary pair matrix

The dictionary, roots, side flags, order, padding, scans, pivots, paths and
pre-Grow stop are computed. Neither a basis proof nor a path update
function is a parameter of the code.
-/

namespace UMP.HI.Reverse
open Config Dictionary Candidates Finset Augment Cover
variable {F : Type} [Field F] {r n N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)}

def fill (M : Three.Data s Z F) (N : ℕ) :
    Vertex n r N → Vertex n r N → F
  | .inl (i,b), .inl j =>
    if hi : i ∈ s then
      if j.1 ∈ s then 0 else M (.inl (⟨i,hi⟩,b)) j
    else 0
  | .inr (.inl z), .inl j =>
    if hz : z ∈ Z then
      if j.1 ∈ s then 0 else M (.inr ⟨z,hz⟩) j
    else 0
  | _,_ => 0

theorem fill_eq (h : Completed A s Z) : fill (fundamental h) N = padded h N := by
  funext x y
  rcases x with ⟨i,b⟩|z|d <;> rcases y with j|w|p <;> rfl

theorem seed (M : Three.Data s Z F) :
    (setup s Z N).Seed (fill M (N+1)) := by
  refine ⟨?_,fun _ hx => (root_side hx).1,fun _ hx => (root_side hx).2,?_,?_,?_⟩
  · exact List.Nodup.map (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (labels_nodup Z)
  · rintro (⟨i,b⟩|z|x) (⟨j,a⟩|y) e <;> simp [fill,setup] at e ⊢
    · exact ⟨e.2.choose,e.1⟩
    · exact e.1
  · intro y hy
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
    rcases List.mem_cons.mp hi with h|h
    · subst y
      refine ⟨mem_input i true,?_,rfl,rfl,rfl⟩
      simp [setup]
    · rw [List.mem_singleton.mp h]
      refine ⟨mem_input i false,?_,rfl,rfl,rfl⟩
      simp [setup]
  · intro b
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · simp [setup]
    · simp [setup]
    · rintro (⟨i,a⟩|z|x) <;> simp [Adj,setup,fill]

variable [DecidableEq F]

def chartAt (A : PairMatrix F r n) (s : UMP.Selection n) (N : ℕ) :=
  fill (Blocks.table A s) (N+1)

@[noinline] def schedule (T : Stored.Packed F s Z) (N k : ℕ) :=
  Config.measured (sorted (s := s) (Z := Z) (N := N)) (fill (Stored.unpack T) (N+1)) k

def execute (A : PairMatrix F r n) (s : UMP.Selection n) (N k : ℕ) :=
  schedule (Guarded.packAt A s (Blocks.active A s)) N k

theorem execute_eq (A : PairMatrix F r n) (s : UMP.Selection n) (N k : ℕ) :
    execute A s N k = Config.measured (sorted (s := s) (Z := Blocks.active A s) (N := N))
      (chartAt A s N) k := rfl

theorem initialized (A : PairMatrix F r n) (s : UMP.Selection n) (N : ℕ) :
    let c := setup s (Blocks.active A s) N
    let z := c.start (chartAt A s N)
    c.Local z ∧ c.Space z ∧ c.Stock z ∧ PendingPool z ∧ c.Simple z := by
  have h := seed (N := N) (Blocks.table A s)
  exact ⟨h.table,h.space,h.stock,fun _ e => by contradiction,simple_start _ _⟩

theorem chartAt_eq (h : Completed A s (Blocks.active A s)) :
    chartAt A s N = padded h (N+1) := by
  rw [chartAt,Blocks.table_eq A s h,fill_eq]

end UMP.HI.Reverse
