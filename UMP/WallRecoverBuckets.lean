import UMP.WallRecoverScan
import UMP.WallBandsBucket

/-! # Index a recovered path in space linear in its length

The two complementary grade intervals can be far apart. Interlacing
them in a small array avoids allocation proportional to the deadline.
A malformed proposal is rejected before the path checks if any grade
lies outside these intervals or if a populated bucket is too wide. -/
namespace UMP.Shell.Chain.Probe.Packed
open UMP.HI.PhaseLink.Reduced.Static.Stream.Bands

variable {k h p f : ℕ} {a : Position k → ℕ}

def slots (p f : ℕ) := 2*(f-p+1)

def key (h p f b : ℕ) :=
  if p ≤ b ∧ b ≤ f ∧ b ≤ h then 2*(b-p)
  else if h < b ∧ b+p ≤ 2*h+1 ∧ 2*h+1 ≤ b+f then 2*(2*h+1-b-p)+1
  else slots p f

theorem key_unique {b c : ℕ} (hb : key h p f b < slots p f) :
    key h p f c = key h p f b ↔ c = b := by
  unfold key slots at *
  split_ifs at * <;> omega

theorem key_valid (sh : Shape a h p f) (x : Position k) :
    key h p f (a x) < slots p f := by
  obtain ⟨b,pb,bh,bf,w⟩ := sh.covers x
  unfold key slots
  split_ifs <;> omega

def fill (a : Position k → ℕ) (h p f : ℕ) :=
  Buckets.build (key h p f ∘ a) (slots p f) (positions k)

def read (q : Array (List (Position k))) (h p f b : ℕ) :=
  q[key h p f b]?.getD []

def small {α : Type} : List α → Bool
  | _::_::_::_ => false
  | _ => true

theorem small_iff {α : Type} (l : List α) : small l = true ↔ l.length ≤ 2 := by
  rcases l with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp [small]

/-- Only a constant number of constructors is inspected per input position. -/
def ready (a : Position k → ℕ) (q : Array (List (Position k))) (h p f : ℕ) :=
  (positions k).all fun x => decide (key h p f (a x) < slots p f) && small (read q h p f (a x))

private theorem all_positions (x : Position k) : x ∈ positions k := by
  exact (List.mem_filter.mp ((indexed_mem (fun _ => 0) 0 x).mpr rfl)).1

private theorem read_exact {b : ℕ} (ok : key h p f b < slots p f) :
    read (fill a h p f) h p f b = indexed a b := by
  rw [read,fill,Buckets.lookup _ _ _ ok,indexed]
  apply List.filter_congr
  intro x _
  exact Bool.eq_iff_iff.mpr (by simp [key_unique ok])

theorem ready_of_shape (sh : Shape a h p f) :
    ready a (fill a h p f) h p f = true := by
  apply List.all_eq_true.mpr
  intro x _
  have ok := key_valid sh x
  rw [Bool.and_eq_true,small_iff,read_exact ok]
  exact ⟨decide_eq_true ok,indexed_width sh _⟩

theorem ready_spec (ok : ready a (fill a h p f) h p f = true) :
    read (fill a h p f) h p f = indexed a ∧ ∀ b, (indexed a b).length ≤ 2 := by
  have valid (x : Position k) : key h p f (a x) < slots p f ∧
      (read (fill a h p f) h p f (a x)).length ≤ 2 := by
    have good := List.all_eq_true.mp ok x (all_positions x)
    simpa only [Bool.and_eq_true,decide_eq_true_eq,small_iff] using good
  have same : read (fill a h p f) h p f = indexed a := by
    funext b
    by_cases hb : key h p f b < slots p f
    · exact read_exact hb
    · have no : indexed a b = [] := by
        by_contra ne
        obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ ne
        exact hb ((indexed_mem _ _ _ |>.mp m) ▸ (valid x).1)
      have le : (fill a h p f).size ≤ key h p f b := by
        rw [fill,Buckets.size]
        exact le_of_not_gt hb
      rw [read,Array.getElem?_eq_none le,no]
      rfl
  refine ⟨same,fun b => ?_⟩
  by_cases empty : indexed a b = []
  · simp [empty]
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ empty
  have result := (valid x).2
  rw [same,(indexed_mem _ _ _).mp m] at result
  exact result

theorem fill_width (num : f = p+k) :
    (fill a h p f).size = 2*k+2 ∧
    (∑ i ∈ Finset.range (slots p f), ((fill a h p f)[i]?.getD []).length) ≤ 2*k+2 := by
  have length : (positions k).length = 2*k+2 := by
    simp [positions]
    omega
  refine ⟨?_,(Buckets.total _ _ _).trans_eq length⟩
  rw [fill,Buckets.size,slots]
  omega

end UMP.Shell.Chain.Probe.Packed
