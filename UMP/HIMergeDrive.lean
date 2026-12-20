import UMP.HICoordSchedule
import UMP.HIAdaptive

/-!
# A solver passing the same updated dictionary from one search to the next

Preserve the stored dictionary at the end of the length-three phase.
Each subsequent contact directly selects the next columns and the two
rows to remove. The last unsuccessful search is included in both counters.
-/

namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Finset
variable {F : Type} [Field F] [DecidableEq F] {n r f : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {A : PairMatrix F r n}

structure Snapshot (F : Type) (r n : ℕ) where
  path : List (UMP.Selection n)
  last : UMP.Selection n
  active : Finset (Fin r)
  table : Stored.Packed F last active

def Snapshot.valid (z : Snapshot F r n) (A : PairMatrix F r n) :=
  ∃ h : Completed A z.last z.active, Stored.unpack z.table = fundamental h

def threes : ℕ → (s : UMP.Selection n) → (Z : Finset (Fin r)) →
    Stored.Packed F s Z → Snapshot F r n
  | 0,s,Z,T => ⟨[],s,Z,T⟩
  | k+1,s,Z,T =>
    match Three.next (Stored.unpack T) with
    | none => ⟨[],s,Z,T⟩
    | some (t,W) =>
      let z := threes k t W (Stored.exchange t W T)
      {z with path := t :: z.path}

def prepare (A : PairMatrix F r n) : Snapshot F r n :=
  let x := Stored.firstPhase A
  let M := Stored.exchange x.chosen x.active (Stored.pack (Three.input A))
  let y := threes (r/2+1) x.chosen x.active M
  {y with path := x.path ++ y.path}

theorem threes_spec (f : ℕ) (h : Completed A s Z) (b : Three.Blocked A s)
    (good : Stored.unpack T = fundamental h) :
    let z := threes f s Z T
    z.valid A ∧ (z.path,z.last) = Stored.iterate f s Z T := by
  induction f generalizing s Z with
  | zero => exact ⟨⟨h,good⟩,rfl⟩
  | succ f ih =>
    have step := Three.next_spec h b
    rw [← good] at step
    rw [threes,Stored.iterate]
    cases he : Three.next (Stored.unpack T) with
    | none => exact ⟨⟨h,good⟩,rfl⟩
    | some p =>
      obtain ⟨t,W⟩ := p
      rw [he] at step
      obtain ⟨g,len,hw,ht⟩ := step
      obtain ⟨val,eq⟩ := ih ht (Three.still_blocked h.independent g len) (updated h good ht hw)
      exact ⟨val,by dsimp only; rw [← eq]⟩

theorem prepare_spec (A : PairMatrix F r n) :
    let z := prepare A
    z.valid A ∧ Ready A 2 z.last ∧
    (∀ {l u}, Route A z.last l u → Route A ∅ (z.path ++ l) u) := by
  have init := Adaptive.initial A
  unfold prepare
  unfold Stored.fast at init
  rw [Stored.firstPhase_eq] at init ⊢
  obtain ⟨pre,h,_⟩ := UnitPhase.numerical_prefix A
  have b : Three.Blocked A (UnitPhase.numerical A).chosen :=
    fun i hi => (pre.rejected i (List.mem_finRange i)).resolve_left hi
  have good : Stored.unpack (Stored.pack (Three.input A)) = fundamental (initial A) := by
    rw [Stored.unpack_pack,Three.input_eq]
  obtain ⟨v,e⟩ := threes_spec (r/2+1) h b (updated (initial A) good h (subset_univ _))
  dsimp only at init
  rw [← e] at init
  exact ⟨v,init⟩

structure Report (F : Type) (r n : ℕ) extends Snapshot F r n where
  calls : ℕ
  probes : ℕ

def drive : ℕ → (s : UMP.Selection n) → (Z : Finset (Fin r)) →
    Stored.Packed F s Z → Report F r n
  | 0,s,Z,T => ⟨⟨[],s,Z,T⟩,0,0⟩
  | f+1,s,Z,T =>
    let scan := schedule T (2*n+r) (r/2)
    match scan.1 with
    | .done _ => ⟨⟨[],s,Z,T⟩,1,scan.2⟩
    | .hit t _ x y =>
      let u := project s t x y
      let W := Z \ spent (t.path x ++ t.path y)
      let z := drive f u W (Stored.exchange u W T)
      {z with path := u :: z.path, calls := z.calls + 1, probes := scan.2 + z.probes}

def run (A : PairMatrix F r n) : Report F r n :=
  let start := prepare A
  let z := drive (r/2+1) start.last start.active start.table
  {z with path := start.path ++ z.path}

def solve (A : PairMatrix F r n) := (run A).last

end UMP.HI.Carry
