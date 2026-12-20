import UMP.HICutContractDirect
import UMP.HIShellTrace
import UMP.HIShellIndexRun

/-! # A realized reference table, singleton menus and exact detection

This is a correctness construction. No complementary shell levels and no
complexity estimate for finding a trial are inferred from it. -/

namespace UMP.HI.Face.Stair.Direct
open Dictionary Augment Layers Reverse Matrix Finset Cover
open scoped symmDiff

variable {n r a j k N : ℕ} {s t u : Selection n} {Z D W : Finset (Fin r)}
    {F : Type} [Field F] {A : PairMatrix F r n}
    {w : Tape (Fin n) n}

def menu : Menu (Fin n) n := fun i h => if h = 1 then [{i}] else []

theorem genuine (n : ℕ) : Layout.Genuine (id : Fin n → Fin n) (fun _ => 1) menu := by
  intro i h R mem
  by_cases e : h = 1
  · simp [menu,e] at mem
    simp [mem,e,block]
  simp [menu,e] at mem

theorem spans (F : Type) [Field F] (n : ℕ) :
    Spans (id : Fin n → Fin n) menu (exposure (F := F)) F := by
  intro i R sub pos
  have h : block id i = {i} := by ext x; simp [block]
  have eq : R = {i} := by
    rw [h] at sub
    exact eq_of_subset_of_card_le sub (by rw [card_singleton]; exact pos)
  apply Submodule.subset_span
  exact ⟨R,by simp [eq,menu],sub,rfl,rfl⟩

/-- One table access at a given pair of logical coordinates, using the opening
dictionary and the two supplied scalar coefficients. -/
def build [DecidableEq F] (A : PairMatrix F r n) (s : Selection n) : Table (Fin n) F F r :=
  let f := fun i j => chartAt A s 0 (embed n r 1 (point i)) (embed n r 1 (point j))
  Matrix.of fun i j => scale i * (scale j * (f i j - f j i))

variable [DecidableEq F]

theorem build_eq (h : Completed A s (Blocks.active A s)) : build A s = table h := by
  unfold build
  rw [chartAt_eq h]
  rfl

theorem verified (h : Completed A s (Blocks.active A s)) (a : ℕ) :
    Contracts (build A s) id exposure h a ∧ Law (build A s) ∧
      Spans (id : Fin n → Fin n) menu (exposure (F := F)) F := by
  rw [build_eq h]
  exact ⟨contracts h a,law h,spans F n⟩

/-- The actual candidate itself works. Equality of all heights determines its support
because this particular partition has width one in each cell. -/
theorem detect (rd : Ready A a s)
    (run : History (build A s) id menu exposure (Blocks.active A s) a s k t W w)
    (gain : Gain A t u) (d : distance t u = 2*a+1) :
    ∃ Y v, Trial (build A s) id menu exposure w (Blocks.active A s) a s t W u Y v := by
  obtain ⟨c,l,p⟩ := verified (Certified.table_spec rd.1).1 a
  obtain ⟨Y,u',v,_,yes,e⟩ := run.detect rd c l p gain d
  have eq : s ∆ u' = s ∆ u := by
    ext i
    have h := e i
    rw [level_eq,level_eq] at h
    split at h <;> split at h <;> simp_all only [Nat.one_ne_zero,Nat.zero_ne_one]
  have z : u' = u := by
    simpa only [symmDiff_symmDiff_cancel_left] using
      congrArg (fun X => s ∆ X) eq
  exact ⟨Y,v,z ▸ yes⟩

theorem close (rd : Ready A a s)
    (run : History (build A s) id menu exposure (Blocks.active A s) a s k t W w)
    (fail : ¬∃ u Y v, Trial (build A s) id menu exposure w (Blocks.active A s) a s t W u Y v) :
    Completed A t W ∧ distance s t = k*(2*a+1) ∧ k*(2*a+1) ≤ r ∧
    ∃ l, l.length = k ∧ Segment A s (a+1) (l,t) ∧
      ∀ tail q, lengths s (l ++ tail) q =
        if tail.length < q ∧ q ≤ tail.length + k then 2*a+1 else lengths t tail q := by
  obtain ⟨c,l,p⟩ := verified (Certified.table_spec rd.1).1 a
  obtain ⟨ok,_,len,cap,rest⟩ := run.close rd c l p fail
  exact ⟨((pivot_iff _).mp ok).2,len,cap,rest⟩

open PhaseLink UMP.Shell.Contact

/-- On every square cumulative proposal the signed all-cut elimination on the hit
chart and the normalized direct surface answer the same question, including zero. -/
theorem compare_hit (hs : Independent A s) (bound : 2*n ≤ N)
    {z : State (Node n r N) F} {x y : Node n r N}
    (hit : (execute A s N k).1 = .hit z a x y)
    (sh : Shape s t a j) (sub : D ⊆ Blocks.active A s) (num : D.card = 2*j) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (L : UMP.Frozen.Selection (Node n r N) I)
      (B : UMP.Frozen.Support (Node n r N)) (l : List (Gate (Node n r N))),
      Frame A s t D z a j L B ∧ Scheduled A s z a L B l ∧
      Gate.contract l L.row L.col (L.minor z.A) = (L.minor z.A).det ∧
      (Gate.contract l L.row L.col (L.minor z.A) ≠ 0 ↔
        (boundary (build A s) exposure id (size id (s ∆ t)) D (s ∆ t)).det ≠ 0) := by
  obtain ⟨I,iI,dI,L,B,f⟩ := materialize hs bound hit sh sub num
  obtain ⟨l,ok⟩ := f.schedule hs bound hit
  refine ⟨I,iI,dI,L,B,l,f,ok,ok.det,?_⟩
  have h := (Certified.table_spec hs).1
  have eq := exact_exchange h (sdiff_subset (s := Blocks.active A s) (t := D)) t
  rw [Finset.sdiff_sdiff_eq_self sub,pivot_iff,and_iff_right sdiff_subset] at eq
  rw [ok.det,f.test,build_eq h]
  exact eq


def fixed : Tape (Fin n) n := fun i _ => {i}

theorem fits (Q : Selection n) : Fits id menu fixed Q := by
  have eq (i : Fin n) (pos : 0 < size id Q i) : part id Q i = {i} := by
    have m : i ∈ Q := by
      by_contra e
      simp [level_eq,e] at pos
    ext y
    simp [part,block]
    exact fun e => e.symm ▸ m
  have one (i : Fin n) (pos : 0 < size id Q i) : size id Q i = 1 := by
    rw [size,eq i pos,card_singleton]
  refine ⟨fun i pos => ?_,fun i j hp hj => ?_,fun i pos => (eq i pos).symm⟩
  · simp [menu,eq i pos,one i pos]
  · have m := one i (hp.trans_le hj)
    have e : j = 1 := by omega
    simp [fixed,menu,e]

open UMP.Shell.Chain

/-- A single *finite* table on 2n+r positions. This is an entry function, not a
claim that allocating the full square array would meet the required RAM bound. -/
def physical (A : PairMatrix F r n) (s : Selection n) :=
  Layout.table (build A s) exposure (fun _ => 1) menu

theorem physical_size (n r : ℕ) :
    Fintype.card (Layout.Cell (fun _ : Fin n => 1) menu r) = 2*n+r := by
  simp [Layout.Cell,Layout.Index,Shell.Chain.V,Fintype.card_sigma,Layout.entries,menu]
  omega

/-- A monotone batch is tested against a residual formed from exactly the old
positions. Both the result and the updated table agree with the original pivot
for every batch size, even when the proposal has incorrect dimensions. -/
theorem physical_update {Y : Finset (Fin r)}
    (h : Completed A s (Blocks.active A s)) (old : PivotOK h t W) (sub : Y ⊆ W)
    (inc : ∀ i, size id (s ∆ t) i ≤ size id (s ∆ u) i) :
    let Z := Blocks.active A s
    let p := Layout.used (genuine n) (fits (s ∆ t)) (Z \ W)
    let q := Layout.append (genuine n) (fits (s ∆ u)) (size id (s ∆ t)) (W \ Y)
    let M := physical A s
    (((residual M p).submatrix q q).det ≠ 0 ↔ PivotOK h u Y) ∧
      (PivotOK h u Y → residual (residual M p) q =
        residual M (Layout.used (genuine n) (fits (s ∆ u)) (Z \ Y))) := by
  have prior := (exact_exchange h old.1 t).mp old
  rw [← build_eq h] at prior
  have next := exact_exchange h (sub.trans old.1) u
  rw [← build_eq h] at next
  have keep : Keeps id fixed fixed (s ∆ t) := fun _ _ _ _ => rfl
  obtain ⟨test,step⟩ := Layout.finite_test (build A s) exposure (genuine n)
    (fits (s ∆ t)) (fits (s ∆ u)) inc old.1 sub keep prior
  exact ⟨test.trans next.symm,fun ok => step (test.mpr (next.mp ok))⟩


/-- No tape is quantified over in this finite test. -/
def physicalStep (A : PairMatrix F r n) (s : Selection n) (a : ℕ)
    (t : Selection n) (W : Finset (Fin r)) (u : Selection n) (Y : Finset (Fin r)) :=
  let p := Layout.used (genuine n) (fits (s ∆ t)) (Blocks.active A s \ W)
  let q := Layout.append (genuine n) (fits (s ∆ u)) (size id (s ∆ t)) (W \ Y)
  Y ⊆ W ∧ (W \ Y).card = 2 ∧
    (∀ i, size id (s ∆ t) i ≤ size id (s ∆ u) i) ∧ added id (s ∆ t) (s ∆ u) = 2*a+1 ∧
    ((residual (physical A s) p).submatrix q q).det ≠ 0

theorem physical_iff {Y : Finset (Fin r)} (rd : Ready A a s)
    (run : History (build A s) id menu exposure (Blocks.active A s) a s k t W w) :
    physicalStep A s a t W u Y ↔
      ∃ v, Trial (build A s) id menu exposure w (Blocks.active A s) a s t W u Y v := by
  have h := (Certified.table_spec rd.1).1
  have c := (verified h a).1
  obtain ⟨f,fit⟩ := run.sound rd c
  have old := (f.run rd).2
  have step := fun v => trial_iff (build A s) id menu exposure w rd f fit c
    (u := u) (Y := Y) (v := v)
  constructor
  · rintro ⟨sub,two,inc,cost,nz⟩
    have keep : Keeps id w fixed (s ∆ t) := by
      intro i j hp hj
      have z : j = size id (s ∆ t) i := by
        have m := level_eq (s ∆ t) i
        split at m <;> omega
      subst j
      rw [(fits _).2.2 i hp,fit.2.2 i hp]
    exact ⟨fixed,(step _).mpr ⟨sub,two,fits _,keep,inc,cost,
      (physical_update h old sub inc).1.mp nz⟩⟩
  · rintro ⟨v,yes⟩
    obtain ⟨sub,two,_,_,inc,cost,p⟩ := (step v).mp yes
    exact ⟨sub,two,inc,cost,(physical_update h old sub inc).1.mpr p⟩

theorem physical_detect (rd : Ready A a s)
    (run : History (build A s) id menu exposure (Blocks.active A s) a s k t W w)
    (gain : Gain A t u) (d : distance t u = 2*a+1) :
    ∃ Y, physicalStep A s a t W u Y := by
  obtain ⟨Y,v,yes⟩ := detect rd run gain d
  exact ⟨Y,(physical_iff rd run).mpr ⟨v,yes⟩⟩

theorem physical_close (rd : Ready A a s)
    (run : History (build A s) id menu exposure (Blocks.active A s) a s k t W w)
    (fail : ¬∃ u Y, physicalStep A s a t W u Y) :
    Completed A t W ∧ distance s t = k*(2*a+1) ∧ k*(2*a+1) ≤ r ∧
    ∃ l, l.length = k ∧ Segment A s (a+1) (l,t) ∧
      ∀ tail q, lengths s (l ++ tail) q =
        if tail.length < q ∧ q ≤ tail.length + k then 2*a+1 else lengths t tail q := by
  apply close rd run
  rintro ⟨u,Y,v,yes⟩
  exact fail ⟨u,Y,(physical_iff rd run).mpr ⟨v,yes⟩⟩

end UMP.HI.Face.Stair.Direct
