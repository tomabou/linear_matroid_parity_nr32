import UMP.HIWallPhase

/-! # Match one observation per opening to intervals of the same route -/

namespace UMP.HI.Face.Stair.Logged
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}

variable (seed : Rect.Seed F u v) (hu : 2 ≤ u) {rule : Rule F n r}

/-- Computation of both the original statistics and the ordered price log.
The negative case contributes its own entry, with no sweep. -/
def monitored (rule : Rule F n r) :
    ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z →
      Summary F n r × List Charge
  | 0,_,s,Z,T => (⟨Carry.drive (r/2+1) s Z T,0,0,0,0⟩,[])
  | f+1,a,_,_,T =>
    let first := observe seed hu rule T a
    let rest := monitored rule f (a+1) first.1.data
    (rest.1.add first.1,first.2 :: rest.2)

theorem monitored_fst (rule : Rule F n r) :
    (monitored seed hu rule f a T).1 = stages (assemble seed hu rule) f a T := by
  induction f generalizing a s Z with
  | zero => rfl
  | succ f ih =>
    rw [monitored,stages]
    dsimp only
    rw [ih,observe_fst]

/-- Offset is counted from the end, as in lengths. No multiplication
by the number of reconstructions of a support is used. -/
structure Aligned (n r : ℕ) (B δ : ℝ) (ps : List Charge)
    (len : ℕ → ℕ) (limit a f : ℕ) : Prop where
  layers : ps.map Charge.layer = List.range' a f
  bills : ∀ z ∈ ps, z.within n r B δ
  same : ∀ z ∈ ps, ∃ i, i + z.gains ≤ limit ∧
    ∀ q, i < q → q ≤ i + z.gains → len q = 2*z.layer+1

namespace Aligned
variable {ps : List Charge} {len : ℕ → ℕ} {limit : ℕ}

theorem unique (m : Aligned n r B δ ps len limit a f) :
    (ps.map Charge.layer).Nodup := by
  rw [m.layers]
  exact List.nodup_range'

theorem prefixing {j : ℕ} {len' : ℕ → ℕ} (m : Aligned n r B δ ps len limit a f)
    (le : limit ≤ j) (eq : ∀ q, q ≤ limit → len' q = len q) :
    Aligned n r B δ ps len' j a f := by
  refine ⟨m.layers,m.bills,?_⟩
  intro z hz
  obtain ⟨i,b,c⟩ := m.same z hz
  exact ⟨i,b.trans le,fun q lo hi => (eq q (hi.trans b)).trans (c q lo hi)⟩

theorem multiplicity (m : Aligned n r B δ ps len limit a f)
    (lim : limit ≤ r) {p} (hp : p ∈ ps) :
    p.gains ≤ Cost.multiplicity r len (2*p.layer+1) := by
  obtain ⟨i,b,e⟩ := m.same p hp
  have inc : Ico (i+1) (i+p.gains+1) ⊆ (Icc 1 r).filter (fun q => len q = 2*p.layer+1) := by
    intro q hq
    obtain ⟨lo,hi⟩ := mem_Ico.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e q lo (by omega)⟩
  have t := card_le_card inc
  rw [Nat.card_Ico] at t
  unfold Cost.multiplicity
  omega

theorem prepend {len' : ℕ → ℕ} {p : Charge} (m : Aligned n r B δ ps len limit (a+1) f)
    (stage : p.layer = a) (paid : p.within n r B δ)
    (eq : ∀ q, len' q = if limit < q ∧ q ≤ limit + p.gains then 2*a+1 else len q) :
    Aligned n r B δ (p :: ps) len' (p.gains + limit) a (f+1) := by
  have tail := m.prefixing (j := p.gains+limit) (len' := len') (by omega)
    (fun q le => by rw [eq,ite_eq_right (by omega)])
  refine ⟨by rw [List.map_cons,m.layers,stage,List.range'_succ],?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|t
    · exact paid
    · exact tail.bills z t
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|t
    · exact ⟨limit,by omega,fun q lo hi => by rw [stage,eq,ite_eq_left ⟨lo,hi⟩]⟩
    · exact tail.same z t

end Aligned

theorem monitored_spec (rate : Rate seed hu B δ) (pos : 0 < B)
    (w : OnWalls A rule) (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (size : a + f = longLayer r) :
    let z := monitored seed hu rule f a T
    z.1.suffixRun.toSnapshot.valid A ∧
      ∃ l, Route A s l z.1.suffixRun.last ∧ Account z.1 f (lengths s l) ∧
        Aligned n r B δ z.2 (lengths s l) l.length a f := by
  induction f generalizing a s Z with
  | zero =>
    obtain ⟨val,l,run,paid⟩ := stages_spec (f := 0) (w.provides seed hu ad) h good rd lo size
    exact ⟨val,l,run,paid,rfl,by simp [monitored],by simp [monitored]⟩
  | succ f ih =>
    have hi : a < longLayer r := by omega
    have one := compressedPhase_spec (w.provides seed hu ad) h good rd lo hi
    rw [← observe_fst] at one
    obtain ⟨tests,records,closed,g,update⟩ := one
    obtain ⟨st,gains,bill⟩ := observe_spec seed hu rate pos w ad h good rd lo hi
    obtain ⟨_,_,_,visits,p,num,seg,idx⟩ := closed
    obtain ⟨val,l,tail,paid,meter⟩ := ih g update seg.ready (by omega) (by omega)
    have prev := paid.prefixing (s := s) (p := p)
      (fun q le => by rw [idx,ite_eq_right (by omega)])
    rw [monitored]
    refine ⟨val,_,seg.join tail,⟨congrArg Nat.succ paid.openings,?_,?_,?_,
      prev.calls,prev.probes⟩,?_⟩
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add tests prev.tests
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add records prev.records
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add visits prev.visits
    · rw [List.length_append,num,← gains]
      exact meter.prepend st bill (fun q => by rw [idx,gains])

end UMP.HI.Face.Stair.Logged
