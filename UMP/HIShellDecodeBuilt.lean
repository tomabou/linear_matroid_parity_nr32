import UMP.HIShellDecodePass
import UMP.RootLayoutBridge
import UMP.HIRecordedPhase

/-! # Static conditions suffice for a logged short phase at every odd distance -/
namespace UMP.HI.Face.Stair.Layout
open Finset Shell.Chain Root.UnitStep.Stack Augment

variable {I W X F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a : ℕ} {L start tip : I → ℕ} {m : Menu I n}
    {g : Fin n → I} {s : Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}
    {B : Table I (W → F) F r} {x : I → Selection n → W → F}

theorem bandPass_certified (h : Completed A s Z) (ha : Admissible A)
    (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup)
    (c : Contracts B g x h a) (law : Law B) (sp : Spans g m x F)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (bi : Complementary 1 (exterior tip) B)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i)) :
    Logged.Certified h a (bandPass B x L m start tip a s Z).run := by
  have mem (t) : t ∈ centralPairs L m start tip a Z ↔ ∃ p, t = centerPair Z p := by
    rw [(centralPairs_spec _ _ _ _ _ _).2]
  exact bandPass_of_addresses h ha ok nd c law sp cap bits grade bi P Q
    (layout_unroll (bandOrder L m start tip a Z) _ mem)
    (layout_rolls cap (bandOrder L m start tip a Z) _ mem)

variable [DecidableEq W] {T : ∀ i, Fin (L i) → Forest W X F n}

/-- No independent assumption about the lists produced by the forests,
the physical pivots, the hits, the endpoint, or the final negative test. -/
theorem generated_pass (h : Completed A s Z) (ha : Admissible A)
    (c : Contracts B g x h a) (law : Law B)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (bi : Complementary 1 (exterior tip) B)
    (hT : Built T g x)
    (stop : ∀ i (R : Selection n), R ⊆ block g i → L i < R.card → x i R = 0)
    (last : ∀ i, 0 < L i → ∃ R, R ∈ generate T i (L i))
    (count : ∀ i (R : Selection n), R ⊆ block g i → 0 < R.card → x i R ≠ 0 →
      ∃ u : ℕ, u ≤ 1 ∧ 2*(R ∩ s).card + tip i = R.card + u)
    (rows : ∀ i, Footprint T (part g s i) (tip i) i)
    (cols : ∀ i, Footprint T (part g (univ \ s) i) (1-tip i) i) :
    Logged.Certified h a (bandPass B x L (generate T) start tip a s Z).run := by
  apply bandPass_certified h ha (generate_genuine T hT) (generate_nodup T hT) c law
    (generate_spans T hT stop) cap bits grade bi
  · intro i
    apply Classical.choice
    apply generate_side hT (bits i) (rows i)
    obtain ⟨R,u,len,bu,ct,_⟩ := terminal_pair hT (bits i) (last i) (count i)
    exact ⟨R,u,len,bu,ct⟩
  · intro i
    apply Classical.choice
    apply generate_side hT (Nat.sub_le _ _) (cols i)
    obtain ⟨R,u,len,_,_,ct⟩ := terminal_pair hT (bits i) (last i) (count i)
    exact ⟨R,1-u,len,Nat.sub_le _ _,ct⟩

end UMP.HI.Face.Stair.Layout

namespace UMP.HI.Face.Stair.Logged
open Finset Dictionary Augment Reverse Layers PhaseLink.Reduced Layout Shell.Chain

variable {F : Type} [Field F] [DecidableEq F] {n r a : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {make : Builder F n r}

/-- The static data need only be provided on the actual positive encounters.
The equality specifies which program runs. It contains no claim about its output. -/
def Assembled (h : Completed A s Z) (a : ℕ) (p : Pass n r) : Prop :=
  ∃ (I W X : Type) (_ : Fintype I) (_ : LinearOrder I) (_ : DecidableEq W)
      (B : Table I (W → F) F r) (g : Fin n → I) (x : I → Selection n → W → F)
      (L start tip : I → ℕ) (T : ∀ i, Fin (L i) → Layout.Forest W X F n),
    p = bandPass B x L (generate T) start tip a s Z ∧
    Contracts B g x h a ∧ Law B ∧
    (∀ i, start i + L i ≤ 2*a+1) ∧ (∀ i, tip i ≤ 1) ∧
    Complementary (2*a+1) (stage start (2*a+1)) B ∧ Complementary 1 (exterior tip) B ∧
    Built T g x ∧
    (∀ i (R : Selection n), R ⊆ block g i → L i < R.card → x i R = 0) ∧
    (∀ i, 0 < L i → ∃ R, R ∈ generate T i (L i)) ∧
    (∀ i (R : Selection n), R ⊆ block g i → 0 < R.card → x i R ≠ 0 →
      ∃ u : ℕ, u ≤ 1 ∧ 2*(R ∩ s).card + tip i = R.card + u) ∧
    Nonempty (∀ i, Footprint T (part g s i) (tip i) i) ∧
    Nonempty (∀ i, Footprint T (part g (univ \ s) i) (1-tip i) i)

theorem Assembled.certified {h : Completed A s Z} {p : Pass n r} (ha : Admissible A)
    (data : Assembled h a p) : Certified h a p.run := by
  obtain ⟨I,W,X,fi,li,dw,B,g,x,L,start,tip,T,rfl,c,law,cap,bits,grade,bi,hT,stop,last,
    count,⟨rows⟩,⟨cols⟩⟩ := data
  exact generated_pass h ha c law cap bits grade bi hT stop last count rows cols

def Constructs (A : PairMatrix F r n) (make : Builder F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Name n r) F} {ds : List (Step2 (Name n r))} {x y : Name n r},
    2 ≤ a → a < longLayer r →
    ∀ h : Completed A s Z, Stored.unpack T = fundamental h → Ready A a s →
      (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y →
      (schedule T (2*n+r) (a+1)).1 = .hit t a x y →
      Contacts h t a (ds.map Step2.pivot) →
      Assembled h a (make s Z a t (ds.map Step2.pivot))

theorem Constructs.provides (ha : Admissible A) (build : Constructs A make) :
    Provides A make := by
  intro s Z T a t ds x y lo hi h good rd hit erased c
  exact (build lo hi h good rd hit erased c).certified ha

theorem Constructs.phase (ha : Admissible A) (build : Constructs A make)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := compressedPhase make T a
    z.tests ≤ 3*(2*n)*r ∧ z.records ≤ 2*n ∧ Closed h a z.toOutcome ∧
      ∃ g : Completed A z.last z.active, Stored.unpack z.data = fundamental g :=
  compressedPhase_spec (build.provides ha) h good rd lo hi

end UMP.HI.Face.Stair.Logged
