import UMP.HIRecordedOpen
import UMP.HIRecordedPass

/-!
# One logged short phase with a conditional stack builder

The local obligation is specific to positive encounters of the given
logged call. A negative encounter requires no model or table builder.
The success path reads the returned pivots and restores the dictionary
only once. No equality to a reference algorithm's endpoint is required.
-/

namespace UMP.HI.Face.Stair.Logged
open Dictionary Augment Reverse Layers PhaseLink.Reduced

variable {F : Type} [Field F] [DecidableEq F] {n r a : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {make : Builder F n r}

/-- The unresolved builder obligation. It is local to a real positive
encounter, with its ordered pivots, and makes no assumption on a failed call. -/
def Provides (A : PairMatrix F r n) (make : Builder F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Name n r) F} {ds : List (Step2 (Name n r))} {x y : Name n r},
    2 ≤ a → a < longLayer r →
    ∀ h : Completed A s Z, Stored.unpack T = fundamental h → Ready A a s →
      (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y →
      (schedule T (2*n+r) (a+1)).1 = .hit t a x y →
      Contacts h t a (ds.map Step2.pivot) →
      Certified h a (make s Z a t (ds.map Step2.pivot)).run

theorem compressedPhase_spec (build : Provides A make)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := compressedPhase make T a
    z.tests ≤ 3*(2*n)*r ∧ z.records ≤ 2*n ∧ Closed h a z.toOutcome ∧
      ∃ g : Completed A z.last z.active, Stored.unpack z.data = fundamental g := by
  have bound := Nat.le_add_right (2*n) r
  rw [compressedPhase]
  dsimp only
  cases sig : (scheduleLog T (2*n+r) (a+1)).1 with
  | done z =>
    obtain ⟨t,ds⟩ := z
    have stop : (scheduleLog T (2*n+r) (a+1)).1.state = (t,ds) := by rw [sig]; rfl
    obtain ⟨tests,cap,_⟩ := scheduleLog_terminal h good bound stop
    have seg := scheduleLog_empty h good bound sig
    refine ⟨tests,cap,?_,h,good⟩
    refine ⟨(pivot_iff h).mpr ⟨Finset.Subset.rfl,h⟩,by simp [distance],
      by simp,Nat.zero_le _,[],rfl,seg,?_⟩
    intro l q
    simp
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    have stop : (scheduleLog T (2*n+r) (a+1)).1.state = (t,ds) := by rw [sig]; rfl
    obtain ⟨tests,cap,_⟩ := scheduleLog_terminal h good bound stop
    obtain ⟨eq,erased,c,_⟩ := scheduleLog_open h good rd bound sig
    subst j
    have closed := (build lo hi h good rd sig erased c).close rd
    obtain ⟨sub,g⟩ := (pivot_iff h).mp closed.1
    exact ⟨tests,cap,closed,g,updated h good g sub⟩

end UMP.HI.Face.Stair.Logged
