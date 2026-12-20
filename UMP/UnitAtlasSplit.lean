import UMP.UnitPrices

/-! # Locating the unique splitting pair by its first endpoint -/
namespace UMP.UnitSearch.Atlas
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H K : Wall n r N}

section
variable {V : Type} [DecidableEq V] {l : List (V × V)} {x y : V} {b : Atlas V}
    {u : Slot V} {e : V × V}

def buddy : List (V × V) → V → Option V
  | [] => fun _ => none
  | (x,y)::l => Function.update (buddy l) x (some y)

theorem buddy_spec (nd : l.Pairwise fun p q => p.1 ≠ q.1) :
    buddy l x = some y ↔ (x,y) ∈ l := by
  induction l with
  | nil => simp [buddy]
  | cons e l ih =>
    rcases e with ⟨u,w⟩
    obtain ⟨apart,nd⟩ := List.pairwise_cons.mp nd
    by_cases eq : x = u
    · subst x
      have no : (u,y) ∉ l := fun m => apart _ m rfl
      simp [buddy,no,eq_comm]
    · simp [buddy,eq,ih nd]

def leaving (b : Atlas V) (f : V → Option V) (u : Slot V) (x : V) : Option (V × V) := do
  let y ← f x
  if b.owns u y then none else some (x,y)

theorem leaves (f : V → Option V) : b.leaving f u x = some e ↔
    x = e.1 ∧ f x = some e.2 ∧ ¬ b.owns u e.2 = true := by
  rcases e with ⟨d,w⟩
  cases h : f x with
  | none => simp [leaving,h]
  | some y =>
    by_cases eq : y = w
    · subst w; cases z : b.owns u y <;> simp [leaving,h,z]
    · simp [leaving,h,eq]

end

def splitEdge (a : Atlas (Node n r N)) (f : Node n r N → Option (Node n r N)) (p : Slot (Node n r N)) :=
  let nil : Node n r N := .inr (.inr (0,false))
  ((a.members p).filterMap (a.leaving f p)).head?.getD (nil,nil)

namespace Valid
open ExternalBuds Records
variable (v : Sound a t j)
include v

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}

theorem edge (c : Contacts h t j ps) (m : p ∈ a.ring) :
    a.splitEdge (buddy (undoSources s Z t j ps)) p =
      (lookupTip s Z t j (a.set p),wallBud s Z t j (a.set p)) := by
  let f := buddy (undoSources s Z t j ps)
  let l := (a.members p).filterMap (a.leaving f p)
  have exactly (e : Node n r N × Node n r N) :
      e ∈ l ↔ Split (keptPairs s Z t j) (a.set p) e := by
    have e1 : e.1 ∈ a.members p ↔ e.1 ∈ a.set p := List.mem_toFinset.symm
    simp only [l,List.mem_filterMap,leaves,v.test m,f,buddy_spec c.sources_apart,
      c.source_mem,Split]
    constructor
    · rintro ⟨x,u,rfl,w⟩
      exact ⟨w.1,e1.mp u,w.2⟩
    · rintro ⟨w,u,z⟩
      exact ⟨_,e1.mpr u,rfl,w,z⟩
  have hit := (exactly _).mpr (split_read c (v.here s Z m))
  change l.head?.getD _ = _
  cases z : l with
  | nil => simp [z] at hit
  | cons e es =>
    have sp := (exactly e).mp (by simp [z])
    obtain ⟨a,b⟩ := endpoints c (v.here s Z m) sp
    rw [a,b]; rfl

end Valid
end UMP.UnitSearch.Atlas
